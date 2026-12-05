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
public import Papers.arxiv_2310_08290.BoundaryMultipliers
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exterior Right-Subinterval Energy Estimates (Lemma 4.7)

Localized exterior right-subinterval energy bounds on `(L₀, β₂ + 3δ)` and `(β₃ - 2δ, L)` along
high-frequency resolvent sequences for `arXiv:2310.08290v1` under standard Lean axioms.

## Main declarations

- `cutoff4DerivMax`, `cutoff5DerivMax`: `max_{[L₀, L]} |θ₄'|` and `max_{[L₀, L]} |θ₅'|`.
- `right_energy_left_boundary_asymptotic`: exterior energy bound on `(L₀, β₂ + 3δ)`
  (`\label{lemme7}`, (4.58)).
- `right_energy_right_boundary_asymptotic`: exterior energy bound on `(β₃ - 2δ, L)`
  (`\label{lemme7}`, (4.59)).

## Source correspondence

- `\label{lemme7}` (lines 940–1043 of `probl__me_de_transmission.tex` in `arXiv:2310.08290v1`):
  `right_energy_left_boundary_asymptotic`, `right_energy_right_boundary_asymptotic`.

## Formalization notes

In `arXiv:2310.08290v1` (lines 921, 941), `max(β₂, (β₃ - β₂) / 5) < δ < β₄` is repaired via
`ValidCutoffStep P δ`; see `Papers/arxiv_2310_08290/README.md` (`## Formalization Notes`).
-/

public section
noncomputable section
namespace Papers.arxiv_2310_08290

open Asymptotics Complex Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace Interval NNReal Real Topology

/-- Maximum `M_{θ₄'} = sup_{[L₀, L]} |θ₄'(x)|` of the derivative of `cutoffTheta4 P δ`. -/
def cutoff4DerivMax (P : TransmissionCoefficients) (δ : ℝ) : ℝ :=
  sSup ((fun x ↦ |cutoffTheta4Deriv P δ x|) '' Icc P.L₀ P.L)

/-- Maximum `M_{θ₅'} = sup_{[L₀, L]} |θ₅'(x)|` of the derivative of `cutoffTheta5 P δ`. -/
def cutoff5DerivMax (P : TransmissionCoefficients) (δ : ℝ) : ℝ :=
  sSup ((fun x ↦ |cutoffTheta5Deriv P δ x|) '' Icc P.L₀ P.L)

section CutoffAndPairHelpers

private lemma continuous_cutoff4Deriv (P : TransmissionCoefficients) (δ : ℝ) :
    Continuous (cutoffTheta4Deriv P δ) := by
  rw [show cutoffTheta4Deriv P δ = fun x ↦ -hermiteRampDeriv (P.β₂ + 3 * δ) (P.β₃ - 2 * δ) x from
    funext (cutoffTheta4Deriv_def P δ)]
  exact (continuous_hermiteRampDeriv (P.β₂ + 3 * δ) (P.β₃ - 2 * δ)).neg

private lemma continuous_cutoff5Deriv (P : TransmissionCoefficients) (δ : ℝ) :
    Continuous (cutoffTheta5Deriv P δ) := by
  rw [cutoffTheta5Deriv_def]
  exact continuous_hermiteRampDeriv (P.β₂ + 3 * δ) (P.β₃ - 2 * δ)

private lemma hasDerivAt_linear_mul_cutoff4 (P : TransmissionCoefficients) {δ : ℝ}
    (hδ : ValidCutoffStep P δ) (x : ℝ) :
    HasDerivAt (fun t ↦ (t - P.L₀) * cutoffTheta4 P δ t)
      (cutoffTheta4 P δ x + (x - P.L₀) * cutoffTheta4Deriv P δ x) x := by
  have h4 : HasDerivAt (cutoffTheta4 P δ) (cutoffTheta4Deriv P δ x) x := by
    rw [show cutoffTheta4 P δ = fun t ↦ 1 - hermiteRamp (P.β₂ + 3 * δ) (P.β₃ - 2 * δ) t from
      funext (cutoffTheta4_def P δ), cutoffTheta4Deriv_def]
    exact (hasDerivAt_hermiteRamp hδ.add_three_lt_sub_two x).const_sub 1
  exact (((hasDerivAt_id' x).sub_const P.L₀).mul h4).congr_deriv (by ring)

private lemma hasDerivAt_linear_mul_cutoff5 (P : TransmissionCoefficients) {δ : ℝ}
    (hδ : ValidCutoffStep P δ) (x : ℝ) :
    HasDerivAt (fun t ↦ (t - P.L) * cutoffTheta5 P δ t)
      (cutoffTheta5 P δ x + (x - P.L) * cutoffTheta5Deriv P δ x) x := by
  have h5 : HasDerivAt (cutoffTheta5 P δ) (cutoffTheta5Deriv P δ x) x := by
    rw [cutoffTheta5_def, cutoffTheta5Deriv_def]
    exact hasDerivAt_hermiteRamp hδ.add_three_lt_sub_two x
  exact (((hasDerivAt_id' x).sub_const P.L).mul h5).congr_deriv (by ring)

private lemma continuous_cutoff4 (P : TransmissionCoefficients) {δ : ℝ}
    (hδ : ValidCutoffStep P δ) : Continuous (cutoffTheta4 P δ) :=
  continuous_iff_continuousAt.mpr fun x ↦ by
    rw [show cutoffTheta4 P δ = fun t ↦ 1 - hermiteRamp (P.β₂ + 3 * δ) (P.β₃ - 2 * δ) t from
      funext (cutoffTheta4_def P δ)]
    exact ((hasDerivAt_hermiteRamp hδ.add_three_lt_sub_two x).const_sub 1).continuousAt

private lemma continuous_cutoff5 (P : TransmissionCoefficients) {δ : ℝ}
    (hδ : ValidCutoffStep P δ) : Continuous (cutoffTheta5 P δ) :=
  continuous_iff_continuousAt.mpr fun x ↦ by
    rw [cutoffTheta5_def]
    exact (hasDerivAt_hermiteRamp hδ.add_three_lt_sub_two x).continuousAt

private lemma cutoff4_of_le (P : TransmissionCoefficients) {δ x : ℝ} (hδ : ValidCutoffStep P δ)
    (hx : x ≤ P.β₂ + 3 * δ) : cutoffTheta4 P δ x = 1 := by
  simp [cutoffTheta4_def, hermiteRamp_of_le hδ.add_three_lt_sub_two hx]

private lemma cutoff4_of_ge (P : TransmissionCoefficients) {δ x : ℝ} (hδ : ValidCutoffStep P δ)
    (hx : P.β₃ - 2 * δ ≤ x) : cutoffTheta4 P δ x = 0 := by
  simp [cutoffTheta4_def, hermiteRamp_of_ge hδ.add_three_lt_sub_two hx]

private lemma cutoff4Deriv_of_le (P : TransmissionCoefficients) {δ x : ℝ}
    (hδ : ValidCutoffStep P δ) (hx : x ≤ P.β₂ + 3 * δ) : cutoffTheta4Deriv P δ x = 0 := by
  simp [cutoffTheta4Deriv_def, hermiteRampDeriv_of_le hδ.add_three_lt_sub_two hx]

private lemma cutoff4Deriv_of_ge (P : TransmissionCoefficients) {δ x : ℝ}
    (hδ : ValidCutoffStep P δ) (hx : P.β₃ - 2 * δ ≤ x) : cutoffTheta4Deriv P δ x = 0 := by
  simp [cutoffTheta4Deriv_def, hermiteRampDeriv_of_ge hδ.add_three_lt_sub_two hx]

private lemma cutoff5_of_le (P : TransmissionCoefficients) {δ x : ℝ} (hδ : ValidCutoffStep P δ)
    (hx : x ≤ P.β₂ + 3 * δ) : cutoffTheta5 P δ x = 0 := by
  simp [cutoffTheta5_def, hermiteRamp_of_le hδ.add_three_lt_sub_two hx]

private lemma cutoff5_of_ge (P : TransmissionCoefficients) {δ x : ℝ} (hδ : ValidCutoffStep P δ)
    (hx : P.β₃ - 2 * δ ≤ x) : cutoffTheta5 P δ x = 1 := by
  simp [cutoffTheta5_def, hermiteRamp_of_ge hδ.add_three_lt_sub_two hx]

private lemma cutoff5Deriv_of_le (P : TransmissionCoefficients) {δ x : ℝ}
    (hδ : ValidCutoffStep P δ) (hx : x ≤ P.β₂ + 3 * δ) : cutoffTheta5Deriv P δ x = 0 := by
  simp [cutoffTheta5Deriv_def, hermiteRampDeriv_of_le hδ.add_three_lt_sub_two hx]

private lemma cutoff5Deriv_of_ge (P : TransmissionCoefficients) {δ x : ℝ}
    (hδ : ValidCutoffStep P δ) (hx : P.β₃ - 2 * δ ≤ x) : cutoffTheta5Deriv P δ x = 0 := by
  simp [cutoffTheta5Deriv_def, hermiteRampDeriv_of_ge hδ.add_three_lt_sub_two hx]

private lemma cutoff4_nonneg_le_one (P : TransmissionCoefficients) (δ x : ℝ) :
    0 ≤ cutoffTheta4 P δ x ∧ cutoffTheta4 P δ x ≤ 1 := by
  simp only [cutoffTheta4_def]
  exact ⟨sub_nonneg.mpr (hermiteRamp_le_one _ _ _), sub_le_self _ (hermiteRamp_nonneg _ _ _)⟩

private lemma cutoff5_nonneg_le_one (P : TransmissionCoefficients) (δ x : ℝ) :
    0 ≤ cutoffTheta5 P δ x ∧ cutoffTheta5 P δ x ≤ 1 := by
  simp only [cutoffTheta5_def]
  exact ⟨hermiteRamp_nonneg _ _ _, hermiteRamp_le_one _ _ _⟩

theorem cutoff4DerivMax_nonneg (P : TransmissionCoefficients) (δ : ℝ) :
    0 ≤ cutoff4DerivMax P δ := by
  have hbd : BddAbove ((fun x ↦ |cutoffTheta4Deriv P δ x|) '' Icc P.L₀ P.L) :=
    isCompact_Icc.bddAbove_image (continuous_abs.comp (continuous_cutoff4Deriv P δ)).continuousOn
  exact (abs_nonneg _).trans
    (le_csSup hbd ⟨P.L₀, left_mem_Icc.mpr P.L₀_lt_L.le, rfl⟩)

theorem abs_cutoffTheta4Deriv_le (P : TransmissionCoefficients) (δ : ℝ)
    {x : ℝ} (hx : x ∈ Icc P.L₀ P.L) : |cutoffTheta4Deriv P δ x| ≤ cutoff4DerivMax P δ := by
  have hbd : BddAbove ((fun x ↦ |cutoffTheta4Deriv P δ x|) '' Icc P.L₀ P.L) :=
    isCompact_Icc.bddAbove_image (continuous_abs.comp (continuous_cutoff4Deriv P δ)).continuousOn
  exact le_csSup hbd ⟨x, hx, rfl⟩

theorem cutoff5DerivMax_nonneg (P : TransmissionCoefficients) (δ : ℝ) :
    0 ≤ cutoff5DerivMax P δ := by
  have hbd : BddAbove ((fun x ↦ |cutoffTheta5Deriv P δ x|) '' Icc P.L₀ P.L) :=
    isCompact_Icc.bddAbove_image (continuous_abs.comp (continuous_cutoff5Deriv P δ)).continuousOn
  exact (abs_nonneg _).trans
    (le_csSup hbd ⟨P.L₀, left_mem_Icc.mpr P.L₀_lt_L.le, rfl⟩)

theorem abs_cutoffTheta5Deriv_le (P : TransmissionCoefficients) (δ : ℝ)
    {x : ℝ} (hx : x ∈ Icc P.L₀ P.L) : |cutoffTheta5Deriv P δ x| ≤ cutoff5DerivMax P δ := by
  have hbd : BddAbove ((fun x ↦ |cutoffTheta5Deriv P δ x|) '' Icc P.L₀ P.L) :=
    isCompact_Icc.bddAbove_image (continuous_abs.comp (continuous_cutoff5Deriv P δ)).continuousOn
  exact le_csSup hbd ⟨x, hx, rfl⟩

private lemma subintervalPair_d₂MulL_zero_of_ge {P : TransmissionCoefficients} {c d : ℝ}
    (hcd : c ≤ d) (hc : c ∈ Icc P.L₀ P.L) (hd : d ∈ Icc P.L₀ P.L) (hc4 : P.β₄ ≤ c)
    {w : ℝ → ℝ} (f g : L2Interval P.L₀ P.L) :
    subintervalPair c d w (d₂MulL P f) g = 0 := by
  rw [subintervalPair_d₂MulL_eq hcd hc hd]
  exact (intervalIntegral.integral_congr_ae <| by
    filter_upwards [volume.ae_ne d] with s _ hsI
    rw [uIoc_of_le hcd] at hsI
    have hnot : s ∉ Ioo P.β₂ P.β₄ := fun h ↦ lt_irrefl s (h.2.trans (hc4.trans_lt hsI.1))
    rw [P.d₂Fun_of_notMem hnot, Complex.ofReal_zero, zero_mul, zero_mul]).trans
    intervalIntegral.integral_zero

private lemma re_subintervalPair_le_abs {a b c d : ℝ} (hab : a < b) (hcd : c ≤ d)
    (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) {w : ℝ → ℝ} (hw : Measurable w) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ s ∈ Ioo c d, |w s| ≤ M) (f g : L2Interval a b) :
    |(subintervalPair c d w f g).re| ≤
      M * Real.sqrt (∫ s in c..d, ‖f s‖ ^ 2) * Real.sqrt (∫ s in c..d, ‖g s‖ ^ 2) :=
  (Complex.abs_re_le_norm _).trans (norm_subintervalPair_le hab hcd hc hd hw hM0 hM f g)

private lemma min_ord_le_one_add_min {ℓ : ℝ} (_hℓ : 0 ≤ ℓ) :
    min (ℓ / 2) (ℓ / 4 + 1 / 2) ≤ 1 + min ℓ (ℓ / 2 + 1) := by
  have h1 : ℓ / 2 ≤ 1 + ℓ := by linarith
  have h2 : ℓ / 2 ≤ 1 + (ℓ / 2 + 1) := by linarith
  simpa only [min_add_add_left] using
    le_min ((min_le_left _ _).trans h1) ((min_le_left _ _).trans h2)

private lemma cutoff_eta_phi_cross_tendsto {P : TransmissionCoefficients} {ℓ : ℝ} {μ : ℕ → ℝ}
    {U : ℕ → (systemOperator P).domain} (h : FreqResolventSeq P ℓ μ U)
    {c d : ℝ} (hcd : c ≤ d) (hc : P.β₂ ≤ c) (hd : d ≤ P.β₄)
    {w : ℝ → ℝ} (hw : Measurable w) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ s ∈ Ioo c d, |w s| ≤ M) :
    Tendsto
      (fun n ↦ |(subintervalPair c d w (U n).1.η (derivIntervalL P.L₀ P.L (U n).1.φ.1)).re|)
      atTop (𝓝 0) := by
  have hcI : c ∈ Icc P.L₀ P.L :=
    ⟨(P.L₀_lt_β₁.trans P.β₁_lt_β₂).le.trans hc, hcd.trans (hd.trans P.β₄_lt_L.le)⟩
  have hdI : d ∈ Icc P.L₀ P.L := ⟨hcI.1.trans hcd, hd.trans P.β₄_lt_L.le⟩
  obtain ⟨M₀, _, hM₀⟩ := h.norm_coord_bounded
  have hη_lim : Tendsto (fun n ↦ Real.sqrt (∫ s in P.β₂..P.β₄, ‖(U n).1.η s‖ ^ 2))
      atTop (𝓝 0) :=
    h.tendsto_zero_of_isLittleO_rpow_nonpos (by linarith [h.nonneg_ord])
      (h.isLittleO_sqrt_rpow (fun _ ↦ intervalIntegral.integral_nonneg
        (P.β₂_lt_β₃.trans P.β₃_lt_β₄).le fun _ _ ↦ sq_nonneg _) (eta_damping_isLittleO h))
  refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
    (by simpa only [mul_zero] using hη_lim.const_mul (M * M₀))
  have hs1 : Real.sqrt (∫ s in c..d, ‖(U n).1.η s‖ ^ 2) ≤
      Real.sqrt (∫ s in P.β₂..P.β₄, ‖(U n).1.η s‖ ^ 2) :=
    Real.sqrt_le_sqrt (intervalIntegral_norm_sq_mono P.L₀_lt_L
      (P.L₀_lt_β₁.trans P.β₁_lt_β₂).le hc hcd hd P.β₄_lt_L.le _)
  have hs2 : Real.sqrt (∫ s in c..d, ‖derivIntervalL P.L₀ P.L (U n).1.φ.1 s‖ ^ 2) ≤ M₀ :=
    (Real.sqrt_le_sqrt (intervalIntegral_norm_sq_le_norm_sq P.L₀_lt_L hcd hcI.1 hdI.2 _)).trans
      ((Real.sqrt_sq (norm_nonneg _)).le.trans (hM₀ n).2.2.2.2.1)
  exact (re_subintervalPair_le_abs P.L₀_lt_L hcd hcI hdI hw hM0 hM _ _).trans
    ((mul_le_mul (mul_le_mul_of_nonneg_left hs1 hM0) hs2
      (Real.sqrt_nonneg _) (by positivity)).trans_eq (by ring))

private lemma cutoff_eta_psi_cross_tendsto {P : TransmissionCoefficients} {ℓ : ℝ} {μ : ℕ → ℝ}
    {U : ℕ → (systemOperator P).domain} (h : FreqResolventSeq P ℓ μ U)
    {c d : ℝ} (hcd : c ≤ d) (hc : P.β₂ ≤ c) (hd : d ≤ P.β₄)
    {w : ℝ → ℝ} (hw : Measurable w) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ s ∈ Ioo c d, |w s| ≤ M) :
    Tendsto
      (fun n ↦ |(subintervalPair c d w (U n).1.η (derivIntervalL P.L₀ P.L (U n).1.ψ.1)).re|)
      atTop (𝓝 0) := by
  have hcI : c ∈ Icc P.L₀ P.L :=
    ⟨(P.L₀_lt_β₁.trans P.β₁_lt_β₂).le.trans hc, hcd.trans (hd.trans P.β₄_lt_L.le)⟩
  have hdI : d ∈ Icc P.L₀ P.L := ⟨hcI.1.trans hcd, hd.trans P.β₄_lt_L.le⟩
  obtain ⟨M₀, _, hM₀⟩ := h.norm_coord_bounded
  have hη_lim : Tendsto (fun n ↦ Real.sqrt (∫ s in P.β₂..P.β₄, ‖(U n).1.η s‖ ^ 2))
      atTop (𝓝 0) :=
    h.tendsto_zero_of_isLittleO_rpow_nonpos (by linarith [h.nonneg_ord])
      (h.isLittleO_sqrt_rpow (fun _ ↦ intervalIntegral.integral_nonneg
        (P.β₂_lt_β₃.trans P.β₃_lt_β₄).le fun _ _ ↦ sq_nonneg _) (eta_damping_isLittleO h))
  refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
    (by simpa only [mul_zero] using hη_lim.const_mul (M * M₀))
  have hs1 : Real.sqrt (∫ s in c..d, ‖(U n).1.η s‖ ^ 2) ≤
      Real.sqrt (∫ s in P.β₂..P.β₄, ‖(U n).1.η s‖ ^ 2) :=
    Real.sqrt_le_sqrt (intervalIntegral_norm_sq_mono P.L₀_lt_L
      (P.L₀_lt_β₁.trans P.β₁_lt_β₂).le hc hcd hd P.β₄_lt_L.le _)
  have hs2 : Real.sqrt (∫ s in c..d, ‖derivIntervalL P.L₀ P.L (U n).1.ψ.1 s‖ ^ 2) ≤ M₀ :=
    (Real.sqrt_le_sqrt (intervalIntegral_norm_sq_le_norm_sq P.L₀_lt_L hcd hcI.1 hdI.2 _)).trans
      ((Real.sqrt_sq (norm_nonneg _)).le.trans (hM₀ n).2.2.2.2.2.2.1)
  exact (re_subintervalPair_le_abs P.L₀_lt_L hcd hcI hdI hw hM0 hM _ _).trans
    ((mul_le_mul (mul_le_mul_of_nonneg_left hs1 hM0) hs2
      (Real.sqrt_nonneg _) (by positivity)).trans_eq (by ring))

private lemma cutoff_xi_phi_cross_tendsto {P : TransmissionCoefficients} {ℓ : ℝ} {μ : ℕ → ℝ}
    {U : ℕ → (systemOperator P).domain} (h : FreqResolventSeq P ℓ μ U) {δ : ℝ}
    (hδ : ValidCutoffStep P δ) {c d : ℝ} (hcd : c ≤ d) (hc : P.β₂ + δ ≤ c) (hd : d ≤ P.β₄ - δ)
    {w : ℝ → ℝ} (hw : Measurable w) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ s ∈ Ioo c d, |w s| ≤ M) :
    Tendsto
      (fun n ↦ |(subintervalPair c d w (U n).1.ξ (derivIntervalL P.L₀ P.L (U n).1.φ.1)).re|)
      atTop (𝓝 0) := by
  have hcI : c ∈ Icc P.L₀ P.L :=
    ⟨((P.L₀_lt_β₁.trans P.β₁_lt_β₂).trans hδ.β₂_lt_add_one).le.trans hc,
      hcd.trans (hd.trans (hδ.β₄_sub_one_lt_β₄.trans P.β₄_lt_L).le)⟩
  have hdI : d ∈ Icc P.L₀ P.L :=
    ⟨hcI.1.trans hcd, hd.trans (hδ.β₄_sub_one_lt_β₄.trans P.β₄_lt_L).le⟩
  obtain ⟨M₀, _, hM₀⟩ := h.norm_coord_bounded
  have hφ_lim : Tendsto (fun n ↦ Real.sqrt (∫ s in (P.β₂ + δ)..(P.β₄ - δ),
      ‖derivIntervalL P.L₀ P.L (U n).1.φ.1 s‖ ^ 2)) atTop (𝓝 0) := by
    have hmin : -min ℓ (ℓ / 2 + 1) / 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (le_min h.nonneg_ord (by linarith [h.nonneg_ord]))) zero_le_two
    exact h.tendsto_zero_of_isLittleO_rpow_nonpos hmin
      (h.isLittleO_sqrt_rpow (fun _ ↦ intervalIntegral.integral_nonneg
        hδ.add_one_lt_β₄_sub_one.le fun _ _ ↦ sq_nonneg _) (deriv_phi_cutoff_isLittleO h hδ))
  refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
    (by simpa only [mul_zero] using hφ_lim.const_mul (M * M₀))
  have hs1 : Real.sqrt (∫ s in c..d, ‖(U n).1.ξ s‖ ^ 2) ≤ M₀ :=
    (Real.sqrt_le_sqrt (intervalIntegral_norm_sq_le_norm_sq P.L₀_lt_L hcd hcI.1 hdI.2 _)).trans
      ((Real.sqrt_sq (norm_nonneg _)).le.trans (hM₀ n).2.2.2.2.2.2.2)
  have hs2 : Real.sqrt (∫ s in c..d, ‖derivIntervalL P.L₀ P.L (U n).1.φ.1 s‖ ^ 2) ≤
      Real.sqrt (∫ s in (P.β₂ + δ)..(P.β₄ - δ), ‖derivIntervalL P.L₀ P.L (U n).1.φ.1 s‖ ^ 2) :=
    Real.sqrt_le_sqrt (intervalIntegral_norm_sq_mono P.L₀_lt_L
      ((P.L₀_lt_β₁.trans P.β₁_lt_β₂).trans hδ.β₂_lt_add_one).le hc hcd hd
      (hδ.β₄_sub_one_lt_β₄.trans P.β₄_lt_L).le _)
  exact (re_subintervalPair_le_abs P.L₀_lt_L hcd hcI hdI hw hM0 hM _ _).trans
    ((mul_le_mul (mul_le_mul_of_nonneg_left hs1 hM0) hs2
      (Real.sqrt_nonneg _) (by positivity)).trans_eq (by ring))

private lemma interface_cross_ibp_tendsto {P : TransmissionCoefficients} {ℓ : ℝ} {μ : ℕ → ℝ}
    {U : ℕ → (systemOperator P).domain} (h : FreqResolventSeq P ℓ μ U) {δ : ℝ}
    (hδ : ValidCutoffStep P δ) :
    Tendsto (fun n ↦
      |2 * (subintervalPair P.β₁ (P.β₂ + 3 * δ) (fun x ↦ x - P.L₀)
        (c₂MulL P (U n).1.η) (derivIntervalL P.L₀ P.L (U n).1.ψ.1)).re -
      2 * (subintervalPair P.β₁ (P.β₂ + 3 * δ) (fun x ↦ x - P.L₀)
        (c₂MulL P (U n).1.ξ) (derivIntervalL P.L₀ P.L (U n).1.φ.1)).re|) atTop (𝓝 0) := by
  let c := P.β₁; let d := P.β₂ + 3 * δ
  have hcd : c < d := hδ.β₁_lt_add_three
  have hd3 : d ≤ P.β₃ :=
    (hδ.add_three_lt_sub_two.trans (hδ.sub_two_lt_sub_one.trans hδ.sub_one_lt_β₃)).le
  have hcI : c ∈ Icc P.L₀ P.L :=
    ⟨P.L₀_lt_β₁.le, (P.β₁_lt_β₂.trans (P.β₂_lt_β₃.trans (P.β₃_lt_β₄.trans P.β₄_lt_L))).le⟩
  have hdI : d ∈ Icc P.L₀ P.L :=
    ⟨hcI.1.trans hcd.le, hd3.trans (P.β₃_lt_β₄.trans P.β₄_lt_L).le⟩
  let h₀ : ℝ → ℝ := fun x ↦ x - P.L₀
  have hh₀_m : Measurable h₀ := measurable_id.sub_const _
  let Mh : ℝ := d - P.L₀
  have hMh0 : 0 ≤ Mh := sub_nonneg.mpr hdI.1
  have hh₀_abs : ∀ s ∈ Ioo c d, |h₀ s| ≤ Mh := fun s hs ↦ by
    rw [abs_of_nonneg (sub_nonneg.mpr (hcI.1.trans hs.1.le))]
    exact sub_le_sub_right hs.2.le P.L₀
  have h1_abs : ∀ s ∈ Ioo c d, |(1 : ℝ)| ≤ 1 := fun _ _ ↦ by norm_num
  obtain ⟨M, _, hM⟩ := h.norm_coord_bounded
  obtain ⟨Cη, hCη_pos, hCη⟩ := (eta_boundary_isBigO h hδ).exists_pos
  obtain ⟨Cξ, hCξ_pos, hCξ⟩ := (xi_psiDeriv_boundary_isBigO h hδ).exists_pos
  have hbd_η := Asymptotics.isBigOWith_iff.mp hCη
  have hbd_ξ := Asymptotics.isBigOWith_iff.mp hCξ
  let K₁ : ℝ := 2 * |P.c₂| * (M * M + 2 * Mh * M)
  let K₂ : ℝ := 4 * |P.c₂| * Mh * Real.sqrt Cη * Real.sqrt Cξ
  have hrpow_t : Tendsto (fun n ↦ |μ n| ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp h.tendsto_abs_freq
  have hlim : Tendsto (fun n ↦ K₁ * |μ n|⁻¹ + K₂ * |μ n| ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (h.tendsto_inv_abs.const_mul K₁).add (hrpow_t.const_mul K₂)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hlim
  filter_upwards [h.eventually_one_le_abs, hbd_η, hbd_ξ,
    (h.tendsto_proj_norm_zero (φProjL P)).eventually (gt_mem_nhds zero_lt_one),
    (h.tendsto_proj_norm_zero (ψProjL P)).eventually (gt_mem_nhds zero_lt_one)]
    with n h1 hη_ev hξ_ev hFφ1 hFψ1
  have hμ_ne : (μ n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (h.freq_ne_zero n)
  let η := (U n).1.η; let ξ := (U n).1.ξ
  let φx := derivIntervalL P.L₀ P.L (U n).1.φ.1
  let ψx := derivIntervalL P.L₀ P.L (U n).1.ψ.1
  let η' := derivIntervalL P.L₀ P.L (domEtaH1 (U n)).1
  let ξ' := derivIntervalL P.L₀ P.L (domXiH1 (U n)).1
  let F := freqResidual P ℓ μ U n
  let Fφx := derivIntervalL P.L₀ P.L F.φ.1; let Fψx := derivIntervalL P.L₀ P.L F.ψ.1
  let α : ℂ := ((|μ n| ^ (-ℓ) : ℝ) : ℂ)
  let k : ℂ := I * (μ n : ℂ)⁻¹
  have hk_mul : (-k) * ((μ n : ℂ) * I) = 1 := by
    calc (-k) * ((μ n : ℂ) * I) = -((μ n : ℂ)⁻¹ * (μ n : ℂ)) * (I * I) := by dsimp [k]; ring
      _ = 1 := by rw [inv_mul_cancel₀ hμ_ne, Complex.I_mul_I]; ring
  have hk_norm : ‖k‖ = |μ n|⁻¹ := by
    rw [norm_mul, norm_I, one_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
  have hα_le : ‖α‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (h.rpow_abs_pos (-ℓ) n)]
    exact Real.rpow_le_one_of_one_le_of_nonpos h1 (neg_nonpos.mpr h.nonneg_ord)
  have hkα_le : ‖k * α‖ ≤ |μ n|⁻¹ := by
    rw [norm_mul, hk_norm]; exact mul_le_of_le_one_right (inv_nonneg.mpr (abs_nonneg _)) hα_le
  have hφx_eq : φx = (-k) • η' + ((-k) * α) • Fφx := by
    have hd := congrArg ((-k) • ·) (h.deriv_eq_φ n)
    rw [smul_sub, smul_smul, smul_smul, hk_mul, one_smul] at hd
    rw [hd]; abel
  have hψx_eq : ψx = (-k) • ξ' + ((-k) * α) • Fψx := by
    have hd := congrArg ((-k) • ·) (h.deriv_eq_ψ n)
    rw [smul_sub, smul_smul, smul_smul, hk_mul, one_smul] at hd
    rw [hd]; abel
  have hconj_nk : starRingEnd ℂ (-k) = k := by
    dsimp [k]; rw [map_neg, map_mul, Complex.conj_I, map_inv₀, Complex.conj_ofReal]; ring
  have hp_ηψ : subintervalPair c d h₀ η ψx =
      k * subintervalPair c d h₀ η ξ' +
        starRingEnd ℂ ((-k) * α) * subintervalPair c d h₀ η Fψx := by
    rw [hψx_eq, subintervalPair_add_right P.L₀_lt_L hcd.le hcI hdI hh₀_m hh₀_abs,
      subintervalPair_smul_right P.L₀_lt_L hcd.le hcI hdI hh₀_m hh₀_abs,
      subintervalPair_smul_right P.L₀_lt_L hcd.le hcI hdI hh₀_m hh₀_abs, hconj_nk]
  have hp_ξφ : subintervalPair c d h₀ ξ φx =
      k * subintervalPair c d h₀ ξ η' +
        starRingEnd ℂ ((-k) * α) * subintervalPair c d h₀ ξ Fφx := by
    rw [hφx_eq, subintervalPair_add_right P.L₀_lt_L hcd.le hcI hdI hh₀_m hh₀_abs,
      subintervalPair_smul_right P.L₀_lt_L hcd.le hcI hdI hh₀_m hh₀_abs,
      subintervalPair_smul_right P.L₀_lt_L hcd.le hcI hdI hh₀_m hh₀_abs, hconj_nk]
  let β : ℂ := ((2 * P.c₂ : ℝ) : ℂ) * k
  have hconj_β : starRingEnd ℂ β = -β := by
    dsimp [β, k]
    rw [map_mul, Complex.conj_ofReal, map_mul, Complex.conj_I, map_inv₀, Complex.conj_ofReal]
    ring
  have hβ_norm : ‖β‖ = 2 * |P.c₂| * |μ n|⁻¹ := by
    dsimp [β]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos, hk_norm]
  have hre_ξ : ((2 * (P.c₂ : ℂ)) * (k * subintervalPair c d h₀ ξ η')).re =
      -(β * subintervalPair c d h₀ η' ξ).re := by
    rw [show (2 * (P.c₂ : ℂ)) * (k * subintervalPair c d h₀ ξ η') =
        β * subintervalPair c d h₀ ξ η' by dsimp [β]; push_cast; ring,
      subintervalPair_conj P.L₀_lt_L hcd.le hcI hdI hh₀_m hh₀_abs η' ξ]
    rw [← Complex.conj_re (β * starRingEnd ℂ (subintervalPair c d h₀ η' ξ)),
      map_mul, Complex.conj_conj, hconj_β, neg_mul, Complex.neg_re]
  have hibp := integral_mul_derivIntervalL_conj_ibp P.L₀_lt_L (domEtaH1 (U n)).1 (domXiH1 (U n)).1
    hcd.le hcI hdI (fun s _ ↦ (hasDerivAt_id' s).sub_const P.L₀) continuousOn_const
  have hibp' : subintervalPair c d h₀ η' ξ + subintervalPair c d h₀ η ξ' =
      ((d - P.L₀ : ℝ) : ℂ) *
          (repFun P.L₀_lt_L (domEtaH1 (U n)).1 d *
            starRingEnd ℂ (repFun P.L₀_lt_L (domXiH1 (U n)).1 d)) -
        ((c - P.L₀ : ℝ) : ℂ) *
          (repFun P.L₀_lt_L (domEtaH1 (U n)).1 c *
            starRingEnd ℂ (repFun P.L₀_lt_L (domXiH1 (U n)).1 c)) -
        subintervalPair c d (fun _ ↦ (1 : ℝ)) η ξ := by
    have e1 : subintervalPair c d h₀ η' ξ =
        ∫ s in c..d, (h₀ s : ℂ) * (η' s * starRingEnd ℂ (repFun P.L₀_lt_L (domXiH1 (U n)).1 s)) :=
      subintervalPair_def c d h₀ η' ξ ▸ intervalIntegral_congr_ae_sub hcd.le
        (Ioo_subset_Ioo hcI.1 hdI.2)
        ((value_ae_eq_repFun P.L₀_lt_L (domXiH1 (U n)).1).mono fun _ hs ↦ by
          rw [value_domXiH1] at hs; rw [hs])
    have e2 : subintervalPair c d h₀ η ξ' =
        ∫ s in c..d, (h₀ s : ℂ) * (repFun P.L₀_lt_L (domEtaH1 (U n)).1 s * starRingEnd ℂ (ξ' s)) :=
      subintervalPair_def c d h₀ η ξ' ▸ intervalIntegral_congr_ae_sub hcd.le
        (Ioo_subset_Ioo hcI.1 hdI.2)
        ((value_ae_eq_repFun P.L₀_lt_L (domEtaH1 (U n)).1).mono fun _ hs ↦ by
          rw [value_domEtaH1] at hs; rw [hs])
    have e3 : subintervalPair c d (fun _ ↦ (1 : ℝ)) η ξ =
        ∫ s in c..d, ((1 : ℝ) : ℂ) *
          (repFun P.L₀_lt_L (domEtaH1 (U n)).1 s *
            starRingEnd ℂ (repFun P.L₀_lt_L (domXiH1 (U n)).1 s)) :=
      subintervalPair_def c d (fun _ ↦ 1) η ξ ▸ intervalIntegral_congr_ae_sub hcd.le
        (Ioo_subset_Ioo hcI.1 hdI.2)
        ((value_ae_eq_repFun P.L₀_lt_L (domEtaH1 (U n)).1).and
          (value_ae_eq_repFun P.L₀_lt_L (domXiH1 (U n)).1) |>.mono fun _ ⟨h1', h2'⟩ ↦ by
          rw [value_domEtaH1] at h1'; rw [value_domXiH1] at h2'; rw [h1', h2'])
    rw [e1, e2, e3]; exact eq_sub_of_add_eq hibp
  have hmain_eq :
      2 * (subintervalPair c d h₀ (c₂MulL P η) ψx).re -
        2 * (subintervalPair c d h₀ (c₂MulL P ξ) φx).re =
      (β * (((d - P.L₀ : ℝ) : ℂ) *
          (repFun P.L₀_lt_L (domEtaH1 (U n)).1 d *
            starRingEnd ℂ (repFun P.L₀_lt_L (domXiH1 (U n)).1 d)))).re -
        (β * (((c - P.L₀ : ℝ) : ℂ) *
          (repFun P.L₀_lt_L (domEtaH1 (U n)).1 c *
            starRingEnd ℂ (repFun P.L₀_lt_L (domXiH1 (U n)).1 c)))).re -
        (β * subintervalPair c d (fun _ ↦ (1 : ℝ)) η ξ).re +
        ((2 * (P.c₂ : ℂ)) * (starRingEnd ℂ ((-k) * α) * subintervalPair c d h₀ η Fψx)).re -
        ((2 * (P.c₂ : ℂ)) * (starRingEnd ℂ ((-k) * α) * subintervalPair c d h₀ ξ Fφx)).re := by
    rw [subintervalPair_c₂MulL_const hcd.le le_rfl hd3,
      subintervalPair_c₂MulL_const hcd.le le_rfl hd3, hp_ηψ, hp_ξφ]
    have hmul_re1 : 2 * ((P.c₂ : ℂ) * (k * subintervalPair c d h₀ η ξ' +
        starRingEnd ℂ ((-k) * α) * subintervalPair c d h₀ η Fψx)).re =
        (β * subintervalPair c d h₀ η ξ').re +
          ((2 * (P.c₂ : ℂ)) * (starRingEnd ℂ ((-k) * α) * subintervalPair c d h₀ η Fψx)).re := by
      have ha := congrArg Complex.re
        (show (2 : ℂ) * ((P.c₂ : ℂ) * (k * subintervalPair c d h₀ η ξ' +
            starRingEnd ℂ ((-k) * α) * subintervalPair c d h₀ η Fψx)) =
          β * subintervalPair c d h₀ η ξ' +
            (2 * (P.c₂ : ℂ)) * (starRingEnd ℂ ((-k) * α) * subintervalPair c d h₀ η Fψx) by
        dsimp [β]; push_cast; ring)
      simpa only [Complex.add_re, Complex.re_ofReal_mul, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num]
        using ha
    have hmul_re2 : 2 * ((P.c₂ : ℂ) * (k * subintervalPair c d h₀ ξ η' +
        starRingEnd ℂ ((-k) * α) * subintervalPair c d h₀ ξ Fφx)).re =
        -(β * subintervalPair c d h₀ η' ξ).re +
          ((2 * (P.c₂ : ℂ)) * (starRingEnd ℂ ((-k) * α) * subintervalPair c d h₀ ξ Fφx)).re := by
      have ha := congrArg Complex.re
        (show (2 : ℂ) * ((P.c₂ : ℂ) * (k * subintervalPair c d h₀ ξ η' +
            starRingEnd ℂ ((-k) * α) * subintervalPair c d h₀ ξ Fφx)) =
          (2 * (P.c₂ : ℂ)) * (k * subintervalPair c d h₀ ξ η') +
            (2 * (P.c₂ : ℂ)) * (starRingEnd ℂ ((-k) * α) * subintervalPair c d h₀ ξ Fφx) by ring)
      simp only [Complex.add_re] at ha
      rw [← show (2 * (P.c₂ : ℂ) * (k * subintervalPair c d h₀ ξ η')).re =
          -(β * subintervalPair c d h₀ η' ξ).re from hre_ξ]
      simpa only [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul] using ha
    have hcomb : (β * subintervalPair c d h₀ η ξ').re + (β * subintervalPair c d h₀ η' ξ).re =
        (β * (((d - P.L₀ : ℝ) : ℂ) *
          (repFun P.L₀_lt_L (domEtaH1 (U n)).1 d *
            starRingEnd ℂ (repFun P.L₀_lt_L (domXiH1 (U n)).1 d)))).re -
        (β * (((c - P.L₀ : ℝ) : ℂ) *
          (repFun P.L₀_lt_L (domEtaH1 (U n)).1 c *
            starRingEnd ℂ (repFun P.L₀_lt_L (domXiH1 (U n)).1 c)))).re -
        (β * subintervalPair c d (fun _ ↦ (1 : ℝ)) η ξ).re := by
      have h0 := congrArg (fun z ↦ (β * z).re) hibp'
      simp only [mul_add, mul_sub, Complex.add_re, Complex.sub_re] at h0; linarith
    linarith
  have hFφx_1 : ‖Fφx‖ ≤ 1 :=
    ((norm_derivIntervalL_le P.L₀ P.L F.φ.1).trans_eq
      ((Submodule.norm_coe F.φ).trans (congrArg norm (φProjL_apply P F).symm))).trans hFφ1.le
  have hFψx_1 : ‖Fψx‖ ≤ 1 :=
    ((norm_derivIntervalL_le P.L₀ P.L F.ψ.1).trans_eq
      ((Submodule.norm_coe F.ψ).trans (congrArg norm (ψProjL_apply P F).symm))).trans hFψ1.le
  have hη_sum : ‖repFun P.L₀_lt_L (domEtaH1 (U n)).1 d‖ ^ 2 +
      ‖repFun P.L₀_lt_L (domEtaH1 (U n)).1 c‖ ^ 2 ≤ Cη * |μ n| := by
    have hnn : 0 ≤ ‖repFun P.L₀_lt_L (domEtaH1 (U n)).1 d‖ ^ 2 +
        ‖repFun P.L₀_lt_L (domEtaH1 (U n)).1 c‖ ^ 2 := by positivity
    dsimp only [c, d]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn, abs_of_pos (h.abs_freq_pos n)]
      at hη_ev
    exact hη_ev
  have hξ_sum : ‖repFun P.L₀_lt_L (domXiH1 (U n)).1 d‖ ^ 2 +
      ‖repFun P.L₀_lt_L (domXiH1 (U n)).1 c‖ ^ 2 ≤ Cξ := by
    have hnn : 0 ≤ ‖repFun P.L₀_lt_L (domXiH1 (U n)).1 d‖ ^ 2 +
        ‖repFun P.L₀_lt_L (domXiH1 (U n)).1 c‖ ^ 2 +
        ‖repFun P.L₀_lt_L (deriv1H2 (domPsiH2 (U n))) d‖ ^ 2 +
        ‖repFun P.L₀_lt_L (deriv1H2 (domPsiH2 (U n))) c‖ ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, norm_one, mul_one] at hξ_ev
    linarith [sq_nonneg ‖repFun P.L₀_lt_L (deriv1H2 (domPsiH2 (U n))) d‖,
      sq_nonneg ‖repFun P.L₀_lt_L (deriv1H2 (domPsiH2 (U n))) c‖]
  have hsqrt_η_d : ‖repFun P.L₀_lt_L (domEtaH1 (U n)).1 d‖ ≤ Real.sqrt Cη * Real.sqrt |μ n| := by
    rw [← Real.sqrt_mul hCη_pos.le]
    exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖repFun P.L₀_lt_L (domEtaH1 (U n)).1 c‖])
  have hsqrt_η_c : ‖repFun P.L₀_lt_L (domEtaH1 (U n)).1 c‖ ≤ Real.sqrt Cη * Real.sqrt |μ n| := by
    rw [← Real.sqrt_mul hCη_pos.le]
    exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖repFun P.L₀_lt_L (domEtaH1 (U n)).1 d‖])
  have hsqrt_ξ_d : ‖repFun P.L₀_lt_L (domXiH1 (U n)).1 d‖ ≤ Real.sqrt Cξ :=
    Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖repFun P.L₀_lt_L (domXiH1 (U n)).1 c‖])
  have hsqrt_ξ_c : ‖repFun P.L₀_lt_L (domXiH1 (U n)).1 c‖ ≤ Real.sqrt Cξ :=
    Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖repFun P.L₀_lt_L (domXiH1 (U n)).1 d‖])
  have hinv_sqrt : |μ n|⁻¹ * Real.sqrt |μ n| = |μ n| ^ (-(1 / 2 : ℝ)) := by
    have hp := h.abs_freq_pos n
    rw [← Real.rpow_neg_one |μ n|, Real.sqrt_eq_rpow, ← Real.rpow_add hp]; norm_num
  have b_bd (x : ℝ) (hx : |x - P.L₀| ≤ Mh)
      (hηx : ‖repFun P.L₀_lt_L (domEtaH1 (U n)).1 x‖ ≤ Real.sqrt Cη * Real.sqrt |μ n|)
      (hξx : ‖repFun P.L₀_lt_L (domXiH1 (U n)).1 x‖ ≤ Real.sqrt Cξ) :
      |(β * (((x - P.L₀ : ℝ) : ℂ) *
        (repFun P.L₀_lt_L (domEtaH1 (U n)).1 x *
          starRingEnd ℂ (repFun P.L₀_lt_L (domXiH1 (U n)).1 x)))).re| ≤
      (2 * |P.c₂| * Mh * Real.sqrt Cη * Real.sqrt Cξ) * |μ n| ^ (-(1 / 2 : ℝ)) := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, hβ_norm, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      RCLike.norm_conj, ← hinv_sqrt]
    have hp1 := mul_le_mul hηx hξx (norm_nonneg _) (by positivity)
    have hp2 := mul_le_mul hx hp1 (by positivity) hMh0
    exact (mul_le_mul_of_nonneg_left hp2 (by positivity)).trans_eq (by ring)
  have b_d := b_bd d (by rw [abs_of_nonneg (sub_nonneg.mpr hdI.1)]) hsqrt_η_d hsqrt_ξ_d
  have b_c := b_bd c (by rw [abs_of_nonneg (sub_nonneg.mpr hcI.1)]; exact sub_le_sub_right hcd.le _)
    hsqrt_η_c hsqrt_ξ_c
  have b_int : |(β * subintervalPair c d (fun _ ↦ (1 : ℝ)) η ξ).re| ≤
      (2 * |P.c₂| * (M * M)) * |μ n|⁻¹ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, hβ_norm]
    have hp : ‖subintervalPair c d (fun _ ↦ (1 : ℝ)) η ξ‖ ≤ M * M := by
      refine (norm_subintervalPair_le_norms P.L₀_lt_L hcd.le hcI hdI measurable_const
        zero_le_one h1_abs η ξ).trans ?_
      rw [one_mul]
      exact mul_le_mul (hM n).2.2.2.2.2.1 (hM n).2.2.2.2.2.2.2 (norm_nonneg _) (by positivity)
    exact (mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq (by ring)
  have b_f1 : |((2 * (P.c₂ : ℂ)) * (starRingEnd ℂ ((-k) * α) * subintervalPair c d h₀ η Fψx)).re| ≤
      (2 * |P.c₂| * Mh * M) * |μ n|⁻¹ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      RCLike.norm_conj, neg_mul, norm_neg]
    have hp : ‖subintervalPair c d h₀ η Fψx‖ ≤ Mh * M := by
      refine (norm_subintervalPair_le_norms P.L₀_lt_L hcd.le hcI hdI hh₀_m hMh0 hh₀_abs η Fψx
        ).trans ?_
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (hM n).2.2.2.2.2.1 hMh0) hFψx_1 (norm_nonneg _)
        (by positivity)).trans_eq (mul_one _)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul hkα_le hp (norm_nonneg _) (by positivity))
      (by positivity)).trans_eq (by ring)
  have b_f2 : |((2 * (P.c₂ : ℂ)) * (starRingEnd ℂ ((-k) * α) * subintervalPair c d h₀ ξ Fφx)).re| ≤
      (2 * |P.c₂| * Mh * M) * |μ n|⁻¹ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      RCLike.norm_conj, neg_mul, norm_neg]
    have hp : ‖subintervalPair c d h₀ ξ Fφx‖ ≤ Mh * M := by
      refine (norm_subintervalPair_le_norms P.L₀_lt_L hcd.le hcI hdI hh₀_m hMh0 hh₀_abs ξ Fφx
        ).trans ?_
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (hM n).2.2.2.2.2.2.2 hMh0) hFφx_1
        (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul hkα_le hp (norm_nonneg _) (by positivity))
      (by positivity)).trans_eq (by ring)
  change |(2 * (subintervalPair c d h₀ (c₂MulL P η) ψx).re -
    2 * (subintervalPair c d h₀ (c₂MulL P ξ) φx).re)| ≤ _
  rw [hmain_eq]
  have t1 := abs_sub
    ((β * (((d - P.L₀ : ℝ) : ℂ) * (repFun P.L₀_lt_L (domEtaH1 (U n)).1 d *
      starRingEnd ℂ (repFun P.L₀_lt_L (domXiH1 (U n)).1 d)))).re -
     (β * (((c - P.L₀ : ℝ) : ℂ) * (repFun P.L₀_lt_L (domEtaH1 (U n)).1 c *
      starRingEnd ℂ (repFun P.L₀_lt_L (domXiH1 (U n)).1 c)))).re -
     (β * subintervalPair c d (fun _ ↦ (1 : ℝ)) η ξ).re +
     ((2 * (P.c₂ : ℂ)) * (starRingEnd ℂ ((-k) * α) * subintervalPair c d h₀ η Fψx)).re)
    (((2 * (P.c₂ : ℂ)) * (starRingEnd ℂ ((-k) * α) * subintervalPair c d h₀ ξ Fφx)).re)
  have t2 := abs_add_le
    ((β * (((d - P.L₀ : ℝ) : ℂ) * (repFun P.L₀_lt_L (domEtaH1 (U n)).1 d *
      starRingEnd ℂ (repFun P.L₀_lt_L (domXiH1 (U n)).1 d)))).re -
     (β * (((c - P.L₀ : ℝ) : ℂ) * (repFun P.L₀_lt_L (domEtaH1 (U n)).1 c *
      starRingEnd ℂ (repFun P.L₀_lt_L (domXiH1 (U n)).1 c)))).re -
     (β * subintervalPair c d (fun _ ↦ (1 : ℝ)) η ξ).re)
    (((2 * (P.c₂ : ℂ)) * (starRingEnd ℂ ((-k) * α) * subintervalPair c d h₀ η Fψx)).re)
  have t3 := abs_sub
    ((β * (((d - P.L₀ : ℝ) : ℂ) * (repFun P.L₀_lt_L (domEtaH1 (U n)).1 d *
      starRingEnd ℂ (repFun P.L₀_lt_L (domXiH1 (U n)).1 d)))).re -
     (β * (((c - P.L₀ : ℝ) : ℂ) * (repFun P.L₀_lt_L (domEtaH1 (U n)).1 c *
      starRingEnd ℂ (repFun P.L₀_lt_L (domXiH1 (U n)).1 c)))).re)
    ((β * subintervalPair c d (fun _ ↦ (1 : ℝ)) η ξ).re)
  have t4 := abs_sub
    ((β * (((d - P.L₀ : ℝ) : ℂ) * (repFun P.L₀_lt_L (domEtaH1 (U n)).1 d *
      starRingEnd ℂ (repFun P.L₀_lt_L (domXiH1 (U n)).1 d)))).re)
    ((β * (((c - P.L₀ : ℝ) : ℂ) * (repFun P.L₀_lt_L (domEtaH1 (U n)).1 c *
      starRingEnd ℂ (repFun P.L₀_lt_L (domXiH1 (U n)).1 c)))).re)
  dsimp only [K₁, K₂]; linarith

private lemma rightEnergy_weighted_abs_le {P : TransmissionCoefficients} {m d Cw : ℝ}
    (hmd : m ≤ d) (hm : m ∈ Icc P.L₀ P.L) (hd : d ∈ Icc P.L₀ P.L)
    {w : ℝ → ℝ} (hwc : ContinuousOn w (Icc m d)) (hw : ∀ x ∈ Icc m d, |w x| ≤ Cw)
    (η φx ξ ψx : L2Interval P.L₀ P.L) :
    |∫ x in m..d, w x * (‖η x‖ ^ 2 + P.a₂ * ‖φx x‖ ^ 2 + ‖ξ x‖ ^ 2 + ‖ψx x‖ ^ 2)| ≤
      Cw * ((∫ x in m..d, ‖η x‖ ^ 2) + P.a₂ * (∫ x in m..d, ‖φx x‖ ^ 2) +
        (∫ x in m..d, ‖ξ x‖ ^ 2) + (∫ x in m..d, ‖ψx x‖ ^ 2)) := by
  have ha2_nn := P.a₂_pos.le
  have hi_e : IntervalIntegrable
      (fun x ↦ ‖η x‖ ^ 2 + P.a₂ * ‖φx x‖ ^ 2 + ‖ξ x‖ ^ 2 + ‖ψx x‖ ^ 2) volume m d :=
    (((intervalIntegrable_norm_sq_sub P.L₀_lt_L hm hd η).add
      ((intervalIntegrable_norm_sq_sub P.L₀_lt_L hm hd φx).const_mul _)).add
      (intervalIntegrable_norm_sq_sub P.L₀_lt_L hm hd ξ)).add
      (intervalIntegrable_norm_sq_sub P.L₀_lt_L hm hd ψx)
  have hmono :
      ‖∫ x in m..d, w x * (‖η x‖ ^ 2 + P.a₂ * ‖φx x‖ ^ 2 + ‖ξ x‖ ^ 2 + ‖ψx x‖ ^ 2)‖ ≤
        ∫ x in m..d, Cw * (‖η x‖ ^ 2 + P.a₂ * ‖φx x‖ ^ 2 + ‖ξ x‖ ^ 2 + ‖ψx x‖ ^ 2) := by
    refine (intervalIntegral.norm_integral_le_integral_norm hmd).trans ?_
    refine intervalIntegral.integral_mono_on hmd
      (hi_e.continuousOn_mul (by rw [uIcc_of_le hmd]; exact hwc)).norm
      (hi_e.const_mul Cw) fun x hx ↦ ?_
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ ‖η x‖ ^ 2 + P.a₂ * ‖φx x‖ ^ 2 + ‖ξ x‖ ^ 2 + ‖ψx x‖ ^ 2)]
    exact mul_le_mul_of_nonneg_right (hw x hx) (by positivity)
  have hsplit : ∫ x in m..d, ‖η x‖ ^ 2 + P.a₂ * ‖φx x‖ ^ 2 + ‖ξ x‖ ^ 2 + ‖ψx x‖ ^ 2 =
      (∫ x in m..d, ‖η x‖ ^ 2) + P.a₂ * (∫ x in m..d, ‖φx x‖ ^ 2) +
        (∫ x in m..d, ‖ξ x‖ ^ 2) + (∫ x in m..d, ‖ψx x‖ ^ 2) := by
    have i1 := intervalIntegrable_norm_sq_sub P.L₀_lt_L hm hd η
    have i2 := (intervalIntegrable_norm_sq_sub P.L₀_lt_L hm hd φx).const_mul P.a₂
    have i3 := intervalIntegrable_norm_sq_sub P.L₀_lt_L hm hd ξ
    have i4 := intervalIntegrable_norm_sq_sub P.L₀_lt_L hm hd ψx
    rw [intervalIntegral.integral_add ((i1.add i2).add i3) i4,
      intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
      intervalIntegral.integral_const_mul]
  rwa [Real.norm_eq_abs, intervalIntegral.integral_const_mul, hsplit] at hmono

private lemma rightEnergy_middle_combined_bound {c₂_abs Cw a₁ a₂ eψ eξ dψ dξ Iηφ Iξ Iψ extra : ℝ}
    (hc₂ : 0 < c₂_abs) (hCw : 0 ≤ Cw) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hex : 0 ≤ extra)
    (hψ : Iψ ≤ a₁ * a₂ / c₂_abs * eψ + dψ) (hξ : Iξ ≤ 3 * a₁ * a₂ / c₂_abs * eξ + dξ) :
    Cw * (Iηφ + Iξ + Iψ) ≤
      4 / c₂_abs * Cw * a₁ * a₂ * ((1 / 4) * (eψ + 3 * eξ) + extra) + Cw * (Iηφ + dψ + dξ) := by
  have h1 : Iηφ + Iξ + Iψ ≤ (a₁ * a₂ / c₂_abs) * (eψ + 3 * eξ) + (Iηφ + dψ + dξ) := by
    calc Iηφ + Iξ + Iψ
        ≤ Iηφ + (3 * a₁ * a₂ / c₂_abs * eξ + dξ) + (a₁ * a₂ / c₂_abs * eψ + dψ) := by
          linarith [hψ, hξ]
      _ = (a₁ * a₂ / c₂_abs) * (eψ + 3 * eξ) + (Iηφ + dψ + dξ) := by ring
  have h2 : Cw * (Iηφ + Iξ + Iψ) ≤
      Cw * ((a₁ * a₂ / c₂_abs) * (eψ + 3 * eξ)) + Cw * (Iηφ + dψ + dξ) :=
    (mul_le_mul_of_nonneg_left h1 hCw).trans_eq (mul_add _ _ _)
  have hprod_nn : 0 ≤ 4 / c₂_abs * Cw * a₁ * a₂ := by positivity
  have h14 : (1 / 4 : ℝ) * (eψ + 3 * eξ) ≤ (1 / 4) * (eψ + 3 * eξ) + extra := by linarith
  have heq : 4 / c₂_abs * Cw * a₁ * a₂ * ((1 / 4 : ℝ) * (eψ + 3 * eξ)) =
      Cw * ((a₁ * a₂ / c₂_abs) * (eψ + 3 * eξ)) := by
    have hne : c₂_abs ≠ 0 := hc₂.ne'; field_simp
  calc Cw * (Iηφ + Iξ + Iψ)
      ≤ Cw * ((a₁ * a₂ / c₂_abs) * (eψ + 3 * eξ)) + Cw * (Iηφ + dψ + dξ) := h2
    _ = 4 / c₂_abs * Cw * a₁ * a₂ * ((1 / 4 : ℝ) * (eψ + 3 * eξ)) + Cw * (Iηφ + dψ + dξ) := by
        rw [heq]
    _ ≤ 4 / c₂_abs * Cw * a₁ * a₂ * ((1 / 4) * (eψ + 3 * eξ) + extra) +
          Cw * (Iηφ + dψ + dξ) :=
        add_le_add (mul_le_mul_of_nonneg_left h14 hprod_nn) le_rfl

private lemma re_ofReal_mul_abs_le {c : ℝ} (z : ℂ) :
    |(2 : ℝ) * ((c : ℂ) * z).re| ≤ 2 * |c| * |z.re| := by
  rw [Complex.re_ofReal_mul, ← mul_assoc, abs_mul, abs_mul, abs_of_pos two_pos]

private lemma middle_eta_phi_inv_isLittleO {P : TransmissionCoefficients} {ℓ : ℝ} {μ : ℕ → ℝ}
    {U : ℕ → (systemOperator P).domain} (h : FreqResolventSeq P ℓ μ U) {δ : ℝ}
    (hδ : ValidCutoffStep P δ) :
    let m := P.β₂ + 3 * δ
    let d := P.β₃ - 2 * δ
    (fun n ↦ ∫ x in m..d, ‖(U n).1.η x‖ ^ 2) =o[atTop] (fun n ↦ |μ n| ^ (-ℓ)) ∧
    (fun n ↦ ∫ x in m..d, ‖derivIntervalL P.L₀ P.L (U n).1.φ.1 x‖ ^ 2) =o[atTop]
      (fun n ↦ |μ n| ^ (-min ℓ (ℓ / 2 + 1))) ∧
    (fun n ↦ |μ n|⁻¹ * ∫ x in m..d, ‖(U n).1.η x‖ ^ 2 +
      P.a₂ * ‖derivIntervalL P.L₀ P.L (U n).1.φ.1 x‖ ^ 2) =o[atTop]
      (fun n ↦ |μ n| ^ (-min (ℓ / 2) (ℓ / 4 + 1 / 2))) := by
  let m := P.β₂ + 3 * δ; let d := P.β₃ - 2 * δ
  have hm_lt_d : m < d := hδ.add_three_lt_sub_two
  have hd_lt_3 : d < P.β₃ := hδ.sub_two_lt_sub_one.trans hδ.sub_one_lt_β₃
  have hmI : m ∈ Icc P.L₀ P.L := ⟨(P.L₀_lt_β₁.trans hδ.β₁_lt_add_three).le,
    (hm_lt_d.trans (hd_lt_3.trans (P.β₃_lt_β₄.trans P.β₄_lt_L))).le⟩
  have hdI : d ∈ Icc P.L₀ P.L :=
    ⟨hmI.1.trans hm_lt_d.le, (hd_lt_3.trans (P.β₃_lt_β₄.trans P.β₄_lt_L)).le⟩
  have hη_md_o : (fun n ↦ ∫ x in m..d, ‖(U n).1.η x‖ ^ 2) =o[atTop] fun n ↦ |μ n| ^ (-ℓ) :=
    h.isLittleO_rpow_of_le (Eventually.of_forall fun n ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (intervalIntegral.integral_nonneg hm_lt_d.le
        fun _ _ ↦ sq_nonneg _)]
      exact intervalIntegral_norm_sq_mono P.L₀_lt_L (P.L₀_lt_β₁.trans P.β₁_lt_β₂).le
        (by linarith [hδ.pos]) hm_lt_d.le (hd_lt_3.trans P.β₃_lt_β₄).le P.β₄_lt_L.le _)
      (eta_damping_isLittleO h)
  have hφ_md_o : (fun n ↦ ∫ x in m..d, ‖derivIntervalL P.L₀ P.L (U n).1.φ.1 x‖ ^ 2) =o[atTop]
      fun n ↦ |μ n| ^ (-min ℓ (ℓ / 2 + 1)) :=
    h.isLittleO_rpow_of_le (Eventually.of_forall fun n ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (intervalIntegral.integral_nonneg hm_lt_d.le
        fun _ _ ↦ sq_nonneg _)]
      exact intervalIntegral_norm_sq_mono P.L₀_lt_L
        ((P.L₀_lt_β₁.trans P.β₁_lt_β₂).trans hδ.β₂_lt_add_one).le
        (by linarith [hδ.pos]) hm_lt_d.le (hd_lt_3.trans hδ.β₃_lt_β₄_sub_one).le
        (hδ.β₄_sub_one_lt_β₄.trans P.β₄_lt_L).le _)
      (deriv_phi_cutoff_isLittleO h hδ)
  refine ⟨hη_md_o, hφ_md_o, ?_⟩
  have hinv_t : (fun n ↦ |μ n|⁻¹) =O[atTop] fun n ↦ |μ n| ^ (-(1 : ℝ)) :=
    Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (abs_nonneg _)),
        abs_of_nonneg (h.rpow_abs_pos (-1) n).le, one_mul, Real.rpow_neg_one])
  have hle1 : -1 + -ℓ ≤ -min (ℓ / 2) (ℓ / 4 + 1 / 2) := by
    have := min_le_right (ℓ / 2) (ℓ / 4 + 1 / 2); linarith [h.nonneg_ord]
  have hle2 : -1 + -min ℓ (ℓ / 2 + 1) ≤ -min (ℓ / 2) (ℓ / 4 + 1 / 2) := by
    linarith [min_ord_le_one_add_min h.nonneg_ord]
  have hm1 : (fun n ↦ |μ n|⁻¹ * ∫ x in m..d, ‖(U n).1.η x‖ ^ 2) =o[atTop]
      fun n ↦ |μ n| ^ (-min (ℓ / 2) (ℓ / 4 + 1 / 2)) := by
    refine h.isLittleO_rpow_mono hle1 ?_
    exact (hinv_t.mul_isLittleO hη_md_o).congr_right fun n ↦ by
      rw [← Real.rpow_add (h.abs_freq_pos n)]
  have hm2 : (fun n ↦ |μ n|⁻¹ * ∫ x in m..d, ‖derivIntervalL P.L₀ P.L (U n).1.φ.1 x‖ ^ 2)
      =o[atTop] fun n ↦ |μ n| ^ (-min (ℓ / 2) (ℓ / 4 + 1 / 2)) := by
    refine h.isLittleO_rpow_mono hle2 ?_
    exact (hinv_t.mul_isLittleO hφ_md_o).congr_right fun n ↦ by
      rw [← Real.rpow_add (h.abs_freq_pos n)]
  have hadd_eq : (fun n ↦ |μ n|⁻¹ * ∫ x in m..d, ‖(U n).1.η x‖ ^ 2 +
      P.a₂ * ‖derivIntervalL P.L₀ P.L (U n).1.φ.1 x‖ ^ 2) =
      (fun n ↦ |μ n|⁻¹ * (∫ x in m..d, ‖(U n).1.η x‖ ^ 2) +
        P.a₂ * (|μ n|⁻¹ * ∫ x in m..d, ‖derivIntervalL P.L₀ P.L (U n).1.φ.1 x‖ ^ 2)) := by
    ext n
    rw [intervalIntegral.integral_add (intervalIntegrable_norm_sq_sub P.L₀_lt_L hmI hdI _)
        ((intervalIntegrable_norm_sq_sub P.L₀_lt_L hmI hdI _).const_mul _),
      intervalIntegral.integral_const_mul]; ring
  rw [hadd_eq]; exact hm1.add (hm2.const_mul_left P.a₂)

end CutoffAndPairHelpers

section ExteriorRightSubintervalEstimates
variable {P : TransmissionCoefficients} {ℓ : ℝ} {μ : ℕ → ℝ} {U : ℕ → (systemOperator P).domain}

/-- Exterior left-adjacent right-subinterval energy estimate on `(L₀, β₂ + 3δ)`
(`\label{lemme7}`, (4.58)). -/
theorem right_energy_left_boundary_asymptotic (h : FreqResolventSeq P ℓ μ U) {δ : ℝ}
    (hδ : ValidCutoffStep P δ) :
    let K₁ : ℝ := (4 / |P.c₂|) * (1 + (P.β₃ - 2 * δ - P.L₀) * cutoff4DerivMax P δ)
    ∃ ε₁ ε₂ : ℕ → ℝ, (∀ n, 0 ≤ ε₁ n) ∧
      (ε₁ =o[atTop] fun n ↦ |μ n| ^ (-min (ℓ / 2) (ℓ / 4 + 1 / 2))) ∧
      Tendsto ε₂ atTop (𝓝 0) ∧
      ∀ n,
        (∫ x in P.L₀..(P.β₂ + 3 * δ), ‖(U n).1.η x‖ ^ 2 +
          P.a₂ * ‖derivIntervalL P.L₀ P.L (U n).1.φ.1 x‖ ^ 2 +
          ‖(U n).1.ξ x‖ ^ 2 + ‖derivIntervalL P.L₀ P.L (U n).1.ψ.1 x‖ ^ 2) ≤
        K₁ * |P.a₂ - 1| * |μ n| * ε₁ n + ε₂ n := by
  let a := P.L₀; let b₁ := P.β₁; let b₂ := P.β₂; let m := P.β₂ + 3 * δ
  let d := P.β₃ - 2 * δ; let b₃ := P.β₃; let b₄ := P.β₄
  have hm_lt_d : m < d := hδ.add_three_lt_sub_two
  have h1_lt_m : b₁ < m := hδ.β₁_lt_add_three
  have hd_lt_3 : d < b₃ := hδ.sub_two_lt_sub_one.trans hδ.sub_one_lt_β₃
  have h2_lt_m : b₂ < m := by linarith [hδ.pos]
  have hd_lt_L : d < P.L := hd_lt_3.trans (P.β₃_lt_β₄.trans P.β₄_lt_L)
  have haI : a ∈ Icc P.L₀ P.L := left_mem_Icc.mpr P.L₀_lt_L.le
  have hb₁I : b₁ ∈ Icc P.L₀ P.L :=
    ⟨P.L₀_lt_β₁.le, (P.β₁_lt_β₂.trans (P.β₂_lt_β₃.trans (P.β₃_lt_β₄.trans P.β₄_lt_L))).le⟩
  have hb₂I : b₂ ∈ Icc P.L₀ P.L :=
    ⟨(P.L₀_lt_β₁.trans P.β₁_lt_β₂).le, (P.β₂_lt_β₃.trans (P.β₃_lt_β₄.trans P.β₄_lt_L)).le⟩
  have hmI : m ∈ Icc P.L₀ P.L := ⟨(P.L₀_lt_β₁.trans h1_lt_m).le, (hm_lt_d.trans hd_lt_L).le⟩
  have hdI : d ∈ Icc P.L₀ P.L := ⟨hmI.1.trans hm_lt_d.le, hd_lt_L.le⟩
  have hLI : P.L ∈ Icc P.L₀ P.L := right_mem_Icc.mpr P.L₀_lt_L.le
  let hM : ℝ → ℝ := fun x ↦ (x - P.L₀) * cutoffTheta4 P δ x
  let hM' : ℝ → ℝ := fun x ↦ cutoffTheta4 P δ x + (x - P.L₀) * cutoffTheta4Deriv P δ x
  have hhM : ∀ s ∈ Icc P.L₀ P.L, HasDerivAt hM (hM' s) s := fun s _ ↦
    hasDerivAt_linear_mul_cutoff4 P hδ s
  have hhM'_c : Continuous hM' :=
    (continuous_cutoff4 P hδ).add
      ((continuous_id'.sub continuous_const).mul (continuous_cutoff4Deriv P δ))
  have hL0_z : hM P.L₀ = 0 := by simp [hM]
  have hL_z : hM P.L = 0 := by simp only [hM, cutoff4_of_ge P hδ hd_lt_L.le, mul_zero]
  have hid := right_multiplier_identity_isLittleO h hhM hhM'_c.continuousOn hL0_z hL_z
  have h_id_t : Tendsto (fun n ↦
      |(∫ x in P.L₀..P.L, hM' x * (‖(U n).1.η x‖ ^ 2 +
        P.a₂ * ‖derivIntervalL P.L₀ P.L (U n).1.φ.1 x‖ ^ 2 +
        ‖(U n).1.ξ x‖ ^ 2 + ‖derivIntervalL P.L₀ P.L (U n).1.ψ.1 x‖ ^ 2)) +
      2 * (subintervalPair P.L₀ P.L hM (c₂MulL P (U n).1.ξ)
        (derivIntervalL P.L₀ P.L (U n).1.φ.1)).re +
      2 * (subintervalPair P.L₀ P.L hM (d₂MulL P (U n).1.η)
        (derivIntervalL P.L₀ P.L (U n).1.φ.1)).re -
      2 * (subintervalPair P.L₀ P.L hM (c₂MulL P (U n).1.η)
        (derivIntervalL P.L₀ P.L (U n).1.ψ.1)).re|) atTop (𝓝 0) :=
    h.tendsto_zero_of_isLittleO_rpow_nonpos (neg_nonpos.mpr h.nonneg_ord)
      (by simpa [isLittleO_norm_left] using hid)
  let Mh : ℝ := d - P.L₀
  have hMh0 : 0 ≤ Mh := sub_nonneg.mpr hdI.1
  have hhM_m : Measurable hM :=
    ((continuous_id'.sub continuous_const).mul (continuous_cutoff4 P hδ)).measurable
  have hhM_bd : ∀ s ∈ Ioo b₂ d, |hM s| ≤ Mh := fun s hs ↦ by
    have hs1 : 0 ≤ s - P.L₀ := sub_nonneg.mpr (hb₂I.1.trans hs.1.le)
    have h4 := cutoff4_nonneg_le_one P δ s
    rw [abs_of_nonneg (mul_nonneg hs1 h4.1)]
    exact (mul_le_of_le_one_right hs1 h4.2).trans (sub_le_sub_right hs.2.le P.L₀)
  have hhM_bdI : ∀ s ∈ Icc P.L₀ P.L, |hM s| ≤ P.L - P.L₀ := fun s hs ↦ by
    have hs1 : 0 ≤ s - P.L₀ := sub_nonneg.mpr hs.1
    have h4 := cutoff4_nonneg_le_one P δ s
    rw [abs_of_nonneg (mul_nonneg hs1 h4.1)]
    exact (mul_le_of_le_one_right hs1 h4.2).trans (sub_le_sub_right hs.2 P.L₀)
  have hmd_bd : ∀ s ∈ Ioo m d, |hM s| ≤ Mh := fun s hs ↦ hhM_bd s ⟨h2_lt_m.trans hs.1, hs.2⟩
  have hcr1 := cutoff_xi_phi_cross_tendsto h hδ hm_lt_d.le (by linarith [hδ.pos])
    (by linarith [hδ.lt_right, hδ.pos]) hhM_m hMh0 hmd_bd
  have hcr2 := cutoff_eta_phi_cross_tendsto h (h2_lt_m.trans hm_lt_d).le le_rfl
    (by linarith [hd_lt_3, P.β₃_lt_β₄]) hhM_m hMh0 hhM_bd
  have hcr3 := cutoff_eta_psi_cross_tendsto h hm_lt_d.le (by linarith [hδ.pos])
    (by linarith [hd_lt_3, P.β₃_lt_β₄]) hhM_m hMh0 hmd_bd
  have hcr_ibp := interface_cross_ibp_tendsto h hδ
  obtain ⟨εψ, δψ, hεψ_nn, hεψ_o, hδψ_t, hψ_bd⟩ := deriv_psi_cutoff_asymptotic h hδ
  obtain ⟨εξ, δξ, hεξ_nn, hεξ_o, hδξ_t, hξ_bd⟩ := xi_cutoff_asymptotic h hδ
  obtain ⟨hη_md_o, hφ_md_o, hmd_ηφ_o⟩ := middle_eta_phi_inv_isLittleO h hδ
  let Cw : ℝ := 1 + (d - P.L₀) * cutoff4DerivMax P δ
  have hCw_nn : 0 ≤ Cw := by have := cutoff4DerivMax_nonneg P δ; positivity
  let ε₁ : ℕ → ℝ := fun n ↦
    (1 / 4) * (εψ n + 3 * εξ n) +
      |P.c₂| / 4 * (|μ n|⁻¹ * (∫ x in m..d, ‖(U n).1.η x‖ ^ 2 +
        P.a₂ * ‖derivIntervalL P.L₀ P.L (U n).1.φ.1 x‖ ^ 2))
  have hε₁_nn : ∀ n, 0 ≤ ε₁ n := fun n ↦ by
    have hi : 0 ≤ ∫ x in m..d, ‖(U n).1.η x‖ ^ 2 +
        P.a₂ * ‖derivIntervalL P.L₀ P.L (U n).1.φ.1 x‖ ^ 2 :=
      intervalIntegral.integral_nonneg hm_lt_d.le fun _ _ ↦ by
        have := P.a₂_pos.le; positivity
    have := hεψ_nn n; have := hεξ_nn n; positivity
  have hε₁_o : ε₁ =o[atTop] fun n ↦ |μ n| ^ (-min (ℓ / 2) (ℓ / 4 + 1 / 2)) :=
    (((hεψ_o.add (hεξ_o.const_mul_left 3)).const_mul_left (1 / 4)).add
      (hmd_ηφ_o.const_mul_left (|P.c₂| / 4)))
  have hη_md_t : Tendsto (fun n ↦ ∫ x in m..d, ‖(U n).1.η x‖ ^ 2) atTop (𝓝 0) :=
    h.tendsto_zero_of_isLittleO_rpow_nonpos (neg_nonpos.mpr h.nonneg_ord) hη_md_o
  have hφ_md_t : Tendsto (fun n ↦ P.a₂ * ∫ x in m..d, ‖derivIntervalL P.L₀ P.L (U n).1.φ.1 x‖ ^ 2)
      atTop (𝓝 0) := by
    have ht0 : Tendsto (fun n ↦ ∫ x in m..d, ‖derivIntervalL P.L₀ P.L (U n).1.φ.1 x‖ ^ 2)
        atTop (𝓝 0) :=
      h.tendsto_zero_of_isLittleO_rpow_nonpos
        (neg_nonpos.mpr (le_min h.nonneg_ord (by linarith [h.nonneg_ord]))) hφ_md_o
    simpa only [mul_zero] using ht0.const_mul P.a₂
  have hc₂_pos : 0 < |P.c₂| := abs_pos.mpr P.c₂_ne_zero
  let rem : ℕ → ℝ := fun n ↦
    |((∫ x in P.L₀..P.L, hM' x * (‖(U n).1.η x‖ ^ 2 +
          P.a₂ * ‖derivIntervalL P.L₀ P.L (U n).1.φ.1 x‖ ^ 2 +
          ‖(U n).1.ξ x‖ ^ 2 + ‖derivIntervalL P.L₀ P.L (U n).1.ψ.1 x‖ ^ 2)) +
        2 * (subintervalPair P.L₀ P.L hM (c₂MulL P (U n).1.ξ)
          (derivIntervalL P.L₀ P.L (U n).1.φ.1)).re +
        2 * (subintervalPair P.L₀ P.L hM (d₂MulL P (U n).1.η)
          (derivIntervalL P.L₀ P.L (U n).1.φ.1)).re -
        2 * (subintervalPair P.L₀ P.L hM (c₂MulL P (U n).1.η)
          (derivIntervalL P.L₀ P.L (U n).1.ψ.1)).re)| +
    Cw * ((∫ x in m..d, ‖(U n).1.η x‖ ^ 2) +
      P.a₂ * (∫ x in m..d, ‖derivIntervalL P.L₀ P.L (U n).1.φ.1 x‖ ^ 2) + δψ n + δξ n) +
    2 * |P.c₂| * |(subintervalPair m d hM (U n).1.ξ (derivIntervalL P.L₀ P.L (U n).1.φ.1)).re| +
    2 * P.d₂ * |(subintervalPair b₂ d hM (U n).1.η (derivIntervalL P.L₀ P.L (U n).1.φ.1)).re| +
    2 * |P.c₂| * |(subintervalPair m d hM (U n).1.η (derivIntervalL P.L₀ P.L (U n).1.ψ.1)).re| +
    |2 * (subintervalPair b₁ m (fun x ↦ x - P.L₀)
        (c₂MulL P (U n).1.η) (derivIntervalL P.L₀ P.L (U n).1.ψ.1)).re -
      2 * (subintervalPair b₁ m (fun x ↦ x - P.L₀)
        (c₂MulL P (U n).1.ξ) (derivIntervalL P.L₀ P.L (U n).1.φ.1)).re|
  have hrem_t : Tendsto rem atTop (𝓝 0) := by
    have h4sum := (((hη_md_t.add hφ_md_t).add hδψ_t).add hδξ_t).const_mul Cw
    simpa only [add_zero, mul_zero] using
      (((((h_id_t.add h4sum).add (hcr1.const_mul (2 * |P.c₂|))).add
        (hcr2.const_mul (2 * P.d₂))).add (hcr3.const_mul (2 * |P.c₂|))).add hcr_ibp)
  refine ⟨ε₁, rem, hε₁_nn, hε₁_o, hrem_t, fun n ↦ ?_⟩
  let η := (U n).1.η; let ξ := (U n).1.ξ
  let φx := derivIntervalL P.L₀ P.L (U n).1.φ.1
  let ψx := derivIntervalL P.L₀ P.L (U n).1.ψ.1
  have hE_1 :
      ∫ x in P.L₀..P.L, hM' x * (‖η x‖ ^ 2 + P.a₂ * ‖φx x‖ ^ 2 + ‖ξ x‖ ^ 2 + ‖ψx x‖ ^ 2) =
        (∫ x in P.L₀..m, ‖η x‖ ^ 2 + P.a₂ * ‖φx x‖ ^ 2 + ‖ξ x‖ ^ 2 + ‖ψx x‖ ^ 2) +
        (∫ x in m..d, hM' x * (‖η x‖ ^ 2 + P.a₂ * ‖φx x‖ ^ 2 + ‖ξ x‖ ^ 2 + ‖ψx x‖ ^ 2)) := by
    have hs1 := intervalIntegral_energy_right_add_split hdI.1 hdI.2 haI hdI hLI
      hhM'_c.continuousOn (U n).1
    have hs2 := intervalIntegral_energy_right_add_split hmI.1 hm_lt_d.le haI hmI hdI
      (hhM'_c.continuousOn.mono (Icc_subset_Icc le_rfl hdI.2)) (U n).1
    have hleft :
        ∫ x in P.L₀..m, hM' x * (‖η x‖ ^ 2 + P.a₂ * ‖φx x‖ ^ 2 + ‖ξ x‖ ^ 2 + ‖ψx x‖ ^ 2) =
          ∫ x in P.L₀..m, ‖η x‖ ^ 2 + P.a₂ * ‖φx x‖ ^ 2 + ‖ξ x‖ ^ 2 + ‖ψx x‖ ^ 2 :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hmI.1] at hs; dsimp only [hM']
        rw [cutoff4_of_le P hδ hs.2, cutoff4Deriv_of_le P hδ hs.2, mul_zero, add_zero, one_mul]
    have hright :
        ∫ x in d..P.L, hM' x * (‖η x‖ ^ 2 + P.a₂ * ‖φx x‖ ^ 2 + ‖ξ x‖ ^ 2 + ‖ψx x‖ ^ 2) = 0 :=
      (intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hdI.2] at hs; dsimp only [hM']
        rw [cutoff4_of_ge P hδ hs.1, cutoff4Deriv_of_ge P hδ hs.1, mul_zero, add_zero,
          zero_mul]).trans intervalIntegral.integral_zero
    rw [hs1, hs2, hleft, hright, add_zero]
  have hM'_le : ∀ x ∈ Icc m d, |hM' x| ≤ Cw := fun x hx ↦ by
    have hxL : x ∈ Icc P.L₀ P.L := ⟨hmI.1.trans hx.1, hx.2.trans hdI.2⟩
    have h4 := cutoff4_nonneg_le_one P δ x
    have h1 : |cutoffTheta4 P δ x| ≤ 1 := by rw [abs_of_nonneg h4.1]; exact h4.2
    have h2 : |x - P.L₀| ≤ d - P.L₀ := by
      rw [abs_of_nonneg (sub_nonneg.mpr hxL.1)]; exact sub_le_sub_right hx.2 P.L₀
    exact (abs_add_le _ _).trans
      (add_le_add h1 ((abs_mul _ _).trans_le
        (mul_le_mul h2 (abs_cutoffTheta4Deriv_le P δ hxL) (abs_nonneg _) hMh0)))
  have hmd_abs := rightEnergy_weighted_abs_le hm_lt_d.le hmI hdI
    hhM'_c.continuousOn hM'_le η φx ξ ψx
  have hψ_m : ∫ x in m..d, ‖ψx x‖ ^ 2 ≤ (|P.a₂ - 1| * |μ n| / |P.c₂|) * εψ n + δψ n :=
    (intervalIntegral_norm_sq_mono P.L₀_lt_L
      ((P.L₀_lt_β₁.trans P.β₁_lt_β₂).trans hδ.β₂_lt_add_one |>.trans hδ.add_one_lt_add_two).le
      hδ.add_two_lt_add_three.le hm_lt_d.le hδ.sub_two_lt_sub_one.le
      (hδ.sub_one_lt_β₃.trans (P.β₃_lt_β₄.trans P.β₄_lt_L)).le ψx).trans (hψ_bd n)
  have hξ_m : ∫ x in m..d, ‖ξ x‖ ^ 2 ≤ (3 * |P.a₂ - 1| * |μ n| / |P.c₂|) * εξ n + δξ n := hξ_bd n
  have hhi_nn : 0 ≤ (|P.c₂| / 4) * (|μ n|⁻¹ * (∫ x in m..d, ‖η x‖ ^ 2 + P.a₂ * ‖φx x‖ ^ 2)) :=
    mul_nonneg (by positivity) (mul_nonneg (inv_nonneg.mpr (abs_nonneg _))
      (intervalIntegral.integral_nonneg hm_lt_d.le fun _ _ ↦ by
        have := P.a₂_pos.le; positivity))
  have hmd_bound :
      |∫ x in m..d, hM' x * (‖η x‖ ^ 2 + P.a₂ * ‖φx x‖ ^ 2 + ‖ξ x‖ ^ 2 + ‖ψx x‖ ^ 2)| ≤
        4 / |P.c₂| * Cw * |P.a₂ - 1| * |μ n| * ε₁ n +
          Cw * ((∫ x in m..d, ‖η x‖ ^ 2) + P.a₂ * (∫ x in m..d, ‖φx x‖ ^ 2) + δψ n + δξ n) :=
    hmd_abs.trans (rightEnergy_middle_combined_bound
      (Iηφ := (∫ x in m..d, ‖η x‖ ^ 2) + P.a₂ * (∫ x in m..d, ‖φx x‖ ^ 2))
      (extra := (|P.c₂| / 4) * (|μ n|⁻¹ * (∫ x in m..d, ‖η x‖ ^ 2 + P.a₂ * ‖φx x‖ ^ 2)))
      hc₂_pos hCw_nn (abs_nonneg _) (abs_nonneg _) hhi_nn hψ_m hξ_m)
  have hc2_eq_m (f g : L2Interval P.L₀ P.L) :
      subintervalPair P.L₀ P.L hM (c₂MulL P f) g =
        subintervalPair b₁ m (fun x ↦ x - P.L₀) (c₂MulL P f) g +
          (P.c₂ : ℂ) * subintervalPair m d hM f g := by
    rw [subintervalPair_add_adjacent P.L₀_lt_L P.L₀_lt_β₁.le
        ((h1_lt_m.trans hm_lt_d).trans hd_lt_L).le haI hb₁I hLI hhM_m hhM_bdI,
      subintervalPair_c₂MulL_zero_of_le P.L₀_lt_β₁.le haI hb₁I le_rfl, zero_add,
      subintervalPair_add_adjacent P.L₀_lt_L h1_lt_m.le (hm_lt_d.trans hd_lt_L).le hb₁I hmI hLI
        hhM_m (fun s hs ↦ hhM_bdI s ⟨hb₁I.1.trans hs.1, hs.2⟩),
      subintervalPair_add_adjacent P.L₀_lt_L hm_lt_d.le hd_lt_L.le hmI hdI hLI hhM_m
        (fun s hs ↦ hhM_bdI s ⟨hmI.1.trans hs.1, hs.2⟩),
      subintervalPair_zero_of_eqOn hd_lt_L.le
        (fun s hs ↦ by dsimp only [hM]; rw [cutoff4_of_ge P hδ hs.1.le, mul_zero]),
      add_zero,
      subintervalPair_c₂MulL_const hm_lt_d.le (P.β₁_lt_β₂.trans h2_lt_m).le hd_lt_3.le]
    congr 1
    exact subintervalPair_congr_Icc h1_lt_m.le (fun s hs ↦ by
      change (s - P.L₀) * cutoffTheta4 P δ s = s - P.L₀
      rw [cutoff4_of_le P hδ hs.2, mul_one]) _ _
  have hd2_eq_m :
      subintervalPair P.L₀ P.L hM (d₂MulL P η) φx =
        (P.d₂ : ℂ) * subintervalPair b₂ d hM η φx := by
    rw [subintervalPair_add_adjacent P.L₀_lt_L (P.L₀_lt_β₁.trans P.β₁_lt_β₂).le
        (((h2_lt_m.trans hm_lt_d).trans hd_lt_L)).le haI hb₂I hLI hhM_m hhM_bdI,
      subintervalPair_d₂MulL_zero_of_le (P.L₀_lt_β₁.trans P.β₁_lt_β₂).le haI hb₂I le_rfl,
      zero_add,
      subintervalPair_add_adjacent P.L₀_lt_L (h2_lt_m.trans hm_lt_d).le hd_lt_L.le hb₂I hdI hLI
        hhM_m (fun s hs ↦ hhM_bdI s ⟨hb₂I.1.trans hs.1, hs.2⟩),
      subintervalPair_zero_of_eqOn hd_lt_L.le
        (fun s hs ↦ by dsimp only [hM]; rw [cutoff4_of_ge P hδ hs.1.le, mul_zero]),
      add_zero,
      subintervalPair_d₂MulL_const (h2_lt_m.trans hm_lt_d).le le_rfl
        (hd_lt_3.trans P.β₃_lt_β₄).le]
  let I_id :=
    (∫ x in P.L₀..P.L, hM' x * (‖η x‖ ^ 2 + P.a₂ * ‖φx x‖ ^ 2 + ‖ξ x‖ ^ 2 + ‖ψx x‖ ^ 2)) +
      2 * (subintervalPair P.L₀ P.L hM (c₂MulL P ξ) φx).re +
      2 * (subintervalPair P.L₀ P.L hM (d₂MulL P η) φx).re -
      2 * (subintervalPair P.L₀ P.L hM (c₂MulL P η) ψx).re
  have hE_eq :
      ∫ x in P.L₀..m, ‖η x‖ ^ 2 + P.a₂ * ‖φx x‖ ^ 2 + ‖ξ x‖ ^ 2 + ‖ψx x‖ ^ 2 =
        I_id -
        (∫ x in m..d, hM' x * (‖η x‖ ^ 2 + P.a₂ * ‖φx x‖ ^ 2 + ‖ξ x‖ ^ 2 + ‖ψx x‖ ^ 2)) -
        2 * ((P.c₂ : ℂ) * subintervalPair m d hM ξ φx).re -
        2 * ((P.d₂ : ℂ) * subintervalPair b₂ d hM η φx).re +
        2 * ((P.c₂ : ℂ) * subintervalPair m d hM η ψx).re +
        (2 * (subintervalPair b₁ m (fun x ↦ x - P.L₀) (c₂MulL P η) ψx).re -
         2 * (subintervalPair b₁ m (fun x ↦ x - P.L₀) (c₂MulL P ξ) φx).re) := by
    dsimp only [I_id]
    rw [hE_1, hc2_eq_m ξ φx, hc2_eq_m η ψx, hd2_eq_m]
    simp only [Complex.add_re]; ring
  have hc₂_bd1 : -((2 : ℝ) * ((P.c₂ : ℂ) * subintervalPair m d hM ξ φx).re) ≤
      2 * |P.c₂| * |(subintervalPair m d hM ξ φx).re| :=
    (neg_le_abs _).trans (re_ofReal_mul_abs_le _)
  have hc₂_bd2 : (2 : ℝ) * ((P.c₂ : ℂ) * subintervalPair m d hM η ψx).re ≤
      2 * |P.c₂| * |(subintervalPair m d hM η ψx).re| :=
    (le_abs_self _).trans (re_ofReal_mul_abs_le _)
  have hd₂_bd : -((2 : ℝ) * ((P.d₂ : ℂ) * subintervalPair b₂ d hM η φx).re) ≤
      2 * P.d₂ * |(subintervalPair b₂ d hM η φx).re| := by
    simpa only [abs_of_pos P.d₂_pos] using (neg_le_abs _).trans
      (re_ofReal_mul_abs_le (c := P.d₂) (subintervalPair b₂ d hM η φx))
  have h1 := le_abs_self I_id
  have h2 := neg_le_abs
    (∫ x in m..d, hM' x * (‖η x‖ ^ 2 + P.a₂ * ‖φx x‖ ^ 2 + ‖ξ x‖ ^ 2 + ‖ψx x‖ ^ 2))
  have h3 := le_abs_self
    (2 * (subintervalPair b₁ m (fun x ↦ x - P.L₀) (c₂MulL P η) ψx).re -
      2 * (subintervalPair b₁ m (fun x ↦ x - P.L₀) (c₂MulL P ξ) φx).re)
  change ∫ x in P.L₀..m, ‖η x‖ ^ 2 + P.a₂ * ‖φx x‖ ^ 2 + ‖ξ x‖ ^ 2 + ‖ψx x‖ ^ 2 ≤
    4 / |P.c₂| * Cw * |P.a₂ - 1| * |μ n| * ε₁ n + rem n
  dsimp only [rem]
  linarith

/-- Exterior right-adjacent right-subinterval energy estimate on `(β₃ - 2δ, L)`
(`\label{lemme7}`, (4.59)). -/
theorem right_energy_right_boundary_asymptotic (h : FreqResolventSeq P ℓ μ U) {δ : ℝ}
    (hδ : ValidCutoffStep P δ) :
    let K₂ : ℝ := (4 / |P.c₂|) * (1 + (P.L - (P.β₂ + 3 * δ)) * cutoff5DerivMax P δ)
    ∃ ε₁ ε₂ : ℕ → ℝ, (∀ n, 0 ≤ ε₁ n) ∧
      (ε₁ =o[atTop] fun n ↦ |μ n| ^ (-min (ℓ / 2) (ℓ / 4 + 1 / 2))) ∧
      Tendsto ε₂ atTop (𝓝 0) ∧
      ∀ n,
        (∫ x in (P.β₃ - 2 * δ)..P.L, ‖(U n).1.η x‖ ^ 2 +
          P.a₂ * ‖derivIntervalL P.L₀ P.L (U n).1.φ.1 x‖ ^ 2 +
          ‖(U n).1.ξ x‖ ^ 2 + ‖derivIntervalL P.L₀ P.L (U n).1.ψ.1 x‖ ^ 2) ≤
        K₂ * |P.a₂ - 1| * |μ n| * ε₁ n + ε₂ n := by
  let a := P.L₀; let m := P.β₂ + 3 * δ; let d := P.β₃ - 2 * δ
  let b₃ := P.β₃; let b₄ := P.β₄
  have hm_lt_d : m < d := hδ.add_three_lt_sub_two
  have hd_lt_3 : d < b₃ := hδ.sub_two_lt_sub_one.trans hδ.sub_one_lt_β₃
  have hm_lt_3 : m < b₃ := hm_lt_d.trans hd_lt_3
  have hm_lt_4 : m < b₄ := hm_lt_3.trans P.β₃_lt_β₄
  have hm_lt_L : m < P.L := hm_lt_4.trans P.β₄_lt_L
  have hd_lt_L : d < P.L := hd_lt_3.trans (P.β₃_lt_β₄.trans P.β₄_lt_L)
  have haI : a ∈ Icc P.L₀ P.L := left_mem_Icc.mpr P.L₀_lt_L.le
  have hmI : m ∈ Icc P.L₀ P.L := ⟨(P.L₀_lt_β₁.trans hδ.β₁_lt_add_three).le, hm_lt_L.le⟩
  have hdI : d ∈ Icc P.L₀ P.L := ⟨hmI.1.trans hm_lt_d.le, hd_lt_L.le⟩
  have hb₃I : b₃ ∈ Icc P.L₀ P.L := ⟨hdI.1.trans hd_lt_3.le, (P.β₃_lt_β₄.trans P.β₄_lt_L).le⟩
  have hb₄I : b₄ ∈ Icc P.L₀ P.L := ⟨hb₃I.1.trans P.β₃_lt_β₄.le, P.β₄_lt_L.le⟩
  have hLI : P.L ∈ Icc P.L₀ P.L := right_mem_Icc.mpr P.L₀_lt_L.le
  let hM : ℝ → ℝ := fun x ↦ (x - P.L) * cutoffTheta5 P δ x
  let hM' : ℝ → ℝ := fun x ↦ cutoffTheta5 P δ x + (x - P.L) * cutoffTheta5Deriv P δ x
  have hhM : ∀ s ∈ Icc P.L₀ P.L, HasDerivAt hM (hM' s) s := fun s _ ↦
    hasDerivAt_linear_mul_cutoff5 P hδ s
  have hhM'_c : Continuous hM' :=
    (continuous_cutoff5 P hδ).add
      ((continuous_id'.sub continuous_const).mul (continuous_cutoff5Deriv P δ))
  have hL0_z : hM P.L₀ = 0 := by
    simp only [hM, cutoff5_of_le P hδ (P.L₀_lt_β₁.trans hδ.β₁_lt_add_three).le, mul_zero]
  have hL_z : hM P.L = 0 := by simp [hM]
  have hid := right_multiplier_identity_isLittleO h hhM hhM'_c.continuousOn hL0_z hL_z
  have h_id_t : Tendsto (fun n ↦
      |(∫ x in P.L₀..P.L, hM' x * (‖(U n).1.η x‖ ^ 2 +
        P.a₂ * ‖derivIntervalL P.L₀ P.L (U n).1.φ.1 x‖ ^ 2 +
        ‖(U n).1.ξ x‖ ^ 2 + ‖derivIntervalL P.L₀ P.L (U n).1.ψ.1 x‖ ^ 2)) +
      2 * (subintervalPair P.L₀ P.L hM (c₂MulL P (U n).1.ξ)
        (derivIntervalL P.L₀ P.L (U n).1.φ.1)).re +
      2 * (subintervalPair P.L₀ P.L hM (d₂MulL P (U n).1.η)
        (derivIntervalL P.L₀ P.L (U n).1.φ.1)).re -
      2 * (subintervalPair P.L₀ P.L hM (c₂MulL P (U n).1.η)
        (derivIntervalL P.L₀ P.L (U n).1.ψ.1)).re|) atTop (𝓝 0) :=
    h.tendsto_zero_of_isLittleO_rpow_nonpos (neg_nonpos.mpr h.nonneg_ord)
      (by simpa [isLittleO_norm_left] using hid)
  let Mh : ℝ := P.L - m
  have hMh0 : 0 ≤ Mh := sub_nonneg.mpr hm_lt_L.le
  have hhM_m : Measurable hM :=
    ((continuous_id'.sub continuous_const).mul (continuous_cutoff5 P hδ)).measurable
  have hhM_bdI : ∀ s ∈ Icc P.L₀ P.L, |hM s| ≤ P.L - P.L₀ := fun s hs ↦ by
    have hs1 : |s - P.L| = P.L - s := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.2)]
    have h5 := cutoff5_nonneg_le_one P δ s
    rw [abs_mul, hs1, abs_of_nonneg h5.1]
    exact (mul_le_of_le_one_right (sub_nonneg.mpr hs.2) h5.2).trans (sub_le_sub_left hs.1 P.L)
  have hhM_bd_m : ∀ s ∈ Ioo m b₄, |hM s| ≤ Mh := fun s hs ↦ by
    have hs2 : s ≤ P.L := hs.2.le.trans P.β₄_lt_L.le
    have hs1 : |s - P.L| = P.L - s := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs2)]
    have h5 := cutoff5_nonneg_le_one P δ s
    rw [abs_mul, hs1, abs_of_nonneg h5.1]
    exact (mul_le_of_le_one_right (sub_nonneg.mpr hs2) h5.2).trans (sub_le_sub_left hs.1.le P.L)
  have hm3_bd : ∀ s ∈ Ioo m b₃, |hM s| ≤ Mh := fun s hs ↦ hhM_bd_m s ⟨hs.1, hs.2.trans P.β₃_lt_β₄⟩
  have hcr1 := cutoff_xi_phi_cross_tendsto h hδ hm_lt_3.le (by linarith [hδ.pos])
    hδ.β₃_lt_β₄_sub_one.le hhM_m hMh0 hm3_bd
  have hcr2 := cutoff_eta_phi_cross_tendsto h hm_lt_4.le (by linarith [hδ.pos]) le_rfl
    hhM_m hMh0 hhM_bd_m
  have hcr3 := cutoff_eta_psi_cross_tendsto h hm_lt_3.le (by linarith [hδ.pos])
    P.β₃_lt_β₄.le hhM_m hMh0 hm3_bd
  obtain ⟨εψ, δψ, hεψ_nn, hεψ_o, hδψ_t, hψ_bd⟩ := deriv_psi_cutoff_asymptotic h hδ
  obtain ⟨εξ, δξ, hεξ_nn, hεξ_o, hδξ_t, hξ_bd⟩ := xi_cutoff_asymptotic h hδ
  obtain ⟨hη_md_o, hφ_md_o, hmd_ηφ_o⟩ := middle_eta_phi_inv_isLittleO h hδ
  let Cw : ℝ := 1 + (P.L - m) * cutoff5DerivMax P δ
  have hCw_nn : 0 ≤ Cw := by have := cutoff5DerivMax_nonneg P δ; positivity
  let ε₁ : ℕ → ℝ := fun n ↦
    (1 / 4) * (εψ n + 3 * εξ n) +
      |P.c₂| / 4 * (|μ n|⁻¹ * (∫ x in m..d, ‖(U n).1.η x‖ ^ 2 +
        P.a₂ * ‖derivIntervalL P.L₀ P.L (U n).1.φ.1 x‖ ^ 2))
  have hε₁_nn : ∀ n, 0 ≤ ε₁ n := fun n ↦ by
    have hi : 0 ≤ ∫ x in m..d, ‖(U n).1.η x‖ ^ 2 +
        P.a₂ * ‖derivIntervalL P.L₀ P.L (U n).1.φ.1 x‖ ^ 2 :=
      intervalIntegral.integral_nonneg hm_lt_d.le fun _ _ ↦ by
        have := P.a₂_pos.le; positivity
    have := hεψ_nn n; have := hεξ_nn n; positivity
  have hε₁_o : ε₁ =o[atTop] fun n ↦ |μ n| ^ (-min (ℓ / 2) (ℓ / 4 + 1 / 2)) :=
    (((hεψ_o.add (hεξ_o.const_mul_left 3)).const_mul_left (1 / 4)).add
      (hmd_ηφ_o.const_mul_left (|P.c₂| / 4)))
  have hη_md_t : Tendsto (fun n ↦ ∫ x in m..d, ‖(U n).1.η x‖ ^ 2) atTop (𝓝 0) :=
    h.tendsto_zero_of_isLittleO_rpow_nonpos (neg_nonpos.mpr h.nonneg_ord) hη_md_o
  have hφ_md_t : Tendsto (fun n ↦ P.a₂ * ∫ x in m..d, ‖derivIntervalL P.L₀ P.L (U n).1.φ.1 x‖ ^ 2)
      atTop (𝓝 0) := by
    have ht0 : Tendsto (fun n ↦ ∫ x in m..d, ‖derivIntervalL P.L₀ P.L (U n).1.φ.1 x‖ ^ 2)
        atTop (𝓝 0) :=
      h.tendsto_zero_of_isLittleO_rpow_nonpos
        (neg_nonpos.mpr (le_min h.nonneg_ord (by linarith [h.nonneg_ord]))) hφ_md_o
    simpa only [mul_zero] using ht0.const_mul P.a₂
  have hc₂_pos : 0 < |P.c₂| := abs_pos.mpr P.c₂_ne_zero
  let rem : ℕ → ℝ := fun n ↦
    |((∫ x in P.L₀..P.L, hM' x * (‖(U n).1.η x‖ ^ 2 +
          P.a₂ * ‖derivIntervalL P.L₀ P.L (U n).1.φ.1 x‖ ^ 2 +
          ‖(U n).1.ξ x‖ ^ 2 + ‖derivIntervalL P.L₀ P.L (U n).1.ψ.1 x‖ ^ 2)) +
        2 * (subintervalPair P.L₀ P.L hM (c₂MulL P (U n).1.ξ)
          (derivIntervalL P.L₀ P.L (U n).1.φ.1)).re +
        2 * (subintervalPair P.L₀ P.L hM (d₂MulL P (U n).1.η)
          (derivIntervalL P.L₀ P.L (U n).1.φ.1)).re -
        2 * (subintervalPair P.L₀ P.L hM (c₂MulL P (U n).1.η)
          (derivIntervalL P.L₀ P.L (U n).1.ψ.1)).re)| +
    Cw * ((∫ x in m..d, ‖(U n).1.η x‖ ^ 2) +
      P.a₂ * (∫ x in m..d, ‖derivIntervalL P.L₀ P.L (U n).1.φ.1 x‖ ^ 2) + δψ n + δξ n) +
    2 * |P.c₂| * |(subintervalPair m b₃ hM (U n).1.ξ (derivIntervalL P.L₀ P.L (U n).1.φ.1)).re| +
    2 * P.d₂ * |(subintervalPair m b₄ hM (U n).1.η (derivIntervalL P.L₀ P.L (U n).1.φ.1)).re| +
    2 * |P.c₂| * |(subintervalPair m b₃ hM (U n).1.η (derivIntervalL P.L₀ P.L (U n).1.ψ.1)).re|
  have hrem_t : Tendsto rem atTop (𝓝 0) := by
    have h4sum := (((hη_md_t.add hφ_md_t).add hδψ_t).add hδξ_t).const_mul Cw
    simpa only [add_zero, mul_zero] using
      ((((h_id_t.add h4sum).add (hcr1.const_mul (2 * |P.c₂|))).add
        (hcr2.const_mul (2 * P.d₂))).add (hcr3.const_mul (2 * |P.c₂|)))
  refine ⟨ε₁, rem, hε₁_nn, hε₁_o, hrem_t, fun n ↦ ?_⟩
  let η := (U n).1.η; let ξ := (U n).1.ξ
  let φx := derivIntervalL P.L₀ P.L (U n).1.φ.1
  let ψx := derivIntervalL P.L₀ P.L (U n).1.ψ.1
  have hE_1 :
      ∫ x in P.L₀..P.L, hM' x * (‖η x‖ ^ 2 + P.a₂ * ‖φx x‖ ^ 2 + ‖ξ x‖ ^ 2 + ‖ψx x‖ ^ 2) =
        (∫ x in m..d, hM' x * (‖η x‖ ^ 2 + P.a₂ * ‖φx x‖ ^ 2 + ‖ξ x‖ ^ 2 + ‖ψx x‖ ^ 2)) +
        (∫ x in d..P.L, ‖η x‖ ^ 2 + P.a₂ * ‖φx x‖ ^ 2 + ‖ξ x‖ ^ 2 + ‖ψx x‖ ^ 2) := by
    have hs1 := intervalIntegral_energy_right_add_split hmI.1 hm_lt_L.le haI hmI hLI
      hhM'_c.continuousOn (U n).1
    have hs2 := intervalIntegral_energy_right_add_split hm_lt_d.le hdI.2 hmI hdI hLI
      (hhM'_c.continuousOn.mono (Icc_subset_Icc hmI.1 le_rfl)) (U n).1
    have hleft :
        ∫ x in P.L₀..m, hM' x * (‖η x‖ ^ 2 + P.a₂ * ‖φx x‖ ^ 2 + ‖ξ x‖ ^ 2 + ‖ψx x‖ ^ 2) = 0 :=
      (intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hmI.1] at hs; dsimp only [hM']
        rw [cutoff5_of_le P hδ hs.2, cutoff5Deriv_of_le P hδ hs.2, mul_zero, add_zero,
          zero_mul]).trans intervalIntegral.integral_zero
    have hright :
        ∫ x in d..P.L, hM' x * (‖η x‖ ^ 2 + P.a₂ * ‖φx x‖ ^ 2 + ‖ξ x‖ ^ 2 + ‖ψx x‖ ^ 2) =
          ∫ x in d..P.L, ‖η x‖ ^ 2 + P.a₂ * ‖φx x‖ ^ 2 + ‖ξ x‖ ^ 2 + ‖ψx x‖ ^ 2 :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hdI.2] at hs; dsimp only [hM']
        rw [cutoff5_of_ge P hδ hs.1, cutoff5Deriv_of_ge P hδ hs.1, mul_zero, add_zero, one_mul]
    rw [hs1, hs2, hleft, zero_add, hright]
  have hM'_le : ∀ x ∈ Icc m d, |hM' x| ≤ Cw := fun x hx ↦ by
    have hxL : x ∈ Icc P.L₀ P.L := ⟨hmI.1.trans hx.1, hx.2.trans hdI.2⟩
    have h5 := cutoff5_nonneg_le_one P δ x
    have h1 : |cutoffTheta5 P δ x| ≤ 1 := by rw [abs_of_nonneg h5.1]; exact h5.2
    have h2 : |x - P.L| ≤ P.L - m := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxL.2)]; exact sub_le_sub_left hx.1 P.L
    exact (abs_add_le _ _).trans
      (add_le_add h1 ((abs_mul _ _).trans_le
        (mul_le_mul h2 (abs_cutoffTheta5Deriv_le P δ hxL) (abs_nonneg _) hMh0)))
  have hmd_abs := rightEnergy_weighted_abs_le hm_lt_d.le hmI hdI
    hhM'_c.continuousOn hM'_le η φx ξ ψx
  have hψ_m : ∫ x in m..d, ‖ψx x‖ ^ 2 ≤ (|P.a₂ - 1| * |μ n| / |P.c₂|) * εψ n + δψ n :=
    (intervalIntegral_norm_sq_mono P.L₀_lt_L
      ((P.L₀_lt_β₁.trans P.β₁_lt_β₂).trans hδ.β₂_lt_add_one |>.trans hδ.add_one_lt_add_two).le
      hδ.add_two_lt_add_three.le hm_lt_d.le hδ.sub_two_lt_sub_one.le
      (hδ.sub_one_lt_β₃.trans (P.β₃_lt_β₄.trans P.β₄_lt_L)).le ψx).trans (hψ_bd n)
  have hξ_m : ∫ x in m..d, ‖ξ x‖ ^ 2 ≤ (3 * |P.a₂ - 1| * |μ n| / |P.c₂|) * εξ n + δξ n := hξ_bd n
  have hhi_nn : 0 ≤ (|P.c₂| / 4) * (|μ n|⁻¹ * (∫ x in m..d, ‖η x‖ ^ 2 + P.a₂ * ‖φx x‖ ^ 2)) :=
    mul_nonneg (by positivity) (mul_nonneg (inv_nonneg.mpr (abs_nonneg _))
      (intervalIntegral.integral_nonneg hm_lt_d.le fun _ _ ↦ by
        have := P.a₂_pos.le; positivity))
  have hmd_bound :
      |∫ x in m..d, hM' x * (‖η x‖ ^ 2 + P.a₂ * ‖φx x‖ ^ 2 + ‖ξ x‖ ^ 2 + ‖ψx x‖ ^ 2)| ≤
        4 / |P.c₂| * Cw * |P.a₂ - 1| * |μ n| * ε₁ n +
          Cw * ((∫ x in m..d, ‖η x‖ ^ 2) + P.a₂ * (∫ x in m..d, ‖φx x‖ ^ 2) + δψ n + δξ n) :=
    hmd_abs.trans (rightEnergy_middle_combined_bound
      (Iηφ := (∫ x in m..d, ‖η x‖ ^ 2) + P.a₂ * (∫ x in m..d, ‖φx x‖ ^ 2))
      (extra := (|P.c₂| / 4) * (|μ n|⁻¹ * (∫ x in m..d, ‖η x‖ ^ 2 + P.a₂ * ‖φx x‖ ^ 2)))
      hc₂_pos hCw_nn (abs_nonneg _) (abs_nonneg _) hhi_nn hψ_m hξ_m)
  have hc2_eq_m (f g : L2Interval P.L₀ P.L) :
      subintervalPair P.L₀ P.L hM (c₂MulL P f) g =
        (P.c₂ : ℂ) * subintervalPair m b₃ hM f g := by
    rw [subintervalPair_add_adjacent P.L₀_lt_L hmI.1 hm_lt_L.le haI hmI hLI hhM_m hhM_bdI,
      subintervalPair_zero_of_eqOn hmI.1
        (fun s hs ↦ by dsimp only [hM]; rw [cutoff5_of_le P hδ hs.2.le, mul_zero]),
      zero_add,
      subintervalPair_add_adjacent P.L₀_lt_L hm_lt_3.le (P.β₃_lt_β₄.trans P.β₄_lt_L).le
        hmI hb₃I hLI hhM_m (fun s hs ↦ hhM_bdI s ⟨hmI.1.trans hs.1, hs.2⟩),
      subintervalPair_c₂MulL_zero_of_ge (P.β₃_lt_β₄.trans P.β₄_lt_L).le hb₃I hLI le_rfl,
      add_zero,
      subintervalPair_c₂MulL_const hm_lt_3.le (P.β₁_lt_β₂.trans (by linarith [hδ.pos])).le le_rfl]
  have hd2_eq_m :
      subintervalPair P.L₀ P.L hM (d₂MulL P η) φx =
        (P.d₂ : ℂ) * subintervalPair m b₄ hM η φx := by
    rw [subintervalPair_add_adjacent P.L₀_lt_L hmI.1 hm_lt_L.le haI hmI hLI hhM_m hhM_bdI,
      subintervalPair_zero_of_eqOn hmI.1
        (fun s hs ↦ by dsimp only [hM]; rw [cutoff5_of_le P hδ hs.2.le, mul_zero]),
      zero_add,
      subintervalPair_add_adjacent P.L₀_lt_L hm_lt_4.le P.β₄_lt_L.le hmI hb₄I hLI hhM_m
        (fun s hs ↦ hhM_bdI s ⟨hmI.1.trans hs.1, hs.2⟩),
      subintervalPair_d₂MulL_zero_of_ge P.β₄_lt_L.le hb₄I hLI le_rfl,
      add_zero,
      subintervalPair_d₂MulL_const hm_lt_4.le (by linarith [hδ.pos]) le_rfl]
  let I_id :=
    (∫ x in P.L₀..P.L, hM' x * (‖η x‖ ^ 2 + P.a₂ * ‖φx x‖ ^ 2 + ‖ξ x‖ ^ 2 + ‖ψx x‖ ^ 2)) +
      2 * (subintervalPair P.L₀ P.L hM (c₂MulL P ξ) φx).re +
      2 * (subintervalPair P.L₀ P.L hM (d₂MulL P η) φx).re -
      2 * (subintervalPair P.L₀ P.L hM (c₂MulL P η) ψx).re
  have hE_eq :
      ∫ x in d..P.L, ‖η x‖ ^ 2 + P.a₂ * ‖φx x‖ ^ 2 + ‖ξ x‖ ^ 2 + ‖ψx x‖ ^ 2 =
        I_id -
        (∫ x in m..d, hM' x * (‖η x‖ ^ 2 + P.a₂ * ‖φx x‖ ^ 2 + ‖ξ x‖ ^ 2 + ‖ψx x‖ ^ 2)) -
        2 * ((P.c₂ : ℂ) * subintervalPair m b₃ hM ξ φx).re -
        2 * ((P.d₂ : ℂ) * subintervalPair m b₄ hM η φx).re +
        2 * ((P.c₂ : ℂ) * subintervalPair m b₃ hM η ψx).re := by
    dsimp only [I_id]
    rw [hE_1, hc2_eq_m ξ φx, hc2_eq_m η ψx, hd2_eq_m]; ring
  have hc₂_bd1 : -((2 : ℝ) * ((P.c₂ : ℂ) * subintervalPair m b₃ hM ξ φx).re) ≤
      2 * |P.c₂| * |(subintervalPair m b₃ hM ξ φx).re| :=
    (neg_le_abs _).trans (re_ofReal_mul_abs_le _)
  have hc₂_bd2 : (2 : ℝ) * ((P.c₂ : ℂ) * subintervalPair m b₃ hM η ψx).re ≤
      2 * |P.c₂| * |(subintervalPair m b₃ hM η ψx).re| :=
    (le_abs_self _).trans (re_ofReal_mul_abs_le _)
  have hd₂_bd : -((2 : ℝ) * ((P.d₂ : ℂ) * subintervalPair m b₄ hM η φx).re) ≤
      2 * P.d₂ * |(subintervalPair m b₄ hM η φx).re| := by
    simpa only [abs_of_pos P.d₂_pos] using (neg_le_abs _).trans
      (re_ofReal_mul_abs_le (c := P.d₂) (subintervalPair m b₄ hM η φx))
  have h1 := le_abs_self I_id
  have h2 := neg_le_abs
    (∫ x in m..d, hM' x * (‖η x‖ ^ 2 + P.a₂ * ‖φx x‖ ^ 2 + ‖ξ x‖ ^ 2 + ‖ψx x‖ ^ 2))
  change ∫ x in d..P.L, ‖η x‖ ^ 2 + P.a₂ * ‖φx x‖ ^ 2 + ‖ξ x‖ ^ 2 + ‖ψx x‖ ^ 2 ≤
    4 / |P.c₂| * Cw * |P.a₂ - 1| * |μ n| * ε₁ n + rem n
  dsimp only [rem]
  linarith

end ExteriorRightSubintervalEstimates

end Papers.arxiv_2310_08290
end
