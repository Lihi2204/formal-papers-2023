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
public import Papers.arxiv_2310_08290.FrequencyMultipliers
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nested Bump-Cutoff Multiplier Estimates on the Coupling-Damping Overlap

Frequency-domain spatial-derivative decay for `φ` on `(β₂ + δ, β₄ - δ)` and coupled transition
estimates for `ψ_x` on `(β₂ + 2δ, β₃ - δ)` and `ξ` on `(β₂ + 3δ, β₃ - 2δ)` along high-frequency
resolvent sequences for `arXiv:2310.08290v1` under standard Lean axioms.

## Main declarations

- `re_subintervalPair_deriv_self_ibp`: real-part multiplier integration by parts via
  `subintervalPair` on `[x, y]`.
- `deriv_phi_cutoff_isLittleO`: localized spatial-derivative decay for `φ_{n,x}`.
- `deriv_psi_cutoff_bound`, `deriv_psi_cutoff_asymptotic`: coupled derivative transition bounds for
  `ψ_{n,x}` across `(β₂ + 2δ, β₃ - δ)`.
- `xi_cutoff_bound`, `xi_cutoff_asymptotic`: localized kinetic transition bounds for `ξ_n` on
  `(β₂ + 3δ, β₃ - 2δ)`.

## Source correspondence

- `\label{lemme2}` (lines 607–643 of `probl__me_de_transmission.tex` in `arXiv:2310.08290v1`):
  `deriv_phi_cutoff_isLittleO`.
- `\label{lemme3}` (lines 644–743): `deriv_psi_cutoff_bound`, `deriv_psi_cutoff_asymptotic`.
- `\label{lemme4}` (lines 744–789): `xi_cutoff_bound`, `xi_cutoff_asymptotic`.

## Formalization notes

In `arXiv:2310.08290v1` (lines 608, 645, 745), `max(β₂, (β₃ - β₂) / 5) < δ < β₄` is repaired via
`ValidCutoffStep P δ`; see `Papers/arxiv_2310_08290/README.md` (`## Formalization Notes`).
-/

public section
noncomputable section
namespace Papers.arxiv_2310_08290

open Asymptotics Complex Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace Interval NNReal Real Topology

section Helpers

private lemma eq_sub_of_sub_eq {G : Type*} [AddCommGroup G] {a b c : G} (h : a - b = c) :
    b = a - c := by rw [← h, sub_sub_cancel]

private lemma I_inv_mul_freq_I {r : ℝ} (hr : r ≠ 0) :
    I * (r : ℂ)⁻¹ * ((r : ℂ) * I) = -1 := by
  have hne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  calc I * (r : ℂ)⁻¹ * ((r : ℂ) * I) = ((r : ℂ)⁻¹ * (r : ℂ)) * (I * I) := by ring
    _ = -1 := by rw [inv_mul_cancel₀ hne, Complex.I_mul_I]; ring

private lemma re_I_mul_add_conj (r : ℝ) (z : ℂ) :
    (((r : ℂ) * I) * z).re + (((r : ℂ) * I) * starRingEnd ℂ z).re = 0 := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]; ring

private lemma re_freq_I_add_weighted_conj (a r : ℝ) (z : ℂ) :
    (((r : ℂ) * I) * z).re + ((a : ℂ) * (((r : ℂ) * I) * starRingEnd ℂ z)).re =
      (1 - a) * (((r : ℂ) * I) * z).re := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]; ring

private lemma abs_re_mul_subintervalPair_le_norm_left {a b c d : ℝ} (hab : a < b) (hcd : c ≤ d)
    (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) {w : ℝ → ℝ} (hw : Measurable w) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ s ∈ Ioo c d, |w s| ≤ M) (z : ℂ) (f g : L2Interval a b) :
    |(z * subintervalPair c d w f g).re| ≤
      ‖z‖ * (M * ‖f‖ * Real.sqrt (∫ s in c..d, ‖g s‖ ^ 2)) :=
  (Complex.abs_re_le_norm _).trans <| by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (norm_subintervalPair_le_norm_left hab hcd hc hd hw hM0 hM f g) (norm_nonneg z)

private lemma norm_pair_unit_le_norms {a b c d : ℝ} (hab : a < b) (hcd : c ≤ d)
    (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) {w : ℝ → ℝ} (hw : Measurable w)
    (hM : ∀ s ∈ Ioo c d, |w s| ≤ 1) {f g : L2Interval a b} {A B : ℝ}
    (hf : ‖f‖ ≤ A) (hg : ‖g‖ ≤ B) :
    ‖subintervalPair c d w f g‖ ≤ A * B := by
  refine (norm_subintervalPair_le_norms hab hcd hc hd hw zero_le_one hM f g).trans ?_
  rw [one_mul]
  exact mul_le_mul hf hg (norm_nonneg _) ((norm_nonneg f).trans hf)

private lemma norm_pair_unit_le_norm_left {a b c d : ℝ} (hab : a < b) (hcd : c ≤ d)
    (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) {w : ℝ → ℝ} (hw : Measurable w)
    (hM : ∀ s ∈ Ioo c d, |w s| ≤ 1) {f g : L2Interval a b} {A B : ℝ}
    (hf : ‖f‖ ≤ A) (hg : Real.sqrt (∫ s in c..d, ‖g s‖ ^ 2) ≤ B) :
    ‖subintervalPair c d w f g‖ ≤ A * B := by
  refine (norm_subintervalPair_le_norm_left hab hcd hc hd hw zero_le_one hM f g).trans ?_
  rw [one_mul]
  exact mul_le_mul hf hg (Real.sqrt_nonneg _) ((norm_nonneg f).trans hf)

private lemma subintervalPair_c₂MulL_const {P : TransmissionCoefficients} {c d : ℝ}
    (hcd : c ≤ d) (hc₁ : P.β₁ ≤ c) (hd₃ : d ≤ P.β₃) {w : ℝ → ℝ}
    (f g : L2Interval P.L₀ P.L) :
    subintervalPair c d w (c₂MulL P f) g = (P.c₂ : ℂ) * subintervalPair c d w f g := by
  rw [subintervalPair_def, subintervalPair_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp (c₂MulL_ae P f), volume.ae_ne d]
    with s hs hned hsI
  rw [uIoc_of_le hcd] at hsI
  have hs13 : s ∈ Ioo P.β₁ P.β₃ :=
    ⟨hc₁.trans_lt hsI.1, (lt_of_le_of_ne hsI.2 hned).trans_le hd₃⟩
  have hsL : s ∈ Ioo P.L₀ P.L :=
    ⟨P.L₀_lt_β₁.trans hs13.1, hs13.2.trans (P.β₃_lt_β₄.trans P.β₄_lt_L)⟩
  rw [hs hsL, P.c₂Fun_of_mem hs13]; ring

private lemma subintervalPair_d₂MulL_const {P : TransmissionCoefficients} {c d : ℝ}
    (hcd : c ≤ d) (hc₂ : P.β₂ ≤ c) (hd₄ : d ≤ P.β₄) {w : ℝ → ℝ}
    (f g : L2Interval P.L₀ P.L) :
    subintervalPair c d w (d₂MulL P f) g = (P.d₂ : ℂ) * subintervalPair c d w f g := by
  rw [subintervalPair_def, subintervalPair_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp (d₂MulL_ae P f), volume.ae_ne d]
    with s hs hned hsI
  rw [uIoc_of_le hcd] at hsI
  have hs24 : s ∈ Ioo P.β₂ P.β₄ :=
    ⟨hc₂.trans_lt hsI.1, (lt_of_le_of_ne hsI.2 hned).trans_le hd₄⟩
  have hsL : s ∈ Ioo P.L₀ P.L :=
    ⟨(P.L₀_lt_β₁.trans P.β₁_lt_β₂).trans hs24.1, hs24.2.trans P.β₄_lt_L⟩
  rw [hs hsL, P.d₂Fun_of_mem hs24]; ring

theorem subintervalPair_c₂MulL_eq {P : TransmissionCoefficients} {c d : ℝ}
    (hcd : c ≤ d) (hc : c ∈ Icc P.L₀ P.L) (hd : d ∈ Icc P.L₀ P.L) {w : ℝ → ℝ}
    (f g : L2Interval P.L₀ P.L) :
    subintervalPair c d w (c₂MulL P f) g =
      ∫ s in c..d, (P.c₂Fun s * w s : ℂ) * (f s * starRingEnd ℂ (g s)) := by
  rw [subintervalPair_def]
  exact intervalIntegral_congr_ae_sub hcd (Ioo_subset_Ioo hc.1 hd.2)
    ((c₂MulL_ae P f).mono fun s hs ↦ by rw [hs]; ring)

theorem subintervalPair_d₂MulL_eq {P : TransmissionCoefficients} {c d : ℝ}
    (hcd : c ≤ d) (hc : c ∈ Icc P.L₀ P.L) (hd : d ∈ Icc P.L₀ P.L) {w : ℝ → ℝ}
    (f g : L2Interval P.L₀ P.L) :
    subintervalPair c d w (d₂MulL P f) g =
      ∫ s in c..d, (P.d₂Fun s * w s : ℂ) * (f s * starRingEnd ℂ (g s)) := by
  rw [subintervalPair_def]
  exact intervalIntegral_congr_ae_sub hcd (Ioo_subset_Ioo hc.1 hd.2)
    ((d₂MulL_ae P f).mono fun s hs ↦ by rw [hs]; ring)

/-- Real-part multiplier integration by parts expressed via `subintervalPair` on `[x, y]`. -/
theorem re_subintervalPair_deriv_self_ibp {a b : ℝ} (hab : a < b) (u : H1Interval a b)
    {x y : ℝ} (hxy : x ≤ y) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    {h h' : ℝ → ℝ} (hh : ∀ s ∈ Icc x y, HasDerivAt h (h' s) s) (hh' : ContinuousOn h' (Icc x y)) :
    2 * (subintervalPair x y h (derivIntervalL a b u) (valueIntervalL a b u)).re =
      h y * ‖repFun hab u y‖ ^ 2 - h x * ‖repFun hab u x‖ ^ 2 -
        ∫ s in x..y, h' s * ‖valueIntervalL a b u s‖ ^ 2 := by
  have hsub : Ioo x y ⊆ Ioo a b := Ioo_subset_Ioo hx.1 hy.2
  have hh_c : ContinuousOn (fun s ↦ (h s : ℂ)) (uIcc x y) :=
    Complex.continuous_ofReal.comp_continuousOn
      (by rw [uIcc_of_le hxy]; exact fun s hs ↦ (hh s hs).continuousAt.continuousWithinAt)
  have hint : IntervalIntegrable
      (fun s ↦ (h s : ℂ) * (derivIntervalL a b u s * starRingEnd ℂ (valueIntervalL a b u s)))
      volume x y :=
    (intervalIntegrable_mul_conj_sub hab hx hy _ _).continuousOn_mul hh_c
  have h1 : 2 * (subintervalPair x y h (derivIntervalL a b u) (valueIntervalL a b u)).re =
      ∫ s in x..y, h s * (2 * (derivIntervalL a b u s * starRingEnd ℂ (repFun hab u s)).re) := by
    have hre : (∫ s in x..y, (h s : ℂ) * (derivIntervalL a b u s *
        starRingEnd ℂ (valueIntervalL a b u s))).re =
        ∫ s in x..y, ((h s : ℂ) * (derivIntervalL a b u s *
          starRingEnd ℂ (valueIntervalL a b u s))).re :=
      (Complex.reCLM.intervalIntegral_comp_comm hint).symm
    rw [subintervalPair_def, hre, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral_congr_ae_sub hxy hsub ((value_ae_eq_repFun hab u).mono fun s hs ↦ by
      rw [hs, Complex.re_ofReal_mul]; ring)
  have h2 : ∫ s in x..y, h' s * ‖repFun hab u s‖ ^ 2 =
      ∫ s in x..y, h' s * ‖valueIntervalL a b u s‖ ^ 2 :=
    intervalIntegral_congr_ae_sub hxy hsub
      ((value_ae_eq_repFun hab u).mono fun s hs ↦ by rw [hs])
  rw [h1, integral_mul_re_derivIntervalL_conj_ibp hab u hxy hx hy hh hh', h2]

end Helpers

section CoupledCutoffEstimates
variable {P : TransmissionCoefficients} {ℓ : ℝ} {μ : ℕ → ℝ} {U : ℕ → (systemOperator P).domain}

/-- Localized spatial-derivative decay
`∫_{β₂ + δ}^{β₄ - δ} ‖φ_{n,x}‖² dx = o(|μ_n|^{-min(ℓ, ℓ/2 + 1)})`. -/
theorem deriv_phi_cutoff_isLittleO (h : FreqResolventSeq P ℓ μ U) {δ : ℝ}
    (hδ : ValidCutoffStep P δ) :
    (fun n ↦ ∫ x in (P.β₂ + δ)..(P.β₄ - δ), ‖derivIntervalL P.L₀ P.L (U n).1.φ.1 x‖ ^ 2) =o[atTop]
      (fun n ↦ |μ n| ^ (-min ℓ (ℓ / 2 + 1))) := by
  have hβ24 : P.β₂ < P.β₄ := P.β₂_lt_β₃.trans P.β₃_lt_β₄
  have hcI : P.β₂ ∈ Icc P.L₀ P.L := ⟨(P.L₀_lt_β₁.trans P.β₁_lt_β₂).le, (hβ24.trans P.β₄_lt_L).le⟩
  have hdI : P.β₄ ∈ Icc P.L₀ P.L := ⟨(P.L₀_lt_β₁.trans (P.β₁_lt_β₂.trans hβ24)).le, P.β₄_lt_L.le⟩
  let θ₁ := hermiteBump P.β₂ (P.β₂ + δ) (P.β₄ - δ) P.β₄
  let θ₁' := hermiteBumpDeriv P.β₂ (P.β₂ + δ) (P.β₄ - δ) P.β₄
  have hθ₁_m : Measurable θ₁ :=
    (continuous_hermiteBump hδ.β₂_lt_add_one hδ.β₄_sub_one_lt_β₄).measurable
  have hθ₁'_c : Continuous θ₁' :=
    continuous_hermiteBumpDeriv hδ.β₂_lt_add_one hδ.β₄_sub_one_lt_β₄
  have hθ₁_abs : ∀ s ∈ Ioo P.β₂ P.β₄, |θ₁ s| ≤ 1 := fun s _ ↦ abs_hermiteBump_le_one _ _ _ _ s
  have hθ₁'_abs : ∀ s ∈ Ioo P.β₂ P.β₄, |θ₁' s| ≤ 3 / δ := fun s _ ↦
    abs_hermiteBumpDeriv_step_le (a₁ := P.β₂) (a₂ := P.β₂ + δ) (b₁ := P.β₄ - δ) (b₂ := P.β₄)
      hδ.pos (by ring) (by ring) s
  have hM₁0 : 0 ≤ 3 / δ := div_nonneg (by norm_num) hδ.pos.le
  obtain ⟨M, _, hM⟩ := h.norm_coord_bounded
  let SΦ : ℕ → ℝ := fun n ↦
    ∫ s in P.β₂..P.β₄, ‖((μ n : ℂ) • valueIntervalL P.L₀ P.L (U n).1.φ.1) s‖ ^ 2
  have hSΦ_nn : ∀ n, 0 ≤ SΦ n := fun _ ↦
    intervalIntegral.integral_nonneg hβ24.le fun _ _ ↦ sq_nonneg _
  have hSΦ_o := freq_phi_damping_isLittleO h
  have hsqrt_o : (fun n ↦ Real.sqrt (SΦ n)) =o[atTop] (fun n ↦ |μ n| ^ (-ℓ / 2)) := by
    simpa only [neg_div] using h.isLittleO_sqrt_rpow hSΦ_nn hSΦ_o
  have hinv_sqrt_o : (fun n ↦ |μ n|⁻¹ * Real.sqrt (SΦ n)) =o[atTop]
      (fun n ↦ |μ n| ^ (-(ℓ / 2 + 1))) := by
    rw [h.isLittleO_rpow_iff] at hsqrt_o ⊢
    refine hsqrt_o.congr fun n ↦ ?_
    have hp := h.abs_freq_pos n
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hp.le) (Real.sqrt_nonneg _)), ← mul_assoc,
      ← Real.rpow_neg_one |μ n|, ← Real.rpow_add hp]; ring_nf
  let Kg := ‖c₂MulL P‖ * M + ‖d₂MulL P‖ * M + 1 + P.a₂ * (3 / δ) * M
  have ht1 := h.isLittleO_rpow_mono (neg_le_neg (min_le_left ℓ (ℓ / 2 + 1))) hSΦ_o
  have ht2 : (fun n ↦ |μ n| ^ (-ℓ) * ‖(freqResidual P ℓ μ U n).φ‖ * Real.sqrt (SΦ n))
      =o[atTop] (fun n ↦ |μ n| ^ (-min ℓ (ℓ / 2 + 1))) := by
    refine h.isLittleO_rpow_mono (neg_le_neg (min_le_left ℓ (ℓ / 2 + 1))) ?_
    rw [h.isLittleO_rpow_iff, neg_neg]
    have ht0 : Tendsto (fun n ↦ ‖(freqResidual P ℓ μ U n).φ‖ * Real.sqrt (SΦ n))
        atTop (𝓝 0) := by
      simpa using (h.tendsto_proj_norm_zero (φProjL P)).mul
        (h.tendsto_zero_of_isLittleO_rpow_nonpos (by linarith [h.nonneg_ord]) hsqrt_o)
    refine ht0.congr fun n ↦ ?_
    have hp := (h.rpow_abs_pos (-ℓ) n).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hp (norm_nonneg _))
      (Real.sqrt_nonneg _)), show |μ n| ^ ℓ * (|μ n| ^ (-ℓ) * ‖(freqResidual P ℓ μ U n).φ‖ *
        Real.sqrt (SΦ n)) = (|μ n| ^ ℓ * |μ n| ^ (-ℓ)) *
        (‖(freqResidual P ℓ μ U n).φ‖ * Real.sqrt (SΦ n)) by ring,
      ← Real.rpow_add (h.abs_freq_pos n), add_neg_cancel, Real.rpow_zero, one_mul]
  have ht3 := h.isLittleO_rpow_mono (neg_le_neg (min_le_right ℓ (ℓ / 2 + 1)))
    (hinv_sqrt_o.const_mul_left Kg)
  refine h.isLittleO_rpow_of_le ?_ (((ht1.add ht2).add ht3).const_mul_left P.a₂⁻¹)
  filter_upwards [h.eventually_one_le_abs,
    (h.tendsto_proj_norm_zero (ηProjL P)).eventually (gt_mem_nhds zero_lt_one)] with n h1 hFη1
  rw [Real.norm_eq_abs, abs_of_nonneg
    (intervalIntegral.integral_nonneg hδ.add_one_lt_β₄_sub_one.le fun _ _ ↦ sq_nonneg _)]
  let φv := valueIntervalL P.L₀ P.L (U n).1.φ.1
  let φx := derivIntervalL P.L₀ P.L (U n).1.φ.1
  let φxx := deriv2H2 (domPhiH2 (U n))
  let Φn : L2Interval P.L₀ P.L := (μ n : ℂ) • φv
  let Fφ : L2Interval P.L₀ P.L := valueIntervalL P.L₀ P.L (freqResidual P ℓ μ U n).φ.1
  let gn : L2Interval P.L₀ P.L := c₂MulL P (U n).1.ξ + d₂MulL P (U n).1.η -
    ((|μ n| ^ (-ℓ) : ℝ) : ℂ) • (freqResidual P ℓ μ U n).η
  have hplat : ∫ x in (P.β₂ + δ)..(P.β₄ - δ), ‖φx x‖ ^ 2 ≤
      ∫ x in P.β₂..P.β₄, θ₁ x * ‖φx x‖ ^ 2 :=
    bump_plateau_norm_sq_le P.L₀_lt_L hδ.β₂_lt_add_one hδ.add_one_lt_β₄_sub_one.le
      hδ.β₄_sub_one_lt_β₄ hcI hdI φx
  have hibp : subintervalPair P.β₂ P.β₄ θ₁ φx φx =
      -subintervalPair P.β₂ P.β₄ θ₁ φxx φv - subintervalPair P.β₂ P.β₄ θ₁' φx φv := by
    have hi := ibp_zero_boundary_subintervalPair P.L₀_lt_L (deriv1H2 (domPhiH2 (U n)))
      (U n).1.φ.1 hβ24.le hcI hdI
      (fun s _ ↦ hasDerivAt_hermiteBump hδ.β₂_lt_add_one hδ.β₄_sub_one_lt_β₄ s)
      hθ₁'_c.continuousOn (hermiteBump_of_le hδ.β₂_lt_add_one le_rfl)
      (hermiteBump_of_ge hδ.β₄_sub_one_lt_β₄ le_rfl)
    simpa only [valueIntervalL_deriv1H2, ← deriv2H2_def] using hi
  have ha2_φxx : (P.a₂ : ℂ) • φxx = ((μ n : ℂ) * I) • (U n).1.η + gn := by
    rw [← sub_eq_zero]
    convert sub_eq_zero.mpr (h.eq_η n).symm using 1
    dsimp [φxx, gn]; abel
  have hη_eq : (U n).1.η = I • Φn - ((|μ n| ^ (-ℓ) : ℝ) : ℂ) • Fφ := by
    have heq := congrArg (fun w : ↥(h1RightSubmodule P.L₀_lt_L) ↦ valueIntervalL P.L₀ P.L w.1)
      (h.eq_φ n)
    simp only [Submodule.coe_sub, Submodule.coe_smul_of_tower, map_sub, map_smul,
      value_domEtaH1] at heq
    have hsm : ((μ n : ℂ) * I) • φv = I • Φn := by
      change ((μ n : ℂ) * I) • φv = I • ((μ n : ℂ) • φv); rw [smul_smul, mul_comm]
    rw [hsm] at heq; exact eq_sub_of_sub_eq heq
  have hμ_ne : (μ n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (h.freq_ne_zero n)
  have hφv_eq : φv = (μ n : ℂ)⁻¹ • Φn := by
    change φv = (μ n : ℂ)⁻¹ • ((μ n : ℂ) • φv); rw [smul_smul, inv_mul_cancel₀ hμ_ne, one_smul]
  have hexp1 : (P.a₂ : ℂ) * subintervalPair P.β₂ P.β₄ θ₁ φxx φv =
      -subintervalPair P.β₂ P.β₄ θ₁ Φn Φn -
        (I * ((|μ n| ^ (-ℓ) : ℝ) : ℂ)) * subintervalPair P.β₂ P.β₄ θ₁ Fφ Φn +
        (μ n : ℂ)⁻¹ * subintervalPair P.β₂ P.β₄ θ₁ gn Φn := by
    rw [← subintervalPair_smul_left P.L₀_lt_L hβ24.le hcI hdI, ha2_φxx, hη_eq, hφv_eq,
      subintervalPair_smul_right P.L₀_lt_L hβ24.le hcI hdI hθ₁_m hθ₁_abs, map_inv₀,
      Complex.conj_ofReal, subintervalPair_add_left P.L₀_lt_L hβ24.le hcI hdI hθ₁_m hθ₁_abs,
      subintervalPair_smul_left P.L₀_lt_L hβ24.le hcI hdI ((μ n : ℂ) * I),
      subintervalPair_sub_left P.L₀_lt_L hβ24.le hcI hdI hθ₁_m hθ₁_abs,
      subintervalPair_smul_left P.L₀_lt_L hβ24.le hcI hdI I Φn Φn,
      subintervalPair_smul_left P.L₀_lt_L hβ24.le hcI hdI ((|μ n| ^ (-ℓ) : ℝ) : ℂ) Fφ Φn]
    calc (μ n : ℂ)⁻¹ * ((μ n : ℂ) * I * (I * subintervalPair P.β₂ P.β₄ θ₁ Φn Φn -
            ((|μ n| ^ (-ℓ) : ℝ) : ℂ) * subintervalPair P.β₂ P.β₄ θ₁ Fφ Φn) +
            subintervalPair P.β₂ P.β₄ θ₁ gn Φn)
        = ((μ n : ℂ)⁻¹ * (μ n : ℂ)) * (I * I) * subintervalPair P.β₂ P.β₄ θ₁ Φn Φn -
            ((μ n : ℂ)⁻¹ * (μ n : ℂ)) * I * ((|μ n| ^ (-ℓ) : ℝ) : ℂ) *
              subintervalPair P.β₂ P.β₄ θ₁ Fφ Φn +
            (μ n : ℂ)⁻¹ * subintervalPair P.β₂ P.β₄ θ₁ gn Φn := by ring
      _ = _ := by rw [inv_mul_cancel₀ hμ_ne, Complex.I_mul_I]; ring
  have hexp2 : subintervalPair P.β₂ P.β₄ θ₁' φx φv =
      (μ n : ℂ)⁻¹ * subintervalPair P.β₂ P.β₄ θ₁' φx Φn := by
    rw [hφv_eq, subintervalPair_smul_right P.L₀_lt_L hβ24.le hcI hdI hθ₁'_c.measurable hθ₁'_abs,
      map_inv₀, Complex.conj_ofReal]
  have hmain := congrArg (fun z : ℂ ↦ P.a₂ * z.re) hibp
  rw [subintervalPair_re_self P.L₀_lt_L hβ24.le hcI hdI hθ₁_m hθ₁_abs φx, hexp2] at hmain
  have hre1 := congrArg Complex.re hexp1
  rw [Complex.re_ofReal_mul, Complex.add_re, Complex.sub_re, Complex.neg_re,
    subintervalPair_re_self P.L₀_lt_L hβ24.le hcI hdI hθ₁_m hθ₁_abs Φn] at hre1
  have hb1 : ∫ s in P.β₂..P.β₄, θ₁ s * ‖Φn s‖ ^ 2 ≤ SΦ n :=
    intervalIntegral.integral_mono_on hβ24.le
      ((intervalIntegrable_norm_sq_sub P.L₀_lt_L hcI hdI Φn).continuousOn_mul
        (continuous_hermiteBump hδ.β₂_lt_add_one hδ.β₄_sub_one_lt_β₄).continuousOn)
      (intervalIntegrable_norm_sq_sub P.L₀_lt_L hcI hdI Φn) fun s _ ↦
      mul_le_of_le_one_left (sq_nonneg _) (hermiteBump_le_one _ _ _ _ s)
  have hb2 : ((I * ((|μ n| ^ (-ℓ) : ℝ) : ℂ)) * subintervalPair P.β₂ P.β₄ θ₁ Fφ Φn).re ≤
      |μ n| ^ (-ℓ) * ‖(freqResidual P ℓ μ U n).φ‖ * Real.sqrt (SΦ n) := by
    refine (le_abs_self _).trans ((abs_re_mul_subintervalPair_le_norm_left P.L₀_lt_L hβ24.le
      hcI hdI hθ₁_m zero_le_one hθ₁_abs _ Fφ Φn).trans ?_)
    rw [norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (h.rpow_abs_pos (-ℓ) n), one_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (norm_valueIntervalL_le P.L₀ P.L _) (Real.sqrt_nonneg _)) (h.rpow_abs_pos (-ℓ) n).le
  have hgn_norm : ‖gn‖ ≤ ‖c₂MulL P‖ * M + ‖d₂MulL P‖ * M + 1 := by
    have hrpow := Real.rpow_le_one_of_one_le_of_nonpos h1 (neg_nonpos.mpr h.nonneg_ord)
    have h1' := ((c₂MulL P).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hM n).2.2.2.2.2.2.2 (norm_nonneg _))
    have h2' := ((d₂MulL P).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hM n).2.2.2.2.2.1 (norm_nonneg _))
    have h3' : ‖((|μ n| ^ (-ℓ) : ℝ) : ℂ) • (freqResidual P ℓ μ U n).η‖ ≤ 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (h.rpow_abs_pos (-ℓ) n)]
      exact (mul_le_mul hrpow (by simpa only [ηProjL_apply] using hFη1.le) (norm_nonneg _)
        zero_le_one).trans_eq (one_mul 1)
    exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1' h2')) h3')
  have hb3 : -((μ n : ℂ)⁻¹ * subintervalPair P.β₂ P.β₄ θ₁ gn Φn).re ≤
      (‖c₂MulL P‖ * M + ‖d₂MulL P‖ * M + 1) * (|μ n|⁻¹ * Real.sqrt (SΦ n)) := by
    refine (neg_le_abs _).trans ((abs_re_mul_subintervalPair_le_norm_left P.L₀_lt_L hβ24.le
      hcI hdI hθ₁_m zero_le_one hθ₁_abs _ gn Φn).trans ?_)
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, one_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgn_norm (Real.sqrt_nonneg _))
      (inv_nonneg.mpr (abs_nonneg _))).trans_eq (by ring)
  have hb4 : -(P.a₂ * ((μ n : ℂ)⁻¹ * subintervalPair P.β₂ P.β₄ θ₁' φx Φn).re) ≤
      (P.a₂ * (3 / δ) * M) * (|μ n|⁻¹ * Real.sqrt (SΦ n)) := by
    rw [← mul_neg]
    have hin : -((μ n : ℂ)⁻¹ * subintervalPair P.β₂ P.β₄ θ₁' φx Φn).re ≤
        (3 / δ * M) * (|μ n|⁻¹ * Real.sqrt (SΦ n)) := by
      refine (neg_le_abs _).trans ((abs_re_mul_subintervalPair_le_norm_left P.L₀_lt_L hβ24.le
        hcI hdI hθ₁'_c.measurable hM₁0 hθ₁'_abs _ φx Φn).trans ?_)
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hM n).2.2.2.2.1 hM₁0) (Real.sqrt_nonneg _))
        (inv_nonneg.mpr (abs_nonneg _))).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left hin P.a₂_pos.le).trans_eq (by ring)
  have hplat' := mul_le_mul_of_nonneg_left hplat P.a₂_pos.le
  refine (le_inv_mul_iff₀' P.a₂_pos).mpr ?_
  dsimp only [Kg]; simp only [Complex.sub_re, Complex.neg_re] at hmain; linarith

private def psiCutoffZ1 (P : TransmissionCoefficients) (μ : ℕ → ℝ)
    (U : ℕ → (systemOperator P).domain) (δ : ℝ) (n : ℕ) : ℂ :=
  let θ₂ := hermiteBump (P.β₂ + δ) (P.β₂ + 2 * δ) (P.β₃ - δ) P.β₃
  let ψx := derivIntervalL P.L₀ P.L (U n).1.ψ.1
  let φx := derivIntervalL P.L₀ P.L (U n).1.φ.1
  let ψxx := deriv2H2 (domPsiH2 (U n))
  let φxx := deriv2H2 (domPhiH2 (U n))
  let k : ℂ := I * (μ n : ℂ)⁻¹
  (P.c₂ : ℂ) * subintervalPair (P.β₂ + δ) P.β₃ θ₂ ψx ψx +
    ((μ n : ℂ) * I) * subintervalPair (P.β₂ + δ) P.β₃ θ₂ φx ψx -
    (k * (P.a₂ : ℂ)) * subintervalPair (P.β₂ + δ) P.β₃ θ₂ φxx ψxx

private def psiCutoffZ2 (P : TransmissionCoefficients) (μ : ℕ → ℝ)
    (U : ℕ → (systemOperator P).domain) (δ : ℝ) (n : ℕ) : ℂ :=
  let θ₂ := hermiteBump (P.β₂ + δ) (P.β₂ + 2 * δ) (P.β₃ - δ) P.β₃
  let ψx := derivIntervalL P.L₀ P.L (U n).1.ψ.1
  let φx := derivIntervalL P.L₀ P.L (U n).1.φ.1
  let ψxx := deriv2H2 (domPsiH2 (U n))
  let φxx := deriv2H2 (domPhiH2 (U n))
  let k : ℂ := I * (μ n : ℂ)⁻¹
  (P.a₂ : ℂ) * (((μ n : ℂ) * I) * subintervalPair (P.β₂ + δ) P.β₃ θ₂ ψx φx) -
    (k * (P.a₂ : ℂ)) * subintervalPair (P.β₂ + δ) P.β₃ θ₂ ψxx φxx

private lemma I_inv_norm_bounds {r ℓ : ℝ} (hr : r ≠ 0) (hr1 : 1 ≤ |r|) (hℓ : 0 ≤ ℓ) :
    let α : ℂ := ((|r| ^ (-ℓ) : ℝ) : ℂ)
    let k : ℂ := I * (r : ℂ)⁻¹
    k * ((r : ℂ) * I) = -1 ∧ ‖α‖ ≤ 1 ∧ ‖k‖ = |r|⁻¹ ∧ ‖k * α‖ ≤ |r|⁻¹ := by
  have hpos : 0 < |r| := abs_pos.mpr hr
  have hrpow : |r| ^ (-ℓ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr1 (neg_nonpos.mpr hℓ)
  have hk : (I * (r : ℂ)⁻¹) * ((r : ℂ) * I) = -1 := I_inv_mul_freq_I hr
  have hα : ‖((|r| ^ (-ℓ) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hpos _)]
    exact hrpow
  have hk_norm : ‖I * (r : ℂ)⁻¹‖ = |r|⁻¹ := by
    rw [norm_mul, norm_I, one_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
  have hkα : ‖(I * (r : ℂ)⁻¹) * ((|r| ^ (-ℓ) : ℝ) : ℂ)‖ ≤ |r|⁻¹ := by
    rw [norm_mul, hk_norm]
    exact mul_le_of_le_one_right (inv_nonneg.mpr (abs_nonneg _)) hα
  exact ⟨hk, hα, hk_norm, hkα⟩

private lemma psiCutoff_setup {P : TransmissionCoefficients} {δ : ℝ} (hδ : ValidCutoffStep P δ) :
    P.β₂ + δ < P.β₃ ∧ P.β₁ ≤ P.β₂ + δ ∧ P.β₃ ≤ P.β₄ ∧
      P.β₂ + δ ∈ Icc P.L₀ P.L ∧ P.β₃ ∈ Icc P.L₀ P.L ∧
      Measurable (hermiteBump (P.β₂ + δ) (P.β₂ + 2 * δ) (P.β₃ - δ) P.β₃) ∧
      Continuous (hermiteBumpDeriv (P.β₂ + δ) (P.β₂ + 2 * δ) (P.β₃ - δ) P.β₃) ∧
      (∀ s ∈ Ioo (P.β₂ + δ) P.β₃,
        |hermiteBump (P.β₂ + δ) (P.β₂ + 2 * δ) (P.β₃ - δ) P.β₃ s| ≤ 1) := by
  have hcd : P.β₂ + δ < P.β₃ := hδ.add_one_lt_β₃
  have hc₁ : P.β₁ ≤ P.β₂ + δ := (P.β₁_lt_β₂.trans hδ.β₂_lt_add_one).le
  have hd₄ : P.β₃ ≤ P.β₄ := P.β₃_lt_β₄.le
  have hcI : P.β₂ + δ ∈ Icc P.L₀ P.L :=
    ⟨P.L₀_lt_β₁.le.trans hc₁, hcd.le.trans (hd₄.trans P.β₄_lt_L.le)⟩
  have hdI : P.β₃ ∈ Icc P.L₀ P.L := ⟨hcI.1.trans hcd.le, hd₄.trans P.β₄_lt_L.le⟩
  exact ⟨hcd, hc₁, hd₄, hcI, hdI,
    (continuous_hermiteBump hδ.add_one_lt_add_two hδ.sub_one_lt_β₃).measurable,
    continuous_hermiteBumpDeriv hδ.add_one_lt_add_two hδ.sub_one_lt_β₃,
    fun s _ ↦ abs_hermiteBump_le_one _ _ _ _ s⟩

private lemma tendsto_psiCutoffZ1_norm (h : FreqResolventSeq P ℓ μ U) {δ : ℝ}
    (hδ : ValidCutoffStep P δ) :
    Tendsto (fun n ↦ ‖psiCutoffZ1 P μ U δ n‖) atTop (𝓝 0) := by
  set c := P.β₂ + δ; set d := P.β₃
  obtain ⟨hcd, hc₁, hd₄, hcI, hdI, hθ₂_m, hθ₂'_c, hθ₂_abs⟩ := psiCutoff_setup hδ
  have hc₂ : P.β₂ ≤ c := hδ.β₂_lt_add_one.le
  let θ₂ := hermiteBump (P.β₂ + δ) (P.β₂ + 2 * δ) (P.β₃ - δ) P.β₃
  let θ₂' := hermiteBumpDeriv (P.β₂ + δ) (P.β₂ + 2 * δ) (P.β₃ - δ) P.β₃
  have hθ₂'_abs : ∀ s ∈ Ioo c d, |θ₂' s| ≤ 3 / δ := fun s _ ↦
    abs_hermiteBumpDeriv_step_le (a₁ := P.β₂ + δ) (a₂ := P.β₂ + 2 * δ) (b₁ := P.β₃ - δ)
      (b₂ := P.β₃) hδ.pos (by ring) (by ring) s
  have hM₂0 : 0 ≤ 3 / δ := div_nonneg (by norm_num) hδ.pos.le
  obtain ⟨M, hMpos, hM⟩ := h.norm_coord_bounded
  have hη_t : Tendsto (fun n ↦ Real.sqrt (∫ s in P.β₂..P.β₄, ‖(U n).1.η s‖ ^ 2))
      atTop (𝓝 0) := by
    have ho := h.isLittleO_sqrt_rpow
      (fun _ ↦ intervalIntegral.integral_nonneg (P.β₂_lt_β₃.trans P.β₃_lt_β₄).le
        fun _ _ ↦ sq_nonneg _) (eta_damping_isLittleO h)
    exact h.tendsto_zero_of_isLittleO_rpow_nonpos (by linarith [h.nonneg_ord]) ho
  have hφx_t : Tendsto
      (fun n ↦ Real.sqrt (∫ s in (P.β₂ + δ)..(P.β₄ - δ),
        ‖derivIntervalL P.L₀ P.L (U n).1.φ.1 s‖ ^ 2)) atTop (𝓝 0) := by
    have ho := h.isLittleO_sqrt_rpow
      (fun _ ↦ intervalIntegral.integral_nonneg hδ.add_one_lt_β₄_sub_one.le
        fun _ _ ↦ sq_nonneg _) (deriv_phi_cutoff_isLittleO h hδ)
    have hmin : -min ℓ (ℓ / 2 + 1) / 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_min h.nonneg_ord
        (by linarith [h.nonneg_ord]))) zero_le_two
    exact h.tendsto_zero_of_isLittleO_rpow_nonpos hmin ho
  let CΨ := M + ‖c₂MulL P‖ * M + 1
  let K₁ := ‖ηProjL P‖ * CΨ + ‖φProjL P‖ * M
  let K₂ := |P.c₂| * M + |P.c₂| * ((3 / δ) * M * M) + P.d₂ * M + P.d₂ * ((3 / δ) * M * M)
  let K₃ := (3 / δ) * M
  let K₄ := P.d₂ * M
  have hlim : Tendsto (fun n ↦ K₁ * ‖freqResidual P ℓ μ U n‖ + K₂ * |μ n|⁻¹ +
      K₃ * Real.sqrt (∫ s in P.β₂..P.β₄, ‖(U n).1.η s‖ ^ 2) +
      K₄ * Real.sqrt (∫ s in (P.β₂ + δ)..(P.β₄ - δ),
        ‖derivIntervalL P.L₀ P.L (U n).1.φ.1 s‖ ^ 2)) atTop (𝓝 0) := by
    simpa using (((h.tendsto_norm_freqResidual.const_mul K₁).add
      (h.tendsto_inv_abs.const_mul K₂)).add (hη_t.const_mul K₃)).add (hφx_t.const_mul K₄)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [h.eventually_one_le_abs,
    (h.tendsto_proj_norm_zero (φProjL P)).eventually (gt_mem_nhds zero_lt_one),
    (h.tendsto_proj_norm_zero (ψProjL P)).eventually (gt_mem_nhds zero_lt_one),
    (h.tendsto_proj_norm_zero (ξProjL P)).eventually (gt_mem_nhds zero_lt_one)]
    with n h1 hFφ1 hFψ1 hFξ1
  have hinv1 : |μ n|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  have hμ_ne : (μ n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (h.freq_ne_zero n)
  let η := (U n).1.η; let ξ := (U n).1.ξ
  let φx := derivIntervalL P.L₀ P.L (U n).1.φ.1
  let ψx := derivIntervalL P.L₀ P.L (U n).1.ψ.1
  let φxx := deriv2H2 (domPhiH2 (U n)); let ψxx := deriv2H2 (domPsiH2 (U n))
  let F := freqResidual P ℓ μ U n
  let Fφx := derivIntervalL P.L₀ P.L F.φ.1; let Fψx := derivIntervalL P.L₀ P.L F.ψ.1
  let α : ℂ := ((|μ n| ^ (-ℓ) : ℝ) : ℂ)
  let k : ℂ := I * (μ n : ℂ)⁻¹
  have hM_η : ‖η‖ ≤ M := (hM n).2.2.2.2.2.1
  have hM_ψx : ‖ψx‖ ≤ M := (hM n).2.2.2.2.2.2.1
  have hM_ξ : ‖ξ‖ ≤ M := (hM n).2.2.2.2.2.2.2
  obtain ⟨hk, hα_norm, hk_norm, hkα_le⟩ := I_inv_norm_bounds (h.freq_ne_zero n) h1 h.nonneg_ord
  have hibp_ηψ : subintervalPair c d θ₂ η ψxx =
      -(((μ n : ℂ) * I) * subintervalPair c d θ₂ φx ψx -
          α * subintervalPair c d θ₂ Fφx ψx) - subintervalPair c d θ₂' η ψx := by
    have hi : subintervalPair c d θ₂ (derivIntervalL P.L₀ P.L (domEtaH1 (U n)).1) ψx =
        -subintervalPair c d θ₂ η ψxx - subintervalPair c d θ₂' η ψx := by
      have hi0 := ibp_zero_boundary_subintervalPair P.L₀_lt_L (domEtaH1 (U n)).1
        (deriv1H2 (domPsiH2 (U n))) hcd.le hcI hdI
        (fun s _ ↦ hasDerivAt_hermiteBump hδ.add_one_lt_add_two hδ.sub_one_lt_β₃ s)
        hθ₂'_c.continuousOn (hermiteBump_of_le hδ.add_one_lt_add_two le_rfl)
        (hermiteBump_of_ge hδ.sub_one_lt_β₃ le_rfl)
      rw [value_domEtaH1, valueIntervalL_deriv1H2, ← deriv2H2_def] at hi0
      change subintervalPair c d θ₂ η ψxx = _ at hi0
      rw [hi0]; ring
    have hd_φ : derivIntervalL P.L₀ P.L (domEtaH1 (U n)).1 =
        ((μ n : ℂ) * I) • φx - α • Fφx := h.deriv_eq_φ n
    rw [hd_φ, subintervalPair_sub_left P.L₀_lt_L hcd.le hcI hdI hθ₂_m hθ₂_abs,
      subintervalPair_smul_left P.L₀_lt_L hcd.le hcI hdI,
      subintervalPair_smul_left P.L₀_lt_L hcd.le hcI hdI] at hi
    linear_combination hi
  have hibp_ξψ : subintervalPair c d θ₂ ξ ψxx =
      -(((μ n : ℂ) * I) * subintervalPair c d θ₂ ψx ψx -
          α * subintervalPair c d θ₂ Fψx ψx) - subintervalPair c d θ₂' ξ ψx := by
    have hi : subintervalPair c d θ₂ (derivIntervalL P.L₀ P.L (domXiH1 (U n)).1) ψx =
        -subintervalPair c d θ₂ ξ ψxx - subintervalPair c d θ₂' ξ ψx := by
      have hi0 := ibp_zero_boundary_subintervalPair P.L₀_lt_L (domXiH1 (U n)).1
        (deriv1H2 (domPsiH2 (U n))) hcd.le hcI hdI
        (fun s _ ↦ hasDerivAt_hermiteBump hδ.add_one_lt_add_two hδ.sub_one_lt_β₃ s)
        hθ₂'_c.continuousOn (hermiteBump_of_le hδ.add_one_lt_add_two le_rfl)
        (hermiteBump_of_ge hδ.sub_one_lt_β₃ le_rfl)
      rw [value_domXiH1, valueIntervalL_deriv1H2, ← deriv2H2_def] at hi0
      change subintervalPair c d θ₂ ξ ψxx = _ at hi0
      rw [hi0]; ring
    have hd_ψ : derivIntervalL P.L₀ P.L (domXiH1 (U n)).1 =
        ((μ n : ℂ) * I) • ψx - α • Fψx := h.deriv_eq_ψ n
    rw [hd_ψ, subintervalPair_sub_left P.L₀_lt_L hcd.le hcI hdI hθ₂_m hθ₂_abs,
      subintervalPair_smul_left P.L₀_lt_L hcd.le hcI hdI,
      subintervalPair_smul_left P.L₀_lt_L hcd.le hcI hdI] at hi
    linear_combination hi
  have heq_η : ((μ n : ℂ) * I) • η - (P.a₂ : ℂ) • φxx + c₂MulL P ξ + d₂MulL P η = α • F.η :=
    h.eq_η n
  have heq_ξ : ((μ n : ℂ) * I) • ξ - ψxx - c₂MulL P η = α • F.ξ := h.eq_ξ n
  have hZ1_def : psiCutoffZ1 P μ U δ n = (P.c₂ : ℂ) * subintervalPair c d θ₂ ψx ψx +
      ((μ n : ℂ) * I) * subintervalPair c d θ₂ φx ψx -
      (k * (P.a₂ : ℂ)) * subintervalPair c d θ₂ φxx ψxx := rfl
  have hk_def : k = I * (μ n : ℂ)⁻¹ := rfl
  have hZ1_eq : psiCutoffZ1 P μ U δ n =
      ((I * α) * subintervalPair c d θ₂ F.η ((μ n : ℂ)⁻¹ • ψxx) +
        α * subintervalPair c d θ₂ Fφx ψx) +
      (-subintervalPair c d θ₂' η ψx - (P.d₂ : ℂ) * subintervalPair c d θ₂ φx ψx) +
      (-((P.c₂ : ℂ) * (k * α)) * subintervalPair c d θ₂ Fψx ψx +
        ((P.c₂ : ℂ) * k) * subintervalPair c d θ₂' ξ ψx -
        ((P.d₂ : ℂ) * (k * α)) * subintervalPair c d θ₂ Fφx ψx +
        ((P.d₂ : ℂ) * k) * subintervalPair c d θ₂' η ψx) := by
    have he := congrArg (fun w ↦ k * subintervalPair c d θ₂ w ψxx) heq_η
    have hsm_r : (I * α) * subintervalPair c d θ₂ F.η ((μ n : ℂ)⁻¹ • ψxx) =
        k * (α * subintervalPair c d θ₂ F.η ψxx) := by
      rw [subintervalPair_smul_right P.L₀_lt_L hcd.le hcI hdI hθ₂_m hθ₂_abs,
        map_inv₀, Complex.conj_ofReal, hk_def]; ring
    rw [subintervalPair_add_left P.L₀_lt_L hcd.le hcI hdI hθ₂_m hθ₂_abs,
      subintervalPair_add_left P.L₀_lt_L hcd.le hcI hdI hθ₂_m hθ₂_abs,
      subintervalPair_sub_left P.L₀_lt_L hcd.le hcI hdI hθ₂_m hθ₂_abs,
      subintervalPair_smul_left P.L₀_lt_L hcd.le hcI hdI,
      subintervalPair_smul_left P.L₀_lt_L hcd.le hcI hdI,
      subintervalPair_smul_left P.L₀_lt_L hcd.le hcI hdI,
      subintervalPair_c₂MulL_const hcd.le hc₁ le_rfl,
      subintervalPair_d₂MulL_const hcd.le hc₂ hd₄,
      hibp_ηψ, hibp_ξψ] at he
    rw [hZ1_def, hsm_r]
    linear_combination he -
      (-(((μ n : ℂ) * I) * subintervalPair c d θ₂ φx ψx -
          α * subintervalPair c d θ₂ Fφx ψx) -
        subintervalPair c d θ₂' η ψx -
        (P.c₂ : ℂ) * subintervalPair c d θ₂ ψx ψx -
        (P.d₂ : ℂ) * subintervalPair c d θ₂ φx ψx) * hk
  have hψxx_n : ‖(μ n : ℂ)⁻¹ • ψxx‖ ≤ CΨ := by
    have hψxx_eq : ψxx = ((μ n : ℂ) * I) • ξ - c₂MulL P η - α • F.ξ := by
      rw [← sub_eq_zero]; convert sub_eq_zero.mpr heq_ξ.symm using 1; abel
    have hsm : (μ n : ℂ)⁻¹ • ψxx = I • ξ - (μ n : ℂ)⁻¹ • c₂MulL P η -
        ((μ n : ℂ)⁻¹ * α) • F.ξ := by
      rw [hψxx_eq, smul_sub, smul_sub, smul_smul, smul_smul,
        show (μ n : ℂ)⁻¹ * ((μ n : ℂ) * I) = ((μ n : ℂ)⁻¹ * (μ n : ℂ)) * I by ring,
        inv_mul_cancel₀ hμ_ne, one_mul]
    rw [hsm]
    have b1 : ‖I • ξ‖ ≤ M := by rw [norm_smul, norm_I, one_mul]; exact hM_ξ
    have b2 : ‖(μ n : ℂ)⁻¹ • c₂MulL P η‖ ≤ ‖c₂MulL P‖ * M := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) hinv1).trans
        (((c₂MulL P).le_opNorm _).trans (mul_le_mul_of_nonneg_left hM_η (norm_nonneg _)))
    have b3 : ‖((μ n : ℂ)⁻¹ * α) • F.ξ‖ ≤ 1 := by
      rw [norm_smul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul (mul_le_mul hinv1 hα_norm (norm_nonneg _) zero_le_one |>.trans_eq
        (one_mul 1)) (by simpa only [ξProjL_apply] using hFξ1.le) (norm_nonneg _)
        zero_le_one).trans_eq (one_mul 1)
    exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add b1 b2)) b3)
  have hsη : Real.sqrt (∫ s in c..d, ‖η s‖ ^ 2) ≤
      Real.sqrt (∫ s in P.β₂..P.β₄, ‖η s‖ ^ 2) :=
    Real.sqrt_le_sqrt (intervalIntegral_norm_sq_mono P.L₀_lt_L
      (P.L₀_lt_β₁.trans P.β₁_lt_β₂).le hc₂ hcd.le hd₄ P.β₄_lt_L.le η)
  have hsφx : Real.sqrt (∫ s in c..d, ‖φx s‖ ^ 2) ≤
      Real.sqrt (∫ s in (P.β₂ + δ)..(P.β₄ - δ), ‖φx s‖ ^ 2) :=
    Real.sqrt_le_sqrt (intervalIntegral_norm_sq_mono P.L₀_lt_L hcI.1 le_rfl hcd.le
      hδ.β₃_lt_β₄_sub_one.le (hδ.β₄_sub_one_lt_β₄.trans P.β₄_lt_L).le φx)
  have hFφ_coe : ‖F.φ.1‖ = ‖φProjL P F‖ :=
    (Submodule.norm_coe F.φ).trans (congrArg norm (φProjL_apply P F).symm)
  have hFψ_coe : ‖F.ψ.1‖ = ‖ψProjL P F‖ :=
    (Submodule.norm_coe F.ψ).trans (congrArg norm (ψProjL_apply P F).symm)
  have hFφx_le : ‖Fφx‖ ≤ ‖φProjL P‖ * ‖F‖ :=
    ((norm_derivIntervalL_le P.L₀ P.L F.φ.1).trans_eq hFφ_coe).trans ((φProjL P).le_opNorm F)
  have hFη_le : ‖F.η‖ ≤ ‖ηProjL P‖ * ‖F‖ := by
    simpa only [ηProjL_apply] using (ηProjL P).le_opNorm F
  have hFφx_1 : ‖Fφx‖ ≤ 1 :=
    ((norm_derivIntervalL_le P.L₀ P.L F.φ.1).trans_eq hFφ_coe).trans hFφ1.le
  have hFψx_1 : ‖Fψx‖ ≤ 1 :=
    ((norm_derivIntervalL_le P.L₀ P.L F.ψ.1).trans_eq hFψ_coe).trans hFψ1.le
  have b11 : ‖(I * α) * subintervalPair c d θ₂ F.η ((μ n : ℂ)⁻¹ • ψxx)‖ ≤
      (‖ηProjL P‖ * CΨ) * ‖F‖ := by
    rw [norm_mul, norm_mul, norm_I, one_mul]
    have hp := norm_pair_unit_le_norms P.L₀_lt_L hcd.le hcI hdI hθ₂_m hθ₂_abs hFη_le hψxx_n
    calc ‖α‖ * ‖subintervalPair c d θ₂ F.η ((μ n : ℂ)⁻¹ • ψxx)‖
        ≤ 1 * ((‖ηProjL P‖ * ‖F‖) * CΨ) := mul_le_mul hα_norm hp (norm_nonneg _) zero_le_one
      _ = (‖ηProjL P‖ * CΨ) * ‖F‖ := by ring
  have b12 : ‖α * subintervalPair c d θ₂ Fφx ψx‖ ≤ (‖φProjL P‖ * M) * ‖F‖ := by
    rw [norm_mul]
    have hp := norm_pair_unit_le_norms P.L₀_lt_L hcd.le hcI hdI hθ₂_m hθ₂_abs hFφx_le hM_ψx
    calc ‖α‖ * ‖subintervalPair c d θ₂ Fφx ψx‖
        ≤ 1 * ((‖φProjL P‖ * ‖F‖) * M) := mul_le_mul hα_norm hp (norm_nonneg _) zero_le_one
      _ = (‖φProjL P‖ * M) * ‖F‖ := by ring
  have b13 : ‖subintervalPair c d θ₂' η ψx‖ ≤
      K₃ * Real.sqrt (∫ s in P.β₂..P.β₄, ‖η s‖ ^ 2) := by
    rw [subintervalPair_conj P.L₀_lt_L hcd.le hcI hdI hθ₂'_c.measurable hθ₂'_abs,
      RCLike.norm_conj]
    exact (norm_subintervalPair_le_norm_left P.L₀_lt_L hcd.le hcI hdI hθ₂'_c.measurable hM₂0
      hθ₂'_abs ψx η).trans (mul_le_mul (mul_le_mul_of_nonneg_left hM_ψx hM₂0)
      hsη (Real.sqrt_nonneg _) (mul_nonneg hM₂0 hMpos.le))
  have b14 : ‖(P.d₂ : ℂ) * subintervalPair c d θ₂ φx ψx‖ ≤
      K₄ * Real.sqrt (∫ s in (P.β₂ + δ)..(P.β₄ - δ), ‖φx s‖ ^ 2) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos P.d₂_pos,
      subintervalPair_conj P.L₀_lt_L hcd.le hcI hdI hθ₂_m hθ₂_abs, RCLike.norm_conj]
    have hp := norm_pair_unit_le_norm_left P.L₀_lt_L hcd.le hcI hdI hθ₂_m hθ₂_abs hM_ψx hsφx
    calc P.d₂ * ‖subintervalPair c d θ₂ ψx φx‖
        ≤ P.d₂ * (M * Real.sqrt (∫ s in (P.β₂ + δ)..(P.β₄ - δ), ‖φx s‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hp P.d₂_pos.le
      _ = K₄ * Real.sqrt (∫ s in (P.β₂ + δ)..(P.β₄ - δ), ‖φx s‖ ^ 2) := by dsimp [K₄]; ring
  have b15 : ‖-((P.c₂ : ℂ) * (k * α)) * subintervalPair c d θ₂ Fψx ψx +
        ((P.c₂ : ℂ) * k) * subintervalPair c d θ₂' ξ ψx -
        ((P.d₂ : ℂ) * (k * α)) * subintervalPair c d θ₂ Fφx ψx +
        ((P.d₂ : ℂ) * k) * subintervalPair c d θ₂' η ψx‖ ≤ K₂ * |μ n|⁻¹ := by
    have p1 : ‖-((P.c₂ : ℂ) * (k * α)) * subintervalPair c d θ₂ Fψx ψx‖ ≤
        (|P.c₂| * M) * |μ n|⁻¹ := by
      rw [norm_mul, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hp := (norm_pair_unit_le_norms P.L₀_lt_L hcd.le hcI hdI hθ₂_m hθ₂_abs
        hFψx_1 hM_ψx).trans_eq (one_mul M)
      calc (|P.c₂| * ‖k * α‖) * ‖subintervalPair c d θ₂ Fψx ψx‖
          ≤ (|P.c₂| * |μ n|⁻¹) * M := mul_le_mul
            (mul_le_mul_of_nonneg_left hkα_le (abs_nonneg _)) hp (norm_nonneg _)
            (mul_nonneg (abs_nonneg _) (inv_nonneg.mpr (abs_nonneg _)))
        _ = (|P.c₂| * M) * |μ n|⁻¹ := by ring
    have p2 : ‖((P.c₂ : ℂ) * k) * subintervalPair c d θ₂' ξ ψx‖ ≤
        (|P.c₂| * ((3 / δ) * M * M)) * |μ n|⁻¹ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hk_norm]
      have hp := (norm_subintervalPair_le_norms P.L₀_lt_L hcd.le hcI hdI hθ₂'_c.measurable hM₂0
        hθ₂'_abs ξ ψx).trans (mul_le_mul
          (mul_le_mul_of_nonneg_left hM_ξ hM₂0) hM_ψx (norm_nonneg _) (mul_nonneg hM₂0 hMpos.le))
      calc (|P.c₂| * |μ n|⁻¹) * ‖subintervalPair c d θ₂' ξ ψx‖
          ≤ (|P.c₂| * |μ n|⁻¹) * ((3 / δ) * M * M) :=
            mul_le_mul_of_nonneg_left hp (mul_nonneg (abs_nonneg _)
              (inv_nonneg.mpr (abs_nonneg _)))
        _ = (|P.c₂| * ((3 / δ) * M * M)) * |μ n|⁻¹ := by ring
    have p3 : ‖((P.d₂ : ℂ) * (k * α)) * subintervalPair c d θ₂ Fφx ψx‖ ≤
        (P.d₂ * M) * |μ n|⁻¹ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos P.d₂_pos]
      have hp := (norm_pair_unit_le_norms P.L₀_lt_L hcd.le hcI hdI hθ₂_m hθ₂_abs
        hFφx_1 hM_ψx).trans_eq (one_mul M)
      calc (P.d₂ * ‖k * α‖) * ‖subintervalPair c d θ₂ Fφx ψx‖
          ≤ (P.d₂ * |μ n|⁻¹) * M := mul_le_mul
            (mul_le_mul_of_nonneg_left hkα_le P.d₂_pos.le) hp (norm_nonneg _)
            (mul_nonneg P.d₂_pos.le (inv_nonneg.mpr (abs_nonneg _)))
        _ = (P.d₂ * M) * |μ n|⁻¹ := by ring
    have p4 : ‖((P.d₂ : ℂ) * k) * subintervalPair c d θ₂' η ψx‖ ≤
        (P.d₂ * ((3 / δ) * M * M)) * |μ n|⁻¹ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos P.d₂_pos, hk_norm]
      have hp := (norm_subintervalPair_le_norms P.L₀_lt_L hcd.le hcI hdI hθ₂'_c.measurable hM₂0
        hθ₂'_abs η ψx).trans (mul_le_mul
          (mul_le_mul_of_nonneg_left hM_η hM₂0) hM_ψx (norm_nonneg _) (mul_nonneg hM₂0 hMpos.le))
      calc (P.d₂ * |μ n|⁻¹) * ‖subintervalPair c d θ₂' η ψx‖
          ≤ (P.d₂ * |μ n|⁻¹) * ((3 / δ) * M * M) :=
            mul_le_mul_of_nonneg_left hp (mul_nonneg P.d₂_pos.le
              (inv_nonneg.mpr (abs_nonneg _)))
        _ = (P.d₂ * ((3 / δ) * M * M)) * |μ n|⁻¹ := by ring
    have hna1 := norm_add_le
      (-((P.c₂ : ℂ) * (k * α)) * subintervalPair c d θ₂ Fψx ψx +
        ((P.c₂ : ℂ) * k) * subintervalPair c d θ₂' ξ ψx -
        ((P.d₂ : ℂ) * (k * α)) * subintervalPair c d θ₂ Fφx ψx)
      (((P.d₂ : ℂ) * k) * subintervalPair c d θ₂' η ψx)
    have hns1 := norm_sub_le
      (-((P.c₂ : ℂ) * (k * α)) * subintervalPair c d θ₂ Fψx ψx +
        ((P.c₂ : ℂ) * k) * subintervalPair c d θ₂' ξ ψx)
      (((P.d₂ : ℂ) * (k * α)) * subintervalPair c d θ₂ Fφx ψx)
    have hna2 := norm_add_le (-((P.c₂ : ℂ) * (k * α)) * subintervalPair c d θ₂ Fψx ψx)
      (((P.c₂ : ℂ) * k) * subintervalPair c d θ₂' ξ ψx)
    dsimp only [K₂]; linarith
  rw [hZ1_eq]
  have s0 := norm_add_le
    (((I * α) * subintervalPair c d θ₂ F.η ((μ n : ℂ)⁻¹ • ψxx) +
        α * subintervalPair c d θ₂ Fφx ψx) +
      (-subintervalPair c d θ₂' η ψx - (P.d₂ : ℂ) * subintervalPair c d θ₂ φx ψx))
    (-((P.c₂ : ℂ) * (k * α)) * subintervalPair c d θ₂ Fψx ψx +
      ((P.c₂ : ℂ) * k) * subintervalPair c d θ₂' ξ ψx -
      ((P.d₂ : ℂ) * (k * α)) * subintervalPair c d θ₂ Fφx ψx +
      ((P.d₂ : ℂ) * k) * subintervalPair c d θ₂' η ψx)
  have s1 := norm_add_le
    ((I * α) * subintervalPair c d θ₂ F.η ((μ n : ℂ)⁻¹ • ψxx) +
      α * subintervalPair c d θ₂ Fφx ψx)
    (-subintervalPair c d θ₂' η ψx - (P.d₂ : ℂ) * subintervalPair c d θ₂ φx ψx)
  have s2 := norm_add_le
    ((I * α) * subintervalPair c d θ₂ F.η ((μ n : ℂ)⁻¹ • ψxx))
    (α * subintervalPair c d θ₂ Fφx ψx)
  have s3 : ‖-subintervalPair c d θ₂' η ψx - (P.d₂ : ℂ) * subintervalPair c d θ₂ φx ψx‖ ≤
      ‖subintervalPair c d θ₂' η ψx‖ + ‖(P.d₂ : ℂ) * subintervalPair c d θ₂ φx ψx‖ :=
    (norm_sub_le _ _).trans_eq (by rw [norm_neg])
  change _ ≤ K₁ * ‖F‖ + K₂ * |μ n|⁻¹ + K₃ * Real.sqrt (∫ s in P.β₂..P.β₄, ‖η s‖ ^ 2) +
    K₄ * Real.sqrt (∫ s in (P.β₂ + δ)..(P.β₄ - δ), ‖φx s‖ ^ 2)
  dsimp only [K₁]; linarith

private lemma tendsto_psiCutoffZ2_norm (h : FreqResolventSeq P ℓ μ U) {δ : ℝ}
    (hδ : ValidCutoffStep P δ) :
    Tendsto (fun n ↦ ‖psiCutoffZ2 P μ U δ n‖) atTop (𝓝 0) := by
  set c := P.β₂ + δ; set d := P.β₃
  obtain ⟨hcd, hc₁, -, hcI, hdI, hθ₂_m, hθ₂'_c, hθ₂_abs⟩ := psiCutoff_setup hδ
  let θ₂ := hermiteBump (P.β₂ + δ) (P.β₂ + 2 * δ) (P.β₃ - δ) P.β₃
  let θ₂' := hermiteBumpDeriv (P.β₂ + δ) (P.β₂ + 2 * δ) (P.β₃ - δ) P.β₃
  have hθ₂'_abs : ∀ s ∈ Ioo c d, |θ₂' s| ≤ 3 / δ := fun s _ ↦
    abs_hermiteBumpDeriv_step_le (a₁ := P.β₂ + δ) (a₂ := P.β₂ + 2 * δ) (b₁ := P.β₃ - δ)
      (b₂ := P.β₃) hδ.pos (by ring) (by ring) s
  have hM₂0 : 0 ≤ 3 / δ := div_nonneg (by norm_num) hδ.pos.le
  obtain ⟨M, hMpos, hM⟩ := h.norm_coord_bounded
  have hφx_t : Tendsto
      (fun n ↦ Real.sqrt (∫ s in (P.β₂ + δ)..(P.β₄ - δ),
        ‖derivIntervalL P.L₀ P.L (U n).1.φ.1 s‖ ^ 2)) atTop (𝓝 0) := by
    have ho := h.isLittleO_sqrt_rpow
      (fun _ ↦ intervalIntegral.integral_nonneg hδ.add_one_lt_β₄_sub_one.le
        fun _ _ ↦ sq_nonneg _) (deriv_phi_cutoff_isLittleO h hδ)
    have hmin : -min ℓ (ℓ / 2 + 1) / 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_min h.nonneg_ord
        (by linarith [h.nonneg_ord]))) zero_le_two
    exact h.tendsto_zero_of_isLittleO_rpow_nonpos hmin ho
  let CΦ := M + ‖c₂MulL P‖ * M + ‖d₂MulL P‖ * M + 1
  let L₁ := ‖ξProjL P‖ * CΦ + P.a₂ * ‖ψProjL P‖ * M
  let L₂ := P.a₂ * |P.c₂| * M + P.a₂ * |P.c₂| * ((3 / δ) * M * M)
  let L₃ := P.a₂ * ((3 / δ) * M) + P.a₂ * |P.c₂| * M
  have hlim : Tendsto (fun n ↦ L₁ * ‖freqResidual P ℓ μ U n‖ + L₂ * |μ n|⁻¹ +
      L₃ * Real.sqrt (∫ s in (P.β₂ + δ)..(P.β₄ - δ),
        ‖derivIntervalL P.L₀ P.L (U n).1.φ.1 s‖ ^ 2)) atTop (𝓝 0) := by
    simpa using ((h.tendsto_norm_freqResidual.const_mul L₁).add
      (h.tendsto_inv_abs.const_mul L₂)).add (hφx_t.const_mul L₃)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [h.eventually_one_le_abs,
    (h.tendsto_proj_norm_zero (φProjL P)).eventually (gt_mem_nhds zero_lt_one),
    (h.tendsto_proj_norm_zero (ηProjL P)).eventually (gt_mem_nhds zero_lt_one)]
    with n h1 hFφ1 hFη1
  have hinv1 : |μ n|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  have hμ_ne : (μ n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (h.freq_ne_zero n)
  let η := (U n).1.η; let ξ := (U n).1.ξ
  let φx := derivIntervalL P.L₀ P.L (U n).1.φ.1
  let ψx := derivIntervalL P.L₀ P.L (U n).1.ψ.1
  let φxx := deriv2H2 (domPhiH2 (U n)); let ψxx := deriv2H2 (domPsiH2 (U n))
  let F := freqResidual P ℓ μ U n
  let Fφx := derivIntervalL P.L₀ P.L F.φ.1; let Fψx := derivIntervalL P.L₀ P.L F.ψ.1
  let α : ℂ := ((|μ n| ^ (-ℓ) : ℝ) : ℂ)
  let k : ℂ := I * (μ n : ℂ)⁻¹
  have hM_φx : ‖φx‖ ≤ M := (hM n).2.2.2.2.1
  have hM_η : ‖η‖ ≤ M := (hM n).2.2.2.2.2.1
  have hM_ξ : ‖ξ‖ ≤ M := (hM n).2.2.2.2.2.2.2
  obtain ⟨hk, hα_norm, hk_norm, hkα_le⟩ := I_inv_norm_bounds (h.freq_ne_zero n) h1 h.nonneg_ord
  have hibp_ξφ : subintervalPair c d θ₂ ξ φxx =
      -(((μ n : ℂ) * I) * subintervalPair c d θ₂ ψx φx -
          α * subintervalPair c d θ₂ Fψx φx) - subintervalPair c d θ₂' ξ φx := by
    have hi : subintervalPair c d θ₂ (derivIntervalL P.L₀ P.L (domXiH1 (U n)).1) φx =
        -subintervalPair c d θ₂ ξ φxx - subintervalPair c d θ₂' ξ φx := by
      have hi0 := ibp_zero_boundary_subintervalPair P.L₀_lt_L (domXiH1 (U n)).1
        (deriv1H2 (domPhiH2 (U n))) hcd.le hcI hdI
        (fun s _ ↦ hasDerivAt_hermiteBump hδ.add_one_lt_add_two hδ.sub_one_lt_β₃ s)
        hθ₂'_c.continuousOn (hermiteBump_of_le hδ.add_one_lt_add_two le_rfl)
        (hermiteBump_of_ge hδ.sub_one_lt_β₃ le_rfl)
      rw [value_domXiH1, valueIntervalL_deriv1H2, ← deriv2H2_def] at hi0
      change subintervalPair c d θ₂ ξ φxx = _ at hi0
      rw [hi0]; ring
    have hd_ψ : derivIntervalL P.L₀ P.L (domXiH1 (U n)).1 =
        ((μ n : ℂ) * I) • ψx - α • Fψx := h.deriv_eq_ψ n
    rw [hd_ψ, subintervalPair_sub_left P.L₀_lt_L hcd.le hcI hdI hθ₂_m hθ₂_abs,
      subintervalPair_smul_left P.L₀_lt_L hcd.le hcI hdI,
      subintervalPair_smul_left P.L₀_lt_L hcd.le hcI hdI] at hi
    linear_combination hi
  have hibp_ηφ : subintervalPair c d θ₂ η φxx =
      -(((μ n : ℂ) * I) * subintervalPair c d θ₂ φx φx -
          α * subintervalPair c d θ₂ Fφx φx) - subintervalPair c d θ₂' η φx := by
    have hi : subintervalPair c d θ₂ (derivIntervalL P.L₀ P.L (domEtaH1 (U n)).1) φx =
        -subintervalPair c d θ₂ η φxx - subintervalPair c d θ₂' η φx := by
      have hi0 := ibp_zero_boundary_subintervalPair P.L₀_lt_L (domEtaH1 (U n)).1
        (deriv1H2 (domPhiH2 (U n))) hcd.le hcI hdI
        (fun s _ ↦ hasDerivAt_hermiteBump hδ.add_one_lt_add_two hδ.sub_one_lt_β₃ s)
        hθ₂'_c.continuousOn (hermiteBump_of_le hδ.add_one_lt_add_two le_rfl)
        (hermiteBump_of_ge hδ.sub_one_lt_β₃ le_rfl)
      rw [value_domEtaH1, valueIntervalL_deriv1H2, ← deriv2H2_def] at hi0
      change subintervalPair c d θ₂ η φxx = _ at hi0
      rw [hi0]; ring
    have hd_φ : derivIntervalL P.L₀ P.L (domEtaH1 (U n)).1 =
        ((μ n : ℂ) * I) • φx - α • Fφx := h.deriv_eq_φ n
    rw [hd_φ, subintervalPair_sub_left P.L₀_lt_L hcd.le hcI hdI hθ₂_m hθ₂_abs,
      subintervalPair_smul_left P.L₀_lt_L hcd.le hcI hdI,
      subintervalPair_smul_left P.L₀_lt_L hcd.le hcI hdI] at hi
    linear_combination hi
  have heq_η : ((μ n : ℂ) * I) • η - (P.a₂ : ℂ) • φxx + c₂MulL P ξ + d₂MulL P η = α • F.η :=
    h.eq_η n
  have heq_ξ : ((μ n : ℂ) * I) • ξ - ψxx - c₂MulL P η = α • F.ξ := h.eq_ξ n
  have hZ2_def : psiCutoffZ2 P μ U δ n =
      (P.a₂ : ℂ) * (((μ n : ℂ) * I) * subintervalPair c d θ₂ ψx φx) -
      (k * (P.a₂ : ℂ)) * subintervalPair c d θ₂ ψxx φxx := rfl
  have hk_def : k = I * (μ n : ℂ)⁻¹ := rfl
  have hZ2_eq : psiCutoffZ2 P μ U δ n =
      ((I * α) * subintervalPair c d θ₂ F.ξ ((μ n : ℂ)⁻¹ • ((P.a₂ : ℂ) • φxx)) +
        ((P.a₂ : ℂ) * α) * subintervalPair c d θ₂ Fψx φx) +
      (-(P.a₂ : ℂ) * subintervalPair c d θ₂' ξ φx +
        ((P.a₂ : ℂ) * (P.c₂ : ℂ)) * subintervalPair c d θ₂ φx φx) +
      (((P.a₂ : ℂ) * (P.c₂ : ℂ) * (k * α)) * subintervalPair c d θ₂ Fφx φx -
        ((P.a₂ : ℂ) * (P.c₂ : ℂ) * k) * subintervalPair c d θ₂' η φx) := by
    have he := congrArg (fun w ↦ (k * (P.a₂ : ℂ)) * subintervalPair c d θ₂ w φxx) heq_ξ
    have hsm_r : (I * α) * subintervalPair c d θ₂ F.ξ ((μ n : ℂ)⁻¹ • ((P.a₂ : ℂ) • φxx)) =
        (k * (P.a₂ : ℂ)) * (α * subintervalPair c d θ₂ F.ξ φxx) := by
      rw [subintervalPair_smul_right P.L₀_lt_L hcd.le hcI hdI hθ₂_m hθ₂_abs,
        subintervalPair_smul_right P.L₀_lt_L hcd.le hcI hdI hθ₂_m hθ₂_abs,
        map_inv₀, Complex.conj_ofReal, Complex.conj_ofReal, hk_def]; ring
    rw [subintervalPair_sub_left P.L₀_lt_L hcd.le hcI hdI hθ₂_m hθ₂_abs,
      subintervalPair_sub_left P.L₀_lt_L hcd.le hcI hdI hθ₂_m hθ₂_abs,
      subintervalPair_smul_left P.L₀_lt_L hcd.le hcI hdI,
      subintervalPair_smul_left P.L₀_lt_L hcd.le hcI hdI,
      subintervalPair_c₂MulL_const hcd.le hc₁ le_rfl, hibp_ξφ, hibp_ηφ] at he
    rw [hZ2_def, hsm_r]
    linear_combination he -
      ((P.a₂ : ℂ) *
        (-(((μ n : ℂ) * I) * subintervalPair c d θ₂ ψx φx -
            α * subintervalPair c d θ₂ Fψx φx) -
          subintervalPair c d θ₂' ξ φx +
          (P.c₂ : ℂ) * subintervalPair c d θ₂ φx φx)) * hk
  have hφxx_n : ‖(μ n : ℂ)⁻¹ • ((P.a₂ : ℂ) • φxx)‖ ≤ CΦ := by
    have hφxx_eq : (P.a₂ : ℂ) • φxx =
        ((μ n : ℂ) * I) • η + c₂MulL P ξ + d₂MulL P η - α • F.η := by
      rw [← sub_eq_zero]; convert sub_eq_zero.mpr heq_η.symm using 1; abel
    have hsm : (μ n : ℂ)⁻¹ • ((P.a₂ : ℂ) • φxx) =
        I • η + (μ n : ℂ)⁻¹ • c₂MulL P ξ + (μ n : ℂ)⁻¹ • d₂MulL P η -
          ((μ n : ℂ)⁻¹ * α) • F.η := by
      rw [hφxx_eq, smul_sub, smul_add, smul_add, smul_smul, smul_smul,
        show (μ n : ℂ)⁻¹ * ((μ n : ℂ) * I) = ((μ n : ℂ)⁻¹ * (μ n : ℂ)) * I by ring,
        inv_mul_cancel₀ hμ_ne, one_mul]
    rw [hsm]
    have b1 : ‖I • η‖ ≤ M := by rw [norm_smul, norm_I, one_mul]; exact hM_η
    have b2 : ‖(μ n : ℂ)⁻¹ • c₂MulL P ξ‖ ≤ ‖c₂MulL P‖ * M := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) hinv1).trans
        (((c₂MulL P).le_opNorm _).trans (mul_le_mul_of_nonneg_left hM_ξ (norm_nonneg _)))
    have b3 : ‖(μ n : ℂ)⁻¹ • d₂MulL P η‖ ≤ ‖d₂MulL P‖ * M := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) hinv1).trans
        (((d₂MulL P).le_opNorm _).trans (mul_le_mul_of_nonneg_left hM_η (norm_nonneg _)))
    have b4 : ‖((μ n : ℂ)⁻¹ * α) • F.η‖ ≤ 1 := by
      rw [norm_smul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul (mul_le_mul hinv1 hα_norm (norm_nonneg _) zero_le_one |>.trans_eq
        (one_mul 1)) (by simpa only [ηProjL_apply] using hFη1.le) (norm_nonneg _)
        zero_le_one).trans_eq (one_mul 1)
    exact (norm_sub_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add b1 b2)) b3)) b4)
  have hsφx : Real.sqrt (∫ s in c..d, ‖φx s‖ ^ 2) ≤
      Real.sqrt (∫ s in (P.β₂ + δ)..(P.β₄ - δ), ‖φx s‖ ^ 2) :=
    Real.sqrt_le_sqrt (intervalIntegral_norm_sq_mono P.L₀_lt_L hcI.1 le_rfl hcd.le
      hδ.β₃_lt_β₄_sub_one.le (hδ.β₄_sub_one_lt_β₄.trans P.β₄_lt_L).le φx)
  have hFφ_coe : ‖F.φ.1‖ = ‖φProjL P F‖ :=
    (Submodule.norm_coe F.φ).trans (congrArg norm (φProjL_apply P F).symm)
  have hFψ_coe : ‖F.ψ.1‖ = ‖ψProjL P F‖ :=
    (Submodule.norm_coe F.ψ).trans (congrArg norm (ψProjL_apply P F).symm)
  have hFψx_le : ‖Fψx‖ ≤ ‖ψProjL P‖ * ‖F‖ :=
    ((norm_derivIntervalL_le P.L₀ P.L F.ψ.1).trans_eq hFψ_coe).trans ((ψProjL P).le_opNorm F)
  have hFξ_le : ‖F.ξ‖ ≤ ‖ξProjL P‖ * ‖F‖ := by
    simpa only [ξProjL_apply] using (ξProjL P).le_opNorm F
  have hFφx_1 : ‖Fφx‖ ≤ 1 :=
    ((norm_derivIntervalL_le P.L₀ P.L F.φ.1).trans_eq hFφ_coe).trans hFφ1.le
  have b21 : ‖(I * α) * subintervalPair c d θ₂ F.ξ ((μ n : ℂ)⁻¹ • ((P.a₂ : ℂ) • φxx))‖ ≤
      (‖ξProjL P‖ * CΦ) * ‖F‖ := by
    rw [norm_mul, norm_mul, norm_I, one_mul]
    have hp := norm_pair_unit_le_norms P.L₀_lt_L hcd.le hcI hdI hθ₂_m hθ₂_abs hFξ_le hφxx_n
    calc ‖α‖ * ‖subintervalPair c d θ₂ F.ξ ((μ n : ℂ)⁻¹ • ((P.a₂ : ℂ) • φxx))‖
        ≤ 1 * ((‖ξProjL P‖ * ‖F‖) * CΦ) := mul_le_mul hα_norm hp (norm_nonneg _) zero_le_one
      _ = (‖ξProjL P‖ * CΦ) * ‖F‖ := by ring
  have b22 : ‖((P.a₂ : ℂ) * α) * subintervalPair c d θ₂ Fψx φx‖ ≤
      (P.a₂ * ‖ψProjL P‖ * M) * ‖F‖ := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos P.a₂_pos]
    have hp := norm_pair_unit_le_norms P.L₀_lt_L hcd.le hcI hdI hθ₂_m hθ₂_abs hFψx_le hM_φx
    calc (P.a₂ * ‖α‖) * ‖subintervalPair c d θ₂ Fψx φx‖
        ≤ P.a₂ * ((‖ψProjL P‖ * ‖F‖) * M) :=
          mul_le_mul (mul_le_of_le_one_right P.a₂_pos.le hα_norm) hp (norm_nonneg _) P.a₂_pos.le
      _ = (P.a₂ * ‖ψProjL P‖ * M) * ‖F‖ := by ring
  have b23 : ‖-(P.a₂ : ℂ) * subintervalPair c d θ₂' ξ φx +
        ((P.a₂ : ℂ) * (P.c₂ : ℂ)) * subintervalPair c d θ₂ φx φx‖ ≤
      L₃ * Real.sqrt (∫ s in (P.β₂ + δ)..(P.β₄ - δ), ‖φx s‖ ^ 2) := by
    have q1 : ‖-(P.a₂ : ℂ) * subintervalPair c d θ₂' ξ φx‖ ≤
        (P.a₂ * ((3 / δ) * M)) *
          Real.sqrt (∫ s in (P.β₂ + δ)..(P.β₄ - δ), ‖φx s‖ ^ 2) := by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos P.a₂_pos]
      have hp := (norm_subintervalPair_le_norm_left P.L₀_lt_L hcd.le hcI hdI hθ₂'_c.measurable
        hM₂0 hθ₂'_abs ξ φx).trans (mul_le_mul
          (mul_le_mul_of_nonneg_left hM_ξ hM₂0) hsφx
          (Real.sqrt_nonneg _) (mul_nonneg hM₂0 hMpos.le))
      calc P.a₂ * ‖subintervalPair c d θ₂' ξ φx‖
          ≤ P.a₂ * (((3 / δ) * M) * Real.sqrt (∫ s in (P.β₂ + δ)..(P.β₄ - δ), ‖φx s‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hp P.a₂_pos.le
        _ = (P.a₂ * ((3 / δ) * M)) * Real.sqrt (∫ s in (P.β₂ + δ)..(P.β₄ - δ), ‖φx s‖ ^ 2) := by
            ring
    have q2 : ‖((P.a₂ : ℂ) * (P.c₂ : ℂ)) * subintervalPair c d θ₂ φx φx‖ ≤
        (P.a₂ * |P.c₂| * M) *
          Real.sqrt (∫ s in (P.β₂ + δ)..(P.β₄ - δ), ‖φx s‖ ^ 2) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos P.a₂_pos]
      have hp := norm_pair_unit_le_norm_left P.L₀_lt_L hcd.le hcI hdI hθ₂_m hθ₂_abs hM_φx hsφx
      calc (P.a₂ * |P.c₂|) * ‖subintervalPair c d θ₂ φx φx‖
          ≤ (P.a₂ * |P.c₂|) * (M * Real.sqrt (∫ s in (P.β₂ + δ)..(P.β₄ - δ), ‖φx s‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hp (mul_nonneg P.a₂_pos.le (abs_nonneg _))
        _ = (P.a₂ * |P.c₂| * M) * Real.sqrt (∫ s in (P.β₂ + δ)..(P.β₄ - δ), ‖φx s‖ ^ 2) := by
            ring
    have hna := norm_add_le (-(P.a₂ : ℂ) * subintervalPair c d θ₂' ξ φx)
      (((P.a₂ : ℂ) * (P.c₂ : ℂ)) * subintervalPair c d θ₂ φx φx)
    dsimp only [L₃]; linarith
  have b24 : ‖((P.a₂ : ℂ) * (P.c₂ : ℂ) * (k * α)) * subintervalPair c d θ₂ Fφx φx -
        ((P.a₂ : ℂ) * (P.c₂ : ℂ) * k) * subintervalPair c d θ₂' η φx‖ ≤ L₂ * |μ n|⁻¹ := by
    have q1 : ‖((P.a₂ : ℂ) * (P.c₂ : ℂ) * (k * α)) * subintervalPair c d θ₂ Fφx φx‖ ≤
        (P.a₂ * |P.c₂| * M) * |μ n|⁻¹ := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos P.a₂_pos]
      have hp := (norm_pair_unit_le_norms P.L₀_lt_L hcd.le hcI hdI hθ₂_m hθ₂_abs
        hFφx_1 hM_φx).trans_eq (one_mul M)
      calc (P.a₂ * |P.c₂| * ‖k * α‖) * ‖subintervalPair c d θ₂ Fφx φx‖
          ≤ (P.a₂ * |P.c₂| * |μ n|⁻¹) * M := mul_le_mul
            (mul_le_mul_of_nonneg_left hkα_le (mul_nonneg P.a₂_pos.le (abs_nonneg _))) hp
            (norm_nonneg _) (mul_nonneg (mul_nonneg P.a₂_pos.le (abs_nonneg _))
              (inv_nonneg.mpr (abs_nonneg _)))
        _ = (P.a₂ * |P.c₂| * M) * |μ n|⁻¹ := by ring
    have q2 : ‖((P.a₂ : ℂ) * (P.c₂ : ℂ) * k) * subintervalPair c d θ₂' η φx‖ ≤
        (P.a₂ * |P.c₂| * ((3 / δ) * M * M)) * |μ n|⁻¹ := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos P.a₂_pos, hk_norm]
      have hp := (norm_subintervalPair_le_norms P.L₀_lt_L hcd.le hcI hdI hθ₂'_c.measurable hM₂0
        hθ₂'_abs η φx).trans (mul_le_mul
          (mul_le_mul_of_nonneg_left hM_η hM₂0) hM_φx (norm_nonneg _) (mul_nonneg hM₂0 hMpos.le))
      calc (P.a₂ * |P.c₂| * |μ n|⁻¹) * ‖subintervalPair c d θ₂' η φx‖
          ≤ (P.a₂ * |P.c₂| * |μ n|⁻¹) * ((3 / δ) * M * M) :=
            mul_le_mul_of_nonneg_left hp (mul_nonneg (mul_nonneg P.a₂_pos.le (abs_nonneg _))
              (inv_nonneg.mpr (abs_nonneg _)))
        _ = (P.a₂ * |P.c₂| * ((3 / δ) * M * M)) * |μ n|⁻¹ := by ring
    have hns := norm_sub_le
      (((P.a₂ : ℂ) * (P.c₂ : ℂ) * (k * α)) * subintervalPair c d θ₂ Fφx φx)
      (((P.a₂ : ℂ) * (P.c₂ : ℂ) * k) * subintervalPair c d θ₂' η φx)
    dsimp only [L₂]; linarith
  rw [hZ2_eq]
  have s0 := norm_add_le
    (((I * α) * subintervalPair c d θ₂ F.ξ ((μ n : ℂ)⁻¹ • ((P.a₂ : ℂ) • φxx)) +
        ((P.a₂ : ℂ) * α) * subintervalPair c d θ₂ Fψx φx) +
      (-(P.a₂ : ℂ) * subintervalPair c d θ₂' ξ φx +
        ((P.a₂ : ℂ) * (P.c₂ : ℂ)) * subintervalPair c d θ₂ φx φx))
    (((P.a₂ : ℂ) * (P.c₂ : ℂ) * (k * α)) * subintervalPair c d θ₂ Fφx φx -
      ((P.a₂ : ℂ) * (P.c₂ : ℂ) * k) * subintervalPair c d θ₂' η φx)
  have s1 := norm_add_le
    ((I * α) * subintervalPair c d θ₂ F.ξ ((μ n : ℂ)⁻¹ • ((P.a₂ : ℂ) • φxx)) +
      ((P.a₂ : ℂ) * α) * subintervalPair c d θ₂ Fψx φx)
    (-(P.a₂ : ℂ) * subintervalPair c d θ₂' ξ φx +
      ((P.a₂ : ℂ) * (P.c₂ : ℂ)) * subintervalPair c d θ₂ φx φx)
  have s2 := norm_add_le
    ((I * α) * subintervalPair c d θ₂ F.ξ ((μ n : ℂ)⁻¹ • ((P.a₂ : ℂ) • φxx)))
    (((P.a₂ : ℂ) * α) * subintervalPair c d θ₂ Fψx φx)
  change _ ≤ L₁ * ‖F‖ + L₂ * |μ n|⁻¹ + L₃ * Real.sqrt (∫ s in (P.β₂ + δ)..(P.β₄ - δ), ‖φx s‖ ^ 2)
  dsimp only [L₁]; linarith

/-- Sharp localized coupled bound on `∫_{β₂ + 2δ}^{β₃ - δ} ‖ψ_{n,x}‖² dx` in terms of
`|a₂ - 1| |μ_n| / |c₂|` times the cross-derivative integral on `[β₂ + δ, β₃]`. -/
theorem deriv_psi_cutoff_bound (h : FreqResolventSeq P ℓ μ U) {δ : ℝ}
    (hδ : ValidCutoffStep P δ) :
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ ∀ n,
      (∫ x in (P.β₂ + 2 * δ)..(P.β₃ - δ), ‖derivIntervalL P.L₀ P.L (U n).1.ψ.1 x‖ ^ 2) ≤
        (|P.a₂ - 1| * |μ n| / |P.c₂|) *
          (∫ x in (P.β₂ + δ)..P.β₃,
            ‖derivIntervalL P.L₀ P.L (U n).1.φ.1 x‖ *
              ‖derivIntervalL P.L₀ P.L (U n).1.ψ.1 x‖) + r n := by
  set c := P.β₂ + δ; set d := P.β₃
  obtain ⟨hcd, -, -, hcI, hdI, hθ₂_m, -, hθ₂_abs⟩ := psiCutoff_setup hδ
  let θ₂ := hermiteBump (P.β₂ + δ) (P.β₂ + 2 * δ) (P.β₃ - δ) P.β₃
  let r : ℕ → ℝ := fun n ↦ |(psiCutoffZ1 P μ U δ n + psiCutoffZ2 P μ U δ n).re| / |P.c₂|
  have hc₂_pos : 0 < |P.c₂| := abs_pos.mpr P.c₂_ne_zero
  refine ⟨r, ?_, fun n ↦ ?_⟩
  · have hZ_t : Tendsto (fun n ↦ |(psiCutoffZ1 P μ U δ n + psiCutoffZ2 P μ U δ n).re|)
        atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ abs_nonneg _)
        (fun n ↦ (Complex.abs_re_le_norm _).trans (norm_add_le _ _))
        (by simpa using (tendsto_psiCutoffZ1_norm h hδ).add (tendsto_psiCutoffZ2_norm h hδ))
    rw [← zero_div |P.c₂|]; exact hZ_t.div_const |P.c₂|
  · let ψx := derivIntervalL P.L₀ P.L (U n).1.ψ.1
    let φx := derivIntervalL P.L₀ P.L (U n).1.φ.1
    let ψxx := deriv2H2 (domPsiH2 (U n))
    let φxx := deriv2H2 (domPhiH2 (U n))
    have hplat : ∫ x in (P.β₂ + 2 * δ)..(P.β₃ - δ), ‖ψx x‖ ^ 2 ≤
        ∫ x in c..d, θ₂ x * ‖ψx x‖ ^ 2 :=
      bump_plateau_norm_sq_le P.L₀_lt_L hδ.add_one_lt_add_two hδ.add_two_lt_sub_one.le
        hδ.sub_one_lt_β₃ hcI hdI ψx
    have hθ_nn : 0 ≤ ∫ x in c..d, θ₂ x * ‖ψx x‖ ^ 2 :=
      intervalIntegral.integral_nonneg hcd.le fun x _ ↦
        mul_nonneg (hermiteBump_nonneg _ _ _ _ x) (sq_nonneg _)
    have hcancel_xx : ((I * (μ n : ℂ)⁻¹ * (P.a₂ : ℂ)) * subintervalPair c d θ₂ φxx ψxx).re +
        ((I * (μ n : ℂ)⁻¹ * (P.a₂ : ℂ)) * subintervalPair c d θ₂ ψxx φxx).re = 0 := by
      have hk_eq : I * (μ n : ℂ)⁻¹ * (P.a₂ : ℂ) = ((P.a₂ * (μ n)⁻¹ : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [hk_eq, subintervalPair_conj P.L₀_lt_L hcd.le hcI hdI hθ₂_m hθ₂_abs φxx ψxx]
      exact re_I_mul_add_conj (P.a₂ * (μ n)⁻¹) (subintervalPair c d θ₂ φxx ψxx)
    have hcomb_1 : (((μ n : ℂ) * I) * subintervalPair c d θ₂ φx ψx).re +
        P.a₂ * (((μ n : ℂ) * I) * subintervalPair c d θ₂ ψx φx).re =
        (1 - P.a₂) * (((μ n : ℂ) * I) * subintervalPair c d θ₂ φx ψx).re := by
      rw [← Complex.re_ofReal_mul,
        subintervalPair_conj P.L₀_lt_L hcd.le hcI hdI hθ₂_m hθ₂_abs φx ψx]
      exact re_freq_I_add_weighted_conj P.a₂ (μ n) (subintervalPair c d θ₂ φx ψx)
    have hZ1_def : psiCutoffZ1 P μ U δ n = (P.c₂ : ℂ) * subintervalPair c d θ₂ ψx ψx +
        ((μ n : ℂ) * I) * subintervalPair c d θ₂ φx ψx -
        ((I * (μ n : ℂ)⁻¹) * (P.a₂ : ℂ)) * subintervalPair c d θ₂ φxx ψxx := rfl
    have hZ2_def : psiCutoffZ2 P μ U δ n =
        (P.a₂ : ℂ) * (((μ n : ℂ) * I) * subintervalPair c d θ₂ ψx φx) -
        ((I * (μ n : ℂ)⁻¹) * (P.a₂ : ℂ)) * subintervalPair c d θ₂ ψxx φxx := rfl
    have hre_self : (subintervalPair c d θ₂ ψx ψx).re = ∫ x in c..d, θ₂ x * ‖ψx x‖ ^ 2 :=
      subintervalPair_re_self P.L₀_lt_L hcd.le hcI hdI hθ₂_m hθ₂_abs ψx
    have hsum_re : (psiCutoffZ1 P μ U δ n + psiCutoffZ2 P μ U δ n).re =
        P.c₂ * (∫ x in c..d, θ₂ x * ‖ψx x‖ ^ 2) +
          (1 - P.a₂) * (((μ n : ℂ) * I) * subintervalPair c d θ₂ φx ψx).re := by
      rw [hZ1_def, hZ2_def]
      simp only [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul]
      rw [hre_self]; linarith
    have heq_c₂ : P.c₂ * (∫ x in c..d, θ₂ x * ‖ψx x‖ ^ 2) =
        (P.a₂ - 1) * (((μ n : ℂ) * I) * subintervalPair c d θ₂ φx ψx).re +
          (psiCutoffZ1 P μ U δ n + psiCutoffZ2 P μ U δ n).re := by linarith
    have habs_cross : |(P.a₂ - 1) * (((μ n : ℂ) * I) * subintervalPair c d θ₂ φx ψx).re| ≤
        (|P.a₂ - 1| * |μ n|) * ∫ x in c..d, ‖φx x‖ * ‖ψx x‖ := by
      rw [abs_mul]
      have hcr : |(((μ n : ℂ) * I) * subintervalPair c d θ₂ φx ψx).re| ≤
          |μ n| * ∫ x in c..d, ‖φx x‖ * ‖ψx x‖ := by
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left
          ((norm_subintervalPair_le_integral P.L₀_lt_L hcd.le hcI hdI hθ₂_m hθ₂_abs φx ψx).trans_eq
            (one_mul _)) (abs_nonneg _)
      exact (mul_le_mul_of_nonneg_left hcr (abs_nonneg _)).trans_eq (by ring)
    have habs_main : |P.c₂| * (∫ x in c..d, θ₂ x * ‖ψx x‖ ^ 2) ≤
        (|P.a₂ - 1| * |μ n|) * (∫ x in c..d, ‖φx x‖ * ‖ψx x‖) +
          |(psiCutoffZ1 P μ U δ n + psiCutoffZ2 P μ U δ n).re| := by
      calc |P.c₂| * (∫ x in c..d, θ₂ x * ‖ψx x‖ ^ 2)
          = |P.c₂ * (∫ x in c..d, θ₂ x * ‖ψx x‖ ^ 2)| := by rw [abs_mul, abs_of_nonneg hθ_nn]
        _ ≤ |(P.a₂ - 1) * (((μ n : ℂ) * I) * subintervalPair c d θ₂ φx ψx).re| +
              |(psiCutoffZ1 P μ U δ n + psiCutoffZ2 P μ U δ n).re| := by
            rw [heq_c₂]; exact abs_add_le _ _
        _ ≤ _ := add_le_add_left habs_cross _
    have hdiv : ∫ x in c..d, θ₂ x * ‖ψx x‖ ^ 2 ≤
        ((|P.a₂ - 1| * |μ n|) * (∫ x in c..d, ‖φx x‖ * ‖ψx x‖) +
          |(psiCutoffZ1 P μ U δ n + psiCutoffZ2 P μ U δ n).re|) / |P.c₂| :=
      (le_div_iff₀' hc₂_pos).mpr habs_main
    rw [add_div, mul_div_right_comm] at hdiv
    exact hplat.trans hdiv

/-- Asymptotic localized derivative bound on `(β₂ + 2δ, β₃ - δ)`. -/
theorem deriv_psi_cutoff_asymptotic (h : FreqResolventSeq P ℓ μ U) {δ : ℝ}
    (hδ : ValidCutoffStep P δ) :
    ∃ ε₁ ε₂ : ℕ → ℝ, (∀ n, 0 ≤ ε₁ n) ∧
      (ε₁ =o[atTop] fun n ↦ |μ n| ^ (-min (ℓ / 2) (ℓ / 4 + 1 / 2))) ∧
      Tendsto ε₂ atTop (𝓝 0) ∧
      ∀ n, (∫ x in (P.β₂ + 2 * δ)..(P.β₃ - δ), ‖derivIntervalL P.L₀ P.L (U n).1.ψ.1 x‖ ^ 2) ≤
        (|P.a₂ - 1| * |μ n| / |P.c₂|) * ε₁ n + ε₂ n := by
  obtain ⟨r, hr, hbound⟩ := deriv_psi_cutoff_bound h hδ
  obtain ⟨M, hMpos, hM⟩ := h.norm_coord_bounded
  let ε₁ : ℕ → ℝ := fun n ↦ ∫ x in (P.β₂ + δ)..P.β₃,
    ‖derivIntervalL P.L₀ P.L (U n).1.φ.1 x‖ * ‖derivIntervalL P.L₀ P.L (U n).1.ψ.1 x‖
  have hε₁_nn : ∀ n, 0 ≤ ε₁ n := fun _ ↦
    intervalIntegral.integral_nonneg hδ.add_one_lt_β₃.le fun _ _ ↦ by positivity
  have hsq_o : (fun n ↦ Real.sqrt (∫ x in (P.β₂ + δ)..(P.β₄ - δ),
      ‖derivIntervalL P.L₀ P.L (U n).1.φ.1 x‖ ^ 2)) =o[atTop]
      (fun n ↦ |μ n| ^ (-min (ℓ / 2) (ℓ / 4 + 1 / 2))) := by
    have ho := h.isLittleO_sqrt_rpow
      (fun _ ↦ intervalIntegral.integral_nonneg hδ.add_one_lt_β₄_sub_one.le fun _ _ ↦ sq_nonneg _)
      (deriv_phi_cutoff_isLittleO h hδ)
    have hexp : -min ℓ (ℓ / 2 + 1) / 2 = -min (ℓ / 2) (ℓ / 4 + 1 / 2) := by
      rw [neg_div, ← min_div_div_right (zero_le_two : (0 : ℝ) ≤ 2)]; ring_nf
    rwa [hexp] at ho
  refine ⟨ε₁, r, hε₁_nn, h.isLittleO_rpow_of_le (Eventually.of_forall fun n ↦ ?_)
    (hsq_o.const_mul_left M), hr, hbound⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (hε₁_nn n)]
  have hcI : P.β₂ + δ ∈ Icc P.L₀ P.L :=
    ⟨((P.L₀_lt_β₁.trans P.β₁_lt_β₂).trans hδ.β₂_lt_add_one).le,
      (hδ.add_one_lt_β₃.trans (P.β₃_lt_β₄.trans P.β₄_lt_L)).le⟩
  have hdI : P.β₃ ∈ Icc P.L₀ P.L :=
    ⟨hcI.1.trans hδ.add_one_lt_β₃.le, (P.β₃_lt_β₄.trans P.β₄_lt_L).le⟩
  have hcs := intervalIntegral_norm_mul_le P.L₀_lt_L hδ.add_one_lt_β₃.le hcI hdI
    (derivIntervalL P.L₀ P.L (U n).1.φ.1) (derivIntervalL P.L₀ P.L (U n).1.ψ.1)
  have hs₁ : Real.sqrt (∫ x in (P.β₂ + δ)..P.β₃,
      ‖derivIntervalL P.L₀ P.L (U n).1.φ.1 x‖ ^ 2) ≤
      Real.sqrt (∫ x in (P.β₂ + δ)..(P.β₄ - δ),
        ‖derivIntervalL P.L₀ P.L (U n).1.φ.1 x‖ ^ 2) :=
    Real.sqrt_le_sqrt (intervalIntegral_norm_sq_mono P.L₀_lt_L hcI.1 le_rfl hδ.add_one_lt_β₃.le
      hδ.β₃_lt_β₄_sub_one.le (hδ.β₄_sub_one_lt_β₄.trans P.β₄_lt_L).le _)
  have hs₂ : Real.sqrt (∫ x in (P.β₂ + δ)..P.β₃,
      ‖derivIntervalL P.L₀ P.L (U n).1.ψ.1 x‖ ^ 2) ≤ M :=
    (Real.sqrt_le_sqrt (intervalIntegral_norm_sq_le_norm_sq P.L₀_lt_L hδ.add_one_lt_β₃.le
      hcI.1 hdI.2 _)).trans ((Real.sqrt_sq (norm_nonneg _)).le.trans (hM n).2.2.2.2.2.2.1)
  exact hcs.trans ((mul_le_mul hs₁ hs₂ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq
    (mul_comm _ M))

private lemma subintervalPair_sub_right {a b c d : ℝ} (hab : a < b) (hcd : c ≤ d)
    (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) {w : ℝ → ℝ} (hw : Measurable w) {M : ℝ}
    (hM : ∀ s ∈ Ioo c d, |w s| ≤ M) (f g₁ g₂ : L2Interval a b) :
    subintervalPair c d w f (g₁ - g₂) =
      subintervalPair c d w f g₁ - subintervalPair c d w f g₂ := by
  rw [subintervalPair_conj hab hcd hc hd hw hM (g₁ - g₂) f,
    subintervalPair_sub_left hab hcd hc hd hw hM, map_sub,
    ← subintervalPair_conj hab hcd hc hd hw hM g₁ f,
    ← subintervalPair_conj hab hcd hc hd hw hM g₂ f]

/-- Sharp localized kinetic bound on `(β₂ + 3δ, β₃ - 2δ)`. -/
theorem xi_cutoff_bound (h : FreqResolventSeq P ℓ μ U) {δ : ℝ} (hδ : ValidCutoffStep P δ) :
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ ∀ n,
      (∫ x in (P.β₂ + 3 * δ)..(P.β₃ - 2 * δ), ‖(U n).1.ξ x‖ ^ 2) ≤
        (∫ x in (P.β₂ + 2 * δ)..(P.β₃ - δ), ‖derivIntervalL P.L₀ P.L (U n).1.ψ.1 x‖ ^ 2) +
          r n := by
  set c := P.β₂ + 2 * δ; set d := P.β₃ - δ
  have hcd : c < d := hδ.add_two_lt_sub_one
  have hc₁ : P.β₁ ≤ c := ((P.β₁_lt_β₂.trans hδ.β₂_lt_add_one).trans hδ.add_one_lt_add_two).le
  have hd₃ : d ≤ P.β₃ := hδ.sub_one_lt_β₃.le
  have hcI : c ∈ Icc P.L₀ P.L :=
    ⟨P.L₀_lt_β₁.le.trans hc₁, hcd.le.trans (hd₃.trans (P.β₃_lt_β₄.trans P.β₄_lt_L).le)⟩
  have hdI : d ∈ Icc P.L₀ P.L :=
    ⟨hcI.1.trans hcd.le, hd₃.trans (P.β₃_lt_β₄.trans P.β₄_lt_L).le⟩
  let θ₃ := hermiteBump (P.β₂ + 2 * δ) (P.β₂ + 3 * δ) (P.β₃ - 2 * δ) (P.β₃ - δ)
  let θ₃' := hermiteBumpDeriv (P.β₂ + 2 * δ) (P.β₂ + 3 * δ) (P.β₃ - 2 * δ) (P.β₃ - δ)
  have hθ₃_m : Measurable θ₃ :=
    (continuous_hermiteBump hδ.add_two_lt_add_three hδ.sub_two_lt_sub_one).measurable
  have hθ₃'_c : Continuous θ₃' :=
    continuous_hermiteBumpDeriv hδ.add_two_lt_add_three hδ.sub_two_lt_sub_one
  have hθ₃_abs : ∀ s ∈ Ioo c d, |θ₃ s| ≤ 1 := fun s _ ↦ abs_hermiteBump_le_one _ _ _ _ s
  have hθ₃'_abs : ∀ s ∈ Ioo c d, |θ₃' s| ≤ 3 / δ := fun s _ ↦
    abs_hermiteBumpDeriv_step_le (a₁ := P.β₂ + 2 * δ) (a₂ := P.β₂ + 3 * δ)
      (b₁ := P.β₃ - 2 * δ) (b₂ := P.β₃ - δ) hδ.pos (by ring) (by ring) s
  have hM₃0 : 0 ≤ 3 / δ := div_nonneg (by norm_num) hδ.pos.le
  obtain ⟨M, hMpos, hM⟩ := h.norm_coord_bounded
  let Z₃ : ℕ → ℂ := fun n ↦
    subintervalPair c d θ₃ (U n).1.ξ (U n).1.ξ -
      subintervalPair c d θ₃ (derivIntervalL P.L₀ P.L (U n).1.ψ.1)
        (derivIntervalL P.L₀ P.L (U n).1.ψ.1)
  refine ⟨fun n ↦ |(Z₃ n).re|, ?_, fun n ↦ ?_⟩
  · let K := M + M + (3 / δ) * M * M + |P.c₂| * M * M
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
      (by simpa only [mul_zero] using h.tendsto_inv_abs.const_mul K)
    filter_upwards [h.eventually_one_le_abs,
      (h.tendsto_proj_norm_zero (ψProjL P)).eventually (gt_mem_nhds zero_lt_one),
      (h.tendsto_proj_norm_zero (ξProjL P)).eventually (gt_mem_nhds zero_lt_one)]
      with n h1 hFψ1 hFξ1
    let η := (U n).1.η; let ξ := (U n).1.ξ
    let ψx := derivIntervalL P.L₀ P.L (U n).1.ψ.1
    let ψxx := deriv2H2 (domPsiH2 (U n))
    let F := freqResidual P ℓ μ U n
    let Fψx := derivIntervalL P.L₀ P.L F.ψ.1
    let α : ℂ := ((|μ n| ^ (-ℓ) : ℝ) : ℂ)
    let k : ℂ := I * (μ n : ℂ)⁻¹
    obtain ⟨hk, hα_norm, hk_norm, hkα_le⟩ := I_inv_norm_bounds (h.freq_ne_zero n) h1 h.nonneg_ord
    have hFψx_1 : ‖Fψx‖ ≤ 1 :=
      ((norm_derivIntervalL_le P.L₀ P.L F.ψ.1).trans_eq
        ((Submodule.norm_coe F.ψ).trans (congrArg norm (ψProjL_apply P F).symm))).trans hFψ1.le
    have hd_ψ : derivIntervalL P.L₀ P.L (domXiH1 (U n)).1 = ((μ n : ℂ) * I) • ψx - α • Fψx :=
      h.deriv_eq_ψ n
    have heq_ξ : ((μ n : ℂ) * I) • ξ - ψxx - c₂MulL P η = α • F.ξ := h.eq_ξ n
    have hZ3_def : Z₃ n = subintervalPair c d θ₃ ξ ξ - subintervalPair c d θ₃ ψx ψx := rfl
    have hibp : subintervalPair c d θ₃ ψxx ξ =
        ((μ n : ℂ) * I) * subintervalPair c d θ₃ ψx ψx +
          α * subintervalPair c d θ₃ ψx Fψx - subintervalPair c d θ₃' ψx ξ := by
      have hi : subintervalPair c d θ₃ ψx (derivIntervalL P.L₀ P.L (domXiH1 (U n)).1) =
          -subintervalPair c d θ₃ ψxx ξ - subintervalPair c d θ₃' ψx ξ := by
        simpa only [valueIntervalL_deriv1H2, ← deriv2H2_def, value_domXiH1] using
          ibp_zero_boundary_subintervalPair P.L₀_lt_L (deriv1H2 (domPsiH2 (U n)))
            (domXiH1 (U n)).1 hcd.le hcI hdI
            (fun s _ ↦ hasDerivAt_hermiteBump hδ.add_two_lt_add_three hδ.sub_two_lt_sub_one s)
            hθ₃'_c.continuousOn (hermiteBump_of_le hδ.add_two_lt_add_three le_rfl)
            (hermiteBump_of_ge hδ.sub_two_lt_sub_one le_rfl)
      have conj_α : starRingEnd ℂ α = α := Complex.conj_ofReal _
      rw [hd_ψ, subintervalPair_sub_right P.L₀_lt_L hcd.le hcI hdI hθ₃_m hθ₃_abs,
        subintervalPair_smul_right P.L₀_lt_L hcd.le hcI hdI hθ₃_m hθ₃_abs,
        subintervalPair_smul_right P.L₀_lt_L hcd.le hcI hdI hθ₃_m hθ₃_abs,
        map_mul, Complex.conj_ofReal, Complex.conj_I, conj_α] at hi
      linear_combination hi
    have hZ3_eq : Z₃ n =
        -(k * α) * subintervalPair c d θ₃ F.ξ ξ -
          (k * α) * subintervalPair c d θ₃ ψx Fψx +
          k * subintervalPair c d θ₃' ψx ξ -
          (k * (P.c₂ : ℂ)) * subintervalPair c d θ₃ η ξ := by
      have he := congrArg (fun w ↦ (-k) * subintervalPair c d θ₃ w ξ) heq_ξ
      rw [subintervalPair_sub_left P.L₀_lt_L hcd.le hcI hdI hθ₃_m hθ₃_abs,
        subintervalPair_sub_left P.L₀_lt_L hcd.le hcI hdI hθ₃_m hθ₃_abs,
        subintervalPair_smul_left P.L₀_lt_L hcd.le hcI hdI,
        subintervalPair_smul_left P.L₀_lt_L hcd.le hcI hdI,
        subintervalPair_c₂MulL_const hcd.le hc₁ hd₃, hibp] at he
      rw [hZ3_def]
      linear_combination he +
        (subintervalPair c d θ₃ ξ ξ - subintervalPair c d θ₃ ψx ψx) * hk
    have b1 : ‖-(k * α) * subintervalPair c d θ₃ F.ξ ξ‖ ≤ M * |μ n|⁻¹ := by
      rw [norm_mul, norm_neg]
      have hp := (norm_pair_unit_le_norms P.L₀_lt_L hcd.le hcI hdI hθ₃_m hθ₃_abs
        (by simpa only [ξProjL_apply] using hFξ1.le) (hM n).2.2.2.2.2.2.2).trans_eq (one_mul M)
      exact (mul_le_mul hkα_le hp (norm_nonneg _) (inv_nonneg.mpr (abs_nonneg _))).trans_eq
        (mul_comm _ M)
    have b2 : ‖(k * α) * subintervalPair c d θ₃ ψx Fψx‖ ≤ M * |μ n|⁻¹ := by
      rw [norm_mul]
      have hp := (norm_pair_unit_le_norms P.L₀_lt_L hcd.le hcI hdI hθ₃_m hθ₃_abs
        (hM n).2.2.2.2.2.2.1 hFψx_1).trans_eq (mul_one M)
      exact (mul_le_mul hkα_le hp (norm_nonneg _) (inv_nonneg.mpr (abs_nonneg _))).trans_eq
        (mul_comm _ M)
    have b3 : ‖k * subintervalPair c d θ₃' ψx ξ‖ ≤ ((3 / δ) * M * M) * |μ n|⁻¹ := by
      rw [norm_mul, hk_norm]
      have hp := (norm_subintervalPair_le_norms P.L₀_lt_L hcd.le hcI hdI hθ₃'_c.measurable hM₃0
        hθ₃'_abs ψx ξ).trans (mul_le_mul
          (mul_le_mul_of_nonneg_left (hM n).2.2.2.2.2.2.1 hM₃0) (hM n).2.2.2.2.2.2.2
          (norm_nonneg _) (mul_nonneg hM₃0 hMpos.le))
      exact (mul_le_mul_of_nonneg_left hp (inv_nonneg.mpr (abs_nonneg _))).trans_eq (by ring)
    have b4 : ‖(k * (P.c₂ : ℂ)) * subintervalPair c d θ₃ η ξ‖ ≤ (|P.c₂| * M * M) * |μ n|⁻¹ := by
      rw [norm_mul, norm_mul, hk_norm, Complex.norm_real, Real.norm_eq_abs]
      have hp := norm_pair_unit_le_norms P.L₀_lt_L hcd.le hcI hdI hθ₃_m hθ₃_abs
        (hM n).2.2.2.2.2.1 (hM n).2.2.2.2.2.2.2
      exact (mul_le_mul_of_nonneg_left hp (mul_nonneg (inv_nonneg.mpr (abs_nonneg _))
        (abs_nonneg _))).trans_eq (by ring)
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [hZ3_eq]
    calc _ ≤ ‖-(k * α) * subintervalPair c d θ₃ F.ξ ξ -
              (k * α) * subintervalPair c d θ₃ ψx Fψx +
              k * subintervalPair c d θ₃' ψx ξ‖ +
              ‖(k * (P.c₂ : ℂ)) * subintervalPair c d θ₃ η ξ‖ := norm_sub_le _ _
      _ ≤ ‖-(k * α) * subintervalPair c d θ₃ F.ξ ξ -
            (k * α) * subintervalPair c d θ₃ ψx Fψx‖ +
            ‖k * subintervalPair c d θ₃' ψx ξ‖ +
            ‖(k * (P.c₂ : ℂ)) * subintervalPair c d θ₃ η ξ‖ :=
            add_le_add_left (norm_add_le _ _) _
      _ ≤ _ := by
          dsimp only [K]
          have hns := norm_sub_le (-(k * α) * subintervalPair c d θ₃ F.ξ ξ)
            ((k * α) * subintervalPair c d θ₃ ψx Fψx)
          linarith
  · let ξ := (U n).1.ξ
    let ψx := derivIntervalL P.L₀ P.L (U n).1.ψ.1
    have hplat : ∫ x in (P.β₂ + 3 * δ)..(P.β₃ - 2 * δ), ‖ξ x‖ ^ 2 ≤
        ∫ x in c..d, θ₃ x * ‖ξ x‖ ^ 2 :=
      bump_plateau_norm_sq_le P.L₀_lt_L hδ.add_two_lt_add_three hδ.add_three_lt_sub_two.le
        hδ.sub_two_lt_sub_one hcI hdI ξ
    have hψ_up : ∫ x in c..d, θ₃ x * ‖ψx x‖ ^ 2 ≤ ∫ x in c..d, ‖ψx x‖ ^ 2 :=
      intervalIntegral.integral_mono_on hcd.le
        ((intervalIntegrable_norm_sq_sub P.L₀_lt_L hcI hdI ψx).continuousOn_mul
          (continuous_hermiteBump hδ.add_two_lt_add_three hδ.sub_two_lt_sub_one).continuousOn)
        (intervalIntegrable_norm_sq_sub P.L₀_lt_L hcI hdI ψx) fun s _ ↦
        mul_le_of_le_one_left (sq_nonneg _) (hermiteBump_le_one _ _ _ _ s)
    have hre : (Z₃ n).re =
        (∫ x in c..d, θ₃ x * ‖ξ x‖ ^ 2) - (∫ x in c..d, θ₃ x * ‖ψx x‖ ^ 2) := by
      dsimp only [Z₃, ξ, ψx]
      rw [Complex.sub_re, subintervalPair_re_self P.L₀_lt_L hcd.le hcI hdI hθ₃_m hθ₃_abs ξ,
        subintervalPair_re_self P.L₀_lt_L hcd.le hcI hdI hθ₃_m hθ₃_abs ψx]
    have habs := le_abs_self (Z₃ n).re
    change ∫ x in (P.β₂ + 3 * δ)..(P.β₃ - 2 * δ), ‖ξ x‖ ^ 2 ≤
      (∫ x in c..d, ‖ψx x‖ ^ 2) + |(Z₃ n).re|
    linarith

/-- Asymptotic localized kinetic bound on `(β₂ + 3δ, β₃ - 2δ)` (`\label{lemme4}`, (4.41)). -/
theorem xi_cutoff_asymptotic (h : FreqResolventSeq P ℓ μ U) {δ : ℝ}
    (hδ : ValidCutoffStep P δ) :
    ∃ ε₁ ε₂ : ℕ → ℝ, (∀ n, 0 ≤ ε₁ n) ∧
      (ε₁ =o[atTop] fun n ↦ |μ n| ^ (-min (ℓ / 2) (ℓ / 4 + 1 / 2))) ∧
      Tendsto ε₂ atTop (𝓝 0) ∧
      ∀ n, (∫ x in (P.β₂ + 3 * δ)..(P.β₃ - 2 * δ), ‖(U n).1.ξ x‖ ^ 2) ≤
        (3 * |P.a₂ - 1| * |μ n| / |P.c₂|) * ε₁ n + ε₂ n := by
  obtain ⟨ε₁, ε₂, hε₁_nn, hε₁_o, hε₂_t, hψ_b⟩ := deriv_psi_cutoff_asymptotic h hδ
  obtain ⟨r, hr_t, hξ_b⟩ := xi_cutoff_bound h hδ
  refine ⟨ε₁, fun n ↦ ε₂ n + r n, hε₁_nn, hε₁_o, by simpa using hε₂_t.add hr_t, fun n ↦ ?_⟩
  have h1le3 : (|P.a₂ - 1| * |μ n| / |P.c₂|) * ε₁ n ≤
      (3 * |P.a₂ - 1| * |μ n| / |P.c₂|) * ε₁ n := by
    refine mul_le_mul_of_nonneg_right ?_ (hε₁_nn n)
    exact div_le_div_of_nonneg_right
      (by nlinarith [mul_nonneg (abs_nonneg (P.a₂ - 1)) (abs_nonneg (μ n))])
      (abs_nonneg P.c₂)
  linarith [hξ_b n, hψ_b n]

end CoupledCutoffEstimates

end Papers.arxiv_2310_08290
end
