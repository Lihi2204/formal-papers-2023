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
public import Papers.arxiv_2310_08290.InterfaceMultipliers
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Boundary Trace and General Right-Subinterval Multiplier Identities

Quadratic boundary-trace multiplier on `[β₁, β₂ + 3δ]` and general `C¹` multiplier identities on
subintervals of `(L₀, L)` for `arXiv:2310.08290v1` under standard Lean axioms.

## Source correspondence

- Remark (lines 795–807 of `probl__me_de_transmission.tex` in `arXiv:2310.08290v1`):
  `quadBoundaryMultiplier`, `quadBoundaryMultiplier_left`, `quadBoundaryMultiplier_right`,
  `hasDerivAt_quadBoundaryMultiplier`, `abs_quadBoundaryMultiplier_le_one`,
  `abs_quadBoundaryMultiplierDeriv_le`.
- `\label{lemme5}` (lines 808–874): `eta_boundary_isBigO`, `xi_psiDeriv_boundary_isBigO`.
- `\label{lemme6}` (lines 875–920): `right_multiplier_identity_isLittleO`.

## Formalization notes

In `arXiv:2310.08290v1` (line 809), `max(β₂, (β₃ - β₂) / 5) < δ < β₄` is repaired via
`ValidCutoffStep P δ`; see `Papers/arxiv_2310_08290/README.md` (`## Formalization Notes`).
-/

public section
noncomputable section
namespace Papers.arxiv_2310_08290

open Asymptotics Complex Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace Interval NNReal Real Topology

section BoundaryMultiplierRemark

/-- Quadratic `C¹` boundary-trace multiplier `g` on `[β₁, β₂ + 3δ]` with `g(β₁) = 1` and
`g(β₂ + 3δ) = -1` (Remark, lines 795–807 of `arXiv:2310.08290v1`). -/
def quadBoundaryMultiplier (P : TransmissionCoefficients) (δ x : ℝ) : ℝ :=
  (-2 * x ^ 2 + 4 * P.β₁ * x + (P.β₂ + 3 * δ) ^ 2 - P.β₁ ^ 2 - 2 * (P.β₂ + 3 * δ) * P.β₁) /
    (P.β₂ + 3 * δ - P.β₁) ^ 2

/-- Derivative `g'` of `quadBoundaryMultiplier P δ`. -/
def quadBoundaryMultiplierDeriv (P : TransmissionCoefficients) (δ x : ℝ) : ℝ :=
  (-4 * x + 4 * P.β₁) / (P.β₂ + 3 * δ - P.β₁) ^ 2

theorem quadBoundaryMultiplier_def (P : TransmissionCoefficients) (δ x : ℝ) :
    quadBoundaryMultiplier P δ x =
      (-2 * x ^ 2 + 4 * P.β₁ * x + (P.β₂ + 3 * δ) ^ 2 - P.β₁ ^ 2 - 2 * (P.β₂ + 3 * δ) * P.β₁) /
        (P.β₂ + 3 * δ - P.β₁) ^ 2 := by rfl

theorem quadBoundaryMultiplierDeriv_def (P : TransmissionCoefficients) (δ x : ℝ) :
    quadBoundaryMultiplierDeriv P δ x = (-4 * x + 4 * P.β₁) / (P.β₂ + 3 * δ - P.β₁) ^ 2 := by rfl

theorem quadBoundaryMultiplier_left (P : TransmissionCoefficients) {δ : ℝ}
    (hδ : ValidCutoffStep P δ) : quadBoundaryMultiplier P δ P.β₁ = 1 := by
  have hne : P.β₂ + 3 * δ - P.β₁ ≠ 0 := (sub_pos.mpr hδ.β₁_lt_add_three).ne'
  rw [quadBoundaryMultiplier_def]; field_simp; ring

theorem quadBoundaryMultiplier_right (P : TransmissionCoefficients) {δ : ℝ}
    (hδ : ValidCutoffStep P δ) : quadBoundaryMultiplier P δ (P.β₂ + 3 * δ) = -1 := by
  have hne : P.β₂ + 3 * δ - P.β₁ ≠ 0 := (sub_pos.mpr hδ.β₁_lt_add_three).ne'
  rw [quadBoundaryMultiplier_def]; field_simp; ring

theorem hasDerivAt_quadBoundaryMultiplier (P : TransmissionCoefficients) (δ x : ℝ) :
    HasDerivAt (quadBoundaryMultiplier P δ) (quadBoundaryMultiplierDeriv P δ x) x := by
  unfold quadBoundaryMultiplier quadBoundaryMultiplierDeriv
  have hx2 : HasDerivAt (fun t : ℝ ↦ -2 * t ^ 2 + 4 * P.β₁ * t + (P.β₂ + 3 * δ) ^ 2 - P.β₁ ^ 2 -
      2 * (P.β₂ + 3 * δ) * P.β₁) (-4 * x + 4 * P.β₁) x := by
    have h1 := ((hasDerivAt_pow 2 x).const_mul (-2 : ℝ)).add
      ((hasDerivAt_id' x).const_mul (4 * P.β₁))
    refine (((((h1.add_const _).sub_const _).sub_const _)).congr_deriv ?_)
    ring
  exact hx2.div_const _

theorem continuous_quadBoundaryMultiplier (P : TransmissionCoefficients) (δ : ℝ) :
    Continuous (quadBoundaryMultiplier P δ) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_quadBoundaryMultiplier P δ x).continuousAt

theorem continuous_quadBoundaryMultiplierDeriv (P : TransmissionCoefficients) (δ : ℝ) :
    Continuous (quadBoundaryMultiplierDeriv P δ) := by
  unfold quadBoundaryMultiplierDeriv; fun_prop

theorem abs_quadBoundaryMultiplier_le_one (P : TransmissionCoefficients) {δ : ℝ}
    (hδ : ValidCutoffStep P δ) {x : ℝ} (hx : x ∈ Icc P.β₁ (P.β₂ + 3 * δ)) :
    |quadBoundaryMultiplier P δ x| ≤ 1 := by
  have hpos : 0 < P.β₂ + 3 * δ - P.β₁ := sub_pos.mpr hδ.β₁_lt_add_three
  have hden : 0 < (P.β₂ + 3 * δ - P.β₁) ^ 2 := sq_pos_of_pos hpos
  have heq : quadBoundaryMultiplier P δ x =
      1 - 2 * ((x - P.β₁) / (P.β₂ + 3 * δ - P.β₁)) ^ 2 := by
    rw [quadBoundaryMultiplier_def]; field_simp; ring
  rw [heq]
  set t := (x - P.β₁) / (P.β₂ + 3 * δ - P.β₁)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) hpos.le
  have ht1 : t ≤ 1 := (div_le_one hpos).mpr (by linarith [hx.2])
  have hsq : 0 ≤ t ^ 2 ∧ t ^ 2 ≤ 1 := ⟨sq_nonneg t, by nlinarith⟩
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem abs_quadBoundaryMultiplierDeriv_le (P : TransmissionCoefficients) {δ : ℝ}
    (hδ : ValidCutoffStep P δ) {x : ℝ} (hx : x ∈ Icc P.β₁ (P.β₂ + 3 * δ)) :
    |quadBoundaryMultiplierDeriv P δ x| ≤ 4 / (P.β₂ + 3 * δ - P.β₁) := by
  have hpos : 0 < P.β₂ + 3 * δ - P.β₁ := sub_pos.mpr hδ.β₁_lt_add_three
  have hden : 0 < (P.β₂ + 3 * δ - P.β₁) ^ 2 := sq_pos_of_pos hpos
  rw [quadBoundaryMultiplierDeriv_def, abs_div, abs_of_pos hden, div_le_div_iff₀ hden hpos]
  rw [show -4 * x + 4 * P.β₁ = -(4 * (x - P.β₁)) by ring, abs_neg,
    abs_of_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hx.1))]
  nlinarith [hx.2]

theorem abs_quadBoundaryMultiplierDeriv_right (P : TransmissionCoefficients) {δ : ℝ}
    (hδ : ValidCutoffStep P δ) :
    |quadBoundaryMultiplierDeriv P δ (P.β₂ + 3 * δ)| = 4 / (P.β₂ + 3 * δ - P.β₁) := by
  have hpos : 0 < P.β₂ + 3 * δ - P.β₁ := sub_pos.mpr hδ.β₁_lt_add_three
  rw [quadBoundaryMultiplierDeriv_def,
    show -4 * (P.β₂ + 3 * δ) + 4 * P.β₁ = -(4 * (P.β₂ + 3 * δ - P.β₁)) by ring,
    abs_div, abs_neg, abs_of_pos (by positivity), abs_of_pos (sq_pos_of_pos hpos)]
  field_simp

end BoundaryMultiplierRemark

section Helpers

private lemma eq_sub_of_sub_eq {G : Type*} [AddCommGroup G] {a b c : G} (h : a - b = c) :
    b = a - c := by rw [← h, sub_sub_cancel]

private lemma re_I_mul_add_conj (r : ℝ) (z : ℂ) :
    (((r : ℂ) * I) * z).re + (((r : ℂ) * I) * starRingEnd ℂ z).re = 0 := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]; ring

theorem subintervalPair_sub_right {a b c d : ℝ} (hab : a < b) (hcd : c ≤ d)
    (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) {w : ℝ → ℝ} (hw : Measurable w) {M : ℝ}
    (hM : ∀ s ∈ Ioo c d, |w s| ≤ M) (f g₁ g₂ : L2Interval a b) :
    subintervalPair c d w f (g₁ - g₂) =
      subintervalPair c d w f g₁ - subintervalPair c d w f g₂ := by
  rw [subintervalPair_conj hab hcd hc hd hw hM (g₁ - g₂) f,
    subintervalPair_sub_left hab hcd hc hd hw hM, map_sub,
    ← subintervalPair_conj hab hcd hc hd hw hM g₁ f,
    ← subintervalPair_conj hab hcd hc hd hw hM g₂ f]

theorem subintervalPair_add_right {a b c d : ℝ} (hab : a < b) (hcd : c ≤ d)
    (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) {w : ℝ → ℝ} (hw : Measurable w) {M : ℝ}
    (hM : ∀ s ∈ Ioo c d, |w s| ≤ M) (f g₁ g₂ : L2Interval a b) :
    subintervalPair c d w f (g₁ + g₂) =
      subintervalPair c d w f g₁ + subintervalPair c d w f g₂ := by
  rw [subintervalPair_conj hab hcd hc hd hw hM (g₁ + g₂) f,
    subintervalPair_add_left hab hcd hc hd hw hM, map_add,
    ← subintervalPair_conj hab hcd hc hd hw hM g₁ f,
    ← subintervalPair_conj hab hcd hc hd hw hM g₂ f]

theorem subintervalPair_add_adjacent {a b c m d : ℝ} (hab : a < b)
    (hcm : c ≤ m) (hmd : m ≤ d) (hc : c ∈ Icc a b) (hm : m ∈ Icc a b) (hd : d ∈ Icc a b)
    {w : ℝ → ℝ} (hw : Measurable w) {M : ℝ} (hM : ∀ s ∈ Icc c d, |w s| ≤ M)
    (f g : L2Interval a b) :
    subintervalPair c d w f g = subintervalPair c m w f g + subintervalPair m d w f g := by
  rw [subintervalPair_def, subintervalPair_def, subintervalPair_def]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_weight_mul_conj hab hcm hc hm hw
      (fun s hs ↦ hM s ⟨hs.1.le, hs.2.le.trans hmd⟩) f g)
    (intervalIntegrable_weight_mul_conj hab hmd hm hd hw
      (fun s hs ↦ hM s ⟨hcm.trans hs.1.le, hs.2.le⟩) f g)).symm

theorem subintervalPair_zero_of_eqOn {a b c d : ℝ} (hcd : c ≤ d) {w : ℝ → ℝ}
    (hw : ∀ s ∈ Ioo c d, w s = 0) (f g : L2Interval a b) :
    subintervalPair c d w f g = 0 := by
  rw [subintervalPair_def]
  exact (intervalIntegral.integral_congr_ae <| by
    filter_upwards [volume.ae_ne d] with s hned hsI
    rw [uIoc_of_le hcd] at hsI
    rw [hw s ⟨hsI.1, lt_of_le_of_ne hsI.2 hned⟩, Complex.ofReal_zero, zero_mul]).trans
    intervalIntegral.integral_zero

theorem subintervalPair_c₁MulL_eq {P : TransmissionCoefficients} {c d : ℝ}
    (hcd : c ≤ d) (hc : c ∈ Icc 0 P.L₀) (hd : d ∈ Icc 0 P.L₀) {w : ℝ → ℝ}
    (f g : L2Interval 0 P.L₀) :
    subintervalPair c d w (c₁MulL P f) g =
      ∫ s in c..d, (P.c₁Fun s * w s : ℂ) * (f s * starRingEnd ℂ (g s)) := by
  rw [subintervalPair_def]
  exact intervalIntegral_congr_ae_sub hcd (Ioo_subset_Ioo hc.1 hd.2)
    ((c₁MulL_ae P f).mono fun s hs ↦ by rw [hs]; ring)

theorem subintervalPair_c₂MulL_zero_of_le {P : TransmissionCoefficients} {c d : ℝ}
    (hcd : c ≤ d) (hc : c ∈ Icc P.L₀ P.L) (hd : d ∈ Icc P.L₀ P.L) (hd1 : d ≤ P.β₁)
    {w : ℝ → ℝ} (f g : L2Interval P.L₀ P.L) :
    subintervalPair c d w (c₂MulL P f) g = 0 := by
  rw [subintervalPair_c₂MulL_eq hcd hc hd]
  exact (intervalIntegral.integral_congr_ae <| by
    filter_upwards [volume.ae_ne d] with s _ hsI
    rw [uIoc_of_le hcd] at hsI
    have hs_le : s ≤ P.β₁ := le_trans hsI.2 hd1
    have hnot : s ∉ Ioo P.β₁ P.β₃ := fun h ↦ not_lt_of_ge hs_le h.1
    rw [P.c₂Fun_of_notMem hnot, Complex.ofReal_zero, zero_mul, zero_mul]).trans
    intervalIntegral.integral_zero

theorem subintervalPair_c₂MulL_zero_of_ge {P : TransmissionCoefficients} {c d : ℝ}
    (hcd : c ≤ d) (hc : c ∈ Icc P.L₀ P.L) (hd : d ∈ Icc P.L₀ P.L) (hc3 : P.β₃ ≤ c)
    {w : ℝ → ℝ} (f g : L2Interval P.L₀ P.L) :
    subintervalPair c d w (c₂MulL P f) g = 0 := by
  rw [subintervalPair_c₂MulL_eq hcd hc hd]
  exact (intervalIntegral.integral_congr_ae <| by
    filter_upwards [volume.ae_ne d] with s _ hsI
    rw [uIoc_of_le hcd] at hsI
    have hnot : s ∉ Ioo P.β₁ P.β₃ := fun h ↦ lt_irrefl s (h.2.trans (hc3.trans_lt hsI.1))
    rw [P.c₂Fun_of_notMem hnot, Complex.ofReal_zero, zero_mul, zero_mul]).trans
    intervalIntegral.integral_zero

theorem subintervalPair_d₂MulL_zero_of_le {P : TransmissionCoefficients} {c d : ℝ}
    (hcd : c ≤ d) (hc : c ∈ Icc P.L₀ P.L) (hd : d ∈ Icc P.L₀ P.L) (hd2 : d ≤ P.β₂)
    {w : ℝ → ℝ} (f g : L2Interval P.L₀ P.L) :
    subintervalPair c d w (d₂MulL P f) g = 0 := by
  rw [subintervalPair_d₂MulL_eq hcd hc hd]
  exact (intervalIntegral.integral_congr_ae <| by
    filter_upwards [volume.ae_ne d] with s _ hsI
    rw [uIoc_of_le hcd] at hsI
    have hs_le : s ≤ P.β₂ := le_trans hsI.2 hd2
    have hnot : s ∉ Ioo P.β₂ P.β₄ := fun h ↦ not_lt_of_ge hs_le h.1
    rw [P.d₂Fun_of_notMem hnot, Complex.ofReal_zero, zero_mul, zero_mul]).trans
    intervalIntegral.integral_zero

theorem subintervalPair_c₂MulL_const {P : TransmissionCoefficients} {c d : ℝ}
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

theorem subintervalPair_d₂MulL_const {P : TransmissionCoefficients} {c d : ℝ}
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

theorem deriv_eq_u {P : TransmissionCoefficients} {ℓ : ℝ} {μ : ℕ → ℝ}
    {U : ℕ → (systemOperator P).domain} (h : FreqResolventSeq P ℓ μ U) (n : ℕ) :
    derivIntervalL 0 P.L₀ (domVH1 (U n)).1 =
      ((μ n : ℂ) * I) • derivIntervalL 0 P.L₀ (U n).1.u.1 -
        ((|μ n| ^ (-ℓ) : ℝ) : ℂ) • derivIntervalL 0 P.L₀ (freqResidual P ℓ μ U n).u.1 := by
  have hd := congrArg (fun w : ↥(h1LeftSubmodule P.L₀_pos) ↦ derivIntervalL 0 P.L₀ w.1)
    (h.eq_u n)
  simp only [Submodule.coe_sub, Submodule.coe_smul_of_tower, map_sub, map_smul] at hd
  exact eq_sub_of_sub_eq hd

theorem deriv_eq_y {P : TransmissionCoefficients} {ℓ : ℝ} {μ : ℕ → ℝ}
    {U : ℕ → (systemOperator P).domain} (h : FreqResolventSeq P ℓ μ U) (n : ℕ) :
    derivIntervalL 0 P.L₀ (domZH1 (U n)).1 =
      ((μ n : ℂ) * I) • derivIntervalL 0 P.L₀ (U n).1.y.1 -
        ((|μ n| ^ (-ℓ) : ℝ) : ℂ) • derivIntervalL 0 P.L₀ (freqResidual P ℓ μ U n).y.1 := by
  have hd := congrArg (fun w : ↥(h1LeftSubmodule P.L₀_pos) ↦ derivIntervalL 0 P.L₀ w.1)
    (h.eq_y n)
  simp only [Submodule.coe_sub, Submodule.coe_smul_of_tower, map_sub, map_smul] at hd
  exact eq_sub_of_sub_eq hd

theorem intervalIntegral_energy_right_add_split {P : TransmissionCoefficients}
    {c m d : ℝ} (hcm : c ≤ m) (hmd : m ≤ d) (hc : c ∈ Icc P.L₀ P.L) (hm : m ∈ Icc P.L₀ P.L)
    (hd : d ∈ Icc P.L₀ P.L) {w : ℝ → ℝ} (hw : ContinuousOn w (Icc c d))
    (U : EnergySpace P) :
    (∫ x in c..d, w x * (‖U.η x‖ ^ 2 + P.a₂ * ‖derivIntervalL P.L₀ P.L U.φ.1 x‖ ^ 2 +
        ‖U.ξ x‖ ^ 2 + ‖derivIntervalL P.L₀ P.L U.ψ.1 x‖ ^ 2)) =
      (∫ x in c..m, w x * (‖U.η x‖ ^ 2 + P.a₂ * ‖derivIntervalL P.L₀ P.L U.φ.1 x‖ ^ 2 +
        ‖U.ξ x‖ ^ 2 + ‖derivIntervalL P.L₀ P.L U.ψ.1 x‖ ^ 2)) +
      (∫ x in m..d, w x * (‖U.η x‖ ^ 2 + P.a₂ * ‖derivIntervalL P.L₀ P.L U.φ.1 x‖ ^ 2 +
        ‖U.ξ x‖ ^ 2 + ‖derivIntervalL P.L₀ P.L U.ψ.1 x‖ ^ 2)) := by
  have hi (x y : ℝ) (hxy : x ≤ y) (hx : x ∈ Icc P.L₀ P.L) (hy : y ∈ Icc P.L₀ P.L)
      (hsub : Icc x y ⊆ Icc c d) :
      IntervalIntegrable (fun s ↦ w s * (‖U.η s‖ ^ 2 +
        P.a₂ * ‖derivIntervalL P.L₀ P.L U.φ.1 s‖ ^ 2 + ‖U.ξ s‖ ^ 2 +
        ‖derivIntervalL P.L₀ P.L U.ψ.1 s‖ ^ 2)) volume x y := by
    have h1 := intervalIntegrable_norm_sq_sub P.L₀_lt_L hx hy U.η
    have h2 := (intervalIntegrable_norm_sq_sub P.L₀_lt_L hx hy
      (derivIntervalL P.L₀ P.L U.φ.1)).const_mul P.a₂
    have h3 := intervalIntegrable_norm_sq_sub P.L₀_lt_L hx hy U.ξ
    have h4 := intervalIntegrable_norm_sq_sub P.L₀_lt_L hx hy (derivIntervalL P.L₀ P.L U.ψ.1)
    exact (((h1.add h2).add h3).add h4).continuousOn_mul
      (by rw [uIcc_of_le hxy]; exact hw.mono hsub)
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hi c m hcm hc hm (Icc_subset_Icc le_rfl hmd))
    (hi m d hmd hm hd (Icc_subset_Icc hcm le_rfl))).symm

end Helpers

section BoundaryTraceEstimates
variable {P : TransmissionCoefficients} {ℓ : ℝ} {μ : ℕ → ℝ} {U : ℕ → (systemOperator P).domain}

/-- Boundary trace bound `‖η_n(β₂ + 3δ)‖² + ‖η_n(β₁)‖² = O(|μ_n|)` (`\label{lemme5}`, (4.42)). -/
theorem eta_boundary_isBigO (h : FreqResolventSeq P ℓ μ U) {δ : ℝ} (hδ : ValidCutoffStep P δ) :
    (fun n ↦ ‖repFun P.L₀_lt_L (domEtaH1 (U n)).1 (P.β₂ + 3 * δ)‖ ^ 2 +
        ‖repFun P.L₀_lt_L (domEtaH1 (U n)).1 P.β₁‖ ^ 2) =O[atTop] (fun n ↦ |μ n|) := by
  let c := P.β₁; let d := P.β₂ + 3 * δ
  have hcd : c < d := hδ.β₁_lt_add_three
  have hcI : c ∈ Icc P.L₀ P.L :=
    ⟨P.L₀_lt_β₁.le, (P.β₁_lt_β₂.trans (P.β₂_lt_β₃.trans P.β₃_lt_β₄)).le.trans P.β₄_lt_L.le⟩
  have hdI : d ∈ Icc P.L₀ P.L :=
    ⟨P.L₀_lt_β₁.le.trans hcd.le,
      (hδ.add_three_lt_sub_two.trans
        (hδ.sub_two_lt_sub_one.trans (hδ.sub_one_lt_β₃.trans P.β₃_lt_β₄))).le.trans P.β₄_lt_L.le⟩
  let g := quadBoundaryMultiplier P δ
  let g' := quadBoundaryMultiplierDeriv P δ
  let Mg' : ℝ := 4 / (P.β₂ + 3 * δ - P.β₁)
  have hMg' : 0 ≤ Mg' := div_nonneg (by norm_num) (sub_pos.mpr hcd).le
  have hg_m : Measurable g := (continuous_quadBoundaryMultiplier P δ).measurable
  have hg'_m : Measurable g' := (continuous_quadBoundaryMultiplierDeriv P δ).measurable
  have hg_abs : ∀ s ∈ Ioo c d, |g s| ≤ 1 := fun s hs ↦
    abs_quadBoundaryMultiplier_le_one P hδ (Ioo_subset_Icc_self hs)
  have hg'_abs : ∀ s ∈ Ioo c d, |g' s| ≤ Mg' := fun s hs ↦
    abs_quadBoundaryMultiplierDeriv_le P hδ (Ioo_subset_Icc_self hs)
  obtain ⟨M, _, hM⟩ := h.norm_coord_bounded
  refine Asymptotics.IsBigO.of_bound (Mg' * M ^ 2 + 2 * M * M + 2 * M) ?_
  filter_upwards [h.eventually_one_le_abs,
    (h.tendsto_proj_norm_zero (φProjL P)).eventually (gt_mem_nhds zero_lt_one)] with n h1 hFφ1
  have hnn : 0 ≤ ‖repFun P.L₀_lt_L (domEtaH1 (U n)).1 d‖ ^ 2 +
      ‖repFun P.L₀_lt_L (domEtaH1 (U n)).1 c‖ ^ 2 := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn, abs_of_pos (h.abs_freq_pos n)]
  have hibp := re_subintervalPair_deriv_self_ibp P.L₀_lt_L (domEtaH1 (U n)).1 hcd.le hcI hdI
    (fun s _ ↦ hasDerivAt_quadBoundaryMultiplier P δ s)
    (continuous_quadBoundaryMultiplierDeriv P δ).continuousOn
  rw [quadBoundaryMultiplier_right P hδ, quadBoundaryMultiplier_left P hδ, value_domEtaH1] at hibp
  have hd_φ := h.deriv_eq_φ n
  let α : ℂ := ((|μ n| ^ (-ℓ) : ℝ) : ℂ)
  let Fφx := derivIntervalL P.L₀ P.L (freqResidual P ℓ μ U n).φ.1
  let φx := derivIntervalL P.L₀ P.L (U n).1.φ.1
  let η := (U n).1.η
  have hpair : subintervalPair c d g (derivIntervalL P.L₀ P.L (domEtaH1 (U n)).1) η =
      ((μ n : ℂ) * I) * subintervalPair c d g φx η - α * subintervalPair c d g Fφx η := by
    rw [hd_φ, subintervalPair_sub_left P.L₀_lt_L hcd.le hcI hdI hg_m hg_abs,
      subintervalPair_smul_left P.L₀_lt_L hcd.le hcI hdI,
      subintervalPair_smul_left P.L₀_lt_L hcd.le hcI hdI]
  have hre_pair := congrArg Complex.re hpair
  rw [Complex.sub_re] at hre_pair
  have hibp' : 2 * (subintervalPair c d g (derivIntervalL P.L₀ P.L (domEtaH1 (U n)).1) η).re =
      -1 * ‖repFun P.L₀_lt_L (domEtaH1 (U n)).1 d‖ ^ 2 -
        1 * ‖repFun P.L₀_lt_L (domEtaH1 (U n)).1 c‖ ^ 2 -
        ∫ s in c..d, g' s * ‖η s‖ ^ 2 := hibp
  have hsum : ‖repFun P.L₀_lt_L (domEtaH1 (U n)).1 d‖ ^ 2 +
      ‖repFun P.L₀_lt_L (domEtaH1 (U n)).1 c‖ ^ 2 =
      -(∫ s in c..d, g' s * ‖η s‖ ^ 2) -
        2 * (((μ n : ℂ) * I) * subintervalPair c d g φx η).re +
        2 * (α * subintervalPair c d g Fφx η).re := by
    have h12 : 2 * (subintervalPair c d g (derivIntervalL P.L₀ P.L (domEtaH1 (U n)).1) η).re =
        2 * (((μ n : ℂ) * I) * subintervalPair c d g φx η).re -
          2 * (α * subintervalPair c d g Fφx η).re := by
      have hre' : (subintervalPair c d g (derivIntervalL P.L₀ P.L (domEtaH1 (U n)).1) η).re =
          (((μ n : ℂ) * I) * subintervalPair c d g φx η).re -
            (α * subintervalPair c d g Fφx η).re := hre_pair
      linarith
    have hibp_d : 2 * (subintervalPair c d g (derivIntervalL P.L₀ P.L (domEtaH1 (U n)).1) η).re =
        -1 * ‖repFun P.L₀_lt_L (domEtaH1 (U n)).1 d‖ ^ 2 -
          1 * ‖repFun P.L₀_lt_L (domEtaH1 (U n)).1 c‖ ^ 2 -
          (∫ s in c..d, g' s * ‖η s‖ ^ 2) := by
      simpa only [g, g', η] using hibp
    linear_combination hibp_d - h12
  have b1 : -(∫ s in c..d, g' s * ‖η s‖ ^ 2) ≤ Mg' * M ^ 2 := by
    refine (neg_le_abs _).trans ?_
    rw [← subintervalPair_re_self P.L₀_lt_L hcd.le hcI hdI hg'_m hg'_abs η]
    refine (Complex.abs_re_le_norm _).trans ?_
    refine (norm_subintervalPair_le_norms P.L₀_lt_L hcd.le hcI hdI hg'_m hMg' hg'_abs η η).trans
      ?_
    have hη : ‖η‖ ≤ M := (hM n).2.2.2.2.2.1
    calc Mg' * ‖η‖ * ‖η‖ ≤ Mg' * M * M :=
          mul_le_mul (mul_le_mul_of_nonneg_left hη hMg') hη (norm_nonneg _) (by positivity)
      _ = Mg' * M ^ 2 := by ring
  have b2 : -(2 * (((μ n : ℂ) * I) * subintervalPair c d g φx η).re) ≤ (2 * M * M) * |μ n| := by
    have h1' := neg_le_abs (2 * (((μ n : ℂ) * I) * subintervalPair c d g φx η).re)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1'
    have h2 : |(((μ n : ℂ) * I) * subintervalPair c d g φx η).re| ≤ |μ n| * (M * M) := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have hp : ‖subintervalPair c d g φx η‖ ≤ M * M := by
        refine (norm_subintervalPair_le_norms P.L₀_lt_L hcd.le hcI hdI hg_m zero_le_one
          hg_abs φx η).trans ?_
        rw [one_mul]
        exact mul_le_mul (hM n).2.2.2.2.1 (hM n).2.2.2.2.2.1 (norm_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_left hp (abs_nonneg _)
    linarith
  have b3 : 2 * (α * subintervalPair c d g Fφx η).re ≤ 2 * M := by
    have hα : ‖α‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (h.rpow_abs_pos (-ℓ) n)]
      exact Real.rpow_le_one_of_one_le_of_nonpos h1 (neg_nonpos.mpr h.nonneg_ord)
    have hFφx : ‖Fφx‖ ≤ 1 :=
      ((norm_derivIntervalL_le P.L₀ P.L _).trans_eq
        ((Submodule.norm_coe _).trans (congrArg norm (φProjL_apply P _).symm))).trans hFφ1.le
    have hp : ‖subintervalPair c d g Fφx η‖ ≤ M := by
      refine (norm_subintervalPair_le_norms P.L₀_lt_L hcd.le hcI hdI hg_m zero_le_one
        hg_abs Fφx η).trans ?_
      rw [one_mul]
      exact (mul_le_mul hFφx (hM n).2.2.2.2.2.1 (norm_nonneg _) zero_le_one).trans_eq (one_mul M)
    have ha : |(α * subintervalPair c d g Fφx η).re| ≤ M := by
      refine (Complex.abs_re_le_norm (α * subintervalPair c d g Fφx η)).trans ?_
      rw [norm_mul]
      exact (mul_le_mul hα hp (norm_nonneg _) zero_le_one).trans_eq (one_mul M)
    linarith [le_abs_self (α * subintervalPair c d g Fφx η).re]
  have hM1 : Mg' * M ^ 2 ≤ (Mg' * M ^ 2) * |μ n| :=
    le_mul_of_one_le_right (mul_nonneg hMg' (sq_nonneg M)) h1
  have hM2 : 2 * M ≤ (2 * M) * |μ n| :=
    le_mul_of_one_le_right
      (mul_nonneg zero_le_two (by linarith [(hM n).2.2.2.2.2.1, norm_nonneg η])) h1
  calc ‖repFun P.L₀_lt_L (domEtaH1 (U n)).1 d‖ ^ 2 +
        ‖repFun P.L₀_lt_L (domEtaH1 (U n)).1 c‖ ^ 2
      = -(∫ s in c..d, g' s * ‖η s‖ ^ 2) -
          2 * (((μ n : ℂ) * I) * subintervalPair c d g φx η).re +
          2 * (α * subintervalPair c d g Fφx η).re := hsum
    _ ≤ Mg' * M ^ 2 + (2 * M * M) * |μ n| + 2 * M := by linarith [b1, b2, b3]
    _ ≤ (Mg' * M ^ 2) * |μ n| + (2 * M * M) * |μ n| + (2 * M) * |μ n| := by linarith [hM1, hM2]
    _ = (Mg' * M ^ 2 + 2 * M * M + 2 * M) * |μ n| := by ring

/-- Boundary trace bound
`‖ξ_n(β₂ + 3δ)‖² + ‖ξ_n(β₁)‖² + ‖ψ_{n,x}(β₂ + 3δ)‖² + ‖ψ_{n,x}(β₁)‖² = O(1)`
(`\label{lemme5}`, (4.43)). -/
theorem xi_psiDeriv_boundary_isBigO (h : FreqResolventSeq P ℓ μ U) {δ : ℝ}
    (hδ : ValidCutoffStep P δ) :
    (fun n ↦
        ‖repFun P.L₀_lt_L (domXiH1 (U n)).1 (P.β₂ + 3 * δ)‖ ^ 2 +
        ‖repFun P.L₀_lt_L (domXiH1 (U n)).1 P.β₁‖ ^ 2 +
        ‖repFun P.L₀_lt_L (deriv1H2 (domPsiH2 (U n))) (P.β₂ + 3 * δ)‖ ^ 2 +
        ‖repFun P.L₀_lt_L (deriv1H2 (domPsiH2 (U n))) P.β₁‖ ^ 2) =O[atTop]
      (fun _ ↦ (1 : ℝ)) := by
  let c := P.β₁; let d := P.β₂ + 3 * δ
  have hcd : c < d := hδ.β₁_lt_add_three
  have hcI : c ∈ Icc P.L₀ P.L :=
    ⟨P.L₀_lt_β₁.le, (P.β₁_lt_β₂.trans (P.β₂_lt_β₃.trans P.β₃_lt_β₄)).le.trans P.β₄_lt_L.le⟩
  have hdI : d ∈ Icc P.L₀ P.L := ⟨P.L₀_lt_β₁.le.trans hcd.le,
    (hδ.add_three_lt_sub_two.trans
      (hδ.sub_two_lt_sub_one.trans (hδ.sub_one_lt_β₃.trans P.β₃_lt_β₄))).le.trans P.β₄_lt_L.le⟩
  have hd3 : d ≤ P.β₃ :=
    (hδ.add_three_lt_sub_two.trans (hδ.sub_two_lt_sub_one.trans hδ.sub_one_lt_β₃)).le
  let g := quadBoundaryMultiplier P δ
  let g' := quadBoundaryMultiplierDeriv P δ
  let Mg' : ℝ := 4 / (P.β₂ + 3 * δ - P.β₁)
  have hMg' : 0 ≤ Mg' := div_nonneg (by norm_num) (sub_pos.mpr hcd).le
  have hg_m : Measurable g := (continuous_quadBoundaryMultiplier P δ).measurable
  have hg'_m : Measurable g' := (continuous_quadBoundaryMultiplierDeriv P δ).measurable
  have hg_abs : ∀ s ∈ Ioo c d, |g s| ≤ 1 := fun s hs ↦
    abs_quadBoundaryMultiplier_le_one P hδ (Ioo_subset_Icc_self hs)
  have hg'_abs : ∀ s ∈ Ioo c d, |g' s| ≤ Mg' := fun s hs ↦
    abs_quadBoundaryMultiplierDeriv_le P hδ (Ioo_subset_Icc_self hs)
  obtain ⟨M, _, hM⟩ := h.norm_coord_bounded
  refine Asymptotics.IsBigO.of_bound
    (2 * Mg' * M ^ 2 + 2 * |P.c₂| * M * M + 4 * M) ?_
  filter_upwards [h.eventually_one_le_abs,
    (h.tendsto_proj_norm_zero (ψProjL P)).eventually (gt_mem_nhds zero_lt_one),
    (h.tendsto_proj_norm_zero (ξProjL P)).eventually (gt_mem_nhds zero_lt_one)]
    with n h1 hFψ1 hFξ1
  have hnn : 0 ≤
      ‖repFun P.L₀_lt_L (domXiH1 (U n)).1 d‖ ^ 2 +
      ‖repFun P.L₀_lt_L (domXiH1 (U n)).1 c‖ ^ 2 +
      ‖repFun P.L₀_lt_L (deriv1H2 (domPsiH2 (U n))) d‖ ^ 2 +
      ‖repFun P.L₀_lt_L (deriv1H2 (domPsiH2 (U n))) c‖ ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hnn, norm_one, mul_one]
  have hibp_ξ := re_subintervalPair_deriv_self_ibp P.L₀_lt_L (domXiH1 (U n)).1 hcd.le hcI hdI
    (fun s _ ↦ hasDerivAt_quadBoundaryMultiplier P δ s)
    (continuous_quadBoundaryMultiplierDeriv P δ).continuousOn
  have hibp_ψx := re_subintervalPair_deriv_self_ibp P.L₀_lt_L (deriv1H2 (domPsiH2 (U n)))
    hcd.le hcI hdI (fun s _ ↦ hasDerivAt_quadBoundaryMultiplier P δ s)
    (continuous_quadBoundaryMultiplierDeriv P δ).continuousOn
  rw [quadBoundaryMultiplier_right P hδ, quadBoundaryMultiplier_left P hδ, value_domXiH1]
    at hibp_ξ
  rw [quadBoundaryMultiplier_right P hδ, quadBoundaryMultiplier_left P hδ,
    valueIntervalL_deriv1H2, ← deriv2H2_def] at hibp_ψx
  let α : ℂ := ((|μ n| ^ (-ℓ) : ℝ) : ℂ)
  let F := freqResidual P ℓ μ U n
  let Fψx := derivIntervalL P.L₀ P.L F.ψ.1
  let ψx := derivIntervalL P.L₀ P.L (U n).1.ψ.1
  let ψxx := deriv2H2 (domPsiH2 (U n))
  let ξ := (U n).1.ξ
  let η := (U n).1.η
  have hibp_ξ' : 2 * (subintervalPair c d g (derivIntervalL P.L₀ P.L (domXiH1 (U n)).1) ξ).re =
      -1 * ‖repFun P.L₀_lt_L (domXiH1 (U n)).1 d‖ ^ 2 -
        1 * ‖repFun P.L₀_lt_L (domXiH1 (U n)).1 c‖ ^ 2 -
        (∫ s in c..d, g' s * ‖ξ s‖ ^ 2) := by
    simpa only [g, g', ξ] using hibp_ξ
  have hibp_ψx' : 2 * (subintervalPair c d g ψxx ψx).re =
      -1 * ‖repFun P.L₀_lt_L (deriv1H2 (domPsiH2 (U n))) d‖ ^ 2 -
        1 * ‖repFun P.L₀_lt_L (deriv1H2 (domPsiH2 (U n))) c‖ ^ 2 -
        (∫ s in c..d, g' s * ‖ψx s‖ ^ 2) := by
    simpa only [g, g', ψxx, ψx] using hibp_ψx
  have hψxx : ψxx = ((μ n : ℂ) * I) • ξ - c₂MulL P η - α • F.ξ := by
    rw [← sub_eq_zero]; convert sub_eq_zero.mpr (h.eq_ξ n).symm using 1; dsimp [ψxx]; abel
  have hp1 : subintervalPair c d g (derivIntervalL P.L₀ P.L (domXiH1 (U n)).1) ξ =
      ((μ n : ℂ) * I) * subintervalPair c d g ψx ξ - α * subintervalPair c d g Fψx ξ := by
    rw [h.deriv_eq_ψ n, subintervalPair_sub_left P.L₀_lt_L hcd.le hcI hdI hg_m hg_abs,
      subintervalPair_smul_left P.L₀_lt_L hcd.le hcI hdI,
      subintervalPair_smul_left P.L₀_lt_L hcd.le hcI hdI]
  have hp2 : subintervalPair c d g ψxx ψx =
      ((μ n : ℂ) * I) * subintervalPair c d g ξ ψx -
        (P.c₂ : ℂ) * subintervalPair c d g η ψx - α * subintervalPair c d g F.ξ ψx := by
    rw [hψxx, subintervalPair_sub_left P.L₀_lt_L hcd.le hcI hdI hg_m hg_abs,
      subintervalPair_sub_left P.L₀_lt_L hcd.le hcI hdI hg_m hg_abs,
      subintervalPair_smul_left P.L₀_lt_L hcd.le hcI hdI,
      subintervalPair_smul_left P.L₀_lt_L hcd.le hcI hdI,
      subintervalPair_c₂MulL_const hcd.le le_rfl hd3]
  have hcancel : (((μ n : ℂ) * I) * subintervalPair c d g ψx ξ).re +
      (((μ n : ℂ) * I) * subintervalPair c d g ξ ψx).re = 0 := by
    rw [subintervalPair_conj P.L₀_lt_L hcd.le hcI hdI hg_m hg_abs ψx ξ]
    exact re_I_mul_add_conj (μ n) (subintervalPair c d g ψx ξ)
  have hre1 : (subintervalPair c d g (derivIntervalL P.L₀ P.L (domXiH1 (U n)).1) ξ).re =
      (((μ n : ℂ) * I) * subintervalPair c d g ψx ξ).re -
        (α * subintervalPair c d g Fψx ξ).re := by
    simpa only [Complex.sub_re] using congrArg Complex.re hp1
  have hre2 : (subintervalPair c d g ψxx ψx).re =
      (((μ n : ℂ) * I) * subintervalPair c d g ξ ψx).re -
        ((P.c₂ : ℂ) * subintervalPair c d g η ψx).re -
        (α * subintervalPair c d g F.ξ ψx).re := by
    simpa only [Complex.sub_re] using congrArg Complex.re hp2
  have hsum :
      ‖repFun P.L₀_lt_L (domXiH1 (U n)).1 d‖ ^ 2 + ‖repFun P.L₀_lt_L (domXiH1 (U n)).1 c‖ ^ 2 +
        ‖repFun P.L₀_lt_L (deriv1H2 (domPsiH2 (U n))) d‖ ^ 2 +
        ‖repFun P.L₀_lt_L (deriv1H2 (domPsiH2 (U n))) c‖ ^ 2 =
      -(∫ s in c..d, g' s * ‖ξ s‖ ^ 2) - (∫ s in c..d, g' s * ‖ψx s‖ ^ 2) +
        2 * ((P.c₂ : ℂ) * subintervalPair c d g η ψx).re +
        2 * (α * subintervalPair c d g Fψx ξ).re +
        2 * (α * subintervalPair c d g F.ξ ψx).re := by
    linear_combination hibp_ξ' + hibp_ψx' - 2 * hre1 - 2 * hre2 - 2 * hcancel
  have b_int (f : L2Interval P.L₀ P.L) (hf : ‖f‖ ≤ M) :
      -(∫ s in c..d, g' s * ‖f s‖ ^ 2) ≤ Mg' * M ^ 2 := by
    refine (neg_le_abs _).trans ?_
    rw [← subintervalPair_re_self P.L₀_lt_L hcd.le hcI hdI hg'_m hg'_abs f]
    refine (Complex.abs_re_le_norm _).trans ?_
    refine (norm_subintervalPair_le_norms P.L₀_lt_L hcd.le hcI hdI hg'_m hMg' hg'_abs f f).trans
      ?_
    calc Mg' * ‖f‖ * ‖f‖ ≤ Mg' * M * M :=
          mul_le_mul (mul_le_mul_of_nonneg_left hf hMg') hf (norm_nonneg _) (by positivity)
      _ = Mg' * M ^ 2 := by ring
  have b_c2 : 2 * ((P.c₂ : ℂ) * subintervalPair c d g η ψx).re ≤ 2 * |P.c₂| * M * M := by
    have ha : |((P.c₂ : ℂ) * subintervalPair c d g η ψx).re| ≤ |P.c₂| * (M * M) := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hp : ‖subintervalPair c d g η ψx‖ ≤ M * M := by
        refine (norm_subintervalPair_le_norms P.L₀_lt_L hcd.le hcI hdI hg_m zero_le_one hg_abs
          η ψx).trans ?_
        rw [one_mul]
        exact mul_le_mul (hM n).2.2.2.2.2.1 (hM n).2.2.2.2.2.2.1 (norm_nonneg _)
          ((norm_nonneg η).trans (hM n).2.2.2.2.2.1)
      exact mul_le_mul_of_nonneg_left hp (abs_nonneg _)
    linarith [le_abs_self ((P.c₂ : ℂ) * subintervalPair c d g η ψx).re]
  have hα : ‖α‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (h.rpow_abs_pos (-ℓ) n)]
    exact Real.rpow_le_one_of_one_le_of_nonpos h1 (neg_nonpos.mpr h.nonneg_ord)
  have b_f1 : 2 * (α * subintervalPair c d g Fψx ξ).re ≤ 2 * M := by
    have hFψx : ‖Fψx‖ ≤ 1 :=
      ((norm_derivIntervalL_le P.L₀ P.L _).trans_eq
        ((Submodule.norm_coe _).trans (congrArg norm (ψProjL_apply P _).symm))).trans hFψ1.le
    have hp : ‖subintervalPair c d g Fψx ξ‖ ≤ M := by
      refine (norm_subintervalPair_le_norms P.L₀_lt_L hcd.le hcI hdI hg_m zero_le_one hg_abs
        Fψx ξ).trans ?_
      rw [one_mul]
      exact (mul_le_mul hFψx (hM n).2.2.2.2.2.2.2 (norm_nonneg _) zero_le_one).trans_eq (one_mul M)
    have ha : |(α * subintervalPair c d g Fψx ξ).re| ≤ M := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul]
      exact (mul_le_mul hα hp (norm_nonneg _) zero_le_one).trans_eq (one_mul M)
    linarith [le_abs_self (α * subintervalPair c d g Fψx ξ).re]
  have b_f2 : 2 * (α * subintervalPair c d g F.ξ ψx).re ≤ 2 * M := by
    have hFξ : ‖F.ξ‖ ≤ 1 := by simpa only [ξProjL_apply] using hFξ1.le
    have hp : ‖subintervalPair c d g F.ξ ψx‖ ≤ M := by
      refine (norm_subintervalPair_le_norms P.L₀_lt_L hcd.le hcI hdI hg_m zero_le_one hg_abs
        F.ξ ψx).trans ?_
      rw [one_mul]
      exact (mul_le_mul hFξ (hM n).2.2.2.2.2.2.1 (norm_nonneg _) zero_le_one).trans_eq (one_mul M)
    have ha : |(α * subintervalPair c d g F.ξ ψx).re| ≤ M := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul]
      exact (mul_le_mul hα hp (norm_nonneg _) zero_le_one).trans_eq (one_mul M)
    linarith [le_abs_self (α * subintervalPair c d g F.ξ ψx).re]
  linarith [b_int ξ (hM n).2.2.2.2.2.2.2, b_int ψx (hM n).2.2.2.2.2.2.1]

end BoundaryTraceEstimates

section GeneralRightMultiplier
variable {P : TransmissionCoefficients} {ℓ : ℝ} {μ : ℕ → ℝ} {U : ℕ → (systemOperator P).domain}

/-- Pointwise quadratic right-subinterval energy density for `W ∈ D(\mathcal{A})` at `x`. -/
def rightPointwiseEnergySq (P : TransmissionCoefficients) (W : (systemOperator P).domain)
    (x : ℝ) : ℝ :=
  ‖repFun P.L₀_lt_L (domEtaH1 W).1 x‖ ^ 2 +
    P.a₂ * ‖repFun P.L₀_lt_L (deriv1H2 (domPhiH2 W)) x‖ ^ 2 +
    ‖repFun P.L₀_lt_L (domXiH1 W).1 x‖ ^ 2 +
    ‖repFun P.L₀_lt_L (deriv1H2 (domPsiH2 W)) x‖ ^ 2

theorem rightPointwiseEnergySq_def (P : TransmissionCoefficients) (W : (systemOperator P).domain)
    (x : ℝ) :
    rightPointwiseEnergySq P W x =
      ‖repFun P.L₀_lt_L (domEtaH1 W).1 x‖ ^ 2 +
        P.a₂ * ‖repFun P.L₀_lt_L (deriv1H2 (domPhiH2 W)) x‖ ^ 2 +
        ‖repFun P.L₀_lt_L (domXiH1 W).1 x‖ ^ 2 +
        ‖repFun P.L₀_lt_L (deriv1H2 (domPsiH2 W)) x‖ ^ 2 := by rfl

theorem subintervalPair_congr_Icc {a b c d : ℝ} (hcd : c ≤ d) {w₁ w₂ : ℝ → ℝ}
    (hw : ∀ s ∈ Icc c d, w₁ s = w₂ s) (f g : L2Interval a b) :
    subintervalPair c d w₁ f g = subintervalPair c d w₂ f g := by
  rw [subintervalPair_def, subintervalPair_def]
  exact intervalIntegral.integral_congr fun s hs ↦ by
    rw [uIcc_of_le hcd] at hs; rw [hw s hs]

theorem right_subinterval_multiplier_identity (h : FreqResolventSeq P ℓ μ U)
    {c d : ℝ} (hcd : c ≤ d) (hc : c ∈ Icc P.L₀ P.L) (hd : d ∈ Icc P.L₀ P.L)
    {hM hM' : ℝ → ℝ} (hhM : ∀ s ∈ Icc c d, HasDerivAt hM (hM' s) s)
    (hhM' : ContinuousOn hM' (Icc c d)) :
    (fun n ↦
      (∫ x in c..d, hM' x * (‖(U n).1.η x‖ ^ 2 +
          P.a₂ * ‖derivIntervalL P.L₀ P.L (U n).1.φ.1 x‖ ^ 2 +
          ‖(U n).1.ξ x‖ ^ 2 + ‖derivIntervalL P.L₀ P.L (U n).1.ψ.1 x‖ ^ 2)) -
        (hM d * rightPointwiseEnergySq P (U n) d - hM c * rightPointwiseEnergySq P (U n) c) +
        2 * (subintervalPair c d hM (c₂MulL P (U n).1.ξ)
          (derivIntervalL P.L₀ P.L (U n).1.φ.1)).re +
        2 * (subintervalPair c d hM (d₂MulL P (U n).1.η)
          (derivIntervalL P.L₀ P.L (U n).1.φ.1)).re -
        2 * (subintervalPair c d hM (c₂MulL P (U n).1.η)
          (derivIntervalL P.L₀ P.L (U n).1.ψ.1)).re) =o[atTop]
      (fun n ↦ |μ n| ^ (-ℓ)) := by
  let w : ℝ → ℝ := fun s ↦ hM (projIcc c d hcd s)
  have hhM_cont : ContinuousOn hM (Icc c d) := fun s hs ↦
    (hhM s hs).continuousAt.continuousWithinAt
  have hw_cont : Continuous w :=
    hhM_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun s ↦
      (projIcc c d hcd s).2
  have hw_eq : ∀ s ∈ Icc c d, w s = hM s := fun s hs ↦ by simp [w, projIcc_of_mem hcd hs]
  have hw_eq' : ∀ s ∈ Icc c d, hM s = w s := fun s hs ↦ (hw_eq s hs).symm
  obtain ⟨Mh, hMh⟩ := isCompact_Icc.bddAbove_image
    (continuous_abs.comp_continuousOn hhM_cont)
  have hMh_nonneg : 0 ≤ Mh :=
    (abs_nonneg (hM c)).trans (hMh ⟨c, left_mem_Icc.mpr hcd, rfl⟩)
  have hw_abs : ∀ s ∈ Ioo c d, |w s| ≤ Mh := fun s hs ↦ by
    have hs' := Ioo_subset_Icc_self hs
    rw [hw_eq s hs']; exact hMh ⟨s, hs', rfl⟩
  obtain ⟨M, _, hM_bound⟩ := h.norm_coord_bounded
  let K := 2 * Mh * M * (‖φProjL P‖ + ‖ηProjL P‖ + ‖ψProjL P‖ + ‖ξProjL P‖)
  refine h.isLittleO_rpow_of_le (g := fun n ↦ K * |μ n| ^ (-ℓ) * ‖freqResidual P ℓ μ U n‖) ?_ ?_
  · filter_upwards with n
    let η := (U n).1.η; let ξ := (U n).1.ξ
    let φx := derivIntervalL P.L₀ P.L (U n).1.φ.1
    let ψx := derivIntervalL P.L₀ P.L (U n).1.ψ.1
    let φxx := deriv2H2 (domPhiH2 (U n)); let ψxx := deriv2H2 (domPsiH2 (U n))
    let F := freqResidual P ℓ μ U n
    let Fφx := derivIntervalL P.L₀ P.L F.φ.1; let Fψx := derivIntervalL P.L₀ P.L F.ψ.1
    let α : ℂ := ((|μ n| ^ (-ℓ) : ℝ) : ℂ)
    have hibp_η := re_subintervalPair_deriv_self_ibp P.L₀_lt_L (domEtaH1 (U n)).1 hcd hc hd hhM hhM'
    have hibp_φx := re_subintervalPair_deriv_self_ibp P.L₀_lt_L (deriv1H2 (domPhiH2 (U n)))
      hcd hc hd hhM hhM'
    have hibp_ξ := re_subintervalPair_deriv_self_ibp P.L₀_lt_L (domXiH1 (U n)).1 hcd hc hd hhM hhM'
    have hibp_ψx := re_subintervalPair_deriv_self_ibp P.L₀_lt_L (deriv1H2 (domPsiH2 (U n)))
      hcd hc hd hhM hhM'
    rw [value_domEtaH1] at hibp_η
    rw [valueIntervalL_deriv1H2, ← deriv2H2_def] at hibp_φx
    rw [value_domXiH1] at hibp_ξ
    rw [valueIntervalL_deriv1H2, ← deriv2H2_def] at hibp_ψx
    rw [subintervalPair_congr_Icc hcd hw_eq'] at hibp_η hibp_φx hibp_ξ hibp_ψx
    have hp_dη : subintervalPair c d w (derivIntervalL P.L₀ P.L (domEtaH1 (U n)).1) η =
        ((μ n : ℂ) * I) * subintervalPair c d w φx η - α * subintervalPair c d w Fφx η := by
      rw [h.deriv_eq_φ n, subintervalPair_sub_left P.L₀_lt_L hcd hc hd hw_cont.measurable hw_abs,
        subintervalPair_smul_left P.L₀_lt_L hcd hc hd,
        subintervalPair_smul_left P.L₀_lt_L hcd hc hd]
    have hp_dξ : subintervalPair c d w (derivIntervalL P.L₀ P.L (domXiH1 (U n)).1) ξ =
        ((μ n : ℂ) * I) * subintervalPair c d w ψx ξ - α * subintervalPair c d w Fψx ξ := by
      rw [h.deriv_eq_ψ n, subintervalPair_sub_left P.L₀_lt_L hcd hc hd hw_cont.measurable hw_abs,
        subintervalPair_smul_left P.L₀_lt_L hcd hc hd,
        subintervalPair_smul_left P.L₀_lt_L hcd hc hd]
    have hp_ηeq :
        ((μ n : ℂ) * I) * subintervalPair c d w η φx -
          (P.a₂ : ℂ) * subintervalPair c d w φxx φx +
          subintervalPair c d w (c₂MulL P ξ) φx + subintervalPair c d w (d₂MulL P η) φx =
          α * subintervalPair c d w F.η φx := by
      have he := congrArg (fun z ↦ subintervalPair c d w z φx) (h.eq_η n)
      rwa [subintervalPair_add_left P.L₀_lt_L hcd hc hd hw_cont.measurable hw_abs,
        subintervalPair_add_left P.L₀_lt_L hcd hc hd hw_cont.measurable hw_abs,
        subintervalPair_sub_left P.L₀_lt_L hcd hc hd hw_cont.measurable hw_abs,
        subintervalPair_smul_left P.L₀_lt_L hcd hc hd,
        subintervalPair_smul_left P.L₀_lt_L hcd hc hd,
        subintervalPair_smul_left P.L₀_lt_L hcd hc hd] at he
    have hp_ξeq :
        ((μ n : ℂ) * I) * subintervalPair c d w ξ ψx -
          subintervalPair c d w ψxx ψx - subintervalPair c d w (c₂MulL P η) ψx =
          α * subintervalPair c d w F.ξ ψx := by
      have he := congrArg (fun z ↦ subintervalPair c d w z ψx) (h.eq_ξ n)
      rwa [subintervalPair_sub_left P.L₀_lt_L hcd hc hd hw_cont.measurable hw_abs,
        subintervalPair_sub_left P.L₀_lt_L hcd hc hd hw_cont.measurable hw_abs,
        subintervalPair_smul_left P.L₀_lt_L hcd hc hd,
        subintervalPair_smul_left P.L₀_lt_L hcd hc hd] at he
    have hc1 : (((μ n : ℂ) * I) * subintervalPair c d w φx η).re +
        (((μ n : ℂ) * I) * subintervalPair c d w η φx).re = 0 := by
      rw [subintervalPair_conj P.L₀_lt_L hcd hc hd hw_cont.measurable hw_abs φx η]
      exact re_I_mul_add_conj (μ n) (subintervalPair c d w φx η)
    have hc2 : (((μ n : ℂ) * I) * subintervalPair c d w ψx ξ).re +
        (((μ n : ℂ) * I) * subintervalPair c d w ξ ψx).re = 0 := by
      rw [subintervalPair_conj P.L₀_lt_L hcd hc hd hw_cont.measurable hw_abs ψx ξ]
      exact re_I_mul_add_conj (μ n) (subintervalPair c d w ψx ξ)
    have hint_sum :
        ∫ x in c..d, hM' x * (‖η x‖ ^ 2 + P.a₂ * ‖φx x‖ ^ 2 + ‖ξ x‖ ^ 2 + ‖ψx x‖ ^ 2) =
          (∫ x in c..d, hM' x * ‖η x‖ ^ 2) + P.a₂ * (∫ x in c..d, hM' x * ‖φx x‖ ^ 2) +
            (∫ x in c..d, hM' x * ‖ξ x‖ ^ 2) + (∫ x in c..d, hM' x * ‖ψx x‖ ^ 2) := by
      have hhM'_c : ContinuousOn hM' (uIcc c d) := by rwa [uIcc_of_le hcd]
      have i1 := (intervalIntegrable_norm_sq_sub P.L₀_lt_L hc hd η).continuousOn_mul hhM'_c
      have i2 := (intervalIntegrable_norm_sq_sub P.L₀_lt_L hc hd φx).continuousOn_mul hhM'_c
      have i3 := (intervalIntegrable_norm_sq_sub P.L₀_lt_L hc hd ξ).continuousOn_mul hhM'_c
      have i4 := (intervalIntegrable_norm_sq_sub P.L₀_lt_L hc hd ψx).continuousOn_mul hhM'_c
      have hcongr : ∫ x in c..d, hM' x * (‖η x‖ ^ 2 + P.a₂ * ‖φx x‖ ^ 2 + ‖ξ x‖ ^ 2 + ‖ψx x‖ ^ 2) =
          ∫ x in c..d, ((hM' x * ‖η x‖ ^ 2 + P.a₂ * (hM' x * ‖φx x‖ ^ 2)) +
            hM' x * ‖ξ x‖ ^ 2) + hM' x * ‖ψx x‖ ^ 2 :=
        intervalIntegral.integral_congr fun _ _ ↦ by ring
      rw [hcongr, intervalIntegral.integral_add ((i1.add (i2.const_mul _)).add i3) i4,
        intervalIntegral.integral_add (i1.add (i2.const_mul _)) i3,
        intervalIntegral.integral_add i1 (i2.const_mul _),
        intervalIntegral.integral_const_mul]
    have h1 := congrArg Complex.re hp_dη
    have h2 := congrArg Complex.re hp_dξ
    have h3 := congrArg Complex.re hp_ηeq
    have h4 := congrArg Complex.re hp_ξeq
    simp only [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul] at h1 h2 h3 h4
    have hmain :
        (∫ x in c..d, hM' x * (‖η x‖ ^ 2 + P.a₂ * ‖φx x‖ ^ 2 + ‖ξ x‖ ^ 2 + ‖ψx x‖ ^ 2)) -
          (hM d * rightPointwiseEnergySq P (U n) d - hM c * rightPointwiseEnergySq P (U n) c) +
          2 * (subintervalPair c d hM (c₂MulL P ξ) φx).re +
          2 * (subintervalPair c d hM (d₂MulL P η) φx).re -
          2 * (subintervalPair c d hM (c₂MulL P η) ψx).re =
        2 * (α * subintervalPair c d w F.η φx).re + 2 * (α * subintervalPair c d w Fφx η).re +
          2 * (α * subintervalPair c d w F.ξ ψx).re + 2 * (α * subintervalPair c d w Fψx ξ).re := by
      rw [subintervalPair_congr_Icc hcd hw_eq' (c₂MulL P ξ) φx,
        subintervalPair_congr_Icc hcd hw_eq' (d₂MulL P η) φx,
        subintervalPair_congr_Icc hcd hw_eq' (c₂MulL P η) ψx]
      dsimp only [rightPointwiseEnergySq]
      rw [hint_sum]
      have hibp_η' :
          2 * (subintervalPair c d w (derivIntervalL P.L₀ P.L (domEtaH1 (U n)).1) η).re =
            hM d * ‖repFun P.L₀_lt_L (domEtaH1 (U n)).1 d‖ ^ 2 -
              hM c * ‖repFun P.L₀_lt_L (domEtaH1 (U n)).1 c‖ ^ 2 -
              ∫ (s : ℝ) in c..d, hM' s * ‖η s‖ ^ 2 := hibp_η
      have hibp_φx' :
          2 * (subintervalPair c d w φxx φx).re =
            hM d * ‖repFun P.L₀_lt_L (deriv1H2 (domPhiH2 (U n))) d‖ ^ 2 -
              hM c * ‖repFun P.L₀_lt_L (deriv1H2 (domPhiH2 (U n))) c‖ ^ 2 -
              ∫ (s : ℝ) in c..d, hM' s * ‖φx s‖ ^ 2 := hibp_φx
      have hibp_ξ' :
          2 * (subintervalPair c d w (derivIntervalL P.L₀ P.L (domXiH1 (U n)).1) ξ).re =
            hM d * ‖repFun P.L₀_lt_L (domXiH1 (U n)).1 d‖ ^ 2 -
              hM c * ‖repFun P.L₀_lt_L (domXiH1 (U n)).1 c‖ ^ 2 -
              ∫ (s : ℝ) in c..d, hM' s * ‖ξ s‖ ^ 2 := hibp_ξ
      have hibp_ψx' :
          2 * (subintervalPair c d w ψxx ψx).re =
            hM d * ‖repFun P.L₀_lt_L (deriv1H2 (domPsiH2 (U n))) d‖ ^ 2 -
              hM c * ‖repFun P.L₀_lt_L (deriv1H2 (domPsiH2 (U n))) c‖ ^ 2 -
              ∫ (s : ℝ) in c..d, hM' s * ‖ψx s‖ ^ 2 := hibp_ψx
      linear_combination hibp_η' + P.a₂ * hibp_φx' + hibp_ξ' + hibp_ψx' -
        2 * h1 - 2 * h2 + 2 * h3 + 2 * h4 - 2 * hc1 - 2 * hc2
    rw [Real.norm_eq_abs, hmain]
    have hα : ‖α‖ = |μ n| ^ (-ℓ) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (h.rpow_abs_pos (-ℓ) n)]
    have hF_bd (z : L2Interval P.L₀ P.L) (g : L2Interval P.L₀ P.L) (hg : ‖g‖ ≤ M) :
        |2 * (α * subintervalPair c d w z g).re| ≤ (2 * Mh * M) * |μ n| ^ (-ℓ) * ‖z‖ := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hcs : |(α * subintervalPair c d w z g).re| ≤
          |μ n| ^ (-ℓ) * (Mh * (‖z‖ * M)) := by
        refine (Complex.abs_re_le_norm (α * subintervalPair c d w z g)).trans ?_
        rw [norm_mul, hα]
        have hp : ‖subintervalPair c d w z g‖ ≤ Mh * (‖z‖ * M) :=
          (norm_subintervalPair_le_norms P.L₀_lt_L hcd hc hd hw_cont.measurable
            hMh_nonneg hw_abs z g).trans <| by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_left hg (mul_nonneg hMh_nonneg (norm_nonneg z))
        exact mul_le_mul_of_nonneg_left hp (h.rpow_abs_pos (-ℓ) n).le
      calc 2 * |(α * subintervalPair c d w z g).re|
          ≤ 2 * (|μ n| ^ (-ℓ) * (Mh * (‖z‖ * M))) := by linarith
        _ = (2 * Mh * M) * |μ n| ^ (-ℓ) * ‖z‖ := by ring
    have hFφx : ‖Fφx‖ ≤ ‖φProjL P‖ * ‖F‖ :=
      ((norm_derivIntervalL_le P.L₀ P.L _).trans_eq
        ((Submodule.norm_coe _).trans (congrArg norm (φProjL_apply P _).symm))).trans
        ((φProjL P).le_opNorm _)
    have hFψx : ‖Fψx‖ ≤ ‖ψProjL P‖ * ‖F‖ :=
      ((norm_derivIntervalL_le P.L₀ P.L _).trans_eq
        ((Submodule.norm_coe _).trans (congrArg norm (ψProjL_apply P _).symm))).trans
        ((ψProjL P).le_opNorm _)
    have hFη : ‖F.η‖ ≤ ‖ηProjL P‖ * ‖F‖ := by
      simpa only [ηProjL_apply] using (ηProjL P).le_opNorm F
    have hFξ : ‖F.ξ‖ ≤ ‖ξProjL P‖ * ‖F‖ := by
      simpa only [ξProjL_apply] using (ξProjL P).le_opNorm F
    have b1 := (hF_bd F.η φx (hM_bound n).2.2.2.2.1).trans
      (mul_le_mul_of_nonneg_left hFη (by positivity))
    have b2 := (hF_bd Fφx η (hM_bound n).2.2.2.2.2.1).trans
      (mul_le_mul_of_nonneg_left hFφx (by positivity))
    have b3 := (hF_bd F.ξ ψx (hM_bound n).2.2.2.2.2.2.1).trans
      (mul_le_mul_of_nonneg_left hFξ (by positivity))
    have b4 := (hF_bd Fψx ξ (hM_bound n).2.2.2.2.2.2.2).trans
      (mul_le_mul_of_nonneg_left hFψx (by positivity))
    have t1 := abs_add_le
      (2 * (α * subintervalPair c d w F.η φx).re + 2 * (α * subintervalPair c d w Fφx η).re +
        2 * (α * subintervalPair c d w F.ξ ψx).re)
      (2 * (α * subintervalPair c d w Fψx ξ).re)
    have t2 := abs_add_le
      (2 * (α * subintervalPair c d w F.η φx).re + 2 * (α * subintervalPair c d w Fφx η).re)
      (2 * (α * subintervalPair c d w F.ξ ψx).re)
    have t3 := abs_add_le
      (2 * (α * subintervalPair c d w F.η φx).re)
      (2 * (α * subintervalPair c d w Fφx η).re)
    calc |2 * (α * subintervalPair c d w F.η φx).re + 2 * (α * subintervalPair c d w Fφx η).re +
          2 * (α * subintervalPair c d w F.ξ ψx).re + 2 * (α * subintervalPair c d w Fψx ξ).re|
        ≤ 2 * Mh * M * |μ n| ^ (-ℓ) * (‖ηProjL P‖ * ‖F‖) +
            2 * Mh * M * |μ n| ^ (-ℓ) * (‖φProjL P‖ * ‖F‖) +
            2 * Mh * M * |μ n| ^ (-ℓ) * (‖ξProjL P‖ * ‖F‖) +
            2 * Mh * M * |μ n| ^ (-ℓ) * (‖ψProjL P‖ * ‖F‖) := by linarith
      _ = K * |μ n| ^ (-ℓ) * ‖F‖ := by dsimp [K]; ring
  · rw [h.isLittleO_rpow_iff]
    refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ le_of_eq ?_)
      (by simpa only [mul_zero] using h.tendsto_norm_freqResidual.const_mul K)
    have hK_nn : 0 ≤ K := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hK_nn
      (h.rpow_abs_pos (-ℓ) n).le) (norm_nonneg _))]
    calc |μ n| ^ (- -ℓ) * (K * |μ n| ^ (-ℓ) * ‖freqResidual P ℓ μ U n‖)
        = K * (|μ n| ^ ℓ * |μ n| ^ (-ℓ)) * ‖freqResidual P ℓ μ U n‖ := by ring_nf
      _ = K * ‖freqResidual P ℓ μ U n‖ := by
          rw [← Real.rpow_add (h.abs_freq_pos n), add_neg_cancel, Real.rpow_zero, mul_one]

/-- General multiplier identity on `(L₀, L)` for `h ∈ C¹([L₀, L])` vanishing at `L₀` and `L`
(`\label{lemme6}`, (4.49)). -/
theorem right_multiplier_identity_isLittleO (h : FreqResolventSeq P ℓ μ U)
    {hM hM' : ℝ → ℝ} (hhM : ∀ s ∈ Icc P.L₀ P.L, HasDerivAt hM (hM' s) s)
    (hhM' : ContinuousOn hM' (Icc P.L₀ P.L)) (hL0 : hM P.L₀ = 0) (hL : hM P.L = 0) :
    (fun n ↦
      (∫ x in P.L₀..P.L, hM' x * (‖(U n).1.η x‖ ^ 2 +
          P.a₂ * ‖derivIntervalL P.L₀ P.L (U n).1.φ.1 x‖ ^ 2 +
          ‖(U n).1.ξ x‖ ^ 2 + ‖derivIntervalL P.L₀ P.L (U n).1.ψ.1 x‖ ^ 2)) +
        2 * (subintervalPair P.L₀ P.L hM (c₂MulL P (U n).1.ξ)
          (derivIntervalL P.L₀ P.L (U n).1.φ.1)).re +
        2 * (subintervalPair P.L₀ P.L hM (d₂MulL P (U n).1.η)
          (derivIntervalL P.L₀ P.L (U n).1.φ.1)).re -
        2 * (subintervalPair P.L₀ P.L hM (c₂MulL P (U n).1.η)
          (derivIntervalL P.L₀ P.L (U n).1.ψ.1)).re) =o[atTop]
      (fun n ↦ |μ n| ^ (-ℓ)) := by
  simpa only [hL0, hL, zero_mul, sub_zero] using
    right_subinterval_multiplier_identity h P.L₀_lt_L.le (left_mem_Icc.mpr P.L₀_lt_L.le)
      (right_mem_Icc.mpr P.L₀_lt_L.le) hhM hhM'

end GeneralRightMultiplier

end Papers.arxiv_2310_08290
end
