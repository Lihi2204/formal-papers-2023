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
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2310_08290.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# High-Frequency Resolvent Sequences, Smooth Cutoffs, and Damping Velocity Decay

Frequency-domain contradiction sequence infrastructure, cubic-Hermite `C¹` cutoff functions
`θ₁, …, θ₅` on `(L₀, L)`, uniform `L²` high-frequency bounds, subinterval sesquilinear pairing
calculus, and localized `(φ, η)` damping-region decay estimates for `arXiv:2310.08290v1`.
`FreqResolventSeq` uses `‖U_n‖_ℋ ≤ 1` (`of_norm_eq_one` for unit norm) so all decay estimates hold
non-vacuously on genuine nonzero domain sequences (`exists_freqResolventSeq_ne_zero`).

## Source correspondence

- Sequence `(4.2)`–`(4.14)` (`\label{hn}`–`\label{ref2}`, lines 553–579): `freqResidual`,
  `FreqResolventSeq`, `FreqResolventSeq.freq_{u,y,φ,ψ}_l2_isBigO`.
- `\label{lemme1}` (lines 581–593): `eta_damping_isLittleO`, `freq_phi_damping_isLittleO`.
- Cutoffs `θ₁, …, θ₅` (lines 614–618, 652–660, 752–760, 921–939): `cutoffTheta1`–`cutoffTheta5`.

## Formalization notes

In `arXiv:2310.08290v1` (lines 608, 645, 745, 809, 921), `max(β₂, (β₃ - β₂) / 5) < δ < β₄` inverts
`[β₂ + 3δ, β₃ - 2δ]` and omits `β₃ ≤ β₄ - δ`; `ValidCutoffStep` repairs this to
`0 < δ ∧ δ < (β₃ - β₂) / 5 ∧ δ < β₄ - β₃` (see `Papers/arxiv_2310_08290/README.md`).
-/

public section
noncomputable section
namespace Papers.arxiv_2310_08290

open Asymptotics Complex Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace Interval NNReal Real Topology

/-- Admissible step size `δ` for the nested cutoffs on `(L₀, L)`. -/
structure ValidCutoffStep (P : TransmissionCoefficients) (δ : ℝ) : Prop where
  pos : 0 < δ
  lt_fifth : δ < (P.β₃ - P.β₂) / 5
  lt_right : δ < P.β₄ - P.β₃

/-- Canonical admissible cutoff step `min((β₃ - β₂) / 10, (β₄ - β₃) / 2)` for `P`. -/
def defaultCutoffStep (P : TransmissionCoefficients) : ℝ :=
  min ((P.β₃ - P.β₂) / 10) ((P.β₄ - P.β₃) / 2)

theorem defaultCutoffStep_def (P : TransmissionCoefficients) :
    defaultCutoffStep P = min ((P.β₃ - P.β₂) / 10) ((P.β₄ - P.β₃) / 2) := by rfl

theorem validCutoffStep_default (P : TransmissionCoefficients) :
    ValidCutoffStep P (defaultCutoffStep P) := by
  have h23 : 0 < P.β₃ - P.β₂ := sub_pos.mpr P.β₂_lt_β₃
  have h34 : 0 < P.β₄ - P.β₃ := sub_pos.mpr P.β₃_lt_β₄
  exact ⟨lt_min (by positivity) (by positivity),
    (min_le_left _ _).trans_lt (by linarith), (min_le_right _ _).trans_lt (by linarith)⟩

theorem exists_validCutoffStep (P : TransmissionCoefficients) : ∃ δ, ValidCutoffStep P δ :=
  ⟨defaultCutoffStep P, validCutoffStep_default P⟩

namespace ValidCutoffStep
variable {P : TransmissionCoefficients} {δ : ℝ} (hδ : ValidCutoffStep P δ)
include hδ
theorem β₂_lt_add_one : P.β₂ < P.β₂ + δ := by linarith [hδ.pos]
theorem add_one_lt_add_two : P.β₂ + δ < P.β₂ + 2 * δ := by linarith [hδ.pos]
theorem add_two_lt_add_three : P.β₂ + 2 * δ < P.β₂ + 3 * δ := by linarith [hδ.pos]
theorem add_three_lt_sub_two : P.β₂ + 3 * δ < P.β₃ - 2 * δ := by linarith [hδ.lt_fifth]
theorem sub_two_lt_sub_one : P.β₃ - 2 * δ < P.β₃ - δ := by linarith [hδ.pos]
theorem sub_one_lt_β₃ : P.β₃ - δ < P.β₃ := by linarith [hδ.pos]
theorem β₃_lt_β₄_sub_one : P.β₃ < P.β₄ - δ := by linarith [hδ.lt_right]
theorem β₄_sub_one_lt_β₄ : P.β₄ - δ < P.β₄ := by linarith [hδ.pos]
theorem β₁_lt_add_three : P.β₁ < P.β₂ + 3 * δ := by linarith [P.β₁_lt_β₂, hδ.pos]
theorem add_one_lt_β₃ : P.β₂ + δ < P.β₃ := by linarith [hδ.pos, hδ.lt_fifth]
theorem add_one_lt_β₄_sub_one : P.β₂ + δ < P.β₄ - δ := hδ.add_one_lt_β₃.trans hδ.β₃_lt_β₄_sub_one
theorem add_two_lt_sub_one : P.β₂ + 2 * δ < P.β₃ - δ := by linarith [hδ.pos, hδ.lt_fifth]
end ValidCutoffStep

/-- Smooth cubic-Hermite monotone ramp equal to `0` on `(-∞, a]` and `1` on `[b, +∞)`. -/
def hermiteRamp (a b x : ℝ) : ℝ :=
  let t := max 0 (min 1 ((x - a) / (b - a))); 3 * t ^ 2 - 2 * t ^ 3

/-- Exact derivative of `hermiteRamp a b`, supported in `[a, b]`. -/
def hermiteRampDeriv (a b x : ℝ) : ℝ :=
  let t := (x - a) / (b - a); max 0 (6 * t * (1 - t) / (b - a))

theorem hermiteRamp_of_le {a b x : ℝ} (hab : a < b) (hx : x ≤ a) : hermiteRamp a b x = 0 := by
  have ht := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_pos.mpr hab).le
  simp [hermiteRamp, max_eq_left ((min_le_right _ _).trans ht)]

theorem hermiteRamp_of_ge {a b x : ℝ} (hab : a < b) (hx : b ≤ x) : hermiteRamp a b x = 1 := by
  have ht : 1 ≤ (x - a) / (b - a) := (le_div_iff₀ (sub_pos.mpr hab)).mpr (by linarith)
  simp [hermiteRamp, min_eq_left ht]; norm_num

theorem hermiteRamp_nonneg (a b x : ℝ) : 0 ≤ hermiteRamp a b x := by
  dsimp only [hermiteRamp]; set t := max 0 (min 1 ((x - a) / (b - a)))
  nlinarith [sq_nonneg t, (le_max_left 0 _ : 0 ≤ t), (max_le zero_le_one (min_le_left _ _) : t ≤ 1)]

theorem hermiteRamp_le_one (a b x : ℝ) : hermiteRamp a b x ≤ 1 := by
  dsimp only [hermiteRamp]; set t := max 0 (min 1 ((x - a) / (b - a)))
  nlinarith [sq_nonneg (1 - t), (le_max_left 0 _ : 0 ≤ t),
    (max_le zero_le_one (min_le_left _ _) : t ≤ 1)]

theorem hermiteRampDeriv_of_le {a b x : ℝ} (hab : a < b) (hx : x ≤ a) :
    hermiteRampDeriv a b x = 0 := by
  have hba := sub_pos.mpr hab
  have ht := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hba.le
  exact max_eq_left (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) hba.le)

theorem hermiteRampDeriv_of_ge {a b x : ℝ} (hab : a < b) (hx : b ≤ x) :
    hermiteRampDeriv a b x = 0 := by
  have hba := sub_pos.mpr hab
  have ht : 1 ≤ (x - a) / (b - a) := (le_div_iff₀ hba).mpr (by linarith)
  exact max_eq_left (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) hba.le)

theorem continuous_hermiteRampDeriv (a b : ℝ) : Continuous (hermiteRampDeriv a b) := by
  unfold hermiteRampDeriv; fun_prop

theorem abs_hermiteRampDeriv_le {a b : ℝ} (hab : a < b) (x : ℝ) :
    |hermiteRampDeriv a b x| ≤ 3 / (2 * (b - a)) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [abs_of_nonneg (le_max_left _ _)]; refine max_le (by positivity) ?_
  set t := (x - a) / (b - a)
  calc 6 * t * (1 - t) / (b - a) ≤ (3 / 2) / (b - a) :=
        div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (t - 1 / 2)]) hba.le
    _ = 3 / (2 * (b - a)) := by rw [div_div, mul_comm]

private lemma hermiteRamp_eq_cubic_on_Icc {a b x : ℝ} (hab : a < b) (hx : x ∈ Icc a b) :
    hermiteRamp a b x = 3 * ((x - a) / (b - a)) ^ 2 - 2 * ((x - a) / (b - a)) ^ 3 := by
  have hba := sub_pos.mpr hab; have ht0 := div_nonneg (sub_nonneg.mpr hx.1) hba.le
  have ht1 : (x - a) / (b - a) ≤ 1 := (div_le_one hba).mpr (by linarith [hx.2])
  simp [hermiteRamp, min_eq_right ht1, max_eq_right ht0]

private lemma hermiteRampDeriv_eq_on_Icc {a b x : ℝ} (hab : a < b) (hx : x ∈ Icc a b) :
    hermiteRampDeriv a b x = 6 * ((x - a) / (b - a)) * (1 - (x - a) / (b - a)) / (b - a) := by
  have hba := sub_pos.mpr hab; have ht0 := div_nonneg (sub_nonneg.mpr hx.1) hba.le
  have ht1 : (x - a) / (b - a) ≤ 1 := (div_le_one hba).mpr (by linarith [hx.2])
  exact max_eq_right (div_nonneg (mul_nonneg (by linarith) (by linarith)) hba.le)

private lemma hasDerivAt_hermiteCubic {a b : ℝ} (_hab : a < b) (x : ℝ) :
    HasDerivAt (fun s ↦ 3 * ((s - a) / (b - a)) ^ 2 - 2 * ((s - a) / (b - a)) ^ 3)
      (6 * ((x - a) / (b - a)) * (1 - (x - a) / (b - a)) / (b - a)) x := by
  have ht : HasDerivAt (fun s ↦ (s - a) / (b - a)) (1 / (b - a)) x := by
    simpa using ((hasDerivAt_id x).sub_const a).div_const (b - a)
  refine (((ht.pow 2).const_mul 3).sub ((ht.pow 3).const_mul 2)).congr_deriv ?_
  simp only [Nat.add_one_sub_one, div_eq_mul_inv]; ring

theorem hasDerivAt_hermiteRamp {a b : ℝ} (hab : a < b) (x : ℝ) :
    HasDerivAt (hermiteRamp a b) (hermiteRampDeriv a b x) x := by
  rcases lt_trichotomy x a with hxa | rfl | hax
  · rw [hermiteRampDeriv_of_le hab hxa.le]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hxa) fun s hs ↦ hermiteRamp_of_le hab hs.le)
  · rw [hermiteRampDeriv_of_le hab le_rfl, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := x)]
    refine HasDerivWithinAt.union
      (((hasDerivAt_const x (0 : ℝ)).hasDerivWithinAt).congr
        (fun s hs ↦ hermiteRamp_of_le hab hs) (hermiteRamp_of_le hab le_rfl)) ?_
    have h0 : 6 * ((x - x) / (b - x)) * (1 - (x - x) / (b - x)) / (b - x) = 0 := by ring
    exact ((h0 ▸ hasDerivAt_hermiteCubic hab x).hasDerivWithinAt (s := Ici x)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Icc_mem_nhdsGE hab) fun s hs ↦ hermiteRamp_eq_cubic_on_Icc hab hs)
      (hermiteRamp_eq_cubic_on_Icc hab (left_mem_Icc.mpr hab.le))
  · rcases lt_trichotomy x b with hxb | rfl | hbx
    · rw [hermiteRampDeriv_eq_on_Icc hab ⟨hax.le, hxb.le⟩]
      exact (hasDerivAt_hermiteCubic hab x).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds hax hxb) fun s hs ↦
          hermiteRamp_eq_cubic_on_Icc hab ⟨hs.1.le, hs.2.le⟩)
    · rw [hermiteRampDeriv_of_ge hax le_rfl, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := x)]
      refine HasDerivWithinAt.union ?_
        (((hasDerivAt_const x (1 : ℝ)).hasDerivWithinAt).congr
          (fun s hs ↦ hermiteRamp_of_ge hax hs) (hermiteRamp_of_ge hax le_rfl))
      have h0 : 6 * ((x - a) / (x - a)) * (1 - (x - a) / (x - a)) / (x - a) = 0 := by
        rw [div_self (sub_pos.mpr hax).ne']; ring
      exact ((h0 ▸ hasDerivAt_hermiteCubic hax x).hasDerivWithinAt
        (s := Iic x)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Icc_mem_nhdsLE hax) fun s hs ↦
          hermiteRamp_eq_cubic_on_Icc hax hs)
        (hermiteRamp_eq_cubic_on_Icc hax (right_mem_Icc.mpr hax.le))
    · rw [hermiteRampDeriv_of_ge hab hbx.le]
      exact (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds hbx) fun s hs ↦ hermiteRamp_of_ge hab hs.le)

/-- Smooth `C¹` bump function supported in `[a₁, b₂]` and equal to `1` on `[a₂, b₁]`. -/
def hermiteBump (a₁ a₂ b₁ b₂ x : ℝ) : ℝ := hermiteRamp a₁ a₂ x * (1 - hermiteRamp b₁ b₂ x)
/-- Exact derivative of `hermiteBump a₁ a₂ b₁ b₂`. -/
def hermiteBumpDeriv (a₁ a₂ b₁ b₂ x : ℝ) : ℝ :=
  hermiteRampDeriv a₁ a₂ x * (1 - hermiteRamp b₁ b₂ x) -
    hermiteRamp a₁ a₂ x * hermiteRampDeriv b₁ b₂ x

theorem hermiteBump_nonneg (a₁ a₂ b₁ b₂ x : ℝ) : 0 ≤ hermiteBump a₁ a₂ b₁ b₂ x :=
  mul_nonneg (hermiteRamp_nonneg _ _ _) (sub_nonneg.mpr (hermiteRamp_le_one _ _ _))
theorem hermiteBump_le_one (a₁ a₂ b₁ b₂ x : ℝ) : hermiteBump a₁ a₂ b₁ b₂ x ≤ 1 := by
  unfold hermiteBump
  nlinarith [hermiteRamp_nonneg a₁ a₂ x, hermiteRamp_le_one a₁ a₂ x,
    hermiteRamp_nonneg b₁ b₂ x, hermiteRamp_le_one b₁ b₂ x]
theorem abs_hermiteBump_le_one (a₁ a₂ b₁ b₂ x : ℝ) : |hermiteBump a₁ a₂ b₁ b₂ x| ≤ 1 := by
  rw [abs_of_nonneg (hermiteBump_nonneg _ _ _ _ x)]; exact hermiteBump_le_one _ _ _ _ x
theorem hermiteBump_of_le {a₁ a₂ b₁ b₂ x : ℝ} (ha : a₁ < a₂) (hx : x ≤ a₁) :
    hermiteBump a₁ a₂ b₁ b₂ x = 0 := by simp [hermiteBump, hermiteRamp_of_le ha hx]
theorem hermiteBump_of_ge {a₁ a₂ b₁ b₂ x : ℝ} (hb : b₁ < b₂) (hx : b₂ ≤ x) :
    hermiteBump a₁ a₂ b₁ b₂ x = 0 := by simp [hermiteBump, hermiteRamp_of_ge hb hx]
theorem hermiteBump_eq_one {a₁ a₂ b₁ b₂ x : ℝ} (ha : a₁ < a₂) (hb : b₁ < b₂)
    (hx : x ∈ Icc a₂ b₁) : hermiteBump a₁ a₂ b₁ b₂ x = 1 := by
  simp [hermiteBump, hermiteRamp_of_ge ha hx.1, hermiteRamp_of_le hb hx.2]

theorem hasDerivAt_hermiteBump {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ < a₂) (hb : b₁ < b₂) (x : ℝ) :
    HasDerivAt (hermiteBump a₁ a₂ b₁ b₂) (hermiteBumpDeriv a₁ a₂ b₁ b₂ x) x :=
  ((hasDerivAt_hermiteRamp ha x).mul ((hasDerivAt_hermiteRamp hb x).const_sub 1)).congr_deriv
    (by unfold hermiteBumpDeriv; ring)

theorem continuous_hermiteBump {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ < a₂) (hb : b₁ < b₂) :
    Continuous (hermiteBump a₁ a₂ b₁ b₂) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_hermiteBump ha hb x).continuousAt

theorem continuous_hermiteBumpDeriv {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ < a₂) (hb : b₁ < b₂) :
    Continuous (hermiteBumpDeriv a₁ a₂ b₁ b₂) :=
  ((continuous_hermiteRampDeriv a₁ a₂).mul
    (continuous_const.sub (continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_hermiteRamp hb x).continuousAt))).sub
    ((continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_hermiteRamp ha x).continuousAt).mul
      (continuous_hermiteRampDeriv b₁ b₂))

theorem abs_hermiteBumpDeriv_le {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ < a₂) (hb : b₁ < b₂) (x : ℝ) :
    |hermiteBumpDeriv a₁ a₂ b₁ b₂ x| ≤ 3 / (2 * (a₂ - a₁)) + 3 / (2 * (b₂ - b₁)) := by
  unfold hermiteBumpDeriv
  have h1 : |hermiteRampDeriv a₁ a₂ x * (1 - hermiteRamp b₁ b₂ x)| ≤ 3 / (2 * (a₂ - a₁)) := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hermiteRamp_le_one _ _ _))]
    exact (mul_le_of_le_one_right (abs_nonneg _)
      (sub_le_self _ (hermiteRamp_nonneg _ _ _))).trans (abs_hermiteRampDeriv_le ha x)
  have h2 : |hermiteRamp a₁ a₂ x * hermiteRampDeriv b₁ b₂ x| ≤ 3 / (2 * (b₂ - b₁)) := by
    rw [abs_mul, abs_of_nonneg (hermiteRamp_nonneg _ _ _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hermiteRamp_le_one _ _ _)).trans
      (abs_hermiteRampDeriv_le hb x)
  exact (abs_sub _ _).trans (add_le_add h1 h2)

theorem abs_hermiteBumpDeriv_step_le {a₁ a₂ b₁ b₂ δ : ℝ} (hδ : 0 < δ)
    (ha : a₂ - a₁ = δ) (hb : b₂ - b₁ = δ) (x : ℝ) :
    |hermiteBumpDeriv a₁ a₂ b₁ b₂ x| ≤ 3 / δ := by
  refine (abs_hermiteBumpDeriv_le (by linarith) (by linarith) x).trans ?_
  rw [ha, hb]; have := hδ.ne'; field_simp; norm_num

/-- First cutoff `θ₁` supported in `[β₂, β₄]` and equal to `1` on `[β₂ + δ, β₄ - δ]`. -/
def cutoffTheta1 (P : TransmissionCoefficients) (δ : ℝ) : ℝ → ℝ :=
  hermiteBump P.β₂ (P.β₂ + δ) (P.β₄ - δ) P.β₄
/-- Derivative of `cutoffTheta1 P δ`. -/
def cutoffTheta1Deriv (P : TransmissionCoefficients) (δ : ℝ) : ℝ → ℝ :=
  hermiteBumpDeriv P.β₂ (P.β₂ + δ) (P.β₄ - δ) P.β₄
/-- Second cutoff `θ₂` supported in `[β₂ + δ, β₃]` and equal to `1` on `[β₂ + 2δ, β₃ - δ]`. -/
def cutoffTheta2 (P : TransmissionCoefficients) (δ : ℝ) : ℝ → ℝ :=
  hermiteBump (P.β₂ + δ) (P.β₂ + 2 * δ) (P.β₃ - δ) P.β₃
/-- Derivative of `cutoffTheta2 P δ`. -/
def cutoffTheta2Deriv (P : TransmissionCoefficients) (δ : ℝ) : ℝ → ℝ :=
  hermiteBumpDeriv (P.β₂ + δ) (P.β₂ + 2 * δ) (P.β₃ - δ) P.β₃
/-- Third cutoff `θ₃` supported in `[β₂ + 2δ, β₃ - δ]` and equal to `1` on `[β₂ + 3δ, β₃ - 2δ]`. -/
def cutoffTheta3 (P : TransmissionCoefficients) (δ : ℝ) : ℝ → ℝ :=
  hermiteBump (P.β₂ + 2 * δ) (P.β₂ + 3 * δ) (P.β₃ - 2 * δ) (P.β₃ - δ)
/-- Derivative of `cutoffTheta3 P δ`. -/
def cutoffTheta3Deriv (P : TransmissionCoefficients) (δ : ℝ) : ℝ → ℝ :=
  hermiteBumpDeriv (P.β₂ + 2 * δ) (P.β₂ + 3 * δ) (P.β₃ - 2 * δ) (P.β₃ - δ)
/-- Fourth cutoff `θ₄` equal to `1` on `(-∞, β₂ + 3δ]` and `0` on `[β₃ - 2δ, +∞)`. -/
def cutoffTheta4 (P : TransmissionCoefficients) (δ x : ℝ) : ℝ :=
  1 - hermiteRamp (P.β₂ + 3 * δ) (P.β₃ - 2 * δ) x
/-- Derivative of `cutoffTheta4 P δ`. -/
def cutoffTheta4Deriv (P : TransmissionCoefficients) (δ x : ℝ) : ℝ :=
  -hermiteRampDeriv (P.β₂ + 3 * δ) (P.β₃ - 2 * δ) x
/-- Fifth cutoff `θ₅` equal to `0` on `(-∞, β₂ + 3δ]` and `1` on `[β₃ - 2δ, +∞)`. -/
def cutoffTheta5 (P : TransmissionCoefficients) (δ : ℝ) : ℝ → ℝ :=
  hermiteRamp (P.β₂ + 3 * δ) (P.β₃ - 2 * δ)
/-- Derivative of `cutoffTheta5 P δ`. -/
def cutoffTheta5Deriv (P : TransmissionCoefficients) (δ : ℝ) : ℝ → ℝ :=
  hermiteRampDeriv (P.β₂ + 3 * δ) (P.β₃ - 2 * δ)

theorem cutoffTheta1_def (P : TransmissionCoefficients) (δ : ℝ) :
    cutoffTheta1 P δ = hermiteBump P.β₂ (P.β₂ + δ) (P.β₄ - δ) P.β₄ := by rfl
theorem cutoffTheta1Deriv_def (P : TransmissionCoefficients) (δ : ℝ) :
    cutoffTheta1Deriv P δ = hermiteBumpDeriv P.β₂ (P.β₂ + δ) (P.β₄ - δ) P.β₄ := by rfl
theorem cutoffTheta2_def (P : TransmissionCoefficients) (δ : ℝ) :
    cutoffTheta2 P δ = hermiteBump (P.β₂ + δ) (P.β₂ + 2 * δ) (P.β₃ - δ) P.β₃ := by rfl
theorem cutoffTheta2Deriv_def (P : TransmissionCoefficients) (δ : ℝ) :
    cutoffTheta2Deriv P δ = hermiteBumpDeriv (P.β₂ + δ) (P.β₂ + 2 * δ) (P.β₃ - δ) P.β₃ := by rfl
theorem cutoffTheta3_def (P : TransmissionCoefficients) (δ : ℝ) :
    cutoffTheta3 P δ = hermiteBump (P.β₂ + 2 * δ) (P.β₂ + 3 * δ) (P.β₃ - 2 * δ) (P.β₃ - δ) := by
  rfl
theorem cutoffTheta3Deriv_def (P : TransmissionCoefficients) (δ : ℝ) :
    cutoffTheta3Deriv P δ =
      hermiteBumpDeriv (P.β₂ + 2 * δ) (P.β₂ + 3 * δ) (P.β₃ - 2 * δ) (P.β₃ - δ) := by rfl
theorem cutoffTheta4_def (P : TransmissionCoefficients) (δ x : ℝ) :
    cutoffTheta4 P δ x = 1 - hermiteRamp (P.β₂ + 3 * δ) (P.β₃ - 2 * δ) x := by rfl
theorem cutoffTheta4Deriv_def (P : TransmissionCoefficients) (δ x : ℝ) :
    cutoffTheta4Deriv P δ x = -hermiteRampDeriv (P.β₂ + 3 * δ) (P.β₃ - 2 * δ) x := by rfl
theorem cutoffTheta5_def (P : TransmissionCoefficients) (δ : ℝ) :
    cutoffTheta5 P δ = hermiteRamp (P.β₂ + 3 * δ) (P.β₃ - 2 * δ) := by rfl
theorem cutoffTheta5Deriv_def (P : TransmissionCoefficients) (δ : ℝ) :
    cutoffTheta5Deriv P δ = hermiteRampDeriv (P.β₂ + 3 * δ) (P.β₃ - 2 * δ) := by rfl

/-- Scaled resolvent residual `F_n = |μ_n|^ℓ ((i μ_n) U_n - 𝒜 U_n)` in `EnergySpace P`. -/
def freqResidual (P : TransmissionCoefficients) (ℓ : ℝ) (μ : ℕ → ℝ)
    (U : ℕ → (systemOperator P).domain) (n : ℕ) : EnergySpace P :=
  ((|μ n| ^ ℓ : ℝ) : ℂ) • (((μ n : ℂ) * I) • (U n : EnergySpace P) - systemOperator P (U n))

theorem freqResidual_def (P : TransmissionCoefficients) (ℓ : ℝ) (μ : ℕ → ℝ)
    (U : ℕ → (systemOperator P).domain) (n : ℕ) :
    freqResidual P ℓ μ U n =
      ((|μ n| ^ ℓ : ℝ) : ℂ) • (((μ n : ℂ) * I) • (U n : EnergySpace P) - systemOperator P (U n)) :=
  by rfl

/-- High-frequency bounded resolvent sequence `(μ_n, U_n) ⊂ ℝ \ {0} × D(𝒜)` of order `ℓ ≥ 0`
satisfying `|μ_n| → +∞`, `‖U_n‖_ℋ ≤ 1`, and `F_n = |μ_n|^ℓ ((i μ_n) U_n - 𝒜 U_n) → 0` in `ℋ`. -/
structure FreqResolventSeq (P : TransmissionCoefficients) (ℓ : ℝ) (μ : ℕ → ℝ)
    (U : ℕ → (systemOperator P).domain) : Prop where
  nonneg_ord : 0 ≤ ℓ
  freq_ne_zero : ∀ n, μ n ≠ 0
  tendsto_abs_freq : Tendsto (fun n ↦ |μ n|) atTop atTop
  norm_le_one : ∀ n, ‖(U n : EnergySpace P)‖ ≤ 1
  tendsto_freqResidual : Tendsto (freqResidual P ℓ μ U) atTop (𝓝 0)

theorem FreqResolventSeq.of_norm_eq_one {P : TransmissionCoefficients} {ℓ : ℝ} {μ : ℕ → ℝ}
    {U : ℕ → (systemOperator P).domain} (hℓ : 0 ≤ ℓ) (hμ0 : ∀ n, μ n ≠ 0)
    (hμ : Tendsto (fun n ↦ |μ n|) atTop atTop) (hU : ∀ n, ‖(U n : EnergySpace P)‖ = 1)
    (hF : Tendsto (freqResidual P ℓ μ U) atTop (𝓝 0)) : FreqResolventSeq P ℓ μ U :=
  ⟨hℓ, hμ0, hμ, fun n ↦ (hU n).le, hF⟩

/-- Every `P : TransmissionCoefficients` and `ℓ ≥ 0` admits a genuine high-frequency resolvent
sequence `(μ_n, U_n)` with `U_n ≠ 0` for all `n`. -/
theorem exists_freqResolventSeq_ne_zero (P : TransmissionCoefficients) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    ∃ (μ : ℕ → ℝ) (U : ℕ → (systemOperator P).domain),
      (∀ n, (U n : EnergySpace P) ≠ 0) ∧ FreqResolventSeq P ℓ μ U := by
  let W := exampleDomainState P; have hW0 := exampleDomainState_ne_zero P
  have hWn : 0 < ‖(W : EnergySpace P)‖ := norm_pos_iff.mpr hW0
  let μ : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hμ1 : ∀ n, 1 ≤ μ n := fun n ↦ by dsimp [μ]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hμ_pos : ∀ n, 0 < μ n := fun n ↦ zero_lt_one.trans_le (hμ1 n)
  have hμ_top : Tendsto μ atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  let r : ℕ → ℝ := fun n ↦ (μ n) ^ (-(ℓ + 2))
  have hr_pos : ∀ n, 0 < r n := fun n ↦ Real.rpow_pos_of_pos (hμ_pos n) _
  let c : ℕ → ℂ := fun n ↦ ((r n / ‖(W : EnergySpace P)‖ : ℝ) : ℂ)
  refine ⟨μ, fun n ↦ c n • W, fun n ↦ smul_ne_zero (Complex.ofReal_ne_zero.mpr
    (div_pos (hr_pos n) hWn).ne') hW0, hℓ, fun n ↦ (hμ_pos n).ne',
    hμ_top.congr (fun n ↦ (abs_of_pos (hμ_pos n)).symm), fun n ↦ ?_, ?_⟩
  · rw [Submodule.coe_smul_of_tower, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (div_pos (hr_pos n) hWn), div_mul_cancel₀ _ hWn.ne']
    exact Real.rpow_le_one_of_one_le_of_nonpos (hμ1 n) (by linarith)
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    let K := (‖(W : EnergySpace P)‖ + ‖systemOperator P W‖) / ‖(W : EnergySpace P)‖
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa only [mul_zero] using (tendsto_inv_atTop_zero.comp hμ_top).const_mul K)
    have hsub : ((μ n : ℂ) * I) • ((c n • W : (systemOperator P).domain) : EnergySpace P) -
        systemOperator P (c n • W) =
        c n • (((μ n : ℂ) * I) • (W : EnergySpace P) - systemOperator P W) := by
      rw [Submodule.coe_smul_of_tower, (systemOperator P).map_smul, smul_sub, smul_comm]
    rw [freqResidual_def, hsub, norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hμ_pos n),
      abs_of_pos (Real.rpow_pos_of_pos (hμ_pos n) ℓ), abs_of_pos (div_pos (hr_pos n) hWn)]
    have hbw : ‖((μ n : ℂ) * I) • (W : EnergySpace P) - systemOperator P W‖ ≤
        μ n * (‖(W : EnergySpace P)‖ + ‖systemOperator P W‖) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (hμ_pos n)]
      nlinarith [hμ1 n, norm_nonneg (systemOperator P W)]
    have h1 : μ n ^ ℓ * μ n ^ (-(ℓ + 2)) * μ n = (μ n)⁻¹ := by
      rw [← Real.rpow_add (hμ_pos n), ← Real.rpow_add_one (hμ_pos n).ne',
        ← Real.rpow_neg_one (μ n)]; congr 1; ring
    calc μ n ^ ℓ * (r n / ‖(W : EnergySpace P)‖ *
            ‖((μ n : ℂ) * I) • (W : EnergySpace P) - systemOperator P W‖)
        = (μ n ^ ℓ * (r n / ‖(W : EnergySpace P)‖)) *
            ‖((μ n : ℂ) * I) • (W : EnergySpace P) - systemOperator P W‖ := by ring
      _ ≤ (μ n ^ ℓ * (r n / ‖(W : EnergySpace P)‖)) *
            (μ n * (‖(W : EnergySpace P)‖ + ‖systemOperator P W‖)) :=
          mul_le_mul_of_nonneg_left hbw (by positivity)
      _ = K * ((fun s ↦ s⁻¹) ∘ μ) n := by
          dsimp only [r, K, Function.comp_apply]
          calc μ n ^ ℓ * (μ n ^ (-(ℓ + 2)) / ‖(W : EnergySpace P)‖) *
                (μ n * (‖(W : EnergySpace P)‖ + ‖systemOperator P W‖))
              = ((‖(W : EnergySpace P)‖ + ‖systemOperator P W‖) / ‖(W : EnergySpace P)‖) *
                  (μ n ^ ℓ * μ n ^ (-(ℓ + 2)) * μ n) := by ring
            _ = _ := by rw [h1]

section SequenceAPI
variable {P : TransmissionCoefficients} {ℓ : ℝ} {μ : ℕ → ℝ} {U : ℕ → (systemOperator P).domain}

private lemma eq_sub_of_sub_eq {G : Type*} [AddCommGroup G] {a b c : G} (h : a - b = c) :
    b = a - c := by rw [← h, sub_sub_cancel]

theorem FreqResolventSeq.abs_freq_pos (h : FreqResolventSeq P ℓ μ U) (n : ℕ) : 0 < |μ n| :=
  abs_pos.mpr (h.freq_ne_zero n)
theorem FreqResolventSeq.rpow_abs_pos (h : FreqResolventSeq P ℓ μ U) (p : ℝ) (n : ℕ) :
    0 < |μ n| ^ p := Real.rpow_pos_of_pos (h.abs_freq_pos n) p
theorem FreqResolventSeq.eventually_one_le_abs (h : FreqResolventSeq P ℓ μ U) :
    ∀ᶠ n in atTop, 1 ≤ |μ n| := h.tendsto_abs_freq.eventually_ge_atTop 1
theorem FreqResolventSeq.tendsto_inv_abs (h : FreqResolventSeq P ℓ μ U) :
    Tendsto (fun n ↦ |μ n|⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp h.tendsto_abs_freq
theorem FreqResolventSeq.tendsto_norm_freqResidual (h : FreqResolventSeq P ℓ μ U) :
    Tendsto (fun n ↦ ‖freqResidual P ℓ μ U n‖) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mp h.tendsto_freqResidual
theorem FreqResolventSeq.tendsto_proj_norm_zero {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℂ X] (h : FreqResolventSeq P ℓ μ U) (proj : EnergySpace P →L[ℂ] X) :
    Tendsto (fun n ↦ ‖proj (freqResidual P ℓ μ U n)‖) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mp
    (by simpa only [Function.comp_def, map_zero] using
      (proj.continuous.tendsto 0).comp h.tendsto_freqResidual)

theorem FreqResolventSeq.resolvent_eq (h : FreqResolventSeq P ℓ μ U) (n : ℕ) :
    ((μ n : ℂ) * I) • (U n : EnergySpace P) - systemOperator P (U n) =
      ((|μ n| ^ (-ℓ) : ℝ) : ℂ) • freqResidual P ℓ μ U n := by
  rw [freqResidual_def, smul_smul, ← Complex.ofReal_mul, ← Real.rpow_add (h.abs_freq_pos n),
    neg_add_cancel, Real.rpow_zero, Complex.ofReal_one, one_smul]

theorem FreqResolventSeq.eq_u (h : FreqResolventSeq P ℓ μ U) (n : ℕ) :
    ((μ n : ℂ) * I) • (U n).1.u - domVH1 (U n) =
      ((|μ n| ^ (-ℓ) : ℝ) : ℂ) • (freqResidual P ℓ μ U n).u := by
  simpa only [EnergySpace.sub_u, EnergySpace.smul_u, systemOperator_u] using
    congrArg EnergySpace.u (h.resolvent_eq n)
theorem FreqResolventSeq.eq_v (h : FreqResolventSeq P ℓ μ U) (n : ℕ) :
    ((μ n : ℂ) * I) • (U n).1.v - (P.a₁ : ℂ) • deriv2H2 (domUH2 (U n)) +
        c₁MulL P (valueIntervalL 0 P.L₀ (U n).1.y.1) =
      ((|μ n| ^ (-ℓ) : ℝ) : ℂ) • (freqResidual P ℓ μ U n).v := by
  have hv := congrArg EnergySpace.v (h.resolvent_eq n)
  simp only [EnergySpace.sub_v, EnergySpace.smul_v, systemOperator_v] at hv; rw [← hv]; abel
theorem FreqResolventSeq.eq_y (h : FreqResolventSeq P ℓ μ U) (n : ℕ) :
    ((μ n : ℂ) * I) • (U n).1.y - domZH1 (U n) =
      ((|μ n| ^ (-ℓ) : ℝ) : ℂ) • (freqResidual P ℓ μ U n).y := by
  simpa only [EnergySpace.sub_y, EnergySpace.smul_y, systemOperator_y] using
    congrArg EnergySpace.y (h.resolvent_eq n)
theorem FreqResolventSeq.eq_z (h : FreqResolventSeq P ℓ μ U) (n : ℕ) :
    ((μ n : ℂ) * I) • (U n).1.z - deriv2H2 (domYH2 (U n)) +
        c₁MulL P (valueIntervalL 0 P.L₀ (U n).1.u.1) =
      ((|μ n| ^ (-ℓ) : ℝ) : ℂ) • (freqResidual P ℓ μ U n).z := by
  have hz := congrArg EnergySpace.z (h.resolvent_eq n)
  simp only [EnergySpace.sub_z, EnergySpace.smul_z, systemOperator_z] at hz; rw [← hz]; abel
theorem FreqResolventSeq.eq_φ (h : FreqResolventSeq P ℓ μ U) (n : ℕ) :
    ((μ n : ℂ) * I) • (U n).1.φ - domEtaH1 (U n) =
      ((|μ n| ^ (-ℓ) : ℝ) : ℂ) • (freqResidual P ℓ μ U n).φ := by
  simpa only [EnergySpace.sub_φ, EnergySpace.smul_φ, systemOperator_φ] using
    congrArg EnergySpace.φ (h.resolvent_eq n)
theorem FreqResolventSeq.eq_η (h : FreqResolventSeq P ℓ μ U) (n : ℕ) :
    ((μ n : ℂ) * I) • (U n).1.η - (P.a₂ : ℂ) • deriv2H2 (domPhiH2 (U n)) +
        c₂MulL P (U n).1.ξ + d₂MulL P (U n).1.η =
      ((|μ n| ^ (-ℓ) : ℝ) : ℂ) • (freqResidual P ℓ μ U n).η := by
  have hη := congrArg EnergySpace.η (h.resolvent_eq n)
  simp only [EnergySpace.sub_η, EnergySpace.smul_η, systemOperator_η] at hη; rw [← hη]; abel
theorem FreqResolventSeq.eq_ψ (h : FreqResolventSeq P ℓ μ U) (n : ℕ) :
    ((μ n : ℂ) * I) • (U n).1.ψ - domXiH1 (U n) =
      ((|μ n| ^ (-ℓ) : ℝ) : ℂ) • (freqResidual P ℓ μ U n).ψ := by
  simpa only [EnergySpace.sub_ψ, EnergySpace.smul_ψ, systemOperator_ψ] using
    congrArg EnergySpace.ψ (h.resolvent_eq n)
theorem FreqResolventSeq.eq_ξ (h : FreqResolventSeq P ℓ μ U) (n : ℕ) :
    ((μ n : ℂ) * I) • (U n).1.ξ - deriv2H2 (domPsiH2 (U n)) - c₂MulL P (U n).1.η =
      ((|μ n| ^ (-ℓ) : ℝ) : ℂ) • (freqResidual P ℓ μ U n).ξ := by
  have hξ := congrArg EnergySpace.ξ (h.resolvent_eq n)
  simp only [EnergySpace.sub_ξ, EnergySpace.smul_ξ, systemOperator_ξ] at hξ; rw [← hξ]; abel

theorem FreqResolventSeq.deriv_eq_φ (h : FreqResolventSeq P ℓ μ U) (n : ℕ) :
    derivIntervalL P.L₀ P.L (domEtaH1 (U n)).1 =
      ((μ n : ℂ) * I) • derivIntervalL P.L₀ P.L (U n).1.φ.1 -
        ((|μ n| ^ (-ℓ) : ℝ) : ℂ) • derivIntervalL P.L₀ P.L (freqResidual P ℓ μ U n).φ.1 := by
  have hd := congrArg (fun w : ↥(h1RightSubmodule P.L₀_lt_L) ↦ derivIntervalL P.L₀ P.L w.1)
    (h.eq_φ n)
  simp only [Submodule.coe_sub, Submodule.coe_smul_of_tower, map_sub, map_smul] at hd
  exact eq_sub_of_sub_eq hd

theorem FreqResolventSeq.deriv_eq_ψ (h : FreqResolventSeq P ℓ μ U) (n : ℕ) :
    derivIntervalL P.L₀ P.L (domXiH1 (U n)).1 =
      ((μ n : ℂ) * I) • derivIntervalL P.L₀ P.L (U n).1.ψ.1 -
        ((|μ n| ^ (-ℓ) : ℝ) : ℂ) • derivIntervalL P.L₀ P.L (freqResidual P ℓ μ U n).ψ.1 := by
  have hd := congrArg (fun w : ↥(h1RightSubmodule P.L₀_lt_L) ↦ derivIntervalL P.L₀ P.L w.1)
    (h.eq_ψ n)
  simp only [Submodule.coe_sub, Submodule.coe_smul_of_tower, map_sub, map_smul] at hd
  exact eq_sub_of_sub_eq hd

private lemma proj_norm_le_one {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℂ X]
    (proj : EnergySpace P →L[ℂ] X) {W : EnergySpace P} (hW : ‖W‖ ≤ 1) : ‖proj W‖ ≤ ‖proj‖ :=
  (proj.le_opNorm W).trans (mul_le_of_le_one_right (norm_nonneg proj) hW)

/-- Uniform `L²` bound on all eight spatial-derivative and velocity coordinates along `U_n`. -/
theorem FreqResolventSeq.norm_coord_bounded (h : FreqResolventSeq P ℓ μ U) :
    ∃ M > 0, ∀ n,
      ‖derivIntervalL 0 P.L₀ (U n).1.u.1‖ ≤ M ∧ ‖(U n).1.v‖ ≤ M ∧
      ‖derivIntervalL 0 P.L₀ (U n).1.y.1‖ ≤ M ∧ ‖(U n).1.z‖ ≤ M ∧
      ‖derivIntervalL P.L₀ P.L (U n).1.φ.1‖ ≤ M ∧ ‖(U n).1.η‖ ≤ M ∧
      ‖derivIntervalL P.L₀ P.L (U n).1.ψ.1‖ ≤ M ∧ ‖(U n).1.ξ‖ ≤ M := by
  let M := 1 + ‖uProjL P‖ + ‖vProjL P‖ + ‖yProjL P‖ + ‖zProjL P‖ +
    ‖φProjL P‖ + ‖ηProjL P‖ + ‖ψProjL P‖ + ‖ξProjL P‖
  refine ⟨M, by positivity, fun n ↦ ?_⟩; have hU1 := h.norm_le_one n
  have b1 := (norm_derivIntervalL_le 0 P.L₀ (U n).1.u.1).trans
    (by simpa using proj_norm_le_one (uProjL P) hU1)
  have b2 : ‖(U n).1.v‖ ≤ ‖vProjL P‖ := by simpa using proj_norm_le_one (vProjL P) hU1
  have b3 := (norm_derivIntervalL_le 0 P.L₀ (U n).1.y.1).trans
    (by simpa using proj_norm_le_one (yProjL P) hU1)
  have b4 : ‖(U n).1.z‖ ≤ ‖zProjL P‖ := by simpa using proj_norm_le_one (zProjL P) hU1
  have b5 := (norm_derivIntervalL_le P.L₀ P.L (U n).1.φ.1).trans
    (by simpa using proj_norm_le_one (φProjL P) hU1)
  have b6 : ‖(U n).1.η‖ ≤ ‖ηProjL P‖ := by simpa using proj_norm_le_one (ηProjL P) hU1
  have b7 := (norm_derivIntervalL_le P.L₀ P.L (U n).1.ψ.1).trans
    (by simpa using proj_norm_le_one (ψProjL P) hU1)
  have b8 : ‖(U n).1.ξ‖ ≤ ‖ξProjL P‖ := by simpa using proj_norm_le_one (ξProjL P) hU1
  have n1 := norm_nonneg (uProjL P); have n2 := norm_nonneg (vProjL P)
  have n3 := norm_nonneg (yProjL P); have n4 := norm_nonneg (zProjL P)
  have n5 := norm_nonneg (φProjL P); have n6 := norm_nonneg (ηProjL P)
  have n7 := norm_nonneg (ψProjL P); have n8 := norm_nonneg (ξProjL P)
  exact ⟨by dsimp [M]; linarith, by dsimp [M]; linarith, by dsimp [M]; linarith,
    by dsimp [M]; linarith, by dsimp [M]; linarith, by dsimp [M]; linarith,
    by dsimp [M]; linarith, by dsimp [M]; linarith⟩

private lemma freq_disp_l2_isBigO {a b : ℝ} {S : Submodule ℂ (H1Interval a b)}
    (h : FreqResolventSeq P ℓ μ U) (uSeq : ℕ → ↥S) (vSeq : ℕ → L2Interval a b)
    (proj : EnergySpace P →L[ℂ] ↥S) {M : ℝ} (hM : ∀ n, ‖vSeq n‖ ≤ M)
    (heq : ∀ n, ((μ n : ℂ) * I) • valueIntervalL a b (uSeq n).1 - vSeq n =
      ((|μ n| ^ (-ℓ) : ℝ) : ℂ) • valueIntervalL a b (proj (freqResidual P ℓ μ U n)).1) :
    (fun n ↦ ‖(μ n : ℂ) • valueIntervalL a b (uSeq n).1‖) =O[atTop] (fun _ ↦ (1 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound (1 + M) ?_
  filter_upwards [h.eventually_one_le_abs,
    (h.tendsto_proj_norm_zero proj).eventually (gt_mem_nhds zero_lt_one)] with n h1 hFn
  have hrpow := Real.rpow_le_one_of_one_le_of_nonpos h1 (neg_nonpos.mpr h.nonneg_ord)
  have hn2 : ‖((|μ n| ^ (-ℓ) : ℝ) : ℂ) •
      valueIntervalL a b (proj (freqResidual P ℓ μ U n)).1‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (h.rpow_abs_pos (-ℓ) n)]
    exact (mul_le_mul hrpow (norm_valueIntervalL_le a b _) (norm_nonneg _) zero_le_one).trans
      (by simpa using hFn.le)
  have hn1 : ‖(μ n : ℂ) • valueIntervalL a b (uSeq n).1‖ =
      ‖((μ n : ℂ) * I) • valueIntervalL a b (uSeq n).1‖ := by
    rw [norm_smul, norm_smul, norm_mul, norm_I, mul_one]
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_one, mul_one, hn1,
    sub_eq_iff_eq_add.mp (heq n)]
  exact (norm_add_le _ _).trans (add_le_add hn2 (hM n))

theorem FreqResolventSeq.freq_u_l2_isBigO (h : FreqResolventSeq P ℓ μ U) :
    (fun n ↦ ‖(μ n : ℂ) • valueIntervalL 0 P.L₀ (U n).1.u.1‖) =O[atTop] (fun _ ↦ (1 : ℝ)) := by
  obtain ⟨M, _, hM⟩ := h.norm_coord_bounded
  refine freq_disp_l2_isBigO h (fun n ↦ (U n).1.u) (fun n ↦ (U n).1.v) (uProjL P)
    (fun n ↦ (hM n).2.1) fun n ↦ ?_
  simpa only [Submodule.coe_sub, Submodule.coe_smul_of_tower, map_sub, map_smul, value_domVH1,
    uProjL_apply] using congrArg (fun w : ↥(h1LeftSubmodule P.L₀_pos) ↦ valueIntervalL 0 P.L₀ w.1)
      (h.eq_u n)

theorem FreqResolventSeq.freq_y_l2_isBigO (h : FreqResolventSeq P ℓ μ U) :
    (fun n ↦ ‖(μ n : ℂ) • valueIntervalL 0 P.L₀ (U n).1.y.1‖) =O[atTop] (fun _ ↦ (1 : ℝ)) := by
  obtain ⟨M, _, hM⟩ := h.norm_coord_bounded
  refine freq_disp_l2_isBigO h (fun n ↦ (U n).1.y) (fun n ↦ (U n).1.z) (yProjL P)
    (fun n ↦ (hM n).2.2.2.1) fun n ↦ ?_
  simpa only [Submodule.coe_sub, Submodule.coe_smul_of_tower, map_sub, map_smul, value_domZH1,
    yProjL_apply] using congrArg (fun w : ↥(h1LeftSubmodule P.L₀_pos) ↦ valueIntervalL 0 P.L₀ w.1)
      (h.eq_y n)

theorem FreqResolventSeq.freq_φ_l2_isBigO (h : FreqResolventSeq P ℓ μ U) :
    (fun n ↦ ‖(μ n : ℂ) • valueIntervalL P.L₀ P.L (U n).1.φ.1‖) =O[atTop] (fun _ ↦ (1 : ℝ)) := by
  obtain ⟨M, _, hM⟩ := h.norm_coord_bounded
  refine freq_disp_l2_isBigO h (fun n ↦ (U n).1.φ) (fun n ↦ (U n).1.η) (φProjL P)
    (fun n ↦ (hM n).2.2.2.2.2.1) fun n ↦ ?_
  simpa only [Submodule.coe_sub, Submodule.coe_smul_of_tower, map_sub, map_smul, value_domEtaH1,
    φProjL_apply] using congrArg
      (fun w : ↥(h1RightSubmodule P.L₀_lt_L) ↦ valueIntervalL P.L₀ P.L w.1) (h.eq_φ n)

theorem FreqResolventSeq.freq_ψ_l2_isBigO (h : FreqResolventSeq P ℓ μ U) :
    (fun n ↦ ‖(μ n : ℂ) • valueIntervalL P.L₀ P.L (U n).1.ψ.1‖) =O[atTop] (fun _ ↦ (1 : ℝ)) := by
  obtain ⟨M, _, hM⟩ := h.norm_coord_bounded
  refine freq_disp_l2_isBigO h (fun n ↦ (U n).1.ψ) (fun n ↦ (U n).1.ξ) (ψProjL P)
    (fun n ↦ (hM n).2.2.2.2.2.2.2) fun n ↦ ?_
  simpa only [Submodule.coe_sub, Submodule.coe_smul_of_tower, map_sub, map_smul, value_domXiH1,
    ψProjL_apply] using congrArg
      (fun w : ↥(h1RightSubmodule P.L₀_lt_L) ↦ valueIntervalL P.L₀ P.L w.1) (h.eq_ψ n)

theorem FreqResolventSeq.isLittleO_rpow_iff {E : Type*} [NormedAddCommGroup E]
    (h : FreqResolventSeq P ℓ μ U) {f : ℕ → E} (p : ℝ) :
    (f =o[atTop] fun n ↦ |μ n| ^ p) ↔ Tendsto (fun n ↦ |μ n| ^ (-p) * ‖f n‖) atTop (𝓝 0) := by
  rw [← isLittleO_norm_left, Asymptotics.isLittleO_iff_tendsto'
    (Eventually.of_forall fun n hn ↦ absurd hn (h.rpow_abs_pos p n).ne')]
  exact tendsto_congr fun n ↦ by rw [div_eq_inv_mul, ← Real.rpow_neg (abs_nonneg _)]

theorem FreqResolventSeq.isLittleO_rpow_of_le {E : Type*} [NormedAddCommGroup E]
    (h : FreqResolventSeq P ℓ μ U) {f : ℕ → E} {g : ℕ → ℝ} {p : ℝ}
    (hle : ∀ᶠ n in atTop, ‖f n‖ ≤ g n) (hg : g =o[atTop] fun n ↦ |μ n| ^ p) :
    f =o[atTop] fun n ↦ |μ n| ^ p := by
  rw [h.isLittleO_rpow_iff] at hg ⊢
  refine squeeze_zero' (Eventually.of_forall fun n ↦ by positivity) ?_ hg
  filter_upwards [hle] with n hn
  exact mul_le_mul_of_nonneg_left (hn.trans (le_abs_self _)) (h.rpow_abs_pos (-p) n).le

theorem FreqResolventSeq.isLittleO_rpow_mono {E : Type*} [NormedAddCommGroup E]
    (h : FreqResolventSeq P ℓ μ U) {f : ℕ → E} {p q : ℝ} (hpq : p ≤ q)
    (hf : f =o[atTop] fun n ↦ |μ n| ^ p) : f =o[atTop] fun n ↦ |μ n| ^ q := by
  rw [h.isLittleO_rpow_iff] at hf ⊢
  refine squeeze_zero' (Eventually.of_forall fun n ↦ by positivity) ?_ hf
  filter_upwards [h.eventually_one_le_abs] with n h1
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le h1 (neg_le_neg hpq)) (norm_nonneg _)

theorem FreqResolventSeq.tendsto_zero_of_isLittleO_rpow_nonpos {E : Type*} [NormedAddCommGroup E]
    (h : FreqResolventSeq P ℓ μ U) {f : ℕ → E} {p : ℝ} (hp : p ≤ 0)
    (hf : f =o[atTop] fun n ↦ |μ n| ^ p) : Tendsto f atTop (𝓝 0) := by
  have h0 := h.isLittleO_rpow_mono hp hf
  rw [h.isLittleO_rpow_iff] at h0; simpa [tendsto_zero_iff_norm_tendsto_zero] using h0

theorem FreqResolventSeq.isLittleO_sqrt_rpow (h : FreqResolventSeq P ℓ μ U) {a : ℕ → ℝ} {p : ℝ}
    (ha : ∀ n, 0 ≤ a n) (ho : a =o[atTop] fun n ↦ |μ n| ^ p) :
    (fun n ↦ Real.sqrt (a n)) =o[atTop] fun n ↦ |μ n| ^ (p / 2) := by
  rw [h.isLittleO_rpow_iff] at ho ⊢
  have hcont : Tendsto (fun n ↦ Real.sqrt (|μ n| ^ (-p) * ‖a n‖)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp ho
  refine hcont.congr fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (ha n), Real.sqrt_mul (h.rpow_abs_pos (-p) n).le,
    Real.sqrt_eq_rpow, ← Real.rpow_mul (abs_nonneg _), Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]; ring_nf

end SequenceAPI

section SubintervalSesquilinearHelpers

private lemma norm_le_sqrt_of_sq_le {x C : ℝ} (hx : 0 ≤ x) (hC : x ^ 2 ≤ C) :
    x ≤ Real.sqrt C := by rw [← Real.sqrt_sq hx]; exact Real.sqrt_le_sqrt hC

theorem intervalIntegrable_norm_sq_sub {a b x y : ℝ} (hab : a < b) (hx : x ∈ Icc a b)
    (hy : y ∈ Icc a b) (f : L2Interval a b) :
    IntervalIntegrable (fun s ↦ ‖f s‖ ^ 2) volume x y :=
  ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2
    (Lp.memLp f).norm.integrable_sq).mono_set (uIcc_of_le hab.le ▸ uIcc_subset_Icc hx hy)

theorem intervalIntegral_norm_sq_mono {a b c₁ d₁ c₂ d₂ : ℝ} (hab : a < b)
    (hc₂ : a ≤ c₂) (hc₁ : c₂ ≤ c₁) (hcd : c₁ ≤ d₁) (hd₁ : d₁ ≤ d₂) (hd₂ : d₂ ≤ b)
    (f : L2Interval a b) : ∫ s in c₁..d₁, ‖f s‖ ^ 2 ≤ ∫ s in c₂..d₂, ‖f s‖ ^ 2 := by
  have hi := fun x y (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) ↦
    intervalIntegrable_norm_sq_sub hab hx hy f
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hi c₂ c₁ ⟨hc₂, by linarith⟩ ⟨by linarith, by linarith⟩)
    (hi c₁ d₁ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hi c₂ d₁ ⟨hc₂, by linarith⟩ ⟨by linarith, by linarith⟩)
    (hi d₁ d₂ ⟨by linarith, by linarith⟩ ⟨by linarith, hd₂⟩)
  have hn1 : 0 ≤ ∫ s in c₂..c₁, ‖f s‖ ^ 2 :=
    intervalIntegral.integral_nonneg hc₁ fun _ _ ↦ sq_nonneg _
  have hn2 : 0 ≤ ∫ s in d₁..d₂, ‖f s‖ ^ 2 :=
    intervalIntegral.integral_nonneg hd₁ fun _ _ ↦ sq_nonneg _
  linarith

theorem intervalIntegral_norm_sq_le_norm_sq {a b c d : ℝ} (hab : a < b) (hcd : c ≤ d)
    (hc : a ≤ c) (hd : d ≤ b) (f : L2Interval a b) : ∫ s in c..d, ‖f s‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  rw [norm_l2Interval_sq_eq_intervalIntegral hab.le]
  exact intervalIntegral_norm_sq_mono hab le_rfl hc hcd hd le_rfl f

theorem intervalIntegrable_norm_mul_sub {a b c d : ℝ} (hab : a < b) (hc : c ∈ Icc a b)
    (hd : d ∈ Icc a b) (f g : L2Interval a b) :
    IntervalIntegrable (fun s ↦ ‖f s‖ * ‖g s‖) volume c d :=
  ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2
    ((Lp.memLp f).norm.integrable_mul (Lp.memLp g).norm)).mono_set
    (uIcc_of_le hab.le ▸ uIcc_subset_Icc hc hd)

theorem intervalIntegrable_mul_conj_sub {a b c d : ℝ} (hab : a < b) (hc : c ∈ Icc a b)
    (hd : d ∈ Icc a b) (f g : L2Interval a b) :
    IntervalIntegrable (fun s ↦ f s * starRingEnd ℂ (g s)) volume c d :=
  ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2
    ((Lp.memLp f).integrable_mul
      (Complex.conjCLE.toContinuousLinearMap.comp_memLp' (Lp.memLp g)))).mono_set
    (uIcc_of_le hab.le ▸ uIcc_subset_Icc hc hd)

theorem intervalIntegral_mono_ae_sub {a b c d : ℝ} (hcd : c ≤ d) (hsub : Ioo c d ⊆ Ioo a b)
    {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume c d) (hg : IntervalIntegrable g volume c d)
    (h : ∀ᵐ s ∂volume.restrict (Ioo a b), f s ≤ g s) : ∫ s in c..d, f s ≤ ∫ s in c..d, g s := by
  refine intervalIntegral.integral_mono_ae_restrict hcd hf hg ?_
  filter_upwards [ae_mono Measure.restrict_le_self ((ae_restrict_iff' measurableSet_Ioo).mp h),
    ae_restrict_mem measurableSet_Icc, ae_mono Measure.restrict_le_self (volume.ae_ne c),
    ae_mono Measure.restrict_le_self (volume.ae_ne d)] with s hs hxI hnec hned
  exact hs (hsub ⟨lt_of_le_of_ne hxI.1 hnec.symm, lt_of_le_of_ne hxI.2 hned⟩)

theorem intervalIntegral_congr_ae_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c d : ℝ} (hcd : c ≤ d) (hsub : Ioo c d ⊆ Ioo a b) {f g : ℝ → E}
    (h : ∀ᵐ s ∂volume.restrict (Ioo a b), f s = g s) : ∫ s in c..d, f s = ∫ s in c..d, g s := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp h, volume.ae_ne d] with s hs hned hsI
  rw [uIoc_of_le hcd] at hsI; exact hs (hsub ⟨hsI.1, lt_of_le_of_ne hsI.2 hned⟩)

theorem intervalIntegral_norm_mul_le {a b c d : ℝ} (hab : a < b) (hcd : c ≤ d)
    (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) (f g : L2Interval a b) :
    ∫ s in c..d, ‖f s‖ * ‖g s‖ ≤
      Real.sqrt (∫ s in c..d, ‖f s‖ ^ 2) * Real.sqrt (∫ s in c..d, ‖g s‖ ^ 2) := by
  set A := ∫ s in c..d, ‖f s‖ ^ 2; set B := ∫ s in c..d, ‖g s‖ ^ 2
  set J := ∫ s in c..d, ‖f s‖ * ‖g s‖
  have hA0 : 0 ≤ A := intervalIntegral.integral_nonneg hcd fun _ _ ↦ sq_nonneg _
  have hJ0 : 0 ≤ J := intervalIntegral.integral_nonneg hcd fun _ _ ↦ by positivity
  have hiA := intervalIntegrable_norm_sq_sub hab hc hd f
  have hiB := intervalIntegrable_norm_sq_sub hab hc hd g
  have hiJ := intervalIntegrable_norm_mul_sub hab hc hd f g
  have hquad : ∀ t : ℝ, 2 * t * J ≤ t ^ 2 * A + B := fun t ↦ by
    have h1 := intervalIntegral.integral_mono_on hcd (hiJ.const_mul (2 * t))
      ((hiA.const_mul (t ^ 2)).add hiB) fun s _ ↦ by nlinarith [sq_nonneg (t * ‖f s‖ - ‖g s‖)]
    rwa [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hiA.const_mul _) hiB,
      intervalIntegral.integral_const_mul] at h1
  rcases eq_or_lt_of_le hA0 with hAeq | hApos
  · rw [← hAeq, Real.sqrt_zero, zero_mul]; by_contra! hJpos
    have hq := hquad ((B + 1) / (2 * J)); have hne : J ≠ 0 := hJpos.ne'
    rw [← hAeq, mul_zero, zero_add] at hq
    have heq : 2 * ((B + 1) / (2 * J)) * J = B + 1 := by field_simp
    linarith
  · have hq' := mul_le_mul_of_nonneg_right (hquad (J / A)) hA0; have hne : A ≠ 0 := hApos.ne'
    have h1 : 2 * (J / A) * J * A = 2 * J ^ 2 := by field_simp
    have h2 : ((J / A) ^ 2 * A + B) * A = J ^ 2 + A * B := by field_simp
    rw [← Real.sqrt_mul hA0]; exact norm_le_sqrt_of_sq_le hJ0 (by linarith)

theorem intervalIntegrable_weight_mul_conj {a b c d : ℝ} (hab : a < b) (hcd : c ≤ d)
    (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) {w : ℝ → ℝ} (hw : Measurable w) {M : ℝ}
    (hM : ∀ s ∈ Ioo c d, |w s| ≤ M) (f g : L2Interval a b) :
    IntervalIntegrable (fun s ↦ (w s : ℂ) * (f s * starRingEnd ℂ (g s))) volume c d := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hcd]
  exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hcd).mp
    (intervalIntegrable_mul_conj_sub hab hc hd f g)).bdd_mul
    (Complex.continuous_ofReal.measurable.comp hw).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by simpa [Complex.norm_real] using hM s hs)

/-- Weighted `L²(a, b)` sesquilinear pairing `∫_c^d w(s) f(s) conj(g(s)) ds` on `[c, d]`. -/
def subintervalPair {a b : ℝ} (c d : ℝ) (w : ℝ → ℝ) (f g : L2Interval a b) : ℂ :=
  ∫ s in c..d, (w s : ℂ) * (f s * starRingEnd ℂ (g s))

theorem subintervalPair_def {a b : ℝ} (c d : ℝ) (w : ℝ → ℝ) (f g : L2Interval a b) :
    subintervalPair c d w f g = ∫ s in c..d, (w s : ℂ) * (f s * starRingEnd ℂ (g s)) := by rfl

theorem subintervalPair_conj {a b c d : ℝ} (hab : a < b) (hcd : c ≤ d) (hc : c ∈ Icc a b)
    (hd : d ∈ Icc a b) {w : ℝ → ℝ} (hw : Measurable w) {M : ℝ} (hM : ∀ s ∈ Ioo c d, |w s| ≤ M)
    (f g : L2Interval a b) :
    subintervalPair c d w g f = starRingEnd ℂ (subintervalPair c d w f g) :=
  (intervalIntegral.integral_congr fun s _ ↦ by simp [mul_comm (g s)]).trans
    (Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
      (intervalIntegrable_weight_mul_conj hab hcd hc hd hw hM f g))

theorem subintervalPair_add_left {a b c d : ℝ} (hab : a < b) (hcd : c ≤ d) (hc : c ∈ Icc a b)
    (hd : d ∈ Icc a b) {w : ℝ → ℝ} (hw : Measurable w) {M : ℝ} (hM : ∀ s ∈ Ioo c d, |w s| ≤ M)
    (f₁ f₂ g : L2Interval a b) :
    subintervalPair c d w (f₁ + f₂) g =
      subintervalPair c d w f₁ g + subintervalPair c d w f₂ g := by
  unfold subintervalPair
  rw [← intervalIntegral.integral_add (intervalIntegrable_weight_mul_conj hab hcd hc hd hw hM f₁ g)
    (intervalIntegrable_weight_mul_conj hab hcd hc hd hw hM f₂ g)]
  exact intervalIntegral_congr_ae_sub hcd (Ioo_subset_Ioo hc.1 hd.2)
    ((Lp.coeFn_add f₁ f₂).mono fun s hs ↦ by rw [hs, Pi.add_apply]; ring)

theorem subintervalPair_smul_left {a b c d : ℝ} (_hab : a < b) (hcd : c ≤ d) (hc : c ∈ Icc a b)
    (hd : d ∈ Icc a b) {w : ℝ → ℝ} (r : ℂ) (f g : L2Interval a b) :
    subintervalPair c d w (r • f) g = r * subintervalPair c d w f g := by
  unfold subintervalPair; rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral_congr_ae_sub hcd (Ioo_subset_Ioo hc.1 hd.2)
    ((Lp.coeFn_smul r f).mono fun s hs ↦ by rw [hs, Pi.smul_apply, smul_eq_mul]; ring)

theorem subintervalPair_sub_left {a b c d : ℝ} (hab : a < b) (hcd : c ≤ d) (hc : c ∈ Icc a b)
    (hd : d ∈ Icc a b) {w : ℝ → ℝ} (hw : Measurable w) {M : ℝ} (hM : ∀ s ∈ Ioo c d, |w s| ≤ M)
    (f₁ f₂ g : L2Interval a b) :
    subintervalPair c d w (f₁ - f₂) g =
      subintervalPair c d w f₁ g - subintervalPair c d w f₂ g := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ f₂, subintervalPair_add_left hab hcd hc hd hw hM,
    subintervalPair_smul_left hab hcd hc hd]; ring

theorem subintervalPair_smul_right {a b c d : ℝ} (hab : a < b) (hcd : c ≤ d) (hc : c ∈ Icc a b)
    (hd : d ∈ Icc a b) {w : ℝ → ℝ} (hw : Measurable w) {M : ℝ} (hM : ∀ s ∈ Ioo c d, |w s| ≤ M)
    (r : ℂ) (f g : L2Interval a b) :
    subintervalPair c d w f (r • g) = starRingEnd ℂ r * subintervalPair c d w f g := by
  rw [subintervalPair_conj hab hcd hc hd hw hM (r • g) f, subintervalPair_smul_left hab hcd hc hd,
    map_mul, ← subintervalPair_conj hab hcd hc hd hw hM g f]

theorem subintervalPair_re_self {a b c d : ℝ} (hab : a < b) (hcd : c ≤ d) (hc : c ∈ Icc a b)
    (hd : d ∈ Icc a b) {w : ℝ → ℝ} (hw : Measurable w) {M : ℝ} (hM : ∀ s ∈ Ioo c d, |w s| ≤ M)
    (f : L2Interval a b) : (subintervalPair c d w f f).re = ∫ s in c..d, w s * ‖f s‖ ^ 2 :=
  (Complex.reCLM.intervalIntegral_comp_comm
    (intervalIntegrable_weight_mul_conj hab hcd hc hd hw hM f f)).symm.trans
    (intervalIntegral.integral_congr fun s _ ↦ by
      dsimp only [Function.comp_apply, Complex.reCLM_apply]
      rw [Complex.re_ofReal_mul, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq])

theorem norm_subintervalPair_le_integral {a b c d : ℝ} (hab : a < b) (hcd : c ≤ d)
    (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) {w : ℝ → ℝ} (hw : Measurable w) {M : ℝ}
    (hM : ∀ s ∈ Ioo c d, |w s| ≤ M) (f g : L2Interval a b) :
    ‖subintervalPair c d w f g‖ ≤ M * ∫ s in c..d, ‖f s‖ * ‖g s‖ := by
  refine (intervalIntegral.norm_integral_le_integral_norm hcd).trans ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_ae_restrict hcd
    (intervalIntegrable_weight_mul_conj hab hcd hc hd hw hM f g).norm
    ((intervalIntegrable_norm_mul_sub hab hc hd f g).const_mul M) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_mono Measure.restrict_le_self (volume.ae_ne c),
    ae_mono Measure.restrict_le_self (volume.ae_ne d)] with s hs hnec hned
  rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right
    (hM s ⟨lt_of_le_of_ne hs.1 hnec.symm, lt_of_le_of_ne hs.2 hned⟩) (by positivity)

theorem norm_subintervalPair_le {a b c d : ℝ} (hab : a < b) (hcd : c ≤ d) (hc : c ∈ Icc a b)
    (hd : d ∈ Icc a b) {w : ℝ → ℝ} (hw : Measurable w) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ s ∈ Ioo c d, |w s| ≤ M) (f g : L2Interval a b) :
    ‖subintervalPair c d w f g‖ ≤
      M * Real.sqrt (∫ s in c..d, ‖f s‖ ^ 2) * Real.sqrt (∫ s in c..d, ‖g s‖ ^ 2) :=
  (norm_subintervalPair_le_integral hab hcd hc hd hw hM f g).trans <| by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (intervalIntegral_norm_mul_le hab hcd hc hd f g) hM0

theorem norm_subintervalPair_le_norm_left {a b c d : ℝ} (hab : a < b) (hcd : c ≤ d)
    (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) {w : ℝ → ℝ} (hw : Measurable w) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ s ∈ Ioo c d, |w s| ≤ M) (f g : L2Interval a b) :
    ‖subintervalPair c d w f g‖ ≤ M * ‖f‖ * Real.sqrt (∫ s in c..d, ‖g s‖ ^ 2) := by
  have hfl : Real.sqrt (∫ s in c..d, ‖f s‖ ^ 2) ≤ ‖f‖ :=
    (Real.sqrt_le_sqrt (intervalIntegral_norm_sq_le_norm_sq hab hcd hc.1 hd.2 f)).trans
      (Real.sqrt_sq (norm_nonneg f)).le
  exact (norm_subintervalPair_le hab hcd hc hd hw hM0 hM f g).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfl hM0) (Real.sqrt_nonneg _))

theorem norm_subintervalPair_le_norms {a b c d : ℝ} (hab : a < b) (hcd : c ≤ d)
    (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) {w : ℝ → ℝ} (hw : Measurable w) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ s ∈ Ioo c d, |w s| ≤ M) (f g : L2Interval a b) :
    ‖subintervalPair c d w f g‖ ≤ M * ‖f‖ * ‖g‖ := by
  have hgl : Real.sqrt (∫ s in c..d, ‖g s‖ ^ 2) ≤ ‖g‖ :=
    (Real.sqrt_le_sqrt (intervalIntegral_norm_sq_le_norm_sq hab hcd hc.1 hd.2 g)).trans
      (Real.sqrt_sq (norm_nonneg g)).le
  exact (norm_subintervalPair_le_norm_left hab hcd hc hd hw hM0 hM f g).trans
    (mul_le_mul_of_nonneg_left hgl (mul_nonneg hM0 (norm_nonneg f)))

theorem ibp_zero_boundary_subintervalPair {a b : ℝ} (hab : a < b) (u v : H1Interval a b)
    {c d : ℝ} (hcd : c ≤ d) (hc : c ∈ Icc a b) (hd : d ∈ Icc a b)
    {θ θ' : ℝ → ℝ} (hθ : ∀ s ∈ Icc c d, HasDerivAt θ (θ' s) s) (hθ' : ContinuousOn θ' (Icc c d))
    (hθc : θ c = 0) (hθd : θ d = 0) :
    subintervalPair c d θ (valueIntervalL a b u) (derivIntervalL a b v) =
      -subintervalPair c d θ (derivIntervalL a b u) (valueIntervalL a b v) -
        subintervalPair c d θ' (valueIntervalL a b u) (valueIntervalL a b v) := by
  have hsub : Ioo c d ⊆ Ioo a b := Ioo_subset_Ioo hc.1 hd.2
  have hibp := integral_mul_derivIntervalL_conj_ibp hab u v hcd hc hd hθ hθ'
  rw [hθc, hθd] at hibp; simp only [Complex.ofReal_zero, zero_mul, sub_zero] at hibp
  have e1 : subintervalPair c d θ (derivIntervalL a b u) (valueIntervalL a b v) =
      ∫ s in c..d, (θ s : ℂ) * (derivIntervalL a b u s * starRingEnd ℂ (repFun hab v s)) :=
    intervalIntegral_congr_ae_sub hcd hsub ((value_ae_eq_repFun hab v).mono fun _ hs ↦ by rw [hs])
  have e2 : subintervalPair c d θ (valueIntervalL a b u) (derivIntervalL a b v) =
      ∫ s in c..d, (θ s : ℂ) * (repFun hab u s * starRingEnd ℂ (derivIntervalL a b v s)) :=
    intervalIntegral_congr_ae_sub hcd hsub ((value_ae_eq_repFun hab u).mono fun _ hs ↦ by rw [hs])
  have e3 : subintervalPair c d θ' (valueIntervalL a b u) (valueIntervalL a b v) =
      ∫ s in c..d, (θ' s : ℂ) * (repFun hab u s * starRingEnd ℂ (repFun hab v s)) :=
    intervalIntegral_congr_ae_sub hcd hsub
      ((value_ae_eq_repFun hab u).and (value_ae_eq_repFun hab v) |>.mono fun _ ⟨hu, hv⟩ ↦ by
        rw [hu, hv])
  rw [e1, e2, e3]; linear_combination hibp

theorem bump_plateau_norm_sq_le {a b a₁ a₂ b₁ b₂ : ℝ} (hab : a < b)
    (ha : a₁ < a₂) (hm : a₂ ≤ b₁) (hb : b₁ < b₂) (haI : a₁ ∈ Icc a b) (hbI : b₂ ∈ Icc a b)
    (f : L2Interval a b) :
    ∫ s in a₂..b₁, ‖f s‖ ^ 2 ≤ ∫ s in a₁..b₂, hermiteBump a₁ a₂ b₁ b₂ s * ‖f s‖ ^ 2 := by
  have hi_θf : ∀ x y (hx : x ∈ Icc a b) (hy : y ∈ Icc a b),
      IntervalIntegrable (fun s ↦ hermiteBump a₁ a₂ b₁ b₂ s * ‖f s‖ ^ 2) volume x y :=
    fun x y hx hy ↦ (intervalIntegrable_norm_sq_sub hab hx hy f).continuousOn_mul
      (continuous_hermiteBump ha hb).continuousOn
  have heq : ∫ s in a₂..b₁, ‖f s‖ ^ 2 = ∫ s in a₂..b₁, hermiteBump a₁ a₂ b₁ b₂ s * ‖f s‖ ^ 2 :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hm] at hs; rw [hermiteBump_eq_one ha hb hs, one_mul]
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hi_θf a₁ a₂ haI ⟨haI.1.trans ha.le, hm.trans (hb.le.trans hbI.2)⟩)
    (hi_θf a₂ b₁ ⟨haI.1.trans ha.le, hm.trans (hb.le.trans hbI.2)⟩
      ⟨(haI.1.trans ha.le).trans hm, hb.le.trans hbI.2⟩)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hi_θf a₁ b₁ haI ⟨(haI.1.trans ha.le).trans hm, hb.le.trans hbI.2⟩)
    (hi_θf b₁ b₂ ⟨(haI.1.trans ha.le).trans hm, hb.le.trans hbI.2⟩ hbI)
  have hn1 : 0 ≤ ∫ s in a₁..a₂, hermiteBump a₁ a₂ b₁ b₂ s * ‖f s‖ ^ 2 :=
    intervalIntegral.integral_nonneg ha.le fun s _ ↦
      mul_nonneg (hermiteBump_nonneg _ _ _ _ s) (sq_nonneg _)
  have hn2 : 0 ≤ ∫ s in b₁..b₂, hermiteBump a₁ a₂ b₁ b₂ s * ‖f s‖ ^ 2 :=
    intervalIntegral.integral_nonneg hb.le fun s _ ↦
      mul_nonneg (hermiteBump_nonneg _ _ _ _ s) (sq_nonneg _)
  linarith

end SubintervalSesquilinearHelpers

section DampingVelocityDecay
variable {P : TransmissionCoefficients} {ℓ : ℝ} {μ : ℕ → ℝ} {U : ℕ → (systemOperator P).domain}

/-- Localized damping velocity decay `∫_{β₂}^{β₄} ‖η_n‖² dx = o(|μ_n|^{-ℓ})`. -/
theorem eta_damping_isLittleO (h : FreqResolventSeq P ℓ μ U) :
    (fun n ↦ ∫ x in P.β₂..P.β₄, ‖(U n).1.η x‖ ^ 2) =o[atTop] (fun n ↦ |μ n| ^ (-ℓ)) := by
  have hβ24 : P.β₂ < P.β₄ := P.β₂_lt_β₃.trans P.β₃_lt_β₄
  rw [h.isLittleO_rpow_iff, neg_neg]
  refine squeeze_zero (fun n ↦ mul_nonneg (h.rpow_abs_pos ℓ n).le (norm_nonneg _)) (fun n ↦ ?_)
    (by simpa only [mul_zero] using h.tendsto_norm_freqResidual.const_mul P.d₂⁻¹)
  have hint_eq : ∫ x in P.β₂..P.β₄, ‖(U n).1.η x‖ ^ 2 =
      ∫ x in Ioo P.β₂ P.β₄, ‖(U n).1.η x‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hβ24.le, MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc]
  rw [Real.norm_eq_abs,
    abs_of_nonneg (intervalIntegral.integral_nonneg hβ24.le fun _ _ ↦ sq_nonneg _), hint_eq]
  have him_re : (⟪((μ n : ℂ) * I) • (U n : EnergySpace P), (U n : EnergySpace P)⟫_ℂ).re = 0 := by
    rw [inner_smul_left, inner_self_eq_norm_sq_to_K]
    simp [Complex.mul_re, ← Complex.ofReal_pow]
  have hdiss := re_inner_systemOperator_self_eq_subinterval P (U n)
  have hres_re := congrArg (fun W ↦ (⟪W, (U n : EnergySpace P)⟫_ℂ).re) (h.resolvent_eq n)
  rw [inner_sub_left, Complex.sub_re, him_re, hdiss, inner_smul_left, Complex.conj_ofReal,
    Complex.re_ofReal_mul] at hres_re
  have hcs : (⟪freqResidual P ℓ μ U n, (U n : EnergySpace P)⟫_ℂ).re ≤
      ‖freqResidual P ℓ μ U n‖ :=
    (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans
      ((norm_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (h.norm_le_one n))))
  have h1 : |μ n| ^ ℓ * (P.d₂ * ∫ x in Ioo P.β₂ P.β₄, ‖(U n).1.η x‖ ^ 2) =
      (|μ n| ^ ℓ * |μ n| ^ (-ℓ)) * (⟪freqResidual P ℓ μ U n, (U n : EnergySpace P)⟫_ℂ).re := by
    linear_combination |μ n| ^ ℓ * hres_re
  rw [← Real.rpow_add (h.abs_freq_pos n), add_neg_cancel, Real.rpow_zero, one_mul] at h1
  exact (le_inv_mul_iff₀' P.d₂_pos).mpr (by linarith)

/-- Localized high-frequency displacement decay `∫_{β₂}^{β₄} ‖μ_n φ_n‖² dx = o(|μ_n|^{-ℓ})`. -/
theorem freq_phi_damping_isLittleO (h : FreqResolventSeq P ℓ μ U) :
    (fun n ↦ ∫ x in P.β₂..P.β₄, ‖((μ n : ℂ) • valueIntervalL P.L₀ P.L (U n).1.φ.1) x‖ ^ 2)
      =o[atTop] (fun n ↦ |μ n| ^ (-ℓ)) := by
  have hβ24 : P.β₂ < P.β₄ := P.β₂_lt_β₃.trans P.β₃_lt_β₄
  have hcI : P.β₂ ∈ Icc P.L₀ P.L := ⟨(P.L₀_lt_β₁.trans P.β₁_lt_β₂).le, (hβ24.trans P.β₄_lt_L).le⟩
  have hdI : P.β₄ ∈ Icc P.L₀ P.L := ⟨(P.L₀_lt_β₁.trans (P.β₁_lt_β₂.trans hβ24)).le, P.β₄_lt_L.le⟩
  have hFφ : (fun n ↦ |μ n| ^ (-ℓ) * ‖valueIntervalL P.L₀ P.L (freqResidual P ℓ μ U n).φ.1‖ ^ 2)
      =o[atTop] (fun n ↦ |μ n| ^ (-ℓ)) := by
    rw [h.isLittleO_rpow_iff, neg_neg]
    refine squeeze_zero (fun n ↦ mul_nonneg (h.rpow_abs_pos ℓ n).le (norm_nonneg _)) (fun n ↦ ?_)
      (by simpa using (h.tendsto_proj_norm_zero (φProjL P)).pow 2)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (h.rpow_abs_pos (-ℓ) n).le (sq_nonneg _)),
      ← mul_assoc, ← Real.rpow_add (h.abs_freq_pos n), add_neg_cancel, Real.rpow_zero, one_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_valueIntervalL_le P.L₀ P.L _) 2
  refine h.isLittleO_rpow_of_le ?_
    (((eta_damping_isLittleO h).const_mul_left 2).add (hFφ.const_mul_left 2))
  filter_upwards [h.eventually_one_le_abs] with n h1
  have hrpow := Real.rpow_le_one_of_one_le_of_nonpos h1 (neg_nonpos.mpr h.nonneg_ord)
  have heq :=
    congrArg (fun w : ↥(h1RightSubmodule P.L₀_lt_L) ↦ valueIntervalL P.L₀ P.L w.1) (h.eq_φ n)
  simp only [Submodule.coe_sub, Submodule.coe_smul_of_tower, map_sub, map_smul, value_domEtaH1]
    at heq
  let Φn : L2Interval P.L₀ P.L := (μ n : ℂ) • valueIntervalL P.L₀ P.L (U n).1.φ.1
  let Fn : L2Interval P.L₀ P.L := valueIntervalL P.L₀ P.L (freqResidual P ℓ μ U n).φ.1
  have hval : I • Φn = ((|μ n| ^ (-ℓ) : ℝ) : ℂ) • Fn + (U n).1.η := by
    have hsm : ((μ n : ℂ) * I) • valueIntervalL P.L₀ P.L (U n).1.φ.1 = I • Φn := by
      change ((μ n : ℂ) * I) • _ = I • ((μ n : ℂ) • _); rw [smul_smul, mul_comm]
    rw [← hsm]; exact sub_eq_iff_eq_add.mp heq
  rw [Real.norm_eq_abs,
    abs_of_nonneg (intervalIntegral.integral_nonneg hβ24.le fun _ _ ↦ sq_nonneg _)]
  have hi_η := (intervalIntegrable_norm_sq_sub P.L₀_lt_L hcI hdI (U n).1.η).const_mul 2
  have hi_F := (intervalIntegrable_norm_sq_sub P.L₀_lt_L hcI hdI Fn).const_mul (2 * |μ n| ^ (-ℓ))
  have hmono : ∫ x in P.β₂..P.β₄, ‖Φn x‖ ^ 2 ≤
      ∫ x in P.β₂..P.β₄, (2 * ‖(U n).1.η x‖ ^ 2 + (2 * |μ n| ^ (-ℓ)) * ‖Fn x‖ ^ 2) := by
    refine intervalIntegral_mono_ae_sub hβ24.le (Ioo_subset_Ioo hcI.1 hdI.2)
      (intervalIntegrable_norm_sq_sub P.L₀_lt_L hcI hdI Φn) (hi_η.add hi_F) ?_
    filter_upwards [Lp.coeFn_add (((|μ n| ^ (-ℓ) : ℝ) : ℂ) • Fn) (U n).1.η,
      Lp.coeFn_smul I Φn, Lp.coeFn_smul ((|μ n| ^ (-ℓ) : ℝ) : ℂ) Fn] with x hadd hs1 hs2
    have hpt : I * Φn x = ((|μ n| ^ (-ℓ) : ℝ) : ℂ) * Fn x + (U n).1.η x := by
      change (I • Φn : L2Interval P.L₀ P.L) x = _ at hs1
      rw [← smul_eq_mul, ← Pi.smul_apply, ← hs1, hval, hadd, Pi.add_apply, hs2, Pi.smul_apply,
        smul_eq_mul]
    have hn : ‖Φn x‖ = ‖I * Φn x‖ := by rw [norm_mul, norm_I, one_mul]
    rw [hn, hpt]
    have htri := norm_add_le (((|μ n| ^ (-ℓ) : ℝ) : ℂ) * Fn x) ((U n).1.η x)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (h.rpow_abs_pos (-ℓ) n)] at htri
    have hp0 := (h.rpow_abs_pos (-ℓ) n).le
    have hsq_le : (|μ n| ^ (-ℓ)) ^ 2 ≤ |μ n| ^ (-ℓ) := by nlinarith
    calc ‖((|μ n| ^ (-ℓ) : ℝ) : ℂ) * Fn x + (U n).1.η x‖ ^ 2
        ≤ (|μ n| ^ (-ℓ) * ‖Fn x‖ + ‖(U n).1.η x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ 2 * ‖(U n).1.η x‖ ^ 2 + 2 * (|μ n| ^ (-ℓ)) ^ 2 * ‖Fn x‖ ^ 2 := by
          nlinarith [sq_nonneg (‖(U n).1.η x‖ - |μ n| ^ (-ℓ) * ‖Fn x‖)]
      _ ≤ 2 * ‖(U n).1.η x‖ ^ 2 + (2 * |μ n| ^ (-ℓ)) * ‖Fn x‖ ^ 2 := by
          nlinarith [sq_nonneg ‖Fn x‖]
  rw [intervalIntegral.integral_add hi_η hi_F, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hmono
  have hle := mul_le_mul_of_nonneg_left
    (intervalIntegral_norm_sq_le_norm_sq P.L₀_lt_L hβ24.le hcI.1 hdI.2 Fn)
    (mul_nonneg zero_le_two (h.rpow_abs_pos (-ℓ) n).le)
  linarith

end DampingVelocityDecay

end Papers.arxiv_2310_08290
end
