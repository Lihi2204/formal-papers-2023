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
public import Papers.arxiv_2310_08290.LeftBoundaryEstimates
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Interface Trace and Left-Subinterval Energy Estimates (Lemmas 4.8 and 4.9)

Transmission-interface energy trace estimates at `x = L₀` and left-subinterval `(0, L₀)` energy
bounds along high-frequency resolvent sequences for `arXiv:2310.08290v1` under standard Lean
axioms.

## Main declarations

- `leftPointwiseEnergySq`: pointwise left-subinterval energy trace at `x ∈ [0, L₀]`.
- `interface_trace_asymptotic`: transmission-interface energy bound at `x = L₀`
  (`\label{lemme8}`, (4.61)).
- `left_subinterval_energy_asymptotic`: left-subinterval energy bound on `(0, L₀)`
  (`\label{lemme9}`, (4.69)).

## Source correspondence

- `\label{lemme8}` (lines 1044–1087 of `probl__me_de_transmission.tex` in `arXiv:2310.08290v1`):
  `interface_trace_asymptotic`.
- `\label{lemme9}` (lines 1088–1136 of `probl__me_de_transmission.tex` in `arXiv:2310.08290v1`):
  `left_subinterval_energy_asymptotic`.

## Formalization notes

In `arXiv:2310.08290v1` (lines 1045, 1089), `max(β₂, (β₃ - β₂) / 5) < δ < β₄` is repaired via
`ValidCutoffStep P δ`; see `Papers/arxiv_2310_08290/README.md` (`## Formalization Notes`).
-/

public section
noncomputable section
namespace Papers.arxiv_2310_08290

open Asymptotics Complex Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace Interval NNReal Real Topology

/-- Pointwise quadratic left-subinterval energy density for `W ∈ D(\mathcal{A})` at `x`. -/
def leftPointwiseEnergySq (P : TransmissionCoefficients) (W : (systemOperator P).domain)
    (x : ℝ) : ℝ :=
  ‖repFun P.L₀_pos (domVH1 W).1 x‖ ^ 2 +
    P.a₁ * ‖repFun P.L₀_pos (deriv1H2 (domUH2 W)) x‖ ^ 2 +
    ‖repFun P.L₀_pos (domZH1 W).1 x‖ ^ 2 +
    ‖repFun P.L₀_pos (deriv1H2 (domYH2 W)) x‖ ^ 2

theorem leftPointwiseEnergySq_def (P : TransmissionCoefficients) (W : (systemOperator P).domain)
    (x : ℝ) :
    leftPointwiseEnergySq P W x =
      ‖repFun P.L₀_pos (domVH1 W).1 x‖ ^ 2 +
        P.a₁ * ‖repFun P.L₀_pos (deriv1H2 (domUH2 W)) x‖ ^ 2 +
        ‖repFun P.L₀_pos (domZH1 W).1 x‖ ^ 2 +
        ‖repFun P.L₀_pos (deriv1H2 (domYH2 W)) x‖ ^ 2 := by rfl

section InterfaceAndLeftHelpers

private lemma interface_right_step1 {P : TransmissionCoefficients} {ℓ : ℝ} {μ : ℕ → ℝ}
    {U : ℕ → (systemOperator P).domain} (h : FreqResolventSeq P ℓ μ U) {h₁ h₁' : ℝ → ℝ}
    (hh₁ : ∀ s ∈ Icc P.L₀ P.β₁, HasDerivAt h₁ (h₁' s) s)
    (hh₁' : ContinuousOn h₁' (Icc P.L₀ P.β₁)) :
    (fun n ↦
      -(∫ x in P.L₀..P.β₁, h₁' x * (‖(U n).1.η x‖ ^ 2 +
          P.a₂ * ‖derivIntervalL P.L₀ P.L (U n).1.φ.1 x‖ ^ 2 +
          ‖(U n).1.ξ x‖ ^ 2 + ‖derivIntervalL P.L₀ P.L (U n).1.ψ.1 x‖ ^ 2)) +
        (h₁ P.β₁ * rightPointwiseEnergySq P (U n) P.β₁ -
          h₁ P.L₀ * rightPointwiseEnergySq P (U n) P.L₀)) =o[atTop]
      (fun n ↦ |μ n| ^ (-ℓ)) := by
  have hcI : P.L₀ ∈ Icc P.L₀ P.L := left_mem_Icc.mpr P.L₀_lt_L.le
  have hdI : P.β₁ ∈ Icc P.L₀ P.L :=
    ⟨P.L₀_lt_β₁.le, (P.β₁_lt_β₂.trans (P.β₂_lt_β₃.trans (P.β₃_lt_β₄.trans P.β₄_lt_L))).le⟩
  have hid := right_subinterval_multiplier_identity h P.L₀_lt_β₁.le hcI hdI hh₁ hh₁'
  have hc2 : ∀ (f g : L2Interval P.L₀ P.L),
      subintervalPair P.L₀ P.β₁ h₁ (c₂MulL P f) g = 0 := fun f g ↦
    subintervalPair_c₂MulL_zero_of_le P.L₀_lt_β₁.le hcI hdI le_rfl f g
  have hd2 : ∀ (f g : L2Interval P.L₀ P.L),
      subintervalPair P.L₀ P.β₁ h₁ (d₂MulL P f) g = 0 := fun f g ↦
    subintervalPair_d₂MulL_zero_of_le P.L₀_lt_β₁.le hcI hdI P.β₁_lt_β₂.le f g
  refine hid.neg_left.congr_left fun n ↦ ?_
  rw [hc2, hc2, hd2]
  simp only [Complex.zero_re, mul_zero, add_zero, sub_zero]
  ring

private lemma interface_right_energy_trace_bound {P : TransmissionCoefficients} {ℓ : ℝ} {μ : ℕ → ℝ}
    {U : ℕ → (systemOperator P).domain} (h : FreqResolventSeq P ℓ μ U) {δ : ℝ}
    (hδ : ValidCutoffStep P δ) :
    let K₁ : ℝ := (4 / |P.c₂|) * (1 + (P.β₃ - 2 * δ - P.L₀) * cutoff4DerivMax P δ)
    ∃ ε₁ ε₂ : ℕ → ℝ, (∀ n, 0 ≤ ε₁ n) ∧
      (ε₁ =o[atTop] fun n ↦ |μ n| ^ (-min (ℓ / 2) (ℓ / 4 + 1 / 2))) ∧
      Tendsto ε₂ atTop (𝓝 0) ∧
      ∀ n, rightPointwiseEnergySq P (U n) P.L₀ ≤
        (K₁ / (P.β₁ - P.L₀)) * |P.a₂ - 1| * |μ n| * ε₁ n + ε₂ n := by
  let K₁ : ℝ := (4 / |P.c₂|) * (1 + (P.β₃ - 2 * δ - P.L₀) * cutoff4DerivMax P δ)
  have h1m : P.β₁ ≤ P.β₂ + 3 * δ := hδ.β₁_lt_add_three.le
  have hmL : P.β₂ + 3 * δ ≤ P.L :=
    (hδ.add_three_lt_sub_two.trans
      (hδ.sub_two_lt_sub_one.trans (hδ.sub_one_lt_β₃.trans (P.β₃_lt_β₄.trans P.β₄_lt_L)))).le
  have hL0I : P.L₀ ∈ Icc P.L₀ P.L := left_mem_Icc.mpr P.L₀_lt_L.le
  have hb₁I : P.β₁ ∈ Icc P.L₀ P.L :=
    ⟨P.L₀_lt_β₁.le, h1m.trans hmL⟩
  have hmI : P.β₂ + 3 * δ ∈ Icc P.L₀ P.L := ⟨(P.L₀_lt_β₁.trans hδ.β₁_lt_add_three).le, hmL⟩
  obtain ⟨ε₁, ε₂, hε₁_nn, hε₁_o, hε₂_t, hleft⟩ := right_energy_left_boundary_asymptotic h hδ
  have hstep1 := interface_right_step1 h (h₁ := fun x ↦ x - P.β₁) (h₁' := fun _ ↦ 1)
    (fun s _ ↦ (hasDerivAt_id' s).sub_const P.β₁) continuousOn_const
  have hstep1_t : Tendsto (fun n ↦
      |-(∫ x in P.L₀..P.β₁, (1 : ℝ) * (‖(U n).1.η x‖ ^ 2 +
          P.a₂ * ‖derivIntervalL P.L₀ P.L (U n).1.φ.1 x‖ ^ 2 +
          ‖(U n).1.ξ x‖ ^ 2 + ‖derivIntervalL P.L₀ P.L (U n).1.ψ.1 x‖ ^ 2)) +
        ((P.β₁ - P.β₁) * rightPointwiseEnergySq P (U n) P.β₁ -
          (P.L₀ - P.β₁) * rightPointwiseEnergySq P (U n) P.L₀)|) atTop (𝓝 0) :=
    h.tendsto_zero_of_isLittleO_rpow_nonpos (neg_nonpos.mpr h.nonneg_ord)
      (by simpa [isLittleO_norm_left] using hstep1)
  have hlen : 0 < P.β₁ - P.L₀ := sub_pos.mpr P.L₀_lt_β₁
  let rem : ℕ → ℝ := fun n ↦
    (ε₂ n + |-(∫ x in P.L₀..P.β₁, (1 : ℝ) * (‖(U n).1.η x‖ ^ 2 +
        P.a₂ * ‖derivIntervalL P.L₀ P.L (U n).1.φ.1 x‖ ^ 2 +
        ‖(U n).1.ξ x‖ ^ 2 + ‖derivIntervalL P.L₀ P.L (U n).1.ψ.1 x‖ ^ 2)) +
      ((P.β₁ - P.β₁) * rightPointwiseEnergySq P (U n) P.β₁ -
        (P.L₀ - P.β₁) * rightPointwiseEnergySq P (U n) P.L₀)|) / (P.β₁ - P.L₀)
  refine ⟨ε₁, rem, hε₁_nn, hε₁_o, ?_, fun n ↦ ?_⟩
  · simpa only [add_zero, zero_div] using (hε₂_t.add hstep1_t).div_const (P.β₁ - P.L₀)
  · have hsplit := intervalIntegral_energy_right_add_split P.L₀_lt_β₁.le h1m hL0I hb₁I hmI
      (w := fun _ ↦ (1 : ℝ))
      (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc P.L₀ (P.β₂ + 3 * δ)))
      (U n).1
    have hnn_tail : 0 ≤ ∫ x in P.β₁..(P.β₂ + 3 * δ), (1 : ℝ) * (‖(U n).1.η x‖ ^ 2 +
        P.a₂ * ‖derivIntervalL P.L₀ P.L (U n).1.φ.1 x‖ ^ 2 +
        ‖(U n).1.ξ x‖ ^ 2 + ‖derivIntervalL P.L₀ P.L (U n).1.ψ.1 x‖ ^ 2) :=
      intervalIntegral.integral_nonneg h1m fun _ _ ↦ by
        have := P.a₂_pos.le; positivity
    have hsub_le : ∫ x in P.L₀..P.β₁, ‖(U n).1.η x‖ ^ 2 +
        P.a₂ * ‖derivIntervalL P.L₀ P.L (U n).1.φ.1 x‖ ^ 2 +
        ‖(U n).1.ξ x‖ ^ 2 + ‖derivIntervalL P.L₀ P.L (U n).1.ψ.1 x‖ ^ 2 ≤
        K₁ * |P.a₂ - 1| * |μ n| * ε₁ n + ε₂ n := by
      have hle' := hleft n
      simp only [one_mul] at hsplit hnn_tail
      linarith
    have hid_eq : (P.β₁ - P.L₀) * rightPointwiseEnergySq P (U n) P.L₀ =
        (∫ x in P.L₀..P.β₁, (1 : ℝ) * (‖(U n).1.η x‖ ^ 2 +
          P.a₂ * ‖derivIntervalL P.L₀ P.L (U n).1.φ.1 x‖ ^ 2 +
          ‖(U n).1.ξ x‖ ^ 2 + ‖derivIntervalL P.L₀ P.L (U n).1.ψ.1 x‖ ^ 2)) +
        (-(∫ x in P.L₀..P.β₁, (1 : ℝ) * (‖(U n).1.η x‖ ^ 2 +
            P.a₂ * ‖derivIntervalL P.L₀ P.L (U n).1.φ.1 x‖ ^ 2 +
            ‖(U n).1.ξ x‖ ^ 2 + ‖derivIntervalL P.L₀ P.L (U n).1.ψ.1 x‖ ^ 2)) +
          ((P.β₁ - P.β₁) * rightPointwiseEnergySq P (U n) P.β₁ -
            (P.L₀ - P.β₁) * rightPointwiseEnergySq P (U n) P.L₀)) := by
      rw [sub_self, zero_mul, zero_sub]; ring
    have h1 : (P.β₁ - P.L₀) * rightPointwiseEnergySq P (U n) P.L₀ ≤
        K₁ * |P.a₂ - 1| * |μ n| * ε₁ n + (ε₂ n +
          |-(∫ x in P.L₀..P.β₁, (1 : ℝ) * (‖(U n).1.η x‖ ^ 2 +
              P.a₂ * ‖derivIntervalL P.L₀ P.L (U n).1.φ.1 x‖ ^ 2 +
              ‖(U n).1.ξ x‖ ^ 2 + ‖derivIntervalL P.L₀ P.L (U n).1.ψ.1 x‖ ^ 2)) +
            ((P.β₁ - P.β₁) * rightPointwiseEnergySq P (U n) P.β₁ -
              (P.L₀ - P.β₁) * rightPointwiseEnergySq P (U n) P.L₀)|) := by
      simp only [one_mul] at hid_eq ⊢
      linarith [le_abs_self (-(∫ x in P.L₀..P.β₁, ‖(U n).1.η x‖ ^ 2 +
          P.a₂ * ‖derivIntervalL P.L₀ P.L (U n).1.φ.1 x‖ ^ 2 +
          ‖(U n).1.ξ x‖ ^ 2 + ‖derivIntervalL P.L₀ P.L (U n).1.ψ.1 x‖ ^ 2) +
        ((P.β₁ - P.β₁) * rightPointwiseEnergySq P (U n) P.β₁ -
          (P.L₀ - P.β₁) * rightPointwiseEnergySq P (U n) P.L₀))]
    refine le_of_mul_le_mul_left ?_ hlen
    calc (P.β₁ - P.L₀) * rightPointwiseEnergySq P (U n) P.L₀
        ≤ K₁ * |P.a₂ - 1| * |μ n| * ε₁ n + (ε₂ n + |-(∫ x in P.L₀..P.β₁, (1 : ℝ) *
            (‖(U n).1.η x‖ ^ 2 + P.a₂ * ‖derivIntervalL P.L₀ P.L (U n).1.φ.1 x‖ ^ 2 +
            ‖(U n).1.ξ x‖ ^ 2 + ‖derivIntervalL P.L₀ P.L (U n).1.ψ.1 x‖ ^ 2)) +
            ((P.β₁ - P.β₁) * rightPointwiseEnergySq P (U n) P.β₁ -
              (P.L₀ - P.β₁) * rightPointwiseEnergySq P (U n) P.L₀)|) := h1
      _ = (P.β₁ - P.L₀) * ((K₁ / (P.β₁ - P.L₀)) * |P.a₂ - 1| * |μ n| * ε₁ n + rem n) := by
          dsimp only [rem]; have := hlen.ne'; field_simp

private lemma leftPointwiseEnergySq_L0_le {P : TransmissionCoefficients}
    (W : (systemOperator P).domain) :
    leftPointwiseEnergySq P W P.L₀ ≤
      max 1 (P.a₂ / P.a₁) * rightPointwiseEnergySq P W P.L₀ := by
  have hm1 : 1 ≤ max 1 (P.a₂ / P.a₁) := le_max_left _ _
  have hm2 : P.a₂ / P.a₁ ≤ max 1 (P.a₂ / P.a₁) := le_max_right _ _
  have hv_tr : ‖repFun P.L₀_pos (domVH1 W).1 P.L₀‖ ^ 2 =
      ‖repFun P.L₀_lt_L (domEtaH1 W).1 P.L₀‖ ^ 2 := by
    have ht := dom_v_trans W
    rw [evalRightL_apply, evalLeftL_apply] at ht
    rw [ht]
  have hz_tr : ‖repFun P.L₀_pos (domZH1 W).1 P.L₀‖ ^ 2 =
      ‖repFun P.L₀_lt_L (domXiH1 W).1 P.L₀‖ ^ 2 := by
    have ht := dom_z_trans W
    rw [evalRightL_apply, evalLeftL_apply] at ht
    rw [ht]
  have hy_tr : ‖repFun P.L₀_pos (deriv1H2 (domYH2 W)) P.L₀‖ ^ 2 =
      ‖repFun P.L₀_lt_L (deriv1H2 (domPsiH2 W)) P.L₀‖ ^ 2 := by
    have ht := dom_y_flux W
    rw [evalRightL_apply, evalLeftL_apply] at ht
    rw [ht]
  have hu_tr : P.a₁ * ‖repFun P.L₀_pos (deriv1H2 (domUH2 W)) P.L₀‖ ^ 2 =
      (P.a₂ / P.a₁) * (P.a₂ * ‖repFun P.L₀_lt_L (deriv1H2 (domPhiH2 W)) P.L₀‖ ^ 2) := by
    have hf := dom_u_flux W
    rw [evalRightL_apply, evalLeftL_apply] at hf
    have ha1_ne : P.a₁ ≠ 0 := P.a₁_pos.ne'
    have hnorm := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hf
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos P.a₁_pos,
      abs_of_pos P.a₂_pos, mul_pow] at hnorm
    have hdiv : P.a₁ ^ 2 * ‖repFun P.L₀_pos (deriv1H2 (domUH2 W)) P.L₀‖ ^ 2 =
        P.a₂ ^ 2 * ‖repFun P.L₀_lt_L (deriv1H2 (domPhiH2 W)) P.L₀‖ ^ 2 := hnorm
    calc P.a₁ * ‖repFun P.L₀_pos (deriv1H2 (domUH2 W)) P.L₀‖ ^ 2
        = (P.a₁ ^ 2 * ‖repFun P.L₀_pos (deriv1H2 (domUH2 W)) P.L₀‖ ^ 2) / P.a₁ := by
          field_simp
      _ = (P.a₂ ^ 2 * ‖repFun P.L₀_lt_L (deriv1H2 (domPhiH2 W)) P.L₀‖ ^ 2) / P.a₁ := by
          rw [hdiv]
      _ = (P.a₂ / P.a₁) * (P.a₂ * ‖repFun P.L₀_lt_L (deriv1H2 (domPhiH2 W)) P.L₀‖ ^ 2) := by
          ring
  rw [leftPointwiseEnergySq_def, rightPointwiseEnergySq_def, hv_tr, hz_tr, hy_tr, hu_tr]
  have b1 : ‖repFun P.L₀_lt_L (domEtaH1 W).1 P.L₀‖ ^ 2 ≤
      max 1 (P.a₂ / P.a₁) * ‖repFun P.L₀_lt_L (domEtaH1 W).1 P.L₀‖ ^ 2 :=
    le_mul_of_one_le_left (sq_nonneg _) hm1
  have b2 : (P.a₂ / P.a₁) * (P.a₂ * ‖repFun P.L₀_lt_L (deriv1H2 (domPhiH2 W)) P.L₀‖ ^ 2) ≤
      max 1 (P.a₂ / P.a₁) * (P.a₂ * ‖repFun P.L₀_lt_L (deriv1H2 (domPhiH2 W)) P.L₀‖ ^ 2) :=
    mul_le_mul_of_nonneg_right hm2 (mul_nonneg P.a₂_pos.le (sq_nonneg _))
  have b3 : ‖repFun P.L₀_lt_L (domXiH1 W).1 P.L₀‖ ^ 2 ≤
      max 1 (P.a₂ / P.a₁) * ‖repFun P.L₀_lt_L (domXiH1 W).1 P.L₀‖ ^ 2 :=
    le_mul_of_one_le_left (sq_nonneg _) hm1
  have b4 : ‖repFun P.L₀_lt_L (deriv1H2 (domPsiH2 W)) P.L₀‖ ^ 2 ≤
      max 1 (P.a₂ / P.a₁) * ‖repFun P.L₀_lt_L (deriv1H2 (domPsiH2 W)) P.L₀‖ ^ 2 :=
    le_mul_of_one_le_left (sq_nonneg _) hm1
  linarith

private lemma norm_c₁MulL_apply_le (P : TransmissionCoefficients) (f : L2Interval 0 P.L₀) :
    ‖c₁MulL P f‖ ≤ |P.c₁| * ‖f‖ := by
  have hsq : ‖c₁MulL P f‖ ^ 2 ≤ (|P.c₁| * ‖f‖) ^ 2 := by
    rw [mul_pow, ← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq,
      ← MeasureTheory.integral_const_mul]
    refine integral_mono_ae (Lp.memLp _).norm.integrable_sq
      ((Lp.memLp _).norm.integrable_sq.const_mul _) ?_
    filter_upwards [c₁MulL_ae P f] with x hx
    change ‖c₁MulL P f x‖ ^ 2 ≤ _
    rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (P.abs_c₁Fun_le x) 2) (sq_nonneg _)
  nlinarith [norm_nonneg (c₁MulL P f), mul_nonneg (abs_nonneg P.c₁) (norm_nonneg f)]

private lemma left_subinterval_c₁_cross_tendsto {P : TransmissionCoefficients} {ℓ : ℝ} {μ : ℕ → ℝ}
    {U : ℕ → (systemOperator P).domain} (h : FreqResolventSeq P ℓ μ U) :
    Tendsto (fun n ↦
      |(subintervalPair 0 P.L₀ (fun x ↦ x)
        (c₁MulL P (valueIntervalL 0 P.L₀ (U n).1.y.1))
        (derivIntervalL 0 P.L₀ (U n).1.u.1)).re| +
      |(subintervalPair 0 P.L₀ (fun x ↦ x)
        (c₁MulL P (valueIntervalL 0 P.L₀ (U n).1.u.1))
        (derivIntervalL 0 P.L₀ (U n).1.y.1)).re|) atTop (𝓝 0) := by
  have hL₀ : 0 < P.L₀ := P.L₀_pos
  have hc0 : (0 : ℝ) ∈ Icc 0 P.L₀ := left_mem_Icc.mpr hL₀.le
  have hd0 : P.L₀ ∈ Icc 0 P.L₀ := right_mem_Icc.mpr hL₀.le
  have hid_abs : ∀ s ∈ Ioo (0 : ℝ) P.L₀, |(s : ℝ)| ≤ P.L₀ := fun s hs ↦ by
    rw [abs_of_nonneg hs.1.le]; exact hs.2.le
  obtain ⟨M, hMpos, hM⟩ := h.norm_coord_bounded
  obtain ⟨Cu, hCu_pos, hCu⟩ := h.freq_u_l2_isBigO.exists_pos
  obtain ⟨Cy, hCy_pos, hCy⟩ := h.freq_y_l2_isBigO.exists_pos
  have hbu := Asymptotics.isBigOWith_iff.mp hCu
  have hby := Asymptotics.isBigOWith_iff.mp hCy
  let K : ℝ := P.L₀ * |P.c₁| * M * (Cy + Cu)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
    (by simpa only [mul_zero] using h.tendsto_inv_abs.const_mul K)
  filter_upwards [hbu, hby] with n hnu hny
  have hu_le : ‖valueIntervalL 0 P.L₀ (U n).1.u.1‖ ≤ Cu * |μ n|⁻¹ := by
    have hμ_pos := h.abs_freq_pos n
    have hμ_ne : (μ n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (h.freq_ne_zero n)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_one, mul_one, norm_smul,
      Complex.norm_real, Real.norm_eq_abs] at hnu
    calc ‖valueIntervalL 0 P.L₀ (U n).1.u.1‖
        = |μ n|⁻¹ * (|μ n| * ‖valueIntervalL 0 P.L₀ (U n).1.u.1‖) := by
          rw [← mul_assoc, inv_mul_cancel₀ hμ_pos.ne', one_mul]
      _ ≤ |μ n|⁻¹ * Cu := mul_le_mul_of_nonneg_left hnu (inv_nonneg.mpr hμ_pos.le)
      _ = Cu * |μ n|⁻¹ := by ring
  have hy_le : ‖valueIntervalL 0 P.L₀ (U n).1.y.1‖ ≤ Cy * |μ n|⁻¹ := by
    have hμ_pos := h.abs_freq_pos n
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_one, mul_one, norm_smul,
      Complex.norm_real, Real.norm_eq_abs] at hny
    calc ‖valueIntervalL 0 P.L₀ (U n).1.y.1‖
        = |μ n|⁻¹ * (|μ n| * ‖valueIntervalL 0 P.L₀ (U n).1.y.1‖) := by
          rw [← mul_assoc, inv_mul_cancel₀ hμ_pos.ne', one_mul]
      _ ≤ |μ n|⁻¹ * Cy := mul_le_mul_of_nonneg_left hny (inv_nonneg.mpr hμ_pos.le)
      _ = Cy * |μ n|⁻¹ := by ring
  have hc₁_bd : ∀ (f : L2Interval 0 P.L₀), ‖c₁MulL P f‖ ≤ |P.c₁| * ‖f‖ := norm_c₁MulL_apply_le P
  have b1 : |(subintervalPair 0 P.L₀ (fun x ↦ x)
      (c₁MulL P (valueIntervalL 0 P.L₀ (U n).1.y.1))
      (derivIntervalL 0 P.L₀ (U n).1.u.1)).re| ≤ (P.L₀ * |P.c₁| * M * Cy) * |μ n|⁻¹ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    refine (norm_subintervalPair_le_norms hL₀ hL₀.le hc0 hd0 measurable_id
      hL₀.le hid_abs _ _).trans ?_
    have hinv_nn : 0 ≤ |μ n|⁻¹ := inv_nonneg.mpr (abs_nonneg _)
    calc P.L₀ * ‖c₁MulL P (valueIntervalL 0 P.L₀ (U n).1.y.1)‖ *
          ‖derivIntervalL 0 P.L₀ (U n).1.u.1‖
        ≤ P.L₀ * (|P.c₁| * (Cy * |μ n|⁻¹)) * M :=
          mul_le_mul (mul_le_mul_of_nonneg_left
            ((hc₁_bd _).trans (mul_le_mul_of_nonneg_left hy_le (abs_nonneg _))) hL₀.le)
            (hM n).1 (norm_nonneg _) (by positivity)
      _ = (P.L₀ * |P.c₁| * M * Cy) * |μ n|⁻¹ := by ring
  have b2 : |(subintervalPair 0 P.L₀ (fun x ↦ x)
      (c₁MulL P (valueIntervalL 0 P.L₀ (U n).1.u.1))
      (derivIntervalL 0 P.L₀ (U n).1.y.1)).re| ≤ (P.L₀ * |P.c₁| * M * Cu) * |μ n|⁻¹ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    refine (norm_subintervalPair_le_norms hL₀ hL₀.le hc0 hd0 measurable_id
      hL₀.le hid_abs _ _).trans ?_
    have hinv_nn : 0 ≤ |μ n|⁻¹ := inv_nonneg.mpr (abs_nonneg _)
    calc P.L₀ * ‖c₁MulL P (valueIntervalL 0 P.L₀ (U n).1.u.1)‖ *
          ‖derivIntervalL 0 P.L₀ (U n).1.y.1‖
        ≤ P.L₀ * (|P.c₁| * (Cu * |μ n|⁻¹)) * M :=
          mul_le_mul (mul_le_mul_of_nonneg_left
            ((hc₁_bd _).trans (mul_le_mul_of_nonneg_left hu_le (abs_nonneg _))) hL₀.le)
            (hM n).2.2.1 (norm_nonneg _) (by positivity)
      _ = (P.L₀ * |P.c₁| * M * Cu) * |μ n|⁻¹ := by ring
  dsimp only [K]; linarith

private lemma left_subinterval_multiplier_identity {P : TransmissionCoefficients} {ℓ : ℝ}
    {μ : ℕ → ℝ} {U : ℕ → (systemOperator P).domain} (h : FreqResolventSeq P ℓ μ U) :
    (fun n ↦
      (∫ x in (0 : ℝ)..P.L₀, ‖(U n).1.v x‖ ^ 2 +
          P.a₁ * ‖derivIntervalL 0 P.L₀ (U n).1.u.1 x‖ ^ 2 +
          ‖(U n).1.z x‖ ^ 2 + ‖derivIntervalL 0 P.L₀ (U n).1.y.1 x‖ ^ 2) -
        P.L₀ * leftPointwiseEnergySq P (U n) P.L₀ +
        2 * (subintervalPair 0 P.L₀ (fun x ↦ x)
          (c₁MulL P (valueIntervalL 0 P.L₀ (U n).1.y.1))
          (derivIntervalL 0 P.L₀ (U n).1.u.1)).re +
        2 * (subintervalPair 0 P.L₀ (fun x ↦ x)
          (c₁MulL P (valueIntervalL 0 P.L₀ (U n).1.u.1))
          (derivIntervalL 0 P.L₀ (U n).1.y.1)).re) =o[atTop]
      (fun n ↦ |μ n| ^ (-ℓ)) := by
  have hL₀ : 0 < P.L₀ := P.L₀_pos
  have hc0 : (0 : ℝ) ∈ Icc 0 P.L₀ := left_mem_Icc.mpr hL₀.le
  have hd0 : P.L₀ ∈ Icc 0 P.L₀ := right_mem_Icc.mpr hL₀.le
  have hid_abs : ∀ s ∈ Ioo (0 : ℝ) P.L₀, |(s : ℝ)| ≤ P.L₀ := fun s hs ↦ by
    rw [abs_of_nonneg hs.1.le]; exact hs.2.le
  obtain ⟨M, hMpos, hM_bound⟩ := h.norm_coord_bounded
  let K := 2 * P.L₀ * M * (‖uProjL P‖ + ‖vProjL P‖ + ‖yProjL P‖ + ‖zProjL P‖)
  refine h.isLittleO_rpow_of_le (g := fun n ↦ K * |μ n| ^ (-ℓ) * ‖freqResidual P ℓ μ U n‖) ?_ ?_
  · filter_upwards with n
    let v := (U n).1.v; let z := (U n).1.z
    let ux := derivIntervalL 0 P.L₀ (U n).1.u.1
    let yx := derivIntervalL 0 P.L₀ (U n).1.y.1
    let uxx := deriv2H2 (domUH2 (U n)); let yxx := deriv2H2 (domYH2 (U n))
    let F := freqResidual P ℓ μ U n
    let Fux := derivIntervalL 0 P.L₀ F.u.1; let Fyx := derivIntervalL 0 P.L₀ F.y.1
    let α : ℂ := ((|μ n| ^ (-ℓ) : ℝ) : ℂ)
    have hrpow_nn : 0 ≤ |μ n| ^ (-ℓ) := (h.rpow_abs_pos (-ℓ) n).le
    have hibp_v := re_subintervalPair_deriv_self_ibp hL₀ (domVH1 (U n)).1 hL₀.le hc0 hd0
      (fun s _ ↦ hasDerivAt_id' s) continuousOn_const
    have hibp_ux := re_subintervalPair_deriv_self_ibp hL₀ (deriv1H2 (domUH2 (U n)))
      hL₀.le hc0 hd0 (fun s _ ↦ hasDerivAt_id' s) continuousOn_const
    have hibp_z := re_subintervalPair_deriv_self_ibp hL₀ (domZH1 (U n)).1 hL₀.le hc0 hd0
      (fun s _ ↦ hasDerivAt_id' s) continuousOn_const
    have hibp_yx := re_subintervalPair_deriv_self_ibp hL₀ (deriv1H2 (domYH2 (U n)))
      hL₀.le hc0 hd0 (fun s _ ↦ hasDerivAt_id' s) continuousOn_const
    rw [value_domVH1] at hibp_v
    rw [valueIntervalL_deriv1H2, ← deriv2H2_def] at hibp_ux
    rw [value_domZH1] at hibp_z
    rw [valueIntervalL_deriv1H2, ← deriv2H2_def] at hibp_yx
    have hp_dv : subintervalPair 0 P.L₀ id (derivIntervalL 0 P.L₀ (domVH1 (U n)).1) v =
        ((μ n : ℂ) * I) * subintervalPair 0 P.L₀ id ux v - α * subintervalPair 0 P.L₀ id Fux v := by
      rw [deriv_eq_u h n, subintervalPair_sub_left hL₀ hL₀.le hc0 hd0 measurable_id
          hid_abs,
        subintervalPair_smul_left hL₀ hL₀.le hc0 hd0,
        subintervalPair_smul_left hL₀ hL₀.le hc0 hd0]
    have hp_dz : subintervalPair 0 P.L₀ id (derivIntervalL 0 P.L₀ (domZH1 (U n)).1) z =
        ((μ n : ℂ) * I) * subintervalPair 0 P.L₀ id yx z - α * subintervalPair 0 P.L₀ id Fyx z := by
      rw [deriv_eq_y h n, subintervalPair_sub_left hL₀ hL₀.le hc0 hd0 measurable_id
          hid_abs,
        subintervalPair_smul_left hL₀ hL₀.le hc0 hd0,
        subintervalPair_smul_left hL₀ hL₀.le hc0 hd0]
    have hp_veq :
        ((μ n : ℂ) * I) * subintervalPair 0 P.L₀ id v ux -
          (P.a₁ : ℂ) * subintervalPair 0 P.L₀ id uxx ux +
          subintervalPair 0 P.L₀ id (c₁MulL P (valueIntervalL 0 P.L₀ (U n).1.y.1)) ux =
          α * subintervalPair 0 P.L₀ id F.v ux := by
      have he := congrArg (fun w ↦ subintervalPair 0 P.L₀ id w ux) (h.eq_v n)
      rwa [subintervalPair_add_left hL₀ hL₀.le hc0 hd0 measurable_id hid_abs,
        subintervalPair_sub_left hL₀ hL₀.le hc0 hd0 measurable_id hid_abs,
        subintervalPair_smul_left hL₀ hL₀.le hc0 hd0,
        subintervalPair_smul_left hL₀ hL₀.le hc0 hd0,
        subintervalPair_smul_left hL₀ hL₀.le hc0 hd0] at he
    have hp_zeq :
        ((μ n : ℂ) * I) * subintervalPair 0 P.L₀ id z yx -
          subintervalPair 0 P.L₀ id yxx yx +
          subintervalPair 0 P.L₀ id (c₁MulL P (valueIntervalL 0 P.L₀ (U n).1.u.1)) yx =
          α * subintervalPair 0 P.L₀ id F.z yx := by
      have he := congrArg (fun w ↦ subintervalPair 0 P.L₀ id w yx) (h.eq_z n)
      rwa [subintervalPair_add_left hL₀ hL₀.le hc0 hd0 measurable_id hid_abs,
        subintervalPair_sub_left hL₀ hL₀.le hc0 hd0 measurable_id hid_abs,
        subintervalPair_smul_left hL₀ hL₀.le hc0 hd0,
        subintervalPair_smul_left hL₀ hL₀.le hc0 hd0] at he
    have hc1 : (((μ n : ℂ) * I) * subintervalPair 0 P.L₀ id ux v).re +
        (((μ n : ℂ) * I) * subintervalPair 0 P.L₀ id v ux).re = 0 := by
      rw [subintervalPair_conj hL₀ hL₀.le hc0 hd0 measurable_id hid_abs ux v]
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]; ring
    have hc2 : (((μ n : ℂ) * I) * subintervalPair 0 P.L₀ id yx z).re +
        (((μ n : ℂ) * I) * subintervalPair 0 P.L₀ id z yx).re = 0 := by
      rw [subintervalPair_conj hL₀ hL₀.le hc0 hd0 measurable_id hid_abs yx z]
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]; ring
    have hint_sum :
        ∫ x in (0 : ℝ)..P.L₀, ‖v x‖ ^ 2 + P.a₁ * ‖ux x‖ ^ 2 + ‖z x‖ ^ 2 + ‖yx x‖ ^ 2 =
          (∫ x in (0 : ℝ)..P.L₀, 1 * ‖v x‖ ^ 2) + P.a₁ * (∫ x in (0 : ℝ)..P.L₀, 1 * ‖ux x‖ ^ 2) +
            (∫ x in (0 : ℝ)..P.L₀, 1 * ‖z x‖ ^ 2) + (∫ x in (0 : ℝ)..P.L₀, 1 * ‖yx x‖ ^ 2) := by
      have i1 := intervalIntegrable_norm_sq_sub hL₀ hc0 hd0 v
      have i2 := intervalIntegrable_norm_sq_sub hL₀ hc0 hd0 ux
      have i3 := intervalIntegrable_norm_sq_sub hL₀ hc0 hd0 z
      have i4 := intervalIntegrable_norm_sq_sub hL₀ hc0 hd0 yx
      have hcongr : ∫ x in (0 : ℝ)..P.L₀, ‖v x‖ ^ 2 + P.a₁ * ‖ux x‖ ^ 2 + ‖z x‖ ^ 2 + ‖yx x‖ ^ 2 =
          ∫ x in (0 : ℝ)..P.L₀, ((‖v x‖ ^ 2 + P.a₁ * ‖ux x‖ ^ 2) + ‖z x‖ ^ 2) + ‖yx x‖ ^ 2 :=
        intervalIntegral.integral_congr fun _ _ ↦ by ring
      rw [hcongr, intervalIntegral.integral_add ((i1.add (i2.const_mul _)).add i3) i4,
        intervalIntegral.integral_add (i1.add (i2.const_mul _)) i3,
        intervalIntegral.integral_add i1 (i2.const_mul _),
        intervalIntegral.integral_const_mul]
      simp only [one_mul]
    have h1 := congrArg Complex.re hp_dv
    have h2 := congrArg Complex.re hp_dz
    have h3 := congrArg Complex.re hp_veq
    have h4 := congrArg Complex.re hp_zeq
    simp only [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul] at h1 h2 h3 h4
    have hmain :
        (∫ x in (0 : ℝ)..P.L₀, ‖v x‖ ^ 2 + P.a₁ * ‖ux x‖ ^ 2 + ‖z x‖ ^ 2 + ‖yx x‖ ^ 2) -
          P.L₀ * leftPointwiseEnergySq P (U n) P.L₀ +
          2 * (subintervalPair 0 P.L₀ id (c₁MulL P (valueIntervalL 0 P.L₀ (U n).1.y.1)) ux).re +
          2 * (subintervalPair 0 P.L₀ id (c₁MulL P (valueIntervalL 0 P.L₀ (U n).1.u.1)) yx).re =
        2 * (α * subintervalPair 0 P.L₀ id F.v ux).re +
          2 * (α * subintervalPair 0 P.L₀ id Fux v).re +
          2 * (α * subintervalPair 0 P.L₀ id F.z yx).re +
          2 * (α * subintervalPair 0 P.L₀ id Fyx z).re := by
      dsimp only [leftPointwiseEnergySq]
      rw [hint_sum]
      have hibp_v' : 2 * (subintervalPair 0 P.L₀ id (derivIntervalL 0 P.L₀ (domVH1 (U n)).1) v).re =
          P.L₀ * ‖repFun hL₀ (domVH1 (U n)).1 P.L₀‖ ^ 2 -
            0 * ‖repFun hL₀ (domVH1 (U n)).1 0‖ ^ 2 -
            ∫ (s : ℝ) in (0 : ℝ)..P.L₀, 1 * ‖v s‖ ^ 2 := hibp_v
      have hibp_ux' : 2 * (subintervalPair 0 P.L₀ id uxx ux).re =
          P.L₀ * ‖repFun hL₀ (deriv1H2 (domUH2 (U n))) P.L₀‖ ^ 2 -
            0 * ‖repFun hL₀ (deriv1H2 (domUH2 (U n))) 0‖ ^ 2 -
            ∫ (s : ℝ) in (0 : ℝ)..P.L₀, 1 * ‖ux s‖ ^ 2 := hibp_ux
      have hibp_z' : 2 * (subintervalPair 0 P.L₀ id (derivIntervalL 0 P.L₀ (domZH1 (U n)).1) z).re =
          P.L₀ * ‖repFun hL₀ (domZH1 (U n)).1 P.L₀‖ ^ 2 -
            0 * ‖repFun hL₀ (domZH1 (U n)).1 0‖ ^ 2 -
            ∫ (s : ℝ) in (0 : ℝ)..P.L₀, 1 * ‖z s‖ ^ 2 := hibp_z
      have hibp_yx' : 2 * (subintervalPair 0 P.L₀ id yxx yx).re =
          P.L₀ * ‖repFun hL₀ (deriv1H2 (domYH2 (U n))) P.L₀‖ ^ 2 -
            0 * ‖repFun hL₀ (deriv1H2 (domYH2 (U n))) 0‖ ^ 2 -
            ∫ (s : ℝ) in (0 : ℝ)..P.L₀, 1 * ‖yx s‖ ^ 2 := hibp_yx
      simp only [zero_mul, sub_zero] at hibp_v' hibp_ux' hibp_z' hibp_yx'
      linear_combination hibp_v' + P.a₁ * hibp_ux' + hibp_z' + hibp_yx' -
        2 * h1 - 2 * h2 + 2 * h3 + 2 * h4 - 2 * hc1 - 2 * hc2
    change ‖(∫ x in (0 : ℝ)..P.L₀, ‖v x‖ ^ 2 + P.a₁ * ‖ux x‖ ^ 2 + ‖z x‖ ^ 2 + ‖yx x‖ ^ 2) -
      P.L₀ * leftPointwiseEnergySq P (U n) P.L₀ +
      2 * (subintervalPair 0 P.L₀ id (c₁MulL P (valueIntervalL 0 P.L₀ (U n).1.y.1)) ux).re +
      2 * (subintervalPair 0 P.L₀ id (c₁MulL P (valueIntervalL 0 P.L₀ (U n).1.u.1)) yx).re‖ ≤ _
    rw [Real.norm_eq_abs, hmain]
    have hα : ‖α‖ = |μ n| ^ (-ℓ) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (h.rpow_abs_pos (-ℓ) n)]
    have hF_bd (w g : L2Interval 0 P.L₀) (hg : ‖g‖ ≤ M) :
        |2 * (α * subintervalPair 0 P.L₀ id w g).re| ≤ (2 * P.L₀ * M) * |μ n| ^ (-ℓ) * ‖w‖ := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hcs : |(α * subintervalPair 0 P.L₀ id w g).re| ≤
          |μ n| ^ (-ℓ) * (P.L₀ * (‖w‖ * M)) := by
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul, hα]
        have hp : ‖subintervalPair 0 P.L₀ id w g‖ ≤ P.L₀ * (‖w‖ * M) :=
          (norm_subintervalPair_le_norms hL₀ hL₀.le hc0 hd0 measurable_id
            hL₀.le hid_abs w g).trans <| by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_left hg (mul_nonneg hL₀.le (norm_nonneg w))
        exact mul_le_mul_of_nonneg_left hp hrpow_nn
      calc 2 * |(α * subintervalPair 0 P.L₀ id w g).re|
          ≤ 2 * (|μ n| ^ (-ℓ) * (P.L₀ * (‖w‖ * M))) := by linarith
        _ = (2 * P.L₀ * M) * |μ n| ^ (-ℓ) * ‖w‖ := by ring
    have hFux : ‖Fux‖ ≤ ‖uProjL P‖ * ‖F‖ :=
      ((norm_derivIntervalL_le 0 P.L₀ _).trans_eq
        ((Submodule.norm_coe _).trans (congrArg norm (uProjL_apply P _).symm))).trans
        ((uProjL P).le_opNorm _)
    have hFyx : ‖Fyx‖ ≤ ‖yProjL P‖ * ‖F‖ :=
      ((norm_derivIntervalL_le 0 P.L₀ _).trans_eq
        ((Submodule.norm_coe _).trans (congrArg norm (yProjL_apply P _).symm))).trans
        ((yProjL P).le_opNorm _)
    have hFv : ‖F.v‖ ≤ ‖vProjL P‖ * ‖F‖ := by
      simpa only [vProjL_apply] using (vProjL P).le_opNorm F
    have hFz : ‖F.z‖ ≤ ‖zProjL P‖ * ‖F‖ := by
      simpa only [zProjL_apply] using (zProjL P).le_opNorm F
    have hcoef_nn : 0 ≤ 2 * P.L₀ * M * |μ n| ^ (-ℓ) := by positivity
    have b1 := (hF_bd F.v ux (hM_bound n).1).trans (mul_le_mul_of_nonneg_left hFv hcoef_nn)
    have b2 := (hF_bd Fux v (hM_bound n).2.1).trans (mul_le_mul_of_nonneg_left hFux hcoef_nn)
    have b3 := (hF_bd F.z yx (hM_bound n).2.2.1).trans (mul_le_mul_of_nonneg_left hFz hcoef_nn)
    have b4 := (hF_bd Fyx z (hM_bound n).2.2.2.1).trans
      (mul_le_mul_of_nonneg_left hFyx hcoef_nn)
    have t1 := abs_add_le
      (2 * (α * subintervalPair 0 P.L₀ id F.v ux).re +
        2 * (α * subintervalPair 0 P.L₀ id Fux v).re +
        2 * (α * subintervalPair 0 P.L₀ id F.z yx).re)
      (2 * (α * subintervalPair 0 P.L₀ id Fyx z).re)
    have t2 := abs_add_le
      (2 * (α * subintervalPair 0 P.L₀ id F.v ux).re + 2 * (α * subintervalPair 0 P.L₀ id Fux v).re)
      (2 * (α * subintervalPair 0 P.L₀ id F.z yx).re)
    have t3 := abs_add_le
      (2 * (α * subintervalPair 0 P.L₀ id F.v ux).re)
      (2 * (α * subintervalPair 0 P.L₀ id Fux v).re)
    calc |2 * (α * subintervalPair 0 P.L₀ id F.v ux).re +
          2 * (α * subintervalPair 0 P.L₀ id Fux v).re +
          2 * (α * subintervalPair 0 P.L₀ id F.z yx).re +
          2 * (α * subintervalPair 0 P.L₀ id Fyx z).re|
        ≤ 2 * P.L₀ * M * |μ n| ^ (-ℓ) * (‖vProjL P‖ * ‖F‖) +
            2 * P.L₀ * M * |μ n| ^ (-ℓ) * (‖uProjL P‖ * ‖F‖) +
            2 * P.L₀ * M * |μ n| ^ (-ℓ) * (‖zProjL P‖ * ‖F‖) +
            2 * P.L₀ * M * |μ n| ^ (-ℓ) * (‖yProjL P‖ * ‖F‖) := by linarith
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

end InterfaceAndLeftHelpers

section InterfaceAndLeftEstimates
variable {P : TransmissionCoefficients} {ℓ : ℝ} {μ : ℕ → ℝ} {U : ℕ → (systemOperator P).domain}

/-- Transmission-interface energy trace asymptotic estimate at `x = L₀`
(`\label{lemme8}`, (4.61)). -/
theorem interface_trace_asymptotic (h : FreqResolventSeq P ℓ μ U) {δ : ℝ}
    (hδ : ValidCutoffStep P δ) :
    let K₁ : ℝ := (4 / |P.c₂|) * (1 + (P.β₃ - 2 * δ - P.L₀) * cutoff4DerivMax P δ)
    let K₃ : ℝ := K₁ / (P.β₁ - P.L₀)
    ∃ ε₁ ε₂ : ℕ → ℝ, (∀ n, 0 ≤ ε₁ n) ∧
      (ε₁ =o[atTop] fun n ↦ |μ n| ^ (-min (ℓ / 2) (ℓ / 4 + 1 / 2))) ∧
      Tendsto ε₂ atTop (𝓝 0) ∧
      ∀ n, leftPointwiseEnergySq P (U n) P.L₀ ≤ K₃ * |P.a₂ - 1| * |μ n| * ε₁ n + ε₂ n := by
  let K₁ : ℝ := (4 / |P.c₂|) * (1 + (P.β₃ - 2 * δ - P.L₀) * cutoff4DerivMax P δ)
  let c : ℝ := max 1 (P.a₂ / P.a₁)
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨ε₁, ε₂, hε₁_nn, hε₁_o, hε₂_t, hbd⟩ := interface_right_energy_trace_bound h hδ
  refine ⟨fun n ↦ c * ε₁ n, fun n ↦ c * ε₂ n,
    fun n ↦ mul_nonneg hc_pos.le (hε₁_nn n), hε₁_o.const_mul_left c,
    by simpa only [mul_zero] using hε₂_t.const_mul c, fun n ↦ ?_⟩
  refine (leftPointwiseEnergySq_L0_le (U n)).trans ?_
  calc c * rightPointwiseEnergySq P (U n) P.L₀
      ≤ c * (K₁ / (P.β₁ - P.L₀) * |P.a₂ - 1| * |μ n| * ε₁ n + ε₂ n) :=
        mul_le_mul_of_nonneg_left (hbd n) hc_pos.le
    _ = K₁ / (P.β₁ - P.L₀) * |P.a₂ - 1| * |μ n| * (c * ε₁ n) + c * ε₂ n := by ring

/-- Left-subinterval `(0, L₀)` energy asymptotic estimate (`\label{lemme9}`, (4.69)). -/
theorem left_subinterval_energy_asymptotic (h : FreqResolventSeq P ℓ μ U) {δ : ℝ}
    (hδ : ValidCutoffStep P δ) :
    let K₁ : ℝ := (4 / |P.c₂|) * (1 + (P.β₃ - 2 * δ - P.L₀) * cutoff4DerivMax P δ)
    let K₃ : ℝ := K₁ / (P.β₁ - P.L₀)
    ∃ ε₁ ε₂ : ℕ → ℝ, (∀ n, 0 ≤ ε₁ n) ∧
      (ε₁ =o[atTop] fun n ↦ |μ n| ^ (-min (ℓ / 2) (ℓ / 4 + 1 / 2))) ∧
      Tendsto ε₂ atTop (𝓝 0) ∧
      ∀ n,
        (∫ x in (0 : ℝ)..P.L₀, ‖(U n).1.v x‖ ^ 2 +
          P.a₁ * ‖derivIntervalL 0 P.L₀ (U n).1.u.1 x‖ ^ 2 +
          ‖(U n).1.z x‖ ^ 2 + ‖derivIntervalL 0 P.L₀ (U n).1.y.1 x‖ ^ 2) ≤
        P.L₀ * K₃ * |P.a₂ - 1| * |μ n| * ε₁ n + ε₂ n := by
  let K₁ : ℝ := (4 / |P.c₂|) * (1 + (P.β₃ - 2 * δ - P.L₀) * cutoff4DerivMax P δ)
  let K₃ : ℝ := K₁ / (P.β₁ - P.L₀)
  obtain ⟨ε₁, ε₂, hε₁_nn, hε₁_o, hε₂_t, htr⟩ := interface_trace_asymptotic h hδ
  have hid := left_subinterval_multiplier_identity h
  have hid_t : Tendsto (fun n ↦
      |(∫ x in (0 : ℝ)..P.L₀, ‖(U n).1.v x‖ ^ 2 +
          P.a₁ * ‖derivIntervalL 0 P.L₀ (U n).1.u.1 x‖ ^ 2 +
          ‖(U n).1.z x‖ ^ 2 + ‖derivIntervalL 0 P.L₀ (U n).1.y.1 x‖ ^ 2) -
        P.L₀ * leftPointwiseEnergySq P (U n) P.L₀ +
        2 * (subintervalPair 0 P.L₀ (fun x ↦ x)
          (c₁MulL P (valueIntervalL 0 P.L₀ (U n).1.y.1))
          (derivIntervalL 0 P.L₀ (U n).1.u.1)).re +
        2 * (subintervalPair 0 P.L₀ (fun x ↦ x)
          (c₁MulL P (valueIntervalL 0 P.L₀ (U n).1.u.1))
          (derivIntervalL 0 P.L₀ (U n).1.y.1)).re|) atTop (𝓝 0) :=
    h.tendsto_zero_of_isLittleO_rpow_nonpos (neg_nonpos.mpr h.nonneg_ord)
      (by simpa [isLittleO_norm_left] using hid)
  have hc₁_t := (left_subinterval_c₁_cross_tendsto h).const_mul (2 : ℝ)
  let rem : ℕ → ℝ := fun n ↦
    P.L₀ * ε₂ n +
      |(∫ x in (0 : ℝ)..P.L₀, ‖(U n).1.v x‖ ^ 2 +
          P.a₁ * ‖derivIntervalL 0 P.L₀ (U n).1.u.1 x‖ ^ 2 +
          ‖(U n).1.z x‖ ^ 2 + ‖derivIntervalL 0 P.L₀ (U n).1.y.1 x‖ ^ 2) -
        P.L₀ * leftPointwiseEnergySq P (U n) P.L₀ +
        2 * (subintervalPair 0 P.L₀ (fun x ↦ x)
          (c₁MulL P (valueIntervalL 0 P.L₀ (U n).1.y.1))
          (derivIntervalL 0 P.L₀ (U n).1.u.1)).re +
        2 * (subintervalPair 0 P.L₀ (fun x ↦ x)
          (c₁MulL P (valueIntervalL 0 P.L₀ (U n).1.u.1))
          (derivIntervalL 0 P.L₀ (U n).1.y.1)).re| +
      2 * (|(subintervalPair 0 P.L₀ (fun x ↦ x)
          (c₁MulL P (valueIntervalL 0 P.L₀ (U n).1.y.1))
          (derivIntervalL 0 P.L₀ (U n).1.u.1)).re| +
        |(subintervalPair 0 P.L₀ (fun x ↦ x)
          (c₁MulL P (valueIntervalL 0 P.L₀ (U n).1.u.1))
          (derivIntervalL 0 P.L₀ (U n).1.y.1)).re|)
  refine ⟨ε₁, rem, hε₁_nn, hε₁_o, ?_, fun n ↦ ?_⟩
  · simpa only [mul_zero, add_zero] using ((hε₂_t.const_mul P.L₀).add hid_t).add hc₁_t
  · have htr' := mul_le_mul_of_nonneg_left (htr n) P.L₀_pos.le
    have h1 := le_abs_self
      ((∫ x in (0 : ℝ)..P.L₀, ‖(U n).1.v x‖ ^ 2 +
          P.a₁ * ‖derivIntervalL 0 P.L₀ (U n).1.u.1 x‖ ^ 2 +
          ‖(U n).1.z x‖ ^ 2 + ‖derivIntervalL 0 P.L₀ (U n).1.y.1 x‖ ^ 2) -
        P.L₀ * leftPointwiseEnergySq P (U n) P.L₀ +
        2 * (subintervalPair 0 P.L₀ (fun x ↦ x)
          (c₁MulL P (valueIntervalL 0 P.L₀ (U n).1.y.1))
          (derivIntervalL 0 P.L₀ (U n).1.u.1)).re +
        2 * (subintervalPair 0 P.L₀ (fun x ↦ x)
          (c₁MulL P (valueIntervalL 0 P.L₀ (U n).1.u.1))
          (derivIntervalL 0 P.L₀ (U n).1.y.1)).re)
    have h2 := neg_le_abs
      (subintervalPair 0 P.L₀ (fun x ↦ x)
        (c₁MulL P (valueIntervalL 0 P.L₀ (U n).1.y.1))
        (derivIntervalL 0 P.L₀ (U n).1.u.1)).re
    have h3 := neg_le_abs
      (subintervalPair 0 P.L₀ (fun x ↦ x)
        (c₁MulL P (valueIntervalL 0 P.L₀ (U n).1.u.1))
        (derivIntervalL 0 P.L₀ (U n).1.y.1)).re
    dsimp only [rem, K₃, K₁] at htr' ⊢
    linarith

end InterfaceAndLeftEstimates

end Papers.arxiv_2310_08290
end
