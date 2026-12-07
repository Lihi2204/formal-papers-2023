module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doseon Kim, Sungyoon Cho, Wonjae Shin,
   Jeonghun Park, Dong Ku Kim, "Distributed Precoding for Satellite-Terrestrial Integrated
   Networks Without Sharing CSIT: A Rate-Splitting Approach", arXiv:2309.06325 (v4),
   https://arxiv.org/abs/2309.06325. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2309_06325.StackedDefs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2309_06325.BlockDiagonal

/-!
# High-SNR Decoupling, Distributed Separability, and Report Mechanisms (`arXiv:2309.06325v4`)

High-SNR lower bound and asymptotic tightness for step `(a)` of Eq. (32), Fubini + Jensen
decoupling on product probability spaces for private and common streams (Eqs. (32)–(39)), both
for fixed precoders and channel-dependent local precoders `(f̄(ω₂), v̄(ω₁))`, exact `ε_hat`
IUI-restoration identity, additive separability of distributed Problem `P₂`, ray scale invariance
properties (Section III-B), and Average / Instantaneous / Zero interference report mechanisms
(Remark 5) in `arXiv:2309.06325v4` under standard Lean axioms.

## Main declarations

- **High-SNR bound & convexity**: `highSnr_logb_lower_bound`, `highSnr_logb_gap_eq`,
  `tendsto_highSnr_gap_zero`, `convexOn_neg_logb_add`, `convexOn_logb_div_add`,
  `convexOn_logb_one_add_div_add`
- **Ergodic decoupling & IUI restoration (Eqs. (32)–(39))**:
  `privateTu_ergodic_jensen_decoupling_channelDep`, `privateTu_ergodic_jensen_decoupling`,
  `private_sum_decoupled_identity`, `ergodic_private_sum_ge_decoupled_channelDep`,
  `ergodic_private_sum_ge_decoupled`, `commonTu_ergodic_jensen_decoupling_channelDep`,
  `commonTu_ergodic_jensen_decoupling`
- **Problem `P₂` additive separability & scaling**: `distributedSatObjP2`,
  `distributedBsObjP2`, `distributedObjP2_eq_add`, `decoupledGammaCommonTu_smul`,
  `decoupledGammaPrivateTu_smul`, `decoupledGammaPrivateSu_not_scale_invariant`
- **Remark 5 interference report mechanisms**: `avgReportEps`, `avgReportEpsHat`,
  `avgReportOmega`, `instReportEps`, `instReportEpsHat`, `instReportOmega`, `zeroReportEps`,
  `zeroReportEpsHat`, `zeroReportOmega`, `decoupledGammaCommonTu_instReport_eq`,
  `private_sum_instReport_le_stacked`, `decoupledGammaCommonTu_antitone_omega`,
  `decoupledGammaPrivateSu_antitone_eps`, `decoupledGammaPrivateSu_monotone_epsHat`

## Source correspondence

- `main.tex` (`arXiv:2309.06325v4`), Section III-B (lines 631–773, Eqs. (32)–(41)) and Remark 5
  (lines 830–884).

## Formalization Notes

In Section III-B (line 767), the claim that unit-sphere constraints `‖f̄‖² = 1` and `‖v̄‖² = 1` can
be omitted without changing `P₂` holds for `decoupledGammaCommonTu`, `decoupledGammaPrivateTu`, and
`stackedRateCommonSu` (`decoupledGammaCommonTu_smul`, `decoupledGammaPrivateTu_smul`), while for
`K_t ≥ 1` `decoupledGammaPrivateSu` fails degree-0 homogeneity unless the leakage factors are
ray-normalized (`decoupledGammaPrivateSu_not_scale_invariant`).
-/

public section

namespace Papers.arxiv_2309_06325

open Filter Finset Matrix MeasureTheory
open scoped ComplexOrder Kronecker Topology

/-! ### 1. High-SNR Lower Bound, Asymptotic Tightness & Convexity Lemmas -/

/-- Step `(a)` of Eq. (32) (line 637) is a rigorous lower bound:
for `0 < S` and `0 < D`, `log₂(S / D) ≤ log₂((S + D) / D)`. -/
theorem highSnr_logb_lower_bound {S D : ℝ} (hS : 0 < S) (hD : 0 < D) :
    Real.logb 2 (S / D) ≤ Real.logb 2 ((S + D) / D) :=
  Real.logb_le_logb_of_le one_lt_two (div_pos hS hD)
    (div_le_div_of_nonneg_right (by linarith) hD.le)

/-- Exact nonnegative high-SNR approximation gap in step `(a)` of Eq. (32):
`log₂((S + D) / D) - log₂(S / D) = log₂(1 + D / S) ≥ 0`. -/
theorem highSnr_logb_gap_eq {S D : ℝ} (hS : 0 < S) (hD : 0 < D) :
    Real.logb 2 ((S + D) / D) - Real.logb 2 (S / D) = Real.logb 2 (1 + D / S) ∧
      0 ≤ Real.logb 2 (1 + D / S) := by
  have hSD : S / D ≠ 0 := (div_pos hS hD).ne'
  have hSD1 : (S + D) / D ≠ 0 := (div_pos (by linarith) hD).ne'
  have hdiv : ((S + D) / D) / (S / D) = 1 + D / S := by
    field_simp [hS.ne', hD.ne']
  rw [← Real.logb_div hSD1 hSD, hdiv]
  exact ⟨rfl, Real.logb_nonneg one_lt_two (by linarith [div_pos hD hS])⟩

/-- Asymptotic tightness of step `(a)` of Eq. (32): as `snr → +∞`, the high-SNR gap
`log₂((snr + 1) / 1) - log₂(snr / 1)` tends to `0`. -/
theorem tendsto_highSnr_gap_zero :
    Tendsto (fun snr : ℝ ↦ Real.logb 2 ((snr + 1) / 1) - Real.logb 2 (snr / 1))
      atTop (nhds 0) := by
  have hev : (fun snr : ℝ ↦ Real.logb 2 ((snr + 1) / 1) - Real.logb 2 (snr / 1)) =ᶠ[atTop]
      fun snr : ℝ ↦ Real.log (1 + 1 / snr) / Real.log 2 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with snr hsnr
    rw [(highSnr_logb_gap_eq hsnr zero_lt_one).1, Real.logb]
  refine Tendsto.congr' hev.symm ?_
  have h1 : Tendsto (fun snr : ℝ ↦ 1 + (1 : ℝ) / snr) atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
  have h2 : Tendsto (fun snr : ℝ ↦ Real.log (1 + 1 / snr)) atTop (nhds (Real.log 1)) := by
    have h1' : Tendsto (fun snr : ℝ ↦ 1 + (1 : ℝ) / snr) atTop (nhds 1) := by simpa using h1
    exact (Real.continuousAt_log one_ne_zero).tendsto.comp h1'
  simpa [Real.log_one, zero_div] using h2.div_const (Real.log 2)

/-- Continuity of `x ↦ -Real.logb 2 (x + b)` on `[c, ∞)` when `0 < c + b`. -/
theorem continuousOn_neg_logb_add {c b : ℝ} (hcb : 0 < c + b) :
    ContinuousOn (fun x : ℝ ↦ -Real.logb 2 (x + b)) (Set.Ici c) := by
  have hinner : ContinuousOn (fun x : ℝ ↦ x + b) (Set.Ici c) :=
    continuousOn_id.add continuousOn_const
  have hlog : ContinuousOn Real.log (Set.Ioi 0) :=
    fun x hx ↦ (Real.continuousAt_log (Set.mem_Ioi.mp hx).ne').continuousWithinAt
  have hmaps : Set.MapsTo (fun x : ℝ ↦ x + b) (Set.Ici c) (Set.Ioi 0) := fun x hx ↦
    Set.mem_Ioi.mpr (by linarith [Set.mem_Ici.mp hx])
  have hc : ContinuousOn (fun x : ℝ ↦ Real.log (x + b) / Real.log 2) (Set.Ici c) :=
    (hlog.comp hinner hmaps).div_const _
  simpa [Real.logb] using hc.neg

/-- Convexity of `x ↦ -Real.logb 2 (x + b)` on `[c, ∞)` when `0 < c + b`. -/
theorem convexOn_neg_logb_add {c b : ℝ} (hcb : 0 < c + b) :
    ConvexOn ℝ (Set.Ici c) (fun x : ℝ ↦ -Real.logb 2 (x + b)) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici c) (continuousOn_neg_logb_add hcb)
    (f' := fun x ↦ -(x + b)⁻¹ * (Real.log 2)⁻¹)
    (f'' := fun x ↦ ((x + b) ^ 2)⁻¹ * (Real.log 2)⁻¹) ?_ ?_ ?_
  · intro x hx
    rw [interior_Ici] at hx
    have hxb : 0 < x + b := by linarith [Set.mem_Ioi.mp hx]
    have hd1 : HasDerivAt (fun y : ℝ ↦ Real.log (y + b)) (x + b)⁻¹ x := by
      have hc1 : HasDerivAt (fun y : ℝ ↦ y + b) 1 x := (hasDerivAt_id x).add_const b
      simpa [Function.comp_def] using (Real.hasDerivAt_log hxb.ne').comp x hc1
    have hd : HasDerivAt (-fun y : ℝ ↦ Real.logb 2 (y + b)) (-(x + b)⁻¹ * (Real.log 2)⁻¹) x := by
      simpa [Real.logb, div_eq_mul_inv] using (hd1.mul_const (Real.log 2)⁻¹).neg
    exact hd.hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hxb : 0 < x + b := by linarith [Set.mem_Ioi.mp hx]
    have hc1 : HasDerivAt (fun y : ℝ ↦ y + b) 1 x := (hasDerivAt_id x).add_const b
    have hd1 : HasDerivAt (fun y : ℝ ↦ (y + b)⁻¹) (-((x + b) ^ 2)⁻¹) x := by
      simpa [Function.comp_def] using (hasDerivAt_inv hxb.ne').comp x hc1
    exact (((hd1.neg).mul_const (Real.log 2)⁻¹).congr_deriv (by ring)).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hxb : 0 < x + b := by linarith [Set.mem_Ioi.mp hx]
    exact mul_nonneg (inv_nonneg.mpr (sq_nonneg _))
      (inv_nonneg.mpr (Real.log_pos one_lt_two).le)

/-- Continuity of `x ↦ Real.logb 2 (S / (x + C))` on `[c, ∞)` for `0 < S`, `0 < c + C`. -/
theorem continuousOn_logb_div_add {S C c : ℝ} (hS : 0 < S) (hcC : 0 < c + C) :
    ContinuousOn (fun x : ℝ ↦ Real.logb 2 (S / (x + C))) (Set.Ici c) := by
  have heq : Set.EqOn (fun x : ℝ ↦ Real.logb 2 (S / (x + C)))
      (fun x : ℝ ↦ Real.logb 2 S + -Real.logb 2 (x + C)) (Set.Ici c) := fun x hx ↦ by
    have hxC : 0 < x + C := by linarith [Set.mem_Ici.mp hx]
    dsimp only; rw [Real.logb_div hS.ne' hxC.ne', sub_eq_add_neg]
  exact (continuousOn_const.add (continuousOn_neg_logb_add hcC)).congr heq

/-- Convexity of `x ↦ Real.logb 2 (S / (x + C))` on `[c, ∞)` for `0 < S` and `0 < c + C`,
used in step `(b)` of Eq. (32). -/
theorem convexOn_logb_div_add {S C c : ℝ} (hS : 0 < S) (hcC : 0 < c + C) :
    ConvexOn ℝ (Set.Ici c) (fun x : ℝ ↦ Real.logb 2 (S / (x + C))) := by
  have heq : Set.EqOn (fun x : ℝ ↦ Real.logb 2 (S / (x + C)))
      (fun x : ℝ ↦ Real.logb 2 S + -Real.logb 2 (x + C)) (Set.Ici c) := fun x hx ↦ by
    have hxC : 0 < x + C := by linarith [Set.mem_Ici.mp hx]
    dsimp only; rw [Real.logb_div hS.ne' hxC.ne', sub_eq_add_neg]
  exact ((convexOn_const (Real.logb 2 S) (convex_Ici c)).add
    (convexOn_neg_logb_add hcC)).congr heq.symm

/-- Continuity of `x ↦ Real.logb 2 (1 + S / (x + C))` on `[c, ∞)` for `0 ≤ S`, `0 < c + C`. -/
theorem continuousOn_logb_one_add_div_add {S C c : ℝ} (hS : 0 ≤ S) (hcC : 0 < c + C) :
    ContinuousOn (fun x : ℝ ↦ Real.logb 2 (1 + S / (x + C))) (Set.Ici c) := by
  have hinner : ContinuousOn (fun x : ℝ ↦ 1 + S / (x + C)) (Set.Ici c) :=
    continuousOn_const.add (continuousOn_const.div (continuousOn_id.add continuousOn_const)
      fun x hx ↦ (by linarith [Set.mem_Ici.mp hx] : 0 < x + C).ne')
  have hlog : ContinuousOn Real.log (Set.Ioi 0) :=
    fun x hx ↦ (Real.continuousAt_log (Set.mem_Ioi.mp hx).ne').continuousWithinAt
  have hmaps : Set.MapsTo (fun x : ℝ ↦ 1 + S / (x + C)) (Set.Ici c) (Set.Ioi 0) :=
    fun x hx ↦ by
      have hxC : 0 < x + C := by linarith [Set.mem_Ici.mp hx]
      exact Set.mem_Ioi.mpr (by positivity)
  simpa only [Real.logb, Function.comp_def] using (hlog.comp hinner hmaps).div_const (Real.log 2)

/-- Convexity of `x ↦ Real.logb 2 (1 + S / (x + C))` on `[c, ∞)` for `0 ≤ S` and `0 < c + C`,
used in step `(a)` of Eq. (38). -/
theorem convexOn_logb_one_add_div_add {S C c : ℝ} (hS : 0 ≤ S) (hcC : 0 < c + C) :
    ConvexOn ℝ (Set.Ici c) (fun x : ℝ ↦ Real.logb 2 (1 + S / (x + C))) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici c)
    (continuousOn_logb_one_add_div_add hS hcC)
    (f' := fun x ↦ ((x + C + S)⁻¹ - (x + C)⁻¹) * (Real.log 2)⁻¹)
    (f'' := fun x ↦ (((x + C) ^ 2)⁻¹ - ((x + C + S) ^ 2)⁻¹) * (Real.log 2)⁻¹) ?_ ?_ ?_
  · intro x hx
    rw [interior_Ici] at hx
    have hxC : 0 < x + C := by linarith [Set.mem_Ioi.mp hx]
    have hxCS : 0 < x + C + S := by linarith
    have hev : (fun y : ℝ ↦ Real.logb 2 (1 + S / (y + C))) =ᶠ[𝓝 x]
        fun y : ℝ ↦ (Real.log (y + C + S) - Real.log (y + C)) * (Real.log 2)⁻¹ := by
      have hopen : IsOpen {y : ℝ | 0 < y + C} :=
        isOpen_lt continuous_const (continuous_id.add continuous_const)
      filter_upwards [hopen.mem_nhds hxC] with y hy
      have hyC : 0 < y + C := hy
      have hyCS : 0 < y + C + S := by linarith
      rw [Real.logb, div_eq_mul_inv, one_add_div hyC.ne', Real.log_div hyCS.ne' hyC.ne']
    have hc1 : HasDerivAt (fun y : ℝ ↦ y + C + S) 1 x := ((hasDerivAt_id x).add_const C).add_const S
    have hc2 : HasDerivAt (fun y : ℝ ↦ y + C) 1 x := (hasDerivAt_id x).add_const C
    have hd1 : HasDerivAt (fun y : ℝ ↦ Real.log (y + C + S)) (x + C + S)⁻¹ x := by
      simpa [Function.comp_def] using (Real.hasDerivAt_log hxCS.ne').comp x hc1
    have hd2 : HasDerivAt (fun y : ℝ ↦ Real.log (y + C)) (x + C)⁻¹ x := by
      simpa [Function.comp_def] using (Real.hasDerivAt_log hxC.ne').comp x hc2
    exact (((hd1.sub hd2).mul_const (Real.log 2)⁻¹).congr_of_eventuallyEq hev).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hxC : 0 < x + C := by linarith [Set.mem_Ioi.mp hx]
    have hxCS : 0 < x + C + S := by linarith
    have hc1 : HasDerivAt (fun y : ℝ ↦ y + C + S) 1 x := ((hasDerivAt_id x).add_const C).add_const S
    have hc2 : HasDerivAt (fun y : ℝ ↦ y + C) 1 x := (hasDerivAt_id x).add_const C
    have hd1 : HasDerivAt (fun y : ℝ ↦ (y + C + S)⁻¹) (-((x + C + S) ^ 2)⁻¹) x := by
      simpa [Function.comp_def] using (hasDerivAt_inv hxCS.ne').comp x hc1
    have hd2 : HasDerivAt (fun y : ℝ ↦ (y + C)⁻¹) (-((x + C) ^ 2)⁻¹) x := by
      simpa [Function.comp_def] using (hasDerivAt_inv hxC.ne').comp x hc2
    exact (((hd1.sub hd2).mul_const (Real.log 2)⁻¹).congr_deriv (by ring)).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hxC : 0 < x + C := by linarith [Set.mem_Ioi.mp hx]
    have hpow : (x + C) ^ 2 ≤ (x + C + S) ^ 2 := by nlinarith
    have hinv : ((x + C + S) ^ 2)⁻¹ ≤ ((x + C) ^ 2)⁻¹ := inv_anti₀ (sq_pos_of_pos hxC) hpow
    exact mul_nonneg (sub_nonneg.mpr hinv) (inv_nonneg.mpr (Real.log_pos one_lt_two).le)

/-! ### 2. Product-Space Fubini + Jensen Decoupling & `ε_hat` Restoration (Eqs. (32)–(39)) -/

/-- Private-stream Fubini + Jensen decoupling on product probability space `μ_bs.prod μ_sat` for
channel-dependent local precoders `f_bar : Ω_sat → ...` and `v_bar : Ω_bs → ...`
(Eq. (32) step `(b)`, lines 635–640). -/
theorem privateTu_ergodic_jensen_decoupling_channelDep {Ω_bs Ω_sat M N : Type*}
    [MeasurableSpace Ω_bs] [MeasurableSpace Ω_sat]
    {μ_bs : Measure Ω_bs} {μ_sat : Measure Ω_sat}
    [IsProbabilityMeasure μ_bs] [IsProbabilityMeasure μ_sat]
    [Fintype M] [DecidableEq M] [Fintype N] {K_s K_t : ℕ}
    (S_bs U_bs : Ω_bs → Matrix (Fin K_t × N) (Fin K_t × N) ℂ)
    (C_bs : Ω_sat → Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ)
    (f_bar : Ω_sat → Fin (K_s + 1) × M → ℂ) (v_bar : Ω_bs → Fin K_t × N → ℂ)
    (hf : ∀ ω₂, normSqVec (f_bar ω₂) = 1)
    {c_U : ℝ} (hcU : 0 < c_U)
    (hS_pos : ∀ᵐ ω₁ ∂μ_bs, 0 < hermitianQuadForm (S_bs ω₁) (v_bar ω₁))
    (hU_ge : ∀ ω₁, c_U ≤ hermitianQuadForm (U_bs ω₁) (v_bar ω₁))
    (hC_nonneg : ∀ ω₂, 0 ≤ hermitianQuadForm (C_bs ω₂) (f_bar ω₂))
    (hU_int : Integrable (fun ω₁ ↦ hermitianQuadForm (U_bs ω₁) (v_bar ω₁)) μ_bs)
    (hLogS_int : Integrable
      (fun ω₁ ↦ Real.logb 2 (hermitianQuadForm (S_bs ω₁) (v_bar ω₁))) μ_bs)
    (hLHS_int : Integrable (fun p : Ω_bs × Ω_sat ↦
      Real.logb 2 ((hermitianQuadForm (S_bs p.1) (v_bar p.1) +
        hermitianQuadForm (U_bs p.1) (v_bar p.1) +
        hermitianQuadForm (C_bs p.2) (f_bar p.2)) /
        (hermitianQuadForm (U_bs p.1) (v_bar p.1) +
          hermitianQuadForm (C_bs p.2) (f_bar p.2))))
      (μ_bs.prod μ_sat))
    (hMid_int : Integrable (fun p : Ω_bs × Ω_sat ↦
      Real.logb 2 (hermitianQuadForm (S_bs p.1) (v_bar p.1) /
        (hermitianQuadForm (U_bs p.1) (v_bar p.1) +
          hermitianQuadForm (C_bs p.2) (f_bar p.2))))
      (μ_bs.prod μ_sat))
    (hRHS_int : Integrable (fun p : Ω_bs × Ω_sat ↦
      Real.logb 2 (hermitianQuadForm (S_bs p.1) (v_bar p.1) /
        hermitianQuadForm (C_bs p.2 +
          ((∫ ω₁, hermitianQuadForm (U_bs ω₁) (v_bar ω₁) ∂μ_bs : ℝ) : ℂ) •
            (1 : Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ)) (f_bar p.2)))
      (μ_bs.prod μ_sat)) :
    ∫ p : Ω_bs × Ω_sat,
        Real.logb 2 (hermitianQuadForm (S_bs p.1) (v_bar p.1) /
          hermitianQuadForm (C_bs p.2 +
            ((∫ ω₁, hermitianQuadForm (U_bs ω₁) (v_bar ω₁) ∂μ_bs : ℝ) : ℂ) •
              (1 : Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ)) (f_bar p.2))
        ∂(μ_bs.prod μ_sat) ≤
      ∫ p : Ω_bs × Ω_sat,
        Real.logb 2 ((hermitianQuadForm (S_bs p.1) (v_bar p.1) +
          hermitianQuadForm (U_bs p.1) (v_bar p.1) +
          hermitianQuadForm (C_bs p.2) (f_bar p.2)) /
          (hermitianQuadForm (U_bs p.1) (v_bar p.1) +
            hermitianQuadForm (C_bs p.2) (f_bar p.2)))
        ∂(μ_bs.prod μ_sat) := by
  let ε_k : ℝ := ∫ ω₁, hermitianQuadForm (U_bs ω₁) (v_bar ω₁) ∂μ_bs
  have hS_prod : ∀ᵐ p : Ω_bs × Ω_sat ∂(μ_bs.prod μ_sat),
      0 < hermitianQuadForm (S_bs p.1) (v_bar p.1) :=
    Measure.quasiMeasurePreserving_fst.ae hS_pos
  have hStepA : ∫ p : Ω_bs × Ω_sat,
      Real.logb 2 (hermitianQuadForm (S_bs p.1) (v_bar p.1) /
        (hermitianQuadForm (U_bs p.1) (v_bar p.1) +
          hermitianQuadForm (C_bs p.2) (f_bar p.2)))
      ∂(μ_bs.prod μ_sat) ≤
      ∫ p : Ω_bs × Ω_sat,
        Real.logb 2 ((hermitianQuadForm (S_bs p.1) (v_bar p.1) +
          hermitianQuadForm (U_bs p.1) (v_bar p.1) +
          hermitianQuadForm (C_bs p.2) (f_bar p.2)) /
          (hermitianQuadForm (U_bs p.1) (v_bar p.1) +
            hermitianQuadForm (C_bs p.2) (f_bar p.2))) ∂(μ_bs.prod μ_sat) := by
    refine integral_mono_ae hMid_int hLHS_int ?_
    filter_upwards [hS_prod] with p hS
    have hD : 0 < hermitianQuadForm (U_bs p.1) (v_bar p.1) +
        hermitianQuadForm (C_bs p.2) (f_bar p.2) :=
      add_pos_of_pos_of_nonneg (lt_of_lt_of_le hcU (hU_ge p.1)) (hC_nonneg p.2)
    simpa only [add_assoc] using highSnr_logb_lower_bound hS hD
  have hEps_eq : ∀ ω₂, hermitianQuadForm (C_bs ω₂ +
      ((ε_k : ℝ) : ℂ) • (1 : Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ)) (f_bar ω₂) =
      ε_k + hermitianQuadForm (C_bs ω₂) (f_bar ω₂) := fun ω₂ ↦ by
    rw [hermitianQuadForm_add, hermitianQuadForm_ofReal_smul, hermitianQuadForm_one, hf ω₂,
      mul_one, add_comm]
  have hRHS_eq : ∫ p : Ω_bs × Ω_sat,
      Real.logb 2 (hermitianQuadForm (S_bs p.1) (v_bar p.1) /
        hermitianQuadForm (C_bs p.2 +
          ((ε_k : ℝ) : ℂ) • (1 : Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ)) (f_bar p.2))
      ∂(μ_bs.prod μ_sat) =
      ∫ p : Ω_bs × Ω_sat,
        Real.logb 2 (hermitianQuadForm (S_bs p.1) (v_bar p.1) /
          (ε_k + hermitianQuadForm (C_bs p.2) (f_bar p.2))) ∂(μ_bs.prod μ_sat) := by
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_); dsimp only [ε_k]; rw [hEps_eq p.2]
  have hRHS_int' : Integrable (fun p : Ω_bs × Ω_sat ↦
      Real.logb 2 (hermitianQuadForm (S_bs p.1) (v_bar p.1) /
        (ε_k + hermitianQuadForm (C_bs p.2) (f_bar p.2)))) (μ_bs.prod μ_sat) := by
    refine hRHS_int.congr (ae_of_all _ fun p ↦ ?_); dsimp only [ε_k]; rw [hEps_eq p.2]
  have hεk_ge : c_U ≤ ε_k := by
    have h : ∫ _ : Ω_bs, c_U ∂μ_bs ≤ ∫ ω₁, hermitianQuadForm (U_bs ω₁) (v_bar ω₁) ∂μ_bs :=
      integral_mono (integrable_const c_U) hU_int hU_ge
    simpa [ε_k] using h
  have hLogS_prod : Integrable (fun p : Ω_bs × Ω_sat ↦
      Real.logb 2 (hermitianQuadForm (S_bs p.1) (v_bar p.1))) (μ_bs.prod μ_sat) :=
    hLogS_int.comp_fst (ν := μ_sat)
  have hNegMid_int : Integrable (fun p : Ω_bs × Ω_sat ↦
      -Real.logb 2 (hermitianQuadForm (U_bs p.1) (v_bar p.1) +
        hermitianQuadForm (C_bs p.2) (f_bar p.2))) (μ_bs.prod μ_sat) := by
    refine (hMid_int.sub hLogS_prod).congr ?_
    filter_upwards [hS_prod] with p hS
    have hD := (add_pos_of_pos_of_nonneg (lt_of_lt_of_le hcU (hU_ge p.1)) (hC_nonneg p.2)).ne'
    dsimp only [Pi.sub_apply]; rw [Real.logb_div hS.ne' hD]; ring
  have hNegRHS_int : Integrable (fun p : Ω_bs × Ω_sat ↦
      -Real.logb 2 (ε_k + hermitianQuadForm (C_bs p.2) (f_bar p.2))) (μ_bs.prod μ_sat) := by
    refine (hRHS_int'.sub hLogS_prod).congr ?_
    filter_upwards [hS_prod] with p hS
    have hD := (add_pos_of_pos_of_nonneg (lt_of_lt_of_le hcU hεk_ge) (hC_nonneg p.2)).ne'
    dsimp only [Pi.sub_apply]; rw [Real.logb_div hS.ne' hD]; ring
  have hNegStep : ∫ p : Ω_bs × Ω_sat,
      -Real.logb 2 (ε_k + hermitianQuadForm (C_bs p.2) (f_bar p.2)) ∂(μ_bs.prod μ_sat) ≤
      ∫ p : Ω_bs × Ω_sat, -Real.logb 2 (hermitianQuadForm (U_bs p.1) (v_bar p.1) +
        hermitianQuadForm (C_bs p.2) (f_bar p.2)) ∂(μ_bs.prod μ_sat) := by
    rw [integral_prod_symm _ hNegRHS_int, integral_prod_symm _ hNegMid_int]
    refine integral_mono_ae hNegRHS_int.integral_prod_right hNegMid_int.integral_prod_right ?_
    filter_upwards [hNegMid_int.prod_left_ae] with ω₂ hω₂
    have hcC : 0 < c_U + hermitianQuadForm (C_bs ω₂) (f_bar ω₂) :=
      add_pos_of_pos_of_nonneg hcU (hC_nonneg ω₂)
    simpa [Function.comp_def, ε_k] using (convexOn_neg_logb_add
      (b := hermitianQuadForm (C_bs ω₂) (f_bar ω₂)) hcC).map_integral_le
      (continuousOn_neg_logb_add hcC) isClosed_Ici (ae_of_all μ_bs hU_ge) hU_int hω₂
  have hStepB : ∫ p : Ω_bs × Ω_sat,
      Real.logb 2 (hermitianQuadForm (S_bs p.1) (v_bar p.1) /
        hermitianQuadForm (C_bs p.2 +
          ((ε_k : ℝ) : ℂ) • (1 : Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ)) (f_bar p.2))
      ∂(μ_bs.prod μ_sat) ≤
      ∫ p : Ω_bs × Ω_sat,
        Real.logb 2 (hermitianQuadForm (S_bs p.1) (v_bar p.1) /
          (hermitianQuadForm (U_bs p.1) (v_bar p.1) +
            hermitianQuadForm (C_bs p.2) (f_bar p.2))) ∂(μ_bs.prod μ_sat) := by
    rw [hRHS_eq]
    have h1 : ∫ p : Ω_bs × Ω_sat, Real.logb 2 (hermitianQuadForm (S_bs p.1) (v_bar p.1) /
        (ε_k + hermitianQuadForm (C_bs p.2) (f_bar p.2))) ∂(μ_bs.prod μ_sat) =
        ∫ p : Ω_bs × Ω_sat, Real.logb 2 (hermitianQuadForm (S_bs p.1) (v_bar p.1)) +
          (-Real.logb 2 (ε_k + hermitianQuadForm (C_bs p.2) (f_bar p.2))) ∂(μ_bs.prod μ_sat) := by
      refine integral_congr_ae ?_; filter_upwards [hS_prod] with p hS
      have hD := (add_pos_of_pos_of_nonneg (lt_of_lt_of_le hcU hεk_ge) (hC_nonneg p.2)).ne'
      rw [Real.logb_div hS.ne' hD, sub_eq_add_neg]
    have h2 : ∫ p : Ω_bs × Ω_sat, Real.logb 2 (hermitianQuadForm (S_bs p.1) (v_bar p.1) /
        (hermitianQuadForm (U_bs p.1) (v_bar p.1) + hermitianQuadForm (C_bs p.2) (f_bar p.2)))
        ∂(μ_bs.prod μ_sat) =
        ∫ p : Ω_bs × Ω_sat, Real.logb 2 (hermitianQuadForm (S_bs p.1) (v_bar p.1)) +
          (-Real.logb 2 (hermitianQuadForm (U_bs p.1) (v_bar p.1) +
            hermitianQuadForm (C_bs p.2) (f_bar p.2))) ∂(μ_bs.prod μ_sat) := by
      refine integral_congr_ae ?_; filter_upwards [hS_prod] with p hS
      have hD := (add_pos_of_pos_of_nonneg (lt_of_lt_of_le hcU (hU_ge p.1)) (hC_nonneg p.2)).ne'
      rw [Real.logb_div hS.ne' hD, sub_eq_add_neg]
    rw [h1, h2, integral_add hLogS_prod hNegRHS_int, integral_add hLogS_prod hNegMid_int]
    linarith [hNegStep]
  exact hStepB.trans hStepA

/-- Private-stream Fubini + Jensen decoupling on product probability space `μ_bs.prod μ_sat`
for fixed unit precoders `(f_bar, v_bar)` (Eq. (32) step `(b)`, lines 635–640). -/
theorem privateTu_ergodic_jensen_decoupling {Ω_bs Ω_sat M N : Type*}
    [MeasurableSpace Ω_bs] [MeasurableSpace Ω_sat]
    {μ_bs : Measure Ω_bs} {μ_sat : Measure Ω_sat}
    [IsProbabilityMeasure μ_bs] [IsProbabilityMeasure μ_sat]
    [Fintype M] [DecidableEq M] [Fintype N] {K_s K_t : ℕ}
    (S_bs U_bs : Ω_bs → Matrix (Fin K_t × N) (Fin K_t × N) ℂ)
    (C_bs : Ω_sat → Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ)
    (f_bar : Fin (K_s + 1) × M → ℂ) (v_bar : Fin K_t × N → ℂ)
    (hf : normSqVec f_bar = 1)
    {c_U : ℝ} (hcU : 0 < c_U)
    (hS_pos : ∀ᵐ ω₁ ∂μ_bs, 0 < hermitianQuadForm (S_bs ω₁) v_bar)
    (hU_ge : ∀ ω₁, c_U ≤ hermitianQuadForm (U_bs ω₁) v_bar)
    (hC_nonneg : ∀ ω₂, 0 ≤ hermitianQuadForm (C_bs ω₂) f_bar)
    (hU_int : Integrable (fun ω₁ ↦ hermitianQuadForm (U_bs ω₁) v_bar) μ_bs)
    (hLogS_int : Integrable (fun ω₁ ↦ Real.logb 2 (hermitianQuadForm (S_bs ω₁) v_bar)) μ_bs)
    (hLHS_int : Integrable (fun p : Ω_bs × Ω_sat ↦
      Real.logb 2 ((hermitianQuadForm (S_bs p.1) v_bar + hermitianQuadForm (U_bs p.1) v_bar +
        hermitianQuadForm (C_bs p.2) f_bar) /
        (hermitianQuadForm (U_bs p.1) v_bar + hermitianQuadForm (C_bs p.2) f_bar)))
      (μ_bs.prod μ_sat))
    (hMid_int : Integrable (fun p : Ω_bs × Ω_sat ↦
      Real.logb 2 (hermitianQuadForm (S_bs p.1) v_bar /
        (hermitianQuadForm (U_bs p.1) v_bar + hermitianQuadForm (C_bs p.2) f_bar)))
      (μ_bs.prod μ_sat))
    (hRHS_int : Integrable (fun p : Ω_bs × Ω_sat ↦
      Real.logb 2 (hermitianQuadForm (S_bs p.1) v_bar /
        hermitianQuadForm (C_bs p.2 +
          ((∫ ω₁, hermitianQuadForm (U_bs ω₁) v_bar ∂μ_bs : ℝ) : ℂ) •
            (1 : Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ)) f_bar))
      (μ_bs.prod μ_sat)) :
    ∫ p : Ω_bs × Ω_sat,
        Real.logb 2 (hermitianQuadForm (S_bs p.1) v_bar /
          hermitianQuadForm (C_bs p.2 +
            ((∫ ω₁, hermitianQuadForm (U_bs ω₁) v_bar ∂μ_bs : ℝ) : ℂ) •
              (1 : Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ)) f_bar)
        ∂(μ_bs.prod μ_sat) ≤
      ∫ p : Ω_bs × Ω_sat,
        Real.logb 2 ((hermitianQuadForm (S_bs p.1) v_bar + hermitianQuadForm (U_bs p.1) v_bar +
          hermitianQuadForm (C_bs p.2) f_bar) /
          (hermitianQuadForm (U_bs p.1) v_bar + hermitianQuadForm (C_bs p.2) f_bar))
        ∂(μ_bs.prod μ_sat) :=
  privateTu_ergodic_jensen_decoupling_channelDep S_bs U_bs C_bs (fun _ ↦ f_bar) (fun _ ↦ v_bar)
    (fun _ ↦ hf) hcU hS_pos hU_ge hC_nonneg hU_int hLogS_int hLHS_int hMid_int hRHS_int

/-- Exact algebraic product and `ε_hat` IUI-restoration identity connecting Eq. (33) to Eq. (35)
(lines 647–680). -/
theorem private_sum_decoupled_identity {M N : Type*} [Fintype M] [DecidableEq M]
    [Fintype N] [DecidableEq N] {K_s K_t : ℕ} (hKs : 0 < K_s)
    (P_s P_t σ_sq : ℝ) (ε : Fin K_t → ℝ)
    (g_hat : Fin K_s → M → ℂ) (Ψ_sat : Fin K_s → Matrix M M ℂ)
    (z_hat : Fin K_t → M → ℂ) (Φ_sat : Fin K_t → Matrix M M ℂ)
    (h_hat : Fin K_t → N → ℂ) (Φ_bs : Fin K_t → Matrix N N ℂ)
    (f_bar : Fin (K_s + 1) × M → ℂ) (v_bar : Fin K_t × N → ℂ)
    (hUp_sat_pos : ∀ u, 0 < hermitianQuadForm (matUpSat P_s σ_sq (g_hat u) (Ψ_sat u) u) f_bar)
    (hSp_sat_nonneg : ∀ u, 0 ≤ hermitianQuadForm (matSpSat (g_hat u) u) f_bar)
    (hSp_bs_pos : ∀ k, 0 < hermitianQuadForm (matSpBs (h_hat k) k) v_bar)
    (hUp_bs_pos : ∀ k, 0 < hermitianQuadForm (matUpBs P_t σ_sq (h_hat k) (Φ_bs k) k) v_bar)
    (hCp_pos : ∀ j, 0 < hermitianQuadForm
      (matCpBs K_s P_s P_t (z_hat j) (Φ_sat j) +
        ((ε j : ℝ) : ℂ) • (1 : Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ)) f_bar) :
    let ε_hat : ℝ := ∑ j : Fin K_t,
      Real.logb 2 (hermitianQuadForm (matUpBs P_t σ_sq (h_hat j) (Φ_bs j) j) v_bar)
    (∑ u : Fin K_s, stackedRatePrivateSu P_s σ_sq (g_hat u) (Ψ_sat u) f_bar u) +
      (∑ k : Fin K_t,
        Real.logb 2 (hermitianQuadForm (matSpBs (h_hat k) k) v_bar /
          hermitianQuadForm (matCpBs K_s P_s P_t (z_hat k) (Φ_sat k) +
            ((ε k : ℝ) : ℂ) • (1 : Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ)) f_bar)) =
      (∑ u : Fin K_s, decoupledGammaPrivateSu P_s P_t σ_sq ε_hat ε (g_hat u) (Ψ_sat u)
          z_hat Φ_sat f_bar u) +
        (∑ k : Fin K_t, decoupledGammaPrivateTu P_t σ_sq (h_hat k) (Φ_bs k) v_bar k) := by
  intro ε_hat
  have hKs_pos : (0 : ℝ) < (K_s : ℝ) := Nat.cast_pos.mpr hKs
  let N_sat : Fin K_s → ℝ := fun u ↦
    hermitianQuadForm (matSpSat (g_hat u) u + matUpSat P_s σ_sq (g_hat u) (Ψ_sat u) u) f_bar
  let D_sat : Fin K_s → ℝ := fun u ↦
    hermitianQuadForm (matUpSat P_s σ_sq (g_hat u) (Ψ_sat u) u) f_bar
  let P_leak : ℝ := ∏ j : Fin K_t,
    hermitianQuadForm (matCpBs K_s P_s P_t (z_hat j) (Φ_sat j) +
      ((ε j : ℝ) : ℂ) • (1 : Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ)) f_bar
  have hN_sat_pos : ∀ u, 0 < N_sat u := fun u ↦ by
    dsimp [N_sat]
    rw [hermitianQuadForm_add]
    exact add_pos_of_nonneg_of_pos (hSp_sat_nonneg u) (hUp_sat_pos u)
  have hP_pos : 0 < P_leak := Finset.prod_pos fun j _ ↦ hCp_pos j
  have hP_rpow_pos : 0 < P_leak ^ (1 / (K_s : ℝ)) := Real.rpow_pos_of_pos hP_pos _
  have hlogP : Real.logb 2 P_leak = ∑ j : Fin K_t, Real.logb 2
      (hermitianQuadForm (matCpBs K_s P_s P_t (z_hat j) (Φ_sat j) +
        ((ε j : ℝ) : ℂ) • (1 : Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ)) f_bar) := by
    simp only [P_leak, Real.logb]
    rw [Real.log_prod fun j _ ↦ (hCp_pos j).ne', Finset.sum_div]
  have hGamma_su : ∀ u : Fin K_s,
      decoupledGammaPrivateSu P_s P_t σ_sq ε_hat ε (g_hat u) (Ψ_sat u) z_hat Φ_sat f_bar u =
        ε_hat / (K_s : ℝ) +
          Real.logb 2 (N_sat u / D_sat u) - Real.logb 2 P_leak / (K_s : ℝ) := fun u ↦ by
    rw [decoupledGammaPrivateSu_def]
    change Real.logb 2 (((2 : ℝ) ^ (ε_hat / (K_s : ℝ)) * N_sat u) /
        (D_sat u * P_leak ^ (1 / (K_s : ℝ)))) = _
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (ε_hat / (K_s : ℝ)) := by positivity
    rw [Real.logb_div (mul_pos h2pos (hN_sat_pos u)).ne'
        (mul_pos (hUp_sat_pos u) hP_rpow_pos).ne',
      Real.logb_mul h2pos.ne' (hN_sat_pos u).ne',
      Real.logb_mul (hUp_sat_pos u).ne' hP_rpow_pos.ne',
      Real.logb_rpow zero_lt_two one_lt_two.ne',
      Real.logb_rpow_eq_mul_logb_of_pos hP_pos,
      Real.logb_div (hN_sat_pos u).ne' (hUp_sat_pos u).ne']
    ring
  have hsum_Gamma_su : (∑ u : Fin K_s,
      decoupledGammaPrivateSu P_s P_t σ_sq ε_hat ε (g_hat u) (Ψ_sat u) z_hat Φ_sat f_bar u) =
      ε_hat + (∑ u : Fin K_s, stackedRatePrivateSu P_s σ_sq (g_hat u) (Ψ_sat u) f_bar u) -
        Real.logb 2 P_leak := by
    simp_rw [hGamma_su, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hKs_pos.ne']
    congr 2
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [stackedRatePrivateSu_def, logRayleighQuotient_def]
  have hGamma_tu : ∀ k : Fin K_t,
      decoupledGammaPrivateTu P_t σ_sq (h_hat k) (Φ_bs k) v_bar k =
        Real.logb 2 (hermitianQuadForm (matSpBs (h_hat k) k) v_bar) -
          Real.logb 2 (hermitianQuadForm (matUpBs P_t σ_sq (h_hat k) (Φ_bs k) k) v_bar) :=
    fun k ↦ by
      rw [decoupledGammaPrivateTu_def, logRayleighQuotient_def,
        Real.logb_div (hSp_bs_pos k).ne' (hUp_bs_pos k).ne']
  have hLHS_tu : ∀ k : Fin K_t,
      Real.logb 2 (hermitianQuadForm (matSpBs (h_hat k) k) v_bar /
        hermitianQuadForm (matCpBs K_s P_s P_t (z_hat k) (Φ_sat k) +
          ((ε k : ℝ) : ℂ) • (1 : Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ)) f_bar) =
        Real.logb 2 (hermitianQuadForm (matSpBs (h_hat k) k) v_bar) -
          Real.logb 2 (hermitianQuadForm (matCpBs K_s P_s P_t (z_hat k) (Φ_sat k) +
            ((ε k : ℝ) : ℂ) • (1 : Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ)) f_bar) :=
    fun k ↦ Real.logb_div (hSp_bs_pos k).ne' (hCp_pos k).ne'
  rw [hsum_Gamma_su]
  simp_rw [hGamma_tu, hLHS_tu, Finset.sum_sub_distrib, ← hlogP]
  dsimp [ε_hat]
  ring

private lemma hermitianQuadForm_streamBlockDiag {o m : Type*} [Fintype o] [Fintype m]
    [DecidableEq o] (B : o → Matrix m m ℂ) (x : o × m → ℂ) :
    hermitianQuadForm (streamBlockDiag B) x =
      ∑ k : o, hermitianQuadForm (B k) (fun i : m ↦ x (k, i)) := by
  simp only [hermitianQuadForm_def, Fintype.sum_prod_type, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  refine (Finset.sum_eq_single k (fun l _ hlk ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hlk.symm])
    (fun hk ↦ False.elim (hk (Finset.mem_univ k)))).trans ?_
  simp

private lemma matUpBs_quad_ge_sigma_div {N : Type*} [Fintype N] [DecidableEq N] {K_t : ℕ}
    {P_t σ_sq : ℝ} (h_hat_k : N → ℂ)
    {Φ_bs_k : Matrix N N ℂ} (hΦ : Φ_bs_k.PosSemidef) {v_bar : Fin K_t × N → ℂ}
    (hv : normSqVec v_bar = 1) (k : Fin K_t) :
    σ_sq / P_t ≤ hermitianQuadForm (matUpBs P_t σ_sq h_hat_k Φ_bs_k k) v_bar := by
  have hquad : hermitianQuadForm (matUpBs P_t σ_sq h_hat_k Φ_bs_k k) v_bar =
      (∑ j : Fin K_t, hermitianQuadForm
        (if j = k then Φ_bs_k else Matrix.vecMulVec h_hat_k (star h_hat_k) + Φ_bs_k)
        (fun n ↦ v_bar (j, n))) + σ_sq / P_t := by
    rw [matUpBs_def, matUcBs_def, matSpBs_def, hermitianQuadForm_sub, hermitianQuadForm_add,
      one_kronecker_eq_streamBlockDiag, single_vecMulVec_kronecker_eq_streamBlockDiag,
      hermitianQuadForm_ofReal_smul, hermitianQuadForm_one, hv, mul_one,
      hermitianQuadForm_streamBlockDiag, hermitianQuadForm_streamBlockDiag]
    rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjk : j = k
    · simp [hjk, hermitianQuadForm_add]
    · simp [hjk]
  have hnonneg : 0 ≤ ∑ j : Fin K_t, hermitianQuadForm
      (if j = k then Φ_bs_k else Matrix.vecMulVec h_hat_k (star h_hat_k) + Φ_bs_k)
      (fun n ↦ v_bar (j, n)) := by
    refine Finset.sum_nonneg fun j _ ↦ hermitianQuadForm_nonneg_of_posSemidef ?_ _
    split_ifs
    · exact hΦ
    · exact (Matrix.posSemidef_vecMulVec_self_star h_hat_k).add hΦ
  linarith

private lemma matUcBs_quad_ge_sigma_div {N : Type*} [Fintype N] [DecidableEq N] {K_t : ℕ}
    {P_t σ_sq : ℝ} (h_hat_k : N → ℂ)
    {Φ_bs_k : Matrix N N ℂ} (hΦ : Φ_bs_k.PosSemidef) {v_bar : Fin K_t × N → ℂ}
    (hv : normSqVec v_bar = 1) :
    σ_sq / P_t ≤ hermitianQuadForm (matUcBs K_t P_t σ_sq h_hat_k Φ_bs_k) v_bar := by
  rw [matUcBs_def, hermitianQuadForm_add, hermitianQuadForm_ofReal_smul, hermitianQuadForm_one,
    hv, mul_one, one_kronecker_eq_streamBlockDiag, hermitianQuadForm_streamBlockDiag]
  have hnonneg : 0 ≤ ∑ j : Fin K_t, hermitianQuadForm
      (Matrix.vecMulVec h_hat_k (star h_hat_k) + Φ_bs_k) (fun n ↦ v_bar (j, n)) :=
    Finset.sum_nonneg fun _ _ ↦ hermitianQuadForm_nonneg_of_posSemidef
      ((Matrix.posSemidef_vecMulVec_self_star h_hat_k).add hΦ) _
  linarith

private lemma matCpBs_quad_nonneg {M : Type*} [Fintype M] {K_s : ℕ} {P_s P_t : ℝ}
    (hPs : 0 ≤ P_s) (hPt : 0 ≤ P_t) (z_hat_k : M → ℂ) {Φ_sat_k : Matrix M M ℂ}
    (hΦ : Φ_sat_k.PosSemidef) (f_bar : Fin (K_s + 1) × M → ℂ) :
    0 ≤ hermitianQuadForm (matCpBs K_s P_s P_t z_hat_k Φ_sat_k) f_bar := by
  rw [matCpBs_def, privStreamProj_def, diagonal_kronecker_eq_streamBlockDiag,
    hermitianQuadForm_ofReal_smul, hermitianQuadForm_streamBlockDiag]
  refine mul_nonneg (div_nonneg hPs hPt) (Finset.sum_nonneg fun s _ ↦ ?_)
  induction s using Fin.cases with
  | zero => simp
  | succ i =>
    simp only [Fin.cases_succ, one_smul]
    exact hermitianQuadForm_nonneg_of_posSemidef
      ((Matrix.posSemidef_vecMulVec_self_star z_hat_k).add hΦ) _

private lemma matCcBs_quad_nonneg {M : Type*} [Fintype M] {K_s : ℕ} {P_s P_t : ℝ}
    (hPs : 0 ≤ P_s) (hPt : 0 ≤ P_t) (z_hat_k : M → ℂ) {Φ_sat_k : Matrix M M ℂ}
    (hΦ : Φ_sat_k.PosSemidef) (f_bar : Fin (K_s + 1) × M → ℂ) :
    0 ≤ hermitianQuadForm (matCcBs K_s P_s P_t z_hat_k Φ_sat_k) f_bar := by
  rw [matCcBs_def, matScBs_def, hermitianQuadForm_sub, hermitianQuadForm_ofReal_smul,
    hermitianQuadForm_ofReal_smul, one_kronecker_eq_streamBlockDiag,
    single_vecMulVec_kronecker_eq_streamBlockDiag, hermitianQuadForm_streamBlockDiag,
    hermitianQuadForm_streamBlockDiag, ← mul_sub]
  refine mul_nonneg (div_nonneg hPs hPt) ?_
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.succ_ne_zero, ↓reduceIte, hermitianQuadForm_zero, Finset.sum_const_zero, add_zero,
    hermitianQuadForm_add, hermitianQuadForm_vecMulVec_self_star]
  have h1 : 0 ≤ hermitianQuadForm Φ_sat_k (fun m ↦ f_bar (0, m)) :=
    hermitianQuadForm_nonneg_of_posSemidef hΦ _
  have h2 : 0 ≤ ∑ i : Fin K_s, (‖star z_hat_k ⬝ᵥ fun m ↦ f_bar (i.succ, m)‖ ^ 2 +
      hermitianQuadForm Φ_sat_k (fun m ↦ f_bar (i.succ, m))) :=
    Finset.sum_nonneg fun _ _ ↦
      add_nonneg (sq_nonneg _) (hermitianQuadForm_nonneg_of_posSemidef hΦ _)
  linarith

private lemma matScBs_quad_nonneg {M : Type*} [Fintype M] {K_s : ℕ} {P_s P_t : ℝ}
    (hPs : 0 ≤ P_s) (hPt : 0 ≤ P_t) (z_hat_k : M → ℂ) (f_bar : Fin (K_s + 1) × M → ℂ) :
    0 ≤ hermitianQuadForm (matScBs K_s P_s P_t z_hat_k) f_bar := by
  rw [matScBs_def, single_vecMulVec_kronecker_eq_streamBlockDiag, hermitianQuadForm_ofReal_smul,
    hermitianQuadForm_streamBlockDiag, Fin.sum_univ_succ]
  simp only [Fin.succ_ne_zero, ↓reduceIte, hermitianQuadForm_zero, Finset.sum_const_zero, add_zero,
    hermitianQuadForm_vecMulVec_self_star]
  exact mul_nonneg (div_nonneg hPs hPt) (sq_nonneg _)

private lemma matUpSat_quad_pos {M : Type*} [Fintype M] [DecidableEq M] {K_s : ℕ}
    {P_s σ_sq : ℝ} (hPs : 0 < P_s) (hσ : 0 < σ_sq) (g_hat_u : M → ℂ)
    {Ψ_sat_u : Matrix M M ℂ} (hΨ : Ψ_sat_u.PosSemidef)
    {f_bar : Fin (K_s + 1) × M → ℂ} (hf : normSqVec f_bar = 1) (u : Fin K_s) :
    0 < hermitianQuadForm (matUpSat P_s σ_sq g_hat_u Ψ_sat_u u) f_bar := by
  rw [matUpSat_def, hermitianQuadForm_sub, hermitianQuadForm_add, privStreamProj_def,
    diagonal_kronecker_eq_streamBlockDiag, matSpSat_def,
    single_vecMulVec_kronecker_eq_streamBlockDiag, hermitianQuadForm_ofReal_smul,
    hermitianQuadForm_one, hf, mul_one, hermitianQuadForm_streamBlockDiag,
    hermitianQuadForm_streamBlockDiag, add_sub_right_comm]
  refine add_pos_of_nonneg_of_pos ?_ (div_pos hσ hPs)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun s _ ↦ ?_
  induction s using Fin.cases with
  | zero => simp [(Fin.succ_ne_zero u).symm]
  | succ i =>
    simp only [Fin.cases_succ, one_smul, Fin.succ_inj]
    split_ifs
    · simp [hermitianQuadForm_add, hermitianQuadForm_nonneg_of_posSemidef hΨ]
    · simpa only [hermitianQuadForm_zero, sub_zero] using
        hermitianQuadForm_nonneg_of_posSemidef
          ((Matrix.posSemidef_vecMulVec_self_star g_hat_u).add hΨ) _

private lemma matSpSat_quad_nonneg {M : Type*} [Fintype M] {K_s : ℕ}
    (g_hat_u : M → ℂ) (f_bar : Fin (K_s + 1) × M → ℂ) (u : Fin K_s) :
    0 ≤ hermitianQuadForm (matSpSat g_hat_u u) f_bar := by
  rw [matSpSat_def, single_vecMulVec_kronecker_eq_streamBlockDiag,
    hermitianQuadForm_streamBlockDiag]
  refine Finset.sum_nonneg fun s _ ↦ ?_
  split_ifs
  · exact (hermitianQuadForm_vecMulVec_self_star g_hat_u (fun m ↦ f_bar (s, m))).symm ▸
      sq_nonneg _
  · simp

/-- Ergodic private-stream sum lower bound on `μ_bs.prod μ_sat` for channel-dependent local
precoders `f_bar : Ω_sat → ...` and `v_bar : Ω_bs → ...` (Eq. (35),
lines 670–673): combining high-SNR lower bound, Fubini+Jensen decoupling, and `ε_hat`
restoration. -/
theorem ergodic_private_sum_ge_decoupled_channelDep {Ω_bs Ω_sat M N : Type*}
    [MeasurableSpace Ω_bs] [MeasurableSpace Ω_sat]
    {μ_bs : Measure Ω_bs} {μ_sat : Measure Ω_sat}
    [IsProbabilityMeasure μ_bs] [IsProbabilityMeasure μ_sat]
    [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N] {K_s K_t : ℕ} (hKs : 0 < K_s)
    (P_s P_t σ_sq : ℝ) (hPs : 0 < P_s) (hPt : 0 < P_t) (hσ : 0 < σ_sq)
    (g_hat : Ω_sat → Fin K_s → M → ℂ) (Ψ_sat : Ω_sat → Fin K_s → Matrix M M ℂ)
    (z_hat : Ω_sat → Fin K_t → M → ℂ) (Φ_sat : Ω_sat → Fin K_t → Matrix M M ℂ)
    (h_hat : Ω_bs → Fin K_t → N → ℂ) (Φ_bs : Ω_bs → Fin K_t → Matrix N N ℂ)
    (f_bar : Ω_sat → Fin (K_s + 1) × M → ℂ) (v_bar : Ω_bs → Fin K_t × N → ℂ)
    (hf : ∀ ω₂, normSqVec (f_bar ω₂) = 1) (hv : ∀ ω₁, normSqVec (v_bar ω₁) = 1)
    (hΨ : ∀ ω₂ u, (Ψ_sat ω₂ u).PosSemidef)
    (hΦ_sat : ∀ ω₂ k, (Φ_sat ω₂ k).PosSemidef)
    (hΦ_bs : ∀ ω₁ k, (Φ_bs ω₁ k).PosSemidef)
    (hSp_bs_pos : ∀ k, ∀ᵐ ω₁ ∂μ_bs, 0 < hermitianQuadForm (matSpBs (h_hat ω₁ k) k) (v_bar ω₁))
    (hUp_bs_int : ∀ k, Integrable
      (fun ω₁ ↦ hermitianQuadForm (matUpBs P_t σ_sq (h_hat ω₁ k) (Φ_bs ω₁ k) k) (v_bar ω₁))
      μ_bs)
    (hSu_int : ∀ u, Integrable
      (fun ω₂ ↦ stackedRatePrivateSu P_s σ_sq (g_hat ω₂ u) (Ψ_sat ω₂ u) (f_bar ω₂) u) μ_sat)
    (hTu_int : ∀ k, Integrable (fun p : Ω_bs × Ω_sat ↦
      stackedRatePrivateTu P_s P_t σ_sq (h_hat p.1 k) (Φ_bs p.1 k) (z_hat p.2 k)
        (Φ_sat p.2 k) (f_bar p.2) (v_bar p.1) k) (μ_bs.prod μ_sat))
    (hTu_mid_int : ∀ k, Integrable (fun p : Ω_bs × Ω_sat ↦
      Real.logb 2 (hermitianQuadForm (matSpBs (h_hat p.1 k) k) (v_bar p.1) /
        (hermitianQuadForm (matUpBs P_t σ_sq (h_hat p.1 k) (Φ_bs p.1 k) k) (v_bar p.1) +
          hermitianQuadForm (matCpBs K_s P_s P_t (z_hat p.2 k) (Φ_sat p.2 k)) (f_bar p.2))))
      (μ_bs.prod μ_sat))
    (hTu_dec_int : ∀ k, Integrable (fun p : Ω_bs × Ω_sat ↦
      Real.logb 2 (hermitianQuadForm (matSpBs (h_hat p.1 k) k) (v_bar p.1) /
        hermitianQuadForm (matCpBs K_s P_s P_t (z_hat p.2 k) (Φ_sat p.2 k) +
          ((∫ ω₁, hermitianQuadForm (matUpBs P_t σ_sq (h_hat ω₁ k) (Φ_bs ω₁ k) k)
            (v_bar ω₁) ∂μ_bs : ℝ) : ℂ) •
              (1 : Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ)) (f_bar p.2)))
      (μ_bs.prod μ_sat))
    (hLogSp_int : ∀ k, Integrable
      (fun ω₁ ↦ Real.logb 2 (hermitianQuadForm (matSpBs (h_hat ω₁ k) k) (v_bar ω₁))) μ_bs)
    (hLogUp_int : ∀ k, Integrable
      (fun ω₁ ↦ Real.logb 2
        (hermitianQuadForm (matUpBs P_t σ_sq (h_hat ω₁ k) (Φ_bs ω₁ k) k) (v_bar ω₁))) μ_bs)
    (hLogCp_int : ∀ k, Integrable (fun ω₂ ↦ Real.logb 2 (hermitianQuadForm
      (matCpBs K_s P_s P_t (z_hat ω₂ k) (Φ_sat ω₂ k) +
        ((∫ ω₁, hermitianQuadForm (matUpBs P_t σ_sq (h_hat ω₁ k) (Φ_bs ω₁ k) k)
          (v_bar ω₁) ∂μ_bs : ℝ) : ℂ) •
            (1 : Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ)) (f_bar ω₂))) μ_sat) :
    let ε : Fin K_t → ℝ := fun j ↦
      ∫ ω₁, hermitianQuadForm (matUpBs P_t σ_sq (h_hat ω₁ j) (Φ_bs ω₁ j) j) (v_bar ω₁) ∂μ_bs
    let ε_hat : ℝ := ∫ ω₁, ∑ j : Fin K_t,
      Real.logb 2 (hermitianQuadForm (matUpBs P_t σ_sq (h_hat ω₁ j) (Φ_bs ω₁ j) j)
        (v_bar ω₁)) ∂μ_bs
    (∑ u : Fin K_s, ∫ ω₂, decoupledGammaPrivateSu P_s P_t σ_sq ε_hat ε
        (g_hat ω₂ u) (Ψ_sat ω₂ u) (z_hat ω₂) (Φ_sat ω₂) (f_bar ω₂) u ∂μ_sat) +
      (∑ k : Fin K_t, ∫ ω₁,
        decoupledGammaPrivateTu P_t σ_sq (h_hat ω₁ k) (Φ_bs ω₁ k) (v_bar ω₁) k ∂μ_bs) ≤
    (∑ u : Fin K_s, ∫ ω₂,
        stackedRatePrivateSu P_s σ_sq (g_hat ω₂ u) (Ψ_sat ω₂ u) (f_bar ω₂) u ∂μ_sat) +
      (∑ k : Fin K_t, ∫ p : Ω_bs × Ω_sat,
        stackedRatePrivateTu P_s P_t σ_sq (h_hat p.1 k) (Φ_bs p.1 k) (z_hat p.2 k)
          (Φ_sat p.2 k) (f_bar p.2) (v_bar p.1) k ∂(μ_bs.prod μ_sat)) := by
  intro ε ε_hat
  have hKs_pos : (0 : ℝ) < (K_s : ℝ) := Nat.cast_pos.mpr hKs
  have hε_ge : ∀ j, σ_sq / P_t ≤ ε j := fun j ↦ by
    have h : ∫ _ : Ω_bs, σ_sq / P_t ∂μ_bs ≤ ∫ ω₁,
        hermitianQuadForm (matUpBs P_t σ_sq (h_hat ω₁ j) (Φ_bs ω₁ j) j) (v_bar ω₁) ∂μ_bs :=
      integral_mono (integrable_const _) (hUp_bs_int j)
        fun ω₁ ↦ matUpBs_quad_ge_sigma_div (h_hat ω₁ j) (hΦ_bs ω₁ j) (hv ω₁) j
    simpa [ε] using h
  have hCp_pos : ∀ ω₂ j, 0 < hermitianQuadForm
      (matCpBs K_s P_s P_t (z_hat ω₂ j) (Φ_sat ω₂ j) + ((ε j : ℝ) : ℂ) •
        (1 : Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ)) (f_bar ω₂) := fun ω₂ j ↦ by
    rw [hermitianQuadForm_add, hermitianQuadForm_ofReal_smul, hermitianQuadForm_one, hf ω₂,
      mul_one]
    exact add_pos_of_nonneg_of_pos
      (matCpBs_quad_nonneg hPs.le hPt.le (z_hat ω₂ j) (hΦ_sat ω₂ j) (f_bar ω₂))
      (lt_of_lt_of_le (div_pos hσ hPt) (hε_ge j))
  have hDec_k : ∀ k : Fin K_t, ∫ p : Ω_bs × Ω_sat,
      Real.logb 2 (hermitianQuadForm (matSpBs (h_hat p.1 k) k) (v_bar p.1) /
        hermitianQuadForm (matCpBs K_s P_s P_t (z_hat p.2 k) (Φ_sat p.2 k) +
          ((ε k : ℝ) : ℂ) •
            (1 : Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ)) (f_bar p.2))
        ∂(μ_bs.prod μ_sat) ≤
      ∫ p : Ω_bs × Ω_sat, stackedRatePrivateTu P_s P_t σ_sq (h_hat p.1 k) (Φ_bs p.1 k)
        (z_hat p.2 k) (Φ_sat p.2 k) (f_bar p.2) (v_bar p.1) k ∂(μ_bs.prod μ_sat) := fun k ↦ by
    have htu := privateTu_ergodic_jensen_decoupling_channelDep
      (fun ω₁ ↦ matSpBs (h_hat ω₁ k) k)
      (fun ω₁ ↦ matUpBs P_t σ_sq (h_hat ω₁ k) (Φ_bs ω₁ k) k)
      (fun ω₂ ↦ matCpBs K_s P_s P_t (z_hat ω₂ k) (Φ_sat ω₂ k))
      f_bar v_bar hf (div_pos hσ hPt) (hSp_bs_pos k)
      (fun ω₁ ↦ matUpBs_quad_ge_sigma_div (h_hat ω₁ k) (hΦ_bs ω₁ k) (hv ω₁) k)
      (fun ω₂ ↦ matCpBs_quad_nonneg hPs.le hPt.le (z_hat ω₂ k) (hΦ_sat ω₂ k) (f_bar ω₂))
      (hUp_bs_int k) (hLogSp_int k) ?_ (hTu_mid_int k) (hTu_dec_int k)
    · refine htu.trans_eq (integral_congr_ae (ae_of_all _ fun p ↦ ?_))
      simp only [stackedRatePrivateTu_def, hermitianQuadForm_add, add_assoc]
    · refine (hTu_int k).congr (ae_of_all _ fun p ↦ ?_)
      simp only [stackedRatePrivateTu_def, hermitianQuadForm_add, add_assoc]
  have hSplit_k : ∀ k : Fin K_t, ∫ p : Ω_bs × Ω_sat,
      Real.logb 2 (hermitianQuadForm (matSpBs (h_hat p.1 k) k) (v_bar p.1) /
        hermitianQuadForm (matCpBs K_s P_s P_t (z_hat p.2 k) (Φ_sat p.2 k) +
          ((ε k : ℝ) : ℂ) •
            (1 : Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ)) (f_bar p.2))
        ∂(μ_bs.prod μ_sat) =
      (∫ ω₁, Real.logb 2 (hermitianQuadForm (matSpBs (h_hat ω₁ k) k) (v_bar ω₁)) ∂μ_bs) -
        ∫ ω₂, Real.logb 2 (hermitianQuadForm
          (matCpBs K_s P_s P_t (z_hat ω₂ k) (Φ_sat ω₂ k) + ((ε k : ℝ) : ℂ) •
            (1 : Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ)) (f_bar ω₂)) ∂μ_sat :=
    fun k ↦ by
      have heq : ∫ p : Ω_bs × Ω_sat,
          Real.logb 2 (hermitianQuadForm (matSpBs (h_hat p.1 k) k) (v_bar p.1) /
            hermitianQuadForm (matCpBs K_s P_s P_t (z_hat p.2 k) (Φ_sat p.2 k) +
              ((ε k : ℝ) : ℂ) •
                (1 : Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ)) (f_bar p.2))
            ∂(μ_bs.prod μ_sat) =
          ∫ p : Ω_bs × Ω_sat,
            Real.logb 2 (hermitianQuadForm (matSpBs (h_hat p.1 k) k) (v_bar p.1)) -
              Real.logb 2 (hermitianQuadForm
                (matCpBs K_s P_s P_t (z_hat p.2 k) (Φ_sat p.2 k) + ((ε k : ℝ) : ℂ) •
                  (1 : Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ)) (f_bar p.2))
            ∂(μ_bs.prod μ_sat) := by
        refine integral_congr_ae ?_
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hSp_bs_pos k)] with p hSp
        exact Real.logb_div hSp.ne' (hCp_pos p.2 k).ne'
      have hf1 := (hLogSp_int k).comp_fst (ν := μ_sat)
      have hf2 := (hLogCp_int k).comp_snd (μ := μ_bs)
      have hi1 : ∫ p : Ω_bs × Ω_sat,
          Real.logb 2 (hermitianQuadForm (matSpBs (h_hat p.1 k) k) (v_bar p.1))
            ∂(μ_bs.prod μ_sat) =
          ∫ ω₁, Real.logb 2 (hermitianQuadForm (matSpBs (h_hat ω₁ k) k) (v_bar ω₁)) ∂μ_bs := by
        rw [integral_prod _ hf1]; simp [integral_const, probReal_univ]
      have hi2 : ∫ p : Ω_bs × Ω_sat, Real.logb 2 (hermitianQuadForm
          (matCpBs K_s P_s P_t (z_hat p.2 k) (Φ_sat p.2 k) + ((ε k : ℝ) : ℂ) •
            (1 : Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ)) (f_bar p.2))
            ∂(μ_bs.prod μ_sat) =
          ∫ ω₂, Real.logb 2 (hermitianQuadForm
            (matCpBs K_s P_s P_t (z_hat ω₂ k) (Φ_sat ω₂ k) + ((ε k : ℝ) : ℂ) •
              (1 : Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ)) (f_bar ω₂)) ∂μ_sat := by
        rw [integral_prod_symm _ hf2]; simp [integral_const, probReal_univ, ε]
      rw [heq, integral_sub hf1 hf2, hi1, hi2]
  have hGamma_tu_eq : ∀ k : Fin K_t,
      ∫ ω₁, decoupledGammaPrivateTu P_t σ_sq (h_hat ω₁ k) (Φ_bs ω₁ k) (v_bar ω₁) k ∂μ_bs =
        (∫ ω₁, Real.logb 2 (hermitianQuadForm (matSpBs (h_hat ω₁ k) k) (v_bar ω₁)) ∂μ_bs) -
          ∫ ω₁, Real.logb 2
            (hermitianQuadForm (matUpBs P_t σ_sq (h_hat ω₁ k) (Φ_bs ω₁ k) k) (v_bar ω₁)) ∂μ_bs :=
    fun k ↦ by
      have heq : ∫ ω₁, decoupledGammaPrivateTu P_t σ_sq (h_hat ω₁ k) (Φ_bs ω₁ k)
            (v_bar ω₁) k ∂μ_bs =
          ∫ ω₁, Real.logb 2 (hermitianQuadForm (matSpBs (h_hat ω₁ k) k) (v_bar ω₁)) -
            Real.logb 2 (hermitianQuadForm
              (matUpBs P_t σ_sq (h_hat ω₁ k) (Φ_bs ω₁ k) k) (v_bar ω₁)) ∂μ_bs := by
        refine integral_congr_ae ?_
        filter_upwards [hSp_bs_pos k] with ω₁ hSp
        rw [decoupledGammaPrivateTu_def, logRayleighQuotient_def, Real.logb_div hSp.ne'
          (lt_of_lt_of_le (div_pos hσ hPt)
            (matUpBs_quad_ge_sigma_div (h_hat ω₁ k) (hΦ_bs ω₁ k) (hv ω₁) k)).ne']
      rw [heq, integral_sub (hLogSp_int k) (hLogUp_int k)]
  have hεhat_eq : ε_hat = ∑ k : Fin K_t, ∫ ω₁, Real.logb 2
      (hermitianQuadForm (matUpBs P_t σ_sq (h_hat ω₁ k) (Φ_bs ω₁ k) k) (v_bar ω₁)) ∂μ_bs := by
    dsimp [ε_hat]; exact integral_finsetSum _ fun k _ ↦ hLogUp_int k
  have hGamma_su_eq : ∀ u : Fin K_s,
      ∫ ω₂, decoupledGammaPrivateSu P_s P_t σ_sq ε_hat ε
          (g_hat ω₂ u) (Ψ_sat ω₂ u) (z_hat ω₂) (Φ_sat ω₂) (f_bar ω₂) u ∂μ_sat =
        ε_hat / (K_s : ℝ) +
          (∫ ω₂, stackedRatePrivateSu P_s σ_sq (g_hat ω₂ u) (Ψ_sat ω₂ u) (f_bar ω₂) u ∂μ_sat) -
          (1 / (K_s : ℝ)) * ∑ k : Fin K_t, ∫ ω₂, Real.logb 2 (hermitianQuadForm
            (matCpBs K_s P_s P_t (z_hat ω₂ k) (Φ_sat ω₂ k) + ((ε k : ℝ) : ℂ) •
              (1 : Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ))
            (f_bar ω₂)) ∂μ_sat := fun u ↦ by
    have hlogP_int : Integrable (fun ω₂ ↦ (1 / (K_s : ℝ)) * ∑ k : Fin K_t, Real.logb 2
        (hermitianQuadForm (matCpBs K_s P_s P_t (z_hat ω₂ k) (Φ_sat ω₂ k) + ((ε k : ℝ) : ℂ) •
          (1 : Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ)) (f_bar ω₂))) μ_sat :=
      (integrable_finsetSum _ fun k _ ↦ hLogCp_int k).const_mul _
    have heq : (fun ω₂ ↦ decoupledGammaPrivateSu P_s P_t σ_sq ε_hat ε
          (g_hat ω₂ u) (Ψ_sat ω₂ u) (z_hat ω₂) (Φ_sat ω₂) (f_bar ω₂) u) =
        fun ω₂ ↦ (ε_hat / (K_s : ℝ) +
            stackedRatePrivateSu P_s σ_sq (g_hat ω₂ u) (Ψ_sat ω₂ u) (f_bar ω₂) u) -
          (1 / (K_s : ℝ)) * ∑ k : Fin K_t, Real.logb 2 (hermitianQuadForm
            (matCpBs K_s P_s P_t (z_hat ω₂ k) (Φ_sat ω₂ k) + ((ε k : ℝ) : ℂ) •
              (1 : Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ)) (f_bar ω₂)) := by
      ext ω₂
      let D_sat := hermitianQuadForm (matUpSat P_s σ_sq (g_hat ω₂ u) (Ψ_sat ω₂ u) u) (f_bar ω₂)
      let N_sat := hermitianQuadForm
        (matSpSat (g_hat ω₂ u) u + matUpSat P_s σ_sq (g_hat ω₂ u) (Ψ_sat ω₂ u) u) (f_bar ω₂)
      let P_leak := ∏ j : Fin K_t, hermitianQuadForm
        (matCpBs K_s P_s P_t (z_hat ω₂ j) (Φ_sat ω₂ j) + ((ε j : ℝ) : ℂ) •
          (1 : Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ)) (f_bar ω₂)
      have hD_pos : 0 < D_sat := matUpSat_quad_pos hPs hσ (g_hat ω₂ u) (hΨ ω₂ u) (hf ω₂) u
      have hN_pos : 0 < N_sat := by
        dsimp [N_sat]; rw [hermitianQuadForm_add]
        exact add_pos_of_nonneg_of_pos (matSpSat_quad_nonneg (g_hat ω₂ u) (f_bar ω₂) u) hD_pos
      have hP_pos : 0 < P_leak := Finset.prod_pos fun j _ ↦ hCp_pos ω₂ j
      have hP_rpow_pos : 0 < P_leak ^ (1 / (K_s : ℝ)) := Real.rpow_pos_of_pos hP_pos _
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (ε_hat / (K_s : ℝ)) := by positivity
      have hlogP : Real.logb 2 P_leak = ∑ k : Fin K_t, Real.logb 2 (hermitianQuadForm
          (matCpBs K_s P_s P_t (z_hat ω₂ k) (Φ_sat ω₂ k) + ((ε k : ℝ) : ℂ) •
            (1 : Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ)) (f_bar ω₂)) := by
        simp only [P_leak, Real.logb]
        rw [Real.log_prod fun j _ ↦ (hCp_pos ω₂ j).ne', Finset.sum_div]
      rw [decoupledGammaPrivateSu_def, stackedRatePrivateSu_def, logRayleighQuotient_def]
      change Real.logb 2 (((2 : ℝ) ^ (ε_hat / (K_s : ℝ)) * N_sat) /
          (D_sat * P_leak ^ (1 / (K_s : ℝ)))) = _
      rw [Real.logb_div (mul_pos h2pos hN_pos).ne' (mul_pos hD_pos hP_rpow_pos).ne',
        Real.logb_mul h2pos.ne' hN_pos.ne', Real.logb_mul hD_pos.ne' hP_rpow_pos.ne',
        Real.logb_rpow zero_lt_two one_lt_two.ne', Real.logb_rpow_eq_mul_logb_of_pos hP_pos,
        Real.logb_div hN_pos.ne' hD_pos.ne', hlogP]
      ring
    have hsub := integral_sub ((integrable_const (ε_hat / (K_s : ℝ))).add (hSu_int u)) hlogP_int
    have hadd := integral_add (integrable_const (ε_hat / (K_s : ℝ))) (hSu_int u)
    simp only [Pi.add_apply] at hsub hadd
    rw [heq, hsub, hadd, integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_finsetSum _ fun k _ ↦ hLogCp_int k]
  simp_rw [hGamma_su_eq, hGamma_tu_eq, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hcancel_eps : (K_s : ℝ) * (ε_hat / (K_s : ℝ)) = ε_hat := mul_div_cancel₀ _ hKs_pos.ne'
  have hcancel : (K_s : ℝ) * ((1 / (K_s : ℝ)) * ∑ k : Fin K_t, ∫ ω₂, Real.logb 2
      (hermitianQuadForm (matCpBs K_s P_s P_t (z_hat ω₂ k) (Φ_sat ω₂ k) + ((ε k : ℝ) : ℂ) •
        (1 : Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ)) (f_bar ω₂)) ∂μ_sat) =
      ∑ k : Fin K_t, ∫ ω₂, Real.logb 2 (hermitianQuadForm
        (matCpBs K_s P_s P_t (z_hat ω₂ k) (Φ_sat ω₂ k) + ((ε k : ℝ) : ℂ) •
          (1 : Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ)) (f_bar ω₂)) ∂μ_sat := by
    rw [← mul_assoc, mul_one_div_cancel hKs_pos.ne', one_mul]
  rw [hcancel_eps, hcancel, hεhat_eq]
  have hsum_eq :
      (∑ k : Fin K_t, ∫ ω₁, Real.logb 2
          (hermitianQuadForm (matSpBs (h_hat ω₁ k) k) (v_bar ω₁)) ∂μ_bs) -
      ∑ k : Fin K_t, ∫ ω₂, Real.logb 2 (hermitianQuadForm
        (matCpBs K_s P_s P_t (z_hat ω₂ k) (Φ_sat ω₂ k) + ((ε k : ℝ) : ℂ) •
          (1 : Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ)) (f_bar ω₂)) ∂μ_sat ≤
      ∑ k : Fin K_t, ∫ p : Ω_bs × Ω_sat, stackedRatePrivateTu P_s P_t σ_sq (h_hat p.1 k)
        (Φ_bs p.1 k) (z_hat p.2 k) (Φ_sat p.2 k) (f_bar p.2) (v_bar p.1) k
        ∂(μ_bs.prod μ_sat) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_; rw [← hSplit_k k]; exact hDec_k k
  linarith [hsum_eq]

/-- Ergodic private-stream sum lower bound on `μ_bs.prod μ_sat` for fixed unit precoders
`(f_bar, v_bar)` (Eq. (35), lines 670–673): combining high-SNR lower bound,
Fubini+Jensen decoupling, and `ε_hat` restoration. -/
theorem ergodic_private_sum_ge_decoupled {Ω_bs Ω_sat M N : Type*}
    [MeasurableSpace Ω_bs] [MeasurableSpace Ω_sat]
    {μ_bs : Measure Ω_bs} {μ_sat : Measure Ω_sat}
    [IsProbabilityMeasure μ_bs] [IsProbabilityMeasure μ_sat]
    [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N] {K_s K_t : ℕ} (hKs : 0 < K_s)
    (P_s P_t σ_sq : ℝ) (hPs : 0 < P_s) (hPt : 0 < P_t) (hσ : 0 < σ_sq)
    (g_hat : Ω_sat → Fin K_s → M → ℂ) (Ψ_sat : Ω_sat → Fin K_s → Matrix M M ℂ)
    (z_hat : Ω_sat → Fin K_t → M → ℂ) (Φ_sat : Ω_sat → Fin K_t → Matrix M M ℂ)
    (h_hat : Ω_bs → Fin K_t → N → ℂ) (Φ_bs : Ω_bs → Fin K_t → Matrix N N ℂ)
    (f_bar : Fin (K_s + 1) × M → ℂ) (v_bar : Fin K_t × N → ℂ)
    (hf : normSqVec f_bar = 1) (hv : normSqVec v_bar = 1)
    (hΨ : ∀ ω₂ u, (Ψ_sat ω₂ u).PosSemidef)
    (hΦ_sat : ∀ ω₂ k, (Φ_sat ω₂ k).PosSemidef)
    (hΦ_bs : ∀ ω₁ k, (Φ_bs ω₁ k).PosSemidef)
    (hSp_bs_pos : ∀ k, ∀ᵐ ω₁ ∂μ_bs, 0 < hermitianQuadForm (matSpBs (h_hat ω₁ k) k) v_bar)
    (hUp_bs_int : ∀ k, Integrable
      (fun ω₁ ↦ hermitianQuadForm (matUpBs P_t σ_sq (h_hat ω₁ k) (Φ_bs ω₁ k) k) v_bar) μ_bs)
    (hSu_int : ∀ u, Integrable
      (fun ω₂ ↦ stackedRatePrivateSu P_s σ_sq (g_hat ω₂ u) (Ψ_sat ω₂ u) f_bar u) μ_sat)
    (hTu_int : ∀ k, Integrable (fun p : Ω_bs × Ω_sat ↦
      stackedRatePrivateTu P_s P_t σ_sq (h_hat p.1 k) (Φ_bs p.1 k) (z_hat p.2 k)
        (Φ_sat p.2 k) f_bar v_bar k) (μ_bs.prod μ_sat))
    (hTu_mid_int : ∀ k, Integrable (fun p : Ω_bs × Ω_sat ↦
      Real.logb 2 (hermitianQuadForm (matSpBs (h_hat p.1 k) k) v_bar /
        (hermitianQuadForm (matUpBs P_t σ_sq (h_hat p.1 k) (Φ_bs p.1 k) k) v_bar +
          hermitianQuadForm (matCpBs K_s P_s P_t (z_hat p.2 k) (Φ_sat p.2 k)) f_bar)))
      (μ_bs.prod μ_sat))
    (hTu_dec_int : ∀ k, Integrable (fun p : Ω_bs × Ω_sat ↦
      Real.logb 2 (hermitianQuadForm (matSpBs (h_hat p.1 k) k) v_bar /
        hermitianQuadForm (matCpBs K_s P_s P_t (z_hat p.2 k) (Φ_sat p.2 k) +
          ((∫ ω₁, hermitianQuadForm (matUpBs P_t σ_sq (h_hat ω₁ k) (Φ_bs ω₁ k) k) v_bar ∂μ_bs :
            ℝ) : ℂ) • (1 : Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ)) f_bar))
      (μ_bs.prod μ_sat))
    (hLogSp_int : ∀ k, Integrable
      (fun ω₁ ↦ Real.logb 2 (hermitianQuadForm (matSpBs (h_hat ω₁ k) k) v_bar)) μ_bs)
    (hLogUp_int : ∀ k, Integrable
      (fun ω₁ ↦ Real.logb 2
        (hermitianQuadForm (matUpBs P_t σ_sq (h_hat ω₁ k) (Φ_bs ω₁ k) k) v_bar)) μ_bs)
    (hLogCp_int : ∀ k, Integrable (fun ω₂ ↦ Real.logb 2 (hermitianQuadForm
      (matCpBs K_s P_s P_t (z_hat ω₂ k) (Φ_sat ω₂ k) +
        ((∫ ω₁, hermitianQuadForm (matUpBs P_t σ_sq (h_hat ω₁ k) (Φ_bs ω₁ k) k) v_bar ∂μ_bs :
          ℝ) : ℂ) • (1 : Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ)) f_bar)) μ_sat) :
    let ε : Fin K_t → ℝ := fun j ↦
      ∫ ω₁, hermitianQuadForm (matUpBs P_t σ_sq (h_hat ω₁ j) (Φ_bs ω₁ j) j) v_bar ∂μ_bs
    let ε_hat : ℝ := ∫ ω₁, ∑ j : Fin K_t,
      Real.logb 2 (hermitianQuadForm (matUpBs P_t σ_sq (h_hat ω₁ j) (Φ_bs ω₁ j) j) v_bar) ∂μ_bs
    (∑ u : Fin K_s, ∫ ω₂, decoupledGammaPrivateSu P_s P_t σ_sq ε_hat ε
        (g_hat ω₂ u) (Ψ_sat ω₂ u) (z_hat ω₂) (Φ_sat ω₂) f_bar u ∂μ_sat) +
      (∑ k : Fin K_t, ∫ ω₁,
        decoupledGammaPrivateTu P_t σ_sq (h_hat ω₁ k) (Φ_bs ω₁ k) v_bar k ∂μ_bs) ≤
    (∑ u : Fin K_s, ∫ ω₂,
        stackedRatePrivateSu P_s σ_sq (g_hat ω₂ u) (Ψ_sat ω₂ u) f_bar u ∂μ_sat) +
      (∑ k : Fin K_t, ∫ p : Ω_bs × Ω_sat,
        stackedRatePrivateTu P_s P_t σ_sq (h_hat p.1 k) (Φ_bs p.1 k) (z_hat p.2 k)
          (Φ_sat p.2 k) f_bar v_bar k ∂(μ_bs.prod μ_sat)) :=
  ergodic_private_sum_ge_decoupled_channelDep hKs P_s P_t σ_sq hPs hPt hσ g_hat Ψ_sat z_hat
    Φ_sat h_hat Φ_bs (fun _ ↦ f_bar) (fun _ ↦ v_bar) (fun _ ↦ hf) (fun _ ↦ hv) hΨ hΦ_sat
    hΦ_bs hSp_bs_pos hUp_bs_int hSu_int hTu_int hTu_mid_int hTu_dec_int hLogSp_int hLogUp_int
    hLogCp_int

/-- Common-stream Fubini + Jensen decoupling on product probability space `μ_bs.prod μ_sat` for
channel-dependent local precoders `f_bar : Ω_sat → ...` and `v_bar : Ω_bs → ...`
(Eq. (38) step `(a)` → Eq. (39), lines 701–715). -/
theorem commonTu_ergodic_jensen_decoupling_channelDep {Ω_bs Ω_sat M N : Type*}
    [MeasurableSpace Ω_bs] [MeasurableSpace Ω_sat]
    {μ_bs : Measure Ω_bs} {μ_sat : Measure Ω_sat}
    [IsProbabilityMeasure μ_bs] [IsProbabilityMeasure μ_sat]
    [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N] {K_s K_t : ℕ}
    (P_s P_t σ_sq : ℝ) (hPs : 0 ≤ P_s) (hPt : 0 < P_t) (hσ : 0 < σ_sq)
    (h_hat_k : Ω_bs → N → ℂ) (Φ_bs_k : Ω_bs → Matrix N N ℂ)
    (z_hat_k : Ω_sat → M → ℂ) (Φ_sat_k : Ω_sat → Matrix M M ℂ)
    (f_bar : Ω_sat → Fin (K_s + 1) × M → ℂ) (v_bar : Ω_bs → Fin K_t × N → ℂ)
    (hf : ∀ ω₂, normSqVec (f_bar ω₂) = 1) (hv : ∀ ω₁, normSqVec (v_bar ω₁) = 1)
    (hΦ_bs : ∀ ω₁, (Φ_bs_k ω₁).PosSemidef) (hΦ_sat : ∀ ω₂, (Φ_sat_k ω₂).PosSemidef)
    (hUc_int : Integrable (fun ω₁ ↦
      hermitianQuadForm (matUcBs K_t P_t σ_sq (h_hat_k ω₁) (Φ_bs_k ω₁)) (v_bar ω₁)) μ_bs)
    (hLHS_int : Integrable (fun p : Ω_bs × Ω_sat ↦
      stackedRateCommonTu P_s P_t σ_sq (h_hat_k p.1) (Φ_bs_k p.1) (z_hat_k p.2)
        (Φ_sat_k p.2) (f_bar p.2) (v_bar p.1)) (μ_bs.prod μ_sat))
    (hRHS_int : Integrable (fun ω₂ ↦
      decoupledGammaCommonTu P_s P_t
        (∫ ω₁, hermitianQuadForm (matUcBs K_t P_t σ_sq (h_hat_k ω₁) (Φ_bs_k ω₁))
          (v_bar ω₁) ∂μ_bs)
        (z_hat_k ω₂) (Φ_sat_k ω₂) (f_bar ω₂)) μ_sat) :
    ∫ ω₂, decoupledGammaCommonTu P_s P_t
        (∫ ω₁, hermitianQuadForm (matUcBs K_t P_t σ_sq (h_hat_k ω₁) (Φ_bs_k ω₁))
          (v_bar ω₁) ∂μ_bs)
        (z_hat_k ω₂) (Φ_sat_k ω₂) (f_bar ω₂) ∂μ_sat ≤
      ∫ p : Ω_bs × Ω_sat,
        stackedRateCommonTu P_s P_t σ_sq (h_hat_k p.1) (Φ_bs_k p.1) (z_hat_k p.2)
          (Φ_sat_k p.2) (f_bar p.2) (v_bar p.1) ∂(μ_bs.prod μ_sat) := by
  let ω_k : ℝ :=
    ∫ ω₁, hermitianQuadForm (matUcBs K_t P_t σ_sq (h_hat_k ω₁) (Φ_bs_k ω₁)) (v_bar ω₁) ∂μ_bs
  have hω_ge : σ_sq / P_t ≤ ω_k := by
    have h : ∫ _ : Ω_bs, σ_sq / P_t ∂μ_bs ≤ ∫ ω₁,
        hermitianQuadForm (matUcBs K_t P_t σ_sq (h_hat_k ω₁) (Φ_bs_k ω₁)) (v_bar ω₁) ∂μ_bs :=
      integral_mono (integrable_const _) hUc_int
        fun ω₁ ↦ matUcBs_quad_ge_sigma_div (h_hat_k ω₁) (hΦ_bs ω₁) (hv ω₁)
    simpa [ω_k] using h
  have hLHS_rw : (fun p : Ω_bs × Ω_sat ↦
      stackedRateCommonTu P_s P_t σ_sq (h_hat_k p.1) (Φ_bs_k p.1) (z_hat_k p.2)
        (Φ_sat_k p.2) (f_bar p.2) (v_bar p.1)) =
      fun p : Ω_bs × Ω_sat ↦
        Real.logb 2 (1 + hermitianQuadForm (matScBs K_s P_s P_t (z_hat_k p.2)) (f_bar p.2) /
          (hermitianQuadForm (matUcBs K_t P_t σ_sq (h_hat_k p.1) (Φ_bs_k p.1)) (v_bar p.1) +
            hermitianQuadForm (matCcBs K_s P_s P_t (z_hat_k p.2) (Φ_sat_k p.2)) (f_bar p.2))) := by
    ext p
    have hD : 0 < hermitianQuadForm (matUcBs K_t P_t σ_sq (h_hat_k p.1) (Φ_bs_k p.1))
          (v_bar p.1) +
        hermitianQuadForm (matCcBs K_s P_s P_t (z_hat_k p.2) (Φ_sat_k p.2)) (f_bar p.2) :=
      add_pos_of_pos_of_nonneg
        (lt_of_lt_of_le (div_pos hσ hPt)
          (matUcBs_quad_ge_sigma_div (h_hat_k p.1) (hΦ_bs p.1) (hv p.1)))
        (matCcBs_quad_nonneg hPs hPt.le (z_hat_k p.2) (hΦ_sat p.2) (f_bar p.2))
    rw [stackedRateCommonTu_def, hermitianQuadForm_add]
    congr 1; field_simp [hD.ne']; ring
  have hRHS_rw : ∀ ω₂ : Ω_sat,
      decoupledGammaCommonTu P_s P_t ω_k (z_hat_k ω₂) (Φ_sat_k ω₂) (f_bar ω₂) =
        Real.logb 2 (1 + hermitianQuadForm (matScBs K_s P_s P_t (z_hat_k ω₂)) (f_bar ω₂) /
          (ω_k + hermitianQuadForm (matCcBs K_s P_s P_t (z_hat_k ω₂) (Φ_sat_k ω₂))
            (f_bar ω₂))) :=
    fun ω₂ ↦ by
      have hD : 0 < ω_k + hermitianQuadForm
          (matCcBs K_s P_s P_t (z_hat_k ω₂) (Φ_sat_k ω₂)) (f_bar ω₂) :=
        add_pos_of_pos_of_nonneg (lt_of_lt_of_le (div_pos hσ hPt) hω_ge)
          (matCcBs_quad_nonneg hPs hPt.le (z_hat_k ω₂) (hΦ_sat ω₂) (f_bar ω₂))
      rw [decoupledGammaCommonTu_def, logRayleighQuotient_def, hermitianQuadForm_add,
        hermitianQuadForm_add, hermitianQuadForm_ofReal_smul, hermitianQuadForm_one, hf ω₂,
        mul_one]
      have hden_rw : hermitianQuadForm (matCcBs K_s P_s P_t (z_hat_k ω₂) (Φ_sat_k ω₂) +
          ((ω_k : ℝ) : ℂ) • (1 : Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ))
            (f_bar ω₂) =
          ω_k + hermitianQuadForm (matCcBs K_s P_s P_t (z_hat_k ω₂) (Φ_sat_k ω₂))
            (f_bar ω₂) := by
        rw [hermitianQuadForm_add, hermitianQuadForm_ofReal_smul, hermitianQuadForm_one, hf ω₂,
          mul_one, add_comm]
      rw [hden_rw]
      congr 1
      field_simp [hD.ne']; ring
  have hLHS_int' : Integrable (fun p : Ω_bs × Ω_sat ↦
      Real.logb 2 (1 + hermitianQuadForm (matScBs K_s P_s P_t (z_hat_k p.2)) (f_bar p.2) /
        (hermitianQuadForm (matUcBs K_t P_t σ_sq (h_hat_k p.1) (Φ_bs_k p.1)) (v_bar p.1) +
          hermitianQuadForm (matCcBs K_s P_s P_t (z_hat_k p.2) (Φ_sat_k p.2)) (f_bar p.2))))
      (μ_bs.prod μ_sat) := by
    rw [← hLHS_rw]; exact hLHS_int
  rw [hLHS_rw, integral_prod_symm _ hLHS_int']
  refine integral_mono_ae hRHS_int hLHS_int'.integral_prod_right ?_
  filter_upwards [hLHS_int'.prod_left_ae] with ω₂ hω₂
  rw [hRHS_rw ω₂]
  have hcC : 0 < σ_sq / P_t +
      hermitianQuadForm (matCcBs K_s P_s P_t (z_hat_k ω₂) (Φ_sat_k ω₂)) (f_bar ω₂) :=
    add_pos_of_pos_of_nonneg (div_pos hσ hPt)
      (matCcBs_quad_nonneg hPs hPt.le (z_hat_k ω₂) (hΦ_sat ω₂) (f_bar ω₂))
  have hj := (convexOn_logb_one_add_div_add
      (matScBs_quad_nonneg hPs hPt.le (z_hat_k ω₂) (f_bar ω₂)) hcC).map_integral_le
    (continuousOn_logb_one_add_div_add
      (matScBs_quad_nonneg hPs hPt.le (z_hat_k ω₂) (f_bar ω₂)) hcC)
    isClosed_Ici
    (ae_of_all μ_bs fun ω₁ ↦ matUcBs_quad_ge_sigma_div (h_hat_k ω₁) (hΦ_bs ω₁) (hv ω₁))
    hUc_int hω₂
  simpa [Function.comp_def, ω_k] using hj

/-- Common-stream Fubini + Jensen decoupling on product probability space `μ_bs.prod μ_sat` for
fixed unit precoders `(f_bar, v_bar)` (Eq. (38) step `(a)` → Eq. (39), lines 701–715). -/
theorem commonTu_ergodic_jensen_decoupling {Ω_bs Ω_sat M N : Type*}
    [MeasurableSpace Ω_bs] [MeasurableSpace Ω_sat]
    {μ_bs : Measure Ω_bs} {μ_sat : Measure Ω_sat}
    [IsProbabilityMeasure μ_bs] [IsProbabilityMeasure μ_sat]
    [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N] {K_s K_t : ℕ}
    (P_s P_t σ_sq : ℝ) (hPs : 0 ≤ P_s) (hPt : 0 < P_t) (hσ : 0 < σ_sq)
    (h_hat_k : Ω_bs → N → ℂ) (Φ_bs_k : Ω_bs → Matrix N N ℂ)
    (z_hat_k : Ω_sat → M → ℂ) (Φ_sat_k : Ω_sat → Matrix M M ℂ)
    (f_bar : Fin (K_s + 1) × M → ℂ) (v_bar : Fin K_t × N → ℂ)
    (hf : normSqVec f_bar = 1) (hv : normSqVec v_bar = 1)
    (hΦ_bs : ∀ ω₁, (Φ_bs_k ω₁).PosSemidef) (hΦ_sat : ∀ ω₂, (Φ_sat_k ω₂).PosSemidef)
    (hUc_int : Integrable (fun ω₁ ↦
      hermitianQuadForm (matUcBs K_t P_t σ_sq (h_hat_k ω₁) (Φ_bs_k ω₁)) v_bar) μ_bs)
    (hLHS_int : Integrable (fun p : Ω_bs × Ω_sat ↦
      stackedRateCommonTu P_s P_t σ_sq (h_hat_k p.1) (Φ_bs_k p.1) (z_hat_k p.2)
        (Φ_sat_k p.2) f_bar v_bar) (μ_bs.prod μ_sat))
    (hRHS_int : Integrable (fun ω₂ ↦
      decoupledGammaCommonTu P_s P_t
        (∫ ω₁, hermitianQuadForm (matUcBs K_t P_t σ_sq (h_hat_k ω₁) (Φ_bs_k ω₁)) v_bar ∂μ_bs)
        (z_hat_k ω₂) (Φ_sat_k ω₂) f_bar) μ_sat) :
    ∫ ω₂, decoupledGammaCommonTu P_s P_t
        (∫ ω₁, hermitianQuadForm (matUcBs K_t P_t σ_sq (h_hat_k ω₁) (Φ_bs_k ω₁)) v_bar ∂μ_bs)
        (z_hat_k ω₂) (Φ_sat_k ω₂) f_bar ∂μ_sat ≤
      ∫ p : Ω_bs × Ω_sat,
        stackedRateCommonTu P_s P_t σ_sq (h_hat_k p.1) (Φ_bs_k p.1) (z_hat_k p.2)
          (Φ_sat_k p.2) f_bar v_bar ∂(μ_bs.prod μ_sat) :=
  commonTu_ergodic_jensen_decoupling_channelDep P_s P_t σ_sq hPs hPt hσ h_hat_k Φ_bs_k z_hat_k
    Φ_sat_k (fun _ ↦ f_bar) (fun _ ↦ v_bar) (fun _ ↦ hf) (fun _ ↦ hv) hΦ_bs hΦ_sat hUc_int
    hLHS_int hRHS_int

/-! ### 3. Problem `P₂` Additive Separability, Ray Scale Invariance & Remark 5 Mechanisms -/

/-- Satellite-only part of Problem `P₂` objective `distributedObjP2` (depending only on `f_bar` and
the reported constants `ε_hat, ε, ω`, Eq. (40), line 752). -/
noncomputable def distributedSatObjP2 {M : Type*} [Fintype M] [DecidableEq M] {K_s K_t : ℕ}
    (K_t_int : Finset (Fin K_t))
    (hDec : (commonDecoderFinset (K_s := K_s) K_t_int).Nonempty)
    (P_s P_t σ_sq ε_hat : ℝ) (ε ω : Fin K_t → ℝ)
    (g_hat : Fin K_s → M → ℂ) (Ψ_sat : Fin K_s → Matrix M M ℂ)
    (z_hat : Fin K_t → M → ℂ) (Φ_sat : Fin K_t → Matrix M M ℂ)
    (f_bar : Fin (K_s + 1) × M → ℂ) : ℝ :=
  (commonDecoderFinset (K_s := K_s) K_t_int).inf' hDec
      (Sum.elim
        (fun k ↦ decoupledGammaCommonTu P_s P_t (ω k) (z_hat k) (Φ_sat k) f_bar)
        (fun u ↦ stackedRateCommonSu P_s σ_sq (g_hat u) (Ψ_sat u) f_bar)) +
    ∑ u : Fin K_s,
      decoupledGammaPrivateSu P_s P_t σ_sq ε_hat ε (g_hat u) (Ψ_sat u) z_hat Φ_sat f_bar u

/-- Definitional unfolding of `distributedSatObjP2`. -/
theorem distributedSatObjP2_def {M : Type*} [Fintype M] [DecidableEq M] {K_s K_t : ℕ}
    (K_t_int : Finset (Fin K_t)) (hDec : (commonDecoderFinset (K_s := K_s) K_t_int).Nonempty)
    (P_s P_t σ_sq ε_hat : ℝ) (ε ω : Fin K_t → ℝ)
    (g_hat : Fin K_s → M → ℂ) (Ψ_sat : Fin K_s → Matrix M M ℂ)
    (z_hat : Fin K_t → M → ℂ) (Φ_sat : Fin K_t → Matrix M M ℂ)
    (f_bar : Fin (K_s + 1) × M → ℂ) :
    distributedSatObjP2 K_t_int hDec P_s P_t σ_sq ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat f_bar =
      (commonDecoderFinset (K_s := K_s) K_t_int).inf' hDec
          (Sum.elim (fun k ↦ decoupledGammaCommonTu P_s P_t (ω k) (z_hat k) (Φ_sat k) f_bar)
            (fun u ↦ stackedRateCommonSu P_s σ_sq (g_hat u) (Ψ_sat u) f_bar)) +
        ∑ u : Fin K_s,
          decoupledGammaPrivateSu P_s P_t σ_sq ε_hat ε (g_hat u) (Ψ_sat u) z_hat Φ_sat f_bar u := by
  rfl

/-- Terrestrial BS-only part of Problem `P₂` objective `distributedObjP2` (depending only on
`v_bar`, Eq. (40), line 752). -/
noncomputable def distributedBsObjP2 {N : Type*} [Fintype N] [DecidableEq N] {K_t : ℕ}
    (P_t σ_sq : ℝ) (h_hat : Fin K_t → N → ℂ) (Φ_bs : Fin K_t → Matrix N N ℂ)
    (v_bar : Fin K_t × N → ℂ) : ℝ :=
  ∑ k : Fin K_t, decoupledGammaPrivateTu P_t σ_sq (h_hat k) (Φ_bs k) v_bar k

/-- Definitional unfolding of `distributedBsObjP2`. -/
theorem distributedBsObjP2_def {N : Type*} [Fintype N] [DecidableEq N] {K_t : ℕ}
    (P_t σ_sq : ℝ) (h_hat : Fin K_t → N → ℂ) (Φ_bs : Fin K_t → Matrix N N ℂ)
    (v_bar : Fin K_t × N → ℂ) :
    distributedBsObjP2 P_t σ_sq h_hat Φ_bs v_bar =
      ∑ k : Fin K_t, decoupledGammaPrivateTu P_t σ_sq (h_hat k) (Φ_bs k) v_bar k := by rfl

/-- Exact additive separability of Problem `P₂` into a satellite-only problem and a BS-only
problem without CSIT sharing (Section III-B, Eq. (40), lines 752–766). -/
theorem distributedObjP2_eq_add {M N : Type*} [Fintype M] [DecidableEq M]
    [Fintype N] [DecidableEq N] {K_s K_t : ℕ}
    (K_t_int : Finset (Fin K_t)) (hDec : (commonDecoderFinset (K_s := K_s) K_t_int).Nonempty)
    (P_s P_t σ_sq ε_hat : ℝ) (ε ω : Fin K_t → ℝ)
    (g_hat : Fin K_s → M → ℂ) (Ψ_sat : Fin K_s → Matrix M M ℂ)
    (z_hat : Fin K_t → M → ℂ) (Φ_sat : Fin K_t → Matrix M M ℂ)
    (h_hat : Fin K_t → N → ℂ) (Φ_bs : Fin K_t → Matrix N N ℂ)
    (f_bar : Fin (K_s + 1) × M → ℂ) (v_bar : Fin K_t × N → ℂ) :
    distributedObjP2 K_t_int hDec P_s P_t σ_sq ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat h_hat Φ_bs
        f_bar v_bar =
      distributedSatObjP2 K_t_int hDec P_s P_t σ_sq ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat f_bar +
        distributedBsObjP2 P_t σ_sq h_hat Φ_bs v_bar := by
  rw [distributedObjP2_def, distributedSatObjP2_def, distributedBsObjP2_def]

/-- Degree-0 ray scale invariance of `decoupledGammaCommonTu` for `c ≠ 0` (line 767). -/
theorem decoupledGammaCommonTu_smul {M : Type*} [Fintype M] [DecidableEq M] {K_s : ℕ}
    (P_s P_t ω_k : ℝ) (z_hat_k : M → ℂ) (Φ_sat_k : Matrix M M ℂ)
    (f_bar : Fin (K_s + 1) × M → ℂ) {c : ℂ} (hc : c ≠ 0) :
    decoupledGammaCommonTu P_s P_t ω_k z_hat_k Φ_sat_k (c • f_bar) =
      decoupledGammaCommonTu P_s P_t ω_k z_hat_k Φ_sat_k f_bar := by
  rw [decoupledGammaCommonTu_def, decoupledGammaCommonTu_def, logRayleighQuotient_smul _ _ f_bar hc]

/-- Degree-0 ray scale invariance of `decoupledGammaPrivateTu` for `c ≠ 0` (line 767). -/
theorem decoupledGammaPrivateTu_smul {N : Type*} [Fintype N] [DecidableEq N] {K_t : ℕ}
    (P_t σ_sq : ℝ) (h_hat_k : N → ℂ) (Φ_bs_k : Matrix N N ℂ)
    (v_bar : Fin K_t × N → ℂ) (k : Fin K_t) {c : ℂ} (hc : c ≠ 0) :
    decoupledGammaPrivateTu P_t σ_sq h_hat_k Φ_bs_k (c • v_bar) k =
      decoupledGammaPrivateTu P_t σ_sq h_hat_k Φ_bs_k v_bar k := by
  rw [decoupledGammaPrivateTu_def, decoupledGammaPrivateTu_def,
    logRayleighQuotient_smul _ _ v_bar hc]

/-- When `K_t ≥ 1`, `decoupledGammaPrivateSu` fails scale invariance `f̄ ↦ (2 : ℂ) • f̄` unless
ray-normalized (Section III-B line 767 discrepancy). -/
theorem decoupledGammaPrivateSu_not_scale_invariant :
    let g_hat : Fin 1 → ℂ := ![1]
    let z_hat : Fin 1 → Fin 1 → ℂ := fun _ ↦ ![1]
    let Φ_sat : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 0
    let f_bar : Fin (1 + 1) × Fin 1 → ℂ := stackPrecoderSat ![0] (fun _ : Fin 1 ↦ ![1])
    decoupledGammaPrivateSu 1 1 1 0 (fun _ ↦ 1) g_hat 0 z_hat Φ_sat ((2 : ℂ) • f_bar) 0 =
      decoupledGammaPrivateSu 1 1 1 0 (fun _ ↦ 1) g_hat 0 z_hat Φ_sat f_bar 0 - 2 := by
  dsimp only
  let g_hat : Fin 1 → ℂ := ![1]
  let z_hat : Fin 1 → Fin 1 → ℂ := fun _ ↦ ![1]
  let Φ_sat : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 0
  let f_bar : Fin (1 + 1) × Fin 1 → ℂ := stackPrecoderSat ![0] (fun _ : Fin 1 ↦ ![1])
  rw [decoupledGammaPrivateSu_def, decoupledGammaPrivateSu_def, Fin.prod_univ_one]
  simp only [Nat.cast_one, Real.rpow_zero, one_mul, div_one, Real.rpow_one]
  rw [hermitianQuadForm_smul, hermitianQuadForm_smul, hermitianQuadForm_smul]
  have h2sq : Complex.normSq (2 : ℂ) = 4 := by norm_num [Complex.normSq]
  rw [h2sq]
  have hSp : hermitianQuadForm (matSpSat g_hat 0) f_bar = 1 := by
    dsimp [f_bar]
    rw [matSpSat_def, single_vecMulVec_kronecker_eq_streamBlockDiag,
      hermitianQuadForm_streamBlockDiag, Fin.sum_univ_succ, Fin.sum_univ_one]
    simp only [↓reduceIte, stackPrecoderSat_succ, hermitianQuadForm_vecMulVec_self_star, dotProduct,
      Fin.sum_univ_one]
    simp [g_hat]
  have hfbar : normSqVec f_bar = 1 := by
    dsimp [f_bar]
    rw [normSqVec_def, Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_one,
      Fin.sum_univ_one, Fin.sum_univ_one, stackPrecoderSat_zero, stackPrecoderSat_succ]
    simp
  have hD : hermitianQuadForm (matUpSat 1 1 g_hat 0 0) f_bar = 1 := by
    dsimp [f_bar]
    rw [matUpSat_def, hermitianQuadForm_sub, hermitianQuadForm_add, privStreamProj_def,
      diagonal_kronecker_eq_streamBlockDiag, hermitianQuadForm_streamBlockDiag,
      hermitianQuadForm_ofReal_smul, hermitianQuadForm_one, hfbar, Fin.sum_univ_succ,
      Fin.sum_univ_one, hSp]
    simp only [Fin.cases_zero, Fin.cases_succ, zero_smul, one_smul, hermitianQuadForm_zero,
      zero_add, add_zero, stackPrecoderSat_succ, hermitianQuadForm_vecMulVec_self_star]
    simp [g_hat, dotProduct]
  have hN : hermitianQuadForm (matSpSat g_hat 0 + matUpSat 1 1 g_hat 0 0) f_bar = 2 := by
    rw [hermitianQuadForm_add, hSp, hD]; norm_num
  have hL : hermitianQuadForm
      (matCpBs 1 1 1 (z_hat 0) (Φ_sat 0) +
        ((1 : ℝ) : ℂ) • (1 : Matrix (Fin (1 + 1) × Fin 1) (Fin (1 + 1) × Fin 1) ℂ)) f_bar = 2 := by
    dsimp [f_bar]
    rw [hermitianQuadForm_add, matCpBs_def, privStreamProj_def,
      diagonal_kronecker_eq_streamBlockDiag, hermitianQuadForm_ofReal_smul,
      hermitianQuadForm_streamBlockDiag, Fin.sum_univ_succ, Fin.sum_univ_one]
    simp only [Fin.cases_zero, Fin.cases_succ, zero_smul, one_smul, hermitianQuadForm_zero,
      zero_add, hermitianQuadForm_one, stackPrecoderSat_succ, hermitianQuadForm_add,
      hermitianQuadForm_vecMulVec_self_star, dotProduct, Fin.sum_univ_one]
    rw [show normSqVec (stackPrecoderSat ![0] (fun _ : Fin 1 ↦ ![1])) = 1 from hfbar]
    simp [z_hat, Φ_sat]; norm_num
  rw [Fin.prod_univ_one]
  change Real.logb 2 ((4 * hermitianQuadForm (matSpSat g_hat 0 + matUpSat 1 1 g_hat 0 0) f_bar) /
      (4 * hermitianQuadForm (matUpSat 1 1 g_hat 0 0) f_bar *
        (4 * hermitianQuadForm (matCpBs 1 1 1 (z_hat 0) (Φ_sat 0) + ((1 : ℝ) : ℂ) •
          (1 : Matrix (Fin (1 + 1) × Fin 1) (Fin (1 + 1) × Fin 1) ℂ)) f_bar))) =
    Real.logb 2 (hermitianQuadForm (matSpSat g_hat 0 + matUpSat 1 1 g_hat 0 0) f_bar /
      (hermitianQuadForm (matUpSat 1 1 g_hat 0 0) f_bar *
        hermitianQuadForm (matCpBs 1 1 1 (z_hat 0) (Φ_sat 0) + ((1 : ℝ) : ℂ) •
          (1 : Matrix (Fin (1 + 1) × Fin 1) (Fin (1 + 1) × Fin 1) ℂ)) f_bar)) - 2
  rw [hN, hD, hL]
  have h42 : (4 * 2 : ℝ) / (4 * 1 * (4 * 2)) = 1 / 4 := by norm_num
  have h22 : (2 : ℝ) / (1 * 2) = 1 := by norm_num
  rw [h42, h22, Real.logb_one, zero_sub]
  have hinv4 : (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) := by norm_num
  rw [hinv4, Real.logb_rpow zero_lt_two one_lt_two.ne']

/-- Remark 5(i) Average report constant `ε_k = 𝔼[v̄ᴴ U_{p,k}^{bs} v̄]` (lines 836, 860). -/
noncomputable def avgReportEps {Ω N : Type*} [MeasurableSpace Ω] (μ_bs : Measure Ω)
    [Fintype N] [DecidableEq N] {K_t : ℕ} (P_t σ_sq : ℝ)
    (h_hat_k : Ω → N → ℂ) (Φ_bs_k : Ω → Matrix N N ℂ) (v_bar : Ω → Fin K_t × N → ℂ)
    (k : Fin K_t) : ℝ :=
  ∫ ω, hermitianQuadForm (matUpBs P_t σ_sq (h_hat_k ω) (Φ_bs_k ω) k) (v_bar ω) ∂μ_bs

theorem avgReportEps_def {Ω N : Type*} [MeasurableSpace Ω] (μ_bs : Measure Ω)
    [Fintype N] [DecidableEq N] {K_t : ℕ} (P_t σ_sq : ℝ)
    (h_hat_k : Ω → N → ℂ) (Φ_bs_k : Ω → Matrix N N ℂ) (v_bar : Ω → Fin K_t × N → ℂ)
    (k : Fin K_t) :
    avgReportEps μ_bs P_t σ_sq h_hat_k Φ_bs_k v_bar k =
      ∫ ω, hermitianQuadForm (matUpBs P_t σ_sq (h_hat_k ω) (Φ_bs_k ω) k) (v_bar ω) ∂μ_bs := by
  rfl

/-- Remark 5(i) Average IUI-restoration report constant `ε̂ = 𝔼[∑_j log₂(v̄ᴴ U_{p,j}^{bs} v̄)]`
(lines 668, 836). -/
noncomputable def avgReportEpsHat {Ω N : Type*} [MeasurableSpace Ω] (μ_bs : Measure Ω)
    [Fintype N] [DecidableEq N] {K_t : ℕ} (P_t σ_sq : ℝ)
    (h_hat : Ω → Fin K_t → N → ℂ) (Φ_bs : Ω → Fin K_t → Matrix N N ℂ)
    (v_bar : Ω → Fin K_t × N → ℂ) : ℝ :=
  ∫ ω, ∑ j : Fin K_t,
    Real.logb 2 (hermitianQuadForm (matUpBs P_t σ_sq (h_hat ω j) (Φ_bs ω j) j) (v_bar ω)) ∂μ_bs

theorem avgReportEpsHat_def {Ω N : Type*} [MeasurableSpace Ω] (μ_bs : Measure Ω)
    [Fintype N] [DecidableEq N] {K_t : ℕ} (P_t σ_sq : ℝ)
    (h_hat : Ω → Fin K_t → N → ℂ) (Φ_bs : Ω → Fin K_t → Matrix N N ℂ)
    (v_bar : Ω → Fin K_t × N → ℂ) :
    avgReportEpsHat μ_bs P_t σ_sq h_hat Φ_bs v_bar =
      ∫ ω, ∑ j : Fin K_t,
        Real.logb 2 (hermitianQuadForm (matUpBs P_t σ_sq (h_hat ω j) (Φ_bs ω j) j) (v_bar ω))
        ∂μ_bs := by rfl

/-- Remark 5(i) Average common-stream report constant `ω_k = 𝔼[v̄ᴴ U_{c,k}^{bs} v̄]` (line 860). -/
noncomputable def avgReportOmega {Ω N : Type*} [MeasurableSpace Ω] (μ_bs : Measure Ω)
    [Fintype N] [DecidableEq N] (K_t : ℕ) (P_t σ_sq : ℝ)
    (h_hat_k : Ω → N → ℂ) (Φ_bs_k : Ω → Matrix N N ℂ) (v_bar : Ω → Fin K_t × N → ℂ) : ℝ :=
  ∫ ω, hermitianQuadForm (matUcBs K_t P_t σ_sq (h_hat_k ω) (Φ_bs_k ω)) (v_bar ω) ∂μ_bs

theorem avgReportOmega_def {Ω N : Type*} [MeasurableSpace Ω] (μ_bs : Measure Ω)
    [Fintype N] [DecidableEq N] (K_t : ℕ) (P_t σ_sq : ℝ)
    (h_hat_k : Ω → N → ℂ) (Φ_bs_k : Ω → Matrix N N ℂ) (v_bar : Ω → Fin K_t × N → ℂ) :
    avgReportOmega μ_bs K_t P_t σ_sq h_hat_k Φ_bs_k v_bar =
      ∫ ω, hermitianQuadForm (matUcBs K_t P_t σ_sq (h_hat_k ω) (Φ_bs_k ω)) (v_bar ω)
        ∂μ_bs := by rfl

/-- Remark 5(ii) Instantaneous report `ε_k = v̄ᴴ U_{p,k}^{bs} v̄` (line 870). -/
noncomputable def instReportEps {N : Type*} [Fintype N] [DecidableEq N] {K_t : ℕ}
    (P_t σ_sq : ℝ) (h_hat_k : N → ℂ) (Φ_bs_k : Matrix N N ℂ)
    (v_bar : Fin K_t × N → ℂ) (k : Fin K_t) : ℝ :=
  hermitianQuadForm (matUpBs P_t σ_sq h_hat_k Φ_bs_k k) v_bar

theorem instReportEps_def {N : Type*} [Fintype N] [DecidableEq N] {K_t : ℕ}
    (P_t σ_sq : ℝ) (h_hat_k : N → ℂ) (Φ_bs_k : Matrix N N ℂ)
    (v_bar : Fin K_t × N → ℂ) (k : Fin K_t) :
    instReportEps P_t σ_sq h_hat_k Φ_bs_k v_bar k =
      hermitianQuadForm (matUpBs P_t σ_sq h_hat_k Φ_bs_k k) v_bar := by rfl

/-- Remark 5(ii) Instantaneous IUI-restoration report `ε̂ = ∑_j log₂(v̄ᴴ U_{p,j}^{bs} v̄)`. -/
noncomputable def instReportEpsHat {N : Type*} [Fintype N] [DecidableEq N] {K_t : ℕ}
    (P_t σ_sq : ℝ) (h_hat : Fin K_t → N → ℂ) (Φ_bs : Fin K_t → Matrix N N ℂ)
    (v_bar : Fin K_t × N → ℂ) : ℝ :=
  ∑ j : Fin K_t, Real.logb 2 (hermitianQuadForm (matUpBs P_t σ_sq (h_hat j) (Φ_bs j) j) v_bar)

theorem instReportEpsHat_def {N : Type*} [Fintype N] [DecidableEq N] {K_t : ℕ}
    (P_t σ_sq : ℝ) (h_hat : Fin K_t → N → ℂ) (Φ_bs : Fin K_t → Matrix N N ℂ)
    (v_bar : Fin K_t × N → ℂ) :
    instReportEpsHat P_t σ_sq h_hat Φ_bs v_bar = ∑ j : Fin K_t,
      Real.logb 2 (hermitianQuadForm (matUpBs P_t σ_sq (h_hat j) (Φ_bs j) j) v_bar) := by rfl

/-- Remark 5(ii) Instantaneous common-stream report `ω_k = v̄ᴴ U_{c,k}^{bs} v̄` (line 870). -/
noncomputable def instReportOmega {N : Type*} [Fintype N] [DecidableEq N] (K_t : ℕ)
    (P_t σ_sq : ℝ) (h_hat_k : N → ℂ) (Φ_bs_k : Matrix N N ℂ) (v_bar : Fin K_t × N → ℂ) : ℝ :=
  hermitianQuadForm (matUcBs K_t P_t σ_sq h_hat_k Φ_bs_k) v_bar

theorem instReportOmega_def {N : Type*} [Fintype N] [DecidableEq N] (K_t : ℕ)
    (P_t σ_sq : ℝ) (h_hat_k : N → ℂ) (Φ_bs_k : Matrix N N ℂ) (v_bar : Fin K_t × N → ℂ) :
    instReportOmega K_t P_t σ_sq h_hat_k Φ_bs_k v_bar =
      hermitianQuadForm (matUcBs K_t P_t σ_sq h_hat_k Φ_bs_k) v_bar := by rfl

/-- Remark 5(iii) Zero report constant `ε_k = 0` (line 881). -/
def zeroReportEps {K_t : ℕ} : Fin K_t → ℝ := fun _ ↦ 0

theorem zeroReportEps_def {K_t : ℕ} (k : Fin K_t) : (zeroReportEps (K_t := K_t)) k = 0 := by rfl

/-- Remark 5(iii) Zero report constant `ε̂ = 0` (line 881). -/
def zeroReportEpsHat : ℝ := 0

theorem zeroReportEpsHat_def : zeroReportEpsHat = 0 := by rfl

/-- Remark 5(iii) Zero report constant `ω_k = 0` (line 881). -/
def zeroReportOmega {K_t : ℕ} : Fin K_t → ℝ := fun _ ↦ 0

theorem zeroReportOmega_def {K_t : ℕ} (k : Fin K_t) : (zeroReportOmega (K_t := K_t)) k = 0 := by rfl

/-- Zero-gap exactness of Remark 5(ii) Instantaneous common-stream report (lines 870–875):
when `‖f̄‖² = 1` and `ω_k = instReportOmega ...`, `decoupledGammaCommonTu` equals
`stackedRateCommonTu` identically with zero Jensen gap. -/
theorem decoupledGammaCommonTu_instReport_eq {M N : Type*} [Fintype M] [DecidableEq M]
    [Fintype N] [DecidableEq N] {K_s K_t : ℕ}
    (P_s P_t σ_sq : ℝ) (h_hat_k : N → ℂ) (Φ_bs_k : Matrix N N ℂ)
    (z_hat_k : M → ℂ) (Φ_sat_k : Matrix M M ℂ)
    (f_bar : Fin (K_s + 1) × M → ℂ) (v_bar : Fin K_t × N → ℂ)
    (hf : normSqVec f_bar = 1) :
    decoupledGammaCommonTu P_s P_t (instReportOmega K_t P_t σ_sq h_hat_k Φ_bs_k v_bar)
        z_hat_k Φ_sat_k f_bar =
      stackedRateCommonTu P_s P_t σ_sq h_hat_k Φ_bs_k z_hat_k Φ_sat_k f_bar v_bar := by
  rw [decoupledGammaCommonTu_def, instReportOmega_def, stackedRateCommonTu_def,
    logRayleighQuotient_def, hermitianQuadForm_add, hermitianQuadForm_add,
    hermitianQuadForm_add, hermitianQuadForm_ofReal_smul, hermitianQuadForm_one, hf, mul_one]
  congr 2 <;> ring

/-- High-SNR lower bound of Remark 5(ii) Instantaneous private-stream report: setting `ε` and `ε̂`
to instantaneous BS IUI values gives a rigorous lower bound on the stacked private sum rate with
zero Jensen loss. -/
theorem private_sum_instReport_le_stacked {M N : Type*} [Fintype M] [DecidableEq M]
    [Fintype N] [DecidableEq N] {K_s K_t : ℕ} (hKs : 0 < K_s)
    (P_s P_t σ_sq : ℝ)
    (g_hat : Fin K_s → M → ℂ) (Ψ_sat : Fin K_s → Matrix M M ℂ)
    (z_hat : Fin K_t → M → ℂ) (Φ_sat : Fin K_t → Matrix M M ℂ)
    (h_hat : Fin K_t → N → ℂ) (Φ_bs : Fin K_t → Matrix N N ℂ)
    (f_bar : Fin (K_s + 1) × M → ℂ) (v_bar : Fin K_t × N → ℂ)
    (hf : normSqVec f_bar = 1)
    (hSp_bs_pos : ∀ k, 0 < hermitianQuadForm (matSpBs (h_hat k) k) v_bar)
    (hUp_sat_pos : ∀ u, 0 < hermitianQuadForm (matUpSat P_s σ_sq (g_hat u) (Ψ_sat u) u) f_bar)
    (hSp_sat_nonneg : ∀ u, 0 ≤ hermitianQuadForm (matSpSat (g_hat u) u) f_bar)
    (hUp_bs_pos : ∀ k, 0 < hermitianQuadForm (matUpBs P_t σ_sq (h_hat k) (Φ_bs k) k) v_bar)
    (hCp_pos : ∀ k, 0 < hermitianQuadForm (matCpBs K_s P_s P_t (z_hat k) (Φ_sat k)) f_bar +
      hermitianQuadForm (matUpBs P_t σ_sq (h_hat k) (Φ_bs k) k) v_bar) :
    (∑ u : Fin K_s, decoupledGammaPrivateSu P_s P_t σ_sq
        (instReportEpsHat P_t σ_sq h_hat Φ_bs v_bar)
        (fun j ↦ instReportEps P_t σ_sq (h_hat j) (Φ_bs j) v_bar j)
        (g_hat u) (Ψ_sat u) z_hat Φ_sat f_bar u) +
      (∑ k : Fin K_t, decoupledGammaPrivateTu P_t σ_sq (h_hat k) (Φ_bs k) v_bar k) ≤
    (∑ u : Fin K_s, stackedRatePrivateSu P_s σ_sq (g_hat u) (Ψ_sat u) f_bar u) +
      (∑ k : Fin K_t, stackedRatePrivateTu P_s P_t σ_sq (h_hat k) (Φ_bs k) (z_hat k) (Φ_sat k)
        f_bar v_bar k) := by
  have hCp_inst_pos : ∀ k, 0 < hermitianQuadForm
      (matCpBs K_s P_s P_t (z_hat k) (Φ_sat k) +
        ((instReportEps P_t σ_sq (h_hat k) (Φ_bs k) v_bar k : ℝ) : ℂ) •
          (1 : Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ)) f_bar := fun k ↦ by
    rw [hermitianQuadForm_add, hermitianQuadForm_ofReal_smul, hermitianQuadForm_one, hf, mul_one,
      instReportEps_def]
    exact hCp_pos k
  have hid := private_sum_decoupled_identity hKs P_s P_t σ_sq
    (fun j ↦ instReportEps P_t σ_sq (h_hat j) (Φ_bs j) v_bar j)
    g_hat Ψ_sat z_hat Φ_sat h_hat Φ_bs f_bar v_bar hUp_sat_pos hSp_sat_nonneg hSp_bs_pos
    hUp_bs_pos hCp_inst_pos
  dsimp only at hid
  rw [← instReportEpsHat_def] at hid
  rw [← hid]
  refine add_le_add (le_refl _) (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [hermitianQuadForm_add, hermitianQuadForm_ofReal_smul, hermitianQuadForm_one, hf, mul_one,
    instReportEps_def, stackedRatePrivateTu_def, hermitianQuadForm_add]
  have hD : 0 < hermitianQuadForm (matUpBs P_t σ_sq (h_hat k) (Φ_bs k) k) v_bar +
      hermitianQuadForm (matCpBs K_s P_s P_t (z_hat k) (Φ_sat k)) f_bar := by linarith [hCp_pos k]
  rw [add_comm (hermitianQuadForm (matCpBs K_s P_s P_t (z_hat k) (Φ_sat k)) f_bar)
    (hermitianQuadForm (matUpBs P_t σ_sq (h_hat k) (Φ_bs k) k) v_bar)]
  simpa only [add_assoc] using highSnr_logb_lower_bound (hSp_bs_pos k) hD

/-- Monotonicity of `decoupledGammaCommonTu` wrt reported `ω_k` (larger reported BS interference
lowers common-stream rate, explaining Zero report optimism in Remark 5(iii)). -/
theorem decoupledGammaCommonTu_antitone_omega {M : Type*} [Fintype M] [DecidableEq M] {K_s : ℕ}
    (P_s P_t : ℝ) (z_hat_k : M → ℂ) (Φ_sat_k : Matrix M M ℂ) (f_bar : Fin (K_s + 1) × M → ℂ)
    (hf : normSqVec f_bar = 1) {ω₁ ω₂ : ℝ} (hω : ω₁ ≤ ω₂)
    (hS : 0 ≤ hermitianQuadForm (matScBs K_s P_s P_t z_hat_k) f_bar)
    (hD₁ : 0 < hermitianQuadForm (matCcBs K_s P_s P_t z_hat_k Φ_sat_k) f_bar + ω₁) :
    decoupledGammaCommonTu P_s P_t ω₂ z_hat_k Φ_sat_k f_bar ≤
      decoupledGammaCommonTu P_s P_t ω₁ z_hat_k Φ_sat_k f_bar := by
  have hω_eq : ∀ w : ℝ, hermitianQuadForm (matScBs K_s P_s P_t z_hat_k +
      matCcBs K_s P_s P_t z_hat_k Φ_sat_k +
      ((w : ℝ) : ℂ) • (1 : Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ)) f_bar =
      hermitianQuadForm (matScBs K_s P_s P_t z_hat_k) f_bar +
        hermitianQuadForm (matCcBs K_s P_s P_t z_hat_k Φ_sat_k) f_bar + w := fun w ↦ by
    rw [hermitianQuadForm_add, hermitianQuadForm_add, hermitianQuadForm_ofReal_smul,
      hermitianQuadForm_one, hf, mul_one]
  have hd_eq : ∀ w : ℝ, hermitianQuadForm (matCcBs K_s P_s P_t z_hat_k Φ_sat_k +
      ((w : ℝ) : ℂ) • (1 : Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ)) f_bar =
      hermitianQuadForm (matCcBs K_s P_s P_t z_hat_k Φ_sat_k) f_bar + w := fun w ↦ by
    rw [hermitianQuadForm_add, hermitianQuadForm_ofReal_smul, hermitianQuadForm_one, hf, mul_one]
  rw [decoupledGammaCommonTu_def, decoupledGammaCommonTu_def, logRayleighQuotient_def,
    logRayleighQuotient_def, hω_eq ω₂, hω_eq ω₁, hd_eq ω₂, hd_eq ω₁]
  set S := hermitianQuadForm (matScBs K_s P_s P_t z_hat_k) f_bar
  set C := hermitianQuadForm (matCcBs K_s P_s P_t z_hat_k Φ_sat_k) f_bar
  have hD₂ : 0 < C + ω₂ := by linarith
  have h1 : (S + C + ω₂) / (C + ω₂) = 1 + S / (C + ω₂) := by field_simp; ring
  have h2 : (S + C + ω₁) / (C + ω₁) = 1 + S / (C + ω₁) := by field_simp; ring
  rw [h1, h2]
  refine Real.logb_le_logb_of_le one_lt_two (by positivity) ?_
  linarith [div_le_div_of_nonneg_left hS hD₁ (by linarith : C + ω₁ ≤ C + ω₂)]

/-- Antitonicity of `decoupledGammaPrivateSu` wrt each reported BS IUI constant `ε j` (larger `ε j`
increases leakage penalty, explaining Zero report `ε_j = 0` optimism in Remark 5(iii)). -/
theorem decoupledGammaPrivateSu_antitone_eps {M : Type*} [Fintype M] [DecidableEq M]
    {K_s K_t : ℕ} (hKs : 0 < K_s)
    (P_s P_t σ_sq ε_hat : ℝ) (g_hat_u : M → ℂ) (Ψ_sat_u : Matrix M M ℂ)
    (z_hat : Fin K_t → M → ℂ) (Φ_sat : Fin K_t → Matrix M M ℂ)
    (f_bar : Fin (K_s + 1) × M → ℂ) (u : Fin K_s) (hf : normSqVec f_bar = 1)
    {ε₁ ε₂ : Fin K_t → ℝ} (hε : ∀ j, ε₁ j ≤ ε₂ j)
    (hNum : 0 < hermitianQuadForm (matSpSat g_hat_u u + matUpSat P_s σ_sq g_hat_u Ψ_sat_u u) f_bar)
    (hDen : 0 < hermitianQuadForm (matUpSat P_s σ_sq g_hat_u Ψ_sat_u u) f_bar)
    (hC₁ : ∀ j, 0 < hermitianQuadForm (matCpBs K_s P_s P_t (z_hat j) (Φ_sat j)) f_bar + ε₁ j) :
    decoupledGammaPrivateSu P_s P_t σ_sq ε_hat ε₂ g_hat_u Ψ_sat_u z_hat Φ_sat f_bar u ≤
      decoupledGammaPrivateSu P_s P_t σ_sq ε_hat ε₁ g_hat_u Ψ_sat_u z_hat Φ_sat f_bar u := by
  rw [decoupledGammaPrivateSu_def, decoupledGammaPrivateSu_def]
  have hKs_pos : (0 : ℝ) < (K_s : ℝ) := Nat.cast_pos.mpr hKs
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (ε_hat / (K_s : ℝ)) := by positivity
  have hq : ∀ (ε : Fin K_t → ℝ) (j : Fin K_t), hermitianQuadForm
      (matCpBs K_s P_s P_t (z_hat j) (Φ_sat j) + ((ε j : ℝ) : ℂ) •
        (1 : Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ)) f_bar =
      hermitianQuadForm (matCpBs K_s P_s P_t (z_hat j) (Φ_sat j)) f_bar + ε j := fun ε j ↦ by
    rw [hermitianQuadForm_add, hermitianQuadForm_ofReal_smul, hermitianQuadForm_one, hf, mul_one]
  have hprod_le : ∏ j : Fin K_t, hermitianQuadForm (matCpBs K_s P_s P_t (z_hat j) (Φ_sat j) +
        ((ε₁ j : ℝ) : ℂ) • (1 : Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ)) f_bar ≤
      ∏ j : Fin K_t, hermitianQuadForm (matCpBs K_s P_s P_t (z_hat j) (Φ_sat j) +
        ((ε₂ j : ℝ) : ℂ) • (1 : Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ)) f_bar :=
    Finset.prod_le_prod₀ (fun j _ ↦ by rw [hq]; exact (hC₁ j).le)
      (fun j _ ↦ by rw [hq, hq]; linarith [hε j])
  have hP₁ : 0 < ∏ j : Fin K_t, hermitianQuadForm (matCpBs K_s P_s P_t (z_hat j) (Φ_sat j) +
      ((ε₁ j : ℝ) : ℂ) • (1 : Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ)) f_bar :=
    Finset.prod_pos fun j _ ↦ by rw [hq]; exact hC₁ j
  have hP₁_rpow : 0 < (∏ j : Fin K_t, hermitianQuadForm (matCpBs K_s P_s P_t (z_hat j) (Φ_sat j) +
      ((ε₁ j : ℝ) : ℂ) • (1 : Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ)) f_bar) ^
      (1 / (K_s : ℝ)) := Real.rpow_pos_of_pos hP₁ _
  have hrpow_le := Real.rpow_le_rpow hP₁.le hprod_le (one_div_nonneg.mpr hKs_pos.le)
  refine Real.logb_le_logb_of_le one_lt_two (div_pos (mul_pos h2pos hNum)
    (mul_pos hDen (Real.rpow_pos_of_pos (lt_of_lt_of_le hP₁ hprod_le) _))) ?_
  refine div_le_div_of_nonneg_left (mul_pos h2pos hNum).le (mul_pos hDen hP₁_rpow) ?_
  exact mul_le_mul_of_nonneg_left hrpow_le hDen.le

/-- Monotonicity of `decoupledGammaPrivateSu` wrt the IUI-restoration scalar `ε_hat`. -/
theorem decoupledGammaPrivateSu_monotone_epsHat {M : Type*} [Fintype M] [DecidableEq M]
    {K_s K_t : ℕ} (hKs : 0 < K_s) (P_s P_t σ_sq : ℝ) (ε : Fin K_t → ℝ)
    (g_hat_u : M → ℂ) (Ψ_sat_u : Matrix M M ℂ) (z_hat : Fin K_t → M → ℂ)
    (Φ_sat : Fin K_t → Matrix M M ℂ) (f_bar : Fin (K_s + 1) × M → ℂ) (u : Fin K_s)
    {ε_hat₁ ε_hat₂ : ℝ} (hε : ε_hat₁ ≤ ε_hat₂)
    (hNum : 0 < hermitianQuadForm (matSpSat g_hat_u u + matUpSat P_s σ_sq g_hat_u Ψ_sat_u u) f_bar)
    (hDen : 0 < hermitianQuadForm (matUpSat P_s σ_sq g_hat_u Ψ_sat_u u) f_bar)
    (hP : 0 < ∏ j : Fin K_t, hermitianQuadForm (matCpBs K_s P_s P_t (z_hat j) (Φ_sat j) +
      ((ε j : ℝ) : ℂ) • (1 : Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ)) f_bar) :
    decoupledGammaPrivateSu P_s P_t σ_sq ε_hat₁ ε g_hat_u Ψ_sat_u z_hat Φ_sat f_bar u ≤
      decoupledGammaPrivateSu P_s P_t σ_sq ε_hat₂ ε g_hat_u Ψ_sat_u z_hat Φ_sat f_bar u := by
  rw [decoupledGammaPrivateSu_def, decoupledGammaPrivateSu_def]
  have hP_rpow : 0 < (∏ j : Fin K_t, hermitianQuadForm (matCpBs K_s P_s P_t (z_hat j) (Φ_sat j) +
      ((ε j : ℝ) : ℂ) • (1 : Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ)) f_bar) ^
      (1 / (K_s : ℝ)) := Real.rpow_pos_of_pos hP _
  have h2pow : (2 : ℝ) ^ (ε_hat₁ / (K_s : ℝ)) ≤ (2 : ℝ) ^ (ε_hat₂ / (K_s : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (div_le_div_of_nonneg_right hε (by positivity))
  refine Real.logb_le_logb_of_le one_lt_two (by positivity) ?_
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2pow hNum.le)
    (mul_pos hDen hP_rpow).le

end Papers.arxiv_2309_06325
