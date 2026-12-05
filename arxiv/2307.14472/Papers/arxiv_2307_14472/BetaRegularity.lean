module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Bialas, Zdzislaw Burda, Desmond A.
   Johnston, "R\'enyi Entropy of Zeta-Urns", arXiv:2307.14472 (v1),
   https://arxiv.org/abs/2307.14472, DOI: https://doi.org/10.1103/PhysRevE.108.064108. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2307_14472.ThermoPotential

import PaperLib.Analysis.SpecialFunctions.RealPolylog
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Inverse-Temperature `C^1` Regularity of the Thermodynamic Potential

Formalizes global `C^1` regularity of the thermodynamic potential `β ↦ thermoPotential β r`
with respect to the inverse temperature `β : ℝ` for fixed `r ∈ (0, 1)` from
*R\'enyi Entropy of Zeta-Urns* (`arXiv:2307.14472v1`):

* `polylogBetaDeriv`: series representation of `∂_β Li_β(e^{-α})` for `α > 0`, with
  `polylogBetaDeriv_neg`, `hasDerivAt_polylog_beta`, and `hasDerivAt_generatingFun_beta`.
* `continuous_thermoPotential_beta`, `tendsto_saddleAlpha_beta_nhdsLT`,
  `tendsto_polylog_beta_alpha_nhdsLT`, `tendsto_polylogBetaDeriv_nhdsLT`: continuity and
  approach to the phase boundary `critR β = r` from below in `β`.
* `hasDerivAt_thermoPotential_beta`, `continuous_deriv_thermoPotential_beta`,
  `deriv_thermoPotential_beta_neg`: global `C^1` differentiability of `β ↦ thermoPotential β r`
  on `ℝ` and strict negativity `∂_β φ(β, r) < 0`.

## Main declarations

* `polylogBetaDeriv`, `polylogBetaDeriv_def`, `summable_polylogBetaDeriv_term`,
  `polylogBetaDeriv_neg`, `hasDerivAt_polylog_beta`, `hasDerivAt_generatingFun_beta`.
* `continuous_thermoPotential_beta`, `tendsto_saddleAlpha_beta_nhdsLT`,
  `tendsto_polylog_beta_alpha_nhdsLT`, `tendsto_polylogBetaDeriv_nhdsLT`.
* `hasDerivAt_thermoPotential_beta`, `continuous_deriv_thermoPotential_beta`,
  `deriv_thermoPotential_beta_neg`.

## Source correspondence

* `main.tex` (`arXiv:2307.14472v1`):
  - Eqs. `(\ref{hphi})`--`(\ref{h1})` (`L232-L256`), `(\ref{pr2})`, `(\ref{phi_cond})`
    (`L289-L308`): `hasDerivAt_thermoPotential_beta`, `continuous_deriv_thermoPotential_beta`,
    `deriv_thermoPotential_beta_neg`.
-/

public section

namespace Papers.arxiv_2307_14472

open scoped BigOperators Finset Topology ContDiff
open Filter

/-! ### Inverse-Temperature Derivative of `Real.polylog` and `generatingFun` -/

/-- Inverse-temperature derivative `∂_β Li_β(e^{-α}) = -∑' n, log(n+1) e^{-(n+1)α} / (n+1)^β`. -/
noncomputable def polylogBetaDeriv (β α : ℝ) : ℝ :=
  -∑' n : ℕ, Real.log (n + 1 : ℝ) * (Real.exp (-α)) ^ (n + 1) / (n + 1 : ℝ) ^ β

/-- Definitional formula for `polylogBetaDeriv`. -/
theorem polylogBetaDeriv_def (β α : ℝ) :
    polylogBetaDeriv β α =
      -∑' n : ℕ, Real.log (n + 1 : ℝ) * (Real.exp (-α)) ^ (n + 1) / (n + 1 : ℝ) ^ β := by
  dsimp only [polylogBetaDeriv]

/-- Summability of the defining series of `polylogBetaDeriv β α` for `α > 0`. -/
theorem summable_polylogBetaDeriv_term (β : ℝ) {α : ℝ} (hα : 0 < α) :
    Summable (fun n : ℕ ↦
      Real.log (n + 1 : ℝ) * (Real.exp (-α)) ^ (n + 1) / (n + 1 : ℝ) ^ β) := by
  let m : ℕ := Nat.ceil (max 0 (-β) + 1)
  have hm : -β + 1 ≤ (m : ℝ) := by linarith [le_max_right 0 (-β), Nat.le_ceil (max 0 (-β) + 1)]
  have hz : |Real.exp (-α)| < 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]; linarith
  have hmaj : Summable (fun n : ℕ ↦ (Real.exp (-α)) ^ (n + 1) / (n + 1 : ℝ) ^ (-(m : ℝ))) :=
    Real.summable_polylog_term (-(m : ℝ)) hz
  refine hmaj.of_nonneg_of_le (fun n ↦ div_nonneg
    (mul_nonneg (Real.log_nonneg (by linarith [n.cast_nonneg (α := ℝ)]))
      (pow_nonneg (Real.exp_pos _).le _)) (by positivity)) fun n ↦ ?_
  have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [n.cast_nonneg (α := ℝ)]
  have hlog : Real.log (n + 1 : ℝ) ≤ (n + 1 : ℝ) :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hpow : Real.log (n + 1 : ℝ) * ((n + 1 : ℝ) ^ β)⁻¹ ≤ (n + 1 : ℝ) ^ (m : ℝ) := by
    calc Real.log (n + 1 : ℝ) * ((n + 1 : ℝ) ^ β)⁻¹
        = Real.log (n + 1 : ℝ) * (n + 1 : ℝ) ^ (-β) := by
          rw [← Real.rpow_neg (by positivity)]
      _ ≤ (n + 1 : ℝ) ^ (1 : ℝ) * (n + 1 : ℝ) ^ (-β) := by
          rw [Real.rpow_one]
          exact mul_le_mul_of_nonneg_right hlog (by positivity)
      _ = (n + 1 : ℝ) ^ (-β + 1) := by rw [← Real.rpow_add (by positivity)]; ring_nf
      _ ≤ (n + 1 : ℝ) ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 hm
  calc Real.log (n + 1 : ℝ) * (Real.exp (-α)) ^ (n + 1) / (n + 1 : ℝ) ^ β
      = (Real.log (n + 1 : ℝ) * ((n + 1 : ℝ) ^ β)⁻¹) * (Real.exp (-α)) ^ (n + 1) := by
        rw [div_eq_mul_inv]; ring
    _ ≤ (n + 1 : ℝ) ^ (m : ℝ) * (Real.exp (-α)) ^ (n + 1) :=
        mul_le_mul_of_nonneg_right hpow (pow_nonneg (Real.exp_pos _).le _)
    _ = (Real.exp (-α)) ^ (n + 1) / (n + 1 : ℝ) ^ (-(m : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg (by positivity), neg_neg]; ring

/-- For every `β : ℝ` and `α > 0`, `polylogBetaDeriv β α < 0`. -/
theorem polylogBetaDeriv_neg (β : ℝ) {α : ℝ} (hα : 0 < α) :
    polylogBetaDeriv β α < 0 := by
  rw [polylogBetaDeriv_def, neg_lt_zero]
  refine (summable_polylogBetaDeriv_term β hα).tsum_pos (fun n ↦ div_nonneg
    (mul_nonneg (Real.log_nonneg (by linarith [n.cast_nonneg (α := ℝ)]))
      (pow_nonneg (Real.exp_pos _).le _)) (by positivity)) 1 ?_
  have hlog2 : 0 < Real.log ((1 : ℕ) + 1 : ℝ) := by norm_num; exact Real.log_pos one_lt_two
  positivity

/-- Inverse-temperature derivative of `b ↦ Real.polylog b (Real.exp (-α))` for `α > 0`. -/
theorem hasDerivAt_polylog_beta (β : ℝ) {α : ℝ} (hα : 0 < α) :
    HasDerivAt (fun b : ℝ ↦ Real.polylog b (Real.exp (-α))) (polylogBetaDeriv β α) β := by
  let m : ℕ := Nat.ceil (|β| + 2)
  have hm : |β| + 1 + 1 ≤ (m : ℝ) := by linarith [Nat.le_ceil (|β| + 2)]
  have hz : |Real.exp (-α)| < 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]; linarith
  let u : ℕ → ℝ := fun n ↦ (Real.exp (-α)) ^ (n + 1) / (n + 1 : ℝ) ^ (-(m : ℝ))
  have hu : Summable u := Real.summable_polylog_term (-(m : ℝ)) hz
  have htsum : HasDerivAt (fun b : ℝ ↦ ∑' n : ℕ, (Real.exp (-α)) ^ (n + 1) / (n + 1 : ℝ) ^ b)
      (∑' n : ℕ, -Real.log (n + 1 : ℝ) * (Real.exp (-α)) ^ (n + 1) / (n + 1 : ℝ) ^ β) β := by
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun (n : ℕ) (b : ℝ) ↦ (Real.exp (-α)) ^ (n + 1) / (n + 1 : ℝ) ^ b)
      (g' := fun (n : ℕ) (b : ℝ) ↦
        -Real.log (n + 1 : ℝ) * (Real.exp (-α)) ^ (n + 1) / (n + 1 : ℝ) ^ b)
      hu isOpen_Ioo (isPreconnected_Ioo : IsPreconnected (Set.Ioo (β - 1) (β + 1)))
      (fun n b _ ↦ ?_) (fun n b hb ↦ ?_) ⟨by linarith, by linarith⟩
      (Real.summable_polylog_term β hz) ⟨by linarith, by linarith⟩
    · have hd : HasDerivAt (fun b : ℝ ↦ (n + 1 : ℝ) ^ (-b))
          (Real.log (n + 1 : ℝ) * (-1) * (n + 1 : ℝ) ^ (-b)) b :=
        ((hasDerivAt_id b).neg).const_rpow (by positivity : (0 : ℝ) < n + 1)
      refine ((hd.const_mul ((Real.exp (-α)) ^ (n + 1))).congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
      · dsimp only; rw [Real.rpow_neg (by positivity), div_eq_mul_inv, mul_comm]
      · rw [Real.rpow_neg (by positivity)]; ring
    · have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [n.cast_nonneg (α := ℝ)]
      have hlog_nn : 0 ≤ Real.log (n + 1 : ℝ) := Real.log_nonneg hn1
      have hlog : Real.log (n + 1 : ℝ) ≤ (n + 1 : ℝ) :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      have hb_le : -b ≤ |β| + 1 := by
        rw [Set.mem_Ioo] at hb
        linarith [neg_abs_le β]
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_neg, abs_of_nonneg hlog_nn,
        abs_of_pos (pow_pos (Real.exp_pos _) _), abs_of_pos (by positivity)]
      have hpow : Real.log (n + 1 : ℝ) * ((n + 1 : ℝ) ^ b)⁻¹ ≤ (n + 1 : ℝ) ^ (m : ℝ) := by
        calc Real.log (n + 1 : ℝ) * ((n + 1 : ℝ) ^ b)⁻¹
            = Real.log (n + 1 : ℝ) * (n + 1 : ℝ) ^ (-b) := by
              rw [← Real.rpow_neg (by positivity)]
          _ ≤ (n + 1 : ℝ) ^ (1 : ℝ) * (n + 1 : ℝ) ^ (|β| + 1) := by
              rw [Real.rpow_one]
              exact mul_le_mul hlog (Real.rpow_le_rpow_of_exponent_le hn1 hb_le)
                (by positivity) (by positivity)
          _ = (n + 1 : ℝ) ^ (|β| + 1 + 1) := by rw [← Real.rpow_add (by positivity)]; ring_nf
          _ ≤ (n + 1 : ℝ) ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 hm
      calc Real.log (n + 1 : ℝ) * (Real.exp (-α)) ^ (n + 1) / (n + 1 : ℝ) ^ b
          = (Real.log (n + 1 : ℝ) * ((n + 1 : ℝ) ^ b)⁻¹) * (Real.exp (-α)) ^ (n + 1) := by
            rw [div_eq_mul_inv]; ring
        _ ≤ (n + 1 : ℝ) ^ (m : ℝ) * (Real.exp (-α)) ^ (n + 1) :=
            mul_le_mul_of_nonneg_right hpow (pow_nonneg (Real.exp_pos _).le _)
        _ = u n := by
            dsimp only [u]; rw [div_eq_mul_inv, ← Real.rpow_neg (by positivity), neg_neg]; ring
  simp_rw [← Real.polylog_def] at htsum
  simp_rw [neg_mul, neg_div, tsum_neg] at htsum
  rwa [← polylogBetaDeriv_def] at htsum

/-- Inverse-temperature derivative of `b ↦ generatingFun b α` for `α > 0`. -/
theorem hasDerivAt_generatingFun_beta (β : ℝ) {α : ℝ} (hα : 0 < α) :
    HasDerivAt (fun b : ℝ ↦ generatingFun b α)
      (polylogBetaDeriv β α / Real.polylog β (Real.exp (-α))) β := by
  have hpos : 0 < Real.polylog β (Real.exp (-α)) :=
    Real.polylog_pos β ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)⟩
  have hfun : (fun b : ℝ ↦ generatingFun b α) =
      fun b : ℝ ↦ Real.log (Real.polylog b (Real.exp (-α))) :=
    funext fun b ↦ generatingFun_def b α
  rw [hfun]
  exact (hasDerivAt_polylog_beta β hα).log hpos.ne'

/-! ### Global `C^1` Regularity in Inverse Temperature `β` -/

/-- For fixed `r ∈ (0, 1)`, `β ↦ thermoPotential β r` is globally continuous on `ℝ`. -/
theorem continuous_thermoPotential_beta {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    Continuous (fun β : ℝ ↦ thermoPotential β r) :=
  continuousOn_univ.mp ((convexOn_thermoPotential_beta hr).continuousOn isOpen_univ)

private lemma critR_lt_of_lt {b β : ℝ} (hβ : 2 < β) (hb : b < β) : critR b < critR β := by
  by_cases hb2 : 2 < b
  · exact strictMonoOn_critR hb2 hβ hb
  · rw [critR_of_le_two (not_lt.mp hb2)]; exact critR_pos hβ

/-- Approaching the phase boundary from below (`b → β⁻` with `2 < β`), `saddleAlpha b (critR β)`
tends to `0⁺`. -/
theorem tendsto_saddleAlpha_beta_nhdsLT {β : ℝ} (hβ : 2 < β) :
    Tendsto (fun b : ℝ ↦ saddleAlpha b (critR β))
      (nhdsWithin β (Set.Iio β)) (nhdsWithin 0 (Set.Ioi 0)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨Metric.tendsto_nhds.mpr fun ε hε ↦ ?_, ?_⟩
  · let α₀ : ℝ := min (ε / 2) 1
    have hα₀ : 0 < α₀ := lt_min (half_pos hε) one_pos
    have hrm_gt : critR β < rMap β α₀ := by
      have him : rMap β α₀ ∈ Set.Ioo (critR β) 1 := by
        rw [← image_rMap_Ioi]; exact ⟨α₀, hα₀, rfl⟩
      exact him.1
    have hcd_r : ContDiffAt ℝ ∞ (fun b : ℝ ↦ rMap b α₀) β :=
      (contDiffAt_rMap hα₀).comp β (contDiff_id.prodMk contDiff_const).contDiffAt
    have hc : ContinuousAt (fun b : ℝ ↦ rMap b α₀) β := hcd_r.continuousAt
    have hmem := (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio β))).eventually
      (Ioi_mem_nhds hrm_gt)
    filter_upwards [self_mem_nhdsWithin, hmem] with b hb hrm_b
    have hcr : critR b < critR β := critR_lt_of_lt hβ hb
    have hα_pos : 0 < saddleAlpha b (critR β) := saddleAlpha_pos hcr (critR_lt_one β)
    have hα_lt : saddleAlpha b (critR β) < α₀ := by
      by_contra hle; push Not at hle
      have hmono := (strictMonoOn_rMap_alpha b).monotoneOn hα₀ hα_pos hle
      rw [rMap_saddleAlpha hcr (critR_lt_one β)] at hmono
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_pos hα_pos]
    linarith [min_le_left (ε / 2) 1]
  · filter_upwards [self_mem_nhdsWithin] with b hb
    exact saddleAlpha_pos (critR_lt_of_lt hβ hb) (critR_lt_one β)

private lemma summable_log_div_rpow' {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ ↦ Real.log (n + 1 : ℝ) / (n + 1 : ℝ) ^ s) := by
  let eps : ℝ := (s - 1) / 2
  have heps : 0 < eps := by dsimp only [eps]; linarith
  have hp : Summable (fun n : ℕ ↦ eps⁻¹ * ((1 : ℝ) / (n + 1 : ℝ) ^ ((s + 1) / 2))) :=
    (((Real.summable_polylog_term_one_iff ((s + 1) / 2)).mpr (by linarith)).congr
      fun n ↦ by simp).mul_left eps⁻¹
  refine Summable.of_nonneg_of_le (fun n ↦ div_nonneg (Real.log_nonneg (by linarith))
    (by positivity)) (fun n ↦ ?_) hp
  have hn0 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hlog : Real.log (n + 1 : ℝ) ≤ (n + 1 : ℝ) ^ eps / eps := by
    have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (n + 1 : ℝ) ^ eps)
    rw [Real.log_rpow hn0] at h
    exact (le_div_iff₀ heps).mpr (by linarith)
  have hpow : (n + 1 : ℝ) ^ eps * ((n + 1 : ℝ) ^ s)⁻¹ = ((n + 1 : ℝ) ^ ((s + 1) / 2))⁻¹ := by
    rw [← Real.rpow_neg hn0.le, ← Real.rpow_neg hn0.le, ← Real.rpow_add hn0]
    congr 1; dsimp only [eps]; ring
  calc Real.log (n + 1 : ℝ) / (n + 1 : ℝ) ^ s
      ≤ ((n + 1 : ℝ) ^ eps / eps) / (n + 1 : ℝ) ^ s :=
        div_le_div_of_nonneg_right hlog (by positivity)
    _ = eps⁻¹ * ((1 : ℝ) / (n + 1 : ℝ) ^ ((s + 1) / 2)) := by
        rw [div_eq_mul_inv _ ((n + 1 : ℝ) ^ s), div_eq_mul_inv _ eps,
          mul_right_comm _ eps⁻¹, hpow, ← one_div, mul_comm]

/-- Left-hand limit of `Real.polylog b (Real.exp (-saddleAlpha b (critR β)))` as `b → β⁻`. -/
theorem tendsto_polylog_beta_alpha_nhdsLT {β : ℝ} (hβ : 2 < β) :
    Tendsto (fun b : ℝ ↦ Real.polylog b (Real.exp (-saddleAlpha b (critR β))))
      (nhdsWithin β (Set.Iio β)) (nhds (riemannZeta (β : ℂ)).re) := by
  let a : ℝ := (1 + β) / 2
  have ha1 : 1 < a := by dsimp only [a]; linarith
  have haβ : a < β := by dsimp only [a]; linarith
  have hbound_sum : Summable (fun n : ℕ ↦ (1 : ℝ) / (n + 1 : ℝ) ^ a) :=
    ((Real.summable_polylog_term_one_iff a).mpr ha1).congr fun n ↦ by simp
  have hα_lim := (tendsto_saddleAlpha_beta_nhdsLT hβ).mono_right nhdsWithin_le_nhds
  have hdom : Tendsto (fun b : ℝ ↦
      ∑' n : ℕ, (Real.exp (-saddleAlpha b (critR β))) ^ (n + 1) / (n + 1 : ℝ) ^ b)
      (nhdsWithin β (Set.Iio β)) (nhds (∑' n : ℕ, (1 : ℝ) ^ (n + 1) / (n + 1 : ℝ) ^ β)) := by
    refine tendsto_tsum_of_dominated_convergence hbound_sum (fun n ↦ ?_) ?_
    · have hexp1 : Tendsto (fun b : ℝ ↦ Real.exp (-saddleAlpha b (critR β)))
          (nhdsWithin β (Set.Iio β)) (nhds 1) := by
        have hneg : Tendsto (fun b : ℝ ↦ -saddleAlpha b (critR β))
            (nhdsWithin β (Set.Iio β)) (nhds 0) := by
          simpa using hα_lim.neg
        simpa [Function.comp_def] using
          (Real.continuous_exp.continuousAt (x := (0 : ℝ))).tendsto.comp hneg
      have hexp : Tendsto (fun b : ℝ ↦ (Real.exp (-saddleAlpha b (critR β))) ^ (n + 1))
          (nhdsWithin β (Set.Iio β)) (nhds ((1 : ℝ) ^ (n + 1))) :=
        hexp1.pow (n + 1)
      have hden : Tendsto (fun b : ℝ ↦ (n + 1 : ℝ) ^ b)
          (nhdsWithin β (Set.Iio β)) (nhds ((n + 1 : ℝ) ^ β)) :=
        ((continuousAt_const.rpow continuousAt_id (Or.inl (by positivity))).tendsto).mono_left
          nhdsWithin_le_nhds
      exact hexp.div hden (by positivity)
    · have ha_mem : ∀ᶠ b : ℝ in nhdsWithin β (Set.Iio β), a ≤ b :=
        ((eventually_gt_nhds haβ).filter_mono nhdsWithin_le_nhds).mono fun _ h ↦ h.le
      have hpos_mem : ∀ᶠ b : ℝ in nhdsWithin β (Set.Iio β), 0 < saddleAlpha b (critR β) :=
        tendsto_nhdsWithin_iff.mp (tendsto_saddleAlpha_beta_nhdsLT hβ) |>.2
      filter_upwards [ha_mem, hpos_mem] with b hb_ge hα_pos n
      have h1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [n.cast_nonneg (α := ℝ)]
      have hexp_le : (Real.exp (-saddleAlpha b (critR β))) ^ (n + 1) ≤ 1 :=
        pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith))
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact div_le_div₀ zero_le_one hexp_le (by positivity)
        (Real.rpow_le_rpow_of_exponent_le h1 hb_ge)
  rw [← Real.polylog_one_right_eq_re_riemannZeta (by linarith : 1 < β), Real.polylog_def]
  simpa only [← Real.polylog_def] using hdom

/-- Left-hand limit of `polylogBetaDeriv b (saddleAlpha b (critR β))` as `b → β⁻`. -/
theorem tendsto_polylogBetaDeriv_nhdsLT {β : ℝ} (hβ : 2 < β) :
    Tendsto (fun b : ℝ ↦ polylogBetaDeriv b (saddleAlpha b (critR β)))
      (nhdsWithin β (Set.Iio β)) (nhds (deriv (fun x : ℝ ↦ (riemannZeta (x : ℂ)).re) β)) := by
  let a : ℝ := (1 + β) / 2
  have ha1 : 1 < a := by dsimp only [a]; linarith
  have haβ : a < β := by dsimp only [a]; linarith
  have hbound_sum : Summable (fun n : ℕ ↦ Real.log (n + 1 : ℝ) / (n + 1 : ℝ) ^ a) :=
    summable_log_div_rpow' ha1
  have hα_lim := (tendsto_saddleAlpha_beta_nhdsLT hβ).mono_right nhdsWithin_le_nhds
  have hdom : Tendsto (fun b : ℝ ↦
      ∑' n : ℕ, Real.log (n + 1 : ℝ) *
        (Real.exp (-saddleAlpha b (critR β))) ^ (n + 1) / (n + 1 : ℝ) ^ b)
      (nhdsWithin β (Set.Iio β)) (nhds (∑' n : ℕ, Real.log (n + 1 : ℝ) / (n + 1 : ℝ) ^ β)) := by
    refine tendsto_tsum_of_dominated_convergence hbound_sum (fun n ↦ ?_) ?_
    · have hexp1 : Tendsto (fun b : ℝ ↦ Real.exp (-saddleAlpha b (critR β)))
          (nhdsWithin β (Set.Iio β)) (nhds 1) := by
        have hneg : Tendsto (fun b : ℝ ↦ -saddleAlpha b (critR β))
            (nhdsWithin β (Set.Iio β)) (nhds 0) := by
          simpa using hα_lim.neg
        simpa [Function.comp_def] using
          (Real.continuous_exp.continuousAt (x := (0 : ℝ))).tendsto.comp hneg
      have hexp : Tendsto (fun b : ℝ ↦ (Real.exp (-saddleAlpha b (critR β))) ^ (n + 1))
          (nhdsWithin β (Set.Iio β)) (nhds 1) := by
        simpa using hexp1.pow (n + 1)
      have hnum : Tendsto (fun b : ℝ ↦
          Real.log (n + 1 : ℝ) * (Real.exp (-saddleAlpha b (critR β))) ^ (n + 1))
          (nhdsWithin β (Set.Iio β)) (nhds (Real.log (n + 1 : ℝ))) := by
        simpa using tendsto_const_nhds.mul hexp
      have hden : Tendsto (fun b : ℝ ↦ (n + 1 : ℝ) ^ b)
          (nhdsWithin β (Set.Iio β)) (nhds ((n + 1 : ℝ) ^ β)) :=
        ((continuousAt_const.rpow continuousAt_id (Or.inl (by positivity))).tendsto).mono_left
          nhdsWithin_le_nhds
      exact hnum.div hden (by positivity)
    · have ha_mem : ∀ᶠ b : ℝ in nhdsWithin β (Set.Iio β), a ≤ b :=
        ((eventually_gt_nhds haβ).filter_mono nhdsWithin_le_nhds).mono fun _ h ↦ h.le
      have hpos_mem : ∀ᶠ b : ℝ in nhdsWithin β (Set.Iio β), 0 < saddleAlpha b (critR β) :=
        tendsto_nhdsWithin_iff.mp (tendsto_saddleAlpha_beta_nhdsLT hβ) |>.2
      filter_upwards [ha_mem, hpos_mem] with b hb_ge hα_pos n
      have h1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [n.cast_nonneg (α := ℝ)]
      have hexp_le : (Real.exp (-saddleAlpha b (critR β))) ^ (n + 1) ≤ 1 :=
        pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith))
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg (Real.log_nonneg h1)
        (pow_nonneg (Real.exp_pos _).le _)) (by positivity))]
      exact div_le_div₀ (Real.log_nonneg h1)
        (by simpa using mul_le_mul_of_nonneg_left hexp_le (Real.log_nonneg h1))
        (by positivity) (Real.rpow_le_rpow_of_exponent_le h1 hb_ge)
  rw [(hasDerivAt_re_riemannZeta (by linarith : 1 < β)).deriv]
  simpa only [polylogBetaDeriv_def] using hdom.neg

private theorem hasDerivAt_thermoPotential_beta_fluid {β r : ℝ}
    (hr1 : critR β < r) (hr2 : r < 1) :
    HasDerivAt (fun b : ℝ ↦ thermoPotential b r)
      (r * polylogBetaDeriv β (saddleAlpha β r) /
        Real.polylog β (Real.exp (-saddleAlpha β r))) β := by
  let α : ℝ := saddleAlpha β r
  have hα : 0 < α := saddleAlpha_pos hr1 hr2
  have hcd_α : ContDiffAt ℝ ∞ (fun b : ℝ ↦ saddleAlpha b r) β := by
    have hf : ContDiffAt ℝ ∞ (fun b : ℝ ↦ (b, r)) β :=
      (contDiff_id.prodMk contDiff_const).contDiffAt
    exact (contDiffAt_saddleAlpha hr1 hr2).comp β hf
  let dα : ℝ := deriv (fun b : ℝ ↦ saddleAlpha b r) β
  have hd_α : HasDerivAt (fun b : ℝ ↦ saddleAlpha b r) dα β :=
    (hcd_α.differentiableAt (by simp)).hasDerivAt
  let K : ℝ × ℝ → ℝ := fun p ↦ generatingFun p.1 p.2
  have hK_diff : DifferentiableAt ℝ K (β, α) :=
    (contDiffAt_generatingFun hα).differentiableAt (by simp)
  let L : ℝ × ℝ →L[ℝ] ℝ := fderiv ℝ K (β, α)
  have hL : HasFDerivAt K L (β, α) := hK_diff.hasFDerivAt
  have hL1 : L ((1 : ℝ), (0 : ℝ)) =
      polylogBetaDeriv β α / Real.polylog β (Real.exp (-α)) := by
    have h1 : HasDerivAt (fun b : ℝ ↦ K (b, α)) (L ((1 : ℝ), (0 : ℝ))) β := by
      have harg : HasDerivAt (fun b : ℝ ↦ (b, α)) ((1 : ℝ), (0 : ℝ)) β :=
        (hasDerivAt_id β).prodMk (hasDerivAt_const β α)
      exact hL.comp_hasDerivAt β harg
    exact h1.unique (hasDerivAt_generatingFun_beta β hα)
  have hL2 : L ((0 : ℝ), (1 : ℝ)) = deriv (generatingFun β) α := by
    have h2 : HasDerivAt (fun a : ℝ ↦ K (β, a)) (L ((0 : ℝ), (1 : ℝ))) α := by
      have harg : HasDerivAt (fun a : ℝ ↦ (β, a)) ((0 : ℝ), (1 : ℝ)) α :=
        (hasDerivAt_const α β).prodMk (hasDerivAt_id α)
      exact hL.comp_hasDerivAt α harg
    have hg := hasDerivAt_generatingFun_alpha β hα
    exact h2.unique (by simpa [hg.deriv] using hg)
  have hd_K : HasDerivAt (fun b : ℝ ↦ generatingFun b (saddleAlpha b r))
      (L ((1 : ℝ), (0 : ℝ)) + dα * L ((0 : ℝ), (1 : ℝ))) β := by
    have harg : HasDerivAt (fun b : ℝ ↦ (b, saddleAlpha b r)) ((1 : ℝ), dα) β :=
      (hasDerivAt_id β).prodMk hd_α
    have hcomp := hL.comp_hasDerivAt β harg
    refine hcomp.congr_deriv ?_
    have hvec : ((1 : ℝ), dα) = ((1 : ℝ), (0 : ℝ)) + dα • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp [smul_eq_mul]
    rw [hvec, map_add, map_smul, smul_eq_mul]
  have hval : (fun b : ℝ ↦ thermoPotential b r) =ᶠ[nhds β]
      (fun b ↦ saddleAlpha b r + r * generatingFun b (saddleAlpha b r)) := by
    have hopen : IsOpen {b : ℝ | critR b < r} := isOpen_lt continuous_critR continuous_const
    filter_upwards [hopen.mem_nhds hr1] with b (hb : critR b < r)
    exact thermoPotential_of_gt hb
  refine ((hd_α.add (hd_K.const_mul r)).congr_of_eventuallyEq hval).congr_deriv ?_
  have hrm : r = -(deriv (generatingFun β) α)⁻¹ :=
    (rMap_saddleAlpha hr1 hr2).symm.trans (rMap_eq_neg_inv_deriv_generatingFun β hα)
  have hdK_ne : deriv (generatingFun β) α ≠ 0 := by
    rw [(hasDerivAt_generatingFun_alpha β hα).deriv]
    have hz : Real.exp (-α) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)⟩
    exact div_ne_zero (neg_ne_zero.mpr (Real.polylog_pos (β - 1) hz).ne')
      (Real.polylog_pos β hz).ne'
  have hcancel : 1 + r * deriv (generatingFun β) α = 0 := by
    rw [hrm, neg_mul, inv_mul_cancel₀ hdK_ne, add_neg_cancel]
  rw [hL1, hL2]
  calc dα + r * (polylogBetaDeriv β α / Real.polylog β (Real.exp (-α)) +
          dα * deriv (generatingFun β) α)
      = r * (polylogBetaDeriv β α / Real.polylog β (Real.exp (-α))) +
          dα * (1 + r * deriv (generatingFun β) α) := by ring
    _ = r * polylogBetaDeriv β α / Real.polylog β (Real.exp (-α)) := by
          rw [hcancel, mul_zero, add_zero]; ring

/-- Global `C^1` inverse-temperature differentiability of `b ↦ thermoPotential b r` on `ℝ` for
fixed `r ∈ (0, 1)`, including the phase boundary `critR β = r`. -/
theorem hasDerivAt_thermoPotential_beta (β : ℝ) {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    HasDerivAt (fun b : ℝ ↦ thermoPotential b r)
      (if critR β < r then
         r * polylogBetaDeriv β (saddleAlpha β r) /
           Real.polylog β (Real.exp (-saddleAlpha β r))
       else
         r * deriv (fun x : ℝ ↦ (riemannZeta (x : ℂ)).re) β / (riemannZeta (β : ℂ)).re) β := by
  rcases lt_trichotomy (critR β) r with hgt | heq | hlt
  · simp only [hgt, ↓reduceIte]; exact hasDerivAt_thermoPotential_beta_fluid hgt hr.2
  · have hcr : r = critR β := heq.symm
    have hβ2 : 2 < β := by
      by_contra hle; push Not at hle; rw [critR_of_le_two hle] at hcr; linarith [hr.1]
    simp only [lt_irrefl, hcr, ↓reduceIte]
    have hright : HasDerivWithinAt (fun b : ℝ ↦ thermoPotential b (critR β))
        (critR β * deriv (fun x : ℝ ↦ (riemannZeta (x : ℂ)).re) β / (riemannZeta (β : ℂ)).re)
        (Set.Ici β) β := by
      have hz := (hasDerivAt_re_riemannZeta (by linarith : 1 < β)).log
        (zero_lt_one.trans (re_riemannZeta_gt_one (by linarith))).ne'
      have hlin : HasDerivWithinAt (fun b : ℝ ↦ critR β * Real.log (riemannZeta (b : ℂ)).re)
          (critR β * ((-∑' n : ℕ, Real.log (n + 1 : ℝ) / (n + 1 : ℝ) ^ β) /
            (riemannZeta (β : ℂ)).re)) (Set.Ici β) β :=
        (hz.const_mul (critR β)).hasDerivWithinAt
      refine (hlin.congr (fun b hb ↦ ?_) ?_).congr_deriv ?_
      · exact thermoPotential_of_le (β := b) (r := critR β) (by
          rcases eq_or_lt_of_le (Set.mem_Ici.mp hb) with rfl | hb_gt
          · exact le_rfl
          · exact (strictMonoOn_critR hβ2 (hβ2.trans hb_gt) hb_gt).le)
      · exact thermoPotential_of_le (β := β) (r := critR β) le_rfl
      · rw [(hasDerivAt_re_riemannZeta (by linarith : 1 < β)).deriv]; ring
    have hlim_der : Tendsto (fun b : ℝ ↦
        critR β * polylogBetaDeriv b (saddleAlpha b (critR β)) /
          Real.polylog b (Real.exp (-saddleAlpha b (critR β))))
        (nhdsWithin β (Set.Iio β))
        (nhds (critR β * deriv (fun x : ℝ ↦ (riemannZeta (x : ℂ)).re) β /
          (riemannZeta (β : ℂ)).re)) := by
      have hz_ne : (riemannZeta (β : ℂ)).re ≠ 0 :=
        (zero_lt_one.trans (re_riemannZeta_gt_one (by linarith))).ne'
      exact ((tendsto_const_nhds.mul (tendsto_polylogBetaDeriv_nhdsLT hβ2)).div
        (tendsto_polylog_beta_alpha_nhdsLT hβ2) hz_ne)
    have hcont : ContinuousWithinAt (fun b : ℝ ↦ thermoPotential b (critR β)) (Set.Iic β) β :=
      (continuous_thermoPotential_beta hr).continuousAt.continuousWithinAt.congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by simp [hcr]) (by simp [hcr])
    have hleft : HasDerivWithinAt (fun b : ℝ ↦ thermoPotential b (critR β))
        (critR β * deriv (fun x : ℝ ↦ (riemannZeta (x : ℂ)).re) β / (riemannZeta (β : ℂ)).re)
        (Set.Iic β) β :=
      hasDerivWithinAt_Iic_of_tendsto_deriv (a := β - 1) (by linarith : β - 1 < β) hcont
        (fun b hb ↦ hasDerivAt_thermoPotential_beta_fluid
          (critR_lt_of_lt hβ2 hb.2) (critR_lt_one β))
        hlim_der
    have hu := hleft.union hright
    rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hu
    simpa only [← hcr] using hu
  · simp only [not_lt.mpr hlt.le, ↓reduceIte]
    have hβ2 : 2 < β := by
      by_contra hle; push Not at hle; rw [critR_of_le_two hle] at hlt; linarith [hr.1]
    have hz := (hasDerivAt_re_riemannZeta (by linarith : 1 < β)).log
      (zero_lt_one.trans (re_riemannZeta_gt_one (by linarith))).ne'
    have hopen : IsOpen {b : ℝ | r < critR b} := isOpen_lt continuous_const continuous_critR
    refine ((hz.const_mul r).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [hopen.mem_nhds hlt] with b (hb : r < critR b)
      exact thermoPotential_of_le hb.le
    · rw [(hasDerivAt_re_riemannZeta (by linarith : 1 < β)).deriv]; ring

private lemma continuousAt_log_div_rpow_sum {β : ℝ} (hβ : 1 < β) :
    ContinuousAt (fun b : ℝ ↦ ∑' n : ℕ, Real.log (n + 1 : ℝ) / (n + 1 : ℝ) ^ b) β := by
  let a : ℝ := (1 + β) / 2
  have ha1 : 1 < a := by dsimp only [a]; linarith
  have hbound := summable_log_div_rpow' ha1
  rw [ContinuousAt]
  refine tendsto_tsum_of_dominated_convergence (𝓕 := nhds β) hbound (fun n ↦ ?_) ?_
  · exact (continuousAt_const.div (continuousAt_const.rpow continuousAt_id
      (Or.inl (by positivity))) (by positivity)).tendsto
  · filter_upwards [Ioi_mem_nhds (by dsimp only [a]; linarith : a < β)] with b hb n
    have h1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [n.cast_nonneg (α := ℝ)]
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.log_nonneg h1) (by positivity))]
    exact div_le_div_of_nonneg_left (Real.log_nonneg h1) (by positivity)
      (Real.rpow_le_rpow_of_exponent_le h1 hb.le)

/-- Continuity of `β ↦ deriv (fun b ↦ thermoPotential b r) β` on `ℝ` for `r ∈ (0, 1)`. -/
theorem continuous_deriv_thermoPotential_beta {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    Continuous (fun β : ℝ ↦ deriv (fun b : ℝ ↦ thermoPotential b r) β) := by
  have hderiv : (fun β : ℝ ↦ deriv (fun b : ℝ ↦ thermoPotential b r) β) =
      fun β ↦ if critR β < r then
        r * polylogBetaDeriv β (saddleAlpha β r) /
          Real.polylog β (Real.exp (-saddleAlpha β r))
      else
        r * deriv (fun x : ℝ ↦ (riemannZeta (x : ℂ)).re) β / (riemannZeta (β : ℂ)).re :=
    funext fun β ↦ (hasDerivAt_thermoPotential_beta β hr).deriv
  rw [hderiv, continuous_iff_continuousAt]
  intro β
  rcases lt_trichotomy (critR β) r with hgt | heq | hlt
  · have hopen : IsOpen {b : ℝ | critR b < r} := isOpen_lt continuous_critR continuous_const
    have heq' : (fun b : ℝ ↦
        if critR b < r then r * polylogBetaDeriv b (saddleAlpha b r) /
          Real.polylog b (Real.exp (-saddleAlpha b r))
        else r * deriv (fun x : ℝ ↦ (riemannZeta (x : ℂ)).re) b / (riemannZeta (b : ℂ)).re)
        =ᶠ[nhds β] fun b ↦ deriv (fun x : ℝ ↦ thermoPotential x r) b := by
      filter_upwards [hopen.mem_nhds hgt] with b (hb : critR b < r)
      exact ((hasDerivAt_thermoPotential_beta b hr).deriv).symm
    have hcd : ContDiffAt ℝ ∞ (fun b : ℝ ↦ thermoPotential b r) β :=
      (contDiffAt_thermoPotential hgt hr.2).comp β (contDiff_id.prodMk contDiff_const).contDiffAt
    have hd_cd : ContinuousAt (fun b : ℝ ↦ deriv (fun x : ℝ ↦ thermoPotential x r) b) β :=
      (hcd.derivWithin (m := (0 : ℕ∞)) (by simp)).continuousAt
    exact hd_cd.congr (EventuallyEq.symm heq')
  · have hcr : r = critR β := heq.symm
    have hβ2 : 2 < β := by
      by_contra hle; push Not at hle; rw [critR_of_le_two hle] at hcr; linarith [hr.1]
    have hleft : ContinuousWithinAt (fun b : ℝ ↦
        if critR b < r then r * polylogBetaDeriv b (saddleAlpha b r) /
          Real.polylog b (Real.exp (-saddleAlpha b r))
        else r * deriv (fun x : ℝ ↦ (riemannZeta (x : ℂ)).re) b / (riemannZeta (b : ℂ)).re)
        (Set.Iio β) β := by
      have hz_ne : (riemannZeta (β : ℂ)).re ≠ 0 :=
        (zero_lt_one.trans (re_riemannZeta_gt_one (by linarith))).ne'
      have hlim := (((tendsto_const_nhds (x := critR β)).mul
        (tendsto_polylogBetaDeriv_nhdsLT hβ2)).div
        (tendsto_polylog_beta_alpha_nhdsLT hβ2) hz_ne)
      rw [ContinuousWithinAt]
      simp only [lt_irrefl, hcr, ↓reduceIte]
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with b (hb : b < β)
      simp [critR_lt_of_lt hβ2 hb]
    have hright : ContinuousWithinAt (fun b : ℝ ↦
        if critR b < r then r * polylogBetaDeriv b (saddleAlpha b r) /
          Real.polylog b (Real.exp (-saddleAlpha b r))
        else r * deriv (fun x : ℝ ↦ (riemannZeta (x : ℂ)).re) b / (riemannZeta (b : ℂ)).re)
        (Set.Ici β) β := by
      let g : ℝ → ℝ := fun b ↦
        r * (-∑' n : ℕ, Real.log (n + 1 : ℝ) / (n + 1 : ℝ) ^ b) / (riemannZeta (b : ℂ)).re
      have hg_cont : ContinuousAt g β := by
        have hsum_cont := continuousAt_log_div_rpow_sum (by linarith : 1 < β)
        have hzeta_cont : ContinuousAt (fun b : ℝ ↦ (riemannZeta (b : ℂ)).re) β :=
          (hasDerivAt_re_riemannZeta (by linarith : 1 < β)).continuousAt
        have hz_ne : (riemannZeta (β : ℂ)).re ≠ 0 :=
          (zero_lt_one.trans (re_riemannZeta_gt_one (by linarith))).ne'
        exact (continuousAt_const.mul hsum_cont.neg).div hzeta_cont hz_ne
      refine hg_cont.continuousWithinAt.congr (fun b hb ↦ ?_) ?_
      · have hle : r ≤ critR b := hcr.symm ▸ (by
          rcases eq_or_lt_of_le (Set.mem_Ici.mp hb) with rfl | hlt'
          · exact le_rfl
          · exact (strictMonoOn_critR hβ2 (hβ2.trans hlt') hlt').le)
        have hb1 : 1 < b := by linarith [Set.mem_Ici.mp hb]
        simp [not_lt.mpr hle, g, (hasDerivAt_re_riemannZeta hb1).deriv]
      · simp [hcr, g, (hasDerivAt_re_riemannZeta (by linarith : 1 < β)).deriv]
    rw [← continuousWithinAt_univ, ← Set.Iio_union_Ici (a := β)]
    exact hleft.union hright
  · have hβ2 : 2 < β := by
      by_contra hle; push Not at hle; rw [critR_of_le_two hle] at hlt; linarith [hr.1]
    have hopen : IsOpen {b : ℝ | r < critR b} := isOpen_lt continuous_const continuous_critR
    have heq' : (fun b : ℝ ↦
        if critR b < r then r * polylogBetaDeriv b (saddleAlpha b r) /
          Real.polylog b (Real.exp (-saddleAlpha b r))
        else r * deriv (fun x : ℝ ↦ (riemannZeta (x : ℂ)).re) b / (riemannZeta (b : ℂ)).re)
        =ᶠ[nhds β] fun b ↦
          r * (-∑' n : ℕ, Real.log (n + 1 : ℝ) / (n + 1 : ℝ) ^ b) / (riemannZeta (b : ℂ)).re := by
      filter_upwards [hopen.mem_nhds hlt, Ioi_mem_nhds hβ2] with b (hb : r < critR b) (hb2 : 2 < b)
      simp [not_lt.mpr hb.le, (hasDerivAt_re_riemannZeta (by linarith : 1 < b)).deriv]
    have hsum_cont := continuousAt_log_div_rpow_sum (by linarith : 1 < β)
    have hzeta_cont : ContinuousAt (fun b : ℝ ↦ (riemannZeta (b : ℂ)).re) β :=
      (hasDerivAt_re_riemannZeta (by linarith : 1 < β)).continuousAt
    have hz_ne : (riemannZeta (β : ℂ)).re ≠ 0 :=
      (zero_lt_one.trans (re_riemannZeta_gt_one (by linarith))).ne'
    exact ((continuousAt_const.mul hsum_cont.neg).div hzeta_cont hz_ne).congr heq'.symm

/-- For every `β : ℝ` and `r ∈ (0, 1)`, `∂_β φ(β, r) < 0`. -/
theorem deriv_thermoPotential_beta_neg (β : ℝ) {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    deriv (fun b : ℝ ↦ thermoPotential b r) β < 0 := by
  rw [(hasDerivAt_thermoPotential_beta β hr).deriv]
  by_cases hgt : critR β < r
  · simp only [hgt, ↓reduceIte]
    have hα : 0 < saddleAlpha β r := saddleAlpha_pos hgt hr.2
    have hz : Real.exp (-saddleAlpha β r) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)⟩
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg hr.1 (polylogBetaDeriv_neg β hα)) (Real.polylog_pos β hz)
  · simp only [hgt, ↓reduceIte]
    have hβ2 : 2 < β := by
      by_contra hle; push Not at hle; rw [critR_of_le_two hle] at hgt; exact hgt hr.1
    rw [(hasDerivAt_re_riemannZeta (by linarith : 1 < β)).deriv]
    have hpos : 0 < ∑' n : ℕ, Real.log (n + 1 : ℝ) / (n + 1 : ℝ) ^ β :=
      (summable_log_div_rpow' (by linarith : 1 < β)).tsum_pos
        (fun n ↦ div_nonneg (Real.log_nonneg (by linarith)) (by positivity)) 1
        (div_pos (by norm_num; exact Real.log_pos one_lt_two) (by positivity))
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hr.1 (neg_lt_zero.mpr hpos))
      (zero_lt_one.trans (re_riemannZeta_gt_one (by linarith)))

end Papers.arxiv_2307_14472
