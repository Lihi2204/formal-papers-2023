module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Prakirt Raj Jhunjhunwala, Daniela Hurtado-Lange,
Siva Theja Maguluri, "Exponential Tail Bounds on Queues: A Confluence of Non-Asymptotic Heavy
Traffic and Large Deviations", arXiv:2306.10187 (v1), https://arxiv.org/abs/2306.10187. Original
paper copyright (c) 2023 Prakirt Raj Jhunjhunwala, Daniela Hurtado-Lange, Siva Theja Maguluri,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_2306_10187.EssentialLemmas
public import Papers.arxiv_2306_10187.JSQStateSpaceCollapse

import PaperLib.Probability.CentralLimitTheorem.MgfConvergence
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.MarkovChain.FosterDrift
import Mathlib.Topology.MetricSpace.PiNat
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Steady-State Total-Queue MGF and Super-Slowdown Limiting Distribution for JSQ

This module formalizes Lemma 4, Claim 1, and Theorem 1 together
with their appendix proofs (`JSQ_cont.tex`, lines 36–48, 188–241; `JSQ_cont_appendix.tex`,
lines 178–270) for the `n`-server continuous-time Join-the-Shortest-Queue (JSQ) system from
Jhunjhunwala, Hurtado-Lange, and Maguluri (`arXiv:2306.10187v1`).

Specifically:
1. We establish the steady-state scaled total-queue moment-generating-function identity
   `𝔼_{π_n}[exp(θ ε_n jsqTotal q)] = (1 / jsqGamma n lam mu ε_n θ) * 𝔼_{π_n}[jsqBeta mu ε_n θ q]`
   (Lemma 4), exact server-level idle probability `ℙ_{π_n}(q_i = 0) = ε_n`
   (`\eqref{eq: jsq_cont_unused}`), and the Hölder / State-Space-Collapse boundary error bound of
   Claim 1.
2. In the many-server heavy-traffic super-slowdown regime `λ_n = n μ (1 - n^{-α})` (`α > 1`), we
   prove MGF convergence `𝔼_{π_n}[exp(θ n^{-α} jsqTotal q)] → 1 / (1 - θ)` for all `θ < 1`, weak
   convergence of `n^{-α} jsqTotal q` to `Exp(1)`, `L¹` sup-norm State-Space Collapse across all
   `n` servers simultaneously, and joint vector weak convergence (`TendstoInDistribution`) of
   `n^{1-α} q` to `Υ · 1` on both the countable sequence space `ℕ → ℝ` and every finite projection
   `Fin k → ℝ` (Theorem 1).

## Main declarations

* Steady-state total-queue MGF identity (Lemma 4) and boundary idle-server bounds (Claim 1):
  `jsqGamma`, `jsqBeta`, `jsqDriftOp_exp_total`, `jsq_mgf_steady_state_of_neg`,
  `jsq_prob_idle_coord_eq`, `jsq_mgf_steady_state`, `jsq_sum_idle_abs_exp_sub_one_le`,
  `jsq_abs_integral_jsqBeta_sub_le`.
* Super-slowdown (`α > 1`) MGF, `L¹` sup-norm SSC, and vector weak convergence (Theorem 1):
  `jsq_total_mgf_tendsto`, `jsq_total_tendstoInDistribution`, `jsq_sup_perp_l1_tendsto_zero`,
  `jsq_vec_seq_tendstoInDistribution`, `jsq_vec_fin_tendstoInDistribution`.

## Source correspondence

In `arXiv:2306.10187v1`:
* `JSQ_cont.tex` (`\label{thm: jsq_cont_limiting_dis}`,
  lines 36–48, 188–241).
* `JSQ_cont_appendix.tex` (`\label{eq: jsq_cont_lyapunov_bounded}`, lines 178–270).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_10187

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators Topology

/-! ### 1. Lemma 4 and Idle-Server Marginal Probability (`\eqref{eq: jsq_cont_unused}`) -/

/-- Auxiliary steady-state drift denominator `γ_n(θ) = n μ - λ_n exp(ε_n θ)`. -/
def jsqGamma (n : ℕ) (lam mu ε θ : ℝ) : ℝ :=
  (n : ℝ) * mu - lam * Real.exp (ε * θ)

/-- Definitional expansion of `jsqGamma`. -/
theorem jsqGamma_def (n : ℕ) (lam mu ε θ : ℝ) :
    jsqGamma n lam mu ε θ = (n : ℝ) * mu - lam * Real.exp (ε * θ) := by
  unfold jsqGamma; rfl

/-- Strict positivity of `jsqGamma` for all `θ < heavyTrafficRate ε`. -/
theorem jsqGamma_pos {n : ℕ} [NeZero n] {lam mu ε θ : ℝ}
    (hmu : 0 < mu) (hε : ε ∈ Set.Ioo 0 1) (hlam : lam = (n : ℝ) * mu * (1 - ε))
    (hθ : θ < heavyTrafficRate ε) :
    0 < jsqGamma n lam mu ε θ := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have h1m : 0 < 1 - ε := sub_pos.mpr hε.2
  have hmul : ε * θ < Real.log (1 / (1 - ε)) := by
    have h := mul_lt_mul_of_pos_left hθ hε.1
    rwa [heavyTrafficRate_def, ← mul_assoc, mul_one_div_cancel hε.1.ne', one_mul] at h
  have hexp : Real.exp (ε * θ) < 1 / (1 - ε) :=
    (Real.lt_log_iff_exp_lt (one_div_pos.mpr h1m)).mp hmul
  have hprod : (1 - ε) * Real.exp (ε * θ) < 1 := by
    have h := mul_lt_mul_of_pos_left hexp h1m
    rwa [mul_one_div_cancel h1m.ne'] at h
  rw [jsqGamma_def, hlam]
  nlinarith [mul_pos hn hmu]

/-- Boundary idle-server term `β_n(q; θ) = μ (∑_i 1_{q_i = 0}) exp(θ ε_n jsqTotal q)`. -/
def jsqBeta {n : ℕ} (mu ε θ : ℝ) (q : Fin n → ℕ) : ℝ :=
  mu * (∑ i : Fin n, if q i = 0 then (1 : ℝ) else 0) * Real.exp (θ * ε * (jsqTotal q : ℝ))

/-- Definitional expansion of `jsqBeta`. -/
theorem jsqBeta_def {n : ℕ} (mu ε θ : ℝ) (q : Fin n → ℕ) :
    jsqBeta mu ε θ q =
      mu * (∑ i : Fin n, if q i = 0 then (1 : ℝ) else 0) *
        Real.exp (θ * ε * (jsqTotal q : ℝ)) := by
  unfold jsqBeta; rfl

/-- Nonnegativity of `jsqBeta` when `0 ≤ mu`. -/
theorem jsqBeta_nonneg {n : ℕ} {mu : ℝ} (hmu : 0 ≤ mu) (ε θ : ℝ) (q : Fin n → ℕ) :
    0 ≤ jsqBeta mu ε θ q := by
  rw [jsqBeta_def]
  exact mul_nonneg (mul_nonneg hmu (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num))
    (Real.exp_pos _).le

/-- **Pointwise generator drift identity for `exp(θ ε jsqTotal q)`.** -/
theorem jsqDriftOp_exp_total {n : ℕ} [NeZero n] (lam mu ε θ : ℝ) (q : Fin n → ℕ) :
    jsqDriftOp lam mu (fun q' ↦ Real.exp (θ * ε * (jsqTotal q' : ℝ))) q =
      (1 - Real.exp (-ε * θ)) *
        (-jsqGamma n lam mu ε θ * Real.exp (θ * ε * (jsqTotal q : ℝ)) +
          jsqBeta mu ε θ q) := by
  have hcard : ((jsqArgmin q).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_jsqArgmin_pos q).ne'
  set V : (Fin n → ℕ) → ℝ := fun q' ↦ Real.exp (θ * ε * (jsqTotal q' : ℝ))
  have harr : (lam / ((jsqArgmin q).card : ℝ)) *
      (∑ i ∈ jsqArgmin q, (V (q + Pi.single i 1) - V q)) =
      lam * (1 - Real.exp (-ε * θ)) * Real.exp (ε * θ) * V q := by
    have hpt (i : Fin n) : V (q + Pi.single i 1) - V q = (Real.exp (ε * θ) - 1) * V q := by
      dsimp only [V]
      rw [jsqTotal_add_single, Nat.cast_add, Nat.cast_one,
        show θ * ε * ((jsqTotal q : ℝ) + 1) = ε * θ + θ * ε * (jsqTotal q : ℝ) by ring,
        Real.exp_add]
      ring
    simp_rw [hpt]
    rw [Finset.sum_const, nsmul_eq_mul]
    have hid : Real.exp (ε * θ) - 1 = (1 - Real.exp (-ε * θ)) * Real.exp (ε * θ) := by
      rw [sub_mul, one_mul, ← Real.exp_add, show -ε * θ + ε * θ = 0 by ring, Real.exp_zero]
    rw [hid]; field_simp [hcard]
  have hdep : mu * (∑ j : Fin n, if 0 < q j then V (q - Pi.single j 1) - V q else 0) =
      (1 - Real.exp (-ε * θ)) * (-(n : ℝ) * mu * V q + jsqBeta mu ε θ q) := by
    have hpt (j : Fin n) :
        (if 0 < q j then V (q - Pi.single j 1) - V q else 0) =
          (Real.exp (-ε * θ) - 1) * V q -
            (Real.exp (-ε * θ) - 1) * V q * (if q j = 0 then (1 : ℝ) else 0) := by
      split_ifs with hj h0
      · omega
      · dsimp only [V]
        rw [jsqTotal_sub_single hj, Nat.cast_sub (hj.trans_le (le_jsqTotal q j)), Nat.cast_one,
          show θ * ε * ((jsqTotal q : ℝ) - 1) = (-ε * θ) + θ * ε * (jsqTotal q : ℝ) by ring,
          Real.exp_add]
        ring
      · ring
      · omega
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    rw [jsqBeta_def]; ring
  rw [jsqDriftOp_def, harr, hdep, jsqGamma_def]
  ring

/-- Steady-state scaled total-queue MGF identity in the bounded regime `θ < 0`
(valid for all `ε ∈ (0, 1)`). -/
theorem jsq_mgf_steady_state_of_neg {n : ℕ} [NeZero n] {lam mu ε θ : ℝ}
    (hmu : 0 < mu) (hε : ε ∈ Set.Ioo 0 1) (hlam : lam = (n : ℝ) * mu * (1 - ε))
    (hθ : θ < 0) :
    Integrable (fun q ↦ Real.exp (θ * ε * (jsqTotal q : ℝ))) (jsqStationaryMeasure n lam mu) ∧
      Integrable (jsqBeta mu ε θ) (jsqStationaryMeasure n lam mu) ∧
      ∫ q, Real.exp (θ * ε * (jsqTotal q : ℝ)) ∂(jsqStationaryMeasure n lam mu) =
        (1 / jsqGamma n lam mu ε θ) *
          ∫ q, jsqBeta mu ε θ q ∂(jsqStationaryMeasure n lam mu) := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hlam_pos : 0 < lam := by rw [hlam]; exact mul_pos (mul_pos hn hmu) (sub_pos.mpr hε.2)
  have hstab : lam < (n : ℝ) * mu := by rw [hlam]; nlinarith [mul_pos hn hmu, hε.1]
  set ν := jsqStationaryMeasure n lam mu
  set V : (Fin n → ℕ) → ℝ := fun q ↦ Real.exp (θ * ε * (jsqTotal q : ℝ))
  have hV_le1 (q : Fin n → ℕ) : V q ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by nlinarith [hε.1]) (Nat.cast_nonneg _))
  have hV_int : Integrable V ν :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (ae_of_all _ fun q ↦ by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hV_le1 q)
  have hB_int : Integrable (jsqBeta mu ε θ) ν :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable (mu * (n : ℝ))
      (ae_of_all _ fun q ↦ by
        rw [Real.norm_of_nonneg (jsqBeta_nonneg hmu.le ε θ q), jsqBeta_def]
        have hs : (∑ i : Fin n, if q i = 0 then (1 : ℝ) else 0) ≤ (n : ℝ) := by
          calc ∑ i : Fin n, (if q i = 0 then (1 : ℝ) else 0)
              ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
            _ = (n : ℝ) := by simp
        exact (mul_le_of_le_one_right (by positivity) (hV_le1 q)).trans
          (mul_le_mul_of_nonneg_left hs hmu.le))
  have hzero := Kernel.integral_sub_eq_zero_of_invariant (jsqKernel (n := n) hlam_pos hmu)
    (jsqStationaryMeasure_invariant hlam_pos hmu hstab) hV_int
  have hΛ : 0 < lam + (n : ℝ) * mu := add_pos hlam_pos (mul_pos hn hmu)
  have hdr_zero : ∫ q, jsqDriftOp lam mu V q ∂ν = 0 := by
    simp_rw [integral_jsqKernel_sub_eq_jsqDriftOp_div hlam_pos hmu V, div_eq_inv_mul] at hzero
    rw [integral_const_mul] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left (inv_ne_zero hΛ.ne')
  have h1m_ne : 1 - Real.exp (-ε * θ) ≠ 0 :=
    sub_ne_zero.mpr (ne_of_lt (Real.one_lt_exp_iff.mpr (by nlinarith [hε.1])))
  have hcomb : -jsqGamma n lam mu ε θ * (∫ q, V q ∂ν) + ∫ q, jsqBeta mu ε θ q ∂ν = 0 := by
    dsimp only [V] at hdr_zero
    simp_rw [jsqDriftOp_exp_total] at hdr_zero
    rw [integral_const_mul] at hdr_zero
    have hinner := (mul_eq_zero.mp hdr_zero).resolve_left h1m_ne
    rwa [integral_add (hV_int.const_mul _) hB_int, integral_const_mul] at hinner
  have hγ_pos := jsqGamma_pos hmu hε hlam (hθ.trans (heavyTrafficRate_pos hε))
  refine ⟨hV_int, hB_int, ?_⟩
  have hdiv : ∫ q, V q ∂ν = (∫ q, jsqBeta mu ε θ q ∂ν) / jsqGamma n lam mu ε θ := by
    rw [eq_div_iff hγ_pos.ne']; linarith
  rw [hdiv, one_div_mul_eq_div]

/-- **Exact server-level steady-state idle probability**: for any `n ≥ 1`, `0 < mu`, `ε ∈ (0, 1)`,
`lam = n * mu * (1 - ε)`, and server `i : Fin n`, the steady-state idle probability of server `i`
is `(jsqStationaryMeasure n lam mu).real {q | q i = 0} = ε`. -/
theorem jsq_prob_idle_coord_eq {n : ℕ} [NeZero n] {lam mu ε : ℝ}
    (hmu : 0 < mu) (hε : ε ∈ Set.Ioo 0 1) (hlam : lam = (n : ℝ) * mu * (1 - ε)) (i : Fin n) :
    (jsqStationaryMeasure n lam mu).real {q | q i = 0} = ε := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  set ν := jsqStationaryMeasure n lam mu
  let θSeq (k : ℕ) : ℝ := -(1 / ((k : ℝ) + 1))
  have hθ_neg (k : ℕ) : θSeq k < 0 := neg_lt_zero.mpr (by positivity)
  have hθ_lim : Tendsto θSeq atTop (𝓝 0) := by
    rw [← neg_zero]
    exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
  have hid (k : ℕ) : ∫ q, jsqBeta mu ε (θSeq k) q ∂ν =
      jsqGamma n lam mu ε (θSeq k) *
        ∫ q, Real.exp (θSeq k * ε * (jsqTotal q : ℝ)) ∂ν := by
    obtain ⟨_, _, heq⟩ := jsq_mgf_steady_state_of_neg (n := n) hmu hε hlam (hθ_neg k)
    have hγ := (jsqGamma_pos (n := n) hmu hε hlam
      ((hθ_neg k).trans (heavyTrafficRate_pos hε))).ne'
    rw [heq, ← mul_assoc, mul_one_div_cancel hγ, one_mul]
  have hlim_lhs : Tendsto (fun k : ℕ ↦ ∫ q, jsqBeta mu ε (θSeq k) q ∂ν) atTop
      (𝓝 (∫ q, (mu * ∑ j : Fin n, if q j = 0 then (1 : ℝ) else 0) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ mu * (n : ℝ))
      (fun _ ↦ Measurable.of_discrete.aestronglyMeasurable) (integrable_const _)
      (fun k ↦ ae_of_all _ fun q ↦ ?_) (ae_of_all _ fun q ↦ ?_)
    · rw [Real.norm_of_nonneg (jsqBeta_nonneg hmu.le ε (θSeq k) q), jsqBeta_def]
      have hexp1 : Real.exp (θSeq k * ε * (jsqTotal q : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (by nlinarith [hθ_neg k, hε.1]) (Nat.cast_nonneg _))
      have hs : (∑ j : Fin n, if q j = 0 then (1 : ℝ) else 0) ≤ (n : ℝ) := by
        calc ∑ j : Fin n, (if q j = 0 then (1 : ℝ) else 0)
            ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
          _ = (n : ℝ) := by simp
      exact (mul_le_of_le_one_right (by positivity) hexp1).trans
        (mul_le_mul_of_nonneg_left hs hmu.le)
    · simp only [jsqBeta_def]
      have hexp : Tendsto (fun k : ℕ ↦ Real.exp (θSeq k * ε * (jsqTotal q : ℝ)))
          atTop (𝓝 1) := by
        rw [← Real.exp_zero]
        exact (Real.continuous_exp.tendsto 0).comp
          (by simpa using (hθ_lim.mul_const ε).mul_const (jsqTotal q : ℝ))
      simpa using hexp.const_mul (mu * ∑ j : Fin n, if q j = 0 then (1 : ℝ) else 0)
  have hlim_V : Tendsto (fun k : ℕ ↦ ∫ q, Real.exp (θSeq k * ε * (jsqTotal q : ℝ)) ∂ν)
      atTop (𝓝 1) := by
    have h1 : (1 : ℝ) = ∫ _q, (1 : ℝ) ∂ν := by simp [probReal_univ]
    rw [h1]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun _ ↦ Measurable.of_discrete.aestronglyMeasurable) (integrable_const _)
      (fun k ↦ ae_of_all _ fun q ↦ ?_) (ae_of_all _ fun q ↦ ?_)
    · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (by nlinarith [hθ_neg k, hε.1]) (Nat.cast_nonneg _))
    · rw [← Real.exp_zero]
      exact (Real.continuous_exp.tendsto 0).comp
        (by simpa using (hθ_lim.mul_const ε).mul_const (jsqTotal q : ℝ))
  have hlim_γ : Tendsto (fun k : ℕ ↦ jsqGamma n lam mu ε (θSeq k)) atTop
      (𝓝 ((n : ℝ) * mu * ε)) := by
    have h0 : (n : ℝ) * mu * ε = (n : ℝ) * mu - lam * Real.exp (ε * 0) := by
      rw [hlam, mul_zero, Real.exp_zero]; ring
    rw [h0]; simp_rw [jsqGamma_def]
    have hexp : Tendsto (fun k : ℕ ↦ Real.exp (ε * θSeq k)) atTop (𝓝 (Real.exp (ε * 0))) :=
      (Real.continuous_exp.tendsto (ε * 0)).comp (hθ_lim.const_mul ε)
    exact tendsto_const_nhds.sub (hexp.const_mul lam)
  have hlim_rhs : Tendsto (fun k : ℕ ↦ ∫ q, jsqBeta mu ε (θSeq k) q ∂ν) atTop
      (𝓝 ((n : ℝ) * mu * ε)) := by
    simp_rw [hid]; simpa using hlim_γ.mul hlim_V
  have heq_int := tendsto_nhds_unique hlim_lhs hlim_rhs
  rw [integral_const_mul, integral_finsetSum Finset.univ
    (fun _ _ ↦ Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (ae_of_all _ fun _ ↦ by split_ifs <;> norm_num))] at heq_int
  have hind (j : Fin n) : ∫ q, (if q j = 0 then (1 : ℝ) else 0) ∂ν = ν.real {q | q i = 0} := by
    have hji := jsqStationaryMeasure_real_coord_eq n lam mu j i 0
    have h1 : (fun q : Fin n → ℕ ↦ if q j = 0 then (1 : ℝ) else 0) =
        {q : Fin n → ℕ | q j = 0}.indicator 1 := funext fun q ↦ by simp [Set.indicator]
    rw [h1, integral_indicator_one MeasurableSet.of_discrete, hji]
  simp_rw [hind, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at heq_int
  nlinarith [mul_pos hn hmu]

/-- **Steady-state scaled total-queue MGF identity**: for `n ≥ 1`, `0 < mu`, `ε ∈ (0, 1)` (with
`ε ≤ 1 / 2` when `0 < θ`), `lam = n * mu * (1 - ε)`, `θ < heavyTrafficRate ε`, and
`θ * n * ε ≤ jsqThetaPerp`, `exp(θ ε jsqTotal q)` and `jsqBeta mu ε θ` are integrable under
`jsqStationaryMeasure n lam mu` and
`𝔼_{π_n}[exp(θ ε jsqTotal q)] = (1 / jsqGamma n lam mu ε θ) * 𝔼_{π_n}[jsqBeta mu ε θ q]`. -/
theorem jsq_mgf_steady_state {n : ℕ} [NeZero n] {lam mu ε θ : ℝ}
    (hmu : 0 < mu) (hε : ε ∈ Set.Ioo 0 1) (hε_pos : 0 < θ → ε ≤ 1 / 2)
    (hlam : lam = (n : ℝ) * mu * (1 - ε)) (hθ : θ < heavyTrafficRate ε)
    (hθ_perp : θ * (n : ℝ) * ε ≤ jsqThetaPerp) :
    Integrable (fun q ↦ Real.exp (θ * ε * (jsqTotal q : ℝ))) (jsqStationaryMeasure n lam mu) ∧
      Integrable (jsqBeta mu ε θ) (jsqStationaryMeasure n lam mu) ∧
      ∫ q, Real.exp (θ * ε * (jsqTotal q : ℝ)) ∂(jsqStationaryMeasure n lam mu) =
        (1 / jsqGamma n lam mu ε θ) *
          ∫ q, jsqBeta mu ε θ q ∂(jsqStationaryMeasure n lam mu) := by
  rcases lt_trichotomy θ 0 with hneg | rfl | hpos
  · exact jsq_mgf_steady_state_of_neg hmu hε hlam hneg
  · set ν := jsqStationaryMeasure n lam mu
    have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    have hV : (fun q : Fin n → ℕ ↦ Real.exp (0 * ε * (jsqTotal q : ℝ))) = fun _ ↦ 1 :=
      funext fun _ ↦ by simp
    have hB : jsqBeta (n := n) mu ε 0 =
        fun q ↦ mu * ∑ i : Fin n, if q i = 0 then (1 : ℝ) else 0 :=
      funext fun q ↦ by simp [jsqBeta_def]
    have hB_int : Integrable (jsqBeta (n := n) mu ε 0) ν := by
      rw [hB]
      exact (integrable_finsetSum Finset.univ fun _ _ ↦
        Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
          (ae_of_all _ fun _ ↦ by split_ifs <;> norm_num)).const_mul mu
    refine ⟨by rw [hV]; exact integrable_const 1, hB_int, ?_⟩
    rw [hV, integral_const, probReal_univ, smul_eq_mul, one_mul, hB, integral_const_mul,
      integral_finsetSum Finset.univ (fun _ _ ↦
        Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
          (ae_of_all _ fun _ ↦ by split_ifs <;> norm_num))]
    have hind (j : Fin n) : ∫ q, (if q j = 0 then (1 : ℝ) else 0) ∂ν = ε := by
      have h1 : (fun q : Fin n → ℕ ↦ if q j = 0 then (1 : ℝ) else 0) =
          {q : Fin n → ℕ | q j = 0}.indicator 1 := funext fun q ↦ by simp [Set.indicator]
      rw [h1, integral_indicator_one MeasurableSet.of_discrete,
        jsq_prob_idle_coord_eq hmu hε hlam j]
    simp_rw [hind, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [jsqGamma_def, hlam, mul_zero, Real.exp_zero, mul_one]
    have hne : (n : ℝ) * mu * ε ≠ 0 := (mul_pos (mul_pos hn hmu) hε.1).ne'
    have hden : (n : ℝ) * mu - (n : ℝ) * mu * (1 - ε) = (n : ℝ) * mu * ε := by ring
    rw [hden]; field_simp [hne, hε.1.ne']
  · have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    have hε_oc : ε ∈ Set.Ioc 0 (1 / 2) := ⟨hε.1, hε_pos hpos⟩
    have hlam_pos : 0 < lam := by rw [hlam]; exact mul_pos (mul_pos hn hmu) (sub_pos.mpr hε.2)
    have hstab : lam < (n : ℝ) * mu := by rw [hlam]; nlinarith [mul_pos hn hmu, hε.1]
    set Λ : ℝ := lam + (n : ℝ) * mu
    have hΛ : 0 < Λ := add_pos hlam_pos (mul_pos hn hmu)
    have h1m : 0 < 1 - Real.exp (-ε * θ) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [hε.1]))
    have hγ_cts := jsqGamma_pos hmu hε hlam hθ
    set c : ℝ := (1 - Real.exp (-ε * θ)) / Λ
    have hc_pos : 0 < c := div_pos h1m hΛ
    set γ : ℝ := c * jsqGamma n lam mu ε θ
    have hγ_pos : 0 < γ := mul_pos hc_pos hγ_cts
    let V (q : Fin n → ℕ) : ℝ := Real.exp (θ * ε * (jsqTotal q : ℝ))
    let b (q : Fin n → ℕ) : ℝ := c * jsqBeta mu ε θ q
    have hdrift (q : Fin n → ℕ) :
        (∫ q', V q' ∂(jsqKernel (n := n) hlam_pos hmu q)) - V q = -γ * V q + b q := by
      rw [integral_jsqKernel_sub_eq_jsqDriftOp_div hlam_pos hmu V, jsqDriftOp_exp_total]
      dsimp only [γ, b, c, Λ]; ring
    have hβ_le_W (q : Fin n → ℕ) : jsqBeta mu ε θ q ≤ mu * jsqWPerp (θ * (n : ℝ) * ε) q := by
      rw [jsqBeta_def, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hmu.le
      rw [Finset.sum_mul, jsqWPerp_def, jsqUPerp_def]
      have hterm : ∑ i : Fin n, (if q i = 0 then (1 : ℝ) else 0) *
          Real.exp (θ * ε * (jsqTotal q : ℝ)) ≤
          ∑ i : Fin n, Real.exp (-(θ * (n : ℝ) * ε) * jsqPerp q i) :=
        Finset.sum_le_sum fun i _ ↦ by
          split_ifs with hqi
          · rw [one_mul, jsqTotal_eq_mul_sub_jsqPerp q i, hqi, Nat.cast_zero, zero_sub]
            exact le_of_eq (by congr 1; ring)
          · rw [zero_mul]; exact (Real.exp_pos _).le
      linarith [jsqVPerp_nonneg (θ * (n : ℝ) * ε) q]
    have hθp_mem : θ * (n : ℝ) * ε ∈ Set.Ioc 0 jsqThetaPerp :=
      ⟨mul_pos (mul_pos hpos hn) hε.1, hθ_perp⟩
    have hb_bdd (t : ℕ) :
        ∫ q, b q ∂(((jsqKernel (n := n) hlam_pos hmu ^ t :
          Kernel (Fin n → ℕ) (Fin n → ℕ)) ∘ₘ Measure.dirac 0)) ≤
          c * mu * (jsqKappaPerp * (n : ℝ)) := by
      set μt := ((jsqKernel (n := n) hlam_pos hmu ^ t :
        Kernel (Fin n → ℕ) (Fin n → ℕ)) ∘ₘ Measure.dirac 0)
      have hb_int := integrable_jsqKernel_pow_comp_dirac_zero (n := n) hlam_pos hmu b t
      have hW_int := integrable_jsqKernel_pow_comp_dirac_zero (n := n) hlam_pos hmu
        (jsqWPerp (θ * (n : ℝ) * ε)) t
      calc ∫ q, b q ∂μt
          ≤ ∫ q, (c * mu) * jsqWPerp (θ * (n : ℝ) * ε) q ∂μt :=
            integral_mono hb_int (hW_int.const_mul (c * mu)) fun q ↦ by
              dsimp only [b]; rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left (hβ_le_W q) hc_pos.le
        _ = (c * mu) * ∫ q, jsqWPerp (θ * (n : ℝ) * ε) q ∂μt := integral_const_mul _ _
        _ ≤ (c * mu) * (jsqKappaPerp * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (jsqWPerp_pow_comp_dirac_zero_le hlam_pos hmu hε_oc hlam hθp_mem t) (by positivity)
    obtain ⟨hV_π, hb_π, heq⟩ := integrable_and_integral_eq_of_invariant_drift_of_bdd
      (jsqKernel (n := n) hlam_pos hmu) (jsqStationaryMeasure_invariant hlam_pos hmu hstab)
      (Measure.dirac 0) (fun _ ↦ (Real.exp_pos _).le)
      (integrable_jsqKernel_pow_comp_dirac_zero (n := n) hlam_pos hmu V)
      hdrift (Or.inl ⟨hγ_pos, c * mu * (jsqKappaPerp * (n : ℝ)), hb_bdd⟩)
    have hB_π : Integrable (jsqBeta mu ε θ) (jsqStationaryMeasure n lam mu) := by
      have := hb_π.const_mul c⁻¹
      simpa only [b, ← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul] using this
    refine ⟨hV_π, hB_π, ?_⟩
    rw [heq]; dsimp only [b, γ]
    rw [integral_const_mul]
    have hc_ne := hc_pos.ne'; have hγ_ne := hγ_cts.ne'
    field_simp [hc_ne, hγ_ne]

/-! ### 2. Claim 1: Hölder / Exponential SSC Bound on Boundary Idle Terms -/

private lemma abs_exp_sub_one_le_abs_mul_exp_abs (x : ℝ) :
    |Real.exp x - 1| ≤ |x| * Real.exp |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hx)), abs_of_nonneg hx]
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h; linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hx)), neg_sub, abs_of_nonpos hx]
    have h1 : 1 - Real.exp x ≤ -x := by linarith [Real.add_one_le_exp x]
    have h2 : (1 : ℝ) ≤ Real.exp (-x) := Real.one_le_exp (by linarith)
    nlinarith

private lemma five_eighths_lt_log_two : (5 : ℝ) / 8 < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt two_pos]
  have h1 : (27 : ℝ) / 32 ≤ Real.exp (-(5 : ℝ) / 32) := by
    linarith [Real.add_one_le_exp (-(5 : ℝ) / 32)]
  have hm := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (5 / 32 : ℝ)).le
  rw [← Real.exp_add, show -(5 : ℝ) / 32 + 5 / 32 = 0 by ring, Real.exp_zero] at hm
  have hstep : Real.exp (5 / 32 : ℝ) ≤ 32 / 27 := by linarith
  have hpow : Real.exp (5 / 8 : ℝ) = (Real.exp (5 / 32 : ℝ)) ^ 4 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [hpow]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le hstep 4).trans_lt (by norm_num)

private lemma young_rpow_le {u v p q : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hp : 0 < p) (hq : 0 < q) (hpq : 1 / p + 1 / q = 1) :
    u * v ≤ (1 / p) * u ^ p + (1 / q) * v ^ q := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · rw [zero_mul]; positivity
  · rcases eq_or_lt_of_le hv with rfl | hv_pos
    · rw [mul_zero]; positivity
    · set a : ℝ := p * Real.log u
      set b : ℝ := q * Real.log v
      set m : ℝ := (1 / p) * a + (1 / q) * b
      have hm_eq : Real.exp m = u * v := by
        dsimp only [m, a, b]
        rw [← mul_assoc, one_div_mul_cancel hp.ne', one_mul,
          ← mul_assoc, one_div_mul_cancel hq.ne', one_mul,
          Real.exp_add, Real.exp_log hu_pos, Real.exp_log hv_pos]
      have ha : 1 + (a - m) ≤ u ^ p / (u * v) := by
        calc 1 + (a - m) ≤ Real.exp (a - m) := by linarith [Real.add_one_le_exp (a - m)]
          _ = Real.exp a / Real.exp m := Real.exp_sub a m
          _ = u ^ p / (u * v) := by
              rw [hm_eq, Real.rpow_def_of_pos hu_pos]; dsimp only [a]; rw [mul_comm]
      have hb : 1 + (b - m) ≤ v ^ q / (u * v) := by
        calc 1 + (b - m) ≤ Real.exp (b - m) := by linarith [Real.add_one_le_exp (b - m)]
          _ = Real.exp b / Real.exp m := Real.exp_sub b m
          _ = v ^ q / (u * v) := by
              rw [hm_eq, Real.rpow_def_of_pos hv_pos]; dsimp only [b]; rw [mul_comm]
      have hcomb : 1 ≤ (1 / p) * (u ^ p / (u * v)) + (1 / q) * (v ^ q / (u * v)) := by
        have h1 := mul_le_mul_of_nonneg_left ha (one_div_nonneg.mpr hp.le)
        have h2 := mul_le_mul_of_nonneg_left hb (one_div_nonneg.mpr hq.le)
        have hlin : (1 / p) * (1 + (a - m)) + (1 / q) * (1 + (b - m)) = 1 := by
          dsimp only [m]
          calc (1 / p) * (1 + (a - ((1 / p) * a + (1 / q) * b))) +
                (1 / q) * (1 + (b - ((1 / p) * a + (1 / q) * b)))
              = (1 / p + 1 / q) +
                  (1 - (1 / p + 1 / q)) * ((1 / p) * a + (1 / q) * b) := by ring
            _ = 1 := by rw [hpq]; ring
        linarith
      have hmul := mul_le_mul_of_nonneg_right hcomb (mul_pos hu_pos hv_pos).le
      have huv : u * v ≠ 0 := (mul_pos hu_pos hv_pos).ne'
      linarith [show ((1 / p) * (u ^ p / (u * v)) + (1 / q) * (v ^ q / (u * v))) * (u * v) =
        (1 / p) * u ^ p + (1 / q) * v ^ q by field_simp [huv]]

private lemma integral_mul_le_rpow_of_add_inv_eq_one {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (μ : Measure S) {f g : S → ℝ} {p q : ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hp : 0 < p) (hq : 0 < q) (hpq : 1 / p + 1 / q = 1)
    (hfp : Integrable (fun x ↦ f x ^ p) μ) (hgq : Integrable (fun x ↦ g x ^ q) μ) :
    Integrable (fun x ↦ f x * g x) μ ∧
      ∫ x, f x * g x ∂μ ≤
        (∫ x, f x ^ p ∂μ) ^ (1 / p) * (∫ x, g x ^ q ∂μ) ^ (1 / q) := by
  have hdom := (hfp.const_mul (1 / p)).add (hgq.const_mul (1 / q))
  have hfg_int : Integrable (fun x ↦ f x * g x) μ :=
    hdom.mono' Measurable.of_discrete.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hf0 x) (hg0 x))]
        exact young_rpow_le (hf0 x) (hg0 x) hp hq hpq)
  refine ⟨hfg_int, ?_⟩
  set Ip : ℝ := ∫ x, f x ^ p ∂μ
  set Iq : ℝ := ∫ x, g x ^ q ∂μ
  have hIp0 : 0 ≤ Ip := integral_nonneg fun x ↦ Real.rpow_nonneg (hf0 x) p
  have hIq0 : 0 ≤ Iq := integral_nonneg fun x ↦ Real.rpow_nonneg (hg0 x) q
  rcases eq_or_lt_of_le hIp0 with hIp_z | hIp_pos
  · have hae : (fun x ↦ f x ^ p) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x ↦ Real.rpow_nonneg (hf0 x) p) hfp).mp hIp_z.symm
    have hfg_ae : (fun x ↦ f x * g x) =ᵐ[μ] fun _ ↦ 0 := hae.mono fun x hx ↦ by
      have hfx : f x = 0 := by
        by_contra hne
        exact (Real.rpow_pos_of_pos ((hf0 x).lt_of_ne' hne) p).ne' hx
      simp [hfx]
    rw [integral_congr_ae hfg_ae, integral_zero]
    positivity
  · rcases eq_or_lt_of_le hIq0 with hIq_z | hIq_pos
    · have hae : (fun x ↦ g x ^ q) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun x ↦ Real.rpow_nonneg (hg0 x) q) hgq).mp hIq_z.symm
      have hfg_ae : (fun x ↦ f x * g x) =ᵐ[μ] fun _ ↦ 0 := hae.mono fun x hx ↦ by
        have hgx : g x = 0 := by
          by_contra hne
          exact (Real.rpow_pos_of_pos ((hg0 x).lt_of_ne' hne) q).ne' hx
        simp [hgx]
      rw [integral_congr_ae hfg_ae, integral_zero]
      positivity
    · set A : ℝ := Ip ^ (1 / p)
      set B : ℝ := Iq ^ (1 / q)
      have hA_pos : 0 < A := Real.rpow_pos_of_pos hIp_pos _
      have hB_pos : 0 < B := Real.rpow_pos_of_pos hIq_pos _
      have hAp : A ^ p = Ip := by
        dsimp only [A]; rw [← Real.rpow_mul hIp0, one_div_mul_cancel hp.ne', Real.rpow_one]
      have hBq : B ^ q = Iq := by
        dsimp only [B]; rw [← Real.rpow_mul hIq0, one_div_mul_cancel hq.ne', Real.rpow_one]
      have hpt (x : S) : (f x / A) * (g x / B) ≤
          (1 / p / Ip) * f x ^ p + (1 / q / Iq) * g x ^ q := by
        have hy := young_rpow_le (div_nonneg (hf0 x) hA_pos.le) (div_nonneg (hg0 x) hB_pos.le)
          hp hq hpq
        rw [Real.div_rpow (hf0 x) hA_pos.le, Real.div_rpow (hg0 x) hB_pos.le, hAp, hBq] at hy
        linarith [show (1 / p) * (f x ^ p / Ip) = (1 / p / Ip) * f x ^ p by ring,
          show (1 / q) * (g x ^ q / Iq) = (1 / q / Iq) * g x ^ q by ring]
      have hint_scaled : Integrable (fun x ↦ (f x / A) * (g x / B)) μ :=
        (hfg_int.const_mul (A * B)⁻¹).congr (ae_of_all _ fun _ ↦ by ring)
      have hmono := integral_mono (g := fun x ↦ (1 / p / Ip) * f x ^ p + (1 / q / Iq) * g x ^ q)
        hint_scaled ((hfp.const_mul (1 / p / Ip)).add (hgq.const_mul (1 / q / Iq))) hpt
      rw [integral_add (hfp.const_mul _) (hgq.const_mul _), integral_const_mul,
        integral_const_mul, show (1 / p / Ip) * Ip + (1 / q / Iq) * Iq = 1 by
          rw [div_mul_cancel₀ _ hIp_pos.ne', div_mul_cancel₀ _ hIq_pos.ne']; exact hpq] at hmono
      have hlhs : ∫ x, (f x / A) * (g x / B) ∂μ = (∫ x, f x * g x ∂μ) / (A * B) := by
        simp_rw [div_mul_div_comm, div_eq_mul_inv]; rw [integral_mul_const]
      rw [hlhs, div_le_one (mul_pos hA_pos hB_pos)] at hmono
      exact hmono

/-- **Hölder / State-Space-Collapse bound on boundary idle terms**: for `n ≥ 1`, `0 < mu`,
`ε ∈ (0, 1 / 2]`, `lam = n * mu * (1 - ε)`, and `2 |θ| n ε log(1 / ε) < jsqThetaPerp`,
`∑_i 𝔼_{π_n}[1_{q_i = 0} |exp(θ ε jsqTotal q) - 1|] ≤ (2 e κ_⊥^2 / θ_⊥) |θ| n^2 ε^2 log(1 / ε)`. -/
theorem jsq_sum_idle_abs_exp_sub_one_le {n : ℕ} [NeZero n] {lam mu ε θ : ℝ}
    (hmu : 0 < mu) (hε : ε ∈ Set.Ioc 0 (1 / 2)) (hlam : lam = (n : ℝ) * mu * (1 - ε))
    (hθ_perp : 2 * |θ| * (n : ℝ) * ε * Real.log (1 / ε) < jsqThetaPerp) :
    (∑ i : Fin n, ∫ q, (if q i = 0 then |Real.exp (θ * ε * (jsqTotal q : ℝ)) - 1| else 0)
      ∂(jsqStationaryMeasure n lam mu)) ≤
      (2 * Real.exp 1 * jsqKappaPerp ^ 2 / jsqThetaPerp) *
        |θ| * (n : ℝ) ^ 2 * ε ^ 2 * Real.log (1 / ε) := by
  by_cases hθ0 : θ = 0
  · subst hθ0; simp
  · have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    have hε_pos : 0 < ε := hε.1
    have hθp_pos : 0 < jsqThetaPerp := jsqThetaPerp_pos
    have hκp_pos : 0 < jsqKappaPerp := jsqKappaPerp_pos
    have hε_oo : ε ∈ Set.Ioo 0 1 := ⟨hε_pos, by linarith [hε.2]⟩
    set r : ℝ := Real.log (1 / ε)
    have hr_gt : 5 / 8 < r := by
      have hge2 : (2 : ℝ) ≤ 1 / ε := (le_div_iff₀ hε_pos).mpr (by linarith [hε.2])
      exact five_eighths_lt_log_two.trans_le (Real.log_le_log two_pos hge2)
    have hr_pos : 0 < r := by linarith
    set s : ℝ := |θ| * (n : ℝ) * ε
    have hs_pos : 0 < s := mul_pos (mul_pos (abs_pos.mpr hθ0) hn) hε_pos
    have h2sr : 2 * s * r < jsqThetaPerp := by dsimp only [s, r]; linarith
    have hs_lt_45 : s < (4 / 5) * jsqThetaPerp := by nlinarith
    set ν := jsqStationaryMeasure n lam mu
    let i₀ : Fin n := ⟨0, NeZero.pos n⟩
    have hpt_eq (i : Fin n) (q : Fin n → ℕ) :
        (if q i = 0 then |Real.exp (θ * ε * (jsqTotal q : ℝ)) - 1| else 0) =
          if q i = 0 then |Real.exp (-θ * (n : ℝ) * ε * jsqPerp q i) - 1| else 0 := by
      split_ifs with hqi
      · rw [jsqTotal_eq_mul_sub_jsqPerp q i, hqi, Nat.cast_zero, zero_sub]
        congr 3; ring
      · rfl
    simp_rw [hpt_eq]
    have hsym (i : Fin n) :
        ∫ q, (if q i = 0 then |Real.exp (-θ * (n : ℝ) * ε * jsqPerp q i) - 1| else 0) ∂ν =
          ∫ q, (if q i₀ = 0 then |Real.exp (-θ * (n : ℝ) * ε * jsqPerp q i₀) - 1| else 0) ∂ν :=
      (jsqStationaryMeasure_integral_coord_perp_eq n lam mu
        (fun m y ↦ if m = 0 then |Real.exp (-θ * (n : ℝ) * ε * y) - 1| else 0) i i₀).2
    simp_rw [hsym, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpt_bound (q : Fin n → ℕ) :
        |Real.exp (-θ * (n : ℝ) * ε * jsqPerp q i₀) - 1| ≤
          s * |jsqPerp q i₀| * Real.exp (s * |jsqPerp q i₀|) := by
      have habs : |-θ * (n : ℝ) * ε * jsqPerp q i₀| = s * |jsqPerp q i₀| := by
        dsimp only [s]
        rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hn, abs_of_pos hε_pos]
      exact (abs_exp_sub_one_le_abs_mul_exp_abs _).trans_eq (by rw [habs])
    have hθp_oc : jsqThetaPerp ∈ Set.Ioc 0 jsqThetaPerp := ⟨hθp_pos, le_rfl⟩
    obtain ⟨hmgf_max_int, hmgf_max_le⟩ := jsq_ssc_abs_perp_mgf_le hmu hε hlam hθp_oc i₀
    by_cases hr1 : r ≤ 1
    · have hexp_eps : 1 ≤ Real.exp 1 * ε := by
        have hle_e : 1 / ε ≤ Real.exp 1 :=
          (Real.log_le_iff_le_exp (one_div_pos.mpr hε_pos)).mp hr1
        have := (div_le_iff₀ hε_pos).mp hle_e
        linarith
      have hlin_exp (q : Fin n → ℕ) :
          s * |jsqPerp q i₀| * Real.exp (s * |jsqPerp q i₀|) ≤
            (5 * s / jsqThetaPerp) * Real.exp (jsqThetaPerp * |jsqPerp q i₀|) := by
        set u : ℝ := |jsqPerp q i₀|
        have hu : 0 ≤ u := abs_nonneg _
        have h1 : (jsqThetaPerp / 5) * u ≤ Real.exp ((jsqThetaPerp / 5) * u) := by
          linarith [Real.add_one_le_exp ((jsqThetaPerp / 5) * u)]
        have h2 : Real.exp (s * u) ≤ Real.exp ((4 / 5) * jsqThetaPerp * u) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs_lt_45.le hu)
        have hprod := mul_le_mul h1 h2 (Real.exp_pos _).le (Real.exp_pos _).le
        rw [← Real.exp_add, show (jsqThetaPerp / 5) * u + (4 / 5) * jsqThetaPerp * u =
          jsqThetaPerp * u by ring] at hprod
        have hm := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ 5 * s / jsqThetaPerp)
        have hl : (5 * s / jsqThetaPerp) * ((jsqThetaPerp / 5) * u) = s * u := by
          have := hθp_pos.ne'; field_simp
        rwa [← mul_assoc, hl] at hm
      have hdom_int := hmgf_max_int.const_mul (5 * s / jsqThetaPerp)
      have hind_le (q : Fin n → ℕ) :
          (if q i₀ = 0 then |Real.exp (-θ * (n : ℝ) * ε * jsqPerp q i₀) - 1| else 0) ≤
            (5 * s / jsqThetaPerp) * Real.exp (jsqThetaPerp * |jsqPerp q i₀|) := by
        split_ifs
        · exact (hpt_bound q).trans (hlin_exp q)
        · positivity
      have hind_int : Integrable
          (fun q ↦ if q i₀ = 0 then |Real.exp (-θ * (n : ℝ) * ε * jsqPerp q i₀) - 1| else 0) ν :=
        hdom_int.mono' Measurable.of_discrete.aestronglyMeasurable
          (ae_of_all _ fun q ↦ by
            rw [Real.norm_of_nonneg (by split_ifs <;> positivity)]; exact hind_le q)
      have hint_le : ∫ q, (if q i₀ = 0 then
          |Real.exp (-θ * (n : ℝ) * ε * jsqPerp q i₀) - 1| else 0) ∂ν ≤
          (5 * jsqKappaPerp / jsqThetaPerp) * s := by
        calc ∫ q, (if q i₀ = 0 then |Real.exp (-θ * (n : ℝ) * ε * jsqPerp q i₀) - 1| else 0) ∂ν
            ≤ ∫ q, (5 * s / jsqThetaPerp) * Real.exp (jsqThetaPerp * |jsqPerp q i₀|) ∂ν :=
              integral_mono hind_int hdom_int hind_le
          _ = (5 * s / jsqThetaPerp) * ∫ q, Real.exp (jsqThetaPerp * |jsqPerp q i₀|) ∂ν :=
              integral_const_mul _ _
          _ ≤ (5 * s / jsqThetaPerp) * jsqKappaPerp :=
              mul_le_mul_of_nonneg_left hmgf_max_le (by positivity)
          _ = (5 * jsqKappaPerp / jsqThetaPerp) * s := by ring
      have hmul_n := mul_le_mul_of_nonneg_left hint_le hn.le
      have hcoeff : 5 ≤ 2 * (Real.exp 1 * ε) * jsqKappaPerp * r := by
        rw [jsqKappaPerp_def]; nlinarith
      have hrhs_ge : (5 * jsqKappaPerp / jsqThetaPerp) * (n : ℝ) * s ≤
          (2 * Real.exp 1 * jsqKappaPerp ^ 2 / jsqThetaPerp) *
            |θ| * (n : ℝ) ^ 2 * ε ^ 2 * r := by
        have hm := mul_le_mul_of_nonneg_right hcoeff
          (by positivity : 0 ≤ jsqKappaPerp * ((n : ℝ) * s) / jsqThetaPerp)
        dsimp only [s] at hm ⊢
        linarith [show 5 * (jsqKappaPerp * ((n : ℝ) * (|θ| * (n : ℝ) * ε)) / jsqThetaPerp) =
          (5 * jsqKappaPerp / jsqThetaPerp) * (n : ℝ) * (|θ| * (n : ℝ) * ε) by ring,
          show (2 * (Real.exp 1 * ε) * jsqKappaPerp * r) *
            (jsqKappaPerp * ((n : ℝ) * (|θ| * (n : ℝ) * ε)) / jsqThetaPerp) =
            (2 * Real.exp 1 * jsqKappaPerp ^ 2 / jsqThetaPerp) *
              |θ| * (n : ℝ) ^ 2 * ε ^ 2 * r by ring]
      linarith
    · push Not at hr1
      set p : ℝ := r / (r - 1)
      have hp_pos : 0 < p := div_pos hr_pos (sub_pos.mpr hr1)
      have hpq : 1 / p + 1 / r = 1 := by
        dsimp only [p]; have hr_ne := hr_pos.ne'; have hr1_ne : r - 1 ≠ 0 := (sub_pos.mpr hr1).ne'
        field_simp [hr_ne, hr1_ne]; ring
      let f (q : Fin n → ℕ) : ℝ := if q i₀ = 0 then 1 else 0
      let g (q : Fin n → ℕ) : ℝ := |Real.exp (-θ * (n : ℝ) * ε * jsqPerp q i₀) - 1|
      have hfp_eq : (fun q ↦ f q ^ p) = f := funext fun q ↦ by
        dsimp only [f]; split_ifs
        · exact Real.one_rpow p
        · exact Real.zero_rpow hp_pos.ne'
      have hfp_int : Integrable (fun q ↦ f q ^ p) ν := by
        rw [hfp_eq]
        exact Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
          (ae_of_all _ fun q ↦ by dsimp only [f]; split_ifs <;> norm_num)
      have hfp_val : (∫ q, f q ^ p ∂ν) ^ (1 / p) = Real.exp 1 * ε := by
        rw [hfp_eq]
        have hf_ind : f = {q : Fin n → ℕ | q i₀ = 0}.indicator 1 :=
          funext fun q ↦ by simp [f, Set.indicator]
        rw [hf_ind, integral_indicator_one MeasurableSet.of_discrete,
          jsq_prob_idle_coord_eq hmu hε_oo hlam i₀, Real.rpow_def_of_pos hε_pos]
        have hexp_arg : Real.log ε * (1 / p) = 1 + Real.log ε := by
          have hlog : Real.log ε = -r := by
            dsimp only [r]; rw [one_div, Real.log_inv, neg_neg]
          dsimp only [p]
          have hr_ne := hr_pos.ne'; have hr1_ne : r - 1 ≠ 0 := (sub_pos.mpr hr1).ne'
          rw [hlog]; field_simp [hr_ne, hr1_ne]; ring
        rw [hexp_arg, Real.exp_add, Real.exp_log hε_pos]
      let u (q : Fin n → ℕ) : ℝ := |jsqPerp q i₀|
      have hu2r_le (q : Fin n → ℕ) :
          (u q ^ r) ^ (2 : ℝ) ≤
            (2 * r / jsqThetaPerp) ^ (2 * r) * Real.exp (jsqThetaPerp * u q) := by
        have hu0 : 0 ≤ u q := abs_nonneg _
        rw [← Real.rpow_mul hu0, mul_comm r 2]
        have hbase : (jsqThetaPerp / (2 * r)) * u q ≤
            Real.exp ((jsqThetaPerp / (2 * r)) * u q) := by
          linarith [Real.add_one_le_exp ((jsqThetaPerp / (2 * r)) * u q)]
        have hrp := Real.rpow_le_rpow (by positivity) hbase (by positivity : (0 : ℝ) ≤ 2 * r)
        rw [Real.mul_rpow (by positivity) hu0, ← Real.exp_mul,
          show (jsqThetaPerp / (2 * r)) * u q * (2 * r) = jsqThetaPerp * u q by
            field_simp [hr_pos.ne']] at hrp
        have hc0 : 0 ≤ (2 * r / jsqThetaPerp) ^ (2 * r) := by positivity
        have hm := mul_le_mul_of_nonneg_left hrp hc0
        have hcancel : (2 * r / jsqThetaPerp) ^ (2 * r) *
            ((jsqThetaPerp / (2 * r)) ^ (2 * r) * u q ^ (2 * r)) = u q ^ (2 * r) := by
          rw [← mul_assoc, ← Real.mul_rpow (by positivity) (by positivity),
            show (2 * r / jsqThetaPerp) * (jsqThetaPerp / (2 * r)) = 1 by
              have hr_ne := hr_pos.ne'; have hθp_ne := hθp_pos.ne'
              field_simp [hr_ne, hθp_ne],
            Real.one_rpow, one_mul]
        rwa [hcancel] at hm
      have hu2r_int : Integrable (fun q ↦ (u q ^ r) ^ (2 : ℝ)) ν :=
        (hmgf_max_int.const_mul ((2 * r / jsqThetaPerp) ^ (2 * r))).mono'
          Measurable.of_discrete.aestronglyMeasurable
          (ae_of_all _ fun q ↦ by
            rw [Real.norm_of_nonneg (by positivity)]; exact hu2r_le q)
      have hu2r_bound : ∫ q, (u q ^ r) ^ (2 : ℝ) ∂ν ≤
          (2 * r / jsqThetaPerp) ^ (2 * r) * jsqKappaPerp := by
        have hc0 : 0 ≤ (2 * r / jsqThetaPerp) ^ (2 * r) := by positivity
        exact (integral_mono hu2r_int (hmgf_max_int.const_mul _) hu2r_le).trans
          ((integral_const_mul _ _).trans_le (mul_le_mul_of_nonneg_left hmgf_max_le hc0))
      have hexp2_eq (q : Fin n → ℕ) :
          Real.exp (r * s * u q) ^ (2 : ℝ) = Real.exp ((2 * s * r) * u q) := by
        rw [← Real.exp_mul]; congr 1; ring
      obtain ⟨hexp2_int', hexp2_le'⟩ := jsq_ssc_abs_perp_mgf_le hmu hε hlam
        ⟨by positivity, h2sr.le⟩ i₀
      have hexp2_int : Integrable (fun q ↦ Real.exp (r * s * u q) ^ (2 : ℝ)) ν := by
        simp_rw [hexp2_eq]; exact hexp2_int'
      have hexp2_bound : ∫ q, Real.exp (r * s * u q) ^ (2 : ℝ) ∂ν ≤ jsqKappaPerp := by
        simp_rw [hexp2_eq]; exact hexp2_le'
      obtain ⟨hcs_int, hcs_le⟩ := integral_mul_le_rpow_of_add_inv_eq_one ν
        (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) r) (fun _ ↦ (Real.exp_pos _).le)
        two_pos two_pos (by norm_num) hu2r_int hexp2_int
      have hcs_prod : ∫ q, u q ^ r * Real.exp (r * s * u q) ∂ν ≤
          (2 * r / jsqThetaPerp) ^ r * jsqKappaPerp := by
        refine hcs_le.trans ?_
        have h1 : (∫ q, (u q ^ r) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) ≤
            ((2 * r / jsqThetaPerp) ^ (2 * r) * jsqKappaPerp) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hu2r_bound (by norm_num)
        have h2 : (∫ q, Real.exp (r * s * u q) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) ≤
            jsqKappaPerp ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hexp2_bound (by norm_num)
        calc (∫ q, (u q ^ r) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) *
              (∫ q, Real.exp (r * s * u q) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ)
            ≤ ((2 * r / jsqThetaPerp) ^ (2 * r) * jsqKappaPerp) ^ (1 / 2 : ℝ) *
                jsqKappaPerp ^ (1 / 2 : ℝ) :=
              mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = (2 * r / jsqThetaPerp) ^ r * jsqKappaPerp := by
              rw [Real.mul_rpow (by positivity) hκp_pos.le,
                ← Real.rpow_mul (by positivity), show (2 * r) * (1 / 2 : ℝ) = r by ring,
                mul_assoc, ← Real.rpow_add hκp_pos]
              norm_num
      have hgr_pt (q : Fin n → ℕ) :
          g q ^ r ≤ s ^ r * (u q ^ r * Real.exp (r * s * u q)) := by
        calc g q ^ r
            ≤ (s * u q * Real.exp (s * u q)) ^ r :=
              Real.rpow_le_rpow (abs_nonneg _) (hpt_bound q) hr_pos.le
          _ = s ^ r * (u q ^ r * Real.exp (r * s * u q)) := by
              rw [Real.mul_rpow (mul_nonneg hs_pos.le (abs_nonneg _)) (Real.exp_pos _).le,
                Real.mul_rpow hs_pos.le (abs_nonneg _), ← Real.exp_mul, mul_assoc]
              congr 3; ring
      have hgr_int : Integrable (fun q ↦ g q ^ r) ν :=
        (hcs_int.const_mul (s ^ r)).mono' Measurable.of_discrete.aestronglyMeasurable
          (ae_of_all _ fun q ↦ by
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]; exact hgr_pt q)
      have hgr_rpow : (∫ q, g q ^ r ∂ν) ^ (1 / r) ≤
          s * (2 * r / jsqThetaPerp) * jsqKappaPerp := by
        have hsr0 : 0 ≤ s ^ r := by positivity
        have hint_le : ∫ q, g q ^ r ∂ν ≤ s ^ r * ((2 * r / jsqThetaPerp) ^ r * jsqKappaPerp) :=
          (integral_mono hgr_int (hcs_int.const_mul _) hgr_pt).trans
            ((integral_const_mul _ _).trans_le (mul_le_mul_of_nonneg_left hcs_prod hsr0))
        have hrp := Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) r)
          hint_le (one_div_nonneg.mpr hr_pos.le)
        have hκ_le : jsqKappaPerp ^ (1 / r) ≤ jsqKappaPerp := by
          have h1 : 1 ≤ jsqKappaPerp := by rw [jsqKappaPerp_def]; norm_num
          have hinv : 1 / r ≤ 1 := (div_le_one hr_pos).mpr hr1.le
          exact (Real.rpow_le_rpow_of_exponent_le h1 hinv).trans_eq (Real.rpow_one _)
        refine hrp.trans ?_
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) hκp_pos.le,
          ← Real.rpow_mul hs_pos.le, ← Real.rpow_mul (by positivity),
          mul_one_div_cancel hr_pos.ne', Real.rpow_one, Real.rpow_one, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left hκ_le (by positivity)
      obtain ⟨_, hholder⟩ := integral_mul_le_rpow_of_add_inv_eq_one ν
        (fun q ↦ by dsimp only [f]; split_ifs <;> norm_num) (fun _ ↦ abs_nonneg _)
        hp_pos hr_pos hpq hfp_int hgr_int
      have hfg_eq : (fun q : Fin n → ℕ ↦
          if q i₀ = 0 then |Real.exp (-θ * (n : ℝ) * ε * jsqPerp q i₀) - 1| else 0) =
          fun q ↦ f q * g q := funext fun q ↦ by dsimp only [f, g]; split_ifs <;> ring
      rw [hfg_eq]
      have hstep : (n : ℝ) * ∫ q, f q * g q ∂ν ≤
          (n : ℝ) * ((Real.exp 1 * ε) * (s * (2 * r / jsqThetaPerp) * jsqKappaPerp)) :=
        mul_le_mul_of_nonneg_left
          (hholder.trans
            (by rw [hfp_val]; exact mul_le_mul_of_nonneg_left hgr_rpow (by positivity)))
          hn.le
      refine hstep.trans ?_
      have hκ_sq : jsqKappaPerp ≤ jsqKappaPerp ^ 2 := by rw [jsqKappaPerp_def]; norm_num
      have hm := mul_le_mul_of_nonneg_left hκ_sq
        (by positivity : 0 ≤ (2 * Real.exp 1 / jsqThetaPerp) * |θ| * (n : ℝ) ^ 2 * ε ^ 2 * r)
      dsimp only [s] at hstep ⊢
      linarith [show (n : ℝ) * ((Real.exp 1 * ε) *
          ((|θ| * (n : ℝ) * ε) * (2 * r / jsqThetaPerp) * jsqKappaPerp)) =
          jsqKappaPerp * ((2 * Real.exp 1 / jsqThetaPerp) * |θ| * (n : ℝ) ^ 2 * ε ^ 2 * r) by ring,
        show jsqKappaPerp ^ 2 * ((2 * Real.exp 1 / jsqThetaPerp) *
            |θ| * (n : ℝ) ^ 2 * ε ^ 2 * r) =
          (2 * Real.exp 1 * jsqKappaPerp ^ 2 / jsqThetaPerp) *
            |θ| * (n : ℝ) ^ 2 * ε ^ 2 * r by ring]

/-- Quantitative deviation bound on `|𝔼_{π_n}[jsqBeta mu ε θ] - n * mu * ε|` from exponential
State-Space Collapse. -/
theorem jsq_abs_integral_jsqBeta_sub_le {n : ℕ} [NeZero n] {lam mu ε θ : ℝ}
    (hmu : 0 < mu) (hε : ε ∈ Set.Ioc 0 (1 / 2)) (hlam : lam = (n : ℝ) * mu * (1 - ε))
    (hθ : θ < heavyTrafficRate ε)
    (hθ_perp : 2 * |θ| * (n : ℝ) * ε * Real.log (1 / ε) < jsqThetaPerp) :
    |(∫ q, jsqBeta mu ε θ q ∂(jsqStationaryMeasure n lam mu)) - (n : ℝ) * mu * ε| ≤
      mu * ((2 * Real.exp 1 * jsqKappaPerp ^ 2 / jsqThetaPerp) *
        |θ| * (n : ℝ) ^ 2 * ε ^ 2 * Real.log (1 / ε)) := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hε_oo : ε ∈ Set.Ioo 0 1 := ⟨hε.1, by linarith [hε.2]⟩
  have hge2 : (2 : ℝ) ≤ 1 / ε := (le_div_iff₀ hε.1).mpr (by linarith [hε.2])
  have hlog : 1 < 2 * Real.log (1 / ε) := by
    linarith [five_eighths_lt_log_two.trans_le (Real.log_le_log two_pos hge2)]
  have hθ_perp_le : θ * (n : ℝ) * ε ≤ jsqThetaPerp := by
    have habs : θ * (n : ℝ) * ε ≤ |θ| * (n : ℝ) * ε :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self θ) hn.le) hε.1.le
    nlinarith [mul_nonneg (abs_nonneg θ) (mul_nonneg hn.le hε.1.le)]
  set ν := jsqStationaryMeasure n lam mu
  obtain ⟨_, hB_int, -⟩ := jsq_mgf_steady_state hmu hε_oo (fun _ ↦ hε.2) hlam hθ hθ_perp_le
  let b0 (q : Fin n → ℕ) : ℝ := mu * ∑ i : Fin n, if q i = 0 then (1 : ℝ) else 0
  have hb0_int : Integrable b0 ν :=
    (integrable_finsetSum Finset.univ fun _ _ ↦
      Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
        (ae_of_all _ fun _ ↦ by split_ifs <;> norm_num)).const_mul mu
  have hb0_val : ∫ q, b0 q ∂ν = (n : ℝ) * mu * ε := by
    dsimp only [b0]
    rw [integral_const_mul, integral_finsetSum Finset.univ (fun _ _ ↦
      Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
        (ae_of_all _ fun _ ↦ by split_ifs <;> norm_num))]
    have hind (i : Fin n) : ∫ q, (if q i = 0 then (1 : ℝ) else 0) ∂ν = ε := by
      have h1 : (fun q : Fin n → ℕ ↦ if q i = 0 then (1 : ℝ) else 0) =
          {q : Fin n → ℕ | q i = 0}.indicator 1 := funext fun q ↦ by simp [Set.indicator]
      rw [h1, integral_indicator_one MeasurableSet.of_discrete,
        jsq_prob_idle_coord_eq hmu hε_oo hlam i]
    simp_rw [hind, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hind_int (i : Fin n) : Integrable (fun q : Fin n → ℕ ↦
      if q i = 0 then |Real.exp (θ * ε * (jsqTotal q : ℝ)) - 1| else 0) ν := by
    by_cases hθz : θ = 0
    · subst hθz; simp
    · have habs_lt : |θ| * (n : ℝ) * ε < jsqThetaPerp := by
        nlinarith [mul_pos (abs_pos.mpr hθz) (mul_pos hn hε.1)]
      exact ((jsq_ssc_abs_perp_mgf_le hmu hε hlam
        ⟨mul_pos (mul_pos (abs_pos.mpr hθz) hn) hε.1, habs_lt.le⟩ i).1.add
        (integrable_const 1)).mono' Measurable.of_discrete.aestronglyMeasurable
        (ae_of_all _ fun q ↦ by
          simp only [Pi.add_apply]
          rw [Real.norm_of_nonneg (by split_ifs <;> positivity)]
          split_ifs with hqi
          · rw [jsqTotal_eq_mul_sub_jsqPerp q i, hqi, Nat.cast_zero, zero_sub]
            have hexp_le : Real.exp (θ * ε * ((n : ℝ) * -jsqPerp q i)) ≤
                Real.exp (|θ| * (n : ℝ) * ε * |jsqPerp q i|) :=
              Real.exp_le_exp.mpr ((le_abs_self _).trans_eq (by
                rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hε.1, abs_of_pos hn]; ring))
            rcases le_total 1 (Real.exp (θ * ε * ((n : ℝ) * -jsqPerp q i))) with h1 | h1
            · rw [abs_of_nonneg (by linarith)]; linarith
            · rw [abs_of_nonpos (by linarith)]
              linarith [Real.exp_pos (θ * ε * ((n : ℝ) * -jsqPerp q i)),
                Real.exp_pos (|θ| * (n : ℝ) * ε * |jsqPerp q i|)]
          · positivity)
  rw [← hb0_val, ← integral_sub hB_int hb0_int]
  calc |∫ q, (jsqBeta mu ε θ q - b0 q) ∂ν|
      ≤ ∫ q, |jsqBeta mu ε θ q - b0 q| ∂ν := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun q ↦ jsqBeta mu ε θ q - b0 q)
    _ ≤ ∫ q, (mu * ∑ i : Fin n, if q i = 0 then
          |Real.exp (θ * ε * (jsqTotal q : ℝ)) - 1| else 0) ∂ν :=
        integral_mono (hB_int.sub hb0_int).norm
          ((integrable_finsetSum Finset.univ fun i _ ↦ hind_int i).const_mul mu) fun q ↦ by
            dsimp only [b0]; rw [jsqBeta_def]
            have hid : mu * (∑ i : Fin n, if q i = 0 then (1 : ℝ) else 0) *
                Real.exp (θ * ε * (jsqTotal q : ℝ)) -
                mu * (∑ i : Fin n, if q i = 0 then (1 : ℝ) else 0) =
                mu * ∑ i : Fin n, if q i = 0 then
                  Real.exp (θ * ε * (jsqTotal q : ℝ)) - 1 else 0 := by
              calc mu * (∑ i : Fin n, if q i = 0 then (1 : ℝ) else 0) *
                    Real.exp (θ * ε * (jsqTotal q : ℝ)) -
                    mu * (∑ i : Fin n, if q i = 0 then (1 : ℝ) else 0)
                  = mu * ((∑ i : Fin n, if q i = 0 then (1 : ℝ) else 0) *
                      (Real.exp (θ * ε * (jsqTotal q : ℝ)) - 1)) := by ring
                _ = mu * ∑ i : Fin n, if q i = 0 then
                      Real.exp (θ * ε * (jsqTotal q : ℝ)) - 1 else 0 := by
                    rw [Finset.sum_mul]
                    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
                    split_ifs <;> ring
            rw [hid, abs_mul, abs_of_pos hmu]
            exact mul_le_mul_of_nonneg_left
              ((Finset.abs_sum_le_sum_abs _ _).trans_eq
                (Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp)) hmu.le
    _ = mu * ∑ i : Fin n, ∫ q, (if q i = 0 then
          |Real.exp (θ * ε * (jsqTotal q : ℝ)) - 1| else 0) ∂ν := by
        rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hind_int i]
    _ ≤ mu * ((2 * Real.exp 1 * jsqKappaPerp ^ 2 / jsqThetaPerp) *
          |θ| * (n : ℝ) ^ 2 * ε ^ 2 * Real.log (1 / ε)) :=
        mul_le_mul_of_nonneg_left (jsq_sum_idle_abs_exp_sub_one_le hmu hε hlam hθ_perp) hmu.le

/-! ### 3. Theorem 1: Super-Slowdown (`α > 1`) MGF and Vector Weak Convergence -/

private lemma tendsto_log_div_rpow_atTop {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun x : ℝ ↦ Real.log x / x ^ δ) atTop (𝓝 0) := by
  have hhalf : 0 < δ / 2 := half_pos hδ
  have hlim : Tendsto (fun x : ℝ ↦ (2 / δ) * x ^ (-(δ / 2))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hhalf).const_mul (2 / δ)
  refine squeeze_zero' (eventually_ge_atTop (1 : ℝ) |>.mono fun x hx ↦
    div_nonneg (Real.log_nonneg hx) (Real.rpow_nonneg (zero_le_one.trans hx) δ))
    (eventually_ge_atTop (1 : ℝ) |>.mono fun x hx ↦ ?_) hlim
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hlog : (δ / 2) * Real.log x ≤ x ^ (δ / 2) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 (δ / 2))
    rw [Real.log_rpow hx0] at h1
    linarith [Real.rpow_pos_of_pos hx0 (δ / 2)]
  have hle : Real.log x ≤ (2 / δ) * x ^ (δ / 2) := by
    have hm := mul_le_mul_of_nonneg_left hlog (div_nonneg zero_le_two hδ.le)
    have hc : (2 / δ) * (δ / 2) = 1 := by field_simp [hδ.ne']
    rwa [← mul_assoc, hc, one_mul] at hm
  calc Real.log x / x ^ δ
      ≤ ((2 / δ) * x ^ (δ / 2)) / x ^ δ :=
        div_le_div_of_nonneg_right hle (Real.rpow_nonneg hx0.le δ)
    _ = (2 / δ) * x ^ (-(δ / 2)) := by
        rw [mul_div_assoc, ← Real.rpow_sub hx0]; congr 2; ring

private lemma super_slowdown_eps_mem_Ioc {α : ℝ} (hα : 1 < α) {n : ℕ} (hn2 : 2 ≤ n) :
    (n : ℝ) ^ (-α) ∈ Set.Ioc 0 (1 / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  refine ⟨Real.rpow_pos_of_pos hn_pos _, ?_⟩
  rw [Real.rpow_neg hn_pos.le, one_div]
  refine inv_anti₀ two_pos ?_
  calc (2 : ℝ) ≤ (n : ℝ) := hn_ge2
    _ = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ (n : ℝ) ^ α := Real.rpow_le_rpow_of_exponent_le (by linarith) hα.le

private lemma tendsto_mul_rpow_neg_mul_log {α : ℝ} (hα : 1 < α) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (n : ℝ) ^ (-α) * Real.log (1 / (n : ℝ) ^ (-α)))
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ ↦ α * (Real.log (n : ℝ) / (n : ℝ) ^ (α - 1))) atTop (𝓝 0) := by
    simpa using ((tendsto_log_div_rpow_atTop (sub_pos.mpr hα)).comp
      tendsto_natCast_atTop_atTop).const_mul α
  refine hlim.congr' (eventually_ge_atTop 1 |>.mono fun n hn1 ↦ ?_)
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hlog : Real.log (1 / (n : ℝ) ^ (-α)) = α * Real.log (n : ℝ) := by
    rw [one_div, Real.log_inv, Real.log_rpow hn]; ring
  have hrp : (n : ℝ) * (n : ℝ) ^ (-α) = 1 / (n : ℝ) ^ (α - 1) := by
    rw [one_div, ← Real.rpow_neg hn.le, show -(α - 1) = 1 + (-α) by ring, Real.rpow_add hn,
      Real.rpow_one]
  dsimp only [Function.comp_apply]
  rw [hlog, hrp]; ring

/-- **Super-slowdown total-queue MGF convergence**: in the many-server heavy-traffic super-slowdown
regime `lam_n = n * mu * (1 - n ^ (-α))` with `0 < mu` and `1 < α`, for every `θ < 1`,
`𝔼_{π_n}[exp(θ * n ^ (-α) * jsqTotal q)] → 1 / (1 - θ)` as `n → ∞`. -/
theorem jsq_total_mgf_tendsto {mu α θ : ℝ} (hmu : 0 < mu) (hα : 1 < α) (hθ : θ < 1) :
    Tendsto (fun n : ℕ ↦ ∫ q, Real.exp (θ * (n : ℝ) ^ (-α) * (jsqTotal q : ℝ))
      ∂(jsqStationaryMeasure n ((n : ℝ) * mu * (1 - (n : ℝ) ^ (-α))) mu))
      atTop (𝓝 (1 / (1 - θ))) := by
  let ε (n : ℕ) : ℝ := (n : ℝ) ^ (-α)
  let lam (n : ℕ) : ℝ := (n : ℝ) * mu * (1 - ε n)
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (zero_lt_one.trans hα)).comp tendsto_natCast_atTop_atTop
  have herr_lim := tendsto_mul_rpow_neg_mul_log hα
  let num (n : ℕ) : ℝ :=
    (∫ q, jsqBeta mu (ε n) θ q ∂(jsqStationaryMeasure n (lam n) mu)) /
      ((n : ℝ) * mu * ε n)
  have hnum_lim : Tendsto num atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    let C : ℝ := (2 * Real.exp 1 * jsqKappaPerp ^ 2 / jsqThetaPerp) * |θ|
    have hC_lim : Tendsto (fun n : ℕ ↦ C * ((n : ℝ) * ε n * Real.log (1 / ε n)))
        atTop (𝓝 0) := by simpa using herr_lim.const_mul C
    have hev : ∀ᶠ n : ℕ in atTop,
        2 ≤ n ∧ 2 * |θ| * (n : ℝ) * ε n * Real.log (1 / ε n) < jsqThetaPerp := by
      filter_upwards [eventually_ge_atTop 2,
        ((herr_lim.const_mul (2 * |θ|)).eventually
          (gt_mem_nhds (by simpa using jsqThetaPerp_pos)))] with n hn2 hlt
      exact ⟨hn2, by linarith⟩
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (hev.mono fun n ⟨hn2, hperp⟩ ↦ ?_) hC_lim
    have : NeZero n := ⟨by omega⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hε_oc := super_slowdown_eps_mem_Ioc hα hn2
    have hε_oo : ε n ∈ Set.Ioo 0 1 := ⟨hε_oc.1, by linarith [hε_oc.2]⟩
    have hden_pos : 0 < (n : ℝ) * mu * ε n := mul_pos (mul_pos hn_pos hmu) hε_oc.1
    have hdiff : num n - 1 =
        ((∫ q, jsqBeta mu (ε n) θ q ∂(jsqStationaryMeasure n (lam n) mu)) -
          (n : ℝ) * mu * ε n) / ((n : ℝ) * mu * ε n) := by
      dsimp only [num]; rw [sub_div, div_self hden_pos.ne']
    rw [Real.norm_eq_abs, hdiff, abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    have hb := jsq_abs_integral_jsqBeta_sub_le hmu hε_oc rfl
      (hθ.trans (one_lt_heavyTrafficRate hε_oo)) hperp
    dsimp only [C]
    linarith [show mu * ((2 * Real.exp 1 * jsqKappaPerp ^ 2 / jsqThetaPerp) *
        |θ| * (n : ℝ) ^ 2 * ε n ^ 2 * Real.log (1 / ε n)) =
        ((2 * Real.exp 1 * jsqKappaPerp ^ 2 / jsqThetaPerp) * |θ| *
          ((n : ℝ) * ε n * Real.log (1 / ε n))) * ((n : ℝ) * mu * ε n) by ring]
  let den (n : ℕ) : ℝ := jsqGamma n (lam n) mu (ε n) θ / ((n : ℝ) * mu * ε n)
  have hden_lim : Tendsto den atTop (𝓝 (1 - θ)) := by
    have hd : HasDerivAt (fun u : ℝ ↦ Real.exp (u * θ)) θ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const θ).exp
    have hslope : Tendsto (fun u : ℝ ↦ u⁻¹ * (Real.exp (u * θ) - 1)) (𝓝[≠] 0) (𝓝 θ) := by
      simpa [smul_eq_mul] using hd.tendsto_slope_zero
    have hε_nhds : Tendsto ε atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hε_lim, eventually_ge_atTop 1 |>.mono fun n hn1 ↦
        (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn1) _).ne'⟩
    have hexp_lim : Tendsto (fun n : ℕ ↦ Real.exp (ε n * θ)) atTop (𝓝 1) := by
      rw [← Real.exp_zero]
      exact (Real.continuous_exp.tendsto 0).comp (by simpa using hε_lim.mul_const θ)
    have hcomb : Tendsto (fun n : ℕ ↦ Real.exp (ε n * θ) -
        (ε n)⁻¹ * (Real.exp (ε n * θ) - 1)) atTop (𝓝 (1 - θ)) :=
      hexp_lim.sub (hslope.comp hε_nhds)
    refine hcomb.congr' (eventually_ge_atTop 1 |>.mono fun n hn1 ↦ ?_)
    have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hε0 : ε n ≠ 0 := (Real.rpow_pos_of_pos hn _).ne'
    dsimp only [den, lam, Function.comp_apply]
    rw [jsqGamma_def]; field_simp [hn.ne', hmu.ne', hε0]; ring
  have hquot : Tendsto (fun n ↦ num n / den n) atTop (𝓝 (1 / (1 - θ))) :=
    hnum_lim.div hden_lim (sub_ne_zero.mpr hθ.ne')
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop 2,
    ((herr_lim.const_mul (2 * |θ|)).eventually
      (gt_mem_nhds (by simpa using jsqThetaPerp_pos)))] with n hn2 hlt
  have : NeZero n := ⟨by omega⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hε_oc := super_slowdown_eps_mem_Ioc hα hn2
  have hε_oo : ε n ∈ Set.Ioo 0 1 := ⟨hε_oc.1, by linarith [hε_oc.2]⟩
  have hθ_lt_rate : θ < heavyTrafficRate (ε n) := hθ.trans (one_lt_heavyTrafficRate hε_oo)
  have hθ_perp_le : θ * (n : ℝ) * ε n ≤ jsqThetaPerp := by
    have hge2 : (2 : ℝ) ≤ 1 / ε n := (le_div_iff₀ hε_oc.1).mpr (by linarith [hε_oc.2])
    have hlog : 1 < 2 * Real.log (1 / ε n) := by
      linarith [five_eighths_lt_log_two.trans_le (Real.log_le_log two_pos hge2)]
    have habs : θ * (n : ℝ) * ε n ≤ |θ| * (n : ℝ) * ε n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self θ) hn_pos.le) hε_oc.1.le
    nlinarith [mul_nonneg (abs_nonneg θ) (mul_nonneg hn_pos.le hε_oc.1.le)]
  obtain ⟨_, _, heq⟩ := jsq_mgf_steady_state hmu hε_oo (fun _ ↦ hε_oc.2) (rfl : lam n = _)
    hθ_lt_rate hθ_perp_le
  have hden_pos : (n : ℝ) * mu * ε n ≠ 0 := (mul_pos (mul_pos hn_pos hmu) hε_oc.1).ne'
  have hγ_ne := (jsqGamma_pos (n := n) hmu hε_oo (rfl : lam n = _) hθ_lt_rate).ne'
  change num n / den n = ∫ q, Real.exp (θ * ε n * (jsqTotal q : ℝ))
    ∂(jsqStationaryMeasure n (lam n) mu)
  dsimp only [num, den]
  rw [heq]; field_simp [hden_pos, hγ_ne, hε_oo.1.ne']

/-- **Super-slowdown weak convergence of the scaled total queue length**: for `0 < mu` and `1 < α`,
as `n → ∞`, `n ^ (-α) * jsqTotal q` converges in distribution (`TendstoInDistribution`) to
`expMeasure 1`. -/
theorem jsq_total_tendstoInDistribution {mu α : ℝ} (hmu : 0 < mu) (hα : 1 < α) :
    have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
    TendstoInDistribution
      (fun (n : ℕ) (q : Fin n → ℕ) ↦ (n : ℝ) ^ (-α) * (jsqTotal q : ℝ)) atTop id
      (fun n : ℕ ↦ jsqStationaryMeasure n ((n : ℝ) * mu * (1 - (n : ℝ) ^ (-α))) mu)
      (expMeasure 1) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  refine tendstoInDistribution_of_tendsto_mgf (δ := 1 / 2)
    (fun _ ↦ Measurable.of_discrete.aemeasurable) aemeasurable_id (by norm_num)
    (fun t ht ↦ (TauCeti.Probability.integrable_exp_mul_expMeasure_iff zero_lt_one).mpr
      (by linarith [ht.2]))
    (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · have herr := (tendsto_mul_rpow_neg_mul_log hα).const_mul (2 * |t|)
    filter_upwards [eventually_ge_atTop 2,
      herr.eventually (gt_mem_nhds (by simpa using jsqThetaPerp_pos))] with n hn2 hlt
    have : NeZero n := ⟨by omega⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hε_oc := super_slowdown_eps_mem_Ioc hα hn2
    have hε_oo : (n : ℝ) ^ (-α) ∈ Set.Ioo 0 1 := ⟨hε_oc.1, by linarith [hε_oc.2]⟩
    have ht1 : t < 1 := by linarith [ht.2]
    have hperp : t * (n : ℝ) * (n : ℝ) ^ (-α) ≤ jsqThetaPerp := by
      have hge2 : (2 : ℝ) ≤ 1 / (n : ℝ) ^ (-α) :=
        (le_div_iff₀ hε_oc.1).mpr (by linarith [hε_oc.2])
      have hlog : 1 < 2 * Real.log (1 / (n : ℝ) ^ (-α)) := by
        linarith [five_eighths_lt_log_two.trans_le (Real.log_le_log two_pos hge2)]
      have habs : t * (n : ℝ) * (n : ℝ) ^ (-α) ≤ |t| * (n : ℝ) * (n : ℝ) ^ (-α) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self t) hn_pos.le)
          hε_oc.1.le
      nlinarith [mul_nonneg (abs_nonneg t) (mul_nonneg hn_pos.le hε_oc.1.le)]
    simpa only [mul_assoc] using (jsq_mgf_steady_state hmu hε_oo (fun _ ↦ hε_oc.2) rfl
      (ht1.trans (one_lt_heavyTrafficRate hε_oo)) hperp).1
  · have ht1 : t < 1 := by linarith [ht.2]
    rw [TauCeti.Probability.mgf_id_expMeasure zero_lt_one ht1]
    simpa only [mgf, mul_assoc, div_one] using jsq_total_mgf_tendsto hmu hα ht1

/-- **Sup-norm `L¹` State-Space Collapse in the super-slowdown regime**: for `0 < mu` and `1 < α`,
`𝔼_{π_{n+1}}[sup_i |(n+1)^(1-α) q_i - (n+1)^(-α) jsqTotal q|] → 0` as `n → ∞`. -/
theorem jsq_sup_perp_l1_tendsto_zero {mu α : ℝ} (hmu : 0 < mu) (hα : 1 < α) :
    Tendsto (fun n : ℕ ↦ ∫ q, (Finset.univ.sup' Finset.univ_nonempty fun i : Fin (n + 1) ↦
      |(((n + 1 : ℕ) : ℝ) ^ (1 - α) * (q i : ℝ) -
        ((n + 1 : ℕ) : ℝ) ^ (-α) * (jsqTotal q : ℝ))|)
      ∂(jsqStationaryMeasure (n + 1)
        (((n + 1 : ℕ) : ℝ) * mu * (1 - ((n + 1 : ℕ) : ℝ) ^ (-α))) mu)) atTop (𝓝 0) := by
  have hθp_pos : 0 < jsqThetaPerp := jsqThetaPerp_pos
  have hκp_pos : 0 < jsqKappaPerp := jsqKappaPerp_pos
  let U (m : ℕ) : ℝ :=
    ((m : ℝ) ^ (1 - α) / jsqThetaPerp) * Real.log (jsqKappaPerp * (m : ℝ))
  have hU_lim : Tendsto (fun n : ℕ ↦ U (n + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ ((m : ℝ) ^ (1 - α) / jsqThetaPerp) * Real.log jsqKappaPerp +
        (1 / jsqThetaPerp) * (Real.log (m : ℝ) / (m : ℝ) ^ (α - 1))) atTop (𝓝 0) := by
      have ha : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (1 - α)) atTop (𝓝 0) := by
        rw [show 1 - α = -(α - 1) by ring]
        exact (tendsto_rpow_neg_atTop (sub_pos.mpr hα)).comp tendsto_natCast_atTop_atTop
      have hb := (tendsto_log_div_rpow_atTop (sub_pos.mpr hα)).comp tendsto_natCast_atTop_atTop
      simpa using ((ha.div_const jsqThetaPerp).mul_const (Real.log jsqKappaPerp)).add
        (hb.const_mul (1 / jsqThetaPerp))
    refine (h1.comp (tendsto_add_atTop_nat 1)).congr' (Eventually.of_forall fun n ↦ ?_)
    have hm : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    dsimp only [U, Function.comp_apply]
    rw [Real.log_mul hκp_pos.ne' hm.ne', mul_add,
      show ((n + 1 : ℕ) : ℝ) ^ (1 - α) = 1 / ((n + 1 : ℕ) : ℝ) ^ (α - 1) by
        rw [one_div, ← Real.rpow_neg hm.le]; congr 1; ring]
    ring
  refine squeeze_zero'
    (Eventually.of_forall fun n ↦ integral_nonneg fun q ↦ by
      let fn (i : Fin (n + 1)) : ℝ :=
        |(((n + 1 : ℕ) : ℝ) ^ (1 - α) * (q i : ℝ) -
          ((n + 1 : ℕ) : ℝ) ^ (-α) * (jsqTotal q : ℝ))|
      exact (abs_nonneg _).trans (Finset.le_sup' fn (Finset.mem_univ 0)))
    (eventually_ge_atTop 1 |>.mono fun n hn1 ↦ ?_) hU_lim
  let m : ℕ := n + 1
  have hm2 : 2 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hε_oc := super_slowdown_eps_mem_Ioc hα hm2
  let ν := jsqStationaryMeasure m ((m : ℝ) * mu * (1 - (m : ℝ) ^ (-α))) mu
  have hcoord (q : Fin m → ℕ) (i : Fin m) :
      |(m : ℝ) ^ (1 - α) * (q i : ℝ) - (m : ℝ) ^ (-α) * (jsqTotal q : ℝ)| =
        (m : ℝ) ^ (1 - α) * |jsqPerp q i| := by
    have hrp : (m : ℝ) ^ (-α) = (m : ℝ) ^ (1 - α) / (m : ℝ) := by
      rw [show (-α : ℝ) = (1 - α) - 1 by ring, Real.rpow_sub hm_pos, Real.rpow_one]
    have hid : (m : ℝ) ^ (1 - α) * (q i : ℝ) - (m : ℝ) ^ (-α) * (jsqTotal q : ℝ) =
        (m : ℝ) ^ (1 - α) * jsqPerp q i := by
      rw [jsqPerp_def, jsqAvg_def, hrp]; ring
    rw [hid, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hm_pos _)]
  let fm (q : Fin m → ℕ) (i : Fin m) : ℝ :=
    |(m : ℝ) ^ (1 - α) * (q i : ℝ) - (m : ℝ) ^ (-α) * (jsqTotal q : ℝ)|
  let S (q : Fin m → ℕ) : ℝ := Finset.univ.sup' Finset.univ_nonempty (fm q)
  set C : ℝ := jsqKappaPerp * (m : ℝ)
  have hC_pos : 0 < C := mul_pos hκp_pos hm_pos
  have hS_pt (q : Fin m → ℕ) :
      S q ≤ ((m : ℝ) ^ (1 - α) / jsqThetaPerp) *
        (Real.log C + jsqWPerp jsqThetaPerp q / C - 1) := by
    have hW_pos : 0 < jsqWPerp jsqThetaPerp q := by
      rw [jsqWPerp_def, jsqVPerp_def]
      exact add_pos_of_pos_of_nonneg
        (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty)
        (jsqUPerp_nonneg _ q)
    have hlog_W : Real.log (jsqWPerp jsqThetaPerp q) ≤
        Real.log C + jsqWPerp jsqThetaPerp q / C - 1 := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hW_pos hC_pos)
      rw [Real.log_div hW_pos.ne' hC_pos.ne'] at h1; linarith
    refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    dsimp only [fm]
    rw [hcoord q i]
    have hexp_le_W : Real.exp (jsqThetaPerp * |jsqPerp q i|) ≤ jsqWPerp jsqThetaPerp q := by
      rw [jsqWPerp_def, jsqVPerp_def, jsqUPerp_def]
      rcases le_total 0 (jsqPerp q i) with hp | hp
      · rw [abs_of_nonneg hp]
        exact (Finset.single_le_sum (f := fun k ↦ Real.exp (jsqThetaPerp * jsqPerp q k))
          (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i)).trans
          (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le))
      · rw [abs_of_nonpos hp, mul_neg, ← neg_mul]
        exact (Finset.single_le_sum (f := fun k ↦ Real.exp (-jsqThetaPerp * jsqPerp q k))
          (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i)).trans
          (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le))
    have habs_le : |jsqPerp q i| ≤ (1 / jsqThetaPerp) * Real.log (jsqWPerp jsqThetaPerp q) := by
      have hl := Real.log_le_log (Real.exp_pos _) hexp_le_W
      rw [Real.log_exp] at hl
      rw [one_div, le_inv_mul_iff₀ hθp_pos]; linarith
    calc (m : ℝ) ^ (1 - α) * |jsqPerp q i|
        ≤ (m : ℝ) ^ (1 - α) * ((1 / jsqThetaPerp) * Real.log (jsqWPerp jsqThetaPerp q)) :=
          mul_le_mul_of_nonneg_left habs_le (Real.rpow_nonneg hm_pos.le _)
      _ = ((m : ℝ) ^ (1 - α) / jsqThetaPerp) * Real.log (jsqWPerp jsqThetaPerp q) := by ring
      _ ≤ ((m : ℝ) ^ (1 - α) / jsqThetaPerp) *
            (Real.log C + jsqWPerp jsqThetaPerp q / C - 1) :=
          mul_le_mul_of_nonneg_left hlog_W
            (div_nonneg (Real.rpow_nonneg hm_pos.le _) hθp_pos.le)
  have hθp_oc : jsqThetaPerp ∈ Set.Ioc 0 jsqThetaPerp := ⟨hθp_pos, le_rfl⟩
  have hW_int := integrable_jsqWPerp (n := m) hmu hε_oc rfl hθp_oc
  have hdom_int : Integrable (fun q ↦ ((m : ℝ) ^ (1 - α) / jsqThetaPerp) *
      (Real.log C + jsqWPerp jsqThetaPerp q / C - 1)) ν :=
    (((integrable_const (Real.log C)).add (hW_int.div_const C)).sub
      (integrable_const 1)).const_mul _
  have hS_int : Integrable S ν :=
    hdom_int.mono' Measurable.of_discrete.aestronglyMeasurable
      (ae_of_all _ fun q ↦ by
        rw [Real.norm_of_nonneg ((abs_nonneg _).trans (Finset.le_sup' (fm q) (Finset.mem_univ 0)))]
        exact hS_pt q)
  have hW_le : ∫ q, jsqWPerp jsqThetaPerp q ∂ν ≤ C := by
    have h := jsq_ssc_sum_exp_perp_le (n := m) hmu hε_oc rfl hθp_oc
    have heq : (fun q : Fin m → ℕ ↦
        (∑ i : Fin m, Real.exp (-jsqThetaPerp * jsqPerp q i)) +
          ∑ i : Fin m, Real.exp (jsqThetaPerp * jsqPerp q i)) =
        jsqWPerp jsqThetaPerp := funext fun q ↦ by
      rw [jsqWPerp_def, jsqVPerp_def, jsqUPerp_def, add_comm]
    rwa [heq] at h
  exact calc ∫ q, S q ∂ν
      ≤ ∫ q, ((m : ℝ) ^ (1 - α) / jsqThetaPerp) *
          (Real.log C + jsqWPerp jsqThetaPerp q / C - 1) ∂ν :=
        integral_mono hS_int hdom_int hS_pt
    _ = ((m : ℝ) ^ (1 - α) / jsqThetaPerp) *
          (Real.log C + (∫ q, jsqWPerp jsqThetaPerp q ∂ν) / C - 1) := by
        have : NeZero m := ⟨by omega⟩
        rw [integral_const_mul,
          integral_sub (f := fun q ↦ Real.log C + jsqWPerp jsqThetaPerp q / C)
            ((integrable_const _).add (hW_int.div_const C)) (integrable_const 1),
          integral_add (integrable_const _) (hW_int.div_const C), integral_div]
        simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]; rfl
    _ ≤ U m := by
        dsimp only [U]
        exact mul_le_mul_of_nonneg_left
          (by linarith [(div_le_one hC_pos).mpr hW_le]) (by positivity)

/-- **Joint vector weak convergence on `ℕ → ℝ` in the super-slowdown regime**: on the countable
product space `ℕ → ℝ` (equipped with the product topology and Borel σ-algebra), the zero-padded
scaled queue vector `(fun j ↦ if h : j < n then n^(1-α) q ⟨j, h⟩ else 0)` converges in distribution
(`TendstoInDistribution`) to the diagonal random vector `fun y _ ↦ y` under `expMeasure 1`. -/
theorem jsq_vec_seq_tendstoInDistribution {mu α : ℝ} (hmu : 0 < mu) (hα : 1 < α) :
    have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
    TendstoInDistribution
      (fun (n : ℕ) (q : Fin n → ℕ) (j : ℕ) ↦
        if h : j < n then (n : ℝ) ^ (1 - α) * (q ⟨j, h⟩ : ℝ) else 0)
      atTop (fun (y : ℝ) (_ : ℕ) ↦ y)
      (fun n : ℕ ↦ jsqStationaryMeasure n ((n : ℝ) * mu * (1 - (n : ℝ) ^ (-α))) mu)
      (expMeasure 1) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hθp_pos : 0 < jsqThetaPerp := jsqThetaPerp_pos
  let diag : ℝ → (ℕ → ℝ) := fun y _ ↦ y
  have hdiag_cont : Continuous diag := continuous_pi fun _ ↦ continuous_id
  have hX_dist : TendstoInDistribution
      (fun (n : ℕ) (q : Fin n → ℕ) (_ : ℕ) ↦ (n : ℝ) ^ (-α) * (jsqTotal q : ℝ))
      atTop (fun (y : ℝ) (_ : ℕ) ↦ y)
      (fun n : ℕ ↦ jsqStationaryMeasure n ((n : ℝ) * mu * (1 - (n : ℝ) ^ (-α))) mu)
      (expMeasure 1) :=
    (jsq_total_tendstoInDistribution hmu hα).continuous_comp hdiag_cont
  let : Dist (ℕ → ℝ) := PiCountable.dist
  let : PseudoEMetricSpace (ℕ → ℝ) := PiCountable.pseudoEMetricSpace
  let : PseudoMetricSpace (ℕ → ℝ) := PiCountable.pseudoMetricSpace
  refine MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge hX_dist
    (fun _ ↦ Measurable.of_discrete.aemeasurable) fun δ hδ ↦ ?_
  have hw_sum : Summable (fun j : ℕ ↦ (2⁻¹ : ℝ) ^ Encodable.encode j) := by
    simpa [one_div] using summable_geometric_two_encode (ι := ℕ)
  have htail_lim : Tendsto (fun N : ℕ ↦ (∑' j : ℕ, (2⁻¹ : ℝ) ^ Encodable.encode j) -
      ∑ j ∈ Finset.range N, (2⁻¹ : ℝ) ^ Encodable.encode j) atTop (𝓝 0) := by
    simpa [sub_self] using
      (tendsto_const_nhds (x := ∑' j : ℕ, (2⁻¹ : ℝ) ^ Encodable.encode j)).sub
        hw_sum.hasSum.tendsto_sum_nat
  obtain ⟨N, hN_lt⟩ := ((tendsto_order.mp htail_lim).2 (δ / 2) (half_pos hδ)).exists
  let τ : ℝ := δ / (2 * ((N : ℝ) + 1))
  have hτ_pos : 0 < τ := by positivity
  let S_int (n : ℕ) : ℝ :=
    if hn : 1 ≤ n then
      have : NeZero n := ⟨by omega⟩
      ∫ q, (Finset.univ.sup' (Finset.univ_nonempty (α := Fin n)) fun i : Fin n ↦
        |(n : ℝ) ^ (1 - α) * (q i : ℝ) - (n : ℝ) ^ (-α) * (jsqTotal q : ℝ)|)
        ∂(jsqStationaryMeasure n ((n : ℝ) * mu * (1 - (n : ℝ) ^ (-α))) mu)
    else 0
  have hS_lim : Tendsto S_int atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    exact (jsq_sup_perp_l1_tendsto_zero hmu hα).congr fun n ↦ by
      dsimp only [S_int]; rw [dite_eq_left (by omega)]
  have hmarkov_lim : Tendsto (fun n : ℕ ↦ τ⁻¹ * S_int n) atTop (𝓝 0) := by
    simpa using hS_lim.const_mul τ⁻¹
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (eventually_ge_atTop (max N 1) |>.mono fun n hn_max ↦ ?_) hmarkov_lim
  have hnN : N ≤ n := (le_max_left N 1).trans hn_max
  have hn1 : 1 ≤ n := (le_max_right N 1).trans hn_max
  have : NeZero n := ⟨by omega⟩
  set ν := jsqStationaryMeasure n ((n : ℝ) * mu * (1 - (n : ℝ) ^ (-α))) mu
  let fM (q : Fin n → ℕ) (i : Fin n) : ℝ :=
    |(n : ℝ) ^ (1 - α) * (q i : ℝ) - (n : ℝ) ^ (-α) * (jsqTotal q : ℝ)|
  let M (q : Fin n → ℕ) : ℝ := Finset.univ.sup' Finset.univ_nonempty (fM q)
  have hM_nonneg (q : Fin n → ℕ) : 0 ≤ M q :=
    (abs_nonneg _).trans (Finset.le_sup' (fM q) (Finset.mem_univ ⟨0, hn1⟩))
  let Yq (q : Fin n → ℕ) (j : ℕ) : ℝ :=
    if h : j < n then (n : ℝ) ^ (1 - α) * (q ⟨j, h⟩ : ℝ) else 0
  let Xq (q : Fin n → ℕ) (_ : ℕ) : ℝ := (n : ℝ) ^ (-α) * (jsqTotal q : ℝ)
  have hdist_le (q : Fin n → ℕ) : dist (Yq q) (Xq q) ≤ (N : ℝ) * M q + δ / 2 := by
    rw [PiCountable.dist_eq_tsum]
    have hu_sum := PiCountable.dist_summable (Yq q) (Xq q)
    rw [← hu_sum.sum_add_tsum_nat_add N]
    have hhead : ∑ j ∈ Finset.range N, min (2⁻¹ ^ Encodable.encode j)
        (dist (Yq q j) (Xq q j)) ≤ (N : ℝ) * M q := by
      calc ∑ j ∈ Finset.range N, min (2⁻¹ ^ Encodable.encode j) (dist (Yq q j) (Xq q j))
          ≤ ∑ _j ∈ Finset.range N, M q := Finset.sum_le_sum fun j hj ↦ by
            have hjn : j < n := (Finset.mem_range.mp hj).trans_le hnN
            refine (min_le_right _ _).trans ?_
            dsimp only [Yq, Xq]; rw [dite_eq_left hjn, Real.dist_eq]
            exact Finset.le_sup' (fM q) (Finset.mem_univ ⟨j, hjn⟩)
        _ = (N : ℝ) * M q := by simp
    have htail : (∑' k : ℕ, min (2⁻¹ ^ Encodable.encode (k + N))
        (dist (Yq q (k + N)) (Xq q (k + N)))) ≤ δ / 2 := by
      have hle_w : (∑' k : ℕ, min (2⁻¹ ^ Encodable.encode (k + N))
          (dist (Yq q (k + N)) (Xq q (k + N)))) ≤
          ∑' k : ℕ, (2⁻¹ : ℝ) ^ Encodable.encode (k + N) :=
        Summable.tsum_le_tsum (fun _ ↦ min_le_left _ _)
          (hu_sum.comp_injective (add_left_injective N))
          (hw_sum.comp_injective (add_left_injective N))
      have hw_split := hw_sum.sum_add_tsum_nat_add N
      linarith
    linarith
  have hsub : {q : Fin n → ℕ | δ ≤ dist (Yq q) (Xq q)} ⊆ {q : Fin n → ℕ | τ ≤ M q} :=
    fun q hq ↦ by
      simp only [Set.mem_ofPred_eq] at hq ⊢
      have hd := hq.trans (hdist_le q)
      dsimp only [τ]
      rw [div_le_iff₀ (by positivity)]
      linarith [hM_nonneg q]
  have hM_int : Integrable M ν := by
    by_cases hn2 : 2 ≤ n
    · have hε_oc := super_slowdown_eps_mem_Ioc hα hn2
      have hW_int := integrable_jsqWPerp (n := n) hmu hε_oc rfl ⟨hθp_pos, le_rfl⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hrp : (n : ℝ) ^ (-α) = (n : ℝ) ^ (1 - α) / (n : ℝ) := by
        rw [show (-α : ℝ) = (1 - α) - 1 by ring, Real.rpow_sub hn_pos, Real.rpow_one]
      refine (hW_int.const_mul ((n : ℝ) ^ (1 - α) / jsqThetaPerp)).mono'
        Measurable.of_discrete.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
      rw [Real.norm_of_nonneg (hM_nonneg q)]
      refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
      dsimp only [fM]
      have hid : (n : ℝ) ^ (1 - α) * (q i : ℝ) - (n : ℝ) ^ (-α) * (jsqTotal q : ℝ) =
          (n : ℝ) ^ (1 - α) * jsqPerp q i := by
        rw [jsqPerp_def, jsqAvg_def, hrp]; ring
      rw [hid, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hn_pos _)]
      have h1 : jsqThetaPerp * |jsqPerp q i| ≤ Real.exp (jsqThetaPerp * |jsqPerp q i|) := by
        linarith [Real.add_one_le_exp (jsqThetaPerp * |jsqPerp q i|)]
      have h2 : Real.exp (jsqThetaPerp * |jsqPerp q i|) ≤ jsqWPerp jsqThetaPerp q := by
        rw [jsqWPerp_def, jsqVPerp_def, jsqUPerp_def]
        rcases le_total 0 (jsqPerp q i) with hp | hp
        · rw [abs_of_nonneg hp]
          exact (Finset.single_le_sum (f := fun k ↦ Real.exp (jsqThetaPerp * jsqPerp q k))
            (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i)).trans
            (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le))
        · rw [abs_of_nonpos hp, mul_neg, ← neg_mul]
          exact (Finset.single_le_sum (f := fun k ↦ Real.exp (-jsqThetaPerp * jsqPerp q k))
            (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i)).trans
            (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le))
      have hm := mul_le_mul_of_nonneg_left (h1.trans h2)
        (div_nonneg (Real.rpow_nonneg hn_pos.le (1 - α)) hθp_pos.le)
      have hcancel : ((n : ℝ) ^ (1 - α) / jsqThetaPerp) * (jsqThetaPerp * |jsqPerp q i|) =
          (n : ℝ) ^ (1 - α) * |jsqPerp q i| := by
        have := hθp_pos.ne'; field_simp
      linarith
    · have hn_eq1 : n = 1 := by omega
      subst hn_eq1
      have hM0 : M = fun _ ↦ 0 := funext fun q ↦ by
        refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_) (hM_nonneg q)
        have hi0 : i = 0 := Subsingleton.elim i 0
        subst hi0
        simp [fM, jsqTotal_def]
      rw [hM0]; exact integrable_zero _ _ _
  have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hM_nonneg) hM_int τ
  have hprob_le : ν.real {q | τ ≤ M q} ≤ τ⁻¹ * S_int n := by
    dsimp only [S_int]; rw [dite_eq_left hn1]
    exact (le_inv_mul_iff₀ hτ_pos).mpr hmk
  exact (measureReal_mono hsub (measure_ne_top ν _)).trans hprob_le

/-- **Joint vector weak convergence on `Fin k → ℝ` in the super-slowdown regime**: for every fixed
finite dimension `k : ℕ`, the `k`-server projection
`(fun j : Fin k ↦ if h : j.1 < n then n^(1-α) q ⟨j.1, h⟩ else 0)` converges in distribution
(`TendstoInDistribution` on `Fin k → ℝ`) to `fun y _ ↦ y` under `expMeasure 1`. -/
theorem jsq_vec_fin_tendstoInDistribution {mu α : ℝ} (hmu : 0 < mu) (hα : 1 < α) (k : ℕ) :
    have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
    TendstoInDistribution
      (fun (n : ℕ) (q : Fin n → ℕ) (j : Fin k) ↦
        if h : j.1 < n then (n : ℝ) ^ (1 - α) * (q ⟨j.1, h⟩ : ℝ) else 0)
      atTop (fun (y : ℝ) (_ : Fin k) ↦ y)
      (fun n : ℕ ↦ jsqStationaryMeasure n ((n : ℝ) * mu * (1 - (n : ℝ) ^ (-α))) mu)
      (expMeasure 1) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  exact (jsq_vec_seq_tendstoInDistribution hmu hα).continuous_comp
    (continuous_pi fun j : Fin k ↦ continuous_apply j.1)

end Papers.arxiv_2306_10187

end

end
