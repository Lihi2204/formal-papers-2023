module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Céline Bonnet, Hélène Leman, "Site
   frequency spectrum of a rescued population under rare resistant mutations", arXiv:2303.04069,
   https://arxiv.org/abs/2303.04069. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04069.SFSAnalyticBase

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Large-Frequency and Sensitive-Origin Dominated-Convergence Limits for `P(N, i)` and `Q(N, i)`

Formalizes the Fubini integral-exchange formula, large-point limit for
`P(N, i_N)`, fixed-frequency `O(N^{1 - α})` bound for `Q(N, i)`, and large-family interval
limits for `P(N, i)` and `Q(N, i)` (`arXiv:2303.04069v2`, `2023-03-07`) under standard Lean
axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_04069

open Real MeasureTheory Filter Asymptotics Set Finset
open scoped Topology NNReal ENNReal

private lemma rpow_mul_rpow_neg {N : ℕ} (hN : 1 ≤ N) (c : ℝ) :
    (N : ℝ) ^ c * (N : ℝ) ^ (-c) = 1 := by
  rw [← Real.rpow_add (Nat.cast_pos.mpr hN), add_neg_cancel, Real.rpow_zero]

private lemma exp_neg_sub_le_one {lam1 a b : ℝ} (hlam1 : 0 ≤ lam1) (hab : a ≤ b) :
    Real.exp (-lam1 * (b - a)) ≤ 1 :=
  Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam1) (sub_nonneg.mpr hab))

/-! ### Fubini integral-exchange representation and large-point limit (`Eq. PNiN`) -/

/-- Exact Fubini integral-exchange formula for `resistantSingleTerm` (`\label{PNiN}`,
`main.tex:605`). -/
theorem resistantSingleTerm_eq_integral_exchange
    {b₀ d₀ b₁ d₁ ω γ α t : ℝ}
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁)
    (ht : 0 ≤ t) {N : ℕ} (hN : 1 ≤ N) {i : ℕ} (hi : 1 ≤ i) :
    resistantSingleTerm b₀ d₀ b₁ d₁ ω γ α t N i =
      (N : ℝ) ^ (1 + lambda1 b₁ d₁ * t - α) *
        ((lambda1 b₁ d₁) ^ 2 * delta0 b₀ d₀ *
          (1 - genParam b₀ d₀ (gammaSeq γ α N)) * γ * ω /
          (b₁ * (1 - gammaSeq γ α N) *
            (lambda1 b₁ d₁ + genParam b₀ d₀ (gammaSeq γ α N) * delta0 b₀ d₀))) *
        ∫ u in (0 : ℝ)..timeScale t N,
          ((1 - Real.exp
              (-(lambda1 b₁ d₁ + genParam b₀ d₀ (gammaSeq γ α N) * delta0 b₀ d₀) * u)) /
            (Real.exp (-lambda1 b₁ d₁ * u) -
              (d₁ / b₁) * Real.exp (-lambda1 b₁ d₁ * timeScale t N)) ^ 2 *
            ((1 - Real.exp (-lambda1 b₁ d₁ * (timeScale t N - u))) /
              (1 - (d₁ / b₁) * Real.exp (-lambda1 b₁ d₁ * (timeScale t N - u)))) ^ (i - 1)) *
            Real.exp (-2 * lambda1 b₁ d₁ * timeScale t N) := by
  have hb₁pos := lt_of_le_of_lt hd₁ hb₁; have hlam1 := lambda1_pos hb₁
  have hδ := delta0_pos hb₀ hd₀; have htN := timeScale_nonneg ht hN
  let xN := genParam b₀ d₀ (gammaSeq γ α N); have hxN := genParam_nonneg b₀ d₀ (gammaSeq γ α N)
  let c := lambda1 b₁ d₁ + xN * delta0 b₀ d₀; have hc : 0 < c := by positivity
  let tN := timeScale t N
  let ψ : ℝ → ℝ := fun u ↦
    (1 / (Real.exp (-lambda1 b₁ d₁ * u) - (d₁ / b₁) * Real.exp (-lambda1 b₁ d₁ * tN)) ^ 2 *
      ((1 - Real.exp (-lambda1 b₁ d₁ * (tN - u))) /
        (1 - (d₁ / b₁) * Real.exp (-lambda1 b₁ d₁ * (tN - u)))) ^ (i - 1)) *
      Real.exp (-2 * lambda1 b₁ d₁ * tN)
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 tN) :=
    ContinuousOn.mul (ContinuousOn.mul (ContinuousOn.div continuousOn_const
      (ContinuousOn.pow (by fun_prop) 2) fun _ hu ↦ pow_ne_zero 2
        (exp_neg_sub_den_pos_and_inv_le hd₁ hb₁ hu.2).1.ne') (ContinuousOn.pow (ContinuousOn.div
      (by fun_prop) (by fun_prop) fun _ (hu : _ ∈ Set.Icc 0 tN) ↦ (one_sub_db_mul_pos hd₁ hb₁
        (exp_neg_sub_le_one hlam1.le hu.2)).ne') _)) (Continuous.continuousOn (by fun_prop))
  have hinner : ∀ s ∈ Set.uIcc 0 tN,
      sfsPartialIntegral b₁ d₁ i (Real.exp (lambda1 b₁ d₁ * (tN - s))) =
        (lambda1 b₁ d₁) ^ 2 / b₁ * ∫ u in s..tN, ψ u := by
    intro s hs; rw [Set.uIcc_of_le htN] at hs
    rw [sfsPartialIntegral_exp hd₁ hb₁ hi (sub_nonneg.mpr hs.2)]; congr 1
    let H : ℝ → ℝ := fun v ↦ (1 / (Real.exp (lambda1 b₁ d₁ * v) - d₁ / b₁) ^ 2) *
      ((Real.exp (lambda1 b₁ d₁ * v) - 1) / (Real.exp (lambda1 b₁ d₁ * v) - d₁ / b₁)) ^ (i - 1)
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun u ↦ H (tN - u)) tN (a := 0) (b := tN - s)
    simp only [sub_zero, sub_sub_cancel] at hcomp; rw [hcomp]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_; rw [Set.uIcc_of_le hs.2] at hu
    have hD := (exp_neg_sub_den_pos_and_inv_le hd₁ hb₁ hu.2).1
    have hden3 : Real.exp (lambda1 b₁ d₁ * (tN - u)) - d₁ / b₁ ≠ 0 := by
      have := Real.one_le_exp (mul_nonneg hlam1.le (sub_nonneg.mpr hu.2))
      have : d₁ / b₁ < 1 := (div_lt_one hb₁pos).mpr hb₁; linarith
    have hratio : (Real.exp (lambda1 b₁ d₁ * (tN - u)) - 1) /
          (Real.exp (lambda1 b₁ d₁ * (tN - u)) - d₁ / b₁) =
        (1 - Real.exp (-lambda1 b₁ d₁ * (tN - u))) /
          (1 - (d₁ / b₁) * Real.exp (-lambda1 b₁ d₁ * (tN - u))) := by
      rw [show Real.exp (lambda1 b₁ d₁ * (tN - u)) =
        (Real.exp (-lambda1 b₁ d₁ * (tN - u)))⁻¹ by rw [← Real.exp_neg]; congr 1; ring] at hden3 ⊢
      field_simp [(Real.exp_pos _).ne']
    have hsq : 1 / (Real.exp (lambda1 b₁ d₁ * (tN - u)) - d₁ / b₁) ^ 2 =
        (1 / (Real.exp (-lambda1 b₁ d₁ * u) -
            (d₁ / b₁) * Real.exp (-lambda1 b₁ d₁ * tN)) ^ 2) *
          Real.exp (-2 * lambda1 b₁ d₁ * tN) := by
      have he1 : Real.exp (lambda1 b₁ d₁ * (tN - u)) =
          Real.exp (-lambda1 b₁ d₁ * u) / Real.exp (-lambda1 b₁ d₁ * tN) := by
        rw [← Real.exp_sub]; congr 1; ring
      rw [he1] at hden3 ⊢
      rw [show Real.exp (-2 * lambda1 b₁ d₁ * tN) = Real.exp (-lambda1 b₁ d₁ * tN) ^ 2 by
        rw [← Real.exp_nat_mul]; congr 1; ring]
      field_simp [hden3, hD.ne', (Real.exp_pos (-lambda1 b₁ d₁ * tN)).ne']
    dsimp only [H, ψ]; rw [hratio, hsq]; ring
  have hLHS_eq : ∫ s in (0 : ℝ)..tN,
        sfsPartialIntegral b₁ d₁ i (Real.exp (lambda1 b₁ d₁ * (tN - s))) * Real.exp (-c * s) =
      ((lambda1 b₁ d₁) ^ 2 / b₁) * ∫ s in (0 : ℝ)..tN, (∫ u in s..tN, ψ u) * Real.exp (-c * s) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s hs ↦ by rw [hinner s hs]; ring
  let μ := volume.restrict (Set.Ioc 0 tN)
  have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  rcases isCompact_Icc.exists_bound_of_continuousOn hψ_cont with ⟨M, hM⟩
  let K : ℝ → ℝ → ℝ := fun s u ↦ if s < u then ψ u * Real.exp (-c * s) else 0
  have hK_int : Integrable (Function.uncurry K) (μ.prod μ) := by
    refine Integrable.of_bound (Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      (by dsimp only [ψ]; fun_prop) measurable_const).aestronglyMeasurable (max M 0) ?_
    rw [MeasureTheory.Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    simp only [Function.uncurry, K]; split_ifs
    · have hexp1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) hp.1.1.le)
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (mul_le_mul (hM p.2 (Set.Ioc_subset_Icc_self hp.2)) hexp1 (Real.exp_pos _).le
        ((norm_nonneg _).trans (hM p.2 (Set.Ioc_subset_Icc_self hp.2)))).trans (by simp)
    · simp
  have hswap_lhs : ∫ s, (∫ u, K s u ∂μ) ∂μ =
      ∫ s in (0 : ℝ)..tN, (∫ u in s..tN, ψ u) * Real.exp (-c * s) := by
    rw [intervalIntegral.integral_of_le htN]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [show (fun u ↦ K s u) = (Set.Ioi s).indicator (fun u ↦ ψ u * Real.exp (-c * s)) from
        funext fun _ ↦ by simp [K, Set.indicator, Set.mem_Ioi],
      MeasureTheory.setIntegral_indicator measurableSet_Ioi,
      show Set.Ioc 0 tN ∩ Set.Ioi s = Set.Ioc s tN by
        ext u; exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hs.1.trans h.1, h.2⟩, h.1⟩⟩,
      ← intervalIntegral.integral_of_le hs.2, intervalIntegral.integral_mul_const]
  have hswap_rhs : ∫ u, (∫ s, K s u ∂μ) ∂μ =
      ∫ u in (0 : ℝ)..tN, ((1 - Real.exp (-c * u)) * ψ u) / c := by
    rw [intervalIntegral.integral_of_le htN]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    rw [show (fun s ↦ K s u) = (Set.Iio u).indicator (fun s ↦ ψ u * Real.exp (-c * s)) from
        funext fun _ ↦ by simp [K, Set.indicator, Set.mem_Iio],
      MeasureTheory.setIntegral_indicator measurableSet_Iio,
      show Set.Ioc 0 tN ∩ Set.Iio u = Set.Ioo 0 u by
        ext s; exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.le.trans hu.2⟩, h.2⟩⟩,
      MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le hu.1.le, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ ↦ -Real.exp (-c * s) / c)
        (f' := fun s : ℝ ↦ Real.exp (-c * s)) (fun s _ ↦ by
          simpa [mul_comm, hc.ne'] using (((hasDerivAt_id s).const_mul (-c)).exp.neg.div_const c))
        (Continuous.intervalIntegrable (by fun_prop) 0 u)]; simp; ring
  rw [resistantSingleTerm_apply]
  change (N : ℝ) ^ (1 + lambda1 b₁ d₁ * t - α) * (delta0 b₀ d₀ * (1 - xN) * γ * ω /
      (1 - gammaSeq γ α N)) * ∫ s in (0 : ℝ)..tN,
        sfsPartialIntegral b₁ d₁ i (Real.exp (lambda1 b₁ d₁ * (tN - s))) * Real.exp (-c * s) = _
  rw [hLHS_eq, ← hswap_lhs, MeasureTheory.integral_integral_swap hK_int, hswap_rhs,
    intervalIntegral.integral_div]
  have hc_ne : c ≠ 0 := hc.ne'; dsimp only [c, xN, tN] at hc_ne ⊢
  have hJ_eq : ∫ u in (0 : ℝ)..timeScale t N, (1 - Real.exp (-(lambda1 b₁ d₁ +
        genParam b₀ d₀ (gammaSeq γ α N) * delta0 b₀ d₀) * u)) * ψ u =
      ∫ u in (0 : ℝ)..timeScale t N, ((1 - Real.exp (-(lambda1 b₁ d₁ +
          genParam b₀ d₀ (gammaSeq γ α N) * delta0 b₀ d₀) * u)) / (Real.exp (-lambda1 b₁ d₁ * u) -
            (d₁ / b₁) * Real.exp (-lambda1 b₁ d₁ * timeScale t N)) ^ 2 *
        ((1 - Real.exp (-lambda1 b₁ d₁ * (timeScale t N - u))) /
          (1 - (d₁ / b₁) * Real.exp (-lambda1 b₁ d₁ * (timeScale t N - u)))) ^ (i - 1)) *
        Real.exp (-2 * lambda1 b₁ d₁ * timeScale t N) :=
    intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [ψ, tN]; ring
  rw [hJ_eq]
  have halg (a u₁ u₂ u₃ u₄ v w c' J : ℝ) :
      (a * (u₁ * u₂ * u₃ * u₄ / v)) * ((w / b₁) * (J / c')) =
        a * (w * u₁ * u₂ * u₃ * u₄ / (b₁ * v * c')) * J := by
    simp only [div_eq_mul_inv, mul_inv]; ring
  exact halg _ _ _ _ _ _ _ _ _

private lemma tendsto_resistantExchange_integral
    {b₀ d₀ b₁ d₁ γ α t r : ℝ} (k : ℕ)
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁)
    (hγ : 0 < γ) (hα : 0 < α) (ht : 0 < t) (hr : 0 < r) {m : ℕ → ℕ}
    (hm : Tendsto (fun N : ℕ ↦ (m N : ℝ) * (N : ℝ) ^ (-(lambda1 b₁ d₁ * t))) atTop (𝓝 r)) :
    Tendsto
      (fun N : ℕ ↦ ∫ u in (0 : ℝ)..timeScale t N,
        (1 - Real.exp (-(lambda1 b₁ d₁ + genParam b₀ d₀ (gammaSeq γ α N) * delta0 b₀ d₀) * u)) /
          (Real.exp (-lambda1 b₁ d₁ * u) -
            (d₁ / b₁) * Real.exp (-lambda1 b₁ d₁ * timeScale t N)) ^ k *
          ((1 - Real.exp (-lambda1 b₁ d₁ * (timeScale t N - u))) /
            (1 - (d₁ / b₁) * Real.exp (-lambda1 b₁ d₁ * (timeScale t N - u)))) ^ m N)
      atTop
      (𝓝 (∫ u in Set.Ioi (0 : ℝ),
        (1 - Real.exp (-(lambda1 b₁ d₁ + lambda0 b₀ d₀) * u)) *
          Real.exp ((k : ℝ) * lambda1 b₁ d₁ * u) *
          Real.exp (-r * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * u)))) := by
  have hb₁pos := lt_of_le_of_lt hd₁ hb₁
  have hlam1 := lambda1_pos hb₁; have hδ := delta0_pos hb₀ hd₀
  let f : ℕ → ℝ → ℝ := fun N u ↦
    (1 - Real.exp (-(lambda1 b₁ d₁ + genParam b₀ d₀ (gammaSeq γ α N) * delta0 b₀ d₀) * u)) /
      (Real.exp (-lambda1 b₁ d₁ * u) - (d₁ / b₁) * Real.exp (-lambda1 b₁ d₁ * timeScale t N)) ^ k *
      ((1 - Real.exp (-lambda1 b₁ d₁ * (timeScale t N - u))) /
        (1 - (d₁ / b₁) * Real.exp (-lambda1 b₁ d₁ * (timeScale t N - u)))) ^ m N
  let bound : ℝ → ℝ := fun u ↦ (b₁ / lambda1 b₁ d₁) ^ k *
    (Real.exp ((k : ℝ) * lambda1 b₁ d₁ * u) *
      Real.exp (-((r / 2) * (lambda1 b₁ d₁ / b₁)) * Real.exp (lambda1 b₁ d₁ * u)))
  have hf_cont : ∀ᶠ N in atTop, ContinuousOn (f N) (Set.Ioc 0 (timeScale t N)) :=
    eventually_ge_atTop 1 |>.mono fun N _ ↦
      (continuousOn_resistant_pow hd₁ hb₁ k (m N)).mono Set.Ioc_subset_Icc_self
  have hbound : ∀ᶠ N in atTop, ∀ u ∈ Set.Ioc 0 (timeScale t N), ‖f N u‖ ≤ bound u := by
    filter_upwards [eventually_ge_atTop 1, hm.eventually (le_mem_nhds (half_lt_self hr))]
      with N hN hmh u hu
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hxN := genParam_nonneg b₀ d₀ (gammaSeq γ α N)
    have hq := qN_bounds hd₁ hb₁ (Real.exp_pos _).le (exp_neg_sub_le_one hlam1.le hu.2)
    have h1_lt : Real.exp (-(lambda1 b₁ d₁ + genParam b₀ d₀ (gammaSeq γ α N) *
        delta0 b₀ d₀) * u) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hu.1, mul_nonneg hxN hδ.le])
    have hden := exp_neg_sub_den_pos_and_inv_le hd₁ hb₁ hu.2
    have hm_le : (r / 2) * (N : ℝ) ^ (lambda1 b₁ d₁ * t) ≤ (m N : ℝ) := by
      calc (r / 2) * (N : ℝ) ^ (lambda1 b₁ d₁ * t)
          ≤ ((m N : ℝ) * (N : ℝ) ^ (-(lambda1 b₁ d₁ * t))) * (N : ℝ) ^ (lambda1 b₁ d₁ * t) :=
            mul_le_mul_of_nonneg_right hmh (Real.rpow_pos_of_pos hNpos _).le
        _ = (m N : ℝ) := by rw [mul_assoc, mul_comm ((N : ℝ) ^ _), rpow_mul_rpow_neg hN, mul_one]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (div_nonneg (sub_nonneg.mpr h1_lt)
      (pow_nonneg hden.1.le k)) (pow_nonneg hq.1 _))]
    calc f N u ≤ (1 / (Real.exp (-lambda1 b₁ d₁ * u) -
            (d₁ / b₁) * Real.exp (-lambda1 b₁ d₁ * timeScale t N)) ^ k) *
            Real.exp (-((r / 2) * (lambda1 b₁ d₁ / b₁)) * Real.exp (lambda1 b₁ d₁ * u)) :=
          mul_le_mul (div_le_div_of_nonneg_right (sub_le_self 1 (Real.exp_pos _).le)
            (pow_nonneg hden.1.le k)) (qN_pow_le_exp_of_le hd₁ hb₁ hN hu.2 hm_le)
            (pow_nonneg hq.1 _) (div_nonneg zero_le_one (pow_nonneg hden.1.le k))
      _ ≤ bound u := by
          dsimp only [bound]
          simpa [mul_assoc] using mul_le_mul_of_nonneg_right (inv_den_pow_le hd₁ hb₁ hu.2 k)
            (Real.exp_pos _).le
  have hlim : ∀ u ∈ Set.Ioi (0 : ℝ), Tendsto (fun N ↦ f N u) atTop
      (𝓝 ((1 - Real.exp (-(lambda1 b₁ d₁ + lambda0 b₀ d₀) * u)) *
        Real.exp ((k : ℝ) * lambda1 b₁ d₁ * u) *
        Real.exp (-r * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * u)))) := fun u _ ↦ by
    have hq := ((tendsto_const_nhds (x := (1 : ℝ))).sub ((Real.continuous_exp.tendsto _).comp
      ((((tendsto_const_nhds (x := lambda1 b₁ d₁)).add
        (tendsto_genParam_mul_delta0 hb₀ hd₀ hα hγ)).neg).mul_const u))).div
      ((tendsto_exp_sub_den hb₁ ht u).pow k) (pow_ne_zero k (Real.exp_pos _).ne')
    rw [← Real.exp_nat_mul, show (1 - Real.exp (-(lambda1 b₁ d₁ + lambda0 b₀ d₀) * u)) /
          Real.exp (↑k * (-lambda1 b₁ d₁ * u)) =
        (1 - Real.exp (-(lambda1 b₁ d₁ + lambda0 b₀ d₀) * u)) *
          Real.exp ((k : ℝ) * lambda1 b₁ d₁ * u) by
      rw [div_eq_mul_inv, ← Real.exp_neg]; congr 2; ring] at hq
    exact hq.mul (tendsto_qN_pow u hd₁ hb₁ ht hm)
  exact tendsto_intervalIntegral_timeScale_of_dom ht hf_cont
    ((integrableOn_exp_mul_exp_neg_mul_exp (m := (k : ℝ)) (Nat.cast_nonneg k) hlam1
      (mul_pos (half_pos hr) (div_pos hlam1 hb₁pos))).const_mul _)
    hbound (fun _ _ ↦ by positivity) hlim

/-- Large-frequency point limit (`\label{eq:limtoshow}`, `main.tex:596`):
for `0 < t`, `0 < x`, and `i_N = ⌈x N^{λ₁ t}⌉ + 1`,
`P(N, i_N) / N^{1 - λ₁ t - α} → b₀ γ ω λ₁ K_pos'(x)`. -/
theorem tendsto_resistantSingleTerm_largePoint
    {b₀ d₀ b₁ d₁ ω γ α t x : ℝ}
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁)
    (hω : 0 < ω) (hγ : 0 < γ) (hα : 0 < α) (ht : 0 < t) (hx : 0 < x) :
    Tendsto
      (fun N : ℕ ↦
        resistantSingleTerm b₀ d₀ b₁ d₁ ω γ α t N
            (Nat.ceil (x * (N : ℝ) ^ (lambda1 b₁ d₁ * t)) + 1) /
          (N : ℝ) ^ (1 - lambda1 b₁ d₁ * t - α))
      atTop
      (𝓝 (b₀ * γ * ω * lambda1 b₁ d₁ * resistantLargeKernelDeriv b₀ d₀ b₁ d₁ x)) := by
  have hb₁pos := lt_of_le_of_lt hd₁ hb₁
  have hlam0 := lambda0_pos hd₀; have hlam1 := lambda1_pos hb₁
  have hint_lim := tendsto_resistantExchange_integral 2 hb₀ hd₀ hd₁ hb₁ hγ hα ht hx
    (m := fun N ↦ Nat.ceil (x * (N : ℝ) ^ (lambda1 b₁ d₁ * t)))
    (tendsto_ceil_mul_rpow_neg (mul_pos hlam1 ht) hx)
  simp only [Nat.cast_ofNat] at hint_lim
  have hpref : Tendsto (fun N : ℕ ↦ (lambda1 b₁ d₁) ^ 2 * delta0 b₀ d₀ *
        (1 - genParam b₀ d₀ (gammaSeq γ α N)) * γ * ω / (b₁ * (1 - gammaSeq γ α N) *
          (lambda1 b₁ d₁ + genParam b₀ d₀ (gammaSeq γ α N) * delta0 b₀ d₀)))
      atTop (𝓝 ((lambda1 b₁ d₁) ^ 2 * (2 * b₀) * γ * ω /
        (b₁ * (lambda1 b₁ d₁ + lambda0 b₀ d₀)))) := by
    have h := (tendsto_resistant_prefactor ω hb₀ hd₀ hb₁ hγ hα).const_mul ((lambda1 b₁ d₁) ^ 2 / b₁)
    simp only [div_mul_div_comm] at h
    rw [show (lambda1 b₁ d₁) ^ 2 * (2 * b₀ * γ * ω) / (b₁ * (lambda1 b₁ d₁ + lambda0 b₀ d₀)) =
      (lambda1 b₁ d₁) ^ 2 * (2 * b₀) * γ * ω / (b₁ * (lambda1 b₁ d₁ + lambda0 b₀ d₀)) by
      congr 1; ring] at h
    exact h.congr fun _ ↦ by congr 1 <;> ring
  have hprod := hpref.mul hint_lim
  rw [show ((lambda1 b₁ d₁) ^ 2 * (2 * b₀) * γ * ω / (b₁ * (lambda1 b₁ d₁ + lambda0 b₀ d₀))) *
      ∫ u in Set.Ioi (0 : ℝ), (1 - Real.exp (-(lambda1 b₁ d₁ + lambda0 b₀ d₀) * u)) *
        Real.exp (2 * lambda1 b₁ d₁ * u) *
        Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * u)) =
      b₀ * γ * ω * lambda1 b₁ d₁ * resistantLargeKernelDeriv b₀ d₀ b₁ d₁ x by
    rw [resistantLargeKernelDeriv_apply]; field_simp [hb₁pos.ne', (add_pos hlam0 hlam1).ne']; ring]
    at hprod
  refine hprod.congr' (eventually_ge_atTop 1 |>.mono fun N hN ↦ ?_)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN; dsimp only
  have hrpow_id : (N : ℝ) ^ (1 + lambda1 b₁ d₁ * t - α) * Real.exp (-2 * lambda1 b₁ d₁ *
      timeScale t N) / (N : ℝ) ^ (1 - lambda1 b₁ d₁ * t - α) = 1 := by
    rw [show -2 * lambda1 b₁ d₁ * timeScale t N = (-2 * lambda1 b₁ d₁) * timeScale t N by ring,
      exp_mul_timeScale (-2 * lambda1 b₁ d₁) t hN, ← Real.rpow_add hNpos,
      show (1 + lambda1 b₁ d₁ * t - α) + (-2 * lambda1 b₁ d₁ * t) =
        1 - lambda1 b₁ d₁ * t - α by ring, div_self (Real.rpow_pos_of_pos hNpos _).ne']
  have hring (p J : ℝ) : (N : ℝ) ^ (1 + lambda1 b₁ d₁ * t - α) * p *
      (J * Real.exp (-2 * lambda1 b₁ d₁ * timeScale t N)) / (N : ℝ) ^ (1 - lambda1 b₁ d₁ * t - α) =
      p * J * ((N : ℝ) ^ (1 + lambda1 b₁ d₁ * t - α) *
        Real.exp (-2 * lambda1 b₁ d₁ * timeScale t N) / (N : ℝ) ^ (1 - lambda1 b₁ d₁ * t - α)) := by
    ring
  rw [resistantSingleTerm_eq_integral_exchange hb₀ hd₀ hd₁ hb₁ ht.le hN (Nat.le_add_left 1 _),
    intervalIntegral.integral_mul_const, Nat.add_sub_cancel, hring, hrpow_id, mul_one]

/-! ### Large-family interval limit for `P(N, i)` (Eq. `eq:limtoshow3`) -/

/-- Summability of `resistantSingleTerm` over any large-family range
`(x₁ e^{λ₁ t_N}, x₂ e^{λ₁ t_N})` for `0 ≤ d₁ < b₁` and `0 ≤ t`. -/
theorem summable_resistantSingleTerm_of_range
    {b₀ d₀ b₁ d₁ ω γ α t : ℝ}
    (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) (ht : 0 ≤ t) (N : ℕ) (x₁ x₂ : ℝ≥0∞) : by
    classical
    exact Summable fun i : ℕ ↦
      if inLargeFamilyRange (lambda1 b₁ d₁) (timeScale t N) x₁ x₂ i then
        resistantSingleTerm b₀ d₀ b₁ d₁ ω γ α t N i else 0 := by
  classical
  by_cases hN0 : N = 0
  · subst hN0; simp [resistantSingleTerm_apply, timeScale_apply]
  · have hN := Nat.pos_of_ne_zero hN0
    have hb₁pos := lt_of_le_of_lt hd₁ hb₁; have hlam1 := lambda1_pos hb₁
    have htN := timeScale_nonneg ht hN
    let Emax := Real.exp (lambda1 b₁ d₁ * timeScale t N); let rmax := (Emax - 1) / (Emax - d₁ / b₁)
    have hdb : d₁ / b₁ < 1 := (div_lt_one hb₁pos).mpr hb₁
    have hEmax1 : 1 ≤ Emax := Real.one_le_exp (mul_nonneg hlam1.le htN)
    have hrmax_den : 0 < Emax - d₁ / b₁ := by linarith
    have hrmax_nn : 0 ≤ rmax := div_nonneg (sub_nonneg.mpr hEmax1) hrmax_den.le
    have hrmax_lt1 : rmax < 1 := (div_lt_one hrmax_den).mpr (by linarith)
    let c := -(lambda1 b₁ d₁ + genParam b₀ d₀ (gammaSeq γ α N) * delta0 b₀ d₀)
    let Mexp := max 1 (Real.exp (c * timeScale t N))
    let C := |((N : ℝ) ^ (1 + lambda1 b₁ d₁ * t - α) * (delta0 b₀ d₀ *
      (1 - genParam b₀ d₀ (gammaSeq γ α N)) * γ * ω / (1 - gammaSeq γ α N)))| *
      (timeScale t N * (b₁ / lambda1 b₁ d₁) * Mexp)
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hrmax_nn hrmax_lt1).mul_left C)
      fun i ↦ ?_
    split_ifs with hrange
    · have hi : 1 ≤ i := Nat.pos_of_ne_zero fun h0 ↦ by
        subst h0; simpa using ((inLargeFamilyRange_iff _ _ _ _ _).mp hrange).1
      have hint_bound : ‖∫ s in (0 : ℝ)..timeScale t N, sfsPartialIntegral b₁ d₁ i
            (Real.exp (lambda1 b₁ d₁ * (timeScale t N - s))) * Real.exp (c * s)‖ ≤
          timeScale t N * ((b₁ / lambda1 b₁ d₁) * Mexp * rmax ^ i) := by
        refine (intervalIntegral.norm_integral_le_of_norm_le_const
          (C := (b₁ / lambda1 b₁ d₁) * Mexp * rmax ^ i) fun s hs ↦ ?_).trans_eq
          (by rw [sub_zero, abs_of_nonneg htN, mul_comm])
        rw [Set.uIoc_of_le htN] at hs; have hs0 : 0 ≤ s := hs.1.le
        let E := Real.exp (lambda1 b₁ d₁ * (timeScale t N - s)); let r := (E - 1) / (E - d₁ / b₁)
        have hexp1 : 1 ≤ E := Real.one_le_exp (mul_nonneg hlam1.le (sub_nonneg.mpr hs.2))
        have hexp_le : E ≤ Emax :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_self _ hs0) hlam1.le)
        have hE_den : 0 < E - d₁ / b₁ := by linarith
        have hr_nn : 0 ≤ r := div_nonneg (sub_nonneg.mpr hexp1) hE_den.le
        have hr_le : r ≤ rmax := by
          dsimp only [r, rmax]; rw [div_le_div_iff₀ hE_den hrmax_den]
          linarith [mul_le_mul_of_nonneg_left hexp_le (sub_nonneg.mpr hdb.le)]
        have hpow_le : r ^ i / (i : ℝ) - r ^ (i + 1) / ((i : ℝ) + 1) ≤ rmax ^ i := by
          have hdiv := div_le_self (pow_nonneg hr_nn i) (by exact_mod_cast hi : (1 : ℝ) ≤ i)
          linarith [pow_le_pow_left₀ hr_nn hr_le i,
            show 0 ≤ r ^ (i + 1) / ((i : ℝ) + 1) by positivity]
        have hpart_le := (sfsPartialIntegral_le_telescoping hd₁ hb₁ hi hexp1).trans
          (mul_le_mul_of_nonneg_left hpow_le (div_nonneg hb₁pos.le hlam1.le))
        have hexp_s_le : Real.exp (c * s) ≤ Mexp := by
          by_cases hc0 : c ≤ 0
          · exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hc0 hs0)).trans
              (le_max_left _ _)
          · push Not at hc0
            exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hc0.le)).trans
              (le_max_right _ _)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
          (sfsPartialIntegral_bounds hd₁ hb₁ i hexp1).1 (Real.exp_pos _).le)]
        exact (mul_le_mul hpart_le hexp_s_le (Real.exp_pos _).le (by positivity)).trans_eq (by ring)
      rw [resistantSingleTerm_apply, norm_mul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left hint_bound (abs_nonneg _)).trans_eq (by simp only [C]; ring)
    · simp only [norm_zero]; exact mul_nonneg (by positivity) (pow_nonneg hrmax_nn i)

/-- Large-family interval limit for `P(N, i)` (`\label{eq:limtoshow3}`, `main.tex:637-647`):
for `0 < t` and `0 < x₁ < x₂` in `(0, ∞]`,
`(∑' i, 1_{x₁ < i e^{-λ₁ t_N} < x₂} P(N, i)) / N^{1 - α} → b₀ γ ω λ₁ (K(x₁) - K(x₂))`. -/
theorem tendsto_resistantSingleTerm_largeInterval
    {b₀ d₀ b₁ d₁ ω γ α t : ℝ}
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁)
    (hω : 0 < ω) (hγ : 0 < γ) (hα : 0 < α) (ht : 0 < t)
    {x₁ x₂ : ℝ≥0∞} (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂) : by
    classical
    exact Tendsto
      (fun N : ℕ ↦
        (∑' i : ℕ,
          if inLargeFamilyRange (lambda1 b₁ d₁) (timeScale t N) x₁ x₂ i then
            resistantSingleTerm b₀ d₀ b₁ d₁ ω γ α t N i else 0) /
          (N : ℝ) ^ (1 - α))
      atTop
      (𝓝 (b₀ * γ * ω * lambda1 b₁ d₁ *
        (resistantLargeKernelENN b₀ d₀ b₁ d₁ x₁ -
          resistantLargeKernelENN b₀ d₀ b₁ d₁ x₂))) := by
  classical
  have hb₁pos := lt_of_le_of_lt hd₁ hb₁
  have hlam0 := lambda0_pos hd₀; have hlam1 := lambda1_pos hb₁; have hδ := delta0_pos hb₀ hd₀
  let LG := (lambda0 b₀ d₀ + lambda1 b₁ d₁) / 2; have hLG : LG ≠ 0 := by positivity
  let cN : ℕ → ℝ := fun N ↦ lambda1 b₁ d₁ + genParam b₀ d₀ (gammaSeq γ α N) * delta0 b₀ d₀
  let D : ℕ → ℝ → ℝ := fun N u ↦
    Real.exp (-lambda1 b₁ d₁ * u) - (d₁ / b₁) * Real.exp (-lambda1 b₁ d₁ * timeScale t N)
  let qN : ℕ → ℝ → ℝ := fun N u ↦ (1 - Real.exp (-lambda1 b₁ d₁ * (timeScale t N - u))) /
    (1 - (d₁ / b₁) * Real.exp (-lambda1 b₁ d₁ * (timeScale t N - u)))
  let J : ℕ → ℕ → ℝ := fun N m ↦
    ∫ u in (0 : ℝ)..timeScale t N, (1 - Real.exp (-cN N * u)) / D N u * qN N u ^ m
  let CN : ℕ → ℝ := fun N ↦ (N : ℝ) ^ (1 + lambda1 b₁ d₁ * t - α) * ((lambda1 b₁ d₁) ^ 2 *
    delta0 b₀ d₀ * (1 - genParam b₀ d₀ (gammaSeq γ α N)) * γ * ω /
    (b₁ * (1 - gammaSeq γ α N) * cN N))
  let A : ℕ → ℝ → ℝ := fun N u ↦
    (1 - Real.exp (-cN N * u)) / D N u ^ 2 * Real.exp (-2 * lambda1 b₁ d₁ * timeScale t N)
  let pref : ℕ → ℝ := fun N ↦ lambda1 b₁ d₁ * delta0 b₀ d₀ *
    (1 - genParam b₀ d₀ (gammaSeq γ α N)) * γ * ω / ((1 - gammaSeq γ α N) * cN N)
  have hpref : Tendsto pref atTop (𝓝 (b₀ * γ * ω * lambda1 b₁ d₁ / LG)) := by
    have h := (tendsto_resistant_prefactor ω hb₀ hd₀ hb₁ hγ hα).const_mul (lambda1 b₁ d₁)
    rw [show lambda1 b₁ d₁ * (2 * b₀ * γ * ω / (lambda1 b₁ d₁ + lambda0 b₀ d₀)) =
      b₀ * γ * ω * lambda1 b₁ d₁ / LG by dsimp only [LG]; field_simp [hLG]; ring] at h
    exact h.congr fun _ ↦ by dsimp only [pref, cN]; ring
  have hJ_lim : ∀ {r : ℝ}, 0 < r → ∀ {m : ℕ → ℕ},
      Tendsto (fun N : ℕ ↦ (m N : ℝ) * (N : ℝ) ^ (-(lambda1 b₁ d₁ * t))) atTop (𝓝 r) →
      Tendsto (fun N : ℕ ↦ J N (m N)) atTop (𝓝 (LG * resistantLargeKernel b₀ d₀ b₁ d₁ r)) := by
    intro r hr m hm
    have h := tendsto_resistantExchange_integral 1 hb₀ hd₀ hd₁ hb₁ hγ hα ht hr hm
    simp only [Nat.cast_one, one_mul, pow_one] at h
    rwa [resistantLargeKernel_apply, ← mul_assoc, show LG * (2 / (lambda0 b₀ d₀ +
      lambda1 b₁ d₁)) = 1 by dsimp only [LG]; field_simp [(add_pos hlam0 hlam1).ne'], one_mul]
  have hpref_rpow : ∀ {N : ℕ}, 1 ≤ N → ∀ {I : ℝ},
      CN N * ((b₁ / lambda1 b₁ d₁) * Real.exp (-lambda1 b₁ d₁ * timeScale t N) * I) /
        (N : ℝ) ^ (1 - α) = pref N * I := fun {N} hN {I} ↦ by
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hc_ne : cN N ≠ 0 := by have := genParam_nonneg b₀ d₀ (gammaSeq γ α N); positivity
    rw [show -lambda1 b₁ d₁ * timeScale t N = (-lambda1 b₁ d₁) * timeScale t N by ring,
      exp_mul_timeScale (-lambda1 b₁ d₁) t hN]
    have hpow : (N : ℝ) ^ (1 + lambda1 b₁ d₁ * t - α) * (N : ℝ) ^ (-lambda1 b₁ d₁ * t) /
        (N : ℝ) ^ (1 - α) = 1 := by
      rw [← Real.rpow_add hNpos, show 1 + lambda1 b₁ d₁ * t - α + -lambda1 b₁ d₁ * t = 1 - α by
        ring, div_self (Real.rpow_pos_of_pos hNpos _).ne']
    by_cases h1g : 1 - gammaSeq γ α N = 0
    · dsimp only [CN, pref]; rw [h1g]; simp
    · rw [show CN N * ((b₁ / lambda1 b₁ d₁) * (N : ℝ) ^ (-lambda1 b₁ d₁ * t) * I) /
          (N : ℝ) ^ (1 - α) = ((N : ℝ) ^ (1 + lambda1 b₁ d₁ * t - α) * (N : ℝ) ^
            (-lambda1 b₁ d₁ * t) / (N : ℝ) ^ (1 - α)) * (pref N * I) by
          dsimp only [CN, pref]; field_simp [hb₁pos.ne', hlam1.ne', hc_ne, h1g], hpow, one_mul]
  have hterm_single : ∀ {N : ℕ}, 1 ≤ N → ∀ {i : ℕ}, 1 ≤ i →
      resistantSingleTerm b₀ d₀ b₁ d₁ ω γ α t N i =
        CN N * ∫ u in (0 : ℝ)..timeScale t N, A N u * qN N u ^ (i - 1) := fun {N} hN {i} hi ↦ by
    rw [resistantSingleTerm_eq_integral_exchange hb₀ hd₀ hd₁ hb₁ ht.le hN hi]
    congr 1; exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [A, D, qN, cN]; ring
  have hAq_cont : ∀ {N i : ℕ}, ContinuousOn (fun u ↦ A N u * qN N u ^ i)
      (Set.Icc 0 (timeScale t N)) := fun {N i} ↦
    ((continuousOn_resistant_pow hd₁ hb₁ 2 i).mul
      (continuousOn_const (c := Real.exp (-2 * lambda1 b₁ d₁ * timeScale t N)))).congr
        fun _ _ ↦ by dsimp only [Pi.mul_apply, A, D, qN]; ring
  have htop : ∀ {N : ℕ}, 2 ≤ N → ∀ m₁ : ℕ, (∑' i : ℕ, if m₁ + 1 ≤ i then
        resistantSingleTerm b₀ d₀ b₁ d₁ ω γ α t N i else 0) / (N : ℝ) ^ (1 - α) =
      pref N * J N m₁ := fun {N} hN2 m₁ ↦ by
    have hN : 1 ≤ N := by omega
    have htN := timeScale_nonneg ht.le hN
    rcases qmax_bounds hd₁ hb₁ htN with ⟨hqmax0, hqmax1⟩
    have htsum := tsum_ite_mul_intervalIntegral (B := (b₁ / lambda1 b₁ d₁) ^ 2)
      (T := resistantSingleTerm b₀ d₀ b₁ d₁ ω γ α t N)
      (K := fun i u ↦ A N u * qN N u ^ (i - 1)) htN (by positivity) hqmax0 hqmax1 m₁
      (fun {i} hi ↦ hterm_single hN (by omega)) (fun _ ↦ hAq_cont) fun {i} _ u hu ↦ by
        have hc0 : 0 < cN N := by have := genParam_nonneg b₀ d₀ (gammaSeq γ α N); positivity
        have h1e := sub_nonneg.mpr (Real.exp_le_one_iff.mpr
          (show -cN N * u ≤ 0 by nlinarith [hu.1]))
        have hD := (exp_neg_sub_den_pos_and_inv_le hd₁ hb₁ hu.2.le).1
        have hy := yN_bounds hlam1 hu.1.le hu.2.le
        have hq := qN_bounds hd₁ hb₁ (Real.exp_pos _).le hy.2
        have hq_le := qN_le_qmax hd₁ hb₁ hy.1 hy.2
        have hD_sq : 1 / D N u ^ 2 * Real.exp (-2 * lambda1 b₁ d₁ * timeScale t N) ≤
            (b₁ / lambda1 b₁ d₁) ^ 2 := by
          have h1 : 1 / D N u ^ 2 ≤
              (b₁ / lambda1 b₁ d₁) ^ 2 * Real.exp (2 * lambda1 b₁ d₁ * u) := by
            simpa only [Nat.cast_ofNat] using inv_den_pow_le hd₁ hb₁ hu.2.le 2
          have h2 : Real.exp (2 * lambda1 b₁ d₁ * u) *
              Real.exp (-2 * lambda1 b₁ d₁ * timeScale t N) ≤ 1 := by
            rw [← Real.exp_add, Real.exp_le_one_iff]; nlinarith [hu.2]
          calc 1 / D N u ^ 2 * Real.exp (-2 * lambda1 b₁ d₁ * timeScale t N)
              ≤ (b₁ / lambda1 b₁ d₁) ^ 2 * (Real.exp (2 * lambda1 b₁ d₁ * u) *
                  Real.exp (-2 * lambda1 b₁ d₁ * timeScale t N)) :=
                (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans_eq (mul_assoc _ _ _)
            _ ≤ (b₁ / lambda1 b₁ d₁) ^ 2 * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
            _ = _ := mul_one _
        have hA_nn : 0 ≤ A N u :=
          mul_nonneg (div_nonneg h1e (pow_nonneg hD.le 2)) (Real.exp_pos _).le
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hA_nn (pow_nonneg hq.1 _))]
        have hA_le : A N u ≤ (b₁ / lambda1 b₁ d₁) ^ 2 := by
          rw [show A N u = (1 - Real.exp (-cN N * u)) * (1 / D N u ^ 2 *
            Real.exp (-2 * lambda1 b₁ d₁ * timeScale t N)) by dsimp only [A]; ring]
          exact (mul_le_mul (sub_le_self 1 (Real.exp_pos _).le) hD_sq (by positivity)
            zero_le_one).trans_eq (one_mul _)
        exact mul_le_mul hA_le (pow_le_pow_left₀ hq.1 hq_le _) (pow_nonneg hq.1 _) (by positivity)
    have hcongr : ∫ u in Set.Ioo 0 (timeScale t N),
          (∑' i : ℕ, if m₁ + 1 ≤ i then A N u * qN N u ^ (i - 1) else 0) =
        ((b₁ / lambda1 b₁ d₁) * Real.exp (-lambda1 b₁ d₁ * timeScale t N)) * J N m₁ := by
      rw [setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_]
      · rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
          ← intervalIntegral.integral_of_le htN, ← intervalIntegral.integral_const_mul]
      · have hy := yN_bounds hlam1 hu.1.le hu.2.le
        have hq := qN_bounds hd₁ hb₁ (Real.exp_pos _).le hy.2
        have hq1 := qN_lt_one_of_pos hd₁ hb₁ (Real.exp_pos _) hy.2
        have hq_tsum : ∑' i : ℕ, (if m₁ + 1 ≤ i then A N u * qN N u ^ (i - 1) else 0) =
            A N u * (qN N u ^ m₁ / (1 - qN N u)) := by
          simp_rw [show ∀ i : ℕ, (if m₁ + 1 ≤ i then A N u * qN N u ^ (i - 1) else 0) =
              A N u * (if m₁ + 1 ≤ i then qN N u ^ (i - 1) else 0) from fun i ↦ by
              split_ifs <;> ring, tsum_mul_left]
          dsimp only [qN]; rw [(hasSum_pow_sub_one_tail hq.1 hq1 m₁).tsum_eq]
        rw [hq_tsum, show A N u * (qN N u ^ m₁ / (1 - qN N u)) = ((1 - Real.exp (-cN N * u)) /
            D N u ^ 2 * (qN N u ^ m₁ / (1 - qN N u))) * Real.exp (-2 * lambda1 b₁ d₁ *
            timeScale t N) by dsimp only [A]; ring]
        exact (resistantIntegrand_div_one_sub_qN hd₁ hb₁ hu.2.le).trans (by dsimp only [D, qN])
    rw [htsum, hcongr, hpref_rpow hN]
  have hIco : ∀ {N : ℕ}, 2 ≤ N → ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ →
      (∑ i ∈ Finset.Ico (m₁ + 1) (m₂ + 1), resistantSingleTerm b₀ d₀ b₁ d₁ ω γ α t N i) /
        (N : ℝ) ^ (1 - α) = pref N * (J N m₁ - J N m₂) := fun {N} hN2 {m₁ m₂} hm₁₂ ↦ by
    have hN : 1 ≤ N := by omega
    have htN := timeScale_nonneg ht.le hN
    have hinner : ∫ u in (0 : ℝ)..timeScale t N,
          ∑ i ∈ Finset.Ico (m₁ + 1) (m₂ + 1), A N u * qN N u ^ (i - 1) =
        ((b₁ / lambda1 b₁ d₁) * Real.exp (-lambda1 b₁ d₁ * timeScale t N)) *
          ∫ u in (0 : ℝ)..timeScale t N, ((1 - Real.exp (-cN N * u)) / D N u * qN N u ^ m₁ -
            (1 - Real.exp (-cN N * u)) / D N u * qN N u ^ m₂) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le htN] at hu
      have hy1 := exp_neg_sub_le_one hlam1.le hu.2
      have hq := qN_bounds hd₁ hb₁ (Real.exp_pos _).le hy1
      rw [← Finset.mul_sum, ← tsum_ite_Ico (fun i ↦ qN N u ^ (i - 1)), tsum_pow_sub_one_Ico hq.1
          (qN_lt_one_of_pos hd₁ hb₁ (Real.exp_pos _) hy1) hm₁₂,
        show A N u * ((qN N u ^ m₁ - qN N u ^ m₂) / (1 - qN N u)) = ((1 - Real.exp (-cN N * u)) /
            D N u ^ 2 * ((qN N u ^ m₁ - qN N u ^ m₂) / (1 - qN N u))) *
          Real.exp (-2 * lambda1 b₁ d₁ * timeScale t N) by dsimp only [A]; ring]
      exact (resistantIntegrand_div_one_sub_qN hd₁ hb₁ hu.2).trans (by dsimp only [D, qN]; ring)
    rw [Finset.sum_congr rfl (fun i hi ↦ hterm_single hN (by have := Finset.mem_Ico.mp hi; omega)),
      ← Finset.mul_sum, ← intervalIntegral.integral_finsetSum
        (fun i _ ↦ hAq_cont.intervalIntegrable_of_Icc htN), hinner, intervalIntegral.integral_sub
        (((continuousOn_resistant_pow hd₁ hb₁ 1 m₁).congr fun _ _ ↦ by
          dsimp only [D, qN]; rw [pow_one]).intervalIntegrable_of_Icc htN)
        (((continuousOn_resistant_pow hd₁ hb₁ 1 m₂).congr fun _ _ ↦ by
          dsimp only [D, qN]; rw [pow_one]).intervalIntegrable_of_Icc htN)]
    exact hpref_rpow hN
  exact tendsto_largeInterval_of_repr hb₁ ht hLG (resistantLargeKernelENN_top b₀ d₀ b₁ d₁)
    (resistantLargeKernelENN_coe b₀ d₀ b₁ d₁) hpref hJ_lim htop hIco hx₁ hx₁₂

/-! ### Fixed-frequency bound and large-family interval limit for `Q(N, i)` -/

/-- Fixed-frequency `O(N^{1 - α})` bound for `Q(N, i)` (`\label{ineq:QNi}`,
`main.tex:759-760`). -/
theorem isBigO_sensitiveSingleTerm_fixed
    {b₀ d₀ b₁ d₁ ω γ α t : ℝ}
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁)
    (hω : 0 < ω) (hγ : 0 < γ) (hα : 0 < α) (ht : 0 < t) {i : ℕ} (hi : 1 ≤ i) :
    (fun N : ℕ ↦ sensitiveSingleTerm b₀ d₀ b₁ d₁ ω γ α t N i) =O[atTop]
      fun N : ℕ ↦ (N : ℝ) ^ (1 - α) := by
  have hlam0 := lambda0_pos hd₀; have hlam1 := lambda1_pos hb₁; have hδ := delta0_pos hb₀ hd₀
  let I₀ : ℝ := ∫ s in Set.Ioi (0 : ℝ), (1 + delta0 b₀ d₀ * s) * Real.exp (-lambda0 b₀ d₀ * s)
  have hI₀_int := integrableOn_one_add_mul_exp_neg hδ.le hlam0
  refine Asymptotics.IsBigO.of_bound (γ * delta0 b₀ d₀ * ω * I₀) ?_
  filter_upwards [eventually_ge_atTop 1, eventually_gammaSeq_mem_Ioo hα hγ,
    (tendsto_gammaSeq_zero γ hα).eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with
    N hN hγN hγhalf
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hxN := genParam_bounds hb₀ hd₀ hγN; have htN := timeScale_nonneg ht.le hN
  rw [Real.norm_of_nonneg (sensitiveSingleTerm_nonneg hb₀ hd₀ hd₁ hb₁ hω.le hγ.le ht.le
      hγN.2.le i), Real.norm_of_nonneg (Real.rpow_pos_of_pos hNpos _).le,
    sensitiveSingleTerm_apply]
  have hint_le : ∫ s in (0 : ℝ)..timeScale t N,
        bdTransitionKernel b₁ d₁ i (Real.exp (-lambda1 b₁ d₁ * (timeScale t N - s))) *
          (1 + s * delta0 b₀ d₀ * (1 - genParam b₀ d₀ (gammaSeq γ α N))) *
          Real.exp (-s * delta0 b₀ d₀ * genParam b₀ d₀ (gammaSeq γ α N)) ≤ I₀ := by
    rw [intervalIntegral.integral_of_le htN]
    refine (MeasureTheory.setIntegral_mono_on ?_ (hI₀_int.mono_set Set.Ioc_subset_Ioi_self)
      measurableSet_Ioc fun s hs ↦ ?_).trans (MeasureTheory.setIntegral_mono_set hI₀_int
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ by have : 0 ≤ s := hs.le; positivity)
      (Filter.Eventually.of_forall Set.Ioc_subset_Ioi_self))
    · exact (ContinuousOn.mul ((continuousOn_bdTransitionKernel_exp hd₁ hb₁ _).mul
        (Continuous.continuousOn (by fun_prop))) (Continuous.continuousOn
          (by fun_prop))).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    · have hκ := bdTransitionKernel_bounds hd₁ hb₁ hi
        ⟨(Real.exp_pos _).le, exp_neg_sub_le_one hlam1.le hs.2⟩
      have hw := sensitiveWeight_le hb₀ hd₀ hγN hs.1.le
      rw [mul_assoc]; exact (mul_le_mul hκ.2 hw.2 hw.1 zero_le_one).trans_eq (one_mul _)
  have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..timeScale t N,
      bdTransitionKernel b₁ d₁ i (Real.exp (-lambda1 b₁ d₁ * (timeScale t N - s))) *
        (1 + s * delta0 b₀ d₀ * (1 - genParam b₀ d₀ (gammaSeq γ α N))) *
        Real.exp (-s * delta0 b₀ d₀ * genParam b₀ d₀ (gammaSeq γ α N)) := by
    refine intervalIntegral.integral_nonneg htN fun s hs ↦ ?_
    rw [mul_assoc]; exact mul_nonneg (bdTransitionKernel_bounds hd₁ hb₁ hi
      ⟨(Real.exp_pos _).le, exp_neg_sub_le_one hlam1.le hs.2⟩).1
      (sensitiveWeight_le hb₀ hd₀ hγN hs.1).1
  have hpref_le : (N : ℝ) * gammaSeq γ α N * (1 - genParam b₀ d₀ (gammaSeq γ α N)) *
      delta0 b₀ d₀ * ω / (2 * (1 - gammaSeq γ α N)) ≤ γ * delta0 b₀ d₀ * ω * (N : ℝ) ^ (1 - α) :=
    calc _ = (γ * (N : ℝ) ^ (1 - α)) * delta0 b₀ d₀ * ω *
            ((1 - genParam b₀ d₀ (gammaSeq γ α N)) / (2 * (1 - gammaSeq γ α N))) := by
          rw [natCast_mul_gammaSeq γ α hN]; ring
      _ ≤ (γ * (N : ℝ) ^ (1 - α)) * delta0 b₀ d₀ * ω * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one (by linarith)).mpr (by linarith [hxN.1])) (by positivity)
      _ = _ := by ring
  exact (mul_le_mul hpref_le hint_le hint_nn (by positivity)).trans_eq (by ring)

/-- Summability of `sensitiveSingleTerm` over any large-family range
`(x₁ e^{λ₁ t_N}, x₂ e^{λ₁ t_N})` for `0 ≤ d₁ < b₁` and `0 ≤ t`. -/
theorem summable_sensitiveSingleTerm_of_range
    {b₀ d₀ b₁ d₁ ω γ α t : ℝ}
    (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) (ht : 0 ≤ t) (N : ℕ) (x₁ x₂ : ℝ≥0∞) : by
    classical
    exact Summable fun i : ℕ ↦
      if inLargeFamilyRange (lambda1 b₁ d₁) (timeScale t N) x₁ x₂ i then
        sensitiveSingleTerm b₀ d₀ b₁ d₁ ω γ α t N i else 0 := by
  classical
  by_cases hN0 : N = 0
  · subst hN0; simp [sensitiveSingleTerm_apply]
  · have hN := Nat.pos_of_ne_zero hN0; have htN := timeScale_nonneg ht hN
    rcases qmax_bounds hd₁ hb₁ htN with ⟨hqmax0, hqmax1⟩
    let qmax := (1 - Real.exp (-lambda1 b₁ d₁ * timeScale t N)) /
      (1 - (d₁ / b₁) * Real.exp (-lambda1 b₁ d₁ * timeScale t N))
    rcases isCompact_Icc.exists_bound_of_continuousOn
      (Continuous.continuousOn (by fun_prop : Continuous fun s : ℝ ↦
        (1 + s * delta0 b₀ d₀ * (1 - genParam b₀ d₀ (gammaSeq γ α N))) *
          Real.exp (-s * delta0 b₀ d₀ * genParam b₀ d₀ (gammaSeq γ α N)))) with ⟨M, hM⟩
    let C := |(N : ℝ) * gammaSeq γ α N * (1 - genParam b₀ d₀ (gammaSeq γ α N)) *
      delta0 b₀ d₀ * ω / (2 * (1 - gammaSeq γ α N))| * (timeScale t N * max M 0)
    refine Summable.of_norm_bounded ((hasSum_pow_sub_one_tail hqmax0 hqmax1 0).summable.mul_left C)
      fun i ↦ ?_
    by_cases hrange : inLargeFamilyRange (lambda1 b₁ d₁) (timeScale t N) x₁ x₂ i
    · have hi : 1 ≤ i := Nat.pos_of_ne_zero fun h0 ↦ by
        subst h0; simpa using ((inLargeFamilyRange_iff _ _ _ _ _).mp hrange).1
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hrange h, ite_eq_left_iff.mpr fun h ↦
        absurd (by omega : 0 + 1 ≤ i) h, sensitiveSingleTerm_apply, norm_mul, Real.norm_eq_abs]
      have hint : ‖∫ s in (0 : ℝ)..timeScale t N,
          bdTransitionKernel b₁ d₁ i (Real.exp (-lambda1 b₁ d₁ * (timeScale t N - s))) *
            (1 + s * delta0 b₀ d₀ * (1 - genParam b₀ d₀ (gammaSeq γ α N))) *
            Real.exp (-s * delta0 b₀ d₀ * genParam b₀ d₀ (gammaSeq γ α N))‖ ≤
          timeScale t N * max M 0 * qmax ^ (i - 1) := by
        refine (intervalIntegral.norm_integral_le_of_norm_le_const
          (C := max M 0 * qmax ^ (i - 1)) fun s hs ↦ ?_).trans_eq
          (by rw [sub_zero, abs_of_nonneg htN]; ring)
        rw [Set.uIoc_of_le htN] at hs
        have hκ := bdTransitionKernel_exp_le_qmax hd₁ hb₁ hi hs.1.le hs.2
        rw [mul_assoc, norm_mul, Real.norm_of_nonneg hκ.1]
        exact (mul_le_mul hκ.2 ((hM s (Set.Ioc_subset_Icc_self hs)).trans (le_max_left M 0))
          (norm_nonneg _) (pow_nonneg hqmax0 _)).trans_eq (mul_comm _ _)
      exact (mul_le_mul_of_nonneg_left hint (abs_nonneg _)).trans_eq (by dsimp only [C]; ring)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrange, norm_zero]; split_ifs <;> positivity

private lemma tendsto_sensitiveTail_integral
    {b₀ d₀ b₁ d₁ γ α t r : ℝ}
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁)
    (hγ : 0 < γ) (hα : 0 < α) (ht : 0 < t) {m : ℕ → ℕ}
    (hm : Tendsto (fun N : ℕ ↦ (m N : ℝ) * (N : ℝ) ^ (-(lambda1 b₁ d₁ * t))) atTop (𝓝 r)) :
    Tendsto (fun N : ℕ ↦ ∫ s in (0 : ℝ)..timeScale t N,
      (1 / (1 - (d₁ / b₁) * Real.exp (-lambda1 b₁ d₁ * (timeScale t N - s)))) *
        ((1 - Real.exp (-lambda1 b₁ d₁ * (timeScale t N - s))) /
          (1 - (d₁ / b₁) * Real.exp (-lambda1 b₁ d₁ * (timeScale t N - s)))) ^ m N *
        ((1 + s * delta0 b₀ d₀ * (1 - genParam b₀ d₀ (gammaSeq γ α N))) *
          Real.exp (-s * delta0 b₀ d₀ * genParam b₀ d₀ (gammaSeq γ α N))))
      atTop (𝓝 (b₁ * sensitiveLargeKernel b₀ d₀ b₁ d₁ r)) := by
  have hb₁pos := lt_of_le_of_lt hd₁ hb₁
  have hlam0 := lambda0_pos hd₀; have hlam1 := lambda1_pos hb₁; have hδ := delta0_pos hb₀ hd₀
  let f : ℕ → ℝ → ℝ := fun N s ↦
    (1 / (1 - (d₁ / b₁) * Real.exp (-lambda1 b₁ d₁ * (timeScale t N - s)))) *
      ((1 - Real.exp (-lambda1 b₁ d₁ * (timeScale t N - s))) /
        (1 - (d₁ / b₁) * Real.exp (-lambda1 b₁ d₁ * (timeScale t N - s)))) ^ m N *
      ((1 + s * delta0 b₀ d₀ * (1 - genParam b₀ d₀ (gammaSeq γ α N))) *
        Real.exp (-s * delta0 b₀ d₀ * genParam b₀ d₀ (gammaSeq γ α N)))
  let bound : ℝ → ℝ := fun s ↦
    (b₁ / lambda1 b₁ d₁) * ((1 + delta0 b₀ d₀ * s) * Real.exp (-lambda0 b₀ d₀ * s))
  have hf_cont : ∀ᶠ N in atTop, ContinuousOn (f N) (Set.Ioc 0 (timeScale t N)) :=
    eventually_ge_atTop 1 |>.mono fun N _ ↦
      (continuousOn_sensitiveTail hd₁ hb₁ N (m N)).mono Set.Ioc_subset_Icc_self
  have hbound : ∀ᶠ N in atTop, ∀ s ∈ Set.Ioc 0 (timeScale t N), ‖f N s‖ ≤ bound s := by
    filter_upwards [eventually_ge_atTop 1, eventually_gammaSeq_mem_Ioo hα hγ] with N _ hγN s hs
    have hy1 := exp_neg_sub_le_one hlam1.le hs.2
    have hden := one_sub_db_mul_pos hd₁ hb₁ hy1
    have hq := qN_bounds hd₁ hb₁ (Real.exp_pos _).le hy1
    have hq_le1 : ((1 - Real.exp (-lambda1 b₁ d₁ * (timeScale t N - s))) /
        (1 - (d₁ / b₁) * Real.exp (-lambda1 b₁ d₁ * (timeScale t N - s)))) ^ m N ≤ 1 :=
      pow_le_one₀ hq.1 (hq.2.1.trans (by
        have := mul_nonneg (div_pos hlam1 hb₁pos).le
          (Real.exp_pos (-lambda1 b₁ d₁ * (timeScale t N - s))).le
        linarith))
    have hinv_le : 1 / (1 - (d₁ / b₁) * Real.exp (-lambda1 b₁ d₁ * (timeScale t N - s))) ≤
        b₁ / lambda1 b₁ d₁ := by
      rw [div_le_iff₀ hden]; have hdy := mul_le_of_le_one_right (div_nonneg hd₁ hb₁pos.le) hy1
      have hlow : lambda1 b₁ d₁ / b₁ ≤
          1 - (d₁ / b₁) * Real.exp (-lambda1 b₁ d₁ * (timeScale t N - s)) := by
        nth_rw 1 [lambda1_apply]; rw [sub_div, div_self hb₁pos.ne']; linarith
      calc (1 : ℝ) = (b₁ / lambda1 b₁ d₁) * (lambda1 b₁ d₁ / b₁) := by
            field_simp [hb₁pos.ne', hlam1.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by positivity)
    have hw := sensitiveWeight_le hb₀ hd₀ hγN hs.1.le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (one_div_pos.mpr hden).le
      (pow_nonneg hq.1 _)) hw.1)]
    exact (mul_le_mul (mul_le_mul hinv_le hq_le1 (pow_nonneg hq.1 _) (by positivity))
      hw.2 hw.1 (by positivity)).trans_eq (by dsimp only [bound]; ring)
  have hlim : ∀ s ∈ Set.Ioi (0 : ℝ), Tendsto (fun N ↦ f N s) atTop
      (𝓝 ((1 + 2 * b₀ * s) * Real.exp (-lambda0 b₀ d₀ * s) *
        Real.exp (-r * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s)))) := fun s _ ↦ by
    have hy0 : Tendsto (fun N : ℕ ↦ Real.exp (-lambda1 b₁ d₁ * (timeScale t N - s)))
        atTop (𝓝 0) := by
      have h0 := (tendsto_rpow_neg_atTop (mul_pos hlam1 ht)).const_mul
        (Real.exp (lambda1 b₁ d₁ * s))
      rw [mul_zero] at h0; exact h0.congr' (eventually_ge_atTop 1 |>.mono fun N hN ↦
        (exp_neg_sub_eq_rpow (lambda1 b₁ d₁) t s hN).symm)
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).div ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (hy0.const_mul (d₁ / b₁))) (by norm_num : (1 : ℝ) - d₁ / b₁ * 0 ≠ 0)
    have h2 := ((tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_one_sub_genParam_mul_delta0 hb₀ hd₀ hα hγ).const_mul s)).mul
      ((Real.continuous_exp.tendsto _).comp
        ((tendsto_genParam_mul_delta0 hb₀ hd₀ hα hγ).const_mul (-s)))
    have hprod := (h1.mul (tendsto_qN_pow s hd₁ hb₁ ht hm)).mul h2
    rw [mul_zero, sub_zero, div_one, one_mul,
      show Real.exp (-r * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s)) *
          ((1 + s * (2 * b₀)) * Real.exp (-s * lambda0 b₀ d₀)) = (1 + 2 * b₀ * s) *
          Real.exp (-lambda0 b₀ d₀ * s) * Real.exp (-r * (lambda1 b₁ d₁ / b₁) *
          Real.exp (lambda1 b₁ d₁ * s)) by ring] at hprod
    exact hprod.congr fun _ ↦ by dsimp only [f, Function.comp_apply]; congr 2 <;> ring
  have htend := tendsto_intervalIntegral_timeScale_of_dom ht hf_cont
    ((integrableOn_one_add_mul_exp_neg hδ.le hlam0).const_mul _) hbound
    (fun s hs ↦ by have : 0 ≤ s := hs.le; positivity) hlim
  rwa [sensitiveLargeKernel_apply, ← mul_assoc, mul_one_div_cancel hb₁pos.ne', one_mul]

/-- Large-family interval limit for `Q(N, i)` (`\label{eq:intersumQNi}`, `main.tex:784-811`):
for `0 < t` and `0 < x₁ < x₂` in `(0, ∞]`,
`(∑' i, 1_{x₁ < i e^{-λ₁ t_N} < x₂} Q(N, i)) / N^{1 - α} → b₀ γ ω λ₁ (L(x₁) - L(x₂))`. -/
theorem tendsto_sensitiveSingleTerm_largeInterval
    {b₀ d₀ b₁ d₁ ω γ α t : ℝ}
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁)
    (hω : 0 < ω) (hγ : 0 < γ) (hα : 0 < α) (ht : 0 < t)
    {x₁ x₂ : ℝ≥0∞} (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂) : by
    classical
    exact Tendsto
      (fun N : ℕ ↦
        (∑' i : ℕ,
          if inLargeFamilyRange (lambda1 b₁ d₁) (timeScale t N) x₁ x₂ i then
            sensitiveSingleTerm b₀ d₀ b₁ d₁ ω γ α t N i else 0) /
          (N : ℝ) ^ (1 - α))
      atTop
      (𝓝 (b₀ * γ * ω * lambda1 b₁ d₁ *
        (sensitiveLargeKernelENN b₀ d₀ b₁ d₁ x₁ -
          sensitiveLargeKernelENN b₀ d₀ b₁ d₁ x₂))) := by
  classical
  have hb₁pos := lt_of_le_of_lt hd₁ hb₁; have hlam1 := lambda1_pos hb₁
  let qN : ℕ → ℝ → ℝ := fun N s ↦ (1 - Real.exp (-lambda1 b₁ d₁ * (timeScale t N - s))) /
    (1 - (d₁ / b₁) * Real.exp (-lambda1 b₁ d₁ * (timeScale t N - s)))
  let wN : ℕ → ℝ → ℝ := fun N s ↦ (1 + s * delta0 b₀ d₀ *
    (1 - genParam b₀ d₀ (gammaSeq γ α N))) *
    Real.exp (-s * delta0 b₀ d₀ * genParam b₀ d₀ (gammaSeq γ α N))
  let K : ℕ → ℕ → ℝ := fun N m ↦ ∫ s in (0 : ℝ)..timeScale t N,
    (1 / (1 - (d₁ / b₁) * Real.exp (-lambda1 b₁ d₁ * (timeScale t N - s)))) * qN N s ^ m * wN N s
  let CQ : ℕ → ℝ := fun N ↦ (N : ℝ) * gammaSeq γ α N *
    (1 - genParam b₀ d₀ (gammaSeq γ α N)) * delta0 b₀ d₀ * ω / (2 * (1 - gammaSeq γ α N))
  let pref : ℕ → ℝ := fun N ↦ (delta0 b₀ d₀ * (1 - genParam b₀ d₀ (gammaSeq γ α N)) /
    (1 - gammaSeq γ α N)) * (γ * ω * lambda1 b₁ d₁ / (2 * b₁))
  let Kterm : ℕ → ℕ → ℝ → ℝ := fun N i s ↦
    bdTransitionKernel b₁ d₁ i (Real.exp (-lambda1 b₁ d₁ * (timeScale t N - s))) * wN N s
  have hpref : Tendsto pref atTop (𝓝 (b₀ * γ * ω * lambda1 b₁ d₁ / b₁)) := by
    have h := (tendsto_prefactor_ratio hb₀ hd₀ hα hγ).mul_const (γ * ω * lambda1 b₁ d₁ / (2 * b₁))
    rwa [show 2 * b₀ * (γ * ω * lambda1 b₁ d₁ / (2 * b₁)) = b₀ * γ * ω * lambda1 b₁ d₁ / b₁ by
      field_simp [hb₁pos.ne']] at h
  have hpref_rpow : ∀ {N : ℕ}, 1 ≤ N → ∀ {I : ℝ},
      CQ N * ((lambda1 b₁ d₁ / b₁) * I) / (N : ℝ) ^ (1 - α) = pref N * I := fun {N} hN {I} ↦ by
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    by_cases h1g : 1 - gammaSeq γ α N = 0
    · dsimp only [CQ, pref]; rw [h1g]; simp
    · dsimp only [CQ, pref]
      rw [show (N : ℝ) * gammaSeq γ α N * (1 - genParam b₀ d₀ (gammaSeq γ α N)) * delta0 b₀ d₀ *
            ω / (2 * (1 - gammaSeq γ α N)) * (lambda1 b₁ d₁ / b₁ * I) / (N : ℝ) ^ (1 - α) =
          ((N : ℝ) * gammaSeq γ α N / (N : ℝ) ^ (1 - α)) *
            ((1 - genParam b₀ d₀ (gammaSeq γ α N)) * delta0 b₀ d₀ * ω /
              (2 * (1 - gammaSeq γ α N)) * (lambda1 b₁ d₁ / b₁) * I) by ring,
        natCast_mul_gammaSeq γ α hN,
        mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hNpos _).ne']
      field_simp [hb₁pos.ne', h1g]
  have hKterm_cont : ∀ {N i : ℕ}, ContinuousOn (Kterm N i) (Set.Icc 0 (timeScale t N)) :=
    fun {N i} ↦ (continuousOn_bdTransitionKernel_exp hd₁ hb₁ i).mul
      (Continuous.continuousOn (by fun_prop : Continuous (wN N)))
  have hterm_single : ∀ {N i : ℕ}, sensitiveSingleTerm b₀ d₀ b₁ d₁ ω γ α t N i =
      CQ N * ∫ s in (0 : ℝ)..timeScale t N, Kterm N i s := fun {N i} ↦ by
    rw [sensitiveSingleTerm_apply]; congr 1
    exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [Kterm, wN]; ring
  have hIoo : ∀ {N : ℕ} {s : ℝ}, s < timeScale t N →
      Real.exp (-lambda1 b₁ d₁ * (timeScale t N - s)) ∈ Set.Ioo 0 1 := fun hs ↦
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_iff_pos.mpr hlam1)
      (sub_pos.mpr hs))⟩
  have htop : ∀ {N : ℕ}, 2 ≤ N → ∀ m₁ : ℕ, (∑' i : ℕ, if m₁ + 1 ≤ i then
        sensitiveSingleTerm b₀ d₀ b₁ d₁ ω γ α t N i else 0) / (N : ℝ) ^ (1 - α) =
      pref N * K N m₁ := fun {N} hN2 m₁ ↦ by
    have hN : 1 ≤ N := by omega
    have htN_pos : 0 < timeScale t N := by
      rw [timeScale_apply]; exact mul_pos ht (Real.log_pos (by exact_mod_cast hN2))
    rcases qmax_bounds hd₁ hb₁ htN_pos.le with ⟨hqmax0, hqmax1⟩
    rcases isCompact_Icc.exists_bound_of_continuousOn
      (Continuous.continuousOn (by fun_prop : Continuous (wN N))) with ⟨M, hM⟩
    have htsum := tsum_ite_mul_intervalIntegral
      (T := sensitiveSingleTerm b₀ d₀ b₁ d₁ ω γ α t N) (K := Kterm N) htN_pos.le
      (le_max_right M 0) hqmax0 hqmax1 m₁ (fun _ ↦ hterm_single) (fun _ ↦ hKterm_cont)
      fun {i} hi s hs ↦ by
        have hκ := bdTransitionKernel_exp_le_qmax hd₁ hb₁ (i := i) (by omega) hs.1.le hs.2.le
        dsimp only [Kterm]; rw [norm_mul, Real.norm_of_nonneg hκ.1]
        exact (mul_le_mul hκ.2 ((hM s (Set.Ioo_subset_Icc_self hs)).trans (le_max_left M 0))
          (norm_nonneg _) (pow_nonneg hqmax0 _)).trans_eq (mul_comm _ _)
    have hcongr : ∫ s in Set.Ioo 0 (timeScale t N),
          (∑' i : ℕ, if m₁ + 1 ≤ i then Kterm N i s else 0) = (lambda1 b₁ d₁ / b₁) * K N m₁ := by
      rw [setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_]
      · rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
          ← intervalIntegral.integral_of_le htN_pos.le, ← intervalIntegral.integral_const_mul]
      · simp_rw [show ∀ i : ℕ, (if m₁ + 1 ≤ i then Kterm N i s else 0) =
            (if m₁ + 1 ≤ i then bdTransitionKernel b₁ d₁ i
              (Real.exp (-lambda1 b₁ d₁ * (timeScale t N - s))) else 0) * wN N s from
            fun i ↦ by dsimp only [Kterm]; split_ifs <;> ring,
          tsum_mul_right, tsum_bdTransitionKernel_tail hd₁ hb₁ m₁ (hIoo hs.2)]
        dsimp only [qN, wN]; ring
    rw [htsum, hcongr, hpref_rpow hN]
  have hIco : ∀ {N : ℕ}, 2 ≤ N → ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ →
      (∑ i ∈ Finset.Ico (m₁ + 1) (m₂ + 1), sensitiveSingleTerm b₀ d₀ b₁ d₁ ω γ α t N i) /
        (N : ℝ) ^ (1 - α) = pref N * (K N m₁ - K N m₂) := fun {N} hN2 {m₁ m₂} hm₁₂ ↦ by
    have hN : 1 ≤ N := by omega
    have htN_pos : 0 < timeScale t N := by
      rw [timeScale_apply]; exact mul_pos ht (Real.log_pos (by exact_mod_cast hN2))
    have hcongr : ∫ s in Set.Ioo 0 (timeScale t N),
          ∑ i ∈ Finset.Ico (m₁ + 1) (m₂ + 1), Kterm N i s =
        ∫ s in Set.Ioo 0 (timeScale t N), (lambda1 b₁ d₁ / b₁) *
          ((1 / (1 - (d₁ / b₁) * Real.exp (-lambda1 b₁ d₁ * (timeScale t N - s)))) *
              qN N s ^ m₁ * wN N s -
            (1 / (1 - (d₁ / b₁) * Real.exp (-lambda1 b₁ d₁ * (timeScale t N - s)))) *
              qN N s ^ m₂ * wN N s) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      dsimp only [Kterm]
      rw [← Finset.sum_mul, ← tsum_ite_Ico (fun i ↦ bdTransitionKernel b₁ d₁ i
          (Real.exp (-lambda1 b₁ d₁ * (timeScale t N - s)))),
        tsum_bdTransitionKernel_Ico hd₁ hb₁ hm₁₂ (hIoo hs.2)]
      dsimp only [qN, wN]; ring
    have hsum_eq : ∑ i ∈ Finset.Ico (m₁ + 1) (m₂ + 1), sensitiveSingleTerm b₀ d₀ b₁ d₁ ω γ α t N i =
        CQ N * ((lambda1 b₁ d₁ / b₁) * (K N m₁ - K N m₂)) := by
      rw [Finset.sum_congr rfl (fun _ _ ↦ hterm_single), ← Finset.mul_sum,
        ← intervalIntegral.integral_finsetSum (fun _ _ ↦ hKterm_cont.intervalIntegrable_of_Icc
          htN_pos.le), intervalIntegral.integral_of_le htN_pos.le,
        ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc, hcongr,
        MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le htN_pos.le, intervalIntegral.integral_const_mul]
      congr 2; exact intervalIntegral.integral_sub
        ((continuousOn_sensitiveTail hd₁ hb₁ N m₁).intervalIntegrable_of_Icc htN_pos.le)
        ((continuousOn_sensitiveTail hd₁ hb₁ N m₂).intervalIntegrable_of_Icc htN_pos.le)
    rw [hsum_eq, hpref_rpow hN]
  exact tendsto_largeInterval_of_repr hb₁ ht hb₁pos.ne'
    (sensitiveLargeKernelENN_top b₀ d₀ b₁ d₁) (sensitiveLargeKernelENN_coe b₀ d₀ b₁ d₁) hpref
    (fun {r} _ {m} hm ↦ tendsto_sensitiveTail_integral hb₀ hd₀ hd₁ hb₁ hγ hα ht hm)
    htop hIco hx₁ hx₁₂

end Papers.arxiv_2303_04069
