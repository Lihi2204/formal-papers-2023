module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentin Alleaume, Miroslav Krstic,
   "Ensembles of Hyperbolic PDEs: Stabilization by Backstepping", arXiv:2307.13195 (v1),
   https://arxiv.org/abs/2307.13195, DOI: https://doi.org/10.1109/TAC.2024.3446723. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_13195.PicardBounds

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Well-Posedness of Generic Kernel PDEs and Backstepping Kernels (Section 6.3)

This module proves Theorem 3 of `arXiv:2307.13195v1`, establishing
existence and joint continuity of solutions to the generic characteristic integral system on
$\mathcal{T} \times [0, 1]$ via uniform convergence of the Picard series (`picardIter` /
`picard_norm_bounds`), and specializes the theorem to the continuum backstepping kernels
$(k, \tilde{k})$.

## Main declarations

* `exists_continuous_genericKernelSolution`,
  `exists_continuous_genericKernelSolution_of_contDiffOn`: Theorem 3,
  existence and joint continuity of $(F, G)$ on $(\mathcal{T} \times [0, 1]) \times \mathcal{T}$.
* `backsteppingB`, `backsteppingB_apply`, `backsteppingB_cont`: continuous sup-norm operator
  $\boldsymbol{B}(x, \xi) = \boldsymbol{L}'(\xi) + \boldsymbol{\Theta}^t(\xi)$ on
  $C([0, 1], \mathbb{R})$.
* `exists_continuous_backsteppingKernel`, `exists_continuous_backsteppingKernel_of_contDiffOn`:
  existence and joint continuity of the backstepping kernels $(k, \tilde{k})$ for Section 4
  (line 524).

## Source correspondence

* `JOURNAL-paper-ensemble-backstepping.tex` (`arXiv:2307.13195v1`):
  - Section 4 (line 524): `backsteppingB`, `backsteppingB_cont`,
    `exists_continuous_backsteppingKernel`.
  - Section 6 (`\label{well-posedness}`, Theorem 3, lines 712–730) and Section 6.3 (lines
    949–1043): `exists_continuous_genericKernelSolution`,
    `exists_continuous_genericKernelSolution_of_contDiffOn`.
-/

public section

open Set MeasureTheory intervalIntegral Filter
open scoped Topology

namespace Papers.arxiv_2307_13195

/-! ### 1. Convergence of Picard Series and Theorem 3 -/

/-- **Theorem 3** of `arXiv:2307.13195v1` (Lipschitz characteristic
speeds form): for positive Lipschitz speeds $\lambda, \mu$ and continuous coefficients
$(a, d, e, f, g, \boldsymbol{B})$ on $\mathcal{T} \times [0, 1]$, the generic characteristic
integral system admits a jointly continuous solution $(F, G)$ on
$(\mathcal{T} \times [0, 1]) \times \mathcal{T}$ constructed by Picard successive approximations. -/
theorem exists_continuous_genericKernelSolution
    {lam : ℝ → ℝ → ℝ} {mu : ℝ → ℝ} {L_lam L_mu : NNReal}
    {a : ℝ → ℝ → ℝ → ℝ} {d : ℝ → ℝ → ℝ} {e : ℝ → ℝ → ℝ → ℝ}
    {f g : ℝ → ℝ → ℝ} {B : ℝ → ℝ → C(↥unitIcc, ℝ) →L[ℝ] C(↥unitIcc, ℝ)}
    (hlam_lip : LipschitzOnWith L_lam (fun p : ℝ × ℝ ↦ lam p.1 p.2) (unitIcc ×ˢ unitIcc))
    (hmu_lip : LipschitzOnWith L_mu mu unitIcc)
    (hlam_pos : ∀ p ∈ unitIcc ×ˢ unitIcc, 0 < lam p.1 p.2)
    (hmu_pos : ∀ x ∈ unitIcc, 0 < mu x)
    (ha_cont : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ a q.1.1 q.1.2 q.2) (triDomain ×ˢ unitIcc))
    (hd_cont : ContinuousOn (fun p : ℝ × ℝ ↦ d p.1 p.2) triDomain)
    (he_cont : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ e q.1.1 q.1.2 q.2) (triDomain ×ˢ unitIcc))
    (hf_cont : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (unitIcc ×ˢ unitIcc))
    (hg_cont : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (unitIcc ×ˢ unitIcc))
    (hB_cont : ContinuousOn (fun p : ℝ × ℝ ↦ B p.1 p.2) triDomain) :
    ∃ (F : ℝ → ℝ → ℝ → ℝ) (G : ℝ → ℝ → ℝ),
      ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ F q.1.1 q.1.2 q.2) (triDomain ×ˢ unitIcc) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2) triDomain ∧
      IsGenericKernelIntegralSolution lam mu a d e f g B F G := by
  have hlam_cont := hlam_lip.continuousOn
  have hmu_cont := hmu_lip.continuousOn
  obtain ⟨xmin, hxmin_mem, hxmin⟩ := isCompact_unitIcc.exists_isMinOn nonempty_unitIcc hmu_cont
  set M_mu : ℝ := (mu xmin)⁻¹
  have hM_mu : ∀ u ∈ unitIcc, (mu u)⁻¹ ≤ M_mu := fun u hu ↦
    (inv_le_inv₀ (hmu_pos u hu) (hmu_pos xmin hxmin_mem)).2 (hxmin hu)
  obtain ⟨Ba, hBa⟩ := (isCompact_triDomain.prod isCompact_unitIcc).exists_bound_of_continuousOn
    ha_cont
  obtain ⟨BB, hBB⟩ := isCompact_triDomain.exists_bound_of_continuousOn hB_cont
  obtain ⟨Bd, hBd⟩ := isCompact_triDomain.exists_bound_of_continuousOn hd_cont
  obtain ⟨Be, hBe⟩ := (isCompact_triDomain.prod isCompact_unitIcc).exists_bound_of_continuousOn
    he_cont
  obtain ⟨Bf, hBf⟩ := (isCompact_unitIcc.prod isCompact_unitIcc).exists_bound_of_continuousOn
    hf_cont
  obtain ⟨Bg, hBg⟩ := (isCompact_unitIcc.prod isCompact_unitIcc).exists_bound_of_continuousOn
    hg_cont
  set M_a := max Ba 0; set M_B := max BB 0; set M_d := max Bd 0
  set M_e := max Be 0; set M_f := max Bf 0; set M_g := max Bg 0
  have hM_a : 0 ≤ M_a := le_max_right _ _
  have hM_B : 0 ≤ M_B := le_max_right _ _
  have hM_d : 0 ≤ M_d := le_max_right _ _
  have hM_e : 0 ≤ M_e := le_max_right _ _
  have hM_f : 0 ≤ M_f := le_max_right _ _
  have hM_g : 0 ≤ M_g := le_max_right _ _
  have ha_bd : ∀ q ∈ triDomain ×ˢ unitIcc, |a q.1.1 q.1.2 q.2| ≤ M_a := fun q hq ↦
    (hBa q hq).trans (le_max_left _ _)
  have hB_bd : ∀ p ∈ triDomain, ‖B p.1 p.2‖ ≤ M_B := fun p hp ↦
    (hBB p hp).trans (le_max_left _ _)
  have hd_bd : ∀ p ∈ triDomain, |d p.1 p.2| ≤ M_d := fun p hp ↦
    (hBd p hp).trans (le_max_left _ _)
  have he_bd : ∀ q ∈ triDomain ×ˢ unitIcc, |e q.1.1 q.1.2 q.2| ≤ M_e := fun q hq ↦
    (hBe q hq).trans (le_max_left _ _)
  have hf_bd : ∀ p ∈ unitIcc ×ˢ unitIcc, |f p.1 p.2| ≤ M_f := fun p hp ↦
    (hBf p hp).trans (le_max_left _ _)
  have hg_bd : ∀ p ∈ unitIcc ×ˢ unitIcc, |g p.1 p.2| ≤ M_g := fun p hp ↦
    (hBg p hp).trans (le_max_left _ _)
  have hbounds := picard_norm_bounds hlam_lip hmu_lip hlam_pos hmu_pos
    ha_cont hd_cont he_cont hf_cont hg_cont hB_cont hM_mu
    hM_a ha_bd hM_B hB_bd hM_d hd_bd hM_e he_bd hM_f hf_bd hM_g hg_bd
  set K : ℝ := M_mu * (M_g + 1) * (M_a + M_B) + M_mu * (M_d + M_e)
  set M : ℝ := (M_g + 1) * M_f
  have hM_mu_nn : 0 ≤ M_mu := (inv_nonneg.2 (hmu_pos xmin hxmin_mem).le)
  have hK_nn : 0 ≤ K := by positivity
  have hM_nn : 0 ≤ M := by positivity
  have hcont_all := continuousOn_picardIter hlam_lip hmu_lip hlam_pos hmu_pos
    ha_cont hd_cont he_cont hf_cont hg_cont hB_cont
  let ΔF : ℕ → (ℝ × ℝ) × ℝ → ℝ := fun n q ↦
    (picardIter lam mu a d e f g B (n + 1)).1 q.1.1 q.1.2 q.2 -
      (picardIter lam mu a d e f g B n).1 q.1.1 q.1.2 q.2
  let ΔG : ℕ → ℝ × ℝ → ℝ := fun n p ↦
    (picardIter lam mu a d e f g B (n + 1)).2 p.1 p.2 -
      (picardIter lam mu a d e f g B n).2 p.1 p.2
  let u : ℕ → ℝ := fun n ↦ M * (K ^ n / n.factorial)
  have hu_sum : Summable u := (Real.summable_pow_div_factorial K).mul_left M
  have hΔF_bd : ∀ n : ℕ, ∀ q ∈ triDomain ×ˢ unitIcc, ‖ΔF n q‖ ≤ u n := by
    rintro n ⟨p, y⟩ ⟨hp, hy⟩
    rw [Real.norm_eq_abs]
    have hb := (hbounds n).1 p hp y hy
    have hx_le : K * p.1 ≤ K := mul_le_of_le_one_right hK_nn hp.2.2
    have hpow : (K * p.1) ^ n ≤ K ^ n := pow_le_pow_left₀ (mul_nonneg hK_nn (hp.1.trans hp.2.1))
      hx_le n
    calc |(picardIter lam mu a d e f g B (n + 1)).1 p.1 p.2 y -
          (picardIter lam mu a d e f g B n).1 p.1 p.2 y|
        ≤ M * (K * p.1) ^ n / n.factorial := hb
      _ ≤ M * K ^ n / n.factorial := by gcongr
      _ = u n := by dsimp [u]; ring
  have hΔG_bd : ∀ n : ℕ, ∀ p ∈ triDomain, ‖ΔG n p‖ ≤ u n := by
    rintro n p hp
    rw [Real.norm_eq_abs]
    have hb := (hbounds n).2 p hp
    have hx_le : K * p.1 ≤ K := mul_le_of_le_one_right hK_nn hp.2.2
    have hpow : (K * p.1) ^ n ≤ K ^ n := pow_le_pow_left₀ (mul_nonneg hK_nn (hp.1.trans hp.2.1))
      hx_le n
    calc |(picardIter lam mu a d e f g B (n + 1)).2 p.1 p.2 -
          (picardIter lam mu a d e f g B n).2 p.1 p.2|
        ≤ M * (K * p.1) ^ n / n.factorial := hb
      _ ≤ M * K ^ n / n.factorial := by gcongr
      _ = u n := by dsimp [u]; ring
  let F : ℝ → ℝ → ℝ → ℝ := fun x ξ y ↦ ∑' n : ℕ, ΔF n ((x, ξ), y)
  let G : ℝ → ℝ → ℝ := fun x ξ ↦ ∑' n : ℕ, ΔG n (x, ξ)
  have hF_cont : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ F q.1.1 q.1.2 q.2) (triDomain ×ˢ unitIcc) :=
    continuousOn_tsum (fun n ↦ (hcont_all (n + 1)).1.sub (hcont_all n).1) hu_sum hΔF_bd
  have hG_cont : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2) triDomain :=
    continuousOn_tsum (fun n ↦ (hcont_all (n + 1)).2.sub (hcont_all n).2) hu_sum hΔG_bd
  have hF_unif_sum := tendstoUniformlyOn_tsum_nat hu_sum hΔF_bd
  have hG_unif_sum := tendstoUniformlyOn_tsum_nat hu_sum hΔG_bd
  have hF_part : ∀ N : ℕ, ∀ q : (ℝ × ℝ) × ℝ,
      (∑ n ∈ Finset.range N, ΔF n q) = (picardIter lam mu a d e f g B N).1 q.1.1 q.1.2 q.2 := by
    intro N q
    simpa [ΔF] using Finset.sum_range_sub (fun n ↦ (picardIter lam mu a d e f g B n).1
      q.1.1 q.1.2 q.2) N
  have hG_part : ∀ N : ℕ, ∀ p : ℝ × ℝ,
      (∑ n ∈ Finset.range N, ΔG n p) = (picardIter lam mu a d e f g B N).2 p.1 p.2 := by
    intro N p
    simpa [ΔG] using Finset.sum_range_sub (fun n ↦ (picardIter lam mu a d e f g B n).2
      p.1 p.2) N
  have hF_unif : TendstoUniformlyOn
      (fun N q ↦ (picardIter lam mu a d e f g B N).1 q.1.1 q.1.2 q.2)
      (fun q ↦ F q.1.1 q.1.2 q.2) Filter.atTop (triDomain ×ˢ unitIcc) := by
    simpa only [hF_part] using hF_unif_sum
  have hG_unif : TendstoUniformlyOn
      (fun N p ↦ (picardIter lam mu a d e f g B N).2 p.1 p.2)
      (fun p ↦ G p.1 p.2) Filter.atTop triDomain := by
    simpa only [hG_part] using hG_unif_sum
  refine ⟨F, G, hF_cont, hG_cont, (isGenericKernelIntegralSolution_iff _ _ _ _ _ _ _ _ _ _).2
    ⟨fun p hp y hy ↦ ?_, fun p hp ↦ ?_⟩⟩
  · have hlhs : Filter.Tendsto (fun N ↦ (picardIter lam mu a d e f g B (N + 1)).1 p.1 p.2 y)
        Filter.atTop (𝓝 (F p.1 p.2 y)) :=
      (hF_unif.tendsto_at (x := (p, y)) ⟨hp, hy⟩).comp (Filter.tendsto_add_atTop_nat 1)
    have hrhs : Filter.Tendsto (fun N ↦ (picardIter lam mu a d e f g B (N + 1)).1 p.1 p.2 y)
        Filter.atTop
        (𝓝 (f (charStartXHat0 lam mu y p.1 p.2) y +
          ∫ s in (0 : ℝ)..charTimef lam mu y p.1 p.2,
            (a (charCurveXHat lam mu y p.1 p.2 s) (charCurveXiHat lam mu y p.1 p.2 s) y *
              G (charCurveXHat lam mu y p.1 p.2 s) (charCurveXiHat lam mu y p.1 p.2 s) +
            evalUnitIcc
              (B (charCurveXHat lam mu y p.1 p.2 s) (charCurveXiHat lam mu y p.1 p.2 s)
                (toContinuousUnitIcc
                  (F (charCurveXHat lam mu y p.1 p.2 s)
                    (charCurveXiHat lam mu y p.1 p.2 s)))) y))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      set sf := charTimef lam mu y p.1 p.2
      have hsf_nn := charTimef_nonneg hlam_cont hlam_pos hmu_cont hmu_pos hy hp
      set C := (M_a + M_B) * (sf + 1) + 1
      have hC : 0 < C := by positivity
      set δ := ε / C
      have hδ : 0 < δ := div_pos hε hC
      obtain ⟨N1, hN1⟩ :=
        Filter.eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hF_unif δ hδ)
      obtain ⟨N2, hN2⟩ :=
        Filter.eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hG_unif δ hδ)
      refine ⟨max N1 N2, fun N hN ↦ ?_⟩
      rw [picardIter_succ_fst]
      rw [Real.dist_eq, add_sub_add_left_eq_sub]
      have hiN := integral_F_integrable hlam_lip hmu_lip hlam_pos hmu_pos ha_cont hB_cont
        (hcont_all N).1 (hcont_all N).2 hp hy
      have hiLim := integral_F_integrable hlam_lip hmu_lip hlam_pos hmu_pos ha_cont hB_cont
        hF_cont hG_cont hp hy
      rw [← intervalIntegral.integral_sub hiN hiLim]
      have hpt : ∀ s ∈ uIoc 0 sf,
          ‖(a (charCurveXHat lam mu y p.1 p.2 s) (charCurveXiHat lam mu y p.1 p.2 s) y *
              (picardIter lam mu a d e f g B N).2
                (charCurveXHat lam mu y p.1 p.2 s) (charCurveXiHat lam mu y p.1 p.2 s) +
            evalUnitIcc (B (charCurveXHat lam mu y p.1 p.2 s)
              (charCurveXiHat lam mu y p.1 p.2 s)
              (toContinuousUnitIcc ((picardIter lam mu a d e f g B N).1
                (charCurveXHat lam mu y p.1 p.2 s)
                (charCurveXiHat lam mu y p.1 p.2 s)))) y) -
           (a (charCurveXHat lam mu y p.1 p.2 s) (charCurveXiHat lam mu y p.1 p.2 s) y *
              G (charCurveXHat lam mu y p.1 p.2 s) (charCurveXiHat lam mu y p.1 p.2 s) +
            evalUnitIcc (B (charCurveXHat lam mu y p.1 p.2 s)
              (charCurveXiHat lam mu y p.1 p.2 s)
              (toContinuousUnitIcc (F (charCurveXHat lam mu y p.1 p.2 s)
                (charCurveXiHat lam mu y p.1 p.2 s)))) y)‖ ≤
          (M_a + M_B) * δ := by
        intro s hs
        rw [uIoc_of_le hsf_nn] at hs
        have hpair := charHat_pair_mem_triDomain hlam_cont hlam_pos hmu_cont hmu_pos hy hp
          ⟨hs.1.le, hs.2⟩
        set x' := charCurveXHat lam mu y p.1 p.2 s
        set ξ' := charCurveXiHat lam mu y p.1 p.2 s
        have hG_bd : |(picardIter lam mu a d e f g B N).2 x' ξ' - G x' ξ'| ≤ δ := by
          have h := hN2 N (le_trans (le_max_right _ _) hN) (x', ξ') hpair
          rw [dist_comm, Real.dist_eq] at h
          exact h.le
        have hFN_sl : ContinuousOn ((picardIter lam mu a d e f g B N).1 x' ξ') unitIcc :=
          (hcont_all N).1.comp (continuousOn_const.prodMk continuousOn_id)
            fun z hz ↦ ⟨hpair, hz⟩
        have hF_sl : ContinuousOn (F x' ξ') unitIcc :=
          hF_cont.comp (continuousOn_const.prodMk continuousOn_id) fun z hz ↦ ⟨hpair, hz⟩
        have hF_sl_bd : ‖toContinuousUnitIcc ((picardIter lam mu a d e f g B N).1 x' ξ') -
            toContinuousUnitIcc (F x' ξ')‖ ≤ δ := by
          rw [← toContinuousUnitIcc_sub hFN_sl hF_sl]
          refine norm_toContinuousUnitIcc_le hδ.le fun z hz ↦ ?_
          have h := hN1 N (le_trans (le_max_left _ _) hN) ((x', ξ'), z) ⟨hpair, hz⟩
          rw [dist_comm, Real.dist_eq] at h
          exact h.le
        have h1 : |a x' ξ' y * ((picardIter lam mu a d e f g B N).2 x' ξ' - G x' ξ')| ≤
            M_a * δ := by
          rw [abs_mul]
          exact mul_le_mul (ha_bd ((x', ξ'), y) ⟨hpair, hy⟩) hG_bd (abs_nonneg _) hM_a
        have h2 : |evalUnitIcc (B x' ξ' (toContinuousUnitIcc
            ((picardIter lam mu a d e f g B N).1 x' ξ'))) y -
            evalUnitIcc (B x' ξ' (toContinuousUnitIcc (F x' ξ'))) y| ≤ M_B * δ := by
          rw [← evalUnitIcc_sub, ← map_sub]
          refine (abs_evalUnitIcc_le _ _).trans ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
          exact mul_le_mul (hB_bd (x', ξ') hpair) hF_sl_bd (norm_nonneg _) hM_B
        have hsplit : (a x' ξ' y * (picardIter lam mu a d e f g B N).2 x' ξ' +
              evalUnitIcc (B x' ξ' (toContinuousUnitIcc
                ((picardIter lam mu a d e f g B N).1 x' ξ'))) y) -
            (a x' ξ' y * G x' ξ' + evalUnitIcc (B x' ξ' (toContinuousUnitIcc (F x' ξ'))) y) =
            a x' ξ' y * ((picardIter lam mu a d e f g B N).2 x' ξ' - G x' ξ') +
            (evalUnitIcc (B x' ξ' (toContinuousUnitIcc
                ((picardIter lam mu a d e f g B N).1 x' ξ'))) y -
              evalUnitIcc (B x' ξ' (toContinuousUnitIcc (F x' ξ'))) y) := by ring
        rw [Real.norm_eq_abs, hsplit]
        exact (abs_add_le _ _).trans (by nlinarith)
      have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hsf_nn] at hnorm_int
      have hC_eq : C = (M_a + M_B) * (sf + 1) + 1 := rfl
      have hlt : (M_a + M_B) * δ * sf < C * δ := by
        rw [hC_eq]; nlinarith [hM_a, hM_B, hsf_nn, hδ]
      have hCδ : C * δ = ε := mul_div_cancel₀ ε hC.ne'
      linarith
    exact tendsto_nhds_unique hlhs hrhs
  · have hlhs : Filter.Tendsto (fun N ↦ (picardIter lam mu a d e f g B (N + 1)).2 p.1 p.2)
        Filter.atTop (𝓝 (G p.1 p.2)) :=
      (hG_unif.tendsto_at hp).comp (Filter.tendsto_add_atTop_nat 1)
    have hrhs : Filter.Tendsto (fun N ↦ (picardIter lam mu a d e f g B (N + 1)).2 p.1 p.2)
        Filter.atTop
        (𝓝 ((∫ y in (0 : ℝ)..1, g (charStartChi0 mu p.1 p.2) y *
            F (charStartChi0 mu p.1 p.2) 0 y) +
          ∫ s in (0 : ℝ)..charTimeF mu p.1 p.2,
            (d (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) *
              G (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) +
            ∫ y in (0 : ℝ)..1,
              e (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) y *
                F (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) y))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      set sF := charTimeF mu p.1 p.2
      have hsF_nn := charTimeF_nonneg hmu_cont hmu_pos hp
      set C := M_g + (M_d + M_e) * (sF + 1) + 1
      have hC : 0 < C := by positivity
      set δ := ε / C
      have hδ : 0 < δ := div_pos hε hC
      obtain ⟨N1, hN1⟩ :=
        Filter.eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hF_unif δ hδ)
      obtain ⟨N2, hN2⟩ :=
        Filter.eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hG_unif δ hδ)
      refine ⟨max N1 N2, fun N hN ↦ ?_⟩
      rw [picardIter_succ_snd]
      rw [Real.dist_eq]
      have hbN := integral_gF_unitIcc_integrable hmu_cont hmu_pos hg_cont (hcont_all (N + 1)).1 hp
      have hbLim := integral_gF_unitIcc_integrable hmu_cont hmu_pos hg_cont hF_cont hp
      have hgN := integral_G_integrable hmu_cont hmu_pos hd_cont he_cont
        (hcont_all N).1 (hcont_all N).2 hp
      have hgLim := integral_G_integrable hmu_cont hmu_pos hd_cont he_cont hF_cont hG_cont hp
      have hχ0 := charStartChi0_mem_unitIcc hmu_cont hmu_pos hp
      have hpt1 : ∀ y ∈ uIoc (0 : ℝ) 1,
          ‖g (charStartChi0 mu p.1 p.2) y *
              (picardIter lam mu a d e f g B (N + 1)).1 (charStartChi0 mu p.1 p.2) 0 y -
            g (charStartChi0 mu p.1 p.2) y * F (charStartChi0 mu p.1 p.2) 0 y‖ ≤ M_g * δ := by
        intro y hy
        rw [uIoc_of_le zero_le_one] at hy
        have hy1 : y ∈ unitIcc := ⟨hy.1.le, hy.2⟩
        have hF_bd := hN1 (N + 1) (le_trans (le_max_left _ _) (Nat.le_trans hN (Nat.le_succ N)))
          ((charStartChi0 mu p.1 p.2, 0), y) ⟨left_edge_mem_triDomain hχ0, hy1⟩
        rw [dist_comm, Real.dist_eq] at hF_bd
        rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
        exact mul_le_mul (hg_bd (charStartChi0 mu p.1 p.2, y) ⟨hχ0, hy1⟩) hF_bd.le
          (abs_nonneg _) hM_g
      have hnorm1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt1
      rw [intervalIntegral.integral_sub hbN hbLim, Real.norm_eq_abs, sub_zero, abs_one,
        mul_one] at hnorm1
      have hpt2 : ∀ s ∈ uIoc 0 sF,
          ‖(d (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) *
              (picardIter lam mu a d e f g B N).2
                (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) +
            ∫ y in (0 : ℝ)..1,
              e (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) y *
                (picardIter lam mu a d e f g B N).1
                  (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) y) -
           (d (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) *
              G (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) +
            ∫ y in (0 : ℝ)..1,
              e (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) y *
                F (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) y)‖ ≤
          (M_d + M_e) * δ := by
        intro s hs
        rw [uIoc_of_le hsF_nn] at hs
        have hpair := charCurve_pair_mem_triDomain hmu_cont hmu_pos hp ⟨hs.1.le, hs.2⟩
        set χs := charCurveChi mu p.1 p.2 s
        set ζs := charCurveZeta mu p.1 p.2 s
        have hG_bd := hN2 N (le_trans (le_max_right _ _) hN) (χs, ζs) hpair
        rw [dist_comm, Real.dist_eq] at hG_bd
        have h1 : |d χs ζs * ((picardIter lam mu a d e f g B N).2 χs ζs - G χs ζs)| ≤
            M_d * δ := by
          rw [abs_mul]
          exact mul_le_mul (hd_bd (χs, ζs) hpair) hG_bd.le (abs_nonneg _) hM_d
        have hiN := integral_eF_unitIcc_integrable he_cont (hcont_all N).1 hpair
        have hiLim := integral_eF_unitIcc_integrable he_cont hF_cont hpair
        have he_pt : ∀ y ∈ uIoc (0 : ℝ) 1,
            ‖e χs ζs y * (picardIter lam mu a d e f g B N).1 χs ζs y -
              e χs ζs y * F χs ζs y‖ ≤ M_e * δ := by
          intro y hy
          rw [uIoc_of_le zero_le_one] at hy
          have hy1 : y ∈ unitIcc := ⟨hy.1.le, hy.2⟩
          have hF_bd := hN1 N (le_trans (le_max_left _ _) hN) ((χs, ζs), y) ⟨hpair, hy1⟩
          rw [dist_comm, Real.dist_eq] at hF_bd
          rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
          exact mul_le_mul (he_bd ((χs, ζs), y) ⟨hpair, hy1⟩) hF_bd.le (abs_nonneg _) hM_e
        have h2 := intervalIntegral.norm_integral_le_of_norm_le_const he_pt
        rw [intervalIntegral.integral_sub hiN hiLim, Real.norm_eq_abs, sub_zero, abs_one,
          mul_one] at h2
        have hsplit : (d χs ζs * (picardIter lam mu a d e f g B N).2 χs ζs +
              ∫ y in (0 : ℝ)..1, e χs ζs y * (picardIter lam mu a d e f g B N).1 χs ζs y) -
            (d χs ζs * G χs ζs + ∫ y in (0 : ℝ)..1, e χs ζs y * F χs ζs y) =
            d χs ζs * ((picardIter lam mu a d e f g B N).2 χs ζs - G χs ζs) +
            ((∫ y in (0 : ℝ)..1, e χs ζs y * (picardIter lam mu a d e f g B N).1 χs ζs y) -
              (∫ y in (0 : ℝ)..1, e χs ζs y * F χs ζs y)) := by ring
        rw [Real.norm_eq_abs, hsplit]
        exact (abs_add_le _ _).trans (by nlinarith)
      have hnorm2 := intervalIntegral.norm_integral_le_of_norm_le_const hpt2
      rw [intervalIntegral.integral_sub hgN hgLim, Real.norm_eq_abs, sub_zero,
        abs_of_nonneg hsF_nn] at hnorm2
      have hC_eq : C = M_g + (M_d + M_e) * (sF + 1) + 1 := rfl
      have hlt : M_g * δ + (M_d + M_e) * δ * sF < C * δ := by
        rw [hC_eq]; nlinarith [hM_g, hM_d, hM_e, hsF_nn, hδ]
      have hCδ : C * δ = ε := mul_div_cancel₀ ε hC.ne'
      rw [add_sub_add_comm]
      refine (abs_add_le _ _).trans_lt ?_
      dsimp only [sF] at hnorm2 hlt
      linarith
    exact tendsto_nhds_unique hlhs hrhs

private lemma lipschitzOnWith_of_contDiffOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : E → F} {s U : Set E}
    (hU : IsOpen U) (hs_sub : s ⊆ U) (hs_comp : IsCompact s) (hs_conv : Convex ℝ s)
    (hφ : ContDiffOn ℝ 1 φ U) :
    ∃ L : NNReal, LipschitzOnWith L φ s := by
  have hfd : ContinuousOn (fderivWithin ℝ φ U) U :=
    hφ.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl
  obtain ⟨C, hC⟩ := hs_comp.exists_bound_of_continuousOn (hfd.mono hs_sub)
  refine ⟨Real.toNNReal (max C 0),
    hs_conv.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le (f' := fderiv ℝ φ) ?_ ?_⟩
  · intro x hx
    exact ((hφ.differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds (hs_sub hx))).hasFDerivAt.hasFDerivWithinAt
  · intro x hx
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right C 0),
      ← fderivWithin_of_isOpen hU (hs_sub hx)]
    exact (hC x hx).trans (le_max_left C 0)

/-- **Theorem 3** of `arXiv:2307.13195v1` ($C^1$ speeds $\lambda, \mu$
form matching line 729): derives Lipschitz bounds from $C^1$ regularity on open neighborhoods of
$[0, 1]^2$ and $[0, 1]$, then constructs the jointly continuous solution $(F, G)$ via
`exists_continuous_genericKernelSolution`. -/
theorem exists_continuous_genericKernelSolution_of_contDiffOn
    {lam : ℝ → ℝ → ℝ} {mu : ℝ → ℝ}
    {Ulam : Set (ℝ × ℝ)} {Umu : Set ℝ}
    {a : ℝ → ℝ → ℝ → ℝ} {d : ℝ → ℝ → ℝ} {e : ℝ → ℝ → ℝ → ℝ}
    {f g : ℝ → ℝ → ℝ} {B : ℝ → ℝ → C(↥unitIcc, ℝ) →L[ℝ] C(↥unitIcc, ℝ)}
    (hUlam : IsOpen Ulam) (hUlam_sub : unitIcc ×ˢ unitIcc ⊆ Ulam)
    (hlam_c1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ lam p.1 p.2) Ulam)
    (hUmu : IsOpen Umu) (hUmu_sub : unitIcc ⊆ Umu)
    (hmu_c1 : ContDiffOn ℝ 1 mu Umu)
    (hlam_pos : ∀ p ∈ unitIcc ×ˢ unitIcc, 0 < lam p.1 p.2)
    (hmu_pos : ∀ x ∈ unitIcc, 0 < mu x)
    (ha_cont : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ a q.1.1 q.1.2 q.2) (triDomain ×ˢ unitIcc))
    (hd_cont : ContinuousOn (fun p : ℝ × ℝ ↦ d p.1 p.2) triDomain)
    (he_cont : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ e q.1.1 q.1.2 q.2) (triDomain ×ˢ unitIcc))
    (hf_cont : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (unitIcc ×ˢ unitIcc))
    (hg_cont : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (unitIcc ×ˢ unitIcc))
    (hB_cont : ContinuousOn (fun p : ℝ × ℝ ↦ B p.1 p.2) triDomain) :
    ∃ (F : ℝ → ℝ → ℝ → ℝ) (G : ℝ → ℝ → ℝ),
      ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ F q.1.1 q.1.2 q.2) (triDomain ×ˢ unitIcc) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2) triDomain ∧
      IsGenericKernelIntegralSolution lam mu a d e f g B F G := by
  obtain ⟨_, hlam_lip⟩ := lipschitzOnWith_of_contDiffOn hUlam hUlam_sub
    (isCompact_unitIcc.prod isCompact_unitIcc) (convex_unitIcc.prod convex_unitIcc) hlam_c1
  obtain ⟨_, hmu_lip⟩ := lipschitzOnWith_of_contDiffOn hUmu hUmu_sub
    isCompact_unitIcc convex_unitIcc hmu_c1
  exact exists_continuous_genericKernelSolution hlam_lip hmu_lip hlam_pos hmu_pos
    ha_cont hd_cont he_cont hf_cont hg_cont hB_cont

/-! ### 2. Specialization to the Scalar Backstepping Kernel Data (Section 4, Line 524) -/

private noncomputable def backsteppingBSlice (lam_x : ℝ → ℝ → ℝ) (θ3 : ℝ → ℝ → ℝ → ℝ)
    (hlam_x : ContinuousOn (fun p : ℝ × ℝ ↦ lam_x p.1 p.2) (unitIcc ×ˢ unitIcc))
    (hθ3 : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ θ3 p.1 p.2.1 p.2.2)
      (unitIcc ×ˢ unitIcc ×ˢ unitIcc))
    (ξ : ℝ) (hξ : ξ ∈ unitIcc) : C(↥unitIcc, ℝ) →L[ℝ] C(↥unitIcc, ℝ) := by
  classical
  have hMlx := (isCompact_unitIcc.prod isCompact_unitIcc).exists_bound_of_continuousOn hlam_x
  have hMth := (isCompact_unitIcc.prod (isCompact_unitIcc.prod
    isCompact_unitIcc)).exists_bound_of_continuousOn hθ3
  set Bl := max (Classical.choose hMlx) 0
  set Bt := max (Classical.choose hMth) 0
  have hBl : ∀ p ∈ unitIcc ×ˢ unitIcc, |lam_x p.1 p.2| ≤ Bl := fun p hp ↦
    (Classical.choose_spec hMlx p hp).trans (le_max_left _ _)
  have hBt : ∀ p ∈ unitIcc ×ˢ unitIcc ×ˢ unitIcc, |θ3 p.1 p.2.1 p.2.2| ≤ Bt := fun p hp ↦
    (Classical.choose_spec hMth p hp).trans (le_max_left _ _)
  have hslice_cont : ∀ φ : C(↥unitIcc, ℝ), Continuous (fun y : ↥unitIcc ↦
      lam_x ξ y.1 * φ y + ∫ η in (0 : ℝ)..1, θ3 ξ η y.1 * evalUnitIcc φ η) := fun φ ↦ by
    have h1 : Continuous (fun y : ↥unitIcc ↦ lam_x ξ y.1 * φ y) :=
      (hlam_x.comp_continuous (continuous_const.prodMk continuous_subtype_val)
        fun y ↦ ⟨hξ, y.2⟩).mul φ.continuous
    have hθ_ext : Continuous (fun q : ℝ × ℝ ↦
        θ3 ξ (picardUnitProj q.2) (picardUnitProj q.1) * evalUnitIcc φ q.2) :=
      (hθ3.comp_continuous (continuous_const.prodMk
        ((continuous_picardUnitProj.comp continuous_snd).prodMk
          (continuous_picardUnitProj.comp continuous_fst)))
        fun q ↦ ⟨hξ, picardUnitProj_mem q.2, picardUnitProj_mem q.1⟩).mul
        (continuous_evalUnitIcc.comp (continuous_const.prodMk continuous_snd))
    have hint_c : Continuous (fun r : ℝ ↦
        ∫ η in (0 : ℝ)..1, θ3 ξ (picardUnitProj η) (picardUnitProj r) * evalUnitIcc φ η) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (f := fun r η ↦ θ3 ξ (picardUnitProj η) (picardUnitProj r) * evalUnitIcc φ η)
        hθ_ext continuous_const
    have hint_sub : Continuous (fun y : ↥unitIcc ↦
        ∫ η in (0 : ℝ)..1, θ3 ξ η y.1 * evalUnitIcc φ η) := by
      refine (hint_c.comp continuous_subtype_val).congr fun y ↦ ?_
      refine intervalIntegral.integral_congr fun η hη ↦ ?_
      rw [uIcc_of_le zero_le_one] at hη
      rw [picardUnitProj_of_mem hη, picardUnitProj_of_mem y.2]
    exact h1.add hint_sub
  let L : C(↥unitIcc, ℝ) →ₗ[ℝ] C(↥unitIcc, ℝ) :=
    { toFun := fun φ ↦ ⟨fun y ↦
        lam_x ξ y.1 * φ y + ∫ η in (0 : ℝ)..1, θ3 ξ η y.1 * evalUnitIcc φ η, hslice_cont φ⟩
      map_add' := fun φ ψ ↦ by
        ext y
        have hiφ : IntervalIntegrable (fun η ↦ θ3 ξ η y.1 * evalUnitIcc φ η) volume 0 1 := by
          have hc : ContinuousOn (fun η ↦ θ3 ξ η y.1 * evalUnitIcc φ η) unitIcc :=
            (hθ3.comp (continuousOn_const.prodMk (continuousOn_id.prodMk continuousOn_const))
              fun η hη ↦ ⟨hξ, hη, y.2⟩).mul
              (continuous_evalUnitIcc.comp (continuous_const.prodMk continuous_id)).continuousOn
          exact hc.intervalIntegrable_of_Icc zero_le_one
        have hiψ : IntervalIntegrable (fun η ↦ θ3 ξ η y.1 * evalUnitIcc ψ η) volume 0 1 := by
          have hc : ContinuousOn (fun η ↦ θ3 ξ η y.1 * evalUnitIcc ψ η) unitIcc :=
            (hθ3.comp (continuousOn_const.prodMk (continuousOn_id.prodMk continuousOn_const))
              fun η hη ↦ ⟨hξ, hη, y.2⟩).mul
              (continuous_evalUnitIcc.comp (continuous_const.prodMk continuous_id)).continuousOn
          exact hc.intervalIntegrable_of_Icc zero_le_one
        simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, evalUnitIcc_add, mul_add]
        rw [intervalIntegral.integral_add hiφ hiψ]
        ring
      map_smul' := fun c φ ↦ by
        ext y
        simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul, evalUnitIcc_smul,
          RingHom.id_apply]
        have hmul : (fun η ↦ θ3 ξ η y.1 * (c * evalUnitIcc φ η)) =
            fun η ↦ c * (θ3 ξ η y.1 * evalUnitIcc φ η) := by ext η; ring
        rw [hmul, intervalIntegral.integral_const_mul]
        ring }
  exact L.mkContinuous (Bl + Bt) fun φ ↦ by
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro y
    have hpt : ∀ η ∈ uIoc (0 : ℝ) 1, ‖θ3 ξ η y.1 * evalUnitIcc φ η‖ ≤ Bt * ‖φ‖ := fun η hη ↦ by
      rw [uIoc_of_le zero_le_one] at hη
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hBt (ξ, η, y.1) ⟨hξ, ⟨hη.1.le, hη.2⟩, y.2⟩) (abs_evalUnitIcc_le φ η)
        (abs_nonneg _) (le_max_right _ _)
    have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hint_bd
    have h1 : |lam_x ξ y.1 * φ y| ≤ Bl * ‖φ‖ := by
      rw [abs_mul]
      exact mul_le_mul (hBl (ξ, y.1) ⟨hξ, y.2⟩)
        (Real.norm_eq_abs _ ▸ ContinuousMap.norm_coe_le_norm φ y) (abs_nonneg _) (le_max_right _ _)
    change ‖lam_x ξ y.1 * φ y + ∫ η in (0 : ℝ)..1, θ3 ξ η y.1 * evalUnitIcc φ η‖ ≤
      (Bl + Bt) * ‖φ‖
    rw [Real.norm_eq_abs]
    exact (abs_add_le _ _).trans (by nlinarith)

/-- The continuous operator-valued coefficient $\boldsymbol{B}(x, \xi) = \boldsymbol{L}'(\xi) +
\boldsymbol{\Theta}^t(\xi)$ on $C([0, 1], \mathbb{R})$ (`arXiv:2307.13195v1`, Section 4,
line 524). -/
noncomputable def backsteppingB (lam_x : ℝ → ℝ → ℝ) (θ3 : ℝ → ℝ → ℝ → ℝ)
    (hlam_x : ContinuousOn (fun p : ℝ × ℝ ↦ lam_x p.1 p.2) (unitIcc ×ˢ unitIcc))
    (hθ3 : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ θ3 p.1 p.2.1 p.2.2)
      (unitIcc ×ˢ unitIcc ×ˢ unitIcc))
    (_x ξ : ℝ) : C(↥unitIcc, ℝ) →L[ℝ] C(↥unitIcc, ℝ) := by
  classical
  exact if hξ : ξ ∈ unitIcc then backsteppingBSlice lam_x θ3 hlam_x hθ3 ξ hξ else 0

theorem backsteppingB_apply (lam_x : ℝ → ℝ → ℝ) (θ3 : ℝ → ℝ → ℝ → ℝ)
    (hlam_x : ContinuousOn (fun p : ℝ × ℝ ↦ lam_x p.1 p.2) (unitIcc ×ˢ unitIcc))
    (hθ3 : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ θ3 p.1 p.2.1 p.2.2)
      (unitIcc ×ˢ unitIcc ×ˢ unitIcc))
    {x ξ : ℝ} (hξ : ξ ∈ unitIcc) (φ : C(↥unitIcc, ℝ)) (y : ↥unitIcc) :
    backsteppingB lam_x θ3 hlam_x hθ3 x ξ φ y =
      lam_x ξ y.1 * φ y + ∫ η in (0 : ℝ)..1, θ3 ξ η y.1 * evalUnitIcc φ η := by
  classical
  rw [backsteppingB, dite_eq_left hξ]
  rfl

/-- Continuity of $(x, \xi) \mapsto \boldsymbol{B}(x, \xi)$ in the sup-norm operator topology on
$\mathcal{T}$ (`arXiv:2307.13195v1`, Section 4, line 524). -/
theorem backsteppingB_cont (lam_x : ℝ → ℝ → ℝ) (θ3 : ℝ → ℝ → ℝ → ℝ)
    (hlam_x : ContinuousOn (fun p : ℝ × ℝ ↦ lam_x p.1 p.2) (unitIcc ×ˢ unitIcc))
    (hθ3 : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ θ3 p.1 p.2.1 p.2.2)
      (unitIcc ×ˢ unitIcc ×ˢ unitIcc)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ backsteppingB lam_x θ3 hlam_x hθ3 p.1 p.2) triDomain := by
  rw [Metric.continuousOn_iff]
  intro p₀ hp₀ ε hε
  have hunif_lx := (isCompact_unitIcc.prod isCompact_unitIcc).uniformContinuousOn_of_continuous
    hlam_x
  have hunif_th := (isCompact_unitIcc.prod (isCompact_unitIcc.prod
    isCompact_unitIcc)).uniformContinuousOn_of_continuous hθ3
  obtain ⟨δ1, hδ1, hδ1_u⟩ := Metric.uniformContinuousOn_iff.1 hunif_lx (ε / 4) (by positivity)
  obtain ⟨δ2, hδ2, hδ2_u⟩ := Metric.uniformContinuousOn_iff.1 hunif_th (ε / 4) (by positivity)
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun p hp hdist ↦ ?_⟩
  rw [dist_eq_norm]
  have hp_ξ : p.2 ∈ unitIcc := (triDomain_subset_prod hp).2
  have hp₀_ξ : p₀.2 ∈ unitIcc := (triDomain_subset_prod hp₀).2
  have hξ_d1 : dist p.2 p₀.2 < δ1 := by
    rw [Prod.dist_eq, max_lt_iff] at hdist
    exact hdist.2.trans_le (min_le_left _ _)
  have hξ_d2 : dist p.2 p₀.2 < δ2 := by
    rw [Prod.dist_eq, max_lt_iff] at hdist
    exact hdist.2.trans_le (min_le_right _ _)
  refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun φ ↦ ?_).trans_lt
    (by linarith : ε / 4 + ε / 4 < ε)
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro y
  rw [sub_apply, ContinuousMap.sub_apply,
    backsteppingB_apply lam_x θ3 hlam_x hθ3 hp_ξ φ y,
    backsteppingB_apply lam_x θ3 hlam_x hθ3 hp₀_ξ φ y]
  have hi_p : IntervalIntegrable (fun η ↦ θ3 p.2 η y.1 * evalUnitIcc φ η) volume 0 1 := by
    have hc : ContinuousOn (fun η ↦ θ3 p.2 η y.1 * evalUnitIcc φ η) unitIcc :=
      (hθ3.comp (continuousOn_const.prodMk (continuousOn_id.prodMk continuousOn_const))
        fun η hη ↦ ⟨hp_ξ, hη, y.2⟩).mul
        (continuous_evalUnitIcc.comp (continuous_const.prodMk continuous_id)).continuousOn
    exact hc.intervalIntegrable_of_Icc zero_le_one
  have hi_p₀ : IntervalIntegrable (fun η ↦ θ3 p₀.2 η y.1 * evalUnitIcc φ η) volume 0 1 := by
    have hc : ContinuousOn (fun η ↦ θ3 p₀.2 η y.1 * evalUnitIcc φ η) unitIcc :=
      (hθ3.comp (continuousOn_const.prodMk (continuousOn_id.prodMk continuousOn_const))
        fun η hη ↦ ⟨hp₀_ξ, hη, y.2⟩).mul
        (continuous_evalUnitIcc.comp (continuous_const.prodMk continuous_id)).continuousOn
    exact hc.intervalIntegrable_of_Icc zero_le_one
  have hsplit : (lam_x p.2 y.1 * φ y + ∫ η in (0 : ℝ)..1, θ3 p.2 η y.1 * evalUnitIcc φ η) -
      (lam_x p₀.2 y.1 * φ y + ∫ η in (0 : ℝ)..1, θ3 p₀.2 η y.1 * evalUnitIcc φ η) =
      (lam_x p.2 y.1 - lam_x p₀.2 y.1) * φ y +
        ∫ η in (0 : ℝ)..1, (θ3 p.2 η y.1 - θ3 p₀.2 η y.1) * evalUnitIcc φ η := by
    rw [add_sub_add_comm, ← intervalIntegral.integral_sub hi_p hi_p₀]
    have hcongr : (∫ η in (0 : ℝ)..1,
        (θ3 p.2 η y.1 * evalUnitIcc φ η - θ3 p₀.2 η y.1 * evalUnitIcc φ η)) =
        ∫ η in (0 : ℝ)..1, (θ3 p.2 η y.1 - θ3 p₀.2 η y.1) * evalUnitIcc φ η :=
      intervalIntegral.integral_congr fun η _ ↦ by ring
    rw [← hcongr]
    ring
  rw [hsplit, Real.norm_eq_abs]
  have h1 : |(lam_x p.2 y.1 - lam_x p₀.2 y.1) * φ y| ≤ (ε / 4) * ‖φ‖ := by
    have hd : dist (p.2, y.1) (p₀.2, y.1) < δ1 := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact hξ_d1
    have hl := (Real.dist_eq _ _ ▸ hδ1_u (p.2, y.1) ⟨hp_ξ, y.2⟩ (p₀.2, y.1) ⟨hp₀_ξ, y.2⟩ hd).le
    rw [abs_mul]
    exact mul_le_mul hl (Real.norm_eq_abs _ ▸ ContinuousMap.norm_coe_le_norm φ y)
      (abs_nonneg _) (by positivity)
  have hpt : ∀ η ∈ uIoc (0 : ℝ) 1,
      ‖(θ3 p.2 η y.1 - θ3 p₀.2 η y.1) * evalUnitIcc φ η‖ ≤ (ε / 4) * ‖φ‖ := fun η hη ↦ by
    rw [uIoc_of_le zero_le_one] at hη
    have hη1 : η ∈ unitIcc := ⟨hη.1.le, hη.2⟩
    have hd : dist (p.2, η, y.1) (p₀.2, η, y.1) < δ2 := by
      simp [Prod.dist_eq, hξ_d2]
    have ht := (Real.dist_eq _ _ ▸
      hδ2_u (p.2, η, y.1) ⟨hp_ξ, hη1, y.2⟩ (p₀.2, η, y.1) ⟨hp₀_ξ, hη1, y.2⟩ hd).le
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ht (abs_evalUnitIcc_le φ η) (abs_nonneg _) (by positivity)
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at h2
  exact (abs_add_le _ _).trans (by nlinarith)

/-- Existence of a jointly continuous characteristic integral solution $(k, \tilde{k})$ for the
backstepping kernel data of Section 4 (line 524) under Lipschitz transport speeds $\lambda, \mu$. -/
theorem exists_continuous_backsteppingKernel
    {lam lam_x W Xi : ℝ → ℝ → ℝ} {θ3 : ℝ → ℝ → ℝ → ℝ}
    {mu mu_deriv q : ℝ → ℝ} {L_lam L_mu : NNReal}
    (hlam_lip : LipschitzOnWith L_lam (fun p : ℝ × ℝ ↦ lam p.1 p.2) (unitIcc ×ˢ unitIcc))
    (hmu_lip : LipschitzOnWith L_mu mu unitIcc)
    (hlam_pos : ∀ p ∈ unitIcc ×ˢ unitIcc, 0 < lam p.1 p.2)
    (hmu_pos : ∀ x ∈ unitIcc, 0 < mu x)
    (hlam_x_cont : ContinuousOn (fun p : ℝ × ℝ ↦ lam_x p.1 p.2) (unitIcc ×ˢ unitIcc))
    (hW_cont : ContinuousOn (fun p : ℝ × ℝ ↦ W p.1 p.2) (unitIcc ×ˢ unitIcc))
    (hXi_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Xi p.1 p.2) (unitIcc ×ˢ unitIcc))
    (hθ3_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ θ3 p.1 p.2.1 p.2.2)
      (unitIcc ×ˢ unitIcc ×ˢ unitIcc))
    (hmu_deriv_cont : ContinuousOn mu_deriv unitIcc)
    (hq_cont : ContinuousOn q unitIcc) :
    ∃ (k : ℝ → ℝ → ℝ → ℝ) (kTilde : ℝ → ℝ → ℝ),
      ContinuousOn (fun q3 : (ℝ × ℝ) × ℝ ↦ k q3.1.1 q3.1.2 q3.2) (triDomain ×ˢ unitIcc) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ kTilde p.1 p.2) triDomain ∧
      IsGenericKernelIntegralSolution lam mu
        (fun _ ξ y ↦ Xi ξ y) (fun _ ξ ↦ -mu_deriv ξ) (fun _ ξ y ↦ W ξ y)
        (fun x y ↦ -Xi x y / (lam x y + mu x)) (fun _ y ↦ (1 / mu 0) * q y * lam 0 y)
        (backsteppingB lam_x θ3 hlam_x_cont hθ3_cont) k kTilde := by
  have ha_c : ContinuousOn (fun r : (ℝ × ℝ) × ℝ ↦ Xi r.1.2 r.2) (triDomain ×ˢ unitIcc) :=
    hXi_cont.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd).continuousOn
      fun r hr ↦ ⟨(triDomain_subset_prod hr.1).2, hr.2⟩
  have hd_c : ContinuousOn (fun p : ℝ × ℝ ↦ -mu_deriv p.2) triDomain :=
    (hmu_deriv_cont.comp continuous_snd.continuousOn fun p hp ↦
      (triDomain_subset_prod hp).2).neg
  have he_c : ContinuousOn (fun r : (ℝ × ℝ) × ℝ ↦ W r.1.2 r.2) (triDomain ×ˢ unitIcc) :=
    hW_cont.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd).continuousOn
      fun r hr ↦ ⟨(triDomain_subset_prod hr.1).2, hr.2⟩
  have hf_c : ContinuousOn (fun p : ℝ × ℝ ↦ -Xi p.1 p.2 / (lam p.1 p.2 + mu p.1))
      (unitIcc ×ˢ unitIcc) := by
    have hden : ContinuousOn (fun p : ℝ × ℝ ↦ lam p.1 p.2 + mu p.1) (unitIcc ×ˢ unitIcc) :=
      hlam_lip.continuousOn.add
        (hmu_lip.continuousOn.comp continuous_fst.continuousOn fun p hp ↦ hp.1)
    exact hXi_cont.neg.div hden fun p hp ↦ (add_pos (hlam_pos p hp) (hmu_pos p.1 hp.1)).ne'
  have hg_c : ContinuousOn (fun p : ℝ × ℝ ↦ (1 / mu 0) * q p.2 * lam 0 p.2)
      (unitIcc ×ˢ unitIcc) :=
    (continuousOn_const.mul
      (hq_cont.comp (continuous_snd (X := ℝ) (Y := ℝ)).continuousOn
        fun _ (hp : _ ∈ unitIcc ×ˢ unitIcc) ↦ hp.2)).mul
      (hlam_lip.continuousOn.comp
        ((continuous_const (y := (0 : ℝ))).prodMk continuous_snd).continuousOn
        fun _ (hp : _ ∈ unitIcc ×ˢ unitIcc) ↦ ⟨zero_mem_unitIcc, hp.2⟩)
  exact exists_continuous_genericKernelSolution hlam_lip hmu_lip hlam_pos hmu_pos
    ha_c hd_c he_c hf_c hg_c (backsteppingB_cont lam_x θ3 hlam_x_cont hθ3_cont)

/-- Existence of a jointly continuous characteristic integral solution $(k, \tilde{k})$ for the
backstepping kernel data of Section 4 (line 524) under $C^1$ transport speeds $\lambda, \mu$ on
open neighborhoods of $[0, 1]^2$ and $[0, 1]$. -/
theorem exists_continuous_backsteppingKernel_of_contDiffOn
    {lam lam_x W Xi : ℝ → ℝ → ℝ} {θ3 : ℝ → ℝ → ℝ → ℝ}
    {mu mu_deriv q : ℝ → ℝ} {Ulam : Set (ℝ × ℝ)} {Umu : Set ℝ}
    (hUlam : IsOpen Ulam) (hUlam_sub : unitIcc ×ˢ unitIcc ⊆ Ulam)
    (hlam_c1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ lam p.1 p.2) Ulam)
    (hUmu : IsOpen Umu) (hUmu_sub : unitIcc ⊆ Umu)
    (hmu_c1 : ContDiffOn ℝ 1 mu Umu)
    (hlam_pos : ∀ p ∈ unitIcc ×ˢ unitIcc, 0 < lam p.1 p.2)
    (hmu_pos : ∀ x ∈ unitIcc, 0 < mu x)
    (hlam_x_cont : ContinuousOn (fun p : ℝ × ℝ ↦ lam_x p.1 p.2) (unitIcc ×ˢ unitIcc))
    (hW_cont : ContinuousOn (fun p : ℝ × ℝ ↦ W p.1 p.2) (unitIcc ×ˢ unitIcc))
    (hXi_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Xi p.1 p.2) (unitIcc ×ˢ unitIcc))
    (hθ3_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ θ3 p.1 p.2.1 p.2.2)
      (unitIcc ×ˢ unitIcc ×ˢ unitIcc))
    (hmu_deriv_cont : ContinuousOn mu_deriv unitIcc)
    (hq_cont : ContinuousOn q unitIcc) :
    ∃ (k : ℝ → ℝ → ℝ → ℝ) (kTilde : ℝ → ℝ → ℝ),
      ContinuousOn (fun q3 : (ℝ × ℝ) × ℝ ↦ k q3.1.1 q3.1.2 q3.2) (triDomain ×ˢ unitIcc) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ kTilde p.1 p.2) triDomain ∧
      IsGenericKernelIntegralSolution lam mu
        (fun _ ξ y ↦ Xi ξ y) (fun _ ξ ↦ -mu_deriv ξ) (fun _ ξ y ↦ W ξ y)
        (fun x y ↦ -Xi x y / (lam x y + mu x)) (fun _ y ↦ (1 / mu 0) * q y * lam 0 y)
        (backsteppingB lam_x θ3 hlam_x_cont hθ3_cont) k kTilde := by
  obtain ⟨_, hlam_lip⟩ := lipschitzOnWith_of_contDiffOn hUlam hUlam_sub
    (isCompact_unitIcc.prod isCompact_unitIcc) (convex_unitIcc.prod convex_unitIcc) hlam_c1
  obtain ⟨_, hmu_lip⟩ := lipschitzOnWith_of_contDiffOn hUmu hUmu_sub
    isCompact_unitIcc convex_unitIcc hmu_c1
  exact exists_continuous_backsteppingKernel hlam_lip hmu_lip hlam_pos hmu_pos
    hlam_x_cont hW_cont hXi_cont hθ3_cont hmu_deriv_cont hq_cont

end Papers.arxiv_2307_13195
