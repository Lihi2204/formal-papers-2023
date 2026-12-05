module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Svante Janson, "On a central limit theorem in renewal theory", arXiv:2305.13229,
https://arxiv.org/abs/2305.13229. Original paper copyright (c) 2023 Svante Janson, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv-2305.13229/README.md. -/

public import PaperLib.Probability.Tightness
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2305_13229.Basic

import PaperLib.Probability.CentralLimitTheorem.AnscombeRenyi
import PaperLib.Probability.Renewal.KeyRenewal
import PaperLib.Probability.Renewal.StoppedWalk
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Regenerative Central Limit Theorem (`arXiv:2305.13229`, Theorem 1.4 & Section 2)

This module formalizes Section 2 and Theorem 1.4 of Svante Janson, *On a central limit theorem in
renewal theory* (`main.tex`, `arXiv:2305.13229v1`).

1. **Remark 2.1 (`\label{Rgap}`)**: for any i.i.d. real sequence $Y_n$, $Y_n / \sqrt{n} \to 0$
   almost surely if and only if $\mathbb{E}[Y_0^2] < \infty$ (`MemLp (Y 0) 2 P`), explaining why
   Serfozo's attempted a.s. argument requires finite second moments whereas Lemma 2.2 yields
   $Y_{N(t)} / \sqrt{t} \to 0$ in probability without second moments
   (`ae_tendsto_div_sqrt_zero_iff_memLp_two`).
2. **Lemma 2.2 (`\label{L1}`)**: for i.i.d. interarrival-mark pairs $(T_n, Y_n)$ with
   $P(T_0 = 0) < 1$ and $\mathbb{E}[T_0] < \infty$, the renewal-indexed mark family
   $\{Y_{N(t)} : t \ge 0\}$ (0-indexed; paper $Y_{N(t)+1}$) is tight on $\mathbb{R}_{\ge 0}$, and
   consequently $\delta(t) Y_{N(t)} \to 0$ in probability as $t \to \infty$ for every deterministic
   scaling $\delta(t) \to 0$. The proof treats both the lattice (arithmetic) and non-lattice cases
   via the key renewal theorem (`PaperLib.Probability.Renewal.KeyRenewal`) and dominated
   convergence.
3. **Theorem 1.4 (`\label{T1}`, Regenerative Central Limit Theorem)**: for any càdlàg process $Z$
   with regenerative increments over $\xi$ (`HasRegenerativeIncrements Z ξ P`) having finite mean
   interarrival time $\mu = \mathbb{E}[\xi_0]$ and $L^2$ centered first-cycle increment
   $Z(\xi_0) - a \xi_0$ where $a = \mathbb{E}[Z(\xi_0)] / \mu$ (including the degenerate case
   $\sigma^2 = \mathrm{Var}[Z(\xi_0) - a \xi_0] = 0$, where $N(0, 0) = \delta_0$),
   $$(Z(t) - a t) / \sqrt{t} \xrightarrow{d} N(0, \sigma^2 / \mu) \qquad \text{as } t \to \infty.$$
   The proof combines the filter-indexed Anscombe–Rényi CLT
   (`tendstoInDistribution_inv_sqrt_stopped_sum_sub_filter`), Lemma 2.2 applied to
   $Y_n = M_n + |a| \xi_n$ with $\delta(t) = t^{-1/2}$, and Cramér–Slutsky
   (`tendstoInDistribution_of_tendsto_measure_dist_ge`). We also provide a real-time (`t : ℝ`)
   formulation and a concrete non-degenerate witness via `HasRegenerativeIncrements.exists_witness`.

## Main declarations

* **Remark 2.1 (`\label{Rgap}`)**:
  `Papers.«arxiv-2305.13229».ae_tendsto_div_sqrt_zero_iff_memLp_two`.
* **Lemma 2.2 (`\label{L1}`)**:
  `Papers.«arxiv-2305.13229».exists_pos_forall_measureReal_abs_eval_renewalCountNat_gt_lt`,
  `Papers.«arxiv-2305.13229».isTightFamily_eval_renewalCountNat`,
  `Papers.«arxiv-2305.13229».tendstoInMeasure_mul_eval_renewalCountNat_zero`,
  `Papers.«arxiv-2305.13229».tendsto_measureReal_abs_mul_eval_renewalCountNat_ge_zero`.
* **Theorem 1.4 (`\label{T1}`) and witness**:
  `Papers.«arxiv-2305.13229».HasRegenerativeIncrements.tendstoInDistribution_sub_mul_div_sqrt`,
  `Papers.«arxiv-2305.13229».HasRegenerativeIncrements.tendstoInDistribution_sub_mul_div_sqrt_real`,
  `Papers.«arxiv-2305.13229».HasRegenerativeIncrements.exists_clt_witness`.

## Source correspondence

All references point to `main.tex` (`arXiv:2305.13229v1`):
* Remark `\label{Rgap}` (`main.tex` lines 1030–1047):
  `ae_tendsto_div_sqrt_zero_iff_memLp_two`.
* Lemma `\label{L1}` and equation `\label{l1}` (`main.tex` lines 1059–1164):
  `exists_pos_forall_measureReal_abs_eval_renewalCountNat_gt_lt`,
  `isTightFamily_eval_renewalCountNat`, `tendstoInMeasure_mul_eval_renewalCountNat_zero`,
  `tendsto_measureReal_abs_mul_eval_renewalCountNat_ge_zero`.
* Theorem `\label{T1}` (`\label{t1}`), degenerate remark ($\sigma^2 = 0$), and Section `\label{Spf}`
  proof (`\label{b1}`–`\label{b7}`, `main.tex` lines 881–1014):
  `HasRegenerativeIncrements.tendstoInDistribution_sub_mul_div_sqrt`,
  `HasRegenerativeIncrements.tendstoInDistribution_sub_mul_div_sqrt_real`,
  `HasRegenerativeIncrements.exists_clt_witness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_13229

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 0. Remark 2.1 (`\label{Rgap}`): Square-Root Almost-Sure Decay vs. Second Moment -/

/-- **Remark 2.1 (`\label{Rgap}`, square-root Borel–Cantelli equivalence)**: for an i.i.d. sequence
`Y : ℕ → Ω → ℝ` under a probability measure `P`, `Y n ω / √n → 0` almost surely as `n → ∞` if
and only if `Y 0 ∈ L²(P)` (`MemLp (Y 0) 2 P`). -/
theorem ae_tendsto_div_sqrt_zero_iff_memLp_two
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} (hindep : iIndepFun Y P) (hid : ∀ n, IdentDistrib (Y n) (Y 0) P P) :
    (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ Y n ω / √(n : ℝ)) atTop (𝓝 0)) ↔ MemLp (Y 0) 2 P := by
  have hsq_meas : Measurable (fun x : ℝ ↦ x ^ 2) := (continuous_pow 2).measurable
  have hX_indep : iIndepFun (fun n ω ↦ (Y n ω) ^ 2) P :=
    hindep.comp (fun _ x ↦ x ^ 2) (fun _ ↦ hsq_meas)
  have hX_id : ∀ n, IdentDistrib (fun ω ↦ (Y n ω) ^ 2) (fun ω ↦ (Y 0 ω) ^ 2) P P :=
    fun n ↦ (hid n).comp hsq_meas
  have hpt : ∀ ω,
      Tendsto (fun n : ℕ ↦ Y n ω / √(n : ℝ)) atTop (𝓝 0) ↔
        Tendsto (fun n : ℕ ↦ (Y n ω) ^ 2 / (n : ℝ)) atTop (𝓝 0) := fun ω ↦ by
    constructor
    · intro h
      simpa only [zero_pow two_ne_zero, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)] using h.pow 2
    · intro h
      have hsqrt : Tendsto (fun n : ℕ ↦ √((Y n ω) ^ 2 / (n : ℝ))) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp h
      have habs : Tendsto (fun n : ℕ ↦ ‖Y n ω / √(n : ℝ)‖) atTop (𝓝 0) :=
        hsqrt.congr fun n ↦ by
          rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs, Real.norm_eq_abs, abs_div,
            abs_of_nonneg (Real.sqrt_nonneg _)]
      exact tendsto_zero_iff_norm_tendsto_zero.mpr habs
  simp_rw [hpt]
  exact (ProbabilityTheory.ae_tendsto_div_nat_zero_iff_integrable hX_indep hX_id).trans
    (memLp_two_iff_integrable_sq (hid 0).aestronglyMeasurable_fst).symm

/-! ### 1. Lemma 2.2 (`\label{L1}`): Tightness and Vanishing Rescalings of Renewal-Indexed Marks -/

section Lemma2_2

private lemma integrableOn_Ioi_measureReal_gt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T₀ : Ω → ℝ≥0} (hT₀ : Measurable T₀)
    (hT_int : Integrable (fun ω ↦ (T₀ ω : ℝ)) P) :
    IntegrableOn (fun x : ℝ ↦ P.real {ω | x.toNNReal < T₀ ω}) (Ioi (0 : ℝ)) := by
  have hanti : Antitone (fun s : ℝ≥0 ↦ P.real {ω | s < T₀ ω}) := fun s₁ s₂ hs ↦
    measureReal_mono fun _ hω ↦ hs.trans_lt hω
  have hmeas : Measurable (fun x : ℝ ↦ P.real {ω | x.toNNReal < T₀ ω}) :=
    hanti.measurable.comp measurable_real_toNNReal
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hcongr :
      ∫⁻ x in Ioi (0 : ℝ), ‖P.real {ω | x.toNNReal < T₀ ω}‖ₑ =
        ∫⁻ x in Ioi (0 : ℝ), P {ω | x < (T₀ ω : ℝ)} := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    rw [← ofReal_norm, Real.norm_of_nonneg measureReal_nonneg, ofReal_measureReal]
    congr 1; ext ω
    simp only [mem_ofPred_eq, ← NNReal.coe_lt_coe, Real.coe_toNNReal x hx.le]
  rw [hcongr, ← lintegral_eq_lintegral_meas_lt P
    (Eventually.of_forall fun ω ↦ NNReal.coe_nonneg (T₀ ω)) hT₀.coe_nnreal_real.aemeasurable]
  exact hT_int.lintegral_lt_top

private lemma tendsto_measureReal_gt_and_abs_gt_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T₀ : Ω → ℝ≥0} {Y₀ : Ω → ℝ}
    (hT₀ : Measurable T₀) (hY₀ : Measurable Y₀) (s : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ P.real {ω | s < T₀ ω ∧ (n : ℝ) < |Y₀ ω|}) atTop (𝓝 0) := by
  have hmeas (n : ℕ) : NullMeasurableSet {ω | s < T₀ ω ∧ (n : ℝ) < |Y₀ ω|} P :=
    ((measurableSet_lt measurable_const hT₀).inter
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp hY₀))).nullMeasurableSet
  have hanti : Antitone (fun n : ℕ ↦ {ω | s < T₀ ω ∧ (n : ℝ) < |Y₀ ω|}) :=
    fun m n hmn _ hω ↦ ⟨hω.1, lt_of_le_of_lt (Nat.cast_le.mpr hmn) hω.2⟩
  have hinter : (⋂ n : ℕ, {ω | s < T₀ ω ∧ (n : ℝ) < |Y₀ ω|}) = ∅ := by
    ext ω; simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall]
    obtain ⟨n, hn⟩ := exists_nat_ge |Y₀ ω|
    exact ⟨n, fun h ↦ not_lt_of_ge hn h.2⟩
  have htend : Tendsto (fun n : ℕ ↦ P {ω | s < T₀ ω ∧ (n : ℝ) < |Y₀ ω|}) atTop (𝓝 0) := by
    simpa [Function.comp_def, hinter] using
      tendsto_measure_iInter_atTop hmeas hanti ⟨0, measure_ne_top P _⟩
  simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend

private lemma exists_pos_eventually_measureReal_abs_eval_renewalCountNat_gt_lt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ≥0} {Y : ℕ → Ω → ℝ}
    (hT : ∀ n, Measurable (T n)) (hY : ∀ n, Measurable (Y n))
    (hindep : iIndepFun (fun n ω ↦ (T n ω, Y n ω)) P)
    (hid : ∀ n, IdentDistrib (fun ω ↦ (T n ω, Y n ω)) (fun ω ↦ (T 0 ω, Y 0 ω)) P P)
    (hzero : P {ω | T 0 ω = 0} < 1)
    (hT_int : Integrable (fun ω ↦ (T 0 ω : ℝ)) P)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c > (0 : ℝ), ∀ᶠ t : ℝ≥0 in atTop,
      P.real {ω | c < |Y (renewalCountNat T t ω) ω|} < ε := by
  have := hindep.isProbabilityMeasure
  let F : Measure ℝ≥0 := P.map (T 0)
  have hF0 : F {0} < 1 := by
    simpa only [F, Measure.map_apply (hT 0) (measurableSet_singleton 0), preimage_singleton]
      using hzero
  have h_abs_meas : ∀ n, Measurable (fun ω ↦ |Y n ω|) :=
    fun n ↦ continuous_abs.measurable.comp (hY n)
  have h_pair_meas : Measurable (fun p : ℝ≥0 × ℝ ↦ (p.1, |p.2|)) :=
    measurable_fst.prodMk (continuous_abs.measurable.comp measurable_snd)
  have h_abs_indep : iIndepFun (fun n ω ↦ (T n ω, |Y n ω|)) P :=
    hindep.comp (fun _ p ↦ (p.1, |p.2|)) (fun _ ↦ h_pair_meas)
  have h_abs_id : ∀ n, IdentDistrib (fun ω ↦ (T n ω, |Y n ω|)) (fun ω ↦ (T 0 ω, |Y 0 ω|)) P P :=
    fun n ↦ (hid n).comp h_pair_meas
  let h : ℝ → ℝ≥0 → ℝ := fun c s ↦ P.real {ω | s < T 0 ω ∧ c < |Y 0 ω|}
  let g : ℝ≥0 → ℝ := fun s ↦ P.real {ω | s < T 0 ω}
  have hconv_eq (c : ℝ) (t : ℝ≥0) :
      P.real {ω | c < |Y (renewalCountNat T t ω) ω|} = renewalConv (h c) F.renewalMeasure t :=
    measureReal_renewalCountNat_gt_eq_renewalConv hT h_abs_meas h_abs_indep h_abs_id hzero c t
  have hh_anti (c : ℝ) : Antitone (h c) := fun s₁ s₂ hs ↦
    measureReal_mono fun _ hω ↦ ⟨hs.trans_lt hω.1, hω.2⟩
  have hh_nn (c : ℝ) (s : ℝ≥0) : 0 ≤ h c s := measureReal_nonneg
  have hh_le_g (c : ℝ) (s : ℝ≥0) : h c s ≤ g s := measureReal_mono fun _ hω ↦ hω.1
  have hg_anti : Antitone g := fun s₁ s₂ hs ↦ measureReal_mono fun _ hω ↦ hs.trans_lt hω
  have hg_nn (s : ℝ≥0) : 0 ≤ g s := measureReal_nonneg
  have hg_int : IntegrableOn (fun x : ℝ ↦ g x.toNNReal) (Ioi (0 : ℝ)) :=
    integrableOn_Ioi_measureReal_gt (hT 0) hT_int
  have hh_int (c : ℝ) : IntegrableOn (fun x : ℝ ↦ h c x.toNNReal) (Ioi (0 : ℝ)) :=
    hg_int.mono' ((hh_anti c).measurable.comp measurable_real_toNNReal).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (hh_nn c x.toNNReal)]; exact hh_le_g c x.toNNReal)
  have hpt_zero (s : ℝ≥0) : Tendsto (fun n : ℕ ↦ h (n : ℝ) s) atTop (𝓝 0) :=
    tendsto_measureReal_gt_and_abs_gt_zero (hT 0) (hY 0) s
  by_cases hL : F.IsLattice
  · obtain ⟨d, hmax⟩ := hL.exists_isGreatest_of_measure_zero_lt_one hF0
    have hd : F.IsLatticeSpan d := hmax.1
    have hsum_g : Summable (fun k : ℕ ↦ g ((k : ℝ≥0) * d)) :=
      summable_nat_mul_of_antitone_integrableOn hg_anti hg_nn hg_int hd.pos
    have htsum_zero : Tendsto (fun n : ℕ ↦ ∑' k : ℕ, h (n : ℝ) ((k : ℝ≥0) * d)) atTop (𝓝 0) := by
      have hdom := tendsto_tsum_of_dominated_convergence
        (f := fun (n k : ℕ) ↦ h (n : ℝ) ((k : ℝ≥0) * d)) (g := fun _ : ℕ ↦ (0 : ℝ))
        (bound := fun k : ℕ ↦ g ((k : ℝ≥0) * d)) hsum_g (fun k ↦ hpt_zero ((k : ℝ≥0) * d))
        (Eventually.of_forall fun n k ↦ by
          rw [Real.norm_of_nonneg (hh_nn _ _)]; exact hh_le_g _ _)
      simpa only [tsum_zero] using hdom
    let C : ℝ := (d : ℝ) * ((∫⁻ u, (u : ℝ≥0∞) ∂F)⁻¹).toReal
    have hC_lim : Tendsto (fun n : ℕ ↦ C * ∑' k : ℕ, h (n : ℝ) ((k : ℝ≥0) * d)) atTop (𝓝 0) := by
      simpa only [mul_zero] using htsum_zero.const_mul C
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hC_lim.eventually (Iio_mem_nhds hε))
    let n : ℕ := max N 1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1)
    have hlt : C * ∑' k : ℕ, h (n : ℝ) ((k : ℝ≥0) * d) < ε := hN n (le_max_left N 1)
    refine ⟨(n : ℝ), hn_pos, ?_⟩
    simp_rw [hconv_eq]
    exact hd.eventually_renewalConv_lt_of_antitone hmax (hh_anti n) (hh_nn n) (hh_int n) hlt
  · have hint_zero :
        Tendsto (fun n : ℕ ↦ ∫ x in Ioi (0 : ℝ), h (n : ℝ) x.toNNReal) atTop (𝓝 0) := by
      simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
        (μ := volume.restrict (Ioi (0 : ℝ)))
        (F := fun n x ↦ h (n : ℝ) x.toNNReal) (f := fun _ ↦ (0 : ℝ))
        (bound := fun x ↦ g x.toNNReal)
        (fun n ↦ ((hh_anti n).measurable.comp measurable_real_toNNReal).aestronglyMeasurable)
        hg_int
        (fun n ↦ Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (hh_nn _ _)]; exact hh_le_g _ _)
        (Eventually.of_forall fun x ↦ hpt_zero x.toNNReal)
    let C : ℝ := ((∫⁻ u, (u : ℝ≥0∞) ∂F)⁻¹).toReal
    have hC_lim :
        Tendsto (fun n : ℕ ↦ C * ∫ x in Ioi (0 : ℝ), h (n : ℝ) x.toNNReal) atTop (𝓝 0) := by
      simpa only [mul_zero] using hint_zero.const_mul C
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hC_lim.eventually (Iio_mem_nhds hε))
    let n : ℕ := max N 1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1)
    have hlt : C * ∫ x in Ioi (0 : ℝ), h (n : ℝ) x.toNNReal < ε := hN n (le_max_left N 1)
    refine ⟨(n : ℝ), hn_pos, ?_⟩
    simp_rw [hconv_eq]
    exact (F.tendsto_renewalConv_of_not_isLattice hL (hh_anti n) (hh_nn n) (hh_int n)).eventually
      (Iio_mem_nhds hlt)

/-- **Lemma 2.2 (`\label{L1}`, explicit uniform tail form)**: for i.i.d. interarrival-mark pairs
`(T n, Y n)` with `P {ω | T 0 ω = 0} < 1` and `Integrable (fun ω ↦ (T 0 ω : ℝ)) P`, for every
`ε > 0` there exists `c > 0` such that `P.real {ω | c < |Y (renewalCountNat T t ω) ω|} < ε` for
all `t : ℝ≥0`. -/
theorem exists_pos_forall_measureReal_abs_eval_renewalCountNat_gt_lt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ≥0} {Y : ℕ → Ω → ℝ}
    (hT : ∀ n, Measurable (T n)) (hY : ∀ n, Measurable (Y n))
    (hindep : iIndepFun (fun n ω ↦ (T n ω, Y n ω)) P)
    (hid : ∀ n, IdentDistrib (fun ω ↦ (T n ω, Y n ω)) (fun ω ↦ (T 0 ω, Y 0 ω)) P P)
    (hzero : P {ω | T 0 ω = 0} < 1)
    (hT_int : Integrable (fun ω ↦ (T 0 ω : ℝ)) P)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c > (0 : ℝ), ∀ t : ℝ≥0, P.real {ω | c < |Y (renewalCountNat T t ω) ω|} < ε := by
  have := hindep.isProbabilityMeasure
  obtain ⟨c₁, hc₁_pos, hev⟩ :=
    exists_pos_eventually_measureReal_abs_eval_renewalCountNat_gt_lt hT hY hindep hid hzero hT_int
      hε
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp hev
  have hN_lim : Tendsto (fun n : ℕ ↦ P.real {ω | n ≤ renewalCountNat T t₀ ω}) atTop (𝓝 0) := by
    have hmeas (n : ℕ) : NullMeasurableSet {ω | n ≤ renewalCountNat T t₀ ω} P :=
      (measurableSet_le measurable_const (measurable_renewalCountNat hT t₀)).nullMeasurableSet
    have hanti : Antitone (fun n : ℕ ↦ {ω | n ≤ renewalCountNat T t₀ ω}) :=
      fun m n hmn _ hω ↦ hmn.trans hω
    have hinter : (⋂ n : ℕ, {ω | n ≤ renewalCountNat T t₀ ω}) = ∅ := by
      ext ω; simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall,
        not_le]
      exact ⟨renewalCountNat T t₀ ω + 1, Nat.lt_succ_self _⟩
    have hP : Tendsto (fun n : ℕ ↦ P {ω | n ≤ renewalCountNat T t₀ ω}) atTop (𝓝 0) := by
      simpa [Function.comp_def, hinter] using
        tendsto_measure_iInter_atTop hmeas hanti ⟨0, measure_ne_top P _⟩
    simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hP
  obtain ⟨n₀, hn₀⟩ := (hN_lim.eventually (Iio_mem_nhds (half_pos hε))).exists
  have hY0_lim : Tendsto (fun k : ℕ ↦ P.real {ω | (k : ℝ) < |Y 0 ω|}) atTop (𝓝 0) := by
    have hmeas (k : ℕ) : NullMeasurableSet {ω | (k : ℝ) < |Y 0 ω|} P :=
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp (hY 0))).nullMeasurableSet
    have hanti : Antitone (fun k : ℕ ↦ {ω | (k : ℝ) < |Y 0 ω|}) := fun m n hmn ω hω ↦
      lt_of_le_of_lt (Nat.cast_le.mpr hmn) (mem_ofPred_eq.mp hω)
    have hinter : (⋂ k : ℕ, {ω | (k : ℝ) < |Y 0 ω|}) = ∅ := by
      ext ω; simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall,
        not_lt]
      exact exists_nat_ge |Y 0 ω|
    have hP : Tendsto (fun k : ℕ ↦ P {ω | (k : ℝ) < |Y 0 ω|}) atTop (𝓝 0) := by
      simpa [Function.comp_def, hinter] using
        tendsto_measure_iInter_atTop hmeas hanti ⟨0, measure_ne_top P _⟩
    simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hP
  have hδ_pos : 0 < ε / (2 * ((n₀ : ℝ) + 1)) := by positivity
  obtain ⟨k₀, hk₀⟩ := (hY0_lim.eventually (Iio_mem_nhds hδ_pos)).exists
  let c : ℝ := max c₁ (k₀ : ℝ)
  have hc_pos : 0 < c := lt_of_lt_of_le hc₁_pos (le_max_left _ _)
  refine ⟨c, hc_pos, fun t ↦ ?_⟩
  by_cases ht : t₀ ≤ t
  · refine (measureReal_mono fun _ hω ↦ lt_of_le_of_lt (le_max_left c₁ _) hω).trans_lt (ht₀ t ht)
  · have ht_le : t ≤ t₀ := le_of_not_ge ht
    have hsub : {ω | c < |Y (renewalCountNat T t ω) ω|} ⊆
        {ω | n₀ ≤ renewalCountNat T t₀ ω} ∪
          ⋃ n ∈ Finset.range n₀, {ω | (k₀ : ℝ) < |Y n ω|} := by
      intro ω hω
      by_cases hN : n₀ ≤ renewalCountNat T t₀ ω
      · exact Or.inl hN
      · refine Or.inr (mem_iUnion₂.mpr ⟨renewalCountNat T t ω, ?_, ?_⟩)
        · exact Finset.mem_range.mpr
            ((monotone_renewalCountNat T ω ht_le).trans_lt (lt_of_not_ge hN))
        · exact lt_of_le_of_lt (le_max_right c₁ (k₀ : ℝ)) hω
    have hY_eq (n : ℕ) :
        P.real {ω | (k₀ : ℝ) < |Y n ω|} = P.real {ω | (k₀ : ℝ) < |Y 0 ω|} := by
      have hidY : IdentDistrib (Y n) (Y 0) P P := (hid n).comp measurable_snd
      have hS : MeasurableSet {y : ℝ | (k₀ : ℝ) < |y|} :=
        measurableSet_lt measurable_const continuous_abs.measurable
      simpa only [Measure.real, preimage_ofPred_eq] using
        congrArg ENNReal.toReal (hidY.measure_mem_eq hS)
    have hsum_le :
        (∑ n ∈ Finset.range n₀, P.real {ω | (k₀ : ℝ) < |Y n ω|}) ≤ ε / 2 := by
      simp_rw [hY_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hmul := mul_le_mul_of_nonneg_left hk₀.le (Nat.cast_nonneg (α := ℝ) n₀)
      refine hmul.trans ?_
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) zero_lt_two]
      nlinarith
    calc P.real {ω | c < |Y (renewalCountNat T t ω) ω|}
        ≤ P.real ({ω | n₀ ≤ renewalCountNat T t₀ ω} ∪
            ⋃ n ∈ Finset.range n₀, {ω | (k₀ : ℝ) < |Y n ω|}) := measureReal_mono hsub
      _ ≤ P.real {ω | n₀ ≤ renewalCountNat T t₀ ω} +
            P.real (⋃ n ∈ Finset.range n₀, {ω | (k₀ : ℝ) < |Y n ω|}) := measureReal_union_le _ _
      _ ≤ P.real {ω | n₀ ≤ renewalCountNat T t₀ ω} +
            ∑ n ∈ Finset.range n₀, P.real {ω | (k₀ : ℝ) < |Y n ω|} :=
          add_le_add le_rfl (measureReal_biUnion_finset_le _ _)
      _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hn₀ hsum_le
      _ = ε := add_halves ε

/-- **Lemma 2.2 (`\label{L1}`, `IsTightFamily` form)**: for i.i.d. interarrival-mark pairs
`(T n, Y n)` with `P {ω | T 0 ω = 0} < 1` and `Integrable (fun ω ↦ (T 0 ω : ℝ)) P`, the family
`{Y (renewalCountNat T t) : t : ℝ≥0}` is uniformly tight (`IsTightFamily P ⊤`). -/
theorem isTightFamily_eval_renewalCountNat
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ≥0} {Y : ℕ → Ω → ℝ}
    (hT : ∀ n, Measurable (T n)) (hY : ∀ n, Measurable (Y n))
    (hindep : iIndepFun (fun n ω ↦ (T n ω, Y n ω)) P)
    (hid : ∀ n, IdentDistrib (fun ω ↦ (T n ω, Y n ω)) (fun ω ↦ (T 0 ω, Y 0 ω)) P P)
    (hzero : P {ω | T 0 ω = 0} < 1)
    (hT_int : Integrable (fun ω ↦ (T 0 ω : ℝ)) P) :
    IsTightFamily P ⊤ (fun (t : ℝ≥0) ω ↦ Y (renewalCountNat T t ω) ω) := by
  have := hindep.isProbabilityMeasure
  intro ε hε
  obtain ⟨c, hc_pos, hc⟩ :=
    exists_pos_forall_measureReal_abs_eval_renewalCountNat_gt_lt hT hY hindep hid hzero hT_int hε
  refine ⟨c, hc_pos.le, Filter.eventually_top.mpr fun t ↦ ?_⟩
  rw [← ofReal_measureReal (μ := P)]
  exact ENNReal.ofReal_le_ofReal (by simpa only [Real.norm_eq_abs] using (hc t).le)

/-- **Lemma 2.2 (`\label{l1}`, `TendstoInMeasure` form)**: for i.i.d. interarrival-mark pairs
`(T n, Y n)` with `P {ω | T 0 ω = 0} < 1` and `Integrable (fun ω ↦ (T 0 ω : ℝ)) P`, multiplying the
renewal-indexed marks by any deterministic function `δ : ℝ≥0 → ℝ` tending to `0` as `t → ∞` yields
`δ t * Y (renewalCountNat T t ω) ω → 0` in `P`-measure. -/
theorem tendstoInMeasure_mul_eval_renewalCountNat_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ≥0} {Y : ℕ → Ω → ℝ}
    (hT : ∀ n, Measurable (T n)) (hY : ∀ n, Measurable (Y n))
    (hindep : iIndepFun (fun n ω ↦ (T n ω, Y n ω)) P)
    (hid : ∀ n, IdentDistrib (fun ω ↦ (T n ω, Y n ω)) (fun ω ↦ (T 0 ω, Y 0 ω)) P P)
    (hzero : P {ω | T 0 ω = 0} < 1)
    (hT_int : Integrable (fun ω ↦ (T 0 ω : ℝ)) P)
    {δ : ℝ≥0 → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) :
    TendstoInMeasure P (fun (t : ℝ≥0) ω ↦ δ t * Y (renewalCountNat T t ω) ω) atTop 0 := by
  have htight : IsTightFamily P atTop (fun (t : ℝ≥0) ω ↦ Y (renewalCountNat T t ω) ω) :=
    (isTightFamily_eval_renewalCountNat hT hY hindep hid hzero hT_int).mono_filter le_top
  simpa only [smul_eq_mul] using htight.tendstoInMeasure_smul_zero hδ

/-- **Lemma 2.2 (`\label{l1}`, `Measure.real` tail form)**: under the hypotheses of
`tendstoInMeasure_mul_eval_renewalCountNat_zero`, for every `ε > 0`,
`P.real {ω | ε ≤ |δ t * Y (renewalCountNat T t ω) ω|} → 0` as `t → ∞`. -/
theorem tendsto_measureReal_abs_mul_eval_renewalCountNat_ge_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ≥0} {Y : ℕ → Ω → ℝ}
    (hT : ∀ n, Measurable (T n)) (hY : ∀ n, Measurable (Y n))
    (hindep : iIndepFun (fun n ω ↦ (T n ω, Y n ω)) P)
    (hid : ∀ n, IdentDistrib (fun ω ↦ (T n ω, Y n ω)) (fun ω ↦ (T 0 ω, Y 0 ω)) P P)
    (hzero : P {ω | T 0 ω = 0} < 1)
    (hT_int : Integrable (fun ω ↦ (T 0 ω : ℝ)) P)
    {δ : ℝ≥0 → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun t : ℝ≥0 ↦ P.real {ω | ε ≤ |δ t * Y (renewalCountNat T t ω) ω|}) atTop (𝓝 0) := by
  have htm := tendstoInMeasure_mul_eval_renewalCountNat_zero hT hY hindep hid hzero hT_int hδ
  have hdist := (tendstoInMeasure_iff_dist.mp htm) ε hε
  have hreal : Tendsto (fun t : ℝ≥0 ↦ (P {ω | ε ≤ |δ t * Y (renewalCountNat T t ω) ω|}).toReal)
      atTop (𝓝 0) := by
    have hcongr : Tendsto (fun t : ℝ≥0 ↦ P {ω | ε ≤ |δ t * Y (renewalCountNat T t ω) ω|})
        atTop (𝓝 0) :=
      hdist.congr fun t ↦ by congr 1; ext ω; simp
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hcongr
  exact hreal

end Lemma2_2

/-! ### 2. Theorem 1.4 (`\label{T1}`): Regenerative Central Limit Theorem -/

namespace HasRegenerativeIncrements

section CentralLimitTheorem

private lemma sum_centered_cycle_eq {Ω : Type*} {Z : ℝ≥0 → Ω → ℝ} {ξ : ℕ → Ω → ℝ≥0}
    (hZ0 : ∀ ω, Z 0 ω = 0) (a : ℝ) (n : ℕ) (ω : Ω) :
    (∑ k ∈ Finset.range n, (regenCycleInc Z ξ k ω - a * (ξ k ω : ℝ))) =
      Z (arrival ξ n ω) ω - a * (arrival ξ n ω : ℝ) := by
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← regenCycleSum_def, regenCycleSum_eq ξ n (hZ0 ω),
    arrival_def, NNReal.coe_sum]

private lemma abs_sub_stopped_approx_le {Ω : Type*} [MeasurableSpace Ω]
    {Z : ℝ≥0 → Ω → ℝ} {ξ : ℕ → Ω → ℝ≥0} {P : Measure Ω}
    (hZ : HasRegenerativeIncrements Z ξ P) (a : ℝ) {ω : Ω}
    (hω : Tendsto (fun n ↦ arrival ξ n ω) atTop atTop) (t : ℝ≥0) :
    |(Z t ω - a * (t : ℝ)) / √(t : ℝ) -
      (√(t : ℝ))⁻¹ * ∑ k ∈ Finset.range (renewalCountNat ξ t ω),
        (regenCycleInc Z ξ k ω - a * (ξ k ω : ℝ))| ≤
      (√(t : ℝ))⁻¹ *
        (regenCycleSup Z ξ (renewalCountNat ξ t ω) ω +
          |a| * (ξ (renewalCountNat ξ t ω) ω : ℝ)) := by
  let N := renewalCountNat ξ t ω
  rw [sum_centered_cycle_eq hZ.zero_eq a N ω, inv_mul_eq_div, inv_mul_eq_div, ← sub_div, abs_div,
    abs_of_nonneg (Real.sqrt_nonneg (t : ℝ))]
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg (t : ℝ))
  have hrew : (Z t ω - a * (t : ℝ)) - (Z (arrival ξ N ω) ω - a * (arrival ξ N ω : ℝ)) =
      (Z t ω - Z (arrival ξ N ω) ω) - a * ((t : ℝ) - (arrival ξ N ω : ℝ)) := by ring
  rw [hrew]
  have h1 : |Z t ω - Z (arrival ξ N ω) ω| ≤ regenCycleSup Z ξ N ω :=
    hZ.abs_sub_arrival_renewalCountNat_le hω t
  have ht_ge : (arrival ξ N ω : ℝ) ≤ (t : ℝ) :=
    NNReal.coe_le_coe.mpr (arrival_renewalCountNat_le hω t)
  have ht_lt : (t : ℝ) < (arrival ξ N ω : ℝ) + (ξ N ω : ℝ) := by
    have hlt := lt_arrival_renewalCountNat_succ hω t
    rw [arrival_succ] at hlt
    exact_mod_cast hlt
  have h2 : |(t : ℝ) - (arrival ξ N ω : ℝ)| ≤ (ξ N ω : ℝ) := by
    rw [abs_of_nonneg (sub_nonneg.mpr ht_ge)]; linarith
  calc |(Z t ω - Z (arrival ξ N ω) ω) - a * ((t : ℝ) - (arrival ξ N ω : ℝ))|
      ≤ |Z t ω - Z (arrival ξ N ω) ω| + |a * ((t : ℝ) - (arrival ξ N ω : ℝ))| := abs_sub _ _
    _ = |Z t ω - Z (arrival ξ N ω) ω| + |a| * |(t : ℝ) - (arrival ξ N ω : ℝ)| := by rw [abs_mul]
    _ ≤ regenCycleSup Z ξ N ω + |a| * (ξ N ω : ℝ) :=
        add_le_add h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg a))

/-- **Theorem 1.4 (`\label{T1}`, Regenerative Central Limit Theorem)**: if `Z` has regenerative
increments over `ξ` with finite mean interarrival time `μ = regenMean ξ P` and `L²` centered
first-cycle increment `Z (ξ 0) - a * ξ 0` (where `a = regenDrift Z ξ P`), then
`(Z t - a * t) / √t` converges in distribution as `t → ∞` (`t : ℝ≥0`) to
`gaussianReal 0 (Var[Z (ξ 0) - a * ξ 0; P] / μ).toNNReal`. This includes the degenerate case
`Var = 0`, where `gaussianReal 0 0 = Measure.dirac 0`. -/
theorem tendstoInDistribution_sub_mul_div_sqrt
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {Z : ℝ≥0 → Ω → ℝ} {ξ : ℕ → Ω → ℝ≥0} {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    (hZ : HasRegenerativeIncrements Z ξ P)
    (hT_int : Integrable (fun ω ↦ (ξ 0 ω : ℝ)) P)
    (hX_L2 : MemLp (fun ω ↦ Z (ξ 0 ω) ω - regenDrift Z ξ P * (ξ 0 ω : ℝ)) 2 P)
    {W : Ω' → ℝ}
    (hW : HasLaw W
      (gaussianReal 0
        (Var[fun ω ↦ Z (ξ 0 ω) ω - regenDrift Z ξ P * (ξ 0 ω : ℝ); P] / regenMean ξ P).toNNReal)
      P') :
    TendstoInDistribution (fun (t : ℝ≥0) ω ↦ (Z t ω - regenDrift Z ξ P * (t : ℝ)) / √(t : ℝ))
      atTop W (fun _ ↦ P) P' := by
  let μ : ℝ := regenMean ξ P
  let a : ℝ := regenDrift Z ξ P
  have hμ_pos : 0 < μ := hZ.regenMean_pos hT_int
  have hZ1_int : Integrable (fun ω ↦ Z (ξ 0 ω) ω) P := by
    have hsum := (hX_L2.integrable one_le_two).add (hT_int.const_mul a)
    exact hsum.congr (Eventually.of_forall fun ω ↦ sub_add_cancel _ _)
  let X : ℕ → Ω → ℝ := fun k ω ↦ regenCycleInc Z ξ k ω - a * (ξ k ω : ℝ)
  have hX0_eq : X 0 = fun ω ↦ Z (ξ 0 ω) ω - a * (ξ 0 ω : ℝ) :=
    funext fun ω ↦ by simp only [X, regenCycleInc_zero ξ (hZ.zero_eq ω)]
  have hX_L2' : MemLp (X 0) 2 P := hX0_eq ▸ hX_L2
  have hX_mean : ∫ ω, X 0 ω ∂P = 0 := by
    rw [hX0_eq, integral_sub hZ1_int (hT_int.const_mul a), integral_const_mul]
    have ha_mul : a * ∫ ω, (ξ 0 ω : ℝ) ∂P = ∫ ω, Z (ξ 0 ω) ω ∂P := by
      rw [show a = (∫ ω, Z (ξ 0 ω) ω ∂P) / μ from regenDrift_def Z ξ P, ← regenMean_def ξ P,
        div_mul_cancel₀ _ hμ_pos.ne']
    linarith
  have hφ_X : Measurable (fun p : ℝ≥0 × ℝ ↦ p.2 - a * (p.1 : ℝ)) :=
    measurable_snd.sub (measurable_const.mul (measurable_coe_nnreal_real.comp measurable_fst))
  have hX_indep : iIndepFun X P :=
    hZ.iIndepFun_pair_inc.comp (fun _ p ↦ p.2 - a * (p.1 : ℝ)) (fun _ ↦ hφ_X)
  have hX_id : ∀ k, IdentDistrib (X k) (X 0) P P := fun k ↦ (hZ.identDistrib_pair_inc k).comp hφ_X
  have hθ_pos : 0 < μ⁻¹ := inv_pos.mpr hμ_pos
  have hv_eq : NNReal.mk μ⁻¹ hθ_pos.le * Var[X 0; P].toNNReal =
      (Var[fun ω ↦ Z (ξ 0 ω) ω - a * (ξ 0 ω : ℝ); P] / μ).toNNReal := by
    apply NNReal.coe_injective
    rw [NNReal.coe_mul, NNReal.coe_mk, hX0_eq,
      Real.coe_toNNReal _ (variance_nonneg _ P),
      Real.coe_toNNReal _ (div_nonneg (variance_nonneg _ P) hμ_pos.le),
      inv_mul_eq_div]
  have hae_N : ∀ᵐ ω ∂P,
      Tendsto (fun t : ℝ≥0 ↦ (renewalCountNat ξ t ω : ℝ) / (t : ℝ)) atTop (𝓝 μ⁻¹) := by
    have hμ_int : 0 < ∫ ω, (ξ 0 ω : ℝ) ∂P := regenMean_def ξ P ▸ hμ_pos
    simpa only [← regenMean_def ξ P] using
      ae_tendsto_renewalCountNat_div_of_integrable (fun _ _ hij ↦ hZ.iIndepFun_ξ.indepFun hij)
        hZ.identDistrib_ξ hT_int hμ_int
  have hN_aem (t : ℝ≥0) : AEMeasurable (renewalCountNat ξ t) P :=
    (measurable_renewalCountNat hZ.measurable_ξ t).aemeasurable
  have hN_tm :
      TendstoInMeasure P (fun (t : ℝ≥0) ω ↦ (renewalCountNat ξ t ω : ℝ) / (t : ℝ)) atTop
        (fun _ ↦ μ⁻¹) :=
    tendstoInMeasure_of_tendsto_ae_filter
      (fun t ↦ ((Measurable.of_discrete.comp
        (measurable_renewalCountNat hZ.measurable_ξ t)).div_const (t : ℝ)).aestronglyMeasurable)
      hae_N
  have hZ'_clt :
      TendstoInDistribution
        (fun (t : ℝ≥0) ω ↦ (√(t : ℝ))⁻¹ * ∑ k ∈ Finset.range (renewalCountNat ξ t ω), X k ω)
        atTop W (fun _ ↦ P) P' := by
    simpa only [hX_mean, sub_zero] using
      tendstoInDistribution_inv_sqrt_stopped_sum_sub_filter
        (a := fun t : ℝ≥0 ↦ (t : ℝ)) (N := fun t ω ↦ renewalCountNat ξ t ω)
        hθ_pos (hv_eq.symm ▸ hW) hX_L2' hX_indep hX_id
        (NNReal.tendsto_coe_atTop.mpr tendsto_id) hN_aem hN_tm
  let Y : ℕ → Ω → ℝ := fun k ω ↦ regenCycleSup Z ξ k ω + |a| * (ξ k ω : ℝ)
  have hY_meas : ∀ k, Measurable (Y k) := fun k ↦
    (hZ.measurable_regenCycleSup k).add
      (measurable_const.mul (hZ.measurable_ξ k).coe_nnreal_real)
  have hφ_Y : Measurable (fun p : ℝ≥0 × ℝ ↦ (p.1, p.2 + |a| * (p.1 : ℝ))) :=
    measurable_fst.prodMk
      (measurable_snd.add (measurable_const.mul (measurable_coe_nnreal_real.comp measurable_fst)))
  have hY_indep : iIndepFun (fun k ω ↦ (ξ k ω, Y k ω)) P :=
    hZ.iIndepFun_pair_sup.comp (fun _ p ↦ (p.1, p.2 + |a| * (p.1 : ℝ))) (fun _ ↦ hφ_Y)
  have hY_id : ∀ k, IdentDistrib (fun ω ↦ (ξ k ω, Y k ω)) (fun ω ↦ (ξ 0 ω, Y 0 ω)) P P :=
    fun k ↦ (hZ.identDistrib_pair_sup k).comp hφ_Y
  have hδ : Tendsto (fun t : ℝ≥0 ↦ (√(t : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id))
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hZ'_clt
    (fun t ↦ (((hZ.measurable_Z t).sub measurable_const).div_const (√(t : ℝ))).aemeasurable)
    fun ε hε ↦ ?_
  have hrem := tendsto_measureReal_abs_mul_eval_renewalCountNat_ge_zero
    hZ.measurable_ξ hY_meas hY_indep hY_id hZ.measure_ξ_zero_lt_one hT_int hδ hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun t ↦ ?_) hrem
  refine ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)
  filter_upwards [hZ.ae_tendsto_arrival_atTop] with ω hω hge
  simp only [Real.dist_eq] at hge ⊢
  have hle := hZ.abs_sub_stopped_approx_le a hω t
  have hnn : 0 ≤ (√(t : ℝ))⁻¹ * Y (renewalCountNat ξ t ω) ω :=
    mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (add_nonneg (hZ.regenCycleSup_nonneg _ _) (mul_nonneg (abs_nonneg _) (NNReal.coe_nonneg _)))
  rw [abs_of_nonneg hnn]
  exact hge.trans hle

/-- **Theorem 1.4 (`\label{T1}`, real-time `t : ℝ` form)**: continuous-time version along
`atTop : Filter ℝ` evaluating `Z` at `t.toNNReal`. -/
theorem tendstoInDistribution_sub_mul_div_sqrt_real
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {Z : ℝ≥0 → Ω → ℝ} {ξ : ℕ → Ω → ℝ≥0} {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    (hZ : HasRegenerativeIncrements Z ξ P)
    (hT_int : Integrable (fun ω ↦ (ξ 0 ω : ℝ)) P)
    (hX_L2 : MemLp (fun ω ↦ Z (ξ 0 ω) ω - regenDrift Z ξ P * (ξ 0 ω : ℝ)) 2 P)
    {W : Ω' → ℝ}
    (hW : HasLaw W
      (gaussianReal 0
        (Var[fun ω ↦ Z (ξ 0 ω) ω - regenDrift Z ξ P * (ξ 0 ω : ℝ); P] / regenMean ξ P).toNNReal)
      P') :
    TendstoInDistribution (fun (t : ℝ) ω ↦ (Z t.toNNReal ω - regenDrift Z ξ P * t) / √t)
      atTop W (fun _ ↦ P) P' := by
  have htoNN : Tendsto Real.toNNReal (atTop : Filter ℝ) atTop :=
    tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨(b : ℝ), fun x hx ↦
      NNReal.coe_le_coe.mp (hx.trans (Real.le_coe_toNNReal x))⟩
  have hbase := hZ.tendstoInDistribution_sub_mul_div_sqrt hT_int hX_L2 hW
  refine ⟨fun t ↦ (((hZ.measurable_Z t.toNNReal).sub measurable_const).div_const (√t)).aemeasurable,
    hbase.aemeasurable_limit, (hbase.tendsto.comp htoNN).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  apply ProbabilityMeasure.toMeasure_injective
  change P.map (fun ω ↦
      (Z t.toNNReal ω - regenDrift Z ξ P * (t.toNNReal : ℝ)) / √(t.toNNReal : ℝ)) =
    P.map (fun ω ↦ (Z t.toNNReal ω - regenDrift Z ξ P * t) / √t)
  rw [Real.coe_toNNReal t ht]

/-- **Non-degenerate intended-domain witness for Theorem 1.4**: there exists a regenerative process
`(Z, ξ)` on `(Ω, P)` with `μ = 1`, `a = 1`, strictly positive asymptotic variance `σ² / μ > 0`, and
all hypotheses of `HasRegenerativeIncrements.tendstoInDistribution_sub_mul_div_sqrt` satisfied,
whose normalized fluctuations `(Z t - a t) / √t` converge in distribution to a non-degenerate
centered Gaussian `gaussianReal 0 v` (`0 < v`). -/
theorem exists_clt_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Z : ℝ≥0 → Ω → ℝ) (ξ : ℕ → Ω → ℝ≥0) (v : ℝ≥0),
      HasRegenerativeIncrements Z ξ P ∧
      Integrable (fun ω ↦ (ξ 0 ω : ℝ)) P ∧
      MemLp (fun ω ↦ Z (ξ 0 ω) ω - regenDrift Z ξ P * (ξ 0 ω : ℝ)) 2 P ∧
      0 < v ∧
      TendstoInDistribution (fun (t : ℝ≥0) ω ↦ (Z t ω - regenDrift Z ξ P * (t : ℝ)) / √(t : ℝ))
        atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 v) := by
  obtain ⟨Ω, mΩ, P, Z, ξ, hZ, hT_int, hmean, _, hvar_pos⟩ :=
    HasRegenerativeIncrements.exists_witness
  have := hZ.isProbabilityMeasure
  let X₀ : Ω → ℝ := fun ω ↦ Z (ξ 0 ω) ω - regenDrift Z ξ P * (ξ 0 ω : ℝ)
  have hX₀_meas : AEStronglyMeasurable X₀ P := by
    have hZ0_eq : (fun ω ↦ Z (ξ 0 ω) ω) = regenCycleInc Z ξ 0 :=
      funext fun ω ↦ (regenCycleInc_zero ξ (hZ.zero_eq ω)).symm
    have h1 : Measurable (fun ω ↦ Z (ξ 0 ω) ω) := hZ0_eq ▸ hZ.measurable_regenCycleInc 0
    exact (h1.sub (measurable_const.mul (hZ.measurable_ξ 0).coe_nnreal_real)).aestronglyMeasurable
  have hX₀_L2 : MemLp X₀ 2 P := by
    refine (evariance_lt_top_iff_memLp hX₀_meas).mp (lt_top_iff_ne_top.mpr fun htop ↦ ?_)
    have h0 : Var[X₀; P] = 0 := by simp [variance, htop]
    exact hvar_pos.ne' h0
  let v : ℝ≥0 := (Var[X₀; P] / regenMean ξ P).toNNReal
  have hv_pos : 0 < v := by
    rw [← NNReal.coe_pos, Real.coe_toNNReal _ (div_nonneg hvar_pos.le (by linarith [hmean]))]
    rw [hmean, div_one]
    exact hvar_pos
  exact ⟨Ω, mΩ, P, this, Z, ξ, v, hZ, hT_int, hX₀_L2, hv_pos,
    hZ.tendstoInDistribution_sub_mul_div_sqrt hT_int hX₀_L2 (HasLaw.id (μ := gaussianReal 0 v))⟩

end CentralLimitTheorem

end HasRegenerativeIncrements

end Papers.arxiv_2305_13229
