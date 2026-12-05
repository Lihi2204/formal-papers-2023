module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Wu, "Thouless-Anderson-Palmer
   equations for the Multi-species Sherrington-Kirkpatrick model", arXiv:2308.09099 (v1),
   https://arxiv.org/abs/2308.09099. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09099.ReplicaCovariance

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Integration

/-!
# Smooth Gaussian Cavity Concentration for Centered Spin Fields

This module proves the smooth Gaussian cavity concentration theorem for centered spin linear forms
in the multi-species Sherrington--Kirkpatrick (MSK) model at high temperature (`0 ≤ β < β₀`),
combining Talagrand's $2k$-fold Gaussian smart-path interpolation, replica vanishing at $r = 0$,
sub-Gaussian-square truncation bounds, and Fatou's lemma, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2308_09099.thm_key_uniform`: uniform $O(N^{-k})$ $(2k)$-th moment concentration
  of $\langle U(N^{-1/2} \sum_j \eta_j^s \bar{\sigma}_j) \rangle$ around
  $\mathbb{E}_\xi U(\xi \sqrt{(\Delta^2 \Lambda_N (\mathbf{1} - \mathbf{q}))_s})$ over spectral
  neighborhoods of the species weights and inverse temperatures $0 \le \beta' \le \beta_{\max}$.
- `Papers.arxiv_2308_09099.thm_key_gaussian_concentration`: fixed-weight specialization for
  $0 \le \beta < \beta_0(\Delta^2, \lambda)$ and $\lambda_{t, N} = \lambda_t$.

## Source correspondence

In `main.tex` (`arXiv:2308.09099v1`, Section 2):
- `\label{thm:key}`, `\eqref{cond:der}`, `\eqref{eq:main}` (`main.tex:180-190`, proof on
  `main.tex:300-399`): `thm_key_uniform`, `thm_key_gaussian_concentration`.

## Formalization Notes

None in the statement's mathematical content; in `\eqref{eq:main}` (`main.tex:187`), the summand
$\eta_j^s \bar{\sigma}_i$ has the typographical index $\bar{\sigma}_i$ for $\bar{\sigma}_j$ (as
written on `main.tex:209` and `main.tex:313`).
-/

public section

namespace Papers.arxiv_2308_09099

open Finset Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators Topology Matrix.Norms.L2Operator

/-! ### 1. MVT Backward Induction and Quenched Smart-Path Helpers -/

section SmartPathHelpers

private lemma stdGaussianPi_indep_and_law (n : ℕ) :
    iIndepFun (fun (j : Fin n) (z : Fin n → ℝ) ↦ z j)
        (Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)) ∧
      ∀ j : Fin n, HasLaw (fun z : Fin n → ℝ ↦ z j) (gaussianReal 0 1)
        (Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)) :=
  ⟨iIndepFun_pi fun _ ↦ aemeasurable_id,
    fun j ↦ ⟨(measurable_pi_apply j).aemeasurable,
      (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) j).map_eq⟩⟩

private lemma prod_nonneg_le_sum_pow_fin {n : ℕ} (hn : 0 < n) (b : Fin n → ℝ)
    (hb : ∀ ℓ, 0 ≤ b ℓ) :
    ∏ ℓ : Fin n, b ℓ ≤ ∑ ℓ : Fin n, b ℓ ^ n := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨ℓ₀, hℓ₀_mem, hℓ₀_max⟩ := Finset.exists_max_image Finset.univ b Finset.univ_nonempty
  calc ∏ ℓ : Fin n, b ℓ
      ≤ ∏ _ℓ : Fin n, b ℓ₀ :=
        Finset.prod_le_prod₀ (fun ℓ _ ↦ hb ℓ) (fun ℓ _ ↦ hℓ₀_max ℓ (Finset.mem_univ ℓ))
    _ = b ℓ₀ ^ n := by simp
    _ ≤ ∑ ℓ : Fin n, b ℓ ^ n :=
        Finset.single_le_sum (fun ℓ _ ↦ pow_nonneg (hb ℓ) n) hℓ₀_mem

private lemma centered_truncSmoothU_deriv_bdd {U : ℝ → ℝ} (hU : ContDiff ℝ (⊤ : ℕ∞) U)
    {R : ℝ} (hR : 1 ≤ R) (cR : ℝ) (d : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, |iteratedDeriv d (fun x ↦ truncSmoothU U R x - cR) y| ≤ M := by
  obtain ⟨Md, _, hMd⟩ := exists_abs_iteratedDeriv_truncSmoothU_le_const hU hR d
  refine ⟨Md + |cR|, by positivity, fun y ↦ ?_⟩
  rcases eq_or_ne d 0 with rfl | hd
  · simp only [iteratedDeriv_zero]
    have h0 := hMd y; simp only [iteratedDeriv_zero] at h0
    linarith [abs_sub (truncSmoothU U R y) cR]
  · obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
    have hd_eq : deriv (fun x ↦ truncSmoothU U R x - cR) = deriv (truncSmoothU U R) := by
      ext z; exact deriv_sub_const cR
    rw [iteratedDeriv_succ', hd_eq, ← iteratedDeriv_succ']
    linarith [hMd y, abs_nonneg cR]

private lemma abs_eval_one_le_of_iterated_hasDerivAt {m : ℕ} (hm : 1 ≤ m)
    {Φ : ℕ → ℝ → ℝ} {B : ℝ}
    (hcont : ∀ p < m, ContinuousOn (Φ p) (Set.Icc 0 1))
    (hzero : ∀ p < m, Φ p 0 = 0)
    (hderiv : ∀ p < m, ∀ r ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (Φ p) (Φ (p + 1) r) r)
    (hbound : ∀ r ∈ Set.Ioo (0 : ℝ) 1, |Φ m r| ≤ B) :
    |Φ 0 1| ≤ B := by
  have hstep : ∀ j ≤ m, ∀ r ∈ Set.Ioo (0 : ℝ) 1, |Φ (m - j) r| ≤ B := by
    intro j
    induction j with
    | zero => intro _ r hr; simpa using hbound r hr
    | succ j ih =>
      intro hj r hr
      have hp_lt : m - (j + 1) < m := by omega
      have hsucc : m - (j + 1) + 1 = m - j := by omega
      have hcont_sub : ContinuousOn (Φ (m - (j + 1))) (Set.Icc 0 r) :=
        (hcont _ hp_lt).mono fun s hs ↦ ⟨hs.1, hs.2.trans hr.2.le⟩
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (Φ (m - (j + 1)))
        (Φ (m - (j + 1) + 1)) hr.1 hcont_sub
        fun s hs ↦ hderiv _ hp_lt s ⟨hs.1, hs.2.trans hr.2⟩
      rw [hzero _ hp_lt, sub_zero, sub_zero, hsucc] at hc_eq
      have hval : Φ (m - (j + 1)) r = r * Φ (m - j) c := by
        rw [((eq_div_iff hr.1.ne').mp hc_eq).symm, mul_comm]
      rw [hval, abs_mul, abs_of_pos hr.1]
      calc r * |Φ (m - j) c|
          ≤ 1 * B := mul_le_mul hr.2.le (ih (by omega) c ⟨hc_mem.1, hc_mem.2.trans hr.2⟩)
            (abs_nonneg _) zero_le_one
        _ = B := one_mul B
  have h0_ioo : ∀ r ∈ Set.Ioo (0 : ℝ) 1, |Φ 0 r| ≤ B := by simpa using hstep m le_rfl
  let rseq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hrseq_ioo : ∀ n : ℕ, rseq n ∈ Set.Ioo (0 : ℝ) 1 := fun n ↦ by
    have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv_pos : 0 < 1 / ((n : ℝ) + 2) := by positivity
    have hdiv_lt : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    exact ⟨by dsimp [rseq]; linarith, by dsimp [rseq]; linarith⟩
  have hrseq_lim : Filter.Tendsto rseq Filter.atTop (nhdsWithin 1 (Set.Icc 0 1)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n ↦ Set.Ioo_subset_Icc_self (hrseq_ioo n)⟩
    have h0 : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hsub1 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2))
        Filter.atTop (nhds ((1 : ℝ) - 0)) := tendsto_const_nhds.sub h0
    simpa [rseq] using hsub1
  have hcont1 := ((hcont 0 hm).abs 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp hrseq_lim
  exact le_of_tendsto' hcont1 fun n ↦ h0_ioo (rseq n) (hrseq_ioo n)

private noncomputable def smartPathQuenchedPsi {m N : ℕ} (Δ2 : Matrix (Fin m) (Fin m) ℝ)
    (species : Fin N → Fin m) (s : Fin m) (β' h σ₀ : ℝ) (q : Fin m → ℝ) (VR : ℝ → ℝ)
    (P_η : Measure (Fin N → ℝ)) (k p : ℕ) (r : ℝ) (g₀ : Fin N → Fin N → ℝ) : ℝ :=
  (1 / 2 : ℝ) ^ p *
    ∑ I : Fin p → Fin (2 * k) × Fin (2 * k),
      ∑ σs : Fin (2 * k) → Fin N → Bool,
        (∏ ℓ : Fin (2 * k), replicaWeight h (mskField β' N g₀) (σs ℓ)) *
          (∏ m_idx : Fin p,
            replicaCovDiff Δ2 species s β' h q g₀ σs (I m_idx).1 (I m_idx).2) *
          ∫ z, sepDerivProd VR (pairOccCount I)
            (gaussianSmartPath (quenchedProbeVec β' h g₀ σs) (limitGaussVec σ₀) r z)
            ∂(smartPathJointMeasure P_η)

private lemma smartPathQuenchedPsi_meas_bound_cont {m N : ℕ} (hN : 0 < N)
    {Δ2 : Matrix (Fin m) (Fin m) ℝ} (hΔ2 : ∀ a b, 0 ≤ Δ2 a b)
    (species : Fin N → Fin m) (s : Fin m) (β' h σ₀ : ℝ)
    {q : Fin m → ℝ} (hq_mem : q ∈ Set.Icc (0 : Fin m → ℝ) 1)
    {VR : ℝ → ℝ} (hVR_cd : ContDiff ℝ (⊤ : ℕ∞) VR)
    (hVR_fb : ∀ d : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, |iteratedDeriv d VR y| ≤ M)
    (P_η : Measure (Fin N → ℝ)) [IsProbabilityMeasure P_η]
    {Ω : Type*} [MeasurableSpace Ω] {g : Ω → Fin N → Fin N → ℝ}
    (hmeas_g : ∀ i j, Measurable (fun ω ↦ g ω i j)) (k p : ℕ) :
    ∃ Bp : ℝ, 0 ≤ Bp ∧
      (∀ r : ℝ, Measurable (fun ω ↦
        smartPathQuenchedPsi Δ2 species s β' h σ₀ q VR P_η k p r (g ω))) ∧
      (∀ (r : ℝ) (ω : Ω),
        |smartPathQuenchedPsi Δ2 species s β' h σ₀ q VR P_η k p r (g ω)| ≤ Bp) ∧
      (∀ ω : Ω, ContinuousOn (fun r ↦
        smartPathQuenchedPsi Δ2 species s β' h σ₀ q VR P_η k p r (g ω)) (Set.Icc 0 1)) := by
  let P_ηξ := smartPathJointMeasure (n := 2 * k) P_η
  let Dsum : ℝ := ∑ t : Fin m, Δ2 s t
  have hDsum_nn : 0 ≤ Dsum := Finset.sum_nonneg fun t _ ↦ hΔ2 s t
  choose C_I hCI_nn hCI using fun I : Fin p → Fin (2 * k) × Fin (2 * k) ↦
    sepDerivProd_c2_bounds hVR_cd hVR_fb (pairOccCount I)
  let Cmax : ℝ := ∑ I : Fin p → Fin (2 * k) × Fin (2 * k), C_I I
  have hCmax_nn : 0 ≤ Cmax := Finset.sum_nonneg fun I _ ↦ hCI_nn I
  let Tmax : ℝ := (5 * Dsum) ^ p
  have hTmax_nn : 0 ≤ Tmax := pow_nonneg (mul_nonneg (by norm_num) hDsum_nn) p
  let Bp : ℝ := (1 / 2 : ℝ) ^ p * (((2 * k) ^ 2 : ℕ) ^ p : ℝ) * Tmax * Cmax
  refine ⟨Bp, by positivity, fun r ↦ ?_, fun r ω ↦ ?_, fun ω ↦ ?_⟩
  · dsimp only [smartPathQuenchedPsi]
    have hmf : Measurable (fun ω : Ω ↦ mskField β' N (g ω)) := by
      refine Measurable.of_eval fun σ ↦ ?_
      simp only [mskField_def]
      exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
        Finset.measurable_sum _ fun j _ ↦ ((hmeas_g i j).mul_const _).mul_const _)
    have hcw : ∀ τ : Fin N → Bool,
        Continuous (fun x : (Fin N → Bool) → ℝ ↦ replicaWeight h x τ) := fun τ ↦ by
      simp only [replicaWeight_def, replicaPartition_def]
      fun_prop (disch := intro _; exact
        (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne')
    have hcs_m : ∀ (σ : Fin N → Bool) (j : Fin N),
        Measurable (fun ω : Ω ↦ centeredSpin β' h (g ω) σ j) := fun σ j ↦ by
      simp only [centeredSpin_def, mskExpect_eq_sum_replicaWeight]
      exact measurable_const.sub (Finset.measurable_sum _ fun τ _ ↦
        ((hcw τ).measurable.comp hmf).mul_const _)
    refine measurable_const.mul (Finset.measurable_sum _ fun I _ ↦
      Finset.measurable_sum _ fun σs _ ↦ ?_)
    have hw_m : Measurable (fun ω : Ω ↦
        ∏ ℓ : Fin (2 * k), replicaWeight h (mskField β' N (g ω)) (σs ℓ)) :=
      Finset.measurable_prod _ fun ℓ _ ↦ (hcw (σs ℓ)).measurable.comp hmf
    have hT_m : Measurable (fun ω : Ω ↦ ∏ m_idx : Fin p,
        replicaCovDiff Δ2 species s β' h q (g ω) σs (I m_idx).1 (I m_idx).2) :=
      Finset.measurable_prod _ fun m_idx _ ↦
        measurable_replicaCovDiff Δ2 species s β' h q hmeas_g σs _ _
    have hint_m : Measurable (fun ω : Ω ↦ ∫ z, sepDerivProd VR (pairOccCount I)
        (gaussianSmartPath (quenchedProbeVec β' h (g ω) σs) (limitGaussVec σ₀) r z) ∂P_ηξ) := by
      let coeff_fn : Ω → Fin (2 * k) → Fin N → ℝ :=
        fun ω ℓ j ↦ centeredSpin β' h (g ω) (σs ℓ) j
      have hcf_m : Measurable coeff_fn :=
        Measurable.of_eval fun ℓ ↦ Measurable.of_eval fun j ↦ hcs_m (σs ℓ) j
      let H_int : ((Fin (2 * k) → Fin N → ℝ) ×
          ((Fin N → ℝ) × (Fin (2 * k) → ℝ))) → ℝ :=
        fun q_pair ↦ sepDerivProd VR (pairOccCount I) (fun ℓ ↦
          Real.sqrt r * ((1 / Real.sqrt N) * ∑ j : Fin N, q_pair.2.1 j * q_pair.1 ℓ j) +
            Real.sqrt (1 - r) * (q_pair.2.2 ℓ * σ₀))
      have hH_cont : Continuous H_int :=
        ((contDiff_sepDerivProd hVR_cd (pairOccCount I) (k := ⊤)).continuous).comp
          (continuous_pi fun _ ↦ by fun_prop)
      have hm_comp : Measurable
          ((fun x ↦ ∫ y, H_int (x, y) ∂P_ηξ) ∘ coeff_fn) :=
        (hH_cont.stronglyMeasurable.integral_prod_right' (ν := P_ηξ)).measurable.comp hcf_m
      have heq_fn : (fun ω : Ω ↦ ∫ z, sepDerivProd VR (pairOccCount I)
          (gaussianSmartPath (quenchedProbeVec β' h (g ω) σs) (limitGaussVec σ₀) r z) ∂P_ηξ) =
          ((fun x ↦ ∫ y, H_int (x, y) ∂P_ηξ) ∘ coeff_fn) := by
        ext ω; dsimp only [Function.comp_apply, H_int, coeff_fn]
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        exact congrArg (sepDerivProd VR (pairOccCount I)) (funext fun ℓ ↦ by
          simp [gaussianSmartPath_apply, quenchedProbeVec_apply, limitGaussVec_apply])
      rw [heq_fn]; exact hm_comp
    exact (hw_m.mul hT_m).mul hint_m
  · dsimp only [smartPathQuenchedPsi]
    obtain ⟨hw_nn, _, hw_sum⟩ := replicaWeight_bounds h (mskField β' N (g ω))
    have hw_prod_sum : ∑ σs : Fin (2 * k) → Fin N → Bool,
        ∏ ℓ : Fin (2 * k), replicaWeight h (mskField β' N (g ω)) (σs ℓ) = 1 := by
      rw [← Fintype.prod_sum
        (fun (_ : Fin (2 * k)) (σ : Fin N → Bool) ↦ replicaWeight h (mskField β' N (g ω)) σ)]
      simp [hw_sum]
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hσs_le : ∀ (I : Fin p → Fin (2 * k) × Fin (2 * k))
        (σs : Fin (2 * k) → Fin N → Bool),
        |(∏ ℓ : Fin (2 * k), replicaWeight h (mskField β' N (g ω)) (σs ℓ)) *
          (∏ m_idx : Fin p,
            replicaCovDiff Δ2 species s β' h q (g ω) σs (I m_idx).1 (I m_idx).2) *
          ∫ z, sepDerivProd VR (pairOccCount I)
            (gaussianSmartPath (quenchedProbeVec β' h (g ω) σs) (limitGaussVec σ₀) r z) ∂P_ηξ| ≤
        (∏ ℓ : Fin (2 * k), replicaWeight h (mskField β' N (g ω)) (σs ℓ)) * (Tmax * Cmax) := by
      intro I σs
      have hw_p_nn : 0 ≤ ∏ ℓ : Fin (2 * k), replicaWeight h (mskField β' N (g ω)) (σs ℓ) :=
        Finset.prod_nonneg fun ℓ _ ↦ hw_nn (σs ℓ)
      rw [abs_mul, abs_mul, abs_of_nonneg hw_p_nn, Finset.abs_prod]
      have hT_le : (∏ m_idx : Fin p,
          |replicaCovDiff Δ2 species s β' h q (g ω) σs (I m_idx).1 (I m_idx).2|) ≤ Tmax := by
        dsimp only [Tmax]
        calc ∏ m_idx : Fin p,
              |replicaCovDiff Δ2 species s β' h q (g ω) σs (I m_idx).1 (I m_idx).2|
            ≤ ∏ _m_idx : Fin p, (5 * Dsum) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun m_idx _ ↦
                abs_replicaCovDiff_le hN hΔ2 species s β' h hq_mem (g ω) σs _ _
          _ = (5 * Dsum) ^ p := by simp
      have hG_le : |∫ z, sepDerivProd VR (pairOccCount I)
          (gaussianSmartPath (quenchedProbeVec β' h (g ω) σs) (limitGaussVec σ₀) r z) ∂P_ηξ| ≤
          Cmax := by
        have hCI_le : C_I I ≤ Cmax :=
          Finset.single_le_sum (fun J _ ↦ hCI_nn J) (Finset.mem_univ I)
        have hG_cont : Continuous (sepDerivProd VR (pairOccCount I)) :=
          (contDiff_sepDerivProd hVR_cd (pairOccCount I) (k := ⊤)).continuous
        have hsp_m : Measurable
            (gaussianSmartPath (quenchedProbeVec β' h (g ω) σs) (limitGaussVec σ₀) r) := by
          refine Measurable.of_eval fun ℓ ↦ ?_
          simp only [gaussianSmartPath_apply, quenchedProbeVec_apply, limitGaussVec_apply]
          fun_prop
        calc |∫ z, sepDerivProd VR (pairOccCount I)
                (gaussianSmartPath (quenchedProbeVec β' h (g ω) σs) (limitGaussVec σ₀) r z) ∂P_ηξ|
            ≤ ∫ z, |sepDerivProd VR (pairOccCount I)
                (gaussianSmartPath (quenchedProbeVec β' h (g ω) σs) (limitGaussVec σ₀) r z)|
                ∂P_ηξ := abs_integral_le_integral_abs
          _ ≤ ∫ _z, C_I I ∂P_ηξ :=
              integral_mono
                (Integrable.of_bound ((hG_cont.abs.measurable.comp hsp_m).aestronglyMeasurable)
                  (C_I I) (ae_of_all _ fun z ↦ by
                    rw [Real.norm_eq_abs, abs_abs]; simpa using (hCI I _).1))
                (integrable_const _) fun z ↦ by simpa using (hCI I _).1
          _ = C_I I := by simp [P_ηξ]
          _ ≤ Cmax := hCI_le
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hT_le hG_le (abs_nonneg _) hTmax_nn) hw_p_nn
    calc (1 / 2 : ℝ) ^ p *
          |∑ I : Fin p → Fin (2 * k) × Fin (2 * k),
            ∑ σs : Fin (2 * k) → Fin N → Bool,
              (∏ ℓ : Fin (2 * k), replicaWeight h (mskField β' N (g ω)) (σs ℓ)) *
                (∏ m_idx : Fin p,
                  replicaCovDiff Δ2 species s β' h q (g ω) σs (I m_idx).1 (I m_idx).2) *
                ∫ z, sepDerivProd VR (pairOccCount I)
                  (gaussianSmartPath (quenchedProbeVec β' h (g ω) σs) (limitGaussVec σ₀) r z)
                  ∂P_ηξ|
        ≤ (1 / 2 : ℝ) ^ p *
            ∑ I : Fin p → Fin (2 * k) × Fin (2 * k),
              ∑ σs : Fin (2 * k) → Fin N → Bool,
                (∏ ℓ : Fin (2 * k), replicaWeight h (mskField β' N (g ω)) (σs ℓ)) *
                  (Tmax * Cmax) :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun I _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun σs _ ↦ hσs_le I σs))) (by positivity)
      _ = Bp := by
          simp_rw [← Finset.sum_mul, hw_prod_sum]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
            Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
          dsimp only [Bp]; push_cast; ring
  · dsimp only [smartPathQuenchedPsi]
    refine continuousOn_const.mul (continuousOn_finsetSum _ fun I _ ↦
      continuousOn_finsetSum _ fun σs _ ↦ continuousOn_const.mul ?_)
    refine Continuous.continuousOn ?_
    rw [continuous_iff_seqContinuous]
    intro r_seq r₀ hr_lim
    have hG_cont : Continuous (sepDerivProd VR (pairOccCount I)) :=
      (contDiff_sepDerivProd hVR_cd (pairOccCount I) (k := ⊤)).continuous
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C_I I)
      (Eventually.of_forall fun m_seq ↦ by
        have hsp_m : Measurable (gaussianSmartPath
            (quenchedProbeVec β' h (g ω) σs) (limitGaussVec σ₀) (r_seq m_seq)) := by
          refine Measurable.of_eval fun ℓ ↦ ?_
          simp only [gaussianSmartPath_apply, quenchedProbeVec_apply, limitGaussVec_apply]
          fun_prop
        exact (hG_cont.measurable.comp hsp_m).aestronglyMeasurable)
      (Eventually.of_forall fun m_seq ↦ Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs]; simpa using (hCI I _).1)
      (integrable_const _)
      (Eventually.of_forall fun z ↦ ?_)
    have hpath : Filter.Tendsto
        (fun m_seq ↦ gaussianSmartPath
          (quenchedProbeVec β' h (g ω) σs) (limitGaussVec σ₀) (r_seq m_seq) z)
        Filter.atTop (nhds (gaussianSmartPath
          (quenchedProbeVec β' h (g ω) σs) (limitGaussVec σ₀) r₀ z)) := by
      refine tendsto_pi_nhds.mpr fun ℓ ↦ ?_
      simp only [gaussianSmartPath_apply]
      exact ((Real.continuous_sqrt.continuousAt.tendsto.comp hr_lim).mul_const _).add
        ((Real.continuous_sqrt.comp (continuous_const.sub continuous_id)
          |>.continuousAt.tendsto.comp hr_lim).mul_const _)
    exact hG_cont.continuousAt.tendsto.comp hpath

private lemma smartPathQuenchedPsi_zero_eq_zero {m N k p : ℕ} (hp : p < 2 * k)
    (Δ2 : Matrix (Fin m) (Fin m) ℝ) (species : Fin N → Fin m) (s : Fin m)
    (β' h σ₀ : ℝ) (q : Fin m → ℝ) {VR : ℝ → ℝ} (hVR_cd : ContDiff ℝ (⊤ : ℕ∞) VR)
    (hVR_fb : ∀ d : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, |iteratedDeriv d VR y| ≤ M)
    (hVR_mean0 : ∫ z : ℝ, VR (z * σ₀) ∂gaussianReal 0 1 = 0)
    (P_η : Measure (Fin N → ℝ)) [IsProbabilityMeasure P_η] (g₀ : Fin N → Fin N → ℝ) :
    smartPathQuenchedPsi Δ2 species s β' h σ₀ q VR P_η k p 0 g₀ = 0 := by
  dsimp only [smartPathQuenchedPsi]
  rw [mul_eq_zero]; right
  refine Finset.sum_eq_zero fun I _ ↦ ?_
  obtain ⟨ℓ₀, hℓ₀_le⟩ := exists_pairOccCount_le_one_of_lt hp I
  have hpath0 : ∀ (σs : Fin (2 * k) → Fin N → Bool)
      (z : (Fin N → ℝ) × (Fin (2 * k) → ℝ)),
      gaussianSmartPath (quenchedProbeVec β' h g₀ σs) (limitGaussVec σ₀) 0 z =
        limitGaussVec σ₀ z := fun _ _ ↦ by simp [gaussianSmartPath_zero]
  simp_rw [hpath0, ← Finset.sum_mul]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hℓ₀_le with h0 | h1
  · suffices hint0 : ∫ z, sepDerivProd VR (pairOccCount I) (limitGaussVec σ₀ z)
        ∂(smartPathJointMeasure P_η) = 0 by rw [hint0, mul_zero]
    let P_ξ : Measure (Fin (2 * k) → ℝ) := Measure.pi (fun _ : Fin (2 * k) ↦ gaussianReal 0 1)
    obtain ⟨C_I, _, hCI⟩ := sepDerivProd_c2_bounds hVR_cd hVR_fb (pairOccCount I)
    have hcont_ξ : Continuous (fun z : Fin (2 * k) → ℝ ↦
        sepDerivProd VR (pairOccCount I) (fun ℓ ↦ z ℓ * σ₀)) :=
      ((contDiff_sepDerivProd hVR_cd (pairOccCount I) (k := ⊤)).continuous).comp
        (continuous_pi fun ℓ ↦ (continuous_apply ℓ).mul continuous_const)
    have hint_ξ : Integrable (fun z : Fin (2 * k) → ℝ ↦
        sepDerivProd VR (pairOccCount I) (fun ℓ ↦ z ℓ * σ₀)) P_ξ :=
      Integrable.of_bound hcont_ξ.aestronglyMeasurable C_I
        (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; simpa using (hCI (fun ℓ ↦ z ℓ * σ₀)).1)
    have hl_eq : ∀ z : (Fin N → ℝ) × (Fin (2 * k) → ℝ),
        limitGaussVec σ₀ z = fun ℓ ↦ z.2 ℓ * σ₀ := fun _ ↦ by ext ℓ; simp
    simp_rw [hl_eq]
    rw [smartPathJointMeasure_def, MeasureTheory.integral_prod _ (hint_ξ.comp_snd P_η)]
    simp only [integral_const, probReal_univ, one_smul, sepDerivProd_apply]
    obtain ⟨hind_ξ, hlaw_ξ⟩ := stdGaussianPi_indep_and_law (2 * k)
    have haesm : ∀ ℓ : Fin (2 * k), AEStronglyMeasurable
        (fun y : ℝ ↦ iteratedDeriv (pairOccCount I ℓ) VR (y * σ₀))
        (P_ξ.map fun z : Fin (2 * k) → ℝ ↦ z ℓ) :=
      fun ℓ ↦ (((contDiff_iteratedDeriv_of_smooth hVR_cd _).continuous).comp
        (continuous_id.mul continuous_const)).aestronglyMeasurable
    change ∫ z : Fin (2 * k) → ℝ,
        (∏ ℓ : Fin (2 * k), iteratedDeriv (pairOccCount I ℓ) VR (z ℓ * σ₀)) ∂P_ξ = 0
    rw [hind_ξ.integral_fun_prod_comp (fun ℓ ↦ (measurable_pi_apply ℓ).aemeasurable) haesm]
    refine Finset.prod_eq_zero (Finset.mem_univ ℓ₀) ?_
    rw [h0]; simp only [iteratedDeriv_zero]
    have hm := (hlaw_ξ ℓ₀).map_eq
    have haesm_VR : AEStronglyMeasurable (fun y : ℝ ↦ VR (y * σ₀))
        (P_ξ.map fun z : Fin (2 * k) → ℝ ↦ z ℓ₀) :=
      ((hVR_cd.continuous.comp (continuous_id.mul continuous_const))).aestronglyMeasurable
    calc ∫ z : Fin (2 * k) → ℝ, VR (z ℓ₀ * σ₀) ∂P_ξ
        = ∫ y : ℝ, VR (y * σ₀) ∂(P_ξ.map fun z ↦ z ℓ₀) :=
          (integral_map (hlaw_ξ ℓ₀).aemeasurable haesm_VR).symm
      _ = ∫ y : ℝ, VR (y * σ₀) ∂gaussianReal 0 1 := by rw [hm]
      _ = 0 := hVR_mean0
  · rw [sum_replica_offDiag_vanish Δ2 species s β' h q g₀ I h1, zero_mul]

private lemma smartPathQuenchedPsi_hasDerivAt {m N k p : ℕ}
    {Δ2 : Matrix (Fin m) (Fin m) ℝ} (hΔ2 : ∀ a b, 0 ≤ Δ2 a b)
    {species : Fin N → Fin m} {s : Fin m}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {g : Ω → Fin N → Fin N → ℝ} {η : Ω → Fin N → ℝ}
    (hprobe : IsMskProbe Δ2 species s P g η)
    (β' h σ₀ : ℝ) {q : Fin m → ℝ}
    (hσ₀_sq : σ₀ ^ 2 = (Δ2 * Matrix.diagonal (lamN N species)).mulVec (1 - q) s)
    {VR : ℝ → ℝ} (hVR_cd : ContDiff ℝ (⊤ : ℕ∞) VR)
    (hVR_fb : ∀ d : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, |iteratedDeriv d VR y| ≤ M)
    (g₀ : Fin N → Fin N → ℝ) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt
      (fun s_param ↦ smartPathQuenchedPsi Δ2 species s β' h σ₀ q VR (P.map η) k p s_param g₀)
      (smartPathQuenchedPsi Δ2 species s β' h σ₀ q VR (P.map η) k (p + 1) r g₀) r := by
  let P_η := P.map η
  have hη_meas : Measurable η :=
    Measurable.of_eval ((isMskProbe_def Δ2 species s P g η).mp hprobe).1
  have : IsProbabilityMeasure P_η :=
    (Measure.isProbabilityMeasure_map_iff hη_meas.aemeasurable).mpr ‹_›
  let P_ηξ := smartPathJointMeasure (n := 2 * k) P_η
  obtain ⟨hv_gauss, hv_mean, _⟩ := limitGaussVec_gaussian_props (N := N) (n := 2 * k) P_η σ₀
  have hterm : ∀ (I : Fin p → Fin (2 * k) × Fin (2 * k))
      (σs : Fin (2 * k) → Fin N → Bool),
      HasDerivAt (fun s_param ↦ ∫ z, sepDerivProd VR (pairOccCount I)
          (gaussianSmartPath (quenchedProbeVec β' h g₀ σs) (limitGaussVec σ₀) s_param z) ∂P_ηξ)
        ((1 / 2 : ℝ) * ∑ i : Fin (2 * k), ∑ j : Fin (2 * k),
          replicaCovDiff Δ2 species s β' h q g₀ σs i j *
            ∫ z, sepDerivProd VR (fun ℓ ↦ pairOccCount I ℓ +
              ((if ℓ = j then 1 else 0) + (if ℓ = i then 1 else 0)))
              (gaussianSmartPath (quenchedProbeVec β' h g₀ σs) (limitGaussVec σ₀) r z) ∂P_ηξ)
        r := by
    intro I σs
    obtain ⟨hu_g, hu_m, huv_ind, hcov_d⟩ :=
      quenchedProbeVec_joint_props hΔ2 hprobe β' h σ₀ hσ₀_sq g₀ σs
    have hF_cd : ContDiff ℝ 2 (sepDerivProd VR (pairOccCount I)) :=
      contDiff_sepDerivProd hVR_cd (pairOccCount I) (k := 2)
    obtain ⟨CF, _, hCF⟩ := sepDerivProd_c2_bounds hVR_cd hVR_fb (pairOccCount I)
    have hF_poly : ∃ (C : ℝ) (m_deg : ℕ), ∀ x : Fin (2 * k) → ℝ,
        |sepDerivProd VR (pairOccCount I) x| ≤ C * (1 + ‖x‖) ^ m_deg ∧
          ‖fderiv ℝ (sepDerivProd VR (pairOccCount I)) x‖ ≤ C * (1 + ‖x‖) ^ m_deg ∧
          ‖iteratedFDeriv ℝ 2 (sepDerivProd VR (pairOccCount I)) x‖ ≤
            C * (1 + ‖x‖) ^ m_deg :=
      ⟨CF, 0, fun x ↦ by simpa using hCF x⟩
    have hd := hasDerivAt_integral_gaussianSmartPath hu_g hv_gauss hu_m hv_mean huv_ind
      hF_cd hF_poly hr
    refine hd.congr_deriv ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hcov_d i j]; congr 1
    exact integral_congr_ae (ae_of_all _ fun _ ↦ sepDerivProd_fderiv2 hVR_cd (pairOccCount I) _ i j)
  have hsum_d : HasDerivAt
      (fun s_param ↦ smartPathQuenchedPsi Δ2 species s β' h σ₀ q VR P_η k p s_param g₀)
      ((1 / 2 : ℝ) ^ p * ∑ I : Fin p → Fin (2 * k) × Fin (2 * k),
        ∑ σs : Fin (2 * k) → Fin N → Bool,
          (∏ ℓ : Fin (2 * k), replicaWeight h (mskField β' N g₀) (σs ℓ)) *
            (∏ m_idx : Fin p,
              replicaCovDiff Δ2 species s β' h q g₀ σs (I m_idx).1 (I m_idx).2) *
            ((1 / 2 : ℝ) * ∑ i : Fin (2 * k), ∑ j : Fin (2 * k),
              replicaCovDiff Δ2 species s β' h q g₀ σs i j *
                ∫ z, sepDerivProd VR (fun ℓ ↦ pairOccCount I ℓ +
                  ((if ℓ = j then 1 else 0) + (if ℓ = i then 1 else 0)))
                  (gaussianSmartPath (quenchedProbeVec β' h g₀ σs) (limitGaussVec σ₀) r z) ∂P_ηξ))
      r := by
    dsimp only [smartPathQuenchedPsi]
    exact (HasDerivAt.fun_sum fun I _ ↦ HasDerivAt.fun_sum fun σs _ ↦
      (hterm I σs).const_mul _).const_mul _
  refine hsum_d.congr_deriv ?_
  dsimp only [smartPathQuenchedPsi]
  rw [pow_succ, mul_comm ((1 / 2 : ℝ) ^ p) (1 / 2 : ℝ), mul_assoc]
  have hpull_half :
      ((1 / 2 : ℝ) ^ p * ∑ I : Fin p → Fin (2 * k) × Fin (2 * k),
        ∑ σs : Fin (2 * k) → Fin N → Bool,
          (∏ ℓ : Fin (2 * k), replicaWeight h (mskField β' N g₀) (σs ℓ)) *
            (∏ m_idx : Fin p,
              replicaCovDiff Δ2 species s β' h q g₀ σs (I m_idx).1 (I m_idx).2) *
            ((1 / 2 : ℝ) * ∑ i : Fin (2 * k), ∑ j : Fin (2 * k),
              replicaCovDiff Δ2 species s β' h q g₀ σs i j *
                ∫ z, sepDerivProd VR (fun ℓ ↦ pairOccCount I ℓ +
                  ((if ℓ = j then 1 else 0) + (if ℓ = i then 1 else 0)))
                  (gaussianSmartPath (quenchedProbeVec β' h g₀ σs) (limitGaussVec σ₀) r z)
                  ∂P_ηξ)) =
      (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ p *
        ∑ I : Fin p → Fin (2 * k) × Fin (2 * k),
          ∑ i : Fin (2 * k), ∑ j : Fin (2 * k),
            ∑ σs : Fin (2 * k) → Fin N → Bool,
              (∏ ℓ : Fin (2 * k), replicaWeight h (mskField β' N g₀) (σs ℓ)) *
                ((∏ m_idx : Fin p,
                  replicaCovDiff Δ2 species s β' h q g₀ σs (I m_idx).1 (I m_idx).2) *
                  replicaCovDiff Δ2 species s β' h q g₀ σs i j) *
                ∫ z, sepDerivProd VR (fun ℓ ↦ pairOccCount I ℓ +
                  ((if ℓ = i then 1 else 0) + (if ℓ = j then 1 else 0)))
                  (gaussianSmartPath (quenchedProbeVec β' h g₀ σs) (limitGaussVec σ₀) r z)
                  ∂P_ηξ) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    refine Finset.sum_congr rfl fun σs _ ↦ ?_
    have hadd_comm : (fun ℓ : Fin (2 * k) ↦ pairOccCount I ℓ +
        ((if ℓ = j then 1 else 0) + (if ℓ = i then 1 else 0))) =
        fun ℓ : Fin (2 * k) ↦ pairOccCount I ℓ +
          ((if ℓ = i then 1 else 0) + (if ℓ = j then 1 else 0)) := by ext ℓ; omega
    rw [hadd_comm]; ring
  rw [hpull_half]; congr 2
  let esnoc : ((Fin (2 * k) × Fin (2 * k)) × (Fin p → Fin (2 * k) × Fin (2 * k))) ≃
      (Fin (p + 1) → Fin (2 * k) × Fin (2 * k)) :=
    Fin.snocEquiv fun _ : Fin (p + 1) ↦ Fin (2 * k) × Fin (2 * k)
  conv_rhs => rw [← Equiv.sum_comp esnoc, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  refine Finset.sum_congr rfl fun σs _ ↦ ?_
  have hesnoc_eq : esnoc ((i, j), I) = Fin.snoc I (i, j) := rfl
  rw [hesnoc_eq, pairOccCount_snoc, Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]; ring

private lemma smartPathQuenchedPsi_top_bound {m N k : ℕ} (hN : 0 < N) (hk : 1 ≤ k)
    {Δ2 : Matrix (Fin m) (Fin m) ℝ} (hΔ2 : ∀ a b, 0 ≤ Δ2 a b)
    {species : Fin N → Fin m} (hlamN_pos : ∀ t, 0 < lamN N species t) (s : Fin m)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {g : Ω → Fin N → Fin N → ℝ} {η : Ω → Fin N → ℝ}
    (hprobe : IsMskProbe Δ2 species s P g η)
    (β' h σ₀ : ℝ) {q : Fin m → ℝ} (hq_mem : q ∈ Set.Icc (0 : Fin m → ℝ) 1)
    (hσ₀_sq : σ₀ ^ 2 = (Δ2 * Matrix.diagonal (lamN N species)).mulVec (1 - q) s)
    {U : ℝ → ℝ} (hU : HasGaussianDerivMoments U)
    {R KU : ℝ} (hR : 1 ≤ R) (hKU_nn : 0 ≤ KU)
    (hKU : ∀ {o : ℕ}, o ≤ 4 * k → ∀ {v : ℝ≥0}, (v : ℝ) ≤ 5 * (∑ t : Fin m, Δ2 s t) + 1 →
      let cR := ∫ z : ℝ, truncSmoothU U R (z * σ₀) ∂gaussianReal 0 1
      let VR : ℝ → ℝ := fun x ↦ truncSmoothU U R x - cR
      ∫ x : ℝ, |iteratedDeriv o VR x| ^ (2 * k) ∂gaussianReal 0 v ≤ KU)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (ω : Ω) :
    let cR := ∫ z : ℝ, truncSmoothU U R (z * σ₀) ∂gaussianReal 0 1
    let VR : ℝ → ℝ := fun x ↦ truncSmoothU U R x - cR
    |smartPathQuenchedPsi Δ2 species s β' h σ₀ q VR (P.map η) k (2 * k) r (g ω)| ≤
      ((1 / 2 : ℝ) ^ (2 * k) * (((2 * k) ^ 2 : ℕ) ^ (2 * k) : ℝ) *
        ((2 * k : ℝ) * KU) * ((2 * k : ℝ) * (4 : ℝ) ^ (2 * k + 1))) *
        ∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
          replicaWeight h (mskField β' N (g ω)) σ₁ *
            replicaWeight h (mskField β' N (g ω)) σ₂ *
            ((Δ2 * Matrix.diagonal (lamN N species)).mulVec
              (fun t ↦ speciesOverlap species σ₁ σ₂ t - q t) s) ^ (2 * k) := by
  intro cR VR
  let Dsum : ℝ := ∑ t : Fin m, Δ2 s t
  let Vmax : ℝ := 5 * Dsum + 1
  let P_η := P.map η
  have hη_meas : Measurable η :=
    Measurable.of_eval ((isMskProbe_def Δ2 species s P g η).mp hprobe).1
  have : IsProbabilityMeasure P_η :=
    (Measure.isProbabilityMeasure_map_iff hη_meas.aemeasurable).mpr ‹_›
  let P_ηξ := smartPathJointMeasure (n := 2 * k) P_η
  obtain ⟨hv_gauss, hv_mean, hv_cov⟩ := limitGaussVec_gaussian_props (N := N) (n := 2 * k) P_η σ₀
  have hU_cd : ContDiff ℝ (⊤ : ℕ∞) U := (hasGaussianDerivMoments_iff.mp hU).1
  have hVR_cd : ContDiff ℝ (⊤ : ℕ∞) VR := (contDiff_truncSmoothU hU_cd R).sub contDiff_const
  have hVR_fb := centered_truncSmoothU_deriv_bdd hU_cd hR cR
  have hinner_G_le : ∀ (I : Fin (2 * k) → Fin (2 * k) × Fin (2 * k))
      (σs : Fin (2 * k) → Fin N → Bool),
      |∫ z, sepDerivProd VR (pairOccCount I)
        (gaussianSmartPath (quenchedProbeVec β' h (g ω) σs) (limitGaussVec σ₀) r z) ∂P_ηξ| ≤
        (2 * k : ℝ) * KU := by
    intro I σs
    obtain ⟨hu_g, hu_m, huv_ind, hcd⟩ :=
      quenchedProbeVec_joint_props hΔ2 hprobe β' h σ₀ hσ₀_sq (g ω) σs
    obtain ⟨C_I, _, hCI⟩ := sepDerivProd_c2_bounds hVR_cd hVR_fb (pairOccCount I)
    have hG_cont : Continuous (sepDerivProd VR (pairOccCount I)) :=
      (contDiff_sepDerivProd hVR_cd (pairOccCount I) (k := ⊤)).continuous
    have hsp_m : Measurable
        (gaussianSmartPath (quenchedProbeVec β' h (g ω) σs) (limitGaussVec σ₀) r) := by
      refine Measurable.of_eval fun ℓ ↦ ?_
      simp only [gaussianSmartPath_apply, quenchedProbeVec_apply, limitGaussVec_apply]
      fun_prop
    have hint_abs : Integrable (fun z ↦ |sepDerivProd VR (pairOccCount I)
        (gaussianSmartPath (quenchedProbeVec β' h (g ω) σs) (limitGaussVec σ₀) r z)|) P_ηξ :=
      Integrable.of_bound ((hG_cont.abs.measurable.comp hsp_m).aestronglyMeasurable) C_I
        (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs, abs_abs]; simpa using (hCI _).1)
    have hterm_int : ∀ ℓ : Fin (2 * k), Integrable
        (fun z ↦ |iteratedDeriv (pairOccCount I ℓ) VR
          (gaussianSmartPath (quenchedProbeVec β' h (g ω) σs) (limitGaussVec σ₀) r z ℓ)| ^
          (2 * k)) P_ηξ := by
      intro ℓ
      obtain ⟨Mℓ, _, hMℓ⟩ := hVR_fb (pairOccCount I ℓ)
      have hcℓ : Continuous (fun y : ℝ ↦ |iteratedDeriv (pairOccCount I ℓ) VR y| ^ (2 * k)) :=
        (((contDiff_iteratedDeriv_of_smooth hVR_cd _).continuous).abs).pow (2 * k)
      exact Integrable.of_bound
        ((hcℓ.measurable.comp ((measurable_pi_apply ℓ).comp hsp_m)).aestronglyMeasurable)
        (Mℓ ^ (2 * k)) (ae_of_all _ fun z ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hMℓ _) (2 * k))
    have hcoord_le : ∀ ℓ : Fin (2 * k),
        ∫ z, |iteratedDeriv (pairOccCount I ℓ) VR
          (gaussianSmartPath (quenchedProbeVec β' h (g ω) σs) (limitGaussVec σ₀) r z ℓ)| ^
          (2 * k) ∂P_ηξ ≤ KU := by
      intro ℓ
      have huv_j : HasGaussianLaw
          (fun z ↦ (quenchedProbeVec β' h (g ω) σs z, limitGaussVec σ₀ z)) P_ηξ :=
        huv_ind.hasGaussianLaw hu_g hv_gauss
      let Lℓ : ((Fin (2 * k) → ℝ) × (Fin (2 * k) → ℝ)) →L[ℝ] ℝ :=
        Real.sqrt r • ((ContinuousLinearMap.proj ℓ).comp (ContinuousLinearMap.fst ℝ _ _)) +
          Real.sqrt (1 - r) •
            ((ContinuousLinearMap.proj ℓ).comp (ContinuousLinearMap.snd ℝ _ _))
      have hZℓ_gauss : HasGaussianLaw
          (fun z ↦ gaussianSmartPath (quenchedProbeVec β' h (g ω) σs) (limitGaussVec σ₀) r z ℓ)
          P_ηξ := by
        convert huv_j.map_fun Lℓ using 1
        ext z; simp [Lℓ, gaussianSmartPath_apply]
      have hZℓ_mean :
          ∫ z, gaussianSmartPath (quenchedProbeVec β' h (g ω) σs) (limitGaussVec σ₀) r z ℓ ∂P_ηξ =
            0 := by
        simp only [gaussianSmartPath_apply]
        rw [integral_add (((hu_g.eval ℓ).integrable).const_mul _)
          (((hv_gauss.eval ℓ).integrable).const_mul _),
          integral_const_mul, integral_const_mul, hu_m ℓ, hv_mean ℓ]
        ring
      let v_var : ℝ≥0 := Var[fun z ↦
        gaussianSmartPath (quenchedProbeVec β' h (g ω) σs) (limitGaussVec σ₀) r z ℓ; P_ηξ].toNNReal
      have hZℓ_law : P_ηξ.map (fun z ↦
          gaussianSmartPath (quenchedProbeVec β' h (g ω) σs) (limitGaussVec σ₀) r z ℓ) =
          gaussianReal 0 v_var := by
        rw [hZℓ_gauss.map_eq_gaussianReal, hZℓ_mean]
      have hv_var_le : (v_var : ℝ) ≤ Vmax := by
        have hvar_nn : 0 ≤ Var[fun z ↦
            gaussianSmartPath (quenchedProbeVec β' h (g ω) σs) (limitGaussVec σ₀) r z ℓ; P_ηξ] :=
          variance_nonneg _ _
        dsimp only [v_var]
        rw [Real.coe_toNNReal _ hvar_nn,
          variance_eq_integral hZℓ_gauss.integrable.aemeasurable, hZℓ_mean]
        simp only [sub_zero]
        have huv_orth :
            ∫ z, quenchedProbeVec β' h (g ω) σs z ℓ * limitGaussVec σ₀ z ℓ ∂P_ηξ = 0 := by
          have hind_ℓ := huv_ind.comp (measurable_pi_apply ℓ) (measurable_pi_apply ℓ)
          change ∫ z, ((fun f : Fin (2 * k) → ℝ ↦ f ℓ) ∘ quenchedProbeVec β' h (g ω) σs) z *
            ((fun f : Fin (2 * k) → ℝ ↦ f ℓ) ∘ limitGaussVec σ₀) z ∂P_ηξ = 0
          rw [hind_ℓ.integral_fun_mul_eq_mul_integral
            (hu_g.eval ℓ).integrable.aestronglyMeasurable
            (hv_gauss.eval ℓ).integrable.aestronglyMeasurable]
          dsimp only [Function.comp_apply]
          rw [hu_m ℓ, hv_mean ℓ, mul_zero]
        have hsq_exp : (fun z ↦
            (gaussianSmartPath (quenchedProbeVec β' h (g ω) σs) (limitGaussVec σ₀) r z ℓ) ^ 2) =
            fun z ↦ r * (quenchedProbeVec β' h (g ω) σs z ℓ) ^ 2 +
              (1 - r) * (limitGaussVec σ₀ z ℓ) ^ 2 +
              (2 * Real.sqrt r * Real.sqrt (1 - r)) *
                (quenchedProbeVec β' h (g ω) σs z ℓ * limitGaussVec σ₀ z ℓ) := by
          ext z; simp only [gaussianSmartPath_apply]
          have hr1 : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr.1.le
          have hr2 : Real.sqrt (1 - r) ^ 2 = 1 - r := Real.sq_sqrt (by linarith [hr.2])
          nlinarith
        have hu_l2 : MemLp (fun z ↦ quenchedProbeVec β' h (g ω) σs z ℓ) 2 P_ηξ :=
          (hu_g.eval ℓ).memLp (by simp)
        have hv_l2 : MemLp (fun z ↦ limitGaussVec σ₀ z ℓ) 2 P_ηξ :=
          (hv_gauss.eval ℓ).memLp (by simp)
        have hu2_int : Integrable (fun z ↦ (quenchedProbeVec β' h (g ω) σs z ℓ) ^ 2) P_ηξ := by
          have heq : (fun z ↦ (quenchedProbeVec β' h (g ω) σs z ℓ) ^ 2) =
              fun z ↦ quenchedProbeVec β' h (g ω) σs z ℓ * quenchedProbeVec β' h (g ω) σs z ℓ := by
            ext z; ring
          rw [heq]; exact hu_l2.integrable_mul hu_l2
        have hv2_int : Integrable (fun z ↦ (limitGaussVec σ₀ z ℓ) ^ 2) P_ηξ := by
          have heq : (fun z : (Fin N → ℝ) × (Fin (2 * k) → ℝ) ↦ (limitGaussVec σ₀ z ℓ) ^ 2) =
              fun z ↦ limitGaussVec σ₀ z ℓ * limitGaussVec σ₀ z ℓ := by ext z; ring
          rw [heq]; exact hv_l2.integrable_mul hv_l2
        have huv_int : Integrable
            (fun z ↦ quenchedProbeVec β' h (g ω) σs z ℓ * limitGaussVec σ₀ z ℓ) P_ηξ :=
          hu_l2.integrable_mul hv_l2
        have h12_int : Integrable (fun z ↦
            r * (quenchedProbeVec β' h (g ω) σs z ℓ) ^ 2 +
              (1 - r) * (limitGaussVec σ₀ z ℓ) ^ 2) P_ηξ :=
          (hu2_int.const_mul r).add (hv2_int.const_mul (1 - r))
        rw [hsq_exp, integral_add h12_int (huv_int.const_mul _),
          integral_add (hu2_int.const_mul r) (hv2_int.const_mul (1 - r)),
          integral_const_mul, integral_const_mul, integral_const_mul, huv_orth, mul_zero, add_zero]
        have hu2_val : ∫ z, (quenchedProbeVec β' h (g ω) σs z ℓ) ^ 2 ∂P_ηξ =
            (1 / (N : ℝ)) * ∑ j : Fin N,
              Δ2 s (species j) * centeredSpin β' h (g ω) (σs ℓ) j ^ 2 := by
          have heq_u : ∫ z, (quenchedProbeVec β' h (g ω) σs z ℓ) ^ 2 ∂P_ηξ =
              ∫ z, quenchedProbeVec β' h (g ω) σs z ℓ * quenchedProbeVec β' h (g ω) σs z ℓ ∂P_ηξ :=
            integral_congr_ae (ae_of_all _ fun _ ↦ sq _)
          have hv2 := hv_cov ℓ ℓ; simp only [↓reduceIte] at hv2
          have hcdℓ := hcd ℓ ℓ
          simp only [replicaCovDiff_def, ↓reduceIte, ← hσ₀_sq] at hcdℓ
          linarith
        have hv2_val : ∫ z, (limitGaussVec σ₀ z ℓ) ^ 2 ∂P_ηξ = σ₀ ^ 2 := by
          have hv2 := hv_cov ℓ ℓ; simp only [↓reduceIte] at hv2
          simpa only [sq] using hv2
        rw [hu2_val, hv2_val]
        have hu2_le : (1 / (N : ℝ)) * ∑ j : Fin N,
            Δ2 s (species j) * centeredSpin β' h (g ω) (σs ℓ) j ^ 2 ≤ 4 * Dsum := by
          have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
          rw [one_div_mul_eq_div, div_le_iff₀ hN_pos]
          calc ∑ j : Fin N, Δ2 s (species j) * centeredSpin β' h (g ω) (σs ℓ) j ^ 2
              ≤ ∑ _j : Fin N, Dsum * 4 := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                have hcs : centeredSpin β' h (g ω) (σs ℓ) j ^ 2 ≤ 4 := by
                  have hb := abs_centeredSpin_le_two β' h (g ω) (σs ℓ) j
                  nlinarith [sq_abs (centeredSpin β' h (g ω) (σs ℓ) j),
                    abs_nonneg (centeredSpin β' h (g ω) (σs ℓ) j)]
                exact mul_le_mul
                  (Finset.single_le_sum (fun t _ ↦ hΔ2 s t) (Finset.mem_univ (species j)))
                  hcs (sq_nonneg _) (Finset.sum_nonneg fun t _ ↦ hΔ2 s t)
            _ = 4 * Dsum * (N : ℝ) := by simp [nsmul_eq_mul]; ring
        have hσ₀_le_D : σ₀ ^ 2 ≤ Dsum := by
          rw [hσ₀_sq]
          simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply,
            mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.sub_apply,
            Pi.one_apply]
          refine Finset.sum_le_sum fun t _ ↦ ?_
          have hqt0 : 0 ≤ q t := by simpa using hq_mem.1 t
          have hqt1 : 0 ≤ 1 - q t := sub_nonneg.mpr (by simpa using hq_mem.2 t)
          have hqt_le1 : 1 - q t ≤ 1 := by linarith
          exact (mul_le_mul (mul_le_mul_of_nonneg_left (lamN_le_one N species t) (hΔ2 s t))
            hqt_le1 hqt1 (mul_nonneg (hΔ2 s t) zero_le_one)).trans_eq (by ring)
        have hr_lt : r ≤ 1 := hr.2.le
        have h1mr_le : 1 - r ≤ 1 := by linarith [hr.1]
        have hD_nn : 0 ≤ Dsum := Finset.sum_nonneg fun t _ ↦ hΔ2 s t
        have hterm1 : r * ((1 / (N : ℝ)) * ∑ j : Fin N,
            Δ2 s (species j) * centeredSpin β' h (g ω) (σs ℓ) j ^ 2) ≤ 4 * Dsum := by
          have hsum_nn : 0 ≤ (1 / (N : ℝ)) * ∑ j : Fin N,
              Δ2 s (species j) * centeredSpin β' h (g ω) (σs ℓ) j ^ 2 :=
            mul_nonneg (by positivity)
              (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hΔ2 s _) (sq_nonneg _))
          calc r * ((1 / (N : ℝ)) * ∑ j : Fin N,
                Δ2 s (species j) * centeredSpin β' h (g ω) (σs ℓ) j ^ 2)
              ≤ 1 * (4 * Dsum) := mul_le_mul hr_lt hu2_le hsum_nn zero_le_one
            _ = 4 * Dsum := one_mul _
        have hterm2 : (1 - r) * σ₀ ^ 2 ≤ Dsum := by
          calc (1 - r) * σ₀ ^ 2 ≤ 1 * Dsum :=
                mul_le_mul h1mr_le hσ₀_le_D (sq_nonneg _) zero_le_one
            _ = Dsum := one_mul _
        dsimp only [Vmax]; linarith
      have hocc_le : pairOccCount I ℓ ≤ 4 * k := by
        simpa [Nat.mul_assoc, show 2 * (2 * k) = 4 * k by ring] using pairOccCount_le_two_mul I ℓ
      have hcℓ : Continuous (fun y : ℝ ↦ |iteratedDeriv (pairOccCount I ℓ) VR y| ^ (2 * k)) :=
        (((contDiff_iteratedDeriv_of_smooth hVR_cd _).continuous).abs).pow (2 * k)
      rw [← integral_map hZℓ_gauss.aemeasurable hcℓ.aestronglyMeasurable, hZℓ_law]
      exact hKU hocc_le hv_var_le
    calc |∫ z, sepDerivProd VR (pairOccCount I)
            (gaussianSmartPath (quenchedProbeVec β' h (g ω) σs) (limitGaussVec σ₀) r z) ∂P_ηξ|
        ≤ ∫ z, |sepDerivProd VR (pairOccCount I)
            (gaussianSmartPath (quenchedProbeVec β' h (g ω) σs) (limitGaussVec σ₀) r z)| ∂P_ηξ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ z, (∑ ℓ : Fin (2 * k),
            |iteratedDeriv (pairOccCount I ℓ) VR
              (gaussianSmartPath (quenchedProbeVec β' h (g ω) σs) (limitGaussVec σ₀) r z ℓ)| ^
              (2 * k)) ∂P_ηξ :=
          integral_mono hint_abs (integrable_finsetSum _ fun ℓ _ ↦ hterm_int ℓ)
            fun _ ↦ abs_sepDerivProd_le_sum_pow (by omega) VR (pairOccCount I) _
      _ = ∑ ℓ : Fin (2 * k), ∫ z,
            |iteratedDeriv (pairOccCount I ℓ) VR
              (gaussianSmartPath (quenchedProbeVec β' h (g ω) σs) (limitGaussVec σ₀) r z ℓ)| ^
              (2 * k) ∂P_ηξ := integral_finsetSum _ fun ℓ _ ↦ hterm_int ℓ
      _ ≤ ∑ _ℓ : Fin (2 * k), KU := Finset.sum_le_sum fun ℓ _ ↦ hcoord_le ℓ
      _ = (2 * k : ℝ) * KU := by simp [nsmul_eq_mul]
  let M₂ω := ∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
    replicaWeight h (mskField β' N (g ω)) σ₁ *
      replicaWeight h (mskField β' N (g ω)) σ₂ *
      ((Δ2 * Matrix.diagonal (lamN N species)).mulVec
        (fun t ↦ speciesOverlap species σ₁ σ₂ t - q t) s) ^ (2 * k)
  obtain ⟨hw_nn, _, _⟩ := replicaWeight_bounds h (mskField β' N (g ω))
  have hI_le : ∀ I : Fin (2 * k) → Fin (2 * k) × Fin (2 * k),
      |∑ σs : Fin (2 * k) → Fin N → Bool,
        (∏ ℓ : Fin (2 * k), replicaWeight h (mskField β' N (g ω)) (σs ℓ)) *
          (∏ m_idx : Fin (2 * k),
            replicaCovDiff Δ2 species s β' h q (g ω) σs (I m_idx).1 (I m_idx).2) *
          ∫ z, sepDerivProd VR (pairOccCount I)
            (gaussianSmartPath (quenchedProbeVec β' h (g ω) σs) (limitGaussVec σ₀) r z) ∂P_ηξ| ≤
        ((2 * k : ℝ) * KU) * ((2 * k : ℝ) * ((4 : ℝ) ^ (2 * k + 1) * M₂ω)) := by
    intro I
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm_le : ∀ σs : Fin (2 * k) → Fin N → Bool,
        |(∏ ℓ : Fin (2 * k), replicaWeight h (mskField β' N (g ω)) (σs ℓ)) *
          (∏ m_idx : Fin (2 * k),
            replicaCovDiff Δ2 species s β' h q (g ω) σs (I m_idx).1 (I m_idx).2) *
          ∫ z, sepDerivProd VR (pairOccCount I)
            (gaussianSmartPath (quenchedProbeVec β' h (g ω) σs) (limitGaussVec σ₀) r z) ∂P_ηξ| ≤
        ((2 * k : ℝ) * KU) *
          ((∏ ℓ : Fin (2 * k), replicaWeight h (mskField β' N (g ω)) (σs ℓ)) *
            ∑ m_idx : Fin (2 * k),
              (replicaCovDiff Δ2 species s β' h q (g ω) σs (I m_idx).1 (I m_idx).2) ^ (2 * k)) := by
      intro σs
      have hw_p_nn : 0 ≤ ∏ ℓ : Fin (2 * k), replicaWeight h (mskField β' N (g ω)) (σs ℓ) :=
        Finset.prod_nonneg fun ℓ _ ↦ hw_nn (σs ℓ)
      rw [abs_mul, abs_mul, abs_of_nonneg hw_p_nn, Finset.abs_prod]
      have hprod_T : (∏ m_idx : Fin (2 * k),
          |replicaCovDiff Δ2 species s β' h q (g ω) σs (I m_idx).1 (I m_idx).2|) ≤
          ∑ m_idx : Fin (2 * k),
            (replicaCovDiff Δ2 species s β' h q (g ω) σs (I m_idx).1 (I m_idx).2) ^ (2 * k) := by
        refine (prod_nonneg_le_sum_pow_fin (by omega) _ fun _ ↦ abs_nonneg _).trans_eq ?_
        refine Finset.sum_congr rfl fun _ _ ↦ by rw [pow_mul, sq_abs, ← pow_mul]
      calc (∏ ℓ : Fin (2 * k), replicaWeight h (mskField β' N (g ω)) (σs ℓ)) *
            (∏ m_idx : Fin (2 * k),
              |replicaCovDiff Δ2 species s β' h q (g ω) σs (I m_idx).1 (I m_idx).2|) *
            |∫ z, sepDerivProd VR (pairOccCount I)
              (gaussianSmartPath (quenchedProbeVec β' h (g ω) σs) (limitGaussVec σ₀) r z) ∂P_ηξ|
          ≤ (∏ ℓ : Fin (2 * k), replicaWeight h (mskField β' N (g ω)) (σs ℓ)) *
              (∑ m_idx : Fin (2 * k),
                (replicaCovDiff Δ2 species s β' h q (g ω) σs (I m_idx).1 (I m_idx).2) ^
                  (2 * k)) * ((2 * k : ℝ) * KU) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hprod_T hw_p_nn) (hinner_G_le I σs)
              (abs_nonneg _)
              (mul_nonneg hw_p_nn
                (Finset.sum_nonneg fun _ _ ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k))
        _ = ((2 * k : ℝ) * KU) *
              ((∏ ℓ : Fin (2 * k), replicaWeight h (mskField β' N (g ω)) (σs ℓ)) *
                ∑ m_idx : Fin (2 * k),
                  (replicaCovDiff Δ2 species s β' h q (g ω) σs (I m_idx).1 (I m_idx).2) ^
                    (2 * k)) := by ring
    refine (Finset.sum_le_sum fun σs _ ↦ hterm_le σs).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    calc ∑ m_idx : Fin (2 * k), ∑ σs : Fin (2 * k) → Fin N → Bool,
          (∏ ℓ : Fin (2 * k), replicaWeight h (mskField β' N (g ω)) (σs ℓ)) *
            (replicaCovDiff Δ2 species s β' h q (g ω) σs (I m_idx).1 (I m_idx).2) ^ (2 * k)
        ≤ ∑ _m_idx : Fin (2 * k), (4 : ℝ) ^ (2 * k + 1) * M₂ω :=
          Finset.sum_le_sum fun m_idx _ ↦
            replicaCovDiff_pow_gibbs_le hN Δ2 hlamN_pos s β' h q (g ω) k (I m_idx).1 (I m_idx).2
      _ = (2 * k : ℝ) * ((4 : ℝ) ^ (2 * k + 1) * M₂ω) := by simp [nsmul_eq_mul]
  dsimp only [smartPathQuenchedPsi]
  rw [abs_mul, abs_of_nonneg (by positivity)]
  calc (1 / 2 : ℝ) ^ (2 * k) *
        |∑ I : Fin (2 * k) → Fin (2 * k) × Fin (2 * k),
          ∑ σs : Fin (2 * k) → Fin N → Bool,
            (∏ ℓ : Fin (2 * k), replicaWeight h (mskField β' N (g ω)) (σs ℓ)) *
              (∏ m_idx : Fin (2 * k),
                replicaCovDiff Δ2 species s β' h q (g ω) σs (I m_idx).1 (I m_idx).2) *
              ∫ z, sepDerivProd VR (pairOccCount I)
                (gaussianSmartPath (quenchedProbeVec β' h (g ω) σs) (limitGaussVec σ₀) r z) ∂P_ηξ|
      ≤ (1 / 2 : ℝ) ^ (2 * k) *
          ∑ _I : Fin (2 * k) → Fin (2 * k) × Fin (2 * k),
            ((2 * k : ℝ) * KU) * ((2 * k : ℝ) * ((4 : ℝ) ^ (2 * k + 1) * M₂ω)) :=
        mul_le_mul_of_nonneg_left
          ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun I _ ↦ hI_le I))
          (by positivity)
    _ = ((1 / 2 : ℝ) ^ (2 * k) * (((2 * k) ^ 2 : ℕ) ^ (2 * k) : ℝ) *
          ((2 * k : ℝ) * KU) * ((2 * k : ℝ) * (4 : ℝ) ^ (2 * k + 1))) * M₂ω := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
          Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, sq]
        push_cast; ring

private lemma integral_smartPathQuenchedPsi_zero_one {m N k : ℕ}
    {Δ2 : Matrix (Fin m) (Fin m) ℝ} {species : Fin N → Fin m} {s : Fin m}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : Ω → Fin N → Fin N → ℝ} {η : Ω → Fin N → ℝ}
    (hg : IsMskDisorder Δ2 species P g) (hprobe : IsMskProbe Δ2 species s P g η)
    (β' h σ₀ : ℝ) (q : Fin m → ℝ)
    {U : ℝ → ℝ} (hU_cd : ContDiff ℝ (⊤ : ℕ∞) U) {R : ℝ} (hR : 1 ≤ R) :
    let cR := ∫ z : ℝ, truncSmoothU U R (z * σ₀) ∂gaussianReal 0 1
    let VR : ℝ → ℝ := fun x ↦ truncSmoothU U R x - cR
    ∫ ω, smartPathQuenchedPsi Δ2 species s β' h σ₀ q VR (P.map η) k 0 1 (g ω) ∂P =
      ∫ ω, (mskExpect β' h N (g ω)
        (fun σ ↦ truncSmoothU U R
          ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j)) -
        cR) ^ (2 * k) ∂P := by
  intro cR VR
  obtain ⟨hP, hmeas_g, _, _⟩ := (isMskDisorder_def Δ2 species P g).mp hg
  obtain ⟨hmeas_η, _, _, hind_gη⟩ := (isMskProbe_def Δ2 species s P g η).mp hprobe
  let ug_fn : Ω → ({p : Fin N × Fin N // p.1 < p.2} → ℝ) := fun ω ↦ upperDisorder (g ω)
  have hug_meas : Measurable ug_fn := Measurable.of_eval fun p ↦ by
    simp only [ug_fn, upperDisorder_apply]; exact hmeas_g p.1.1 p.1.2
  have hη_meas : Measurable η := Measurable.of_eval hmeas_η
  let P_η := P.map η
  let P_ug := P.map ug_fn
  have : IsProbabilityMeasure P_η :=
    (Measure.isProbabilityMeasure_map_iff hη_meas.aemeasurable).mpr ‹_›
  have : IsProbabilityMeasure P_ug :=
    (Measure.isProbabilityMeasure_map_iff hug_meas.aemeasurable).mpr ‹_›
  let P_ξ : Measure (Fin (2 * k) → ℝ) := Measure.pi (fun _ : Fin (2 * k) ↦ gaussianReal 0 1)
  have hVR_cd : ContDiff ℝ (⊤ : ℕ∞) VR := (contDiff_truncSmoothU hU_cd R).sub contDiff_const
  have hVR_fb := centered_truncSmoothU_deriv_bdd hU_cd hR cR
  let H_joint : (({p : Fin N × Fin N // p.1 < p.2} → ℝ) × (Fin N → ℝ)) → ℝ :=
    fun pair ↦ (mskExpect β' h N (matOfUpper pair.1)
      (fun σ ↦ truncSmoothU U R
        ((1 / Real.sqrt N) *
          ∑ j : Fin N, pair.2 j * centeredSpin β' h (matOfUpper pair.1) σ j)) -
      cR) ^ (2 * k)
  have hH_cont : Continuous H_joint := by
    dsimp only [H_joint]
    have hfield_c : Continuous
        (fun u : {p : Fin N × Fin N // p.1 < p.2} → ℝ ↦ mskField β' N (matOfUpper u)) := by
      refine continuous_pi fun σ ↦ ?_
      simp only [mskField_def]
      exact continuous_const.mul (continuous_finsetSum _ fun i _ ↦
        continuous_finsetSum _ fun j _ ↦
          ((continuous_matOfUpper_apply i j).mul continuous_const).mul continuous_const)
    have hrw_c : ∀ σ : Fin N → Bool, Continuous
        (fun u : {p : Fin N × Fin N // p.1 < p.2} → ℝ ↦
          replicaWeight h (mskField β' N (matOfUpper u)) σ) := fun σ ↦ by
      have hc : Continuous (fun x : (Fin N → Bool) → ℝ ↦ replicaWeight h x σ) := by
        simp only [replicaWeight_def, replicaPartition_def]
        fun_prop (disch := intro _; exact
          (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne')
      exact hc.comp hfield_c
    have hcs_c : ∀ (σ : Fin N → Bool) (j : Fin N), Continuous
        (fun u : {p : Fin N × Fin N // p.1 < p.2} → ℝ ↦
          centeredSpin β' h (matOfUpper u) σ j) := fun σ j ↦ by
      simp only [centeredSpin_def, mskExpect_eq_sum_replicaWeight]
      exact continuous_const.sub (continuous_finsetSum _ fun τ _ ↦ (hrw_c τ).mul continuous_const)
    have hexp_c : Continuous
        (fun pair : ({p : Fin N × Fin N // p.1 < p.2} → ℝ) × (Fin N → ℝ) ↦
          mskExpect β' h N (matOfUpper pair.1)
            (fun σ ↦ truncSmoothU U R
              ((1 / Real.sqrt N) *
                ∑ j : Fin N, pair.2 j * centeredSpin β' h (matOfUpper pair.1) σ j))) := by
      simp_rw [mskExpect_eq_sum_replicaWeight]
      refine continuous_finsetSum _ fun σ _ ↦ ((hrw_c σ).comp continuous_fst).mul ?_
      refine (contDiff_truncSmoothU hU_cd R).continuous.comp (continuous_const.mul ?_)
      exact continuous_finsetSum _ fun j _ ↦
        ((continuous_apply j).comp continuous_snd).mul ((hcs_c σ j).comp continuous_fst)
    exact (hexp_c.sub continuous_const).pow (2 * k)
  obtain ⟨M0, _, hM0⟩ := exists_abs_iteratedDeriv_truncSmoothU_le_const hU_cd hR 0
  have hH_bdd : ∀ pair, |H_joint pair| ≤ (M0 + |cR|) ^ (2 * k) := by
    intro pair; dsimp only [H_joint]
    have h1 : |mskExpect β' h N (matOfUpper pair.1)
        (fun σ ↦ truncSmoothU U R
          ((1 / Real.sqrt N) *
            ∑ j : Fin N, pair.2 j * centeredSpin β' h (matOfUpper pair.1) σ j)) - cR| ≤
        M0 + |cR| := by
      rw [mskExpect_eq_sum_replicaWeight]
      obtain ⟨hw_nn, _, hw_sum⟩ := replicaWeight_bounds h (mskField β' N (matOfUpper pair.1))
      have hsum_le : |∑ σ : Fin N → Bool,
          replicaWeight h (mskField β' N (matOfUpper pair.1)) σ *
            truncSmoothU U R ((1 / Real.sqrt N) *
              ∑ j : Fin N, pair.2 j * centeredSpin β' h (matOfUpper pair.1) σ j)| ≤ M0 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ σ : Fin N → Bool,
              |replicaWeight h (mskField β' N (matOfUpper pair.1)) σ *
                truncSmoothU U R ((1 / Real.sqrt N) *
                  ∑ j : Fin N, pair.2 j * centeredSpin β' h (matOfUpper pair.1) σ j)|
            ≤ ∑ σ : Fin N → Bool, replicaWeight h (mskField β' N (matOfUpper pair.1)) σ * M0 := by
              refine Finset.sum_le_sum fun σ _ ↦ ?_
              rw [abs_mul, abs_of_nonneg (hw_nn σ)]
              exact mul_le_mul_of_nonneg_left (by simpa using hM0 _) (hw_nn σ)
          _ = M0 := by rw [← Finset.sum_mul, hw_sum, one_mul]
      linarith [abs_sub
        (∑ σ : Fin N → Bool, replicaWeight h (mskField β' N (matOfUpper pair.1)) σ *
          truncSmoothU U R ((1 / Real.sqrt N) *
            ∑ j : Fin N, pair.2 j * centeredSpin β' h (matOfUpper pair.1) σ j)) cR]
    have hnn : 0 ≤ H_joint pair := by
      dsimp only [H_joint]; rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k
    rw [abs_of_nonneg hnn]
    have hpow := pow_le_pow_left₀ (abs_nonneg _) h1 (2 * k)
    rwa [pow_mul, sq_abs, ← pow_mul] at hpow
  have hjoint_law : P.map (fun ω ↦ (ug_fn ω, η ω)) = P_ug.prod P_η :=
    (hind_gη.hasLaw_prod ⟨hug_meas.aemeasurable, rfl⟩ ⟨hη_meas.aemeasurable, rfl⟩).map_eq
  have hH_int_prod : Integrable H_joint (P_ug.prod P_η) :=
    Integrable.of_bound hH_cont.aestronglyMeasurable ((M0 + |cR|) ^ (2 * k))
      (ae_of_all _ fun pair ↦ by rw [Real.norm_eq_abs]; exact hH_bdd pair)
  have hrhs_eq :
      (∫ ω, (mskExpect β' h N (g ω)
        (fun σ ↦ truncSmoothU U R
          ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j)) -
        cR) ^ (2 * k) ∂P) =
      ∫ ω, (∫ y : Fin N → ℝ, H_joint (ug_fn ω, y) ∂P_η) ∂P := by
    have hcongr : ∀ ω : Ω,
        (mskExpect β' h N (g ω)
          (fun σ ↦ truncSmoothU U R
            ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j)) -
          cR) ^ (2 * k) = H_joint (ug_fn ω, η ω) := by
      intro ω; dsimp only [H_joint, ug_fn]
      simp_rw [centeredSpin_matOfUpper, mskExpect_matOfUpper]
    simp_rw [hcongr]
    calc ∫ ω, H_joint (ug_fn ω, η ω) ∂P
        = ∫ pair, H_joint pair ∂(P.map (fun ω ↦ (ug_fn ω, η ω))) :=
          (integral_map (hug_meas.aemeasurable.prodMk hη_meas.aemeasurable)
            hH_cont.aestronglyMeasurable).symm
      _ = ∫ pair, H_joint pair ∂(P_ug.prod P_η) := by rw [hjoint_law]
      _ = ∫ u, (∫ y, H_joint (u, y) ∂P_η) ∂P_ug := integral_prod H_joint hH_int_prod
      _ = ∫ ω, (∫ y, H_joint (ug_fn ω, y) ∂P_η) ∂P :=
          integral_map hug_meas.aemeasurable
            (hH_cont.stronglyMeasurable.integral_prod_right' (ν := P_η)).aestronglyMeasurable
  rw [hrhs_eq]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only [smartPathQuenchedPsi]
  simp only [pow_zero, one_mul, Finset.univ_unique, Finset.sum_singleton, Fin.prod_univ_zero,
    mul_one, pairOccCount_zero]
  have hpath1 : ∀ (σs : Fin (2 * k) → Fin N → Bool)
      (z : (Fin N → ℝ) × (Fin (2 * k) → ℝ)),
      gaussianSmartPath (quenchedProbeVec β' h (g ω) σs) (limitGaussVec σ₀) 1 z =
        quenchedProbeVec β' h (g ω) σs z := fun _ _ ↦ by simp [gaussianSmartPath_one]
  simp_rw [hpath1]
  obtain ⟨C_0, _, hC0⟩ := sepDerivProd_c2_bounds hVR_cd hVR_fb (fun _ : Fin (2 * k) ↦ 0)
  have hint_z_eq : ∀ σs : Fin (2 * k) → Fin N → Bool,
      (∫ z, sepDerivProd VR (fun _ ↦ 0) (quenchedProbeVec β' h (g ω) σs z)
        ∂(smartPathJointMeasure (P.map η))) =
      ∫ y : Fin N → ℝ, ∏ ℓ : Fin (2 * k),
        VR ((1 / Real.sqrt N) * ∑ j : Fin N, y j * centeredSpin β' h (g ω) (σs ℓ) j) ∂P_η := by
    intro σs
    have hcont_y : Continuous (fun y : Fin N → ℝ ↦ ∏ ℓ : Fin (2 * k),
        VR ((1 / Real.sqrt N) * ∑ j : Fin N, y j * centeredSpin β' h (g ω) (σs ℓ) j)) :=
      continuous_finsetProd Finset.univ fun ℓ _ ↦ hVR_cd.continuous.comp (by fun_prop)
    have hint_y : Integrable (fun y : Fin N → ℝ ↦ ∏ ℓ : Fin (2 * k),
        VR ((1 / Real.sqrt N) * ∑ j : Fin N, y j * centeredSpin β' h (g ω) (σs ℓ) j)) P_η :=
      Integrable.of_bound hcont_y.aestronglyMeasurable C_0
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs]
          simpa [sepDerivProd_apply] using
            (hC0 (fun ℓ ↦ (1 / Real.sqrt N) *
              ∑ j : Fin N, y j * centeredSpin β' h (g ω) (σs ℓ) j)).1)
    have hq_eq : ∀ z : (Fin N → ℝ) × (Fin (2 * k) → ℝ),
        quenchedProbeVec β' h (g ω) σs z =
          fun ℓ ↦ (1 / Real.sqrt N) * ∑ j : Fin N, z.1 j * centeredSpin β' h (g ω) (σs ℓ) j :=
      fun _ ↦ by ext ℓ; simp
    simp_rw [hq_eq, sepDerivProd_apply, iteratedDeriv_zero]
    rw [smartPathJointMeasure_def, MeasureTheory.integral_prod _ (hint_y.comp_fst P_ξ)]
    simp [integral_const]
  simp_rw [hint_z_eq]
  have hterm_y_int : ∀ σs : Fin (2 * k) → Fin N → Bool,
      Integrable (fun y : Fin N → ℝ ↦
        (∏ ℓ : Fin (2 * k), replicaWeight h (mskField β' N (g ω)) (σs ℓ)) *
          ∏ ℓ : Fin (2 * k),
            VR ((1 / Real.sqrt N) * ∑ j : Fin N, y j * centeredSpin β' h (g ω) (σs ℓ) j)) P_η := by
    intro σs
    have hcont_y : Continuous (fun y : Fin N → ℝ ↦ ∏ ℓ : Fin (2 * k),
        VR ((1 / Real.sqrt N) * ∑ j : Fin N, y j * centeredSpin β' h (g ω) (σs ℓ) j)) :=
      continuous_finsetProd Finset.univ fun ℓ _ ↦ hVR_cd.continuous.comp (by fun_prop)
    exact (Integrable.of_bound hcont_y.aestronglyMeasurable C_0
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs]
        simpa [sepDerivProd_apply] using
          (hC0 (fun ℓ ↦ (1 / Real.sqrt N) *
            ∑ j : Fin N, y j * centeredSpin β' h (g ω) (σs ℓ) j)).1)).const_mul _
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ fun σs _ ↦ hterm_y_int σs]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only [H_joint, ug_fn, VR]
  simp_rw [centeredSpin_matOfUpper, mskExpect_matOfUpper, mskExpect_eq_sum_replicaWeight]
  obtain ⟨_, _, hw_sum⟩ := replicaWeight_bounds h (mskField β' N (g ω))
  have hsub_sum :
      (∑ σ : Fin N → Bool, replicaWeight h (mskField β' N (g ω)) σ *
        truncSmoothU U R ((1 / Real.sqrt N) * ∑ j : Fin N, y j * centeredSpin β' h (g ω) σ j)) -
        cR =
      ∑ σ : Fin N → Bool, replicaWeight h (mskField β' N (g ω)) σ *
        (truncSmoothU U R ((1 / Real.sqrt N) * ∑ j : Fin N, y j * centeredSpin β' h (g ω) σ j) -
          cR) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul]
  simp_rw [← Finset.prod_mul_distrib]
  rw [hsub_sum, ← Fintype.prod_sum
    (fun (_ : Fin (2 * k)) (σ : Fin N → Bool) ↦
      replicaWeight h (mskField β' N (g ω)) σ *
        (truncSmoothU U R ((1 / Real.sqrt N) * ∑ j : Fin N, y j * centeredSpin β' h (g ω) σ j) -
          cR)),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end SmartPathHelpers

/-! ### 2. Main Smooth Gaussian Concentration Theorems -/

section MainKeyConcentration

/-- Uniform smooth Gaussian cavity concentration: uniform over all empirical species weights
$\lambda_{t, N} \ge c_{\mathrm{lam}} > 0$ with spectral radius $\le \rho_{\max}$ satisfying
$(2\gamma + 4\alpha\beta_{\max}^2)\rho_{\max} \le \theta < 1$, all $0 \le \beta' \le \beta_{\max}$,
and all $h \in \mathbb{R}$, there exists an $N$- and $h$-independent constant $C \ge 0$ bounding
the $(2k)$-th centered moment of $\langle U(N^{-1/2} \sum_j \eta_j^s \bar{\sigma}_j) \rangle$ by
$C / N^k$. -/
theorem thm_key_uniform {m : ℕ}
    {Δ2 : Matrix (Fin m) (Fin m) ℝ} (hΔ2 : ∀ a b, 0 ≤ Δ2 a b) (hΔ2_symm : Δ2.IsSymm)
    (hΔ2_ne : ∃ a b, Δ2 a b ≠ 0) {cLam ρMax βMax γ θ : ℝ}
    (hcLam : 0 < cLam) (hρMax : 0 < ρMax) (hγ : 0 < γ)
    (hθ_eq : (2 * γ + 4 * indefiniteIndicator Δ2 * βMax ^ 2) * ρMax ≤ θ)
    (hθ : θ < 1) (s : Fin m) {k : ℕ} (hk : 1 ≤ k)
    {U : ℝ → ℝ} (hU : HasGaussianDerivMoments U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 0 < N → ∀ {species : Fin N → Fin m},
      (∀ t, cLam ≤ lamN N species t) →
      mskSpectralRadius Δ2 (lamN N species) ≤ ρMax →
      ∀ {β' : ℝ}, 0 ≤ β' → β' ≤ βMax →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        {g : Ω → Fin N → Fin N → ℝ} {η : Ω → Fin N → ℝ},
        IsMskDisorder Δ2 species P g →
        IsMskProbe Δ2 species s P g η →
        ∀ (h : ℝ),
        let q := mskFixedPoint Δ2 (lamN N species) β' h
        let σ₀ := Real.sqrt ((Δ2 * Matrix.diagonal (lamN N species)).mulVec (1 - q) s)
        let uMean := ∫ z : ℝ, U (z * σ₀) ∂gaussianReal 0 1
        Integrable (fun ω ↦
          (mskExpect β' h N (g ω)
            (fun σ ↦ U ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j)) -
            uMean) ^ (2 * k)) P ∧
        ∫ ω, (mskExpect β' h N (g ω)
            (fun σ ↦ U ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j)) -
            uMean) ^ (2 * k) ∂P ≤ C / (N : ℝ) ^ k := by
  obtain ⟨Cov, hCov_nn, hCov⟩ := overlap_coord_moment_le_of_spectral_bound hΔ2 hΔ2_symm hΔ2_ne
    hcLam hρMax hγ hθ_eq hθ k s
  let Dsum : ℝ := ∑ t : Fin m, Δ2 s t
  let Vmax : ℝ := 5 * Dsum + 1
  have hVmax_nn : 0 ≤ Vmax := by
    have : 0 ≤ Dsum := Finset.sum_nonneg fun t _ ↦ hΔ2 s t
    dsimp only [Vmax]; positivity
  have h2k_pos : 1 ≤ 2 * k := by omega
  obtain ⟨KU, hKU_nn, hKU⟩ := integral_centered_truncSmoothU_pow_le hU (4 * k) (2 * k) h2k_pos
    Vmax hVmax_nn
  let pref : ℝ := (1 / 2 : ℝ) ^ (2 * k) * (((2 * k) ^ 2 : ℕ) ^ (2 * k) : ℝ) *
    ((2 * k : ℝ) * KU) * ((2 * k : ℝ) * (4 : ℝ) ^ (2 * k + 1))
  let C : ℝ := pref * Cov
  have hC_nn : 0 ≤ C := by positivity
  refine ⟨C, hC_nn, fun {N} hN {species} hlamN_lb hρ_le {β'} hβ'0 hβ'max
    {Ω} _ {P} {g} {η} hg hprobe h ↦ ?_⟩
  dsimp only
  set q := mskFixedPoint Δ2 (lamN N species) β' h
  set σ₀ := Real.sqrt ((Δ2 * Matrix.diagonal (lamN N species)).mulVec (1 - q) s)
  set uMean := ∫ z : ℝ, U (z * σ₀) ∂gaussianReal 0 1
  obtain ⟨hP, hmeas_g, _, _⟩ := (isMskDisorder_def Δ2 species P g).mp hg
  obtain ⟨hmeas_η, _, _, _⟩ := (isMskProbe_def Δ2 species s P g η).mp hprobe
  have hη_meas : Measurable η := Measurable.of_eval hmeas_η
  have : IsProbabilityMeasure (P.map η) :=
    (Measure.isProbabilityMeasure_map_iff hη_meas.aemeasurable).mpr ‹_›
  have hlamN_pos : ∀ t, 0 < lamN N species t := fun t ↦ lt_of_lt_of_le hcLam (hlamN_lb t)
  have hβ'_lt : β' < β₀ Δ2 (lamN N species) := by
    have hρ_pos : 0 < mskSpectralRadius Δ2 (lamN N species) :=
      mskSpectralRadius_pos Δ2 hlamN_pos hΔ2_ne
    have hβc_sq := βc_sq_mul_mskSpectralRadius hρ_pos
    have hα_pos : 0 < 4 * indefiniteIndicator Δ2 := by linarith [one_le_indefiniteIndicator Δ2]
    have hβsq : β' ^ 2 ≤ βMax ^ 2 := pow_le_pow_left₀ hβ'0 hβ'max 2
    have hmul : (2 * γ + 4 * indefiniteIndicator Δ2 * β' ^ 2) *
        mskSpectralRadius Δ2 (lamN N species) ≤ θ :=
      (mul_le_mul_of_nonneg_right (by gcongr) hρ_pos.le).trans
        ((mul_le_mul_of_nonneg_left hρ_le (by positivity)).trans hθ_eq)
    have h4 : 4 * indefiniteIndicator Δ2 * β' ^ 2 < (βc Δ2 (lamN N species)) ^ 2 :=
      lt_of_mul_lt_mul_right (by nlinarith) hρ_pos.le
    rw [β₀_def, lt_div_iff₀ (Real.sqrt_pos.mpr hα_pos)]
    by_contra hnot; push Not at hnot
    have hsq2 := pow_le_pow_left₀ (βc_nonneg Δ2 (lamN N species)) hnot 2
    rw [mul_pow, Real.sq_sqrt hα_pos.le] at hsq2; linarith
  have hq_mem : q ∈ Set.Icc (0 : Fin m → ℝ) 1 :=
    (mskFixedPoint_spec hΔ2 hΔ2_symm hlamN_pos hβ'0 hβ'_lt h).1
  have hmv_nn : 0 ≤ (Δ2 * Matrix.diagonal (lamN N species)).mulVec (1 - q) s := by
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.sub_apply, Pi.one_apply]
    exact Finset.sum_nonneg fun t _ ↦
      mul_nonneg (mul_nonneg (hΔ2 s t) (lamN_nonneg N species t)) (sub_nonneg.mpr (hq_mem.2 t))
  have hσ₀_sq : σ₀ ^ 2 = (Δ2 * Matrix.diagonal (lamN N species)).mulVec (1 - q) s :=
    Real.sq_sqrt hmv_nn
  have hσ₀_le_Vmax : σ₀ ^ 2 ≤ Vmax := by
    rw [hσ₀_sq]
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.sub_apply, Pi.one_apply]
    have hle : ∑ t : Fin m, Δ2 s t * lamN N species t * (1 - q t) ≤ Dsum :=
      Finset.sum_le_sum fun t _ ↦ by
        have hqt0 : 0 ≤ q t := by simpa using hq_mem.1 t
        have hqt1 : 0 ≤ 1 - q t := sub_nonneg.mpr (by simpa using hq_mem.2 t)
        have hqt_le1 : 1 - q t ≤ 1 := by linarith
        exact (mul_le_mul (mul_le_mul_of_nonneg_left (lamN_le_one N species t) (hΔ2 s t))
          hqt_le1 hqt1 (mul_nonneg (hΔ2 s t) zero_le_one)).trans_eq (by ring)
    dsimp only [Vmax]; linarith [Finset.sum_nonneg fun t (_ : t ∈ Finset.univ) ↦ hΔ2 s t]
  have hU_cd : ContDiff ℝ (⊤ : ℕ∞) U := (hasGaussianDerivMoments_iff.mp hU).1
  have htrunc_bound : ∀ n : ℕ,
      let R : ℝ := (n : ℝ) + 1
      let cR : ℝ := ∫ z : ℝ, truncSmoothU U R (z * σ₀) ∂gaussianReal 0 1
      ∫ ω, (mskExpect β' h N (g ω)
          (fun σ ↦ truncSmoothU U R
            ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j)) -
          cR) ^ (2 * k) ∂P ≤ C / (N : ℝ) ^ k := by
    intro n R cR
    have hR : 1 ≤ R := by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) n]
    let VR : ℝ → ℝ := fun x ↦ truncSmoothU U R x - cR
    have hVR_cd : ContDiff ℝ (⊤ : ℕ∞) VR := (contDiff_truncSmoothU hU_cd R).sub contDiff_const
    have hVR_fb := centered_truncSmoothU_deriv_bdd hU_cd hR cR
    have hVR_mean0 : ∫ z : ℝ, VR (z * σ₀) ∂gaussianReal 0 1 = 0 := by
      obtain ⟨M0, _, hM0⟩ := exists_abs_iteratedDeriv_truncSmoothU_le_const hU_cd hR 0
      have hint0 : Integrable (fun z : ℝ ↦ truncSmoothU U R (z * σ₀)) (gaussianReal 0 1) :=
        Integrable.of_bound
          (((contDiff_truncSmoothU hU_cd R).continuous.comp
            (continuous_id.mul continuous_const)).aestronglyMeasurable) M0
          (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; simpa using hM0 (z * σ₀))
      dsimp only [VR, cR]; rw [integral_sub hint0 (integrable_const _), integral_const]; simp
    let Φ : ℕ → ℝ → ℝ := fun p r ↦
      ∫ ω, smartPathQuenchedPsi Δ2 species s β' h σ₀ q VR (P.map η) k p r (g ω) ∂P
    have hΦ_cont : ∀ p < 2 * k, ContinuousOn (Φ p) (Set.Icc 0 1) := by
      intro p _
      obtain ⟨Bp, _, hmeas_p, hbound_p, hcont_p⟩ := smartPathQuenchedPsi_meas_bound_cont
        hN hΔ2 species s β' h σ₀ hq_mem hVR_cd hVR_fb (P.map η) hmeas_g k p
      rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
      intro r_seq r₀ hr_lim
      refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ Bp)
        (Eventually.of_forall fun m_seq ↦ (hmeas_p (r_seq m_seq).1).aestronglyMeasurable)
        (Eventually.of_forall fun m_seq ↦ Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]; exact hbound_p (r_seq m_seq).1 ω)
        (integrable_const Bp)
        (Eventually.of_forall fun ω ↦ ?_)
      have hsub : Filter.Tendsto (fun m_seq ↦ (r_seq m_seq).1)
          Filter.atTop (nhdsWithin r₀.1 (Set.Icc 0 1)) :=
        tendsto_nhdsWithin_iff.mpr ⟨(continuous_subtype_val.tendsto r₀).comp hr_lim,
          Eventually.of_forall fun m_seq ↦ (r_seq m_seq).2⟩
      exact ((hcont_p ω r₀ r₀.2).tendsto).comp hsub
    have hΦ_zero : ∀ p < 2 * k, Φ p 0 = 0 := fun p hp ↦
      integral_eq_zero_of_ae (ae_of_all _ fun ω ↦
        smartPathQuenchedPsi_zero_eq_zero hp Δ2 species s β' h σ₀ q hVR_cd hVR_fb hVR_mean0
          (P.map η) (g ω))
    have hΦ_deriv : ∀ p < 2 * k, ∀ r ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt (Φ p) (Φ (p + 1) r) r := by
      intro p _ r hr
      obtain ⟨Bp, _, hmeas_p, hbound_p, _⟩ := smartPathQuenchedPsi_meas_bound_cont
        hN hΔ2 species s β' h σ₀ hq_mem hVR_cd hVR_fb (P.map η) hmeas_g k p
      obtain ⟨Bp1, _, hmeas_p1, hbound_p1, _⟩ := smartPathQuenchedPsi_meas_bound_cont
        hN hΔ2 species s β' h σ₀ hq_mem hVR_cd hVR_fb (P.map η) hmeas_g k (p + 1)
      exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioo_mem_nhds hr.1 hr.2)
        (Eventually.of_forall fun s_p ↦ (hmeas_p s_p).aestronglyMeasurable)
        (Integrable.of_bound (hmeas_p r).aestronglyMeasurable Bp
          (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hbound_p r ω))
        (hmeas_p1 r).aestronglyMeasurable
        (ae_of_all _ fun ω s_p _ ↦ by rw [Real.norm_eq_abs]; exact hbound_p1 s_p ω)
        (integrable_const Bp1)
        (ae_of_all _ fun ω _ hs_p ↦
          smartPathQuenchedPsi_hasDerivAt hΔ2 hprobe β' h σ₀ hσ₀_sq hVR_cd hVR_fb (g ω) hs_p)).2
    have hΦ_top : ∀ r ∈ Set.Ioo (0 : ℝ) 1, |Φ (2 * k) r| ≤ C / (N : ℝ) ^ k := by
      intro r hr
      obtain ⟨Bp, _, hmeas_p, hbound_p, _⟩ := smartPathQuenchedPsi_meas_bound_cont
        hN hΔ2 species s β' h σ₀ hq_mem hVR_cd hVR_fb (P.map η) hmeas_g k (2 * k)
      have hψ_int : Integrable
          (fun ω ↦ smartPathQuenchedPsi Δ2 species s β' h σ₀ q VR (P.map η) k (2 * k) r (g ω)) P :=
        Integrable.of_bound (hmeas_p r).aestronglyMeasurable Bp
          (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hbound_p r ω)
      have hint_M₂ := integrable_replicaWeight_sum hg β' h
        (fun σ₁ σ₂ ↦ ((Δ2 * Matrix.diagonal (lamN N species)).mulVec
          (fun t ↦ speciesOverlap species σ₁ σ₂ t - q t) s) ^ (2 * k))
      have hmom_bound := hCov hN hlamN_lb hρ_le hβ'0 hβ'max hg h
      dsimp only at hmom_bound
      calc |Φ (2 * k) r|
          ≤ ∫ ω, |smartPathQuenchedPsi Δ2 species s β' h σ₀ q VR (P.map η) k (2 * k) r (g ω)| ∂P :=
            abs_integral_le_integral_abs
        _ ≤ ∫ ω, pref * (∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
              replicaWeight h (mskField β' N (g ω)) σ₁ *
                replicaWeight h (mskField β' N (g ω)) σ₂ *
                ((Δ2 * Matrix.diagonal (lamN N species)).mulVec
                  (fun t ↦ speciesOverlap species σ₁ σ₂ t - q t) s) ^ (2 * k)) ∂P :=
            integral_mono hψ_int.norm (hint_M₂.const_mul pref) fun ω ↦
              smartPathQuenchedPsi_top_bound hN hk hΔ2 hlamN_pos s hprobe β' h σ₀ hq_mem hσ₀_sq
                hU hR hKU_nn (fun {o} ho {v} hv ↦ hKU hR ho hσ₀_le_Vmax hv) hr ω
        _ = pref * ∫ ω, (∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
              replicaWeight h (mskField β' N (g ω)) σ₁ *
                replicaWeight h (mskField β' N (g ω)) σ₂ *
                ((Δ2 * Matrix.diagonal (lamN N species)).mulVec
                  (fun t ↦ speciesOverlap species σ₁ σ₂ t - q t) s) ^ (2 * k)) ∂P :=
            integral_const_mul _ _
        _ ≤ pref * (Cov / (N : ℝ) ^ k) := mul_le_mul_of_nonneg_left hmom_bound (by positivity)
        _ = C / (N : ℝ) ^ k := by dsimp only [C]; ring
    have hΦ0_one_le := abs_eval_one_le_of_iterated_hasDerivAt h2k_pos
      hΦ_cont hΦ_zero hΦ_deriv hΦ_top
    rw [← integral_smartPathQuenchedPsi_zero_one hg hprobe β' h σ₀ q hU_cd hR]
    exact (le_abs_self _).trans hΦ0_one_le
  -- Pass R = n + 1 → ∞ via Fatou's lemma (`lintegral_liminf_le`)
  have hcR_lim := tendsto_integral_truncSmoothU_gaussian hU σ₀
  let fn : ℕ → Ω → ℝ := fun n ω ↦
    (mskExpect β' h N (g ω)
      (fun σ ↦ truncSmoothU U ((n : ℝ) + 1)
        ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j)) -
      ∫ z : ℝ, truncSmoothU U ((n : ℝ) + 1) (z * σ₀) ∂gaussianReal 0 1) ^ (2 * k)
  let f_lim : Ω → ℝ := fun ω ↦
    (mskExpect β' h N (g ω)
      (fun σ ↦ U ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j)) -
      uMean) ^ (2 * k)
  have hfn_nn : ∀ n ω, 0 ≤ fn n ω := fun _ _ ↦ by
    dsimp only [fn]; rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k
  have hflim_nn : ∀ ω, 0 ≤ f_lim ω := fun _ ↦ by
    dsimp only [f_lim]; rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k
  have hm_meas_base : ∀ φ : ℝ → ℝ, Continuous φ →
      Measurable (fun ω : Ω ↦ mskExpect β' h N (g ω)
        (fun σ ↦ φ ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j))) := by
    intro φ hφ
    simp_rw [mskExpect_eq_sum_replicaWeight]
    have hmf : Measurable (fun ω : Ω ↦ mskField β' N (g ω)) := by
      refine Measurable.of_eval fun σ ↦ ?_
      simp only [mskField_def]
      exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
        Finset.measurable_sum _ fun j _ ↦ ((hmeas_g i j).mul_const _).mul_const _)
    have hrw_m : ∀ τ : Fin N → Bool,
        Measurable (fun ω : Ω ↦ replicaWeight h (mskField β' N (g ω)) τ) := fun τ ↦ by
      have hc : Continuous (fun x : (Fin N → Bool) → ℝ ↦ replicaWeight h x τ) := by
        simp only [replicaWeight_def, replicaPartition_def]
        fun_prop (disch := intro _; exact
          (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne')
      exact hc.measurable.comp hmf
    have hcs_m : ∀ (σ : Fin N → Bool) (j : Fin N),
        Measurable (fun ω : Ω ↦ centeredSpin β' h (g ω) σ j) := fun σ j ↦ by
      simp only [centeredSpin_def, mskExpect_eq_sum_replicaWeight]
      exact measurable_const.sub (Finset.measurable_sum _ fun τ _ ↦ (hrw_m τ).mul_const _)
    refine Finset.measurable_sum _ fun σ _ ↦ (hrw_m σ).mul ?_
    exact hφ.measurable.comp (measurable_const.mul
      (Finset.measurable_sum _ fun j _ ↦ (hmeas_η j).mul (hcs_m σ j)))
  have hfn_meas : ∀ n : ℕ, Measurable (fn n) := fun n ↦
    ((hm_meas_base _ (contDiff_truncSmoothU hU_cd _).continuous).sub measurable_const).pow_const
      (2 * k)
  have hflim_meas : Measurable f_lim :=
    ((hm_meas_base _ hU_cd.continuous).sub measurable_const).pow_const (2 * k)
  have hfn_tendsto : ∀ ω : Ω, Filter.Tendsto (fun n ↦ fn n ω) Filter.atTop (nhds (f_lim ω)) := by
    intro ω
    let Mω : ℝ := ∑ σ : Fin N → Bool,
      |(1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j|
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt Mω
    have hexp_lim : Filter.Tendsto
        (fun n : ℕ ↦ mskExpect β' h N (g ω)
          (fun σ ↦ truncSmoothU U ((n : ℝ) + 1)
            ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j)))
        Filter.atTop
        (nhds (mskExpect β' h N (g ω)
          (fun σ ↦ U ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j)))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
      simp only [mskExpect_eq_sum_replicaWeight]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      congr 1
      have harg_le : |(1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j| ≤
          (n : ℝ) + 1 := by
        have h1 : |(1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j| ≤ Mω :=
          Finset.single_le_sum
            (f := fun τ : Fin N → Bool ↦
              |(1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) τ j|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ σ)
        have h2 : Mω < (n : ℝ) := hN₀.trans_le (Nat.cast_le.mpr hn)
        linarith
      exact (truncSmoothU_eq_of_abs_le U (by linarith [Nat.cast_nonneg (α := ℝ) n]) harg_le).symm
    exact (hexp_lim.sub hcR_lim).pow (2 * k)
  have hfn_int : ∀ n : ℕ, Integrable (fn n) P := by
    intro n
    obtain ⟨M0, _, hM0⟩ := exists_abs_iteratedDeriv_truncSmoothU_le_const hU_cd
      (by linarith [Nat.cast_nonneg (α := ℝ) n] : 1 ≤ (n : ℝ) + 1) 0
    let cRn := ∫ z : ℝ, truncSmoothU U ((n : ℝ) + 1) (z * σ₀) ∂gaussianReal 0 1
    refine Integrable.of_bound (hfn_meas n).aestronglyMeasurable ((M0 + |cRn|) ^ (2 * k))
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (hfn_nn n ω)]
    dsimp only [fn]
    have h1 : |mskExpect β' h N (g ω)
        (fun σ ↦ truncSmoothU U ((n : ℝ) + 1)
          ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j)) - cRn| ≤
        M0 + |cRn| := by
      rw [mskExpect_eq_sum_replicaWeight]
      obtain ⟨hw_nn, _, hw_sum⟩ := replicaWeight_bounds h (mskField β' N (g ω))
      have hs : |∑ σ : Fin N → Bool, replicaWeight h (mskField β' N (g ω)) σ *
          truncSmoothU U ((n : ℝ) + 1)
            ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j)| ≤ M0 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ σ : Fin N → Bool,
              |replicaWeight h (mskField β' N (g ω)) σ *
                truncSmoothU U ((n : ℝ) + 1)
                  ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j)|
            ≤ ∑ σ : Fin N → Bool, replicaWeight h (mskField β' N (g ω)) σ * M0 := by
              refine Finset.sum_le_sum fun σ _ ↦ ?_
              rw [abs_mul, abs_of_nonneg (hw_nn σ)]
              exact mul_le_mul_of_nonneg_left (by simpa using hM0 _) (hw_nn σ)
          _ = M0 := by rw [← Finset.sum_mul, hw_sum, one_mul]
      linarith [abs_sub
        (∑ σ : Fin N → Bool, replicaWeight h (mskField β' N (g ω)) σ *
          truncSmoothU U ((n : ℝ) + 1)
            ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j)) cRn]
    have hpow := pow_le_pow_left₀ (abs_nonneg _) h1 (2 * k)
    rwa [pow_mul, sq_abs, ← pow_mul] at hpow
  have hlint_le : (∫⁻ ω, ENNReal.ofReal (f_lim ω) ∂P) ≤ ENNReal.ofReal (C / (N : ℝ) ^ k) := by
    have hpt_lim : ∀ ω : Ω, ENNReal.ofReal (f_lim ω) =
        Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (fn n ω)) Filter.atTop := fun ω ↦
      ((ENNReal.continuous_ofReal.tendsto _).comp (hfn_tendsto ω)).liminf_eq.symm
    simp_rw [hpt_lim]
    refine (MeasureTheory.lintegral_liminf_le fun n ↦
      ENNReal.measurable_ofReal.comp (hfn_meas n)).trans ?_
    refine Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall fun n ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [← ofReal_integral_eq_lintegral_ofReal (hfn_int n) (ae_of_all _ (hfn_nn n))]
    exact ENNReal.ofReal_le_ofReal (htrunc_bound n)
  have hflim_int : Integrable f_lim P := by
    refine ⟨hflim_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have heq : (∫⁻ ω, ENNReal.ofReal ‖f_lim ω‖ ∂P) = ∫⁻ ω, ENNReal.ofReal (f_lim ω) ∂P :=
      lintegral_congr fun ω ↦ by rw [Real.norm_of_nonneg (hflim_nn ω)]
    rw [heq]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hflim_int, ?_⟩
  have heq_int := ofReal_integral_eq_lintegral_ofReal hflim_int (ae_of_all _ hflim_nn)
  rw [← heq_int] at hlint_le
  exact (ENNReal.ofReal_le_ofReal_iff (div_nonneg hC_nn (by positivity))).mp hlint_le

/-- Smooth Gaussian cavity concentration at fixed species weights: in the high-temperature regime
$0 \le \beta < \beta_0(\Delta^2, \lambda)$, for any $U \in C^\infty(\mathbb{R})$ satisfying
`HasGaussianDerivMoments U`, any species $s \in \mathrm{Fin}\, m$, and any integer $k \ge 1$, there
exists an $N$- and $h$-independent constant $C \ge 0$ such that for all $N > 0$ with
$\lambda_{t, N} = \lambda_t$, all external fields $h \in \mathbb{R}$, and any MSK disorder $g$ and
independent species-$s$ Gaussian probe $\eta^s$,
$$\mathbb{E}\left( \left\langle U\left(\frac{1}{\sqrt{N}} \sum_{j=1}^N \eta_j^s \bar{\sigma}_j
\right) \right\rangle - \mathbb{E}_\xi U\left(\xi \sqrt{(\Delta^2 \Lambda (\mathbf{1} -
\mathbf{q}))_s}\right) \right)^{2k} \le \frac{C}{N^k}.$$ -/
theorem thm_key_gaussian_concentration {m : ℕ}
    {Δ2 : Matrix (Fin m) (Fin m) ℝ} (hΔ2 : ∀ a b, 0 ≤ Δ2 a b) (hΔ2_symm : Δ2.IsSymm)
    {lam : Fin m → ℝ} (hlam : IsSpeciesWeights lam)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < β₀ Δ2 lam)
    (s : Fin m) {k : ℕ} (hk : 1 ≤ k)
    {U : ℝ → ℝ} (hU : HasGaussianDerivMoments U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 0 < N → ∀ {species : Fin N → Fin m},
      (∀ t, lamN N species t = lam t) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        {g : Ω → Fin N → Fin N → ℝ} {η : Ω → Fin N → ℝ},
        IsMskDisorder Δ2 species P g →
        IsMskProbe Δ2 species s P g η →
        ∀ (h : ℝ),
        let q := mskFixedPoint Δ2 lam β h
        let σ₀ := Real.sqrt ((Δ2 * Matrix.diagonal lam).mulVec (1 - q) s)
        let uMean := ∫ z : ℝ, U (z * σ₀) ∂gaussianReal 0 1
        Integrable (fun ω ↦
          (mskExpect β h N (g ω)
            (fun σ ↦ U ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β h (g ω) σ j)) -
            uMean) ^ (2 * k)) P ∧
        ∫ ω, (mskExpect β h N (g ω)
            (fun σ ↦ U ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β h (g ω) σ j)) -
            uMean) ^ (2 * k) ∂P ≤ C / (N : ℝ) ^ k := by
  have hm_pos : 0 < m := by linarith [hlam.1]
  have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  obtain ⟨t_min, _, ht_min⟩ := Finset.exists_min_image Finset.univ lam Finset.univ_nonempty
  let cLam : ℝ := lam t_min
  have hcLam : 0 < cLam := (hlam.2.1 t_min).1
  have hβ0_pos : 0 < β₀ Δ2 lam := lt_of_le_of_lt hβ0 hβ
  have hβc_pos : 0 < βc Δ2 lam := by linarith [β₀_le_half_βc Δ2 lam]
  have hρ_pos : 0 < mskSpectralRadius Δ2 lam := by
    rw [βc_def, inv_pos, Real.sqrt_pos] at hβc_pos; exact hβc_pos
  have hΔ2_ne : ∃ a b, Δ2 a b ≠ 0 := by
    by_contra hall; push Not at hall
    have hzero : symmScaledMatrix Δ2 lam = 0 := by
      ext a b; simp [symmScaledMatrix_apply, hall a b]
    rw [mskSpectralRadius_def, hzero, norm_zero] at hρ_pos
    exact lt_irrefl 0 hρ_pos
  have hα_pos : 0 < 4 * indefiniteIndicator Δ2 := by linarith [one_le_indefiniteIndicator Δ2]
  have hβ_mul : β * Real.sqrt (4 * indefiniteIndicator Δ2) < βc Δ2 lam := by
    rw [β₀_def] at hβ; exact (lt_div_iff₀ (Real.sqrt_pos.mpr hα_pos)).mp hβ
  have h4αβ : 4 * indefiniteIndicator Δ2 * β ^ 2 < (βc Δ2 lam) ^ 2 := by
    have hsq := pow_lt_pow_left₀ hβ_mul (mul_nonneg hβ0 (Real.sqrt_nonneg _)) (by norm_num : 2 ≠ 0)
    rw [mul_pow, Real.sq_sqrt hα_pos.le] at hsq; linarith
  let γ : ℝ := ((βc Δ2 lam) ^ 2 - 4 * indefiniteIndicator Δ2 * β ^ 2) / 4
  have hγ : 0 < γ := by dsimp [γ]; linarith
  let ρMax : ℝ := mskSpectralRadius Δ2 lam
  let θ : ℝ := (2 * γ + 4 * indefiniteIndicator Δ2 * β ^ 2) * ρMax
  have hθ_lt : θ < 1 := by
    have h1 := βc_sq_mul_mskSpectralRadius hρ_pos
    have h2 : 2 * γ + 4 * indefiniteIndicator Δ2 * β ^ 2 < (βc Δ2 lam) ^ 2 := by dsimp [γ]; linarith
    dsimp only [θ, ρMax]
    calc (2 * γ + 4 * indefiniteIndicator Δ2 * β ^ 2) * mskSpectralRadius Δ2 lam
        < (βc Δ2 lam) ^ 2 * mskSpectralRadius Δ2 lam := mul_lt_mul_of_pos_right h2 hρ_pos
      _ = 1 := h1
  obtain ⟨C, hC_nn, hC⟩ := thm_key_uniform hΔ2 hΔ2_symm hΔ2_ne hcLam hρ_pos hγ le_rfl hθ_lt s hk hU
  refine ⟨C, hC_nn, fun {N} hN {species} hlam_eq {Ω} _ {P} {g} {η} hg hprobe h ↦ ?_⟩
  have hlam_fun : lamN N species = lam := funext hlam_eq
  have hlb : ∀ t, cLam ≤ lamN N species t := fun t ↦ by
    rw [hlam_eq t]; exact ht_min t (Finset.mem_univ t)
  have hρ_le : mskSpectralRadius Δ2 (lamN N species) ≤ ρMax := by rw [hlam_fun]
  have hres := hC hN hlb hρ_le hβ0 le_rfl hg hprobe h
  simpa only [hlam_fun] using hres

end MainKeyConcentration

end Papers.arxiv_2308_09099
