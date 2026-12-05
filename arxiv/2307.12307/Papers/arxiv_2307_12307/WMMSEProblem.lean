module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bojiang Li, Wen Chen, Zhendong Li, Qingqing
   Wu, Nan Cheng, Changle Li, Linglong Dai, "Robust Weighted Sum-Rate Maximization for
   Transmissive RIS Transmitter Enabled RSMA Networks", arXiv:2307.12307 (v1),
   https://arxiv.org/abs/2307.12307v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_12307/README.md.
-/

public import Papers.arxiv_2307_12307.SystemModel
public import PaperLib.Optimization.Nonconvex.WMMSE.Basic

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# WMMSE Reformulation and Sample-Average Problem (P3)

Formalization of the linear MMSE receiver equalization, rate–WMMSE variational equivalence, and
sample-average approximation (SAA) WMMSE reformulation `(P3)` from `arXiv:2307.12307v1`
(Section III.B, Eqs. (10)–(19d)):

1. **Linear receivers and instantaneous MSEs**: common-stream equalizer estimate
   `equalizedCommonStream` and post-SIC private-stream equalizer estimate `equalizedPrivateStream`
   (Section III.B), instantaneous MSEs `commonMSE` and `privateMSE` (Eqs. (10a)–(10b)), bridges to
   `Optimization.complexMSE`, and second-moment expectation identities (`expected_commonMSE_eq`,
   `expected_privateMSE_eq`).
2. **Repaired conjugate MMSE equalizers and exact MMSE identities**: conjugate MMSE equalizers
   `mmseCommonEqualizer` and `mmsePrivateEqualizer` (Eqs. (12a)–(12b)), bridges to
   `Optimization.mmseEqualizer`, global MSE optimality (`commonMSE_mmse_le`, `privateMSE_mmse_le`),
   strict suboptimality of unconjugated equalizers (`commonMSE_mmse_lt_unconjugated`,
   `privateMSE_mmse_lt_unconjugated`), closed-form MMSE values (Eq. (13)), unit-interval bounds,
   and SINR/rate identities (`commonSINR_eq_inv_mmse_sub_one`, `privateSINR_eq_inv_mmse_sub_one`,
   `commonRate_eq_neg_logb_mmse`, `privateRate_eq_neg_logb_mmse`).
3. **Normalized bit-unit WMSE and rate–WMMSE variational duality**: `commonWMSE`, `privateWMSE`
   via `Optimization.bitWMSE` (Eq. (14)), optimal MMSE weights `mmseCommonWeight` and
   `mmsePrivateWeight` (Eq. (16a)), positivity and ratio identities, and variational lower
   bounds and attainment (`commonWMSE_ge_one_sub_rate`, `commonWMSE_mmse_eq`,
   `privateWMSE_ge_one_sub_rate`, `privateWMSE_mmse_eq`, Eq. (17)).
4. **Sample-average WMSE and Problem `(P3)`**: `EqualizerEnsemble`, `WeightEnsemble`,
   `WeightEnsemble.IsPos`, sample-average WMSEs `saaCommonWMSE` and `saaPrivateWMSE` (Eq. (18)),
   `mmseEqualizerEnsemble`, `mmseWeightEnsemble`, SAA rate–WMSE bounds, Problem `(P3)` feasibility
   `IsP3Feasible` and objective `p3Objective`, MMSE receiver/weight optimality
   (`p3Objective_eq_at_mmse`, `p3Objective_ge_at_mmse`), and feasibility equivalence with `(P2)`
   (`p3_feasible_of_rate_feasible`, `rate_feasible_of_p3_feasible`, Eqs. (19a)–(19d)).

## Formalization Notes

1. **Conjugate MMSE equalizers in Eqs. (12a)–(12b)**: `arXiv:2307.12307v1` writes
   $g_{c,k}^{\mathrm{MSE}} = \sqrt{p_c} \mathbf{h}_k^H \mathbf{f}_c T_{c,k}^{-1}$ and
   $g_{p,k}^{\mathrm{MSE}} = \sqrt{p_k} \mathbf{h}_k^H \mathbf{f}_k T_{p,k}^{-1}$ without complex
   conjugation on $\mathbf{h}_k^H \mathbf{f}_c$ and $\mathbf{h}_k^H \mathbf{f}_k$. Because the
   bilinear term $-2 \Re\{\sqrt{p_i} g_{i,k} \mathbf{h}_k^H \mathbf{f}_i\}$ in Eqs. (10a)–(10b)
   is minimized when $g_{i,k} \sqrt{p_i} \mathbf{h}_k^H \mathbf{f}_i \in \mathbb{R}_{\ge 0}$,
   the minimizing equalizers are the conjugated expressions
   $g_{c,k}^{\mathrm{MSE}} = \sqrt{p_c} (\mathbf{h}_k^H \mathbf{f}_c)^* T_{c,k}^{-1}$ and
   $g_{p,k}^{\mathrm{MSE}} = \sqrt{p_k} (\mathbf{h}_k^H \mathbf{f}_k)^* T_{p,k}^{-1}$, formalized
   in `mmseCommonEqualizer` and `mmsePrivateEqualizer`.
2. **Base-2 logarithm scaling in Eqs. (14), (16a), and (17)**: `arXiv:2307.12307v1` defines
   $\xi_{i,k} = \omega_{i,k} \varepsilon_{i,k} - \log_2(\omega_{i,k})$ in Eq. (14), omits the
   resulting $1/\ln 2$ factor when setting $\omega_{i,k}^{\mathrm{MSE}} =
   (\varepsilon_{i,k}^{\mathrm{MSE}})^{-1}$ in Eq. (16a), and concludes
   $\min_{\omega_{i,k}, g_{i,k}} \xi_{i,k} = 1 - R_{i,k}$ in Eq. (17). With unscaled
   $\omega \varepsilon - \log_2 \omega$, the infimum over $\omega > 0$ is strictly less than
   $1 - R_{i,k}$. Normalizing the bit-unit WMSE via `Optimization.bitWMSE`,
   $\xi_{i,k} = (\omega_{i,k} \varepsilon_{i,k} - 1) / \ln 2 - \log_2(\omega_{i,k}) + 1$,
   makes $\omega_{i,k}^{\mathrm{MSE}} = (\varepsilon_{i,k}^{\mathrm{MSE}})^{-1}$ exact and
   preserves $\min_{\omega_{i,k} > 0, g_{i,k}} \xi_{i,k} = 1 - R_{i,k}$.
-/

@[expose] public section

namespace Papers.arxiv_2307_12307

noncomputable section

open MeasureTheory PaperLib
open scoped InnerProductSpace

/-! ### Linear Equalizers and Instantaneous MSEs -/

/-- Linear receiver estimate `g_c * y_k` of the common data stream at a user. -/
def equalizedCommonStream (g_c y_k : ℂ) : ℂ := g_c * y_k

/-- Definitional equality for `equalizedCommonStream`. -/
theorem equalizedCommonStream_def (g_c y_k : ℂ) :
    equalizedCommonStream g_c y_k = g_c * y_k := rfl

/-- Post-SIC linear receiver estimate `g_p * (y_k - √p_c (h_k^H f_c) s_c)` of the private data
stream at a user after cancelling the decoded common stream. -/
def equalizedPrivateStream {N K : ℕ} (g_p y_k : ℂ) (p : PowerAllocation K)
    (F : RISPrecoder N K) (h_k : EuclideanSpace ℂ (Fin N)) (s_c : ℂ) : ℂ :=
  g_p * (y_k - (Real.sqrt p.common : ℂ) * ⟪h_k, F.common⟫_ℂ * s_c)

/-- Definitional equality for `equalizedPrivateStream`. -/
theorem equalizedPrivateStream_def {N K : ℕ} (g_p y_k : ℂ) (p : PowerAllocation K)
    (F : RISPrecoder N K) (h_k : EuclideanSpace ℂ (Fin N)) (s_c : ℂ) :
    equalizedPrivateStream g_p y_k p F h_k s_c =
      g_p * (y_k - (Real.sqrt p.common : ℂ) * ⟪h_k, F.common⟫_ℂ * s_c) := rfl

/-- Instantaneous common-stream mean-squared error
`|g_c|^2 T_{c,k} - 2 Re(√p_c g_c h_k^H f_c) + 1` at a user. -/
def commonMSE {N K : ℕ} (σ2 : ℝ) (h_k : EuclideanSpace ℂ (Fin N))
    (p : PowerAllocation K) (F : RISPrecoder N K) (g_c : ℂ) : ℝ :=
  Complex.normSq g_c * totalCommonPower σ2 h_k p F -
    2 * ((Real.sqrt p.common : ℂ) * g_c * ⟪h_k, F.common⟫_ℂ).re + 1

/-- Definitional equality for `commonMSE`. -/
theorem commonMSE_def {N K : ℕ} (σ2 : ℝ) (h_k : EuclideanSpace ℂ (Fin N))
    (p : PowerAllocation K) (F : RISPrecoder N K) (g_c : ℂ) :
    commonMSE σ2 h_k p F g_c = Complex.normSq g_c * totalCommonPower σ2 h_k p F -
      2 * ((Real.sqrt p.common : ℂ) * g_c * ⟪h_k, F.common⟫_ℂ).re + 1 := rfl

/-- Instantaneous private-stream mean-squared error
`|g_p|^2 T_{p,k} - 2 Re(√p_k g_p h_k^H f_k) + 1` at user `k`. -/
def privateMSE {N K : ℕ} (σ2 : ℝ) (h_k : EuclideanSpace ℂ (Fin N))
    (p : PowerAllocation K) (F : RISPrecoder N K) (k : Fin K) (g_p : ℂ) : ℝ :=
  Complex.normSq g_p * totalPrivatePower σ2 h_k p F -
    2 * ((Real.sqrt (p.priv k) : ℂ) * g_p * ⟪h_k, F.priv k⟫_ℂ).re + 1

/-- Definitional equality for `privateMSE`. -/
theorem privateMSE_def {N K : ℕ} (σ2 : ℝ) (h_k : EuclideanSpace ℂ (Fin N))
    (p : PowerAllocation K) (F : RISPrecoder N K) (k : Fin K) (g_p : ℂ) :
    privateMSE σ2 h_k p F k g_p = Complex.normSq g_p * totalPrivatePower σ2 h_k p F -
      2 * ((Real.sqrt (p.priv k) : ℂ) * g_p * ⟪h_k, F.priv k⟫_ℂ).re + 1 := rfl

/-- Bridge expressing `commonMSE` in terms of `Optimization.complexMSE`. -/
theorem commonMSE_eq_complexMSE {N K : ℕ} (σ2 : ℝ) (h_k : EuclideanSpace ℂ (Fin N))
    (p : PowerAllocation K) (F : RISPrecoder N K) (g_c : ℂ) :
    commonMSE σ2 h_k p F g_c = Optimization.complexMSE (totalCommonPower σ2 h_k p F)
      ((Real.sqrt p.common : ℂ) * ⟪h_k, F.common⟫_ℂ) g_c := by
  rw [commonMSE_def, Optimization.complexMSE_def]
  have hmul : (Real.sqrt p.common : ℂ) * g_c * ⟪h_k, F.common⟫_ℂ =
      g_c * ((Real.sqrt p.common : ℂ) * ⟪h_k, F.common⟫_ℂ) := by ring
  rw [hmul]

/-- Bridge expressing `privateMSE` in terms of `Optimization.complexMSE`. -/
theorem privateMSE_eq_complexMSE {N K : ℕ} (σ2 : ℝ) (h_k : EuclideanSpace ℂ (Fin N))
    (p : PowerAllocation K) (F : RISPrecoder N K) (k : Fin K) (g_p : ℂ) :
    privateMSE σ2 h_k p F k g_p = Optimization.complexMSE (totalPrivatePower σ2 h_k p F)
      ((Real.sqrt (p.priv k) : ℂ) * ⟪h_k, F.priv k⟫_ℂ) g_p := by
  rw [privateMSE_def, Optimization.complexMSE_def]
  have hmul : (Real.sqrt (p.priv k) : ℂ) * g_p * ⟪h_k, F.priv k⟫_ℂ =
      g_p * ((Real.sqrt (p.priv k) : ℂ) * ⟪h_k, F.priv k⟫_ℂ) := by ring
  rw [hmul]

/-! ### Probabilistic MSE Expectation Identities -/

private lemma normSq_sqrt_mul_inner {N : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (h_k v : EuclideanSpace ℂ (Fin N)) :
    Complex.normSq ((Real.sqrt r : ℂ) * ⟪h_k, v⟫_ℂ) = r * Complex.normSq ⟪h_k, v⟫_ℂ := by
  rw [Complex.normSq_mul, Complex.normSq_ofReal, Real.mul_self_sqrt hr]

private lemma normSq_common_eff {N K : ℕ} {p : PowerAllocation K} (hp_c : 0 ≤ p.common)
    {h_k : EuclideanSpace ℂ (Fin N)} {F : RISPrecoder N K} :
    Complex.normSq ((Real.sqrt p.common : ℂ) * ⟪h_k, F.common⟫_ℂ) =
      commonSignalPower h_k p F :=
  (commonSignalPower_def _ _ _).symm ▸ normSq_sqrt_mul_inner hp_c h_k F.common

private lemma normSq_priv_eff {N K : ℕ} {p : PowerAllocation K} (hp : ∀ j, 0 ≤ p.priv j)
    {h_k : EuclideanSpace ℂ (Fin N)} {F : RISPrecoder N K} {k : Fin K} :
    Complex.normSq ((Real.sqrt (p.priv k) : ℂ) * ⟪h_k, F.priv k⟫_ℂ) =
      privateSignalPower h_k p F k :=
  (privateSignalPower_def _ _ _ _).symm ▸ normSq_sqrt_mul_inner (hp k) h_k (F.priv k)

private lemma totalPrivatePower_eq_add {N K : ℕ} {σ2 : ℝ} {h_k : EuclideanSpace ℂ (Fin N)}
    {p : PowerAllocation K} {F : RISPrecoder N K} {k : Fin K} :
    totalPrivatePower σ2 h_k p F =
      privateSignalPower h_k p F k + interfPrivatePower σ2 h_k p F k := by
  linarith [interfPrivatePower_eq_totalPrivatePower_sub σ2 h_k p F k]

private lemma complex_normSq_add (z w : ℂ) :
    Complex.normSq (z + w) = Complex.normSq z + Complex.normSq w + 2 * (z * star w).re := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private lemma integrable_sum' {ι Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] (S : Finset ι) (f : ι → Ω → E) (hf : ∀ i ∈ S, Integrable (f i) μ) :
    Integrable (fun ω => ∑ i ∈ S, f i ω) μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i S)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma integral_sum' {ι Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (S : Finset ι) (f : ι → Ω → E)
    (hf : ∀ i ∈ S, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ S, f i ω) ∂μ = ∑ i ∈ S, ∫ ω, f i ω ∂μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i S))
      (integrable_sum' S f fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

private lemma integral_two_re_mul_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℂ} (hf_int : Integrable f μ) (hf_eq : ∫ ω, f ω ∂μ = 0) :
    ∫ ω, 2 * (f ω).re ∂μ = 0 := by
  rw [integral_const_mul]
  change 2 * ∫ ω, Complex.reCLM (f ω) ∂μ = 0
  rw [Complex.reCLM.integral_comp_comm hf_int, hf_eq, map_zero, mul_zero]

private lemma integrable_and_integral_sum_mul_zero {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (S : Finset ι) (c : ι → ℂ) (g : ι → Ω → ℂ)
    (hg_int : ∀ i ∈ S, Integrable (g i) μ) (hg_eq : ∀ i ∈ S, ∫ ω, g i ω ∂μ = 0) :
    Integrable (fun ω => ∑ i ∈ S, c i * g i ω) μ ∧
      ∫ ω, (∑ i ∈ S, c i * g i ω) ∂μ = 0 := by
  have hint : ∀ i ∈ S, Integrable (fun ω => c i * g i ω) μ :=
    fun i hi => (hg_int i hi).const_mul (c i)
  refine ⟨integrable_sum' S _ hint, ?_⟩
  rw [integral_sum' S _ hint]
  exact Finset.sum_eq_zero fun i hi => by rw [integral_const_mul, hg_eq i hi, mul_zero]

private lemma integrable_and_integral_normSq_finset_sum {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (S : Finset ι) (f : ι → Ω → ℂ)
    (hf_int : ∀ i ∈ S, Integrable (fun ω => Complex.normSq (f i ω)) μ)
    (hf_pair_int : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Integrable (fun ω => f i ω * star (f j ω)) μ)
    (hf_pair_eq : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∫ ω, f i ω * star (f j ω) ∂μ = 0) :
    Integrable (fun ω => Complex.normSq (∑ i ∈ S, f i ω)) μ ∧
      ∫ ω, Complex.normSq (∑ i ∈ S, f i ω) ∂μ =
        ∑ i ∈ S, ∫ ω, Complex.normSq (f i ω) ∂μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have ih' := ih (fun j hj => hf_int j (Finset.mem_insert_of_mem hj))
      (fun a ha b hb hab =>
        hf_pair_int a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) hab)
      (fun a ha b hb hab =>
        hf_pair_eq a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) hab)
    have hfi_int : Integrable (fun ω => Complex.normSq (f i ω)) μ :=
      hf_int i (Finset.mem_insert_self i S)
    have hcross_term_int : ∀ j ∈ S, Integrable (fun ω => 2 * (f i ω * star (f j ω)).re) μ :=
      fun j hj => (Complex.reCLM.integrable_comp (hf_pair_int i (Finset.mem_insert_self i S) j
        (Finset.mem_insert_of_mem hj) (fun hij => hi (hij ▸ hj)))).const_mul 2
    have hcross_sum_int : Integrable (fun ω => ∑ j ∈ S, 2 * (f i ω * star (f j ω)).re) μ :=
      integrable_sum' S _ hcross_term_int
    have hpt : ∀ ω : Ω, Complex.normSq (∑ j ∈ insert i S, f j ω) =
        (Complex.normSq (f i ω) + Complex.normSq (∑ j ∈ S, f j ω)) +
          ∑ j ∈ S, 2 * (f i ω * star (f j ω)).re := by
      intro ω
      rw [Finset.sum_insert hi, complex_normSq_add, star_sum, Finset.mul_sum]
      change Complex.normSq (f i ω) + Complex.normSq (∑ j ∈ S, f j ω) +
          2 * Complex.reCLM (∑ j ∈ S, f i ω * star (f j ω)) = _
      rw [map_sum Complex.reCLM, Finset.mul_sum]; rfl
    have hsum_zero : ∫ ω, (∑ j ∈ S, 2 * (f i ω * star (f j ω)).re) ∂μ = 0 := by
      rw [integral_sum' S _ hcross_term_int]
      exact Finset.sum_eq_zero fun j hj => integral_two_re_mul_eq_zero
        (hf_pair_int i (Finset.mem_insert_self i S) j (Finset.mem_insert_of_mem hj)
          (fun h => hi (h ▸ hj)))
        (hf_pair_eq i (Finset.mem_insert_self i S) j (Finset.mem_insert_of_mem hj)
          (fun h => hi (h ▸ hj)))
    have h12_int : Integrable
        (fun ω => Complex.normSq (f i ω) + Complex.normSq (∑ j ∈ S, f j ω)) μ :=
      hfi_int.add ih'.1
    refine ⟨?_, ?_⟩
    · simp_rw [hpt]; exact h12_int.add hcross_sum_int
    · simp_rw [hpt]
      rw [integral_add h12_int hcross_sum_int, integral_add hfi_int ih'.1,
        hsum_zero, add_zero, ih'.2, Finset.sum_insert hi]

private lemma expected_streamMSE_aux {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {σ2 : ℝ} (S : Finset (Fin K)) (a : Fin K → ℂ) (h0 g : ℂ)
    (s0 : Ω → ℂ) (s : Fin K → Ω → ℂ) (n_k : Ω → ℂ)
    (hs0_int : Integrable (fun ω => Complex.normSq (s0 ω)) μ)
    (hs_int : ∀ j ∈ S, Integrable (fun ω => Complex.normSq (s j ω)) μ)
    (hn_int : Integrable (fun ω => Complex.normSq (n_k ω)) μ)
    (hs0_s_int : ∀ j ∈ S, Integrable (fun ω => s0 ω * star (s j ω)) μ)
    (hs0_n_int : Integrable (fun ω => s0 ω * star (n_k ω)) μ)
    (hs_pair_int : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Integrable (fun ω => s i ω * star (s j ω)) μ)
    (hs_n_int : ∀ j ∈ S, Integrable (fun ω => s j ω * star (n_k ω)) μ)
    (hs0_eq : ∫ ω, Complex.normSq (s0 ω) ∂μ = 1)
    (hs_eq : ∀ j ∈ S, ∫ ω, Complex.normSq (s j ω) ∂μ = 1)
    (hn_eq : ∫ ω, Complex.normSq (n_k ω) ∂μ = σ2)
    (hs0_s_eq : ∀ j ∈ S, ∫ ω, s0 ω * star (s j ω) ∂μ = 0)
    (hs0_n_eq : ∫ ω, s0 ω * star (n_k ω) ∂μ = 0)
    (hs_pair_eq : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∫ ω, s i ω * star (s j ω) ∂μ = 0)
    (hs_n_eq : ∀ j ∈ S, ∫ ω, s j ω * star (n_k ω) ∂μ = 0) :
    ∫ ω, Complex.normSq (g * (h0 * s0 ω + ((∑ j ∈ S, a j * s j ω) + n_k ω)) - s0 ω) ∂μ =
      Optimization.complexMSE
        (Complex.normSq h0 + ((∑ j ∈ S, Complex.normSq (a j)) + σ2)) h0 g := by
  let Z : Ω → ℂ := fun ω => ∑ j ∈ S, a j * s j ω
  let w : Ω → ℂ := fun ω => Z ω + n_k ω
  have hZ := integrable_and_integral_normSq_finset_sum S (fun j ω => a j * s j ω)
    (fun j hj => by simp_rw [Complex.normSq_mul]; exact (hs_int j hj).const_mul _)
    (fun i hi j hj hij => by
      have hmul : (fun ω => (a i * s i ω) * star (a j * s j ω)) =
          fun ω => (a i * star (a j)) * (s i ω * star (s j ω)) := by ext ω; rw [star_mul']; ring
      rw [hmul]; exact (hs_pair_int i hi j hj hij).const_mul _)
    (fun i hi j hj hij => by
      have hmul : (fun ω => (a i * s i ω) * star (a j * s j ω)) =
          fun ω => (a i * star (a j)) * (s i ω * star (s j ω)) := by ext ω; rw [star_mul']; ring
      rw [hmul, integral_const_mul, hs_pair_eq i hi j hj hij, mul_zero])
  have hZ_int : Integrable (fun ω => Complex.normSq (Z ω)) μ := hZ.1
  have hZ_eq : ∫ ω, Complex.normSq (Z ω) ∂μ = ∑ j ∈ S, Complex.normSq (a j) := by
    change ∫ ω, Complex.normSq (∑ i ∈ S, a i * s i ω) ∂μ = _
    rw [hZ.2]
    exact Finset.sum_congr rfl fun j hj => by
      simp_rw [Complex.normSq_mul]; rw [integral_const_mul, hs_eq j hj, mul_one]
  have hZn_sum := integrable_and_integral_sum_mul_zero S a (fun j ω => s j ω * star (n_k ω))
    hs_n_int hs_n_eq
  have hZn_pt : (fun ω => Z ω * star (n_k ω)) = fun ω => ∑ j ∈ S, a j * (s j ω * star (n_k ω)) := by
    ext ω; simp only [Z, Finset.sum_mul, mul_assoc]
  have hZn_prod_int : Integrable (fun ω => Z ω * star (n_k ω)) μ := hZn_pt ▸ hZn_sum.1
  have hZn_int : Integrable (fun ω => 2 * (Z ω * star (n_k ω)).re) μ :=
    (Complex.reCLM.integrable_comp hZn_prod_int).const_mul 2
  have hZn_eq : ∫ ω, 2 * (Z ω * star (n_k ω)).re ∂μ = 0 :=
    integral_two_re_mul_eq_zero hZn_prod_int (hZn_pt ▸ hZn_sum.2)
  have hw_pt : ∀ ω : Ω, Complex.normSq (w ω) =
      (Complex.normSq (Z ω) + Complex.normSq (n_k ω)) + 2 * (Z ω * star (n_k ω)).re :=
    fun ω => complex_normSq_add (Z ω) (n_k ω)
  have hZn_sum_int : Integrable (fun ω => Complex.normSq (Z ω) + Complex.normSq (n_k ω)) μ :=
    hZ_int.add hn_int
  have hw_int : Integrable (fun ω => Complex.normSq (w ω)) μ := by
    simp_rw [hw_pt]; exact hZn_sum_int.add hZn_int
  have hw_eq : ∫ ω, Complex.normSq (w ω) ∂μ = (∑ j ∈ S, Complex.normSq (a j)) + σ2 := by
    simp_rw [hw_pt]
    rw [integral_add hZn_sum_int hZn_int, integral_add hZ_int hn_int, hZ_eq, hn_eq,
      hZn_eq, add_zero]
  have hs0_sum := integrable_and_integral_sum_mul_zero S (fun j => star (a j))
    (fun j ω => s0 ω * star (s j ω)) hs0_s_int hs0_s_eq
  have hs0w_pt : (fun ω => s0 ω * star (w ω)) =
      fun ω => (∑ j ∈ S, star (a j) * (s0 ω * star (s j ω))) + s0 ω * star (n_k ω) := by
    ext ω; simp only [w, Z, star_add, star_sum, star_mul', mul_add, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun j _ => by ring
  have hs0w_int : Integrable (fun ω => s0 ω * star (w ω)) μ := hs0w_pt ▸ hs0_sum.1.add hs0_n_int
  have hs0w_eq : ∫ ω, s0 ω * star (w ω) ∂μ = 0 := by
    rw [hs0w_pt, integral_add hs0_sum.1 hs0_n_int, hs0_sum.2, hs0_n_eq, add_zero]
  exact Optimization.expected_complexMSE_eq hs0_int hw_int hs0w_int hs0_eq hw_eq hs0w_eq

/-- Probabilistic expectation identity for the common-stream MSE: when the data streams and noise
have unit/noise second moments and vanishing pairwise cross-expectations, the expected squared
error of `equalizedCommonStream` equals `commonMSE`. -/
theorem expected_commonMSE_eq {N K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {σ2 : ℝ} (h : ChannelEnsemble N K) {p : PowerAllocation K}
    (hp_c : 0 ≤ p.common) (hp : ∀ j, 0 ≤ p.priv j)
    (F : RISPrecoder N K) (k : Fin K) (g_c : ℂ)
    {s_c : Ω → ℂ} {s : Fin K → Ω → ℂ} {n_k : Ω → ℂ}
    (hs_c_int : Integrable (fun ω => Complex.normSq (s_c ω)) μ)
    (hs_int : ∀ j, Integrable (fun ω => Complex.normSq (s j ω)) μ)
    (hn_int : Integrable (fun ω => Complex.normSq (n_k ω)) μ)
    (hsc_s_int : ∀ j, Integrable (fun ω => s_c ω * star (s j ω)) μ)
    (hsc_n_int : Integrable (fun ω => s_c ω * star (n_k ω)) μ)
    (hs_pair_int : ∀ i j, i ≠ j → Integrable (fun ω => s i ω * star (s j ω)) μ)
    (hs_n_int : ∀ j, Integrable (fun ω => s j ω * star (n_k ω)) μ)
    (hs_c_eq : ∫ ω, Complex.normSq (s_c ω) ∂μ = 1)
    (hs_eq : ∀ j, ∫ ω, Complex.normSq (s j ω) ∂μ = 1)
    (hn_eq : ∫ ω, Complex.normSq (n_k ω) ∂μ = σ2)
    (hsc_s_eq : ∀ j, ∫ ω, s_c ω * star (s j ω) ∂μ = 0)
    (hsc_n_eq : ∫ ω, s_c ω * star (n_k ω) ∂μ = 0)
    (hs_pair_eq : ∀ i j, i ≠ j → ∫ ω, s i ω * star (s j ω) ∂μ = 0)
    (hs_n_eq : ∀ j, ∫ ω, s j ω * star (n_k ω) ∂μ = 0) :
    ∫ ω, Complex.normSq (equalizedCommonStream g_c
      (receivedSignal h p F (s_c ω) (fun j => s j ω) (n_k ω) k) - s_c ω) ∂μ =
      commonMSE σ2 (h k) p F g_c := by
  let a : Fin K → ℂ := fun j => (Real.sqrt (p.priv j) : ℂ) * ⟪h k, F.priv j⟫_ℂ
  let h0 : ℂ := (Real.sqrt p.common : ℂ) * ⟪h k, F.common⟫_ℂ
  have hpt : (fun ω => Complex.normSq (equalizedCommonStream g_c
      (receivedSignal h p F (s_c ω) (fun j => s j ω) (n_k ω) k) - s_c ω)) =
      fun ω => Complex.normSq
        (g_c * (h0 * s_c ω + ((∑ j ∈ Finset.univ, a j * s j ω) + n_k ω)) - s_c ω) := by
    ext ω; rw [equalizedCommonStream_def, receivedSignal_eq]
    have hsum : (∑ j : Fin K, (Real.sqrt (p.priv j) : ℂ) * s j ω * ⟪h k, F.priv j⟫_ℂ) =
        ∑ j ∈ Finset.univ, a j * s j ω :=
      Finset.sum_congr rfl fun j _ => by simp only [a]; ring
    have hcomm : (Real.sqrt p.common : ℂ) * s_c ω * ⟪h k, F.common⟫_ℂ = h0 * s_c ω := by
      simp only [h0]; ring
    rw [hsum, hcomm, add_assoc]
  rw [hpt, expected_streamMSE_aux Finset.univ a h0 g_c s_c s n_k hs_c_int
    (fun j _ => hs_int j) hn_int (fun j _ => hsc_s_int j) hsc_n_int
    (fun i _ j _ hij => hs_pair_int i j hij) (fun j _ => hs_n_int j) hs_c_eq
    (fun j _ => hs_eq j) hn_eq (fun j _ => hsc_s_eq j) hsc_n_eq
    (fun i _ j _ hij => hs_pair_eq i j hij) (fun j _ => hs_n_eq j)]
  have hI : (∑ j ∈ Finset.univ, Complex.normSq (a j)) + σ2 = interfCommonPower σ2 (h k) p F := by
    rw [interfCommonPower_def]
    exact congrArg (· + σ2) (Finset.sum_congr rfl fun j _ =>
      normSq_sqrt_mul_inner (hp j) (h k) (F.priv j))
  rw [normSq_common_eff hp_c, hI, ← totalCommonPower_def, ← commonMSE_eq_complexMSE]

/-- Probabilistic expectation identity for the post-SIC private-stream MSE: when the private
streams and noise have unit/noise second moments and vanishing pairwise cross-expectations, the
expected squared error of `equalizedPrivateStream` equals `privateMSE`. -/
theorem expected_privateMSE_eq {N K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {σ2 : ℝ} (h : ChannelEnsemble N K) {p : PowerAllocation K}
    (hp : ∀ j, 0 ≤ p.priv j) (F : RISPrecoder N K) (k : Fin K) (g_p : ℂ)
    (s_c : Ω → ℂ) {s : Fin K → Ω → ℂ} {n_k : Ω → ℂ}
    (hs_int : ∀ j, Integrable (fun ω => Complex.normSq (s j ω)) μ)
    (hn_int : Integrable (fun ω => Complex.normSq (n_k ω)) μ)
    (hs_pair_int : ∀ i j, i ≠ j → Integrable (fun ω => s i ω * star (s j ω)) μ)
    (hs_n_int : ∀ j, Integrable (fun ω => s j ω * star (n_k ω)) μ)
    (hs_eq : ∀ j, ∫ ω, Complex.normSq (s j ω) ∂μ = 1)
    (hn_eq : ∫ ω, Complex.normSq (n_k ω) ∂μ = σ2)
    (hs_pair_eq : ∀ i j, i ≠ j → ∫ ω, s i ω * star (s j ω) ∂μ = 0)
    (hs_n_eq : ∀ j, ∫ ω, s j ω * star (n_k ω) ∂μ = 0) :
    ∫ ω, Complex.normSq (equalizedPrivateStream g_p
      (receivedSignal h p F (s_c ω) (fun j => s j ω) (n_k ω) k) p F (h k) (s_c ω) - s k ω) ∂μ =
      privateMSE σ2 (h k) p F k g_p := by
  let S : Finset (Fin K) := Finset.univ.erase k
  let a : Fin K → ℂ := fun j => (Real.sqrt (p.priv j) : ℂ) * ⟪h k, F.priv j⟫_ℂ
  let h0 : ℂ := (Real.sqrt (p.priv k) : ℂ) * ⟪h k, F.priv k⟫_ℂ
  have hpt : (fun ω => Complex.normSq (equalizedPrivateStream g_p
      (receivedSignal h p F (s_c ω) (fun j => s j ω) (n_k ω) k) p F (h k) (s_c ω) - s k ω)) =
      fun ω => Complex.normSq
        (g_p * (h0 * s k ω + ((∑ j ∈ S, a j * s j ω) + n_k ω)) - s k ω) := by
    ext ω; rw [equalizedPrivateStream_def, receivedSignal_eq]
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun j : Fin K => (Real.sqrt (p.priv j) : ℂ) * s j ω * ⟪h k, F.priv j⟫_ℂ)
      (Finset.mem_univ k)
    have hsum : (∑ j ∈ S, (Real.sqrt (p.priv j) : ℂ) * s j ω * ⟪h k, F.priv j⟫_ℂ) =
        ∑ j ∈ S, a j * s j ω := Finset.sum_congr rfl fun j _ => by simp only [a]; ring
    rw [← hsplit, hsum]; congr 2; simp only [h0]; ring
  rw [hpt, expected_streamMSE_aux S a h0 g_p (s k) s n_k (hs_int k) (fun j _ => hs_int j) hn_int
    (fun j hj => hs_pair_int k j (Finset.ne_of_mem_erase hj).symm) (hs_n_int k)
    (fun i _ j _ hij => hs_pair_int i j hij) (fun j _ => hs_n_int j) (hs_eq k)
    (fun j _ => hs_eq j) hn_eq (fun j hj => hs_pair_eq k j (Finset.ne_of_mem_erase hj).symm)
    (hs_n_eq k) (fun i _ j _ hij => hs_pair_eq i j hij) (fun j _ => hs_n_eq j)]
  have hI : (∑ j ∈ S, Complex.normSq (a j)) + σ2 = interfPrivatePower σ2 (h k) p F k := by
    rw [interfPrivatePower_def]
    exact congrArg (· + σ2) (Finset.sum_congr rfl fun j _ =>
      normSq_sqrt_mul_inner (hp j) (h k) (F.priv j))
  rw [normSq_priv_eff hp, hI, ← totalPrivatePower_eq_add, ← privateMSE_eq_complexMSE]

/-! ### Repaired Conjugate MMSE Equalizers and Exact MMSE Identities -/

/-- Repaired conjugate MMSE equalizer `√p_c (h_k^H f_c)* / T_{c,k}` for the common stream. -/
def mmseCommonEqualizer {N K : ℕ} (σ2 : ℝ) (h_k : EuclideanSpace ℂ (Fin N))
    (p : PowerAllocation K) (F : RISPrecoder N K) : ℂ :=
  (Real.sqrt p.common : ℂ) * star ⟪h_k, F.common⟫_ℂ / totalCommonPower σ2 h_k p F

/-- Definitional equality for `mmseCommonEqualizer`. -/
theorem mmseCommonEqualizer_def {N K : ℕ} (σ2 : ℝ) (h_k : EuclideanSpace ℂ (Fin N))
    (p : PowerAllocation K) (F : RISPrecoder N K) : mmseCommonEqualizer σ2 h_k p F =
      (Real.sqrt p.common : ℂ) * star ⟪h_k, F.common⟫_ℂ / totalCommonPower σ2 h_k p F := rfl

/-- Repaired conjugate MMSE equalizer `√p_k (h_k^H f_k)* / T_{p,k}` for the private stream. -/
def mmsePrivateEqualizer {N K : ℕ} (σ2 : ℝ) (h_k : EuclideanSpace ℂ (Fin N))
    (p : PowerAllocation K) (F : RISPrecoder N K) (k : Fin K) : ℂ :=
  (Real.sqrt (p.priv k) : ℂ) * star ⟪h_k, F.priv k⟫_ℂ / totalPrivatePower σ2 h_k p F

/-- Definitional equality for `mmsePrivateEqualizer`. -/
theorem mmsePrivateEqualizer_def {N K : ℕ} (σ2 : ℝ) (h_k : EuclideanSpace ℂ (Fin N))
    (p : PowerAllocation K) (F : RISPrecoder N K) (k : Fin K) :
    mmsePrivateEqualizer σ2 h_k p F k =
      (Real.sqrt (p.priv k) : ℂ) * star ⟪h_k, F.priv k⟫_ℂ / totalPrivatePower σ2 h_k p F := rfl

/-- Bridge identifying `mmseCommonEqualizer` with `Optimization.mmseEqualizer`. -/
theorem mmseCommonEqualizer_eq {N K : ℕ} (σ2 : ℝ) (h_k : EuclideanSpace ℂ (Fin N))
    (p : PowerAllocation K) (F : RISPrecoder N K) :
    mmseCommonEqualizer σ2 h_k p F = Optimization.mmseEqualizer (totalCommonPower σ2 h_k p F)
      ((Real.sqrt p.common : ℂ) * ⟪h_k, F.common⟫_ℂ) := by
  rw [mmseCommonEqualizer_def, Optimization.mmseEqualizer_def, star_mul',
    Complex.star_def, Complex.conj_ofReal]

/-- Bridge identifying `mmsePrivateEqualizer` with `Optimization.mmseEqualizer`. -/
theorem mmsePrivateEqualizer_eq {N K : ℕ} (σ2 : ℝ) (h_k : EuclideanSpace ℂ (Fin N))
    (p : PowerAllocation K) (F : RISPrecoder N K) (k : Fin K) :
    mmsePrivateEqualizer σ2 h_k p F k = Optimization.mmseEqualizer (totalPrivatePower σ2 h_k p F)
      ((Real.sqrt (p.priv k) : ℂ) * ⟪h_k, F.priv k⟫_ℂ) := by
  rw [mmsePrivateEqualizer_def, Optimization.mmseEqualizer_def, star_mul',
    Complex.star_def, Complex.conj_ofReal]

/-- Global optimality of `mmseCommonEqualizer` over all complex equalizers `g_c`. -/
theorem commonMSE_mmse_le {N K : ℕ} {σ2 : ℝ} (hσ : 0 ≤ σ2)
    (h_k : EuclideanSpace ℂ (Fin N)) {p : PowerAllocation K}
    (hp_c : 0 ≤ p.common) (hp : ∀ j, 0 ≤ p.priv j) (F : RISPrecoder N K) (g_c : ℂ) :
    commonMSE σ2 h_k p F (mmseCommonEqualizer σ2 h_k p F) ≤ commonMSE σ2 h_k p F g_c := by
  rw [commonMSE_eq_complexMSE, commonMSE_eq_complexMSE, mmseCommonEqualizer_eq,
    totalCommonPower_def]
  have hI : 0 ≤ interfCommonPower σ2 h_k p F := by
    rw [interfCommonPower_def]
    exact add_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (hp j) (Complex.normSq_nonneg _)) hσ
  exact Optimization.complexMSE_mmseEqualizer_le_of_nonneg (normSq_common_eff hp_c) hI

/-- Global optimality of `mmsePrivateEqualizer` over all complex equalizers `g_p`. -/
theorem privateMSE_mmse_le {N K : ℕ} {σ2 : ℝ} (hσ : 0 ≤ σ2)
    (h_k : EuclideanSpace ℂ (Fin N)) {p : PowerAllocation K}
    (hp : ∀ j, 0 ≤ p.priv j) (F : RISPrecoder N K) (k : Fin K) (g_p : ℂ) :
    privateMSE σ2 h_k p F k (mmsePrivateEqualizer σ2 h_k p F k) ≤
      privateMSE σ2 h_k p F k g_p := by
  rw [privateMSE_eq_complexMSE, privateMSE_eq_complexMSE, mmsePrivateEqualizer_eq,
    totalPrivatePower_eq_add (k := k)]
  have hI : 0 ≤ interfPrivatePower σ2 h_k p F k := by
    rw [interfPrivatePower_def]
    exact add_nonneg
      (Finset.sum_nonneg fun j _ => mul_nonneg (hp j) (Complex.normSq_nonneg _)) hσ
  exact Optimization.complexMSE_mmseEqualizer_le_of_nonneg (normSq_priv_eff hp) hI

/-- Strict suboptimality of the unconjugated common-stream equalizer whenever `p_c > 0` and
`Im(h_k^H f_c) ≠ 0`. -/
theorem commonMSE_mmse_lt_unconjugated {N K : ℕ} {σ2 : ℝ} (hσ : 0 < σ2)
    {h_k : EuclideanSpace ℂ (Fin N)} {p : PowerAllocation K}
    (hp_c : 0 < p.common) (hp : ∀ j, 0 ≤ p.priv j) {F : RISPrecoder N K}
    (him : (⟪h_k, F.common⟫_ℂ).im ≠ 0) :
    commonMSE σ2 h_k p F (mmseCommonEqualizer σ2 h_k p F) < commonMSE σ2 h_k p F
      ((Real.sqrt p.common : ℂ) * ⟪h_k, F.common⟫_ℂ / totalCommonPower σ2 h_k p F) := by
  rw [commonMSE_eq_complexMSE, commonMSE_eq_complexMSE, mmseCommonEqualizer_eq,
    totalCommonPower_def, Complex.ofReal_add]
  have him' : ((Real.sqrt p.common : ℂ) * ⟪h_k, F.common⟫_ℂ).im ≠ 0 := by
    simpa [Complex.mul_im] using mul_ne_zero (Real.sqrt_pos.mpr hp_c).ne' him
  exact Optimization.complexMSE_unconjugated_strict_gt him' (normSq_common_eff hp_c.le)
    (mul_nonneg hp_c.le (Complex.normSq_nonneg _)) (interfCommonPower_pos hσ h_k hp F)

/-- Strict suboptimality of the unconjugated private-stream equalizer whenever `p_k > 0` and
`Im(h_k^H f_k) ≠ 0`. -/
theorem privateMSE_mmse_lt_unconjugated {N K : ℕ} {σ2 : ℝ} (hσ : 0 < σ2)
    {h_k : EuclideanSpace ℂ (Fin N)} {p : PowerAllocation K}
    (hp : ∀ j, 0 ≤ p.priv j) {F : RISPrecoder N K} (k : Fin K)
    (hp_k : 0 < p.priv k) (him : (⟪h_k, F.priv k⟫_ℂ).im ≠ 0) :
    privateMSE σ2 h_k p F k (mmsePrivateEqualizer σ2 h_k p F k) < privateMSE σ2 h_k p F k
      ((Real.sqrt (p.priv k) : ℂ) * ⟪h_k, F.priv k⟫_ℂ / totalPrivatePower σ2 h_k p F) := by
  rw [privateMSE_eq_complexMSE, privateMSE_eq_complexMSE, mmsePrivateEqualizer_eq,
    totalPrivatePower_eq_add (k := k), Complex.ofReal_add]
  have him' : ((Real.sqrt (p.priv k) : ℂ) * ⟪h_k, F.priv k⟫_ℂ).im ≠ 0 := by
    simpa [Complex.mul_im] using mul_ne_zero (Real.sqrt_pos.mpr hp_k).ne' him
  exact Optimization.complexMSE_unconjugated_strict_gt him' (normSq_priv_eff hp)
    (mul_nonneg (hp k) (Complex.normSq_nonneg _)) (interfPrivatePower_pos hσ h_k hp F k)

/-- Closed-form common-stream MMSE value `I_{c,k} / T_{c,k}`. -/
theorem commonMSE_mmse_eq {N K : ℕ} {σ2 : ℝ} (hσ : 0 < σ2)
    (h_k : EuclideanSpace ℂ (Fin N)) {p : PowerAllocation K}
    (hp_c : 0 ≤ p.common) (hp : ∀ j, 0 ≤ p.priv j) (F : RISPrecoder N K) :
    commonMSE σ2 h_k p F (mmseCommonEqualizer σ2 h_k p F) =
      interfCommonPower σ2 h_k p F / totalCommonPower σ2 h_k p F := by
  have hpos : 0 < totalCommonPower σ2 h_k p F := totalCommonPower_pos hσ h_k hp_c hp F
  rw [totalCommonPower_def] at hpos
  rw [commonMSE_eq_complexMSE, mmseCommonEqualizer_eq, totalCommonPower_def]
  exact Optimization.complexMSE_mmseEqualizer (normSq_common_eff hp_c) hpos.ne'

/-- Closed-form private-stream MMSE value `I_{p,k} / T_{p,k}`. -/
theorem privateMSE_mmse_eq {N K : ℕ} {σ2 : ℝ} (hσ : 0 < σ2)
    (h_k : EuclideanSpace ℂ (Fin N)) {p : PowerAllocation K}
    (hp : ∀ j, 0 ≤ p.priv j) (F : RISPrecoder N K) (k : Fin K) :
    privateMSE σ2 h_k p F k (mmsePrivateEqualizer σ2 h_k p F k) =
      interfPrivatePower σ2 h_k p F k / totalPrivatePower σ2 h_k p F := by
  have hpos : 0 < totalPrivatePower σ2 h_k p F := totalPrivatePower_pos hσ h_k hp F
  rw [totalPrivatePower_eq_add (k := k)] at hpos
  rw [privateMSE_eq_complexMSE, mmsePrivateEqualizer_eq, totalPrivatePower_eq_add (k := k)]
  exact Optimization.complexMSE_mmseEqualizer (normSq_priv_eff hp) hpos.ne'

/-- Strict positivity of the common-stream MMSE under positive noise variance. -/
theorem commonMMSE_pos {N K : ℕ} {σ2 : ℝ} (hσ : 0 < σ2)
    (h_k : EuclideanSpace ℂ (Fin N)) {p : PowerAllocation K}
    (hp_c : 0 ≤ p.common) (hp : ∀ j, 0 ≤ p.priv j) (F : RISPrecoder N K) :
    0 < commonMSE σ2 h_k p F (mmseCommonEqualizer σ2 h_k p F) := by
  rw [commonMSE_mmse_eq hσ h_k hp_c hp F]
  exact div_pos (interfCommonPower_pos hσ h_k hp F) (totalCommonPower_pos hσ h_k hp_c hp F)

/-- Upper bound `ε_{c,k}^{MSE} ≤ 1` for the common-stream MMSE. -/
theorem commonMMSE_le_one {N K : ℕ} {σ2 : ℝ} (hσ : 0 ≤ σ2)
    (h_k : EuclideanSpace ℂ (Fin N)) {p : PowerAllocation K}
    (hp_c : 0 ≤ p.common) (hp : ∀ j, 0 ≤ p.priv j) (F : RISPrecoder N K) :
    commonMSE σ2 h_k p F (mmseCommonEqualizer σ2 h_k p F) ≤ 1 := by
  have hle := commonMSE_mmse_le hσ h_k hp_c hp F 0
  have h0 : commonMSE σ2 h_k p F 0 = 1 := by simp [commonMSE_def]
  linarith

/-- Strict positivity of the private-stream MMSE under positive noise variance. -/
theorem privateMMSE_pos {N K : ℕ} {σ2 : ℝ} (hσ : 0 < σ2)
    (h_k : EuclideanSpace ℂ (Fin N)) {p : PowerAllocation K}
    (hp : ∀ j, 0 ≤ p.priv j) (F : RISPrecoder N K) (k : Fin K) :
    0 < privateMSE σ2 h_k p F k (mmsePrivateEqualizer σ2 h_k p F k) := by
  rw [privateMSE_mmse_eq hσ h_k hp F k]
  exact div_pos (interfPrivatePower_pos hσ h_k hp F k) (totalPrivatePower_pos hσ h_k hp F)

/-- Upper bound `ε_{p,k}^{MSE} ≤ 1` for the private-stream MMSE. -/
theorem privateMMSE_le_one {N K : ℕ} {σ2 : ℝ} (hσ : 0 ≤ σ2)
    (h_k : EuclideanSpace ℂ (Fin N)) {p : PowerAllocation K}
    (hp : ∀ j, 0 ≤ p.priv j) (F : RISPrecoder N K) (k : Fin K) :
    privateMSE σ2 h_k p F k (mmsePrivateEqualizer σ2 h_k p F k) ≤ 1 := by
  have hle := privateMSE_mmse_le hσ h_k hp F k 0
  have h0 : privateMSE σ2 h_k p F k 0 = 1 := by simp [privateMSE_def]
  linarith

/-- Common-stream SINR identity `γ_{c,k} = (ε_{c,k}^{MSE})⁻¹ - 1`. -/
theorem commonSINR_eq_inv_mmse_sub_one {N K : ℕ} {σ2 : ℝ} (hσ : 0 < σ2)
    (h_k : EuclideanSpace ℂ (Fin N)) {p : PowerAllocation K}
    (hp_c : 0 ≤ p.common) (hp : ∀ j, 0 ≤ p.priv j) (F : RISPrecoder N K) :
    commonSINR σ2 h_k p F =
      (commonMSE σ2 h_k p F (mmseCommonEqualizer σ2 h_k p F))⁻¹ - 1 := by
  have hI : 0 < interfCommonPower σ2 h_k p F := interfCommonPower_pos hσ h_k hp F
  have hT : 0 < totalCommonPower σ2 h_k p F := totalCommonPower_pos hσ h_k hp_c hp F
  rw [commonMSE_mmse_eq hσ h_k hp_c hp F, inv_div, commonSINR_def, totalCommonPower_def]
  field_simp [hI.ne', hT.ne']
  ring

/-- Private-stream SINR identity `γ_{p,k} = (ε_{p,k}^{MSE})⁻¹ - 1`. -/
theorem privateSINR_eq_inv_mmse_sub_one {N K : ℕ} {σ2 : ℝ} (hσ : 0 < σ2)
    (h_k : EuclideanSpace ℂ (Fin N)) {p : PowerAllocation K}
    (hp : ∀ j, 0 ≤ p.priv j) (F : RISPrecoder N K) (k : Fin K) :
    privateSINR σ2 h_k p F k =
      (privateMSE σ2 h_k p F k (mmsePrivateEqualizer σ2 h_k p F k))⁻¹ - 1 := by
  have hI : 0 < interfPrivatePower σ2 h_k p F k := interfPrivatePower_pos hσ h_k hp F k
  have hT : 0 < totalPrivatePower σ2 h_k p F := totalPrivatePower_pos hσ h_k hp F
  rw [privateMSE_mmse_eq hσ h_k hp F k, inv_div, privateSINR_def, totalPrivatePower_eq_add (k := k)]
  field_simp [hI.ne', ((totalPrivatePower_eq_add (k := k)).symm ▸ hT).ne']
  ring

/-- Common-stream rate identity `R_{c,k} = -log_2(ε_{c,k}^{MSE})`. -/
theorem commonRate_eq_neg_logb_mmse {N K : ℕ} {σ2 : ℝ} (hσ : 0 < σ2)
    (h_k : EuclideanSpace ℂ (Fin N)) {p : PowerAllocation K}
    (hp_c : 0 ≤ p.common) (hp : ∀ j, 0 ≤ p.priv j) (F : RISPrecoder N K) :
    commonRate σ2 h_k p F =
      -Real.logb 2 (commonMSE σ2 h_k p F (mmseCommonEqualizer σ2 h_k p F)) := by
  rw [commonRate_def, commonSINR_eq_inv_mmse_sub_one hσ h_k hp_c hp F, add_sub_cancel,
    Real.logb_inv]

/-- Private-stream rate identity `R_{p,k} = -log_2(ε_{p,k}^{MSE})`. -/
theorem privateRate_eq_neg_logb_mmse {N K : ℕ} {σ2 : ℝ} (hσ : 0 < σ2)
    (h_k : EuclideanSpace ℂ (Fin N)) {p : PowerAllocation K}
    (hp : ∀ j, 0 ≤ p.priv j) (F : RISPrecoder N K) (k : Fin K) :
    privateRate σ2 h_k p F k =
      -Real.logb 2 (privateMSE σ2 h_k p F k (mmsePrivateEqualizer σ2 h_k p F k)) := by
  rw [privateRate_def, privateSINR_eq_inv_mmse_sub_one hσ h_k hp F k, add_sub_cancel, Real.logb_inv]

/-! ### Normalized Bit-Unit WMSE and Rate–WMMSE Variational Duality -/

/-- Normalized bit-unit common-stream weighted MSE functional
`(ω_c * ε_{c,k} - 1) / ln 2 - log_2(ω_c) + 1`. -/
def commonWMSE {N K : ℕ} (σ2 : ℝ) (h_k : EuclideanSpace ℂ (Fin N))
    (p : PowerAllocation K) (F : RISPrecoder N K) (g_c : ℂ) (ω_c : ℝ) : ℝ :=
  Optimization.bitWMSE ω_c (commonMSE σ2 h_k p F g_c)

/-- Definitional equality for `commonWMSE`. -/
theorem commonWMSE_def {N K : ℕ} (σ2 : ℝ) (h_k : EuclideanSpace ℂ (Fin N))
    (p : PowerAllocation K) (F : RISPrecoder N K) (g_c : ℂ) (ω_c : ℝ) :
    commonWMSE σ2 h_k p F g_c ω_c = Optimization.bitWMSE ω_c (commonMSE σ2 h_k p F g_c) := rfl

/-- Normalized bit-unit private-stream weighted MSE functional
`(ω_p * ε_{p,k} - 1) / ln 2 - log_2(ω_p) + 1`. -/
def privateWMSE {N K : ℕ} (σ2 : ℝ) (h_k : EuclideanSpace ℂ (Fin N))
    (p : PowerAllocation K) (F : RISPrecoder N K) (k : Fin K) (g_p : ℂ) (ω_p : ℝ) : ℝ :=
  Optimization.bitWMSE ω_p (privateMSE σ2 h_k p F k g_p)

/-- Definitional equality for `privateWMSE`. -/
theorem privateWMSE_def {N K : ℕ} (σ2 : ℝ) (h_k : EuclideanSpace ℂ (Fin N))
    (p : PowerAllocation K) (F : RISPrecoder N K) (k : Fin K) (g_p : ℂ) (ω_p : ℝ) :
    privateWMSE σ2 h_k p F k g_p ω_p =
      Optimization.bitWMSE ω_p (privateMSE σ2 h_k p F k g_p) := rfl

/-- Optimal MMSE weight `ω_{c,k}^{MSE} = (ε_{c,k}^{MSE})⁻¹` for the common stream. -/
def mmseCommonWeight {N K : ℕ} (σ2 : ℝ) (h_k : EuclideanSpace ℂ (Fin N))
    (p : PowerAllocation K) (F : RISPrecoder N K) : ℝ :=
  (commonMSE σ2 h_k p F (mmseCommonEqualizer σ2 h_k p F))⁻¹

/-- Definitional equality for `mmseCommonWeight`. -/
theorem mmseCommonWeight_def {N K : ℕ} (σ2 : ℝ) (h_k : EuclideanSpace ℂ (Fin N))
    (p : PowerAllocation K) (F : RISPrecoder N K) : mmseCommonWeight σ2 h_k p F =
      (commonMSE σ2 h_k p F (mmseCommonEqualizer σ2 h_k p F))⁻¹ := rfl

/-- Optimal MMSE weight `ω_{p,k}^{MSE} = (ε_{p,k}^{MSE})⁻¹` for the private stream. -/
def mmsePrivateWeight {N K : ℕ} (σ2 : ℝ) (h_k : EuclideanSpace ℂ (Fin N))
    (p : PowerAllocation K) (F : RISPrecoder N K) (k : Fin K) : ℝ :=
  (privateMSE σ2 h_k p F k (mmsePrivateEqualizer σ2 h_k p F k))⁻¹

/-- Definitional equality for `mmsePrivateWeight`. -/
theorem mmsePrivateWeight_def {N K : ℕ} (σ2 : ℝ) (h_k : EuclideanSpace ℂ (Fin N))
    (p : PowerAllocation K) (F : RISPrecoder N K) (k : Fin K) :
    mmsePrivateWeight σ2 h_k p F k =
      (privateMSE σ2 h_k p F k (mmsePrivateEqualizer σ2 h_k p F k))⁻¹ := rfl

/-- Strict positivity of the optimal common-stream MMSE weight `ω_{c,k}^{MSE} > 0`. -/
theorem mmseCommonWeight_pos {N K : ℕ} {σ2 : ℝ} (hσ : 0 < σ2) (h_k : EuclideanSpace ℂ (Fin N))
    {p : PowerAllocation K} (hp_c : 0 ≤ p.common) (hp : ∀ j, 0 ≤ p.priv j)
    (F : RISPrecoder N K) : 0 < mmseCommonWeight σ2 h_k p F :=
  inv_pos.mpr (commonMMSE_pos hσ h_k hp_c hp F)

/-- Strict positivity of the optimal private-stream MMSE weight `ω_{p,k}^{MSE} > 0`. -/
theorem mmsePrivateWeight_pos {N K : ℕ} {σ2 : ℝ} (hσ : 0 < σ2) (h_k : EuclideanSpace ℂ (Fin N))
    {p : PowerAllocation K} (hp : ∀ j, 0 ≤ p.priv j) (F : RISPrecoder N K) (k : Fin K) :
    0 < mmsePrivateWeight σ2 h_k p F k :=
  inv_pos.mpr (privateMMSE_pos hσ h_k hp F k)

/-- Closed-form expression `ω_{c,k}^{MSE} = T_{c,k} / I_{c,k}` for the common-stream weight. -/
theorem mmseCommonWeight_eq_total_div_interf {N K : ℕ} {σ2 : ℝ} (hσ : 0 < σ2)
    (h_k : EuclideanSpace ℂ (Fin N)) {p : PowerAllocation K} (hp_c : 0 ≤ p.common)
    (hp : ∀ j, 0 ≤ p.priv j) (F : RISPrecoder N K) :
    mmseCommonWeight σ2 h_k p F = totalCommonPower σ2 h_k p F / interfCommonPower σ2 h_k p F := by
  rw [mmseCommonWeight_def, commonMSE_mmse_eq hσ h_k hp_c hp F, inv_div]

/-- Closed-form expression `ω_{p,k}^{MSE} = T_{p,k} / I_{p,k}` for the private-stream weight. -/
theorem mmsePrivateWeight_eq_total_div_interf {N K : ℕ} {σ2 : ℝ} (hσ : 0 < σ2)
    (h_k : EuclideanSpace ℂ (Fin N)) {p : PowerAllocation K} (hp : ∀ j, 0 ≤ p.priv j)
    (F : RISPrecoder N K) (k : Fin K) :
    mmsePrivateWeight σ2 h_k p F k =
      totalPrivatePower σ2 h_k p F / interfPrivatePower σ2 h_k p F k := by
  rw [mmsePrivateWeight_def, privateMSE_mmse_eq hσ h_k hp F k, inv_div]

/-- Variational lower bound `1 - R_{c,k} ≤ ξ_{c,k}(g_c, ω_c)` for any equalizer `g_c` and
positive weight `ω_c > 0`. -/
theorem commonWMSE_ge_one_sub_rate {N K : ℕ} {σ2 : ℝ} (hσ : 0 < σ2)
    (h_k : EuclideanSpace ℂ (Fin N)) {p : PowerAllocation K} (hp_c : 0 ≤ p.common)
    (hp : ∀ j, 0 ≤ p.priv j) (F : RISPrecoder N K) (g_c : ℂ) {ω_c : ℝ} (hω : 0 < ω_c) :
    1 - commonRate σ2 h_k p F ≤ commonWMSE σ2 h_k p F g_c ω_c := by
  rw [commonWMSE_def, commonMSE_eq_complexMSE, commonRate_def, commonSINR_def, totalCommonPower_def]
  exact Optimization.bitWMSE_rate_duality (mul_nonneg hp_c (Complex.normSq_nonneg _))
    (interfCommonPower_pos hσ h_k hp F) (normSq_common_eff hp_c) hω g_c

/-- Variational equality `ξ_{c,k}(g_{c,k}^{MSE}, ω_{c,k}^{MSE}) = 1 - R_{c,k}`. -/
theorem commonWMSE_mmse_eq {N K : ℕ} {σ2 : ℝ} (hσ : 0 < σ2) (h_k : EuclideanSpace ℂ (Fin N))
    {p : PowerAllocation K} (hp_c : 0 ≤ p.common) (hp : ∀ j, 0 ≤ p.priv j)
    (F : RISPrecoder N K) :
    commonWMSE σ2 h_k p F (mmseCommonEqualizer σ2 h_k p F) (mmseCommonWeight σ2 h_k p F) =
      1 - commonRate σ2 h_k p F := by
  rw [commonWMSE_def, mmseCommonWeight_def,
    Optimization.bitWMSE_inv_eq (commonMMSE_pos hσ h_k hp_c hp F).ne',
    commonRate_eq_neg_logb_mmse hσ h_k hp_c hp F, sub_neg_eq_add]

/-- Variational lower bound `1 - R_{p,k} ≤ ξ_{p,k}(g_p, ω_p)` for any equalizer `g_p` and
positive weight `ω_p > 0`. -/
theorem privateWMSE_ge_one_sub_rate {N K : ℕ} {σ2 : ℝ} (hσ : 0 < σ2)
    (h_k : EuclideanSpace ℂ (Fin N)) {p : PowerAllocation K} (hp : ∀ j, 0 ≤ p.priv j)
    (F : RISPrecoder N K) (k : Fin K) (g_p : ℂ) {ω_p : ℝ} (hω : 0 < ω_p) :
    1 - privateRate σ2 h_k p F k ≤ privateWMSE σ2 h_k p F k g_p ω_p := by
  rw [privateWMSE_def, privateMSE_eq_complexMSE, totalPrivatePower_eq_add (k := k),
    privateRate_def, privateSINR_def]
  exact Optimization.bitWMSE_rate_duality (mul_nonneg (hp k) (Complex.normSq_nonneg _))
    (interfPrivatePower_pos hσ h_k hp F k) (normSq_priv_eff hp) hω g_p

/-- Variational equality `ξ_{p,k}(g_{p,k}^{MSE}, ω_{p,k}^{MSE}) = 1 - R_{p,k}`. -/
theorem privateWMSE_mmse_eq {N K : ℕ} {σ2 : ℝ} (hσ : 0 < σ2) (h_k : EuclideanSpace ℂ (Fin N))
    {p : PowerAllocation K} (hp : ∀ j, 0 ≤ p.priv j) (F : RISPrecoder N K) (k : Fin K) :
    privateWMSE σ2 h_k p F k (mmsePrivateEqualizer σ2 h_k p F k) (mmsePrivateWeight σ2 h_k p F k) =
      1 - privateRate σ2 h_k p F k := by
  rw [privateWMSE_def, mmsePrivateWeight_def,
    Optimization.bitWMSE_inv_eq (privateMMSE_pos hσ h_k hp F k).ne',
    privateRate_eq_neg_logb_mmse hσ h_k hp F k, sub_neg_eq_add]

/-! ### Sample-Average WMSE and Problem (P3) -/

/-- Sample ensemble of linear MMSE equalizers `{g_{c,k}^{(m)}, g_{p,k}^{(m)}}` across `M` channel
realizations and `K` users. -/
@[ext]
structure EqualizerEnsemble (K M : ℕ) where
  /-- Common-stream equalizers `g_{c,k}^{(m)}` for sample `m` and user `k`. -/
  common : Fin M → Fin K → ℂ
  /-- Private-stream equalizers `g_{p,k}^{(m)}` for sample `m` and user `k`. -/
  priv : Fin M → Fin K → ℂ

/-- Sample ensemble of MSE weights `{ω_{c,k}^{(m)}, ω_{p,k}^{(m)}}` across `M` channel
realizations and `K` users. -/
@[ext]
structure WeightEnsemble (K M : ℕ) where
  /-- Common-stream MSE weights `ω_{c,k}^{(m)}` for sample `m` and user `k`. -/
  common : Fin M → Fin K → ℝ
  /-- Private-stream MSE weights `ω_{p,k}^{(m)}` for sample `m` and user `k`. -/
  priv : Fin M → Fin K → ℝ

/-- Strict positivity predicate `ω_{c,k}^{(m)} > 0` and `ω_{p,k}^{(m)} > 0` for all samples `m`
and users `k`. -/
def WeightEnsemble.IsPos {K M : ℕ} (Ω : WeightEnsemble K M) : Prop :=
  (∀ m k, 0 < Ω.common m k) ∧ (∀ m k, 0 < Ω.priv m k)

/-- Definitional equality for `WeightEnsemble.IsPos`. -/
theorem WeightEnsemble.isPos_def {K M : ℕ} (Ω : WeightEnsemble K M) :
    Ω.IsPos = ((∀ m k, 0 < Ω.common m k) ∧ (∀ m k, 0 < Ω.priv m k)) := rfl

/-- Logical equivalence unfolding `WeightEnsemble.IsPos`. -/
@[simp]
theorem WeightEnsemble.isPos_iff {K M : ℕ} (Ω : WeightEnsemble K M) :
    Ω.IsPos ↔ (∀ m k, 0 < Ω.common m k) ∧ (∀ m k, 0 < Ω.priv m k) := Iff.rfl

/-- Sample-average common-stream WMSE `(1 / M) ∑_{m=1}^M ξ_{c,k}^{(m)}` for user `k`. -/
def saaCommonWMSE {N K M : ℕ} (σ2 : ℝ) (h : Fin M → ChannelEnsemble N K) (p : PowerAllocation K)
    (F : RISPrecoder N K) (G : EqualizerEnsemble K M) (Ω : WeightEnsemble K M) (k : Fin K) : ℝ :=
  (∑ m : Fin M, commonWMSE σ2 (h m k) p F (G.common m k) (Ω.common m k)) / M

/-- Definitional equality for `saaCommonWMSE`. -/
theorem saaCommonWMSE_def {N K M : ℕ} (σ2 : ℝ) (h : Fin M → ChannelEnsemble N K)
    (p : PowerAllocation K) (F : RISPrecoder N K) (G : EqualizerEnsemble K M)
    (Ω : WeightEnsemble K M) (k : Fin K) : saaCommonWMSE σ2 h p F G Ω k =
      (∑ m : Fin M, commonWMSE σ2 (h m k) p F (G.common m k) (Ω.common m k)) / M := rfl

/-- Sample-average private-stream WMSE `(1 / M) ∑_{m=1}^M ξ_{p,k}^{(m)}` for user `k`. -/
def saaPrivateWMSE {N K M : ℕ} (σ2 : ℝ) (h : Fin M → ChannelEnsemble N K) (p : PowerAllocation K)
    (F : RISPrecoder N K) (G : EqualizerEnsemble K M) (Ω : WeightEnsemble K M) (k : Fin K) : ℝ :=
  (∑ m : Fin M, privateWMSE σ2 (h m k) p F k (G.priv m k) (Ω.priv m k)) / M

/-- Definitional equality for `saaPrivateWMSE`. -/
theorem saaPrivateWMSE_def {N K M : ℕ} (σ2 : ℝ) (h : Fin M → ChannelEnsemble N K)
    (p : PowerAllocation K) (F : RISPrecoder N K) (G : EqualizerEnsemble K M)
    (Ω : WeightEnsemble K M) (k : Fin K) : saaPrivateWMSE σ2 h p F G Ω k =
      (∑ m : Fin M, privateWMSE σ2 (h m k) p F k (G.priv m k) (Ω.priv m k)) / M := rfl

/-- Sample ensemble of optimal conjugate MMSE equalizers across all `M` channel realizations. -/
def mmseEqualizerEnsemble {N K M : ℕ} (σ2 : ℝ) (h : Fin M → ChannelEnsemble N K)
    (p : PowerAllocation K) (F : RISPrecoder N K) : EqualizerEnsemble K M where
  common m k := mmseCommonEqualizer σ2 (h m k) p F
  priv m k := mmsePrivateEqualizer σ2 (h m k) p F k

/-- Definitional equality for `mmseEqualizerEnsemble`. -/
theorem mmseEqualizerEnsemble_def {N K M : ℕ} (σ2 : ℝ) (h : Fin M → ChannelEnsemble N K)
    (p : PowerAllocation K) (F : RISPrecoder N K) : mmseEqualizerEnsemble σ2 h p F =
      ⟨fun m k => mmseCommonEqualizer σ2 (h m k) p F,
       fun m k => mmsePrivateEqualizer σ2 (h m k) p F k⟩ := rfl

/-- Sample ensemble of optimal MMSE weights across all `M` channel realizations. -/
def mmseWeightEnsemble {N K M : ℕ} (σ2 : ℝ) (h : Fin M → ChannelEnsemble N K)
    (p : PowerAllocation K) (F : RISPrecoder N K) : WeightEnsemble K M where
  common m k := mmseCommonWeight σ2 (h m k) p F
  priv m k := mmsePrivateWeight σ2 (h m k) p F k

/-- Definitional equality for `mmseWeightEnsemble`. -/
theorem mmseWeightEnsemble_def {N K M : ℕ} (σ2 : ℝ) (h : Fin M → ChannelEnsemble N K)
    (p : PowerAllocation K) (F : RISPrecoder N K) : mmseWeightEnsemble σ2 h p F =
      ⟨fun m k => mmseCommonWeight σ2 (h m k) p F,
       fun m k => mmsePrivateWeight σ2 (h m k) p F k⟩ := rfl

/-- Positivity of `mmseWeightEnsemble` under positive noise variance and nonnegative powers. -/
theorem mmseWeightEnsemble_isPos {N K M : ℕ} {σ2 : ℝ} (hσ : 0 < σ2)
    (h : Fin M → ChannelEnsemble N K) {p : PowerAllocation K} (hp_c : 0 ≤ p.common)
    (hp : ∀ j, 0 ≤ p.priv j) (F : RISPrecoder N K) : (mmseWeightEnsemble σ2 h p F).IsPos :=
  ⟨fun m k => mmseCommonWeight_pos hσ (h m k) hp_c hp F,
   fun m k => mmsePrivateWeight_pos hσ (h m k) hp F k⟩

private lemma one_sub_avg_eq_avg_one_sub {M : ℕ} (hM : 0 < M) (f : Fin M → ℝ) :
    1 - (∑ m : Fin M, f m) / M = (∑ m : Fin M, (1 - f m)) / M := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]
  field_simp [hMpos.ne']

/-- Sample-average common-stream WMSE lower bound `1 - \bar{R}_{c,k}^{(M)} ≤ \bar{ξ}_{c,k}^{(M)}`
for positive sample count `M > 0` and positive weights `Ω.IsPos`. -/
theorem saaCommonWMSE_ge_one_sub_avgRate {N K M : ℕ} (hM : 0 < M) {σ2 : ℝ} (hσ : 0 < σ2)
    (h : Fin M → ChannelEnsemble N K) {p : PowerAllocation K} (hp_c : 0 ≤ p.common)
    (hp : ∀ j, 0 ≤ p.priv j) (F : RISPrecoder N K) (G : EqualizerEnsemble K M)
    {Ω : WeightEnsemble K M} (hΩ : Ω.IsPos) (k : Fin K) :
    1 - (∑ m : Fin M, commonRate σ2 (h m k) p F) / M ≤ saaCommonWMSE σ2 h p F G Ω k := by
  rw [one_sub_avg_eq_avg_one_sub hM, saaCommonWMSE_def]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun m _ =>
    commonWMSE_ge_one_sub_rate hσ (h m k) hp_c hp F (G.common m k) (hΩ.1 m k))
    (Nat.cast_nonneg M)

/-- Sample-average common-stream WMSE equality at the optimal MMSE equalizer and weight
ensembles for `M > 0`. -/
theorem saaCommonWMSE_mmse_eq {N K M : ℕ} (hM : 0 < M) {σ2 : ℝ} (hσ : 0 < σ2)
    (h : Fin M → ChannelEnsemble N K) {p : PowerAllocation K} (hp_c : 0 ≤ p.common)
    (hp : ∀ j, 0 ≤ p.priv j) (F : RISPrecoder N K) (k : Fin K) :
    saaCommonWMSE σ2 h p F (mmseEqualizerEnsemble σ2 h p F) (mmseWeightEnsemble σ2 h p F) k =
      1 - (∑ m : Fin M, commonRate σ2 (h m k) p F) / M := by
  rw [one_sub_avg_eq_avg_one_sub hM, saaCommonWMSE_def]
  exact congrArg (· / (M : ℝ))
    (Finset.sum_congr rfl fun m _ => commonWMSE_mmse_eq hσ (h m k) hp_c hp F)

/-- Sample-average private-stream WMSE lower bound `1 - \bar{R}_{p,k}^{(M)} ≤ \bar{ξ}_{p,k}^{(M)}`
for positive sample count `M > 0` and positive weights `Ω.IsPos`. -/
theorem saaPrivateWMSE_ge_one_sub_avgRate {N K M : ℕ} (hM : 0 < M) {σ2 : ℝ} (hσ : 0 < σ2)
    (h : Fin M → ChannelEnsemble N K) {p : PowerAllocation K} (hp : ∀ j, 0 ≤ p.priv j)
    (F : RISPrecoder N K) (G : EqualizerEnsemble K M) {Ω : WeightEnsemble K M} (hΩ : Ω.IsPos)
    (k : Fin K) :
    1 - (∑ m : Fin M, privateRate σ2 (h m k) p F k) / M ≤ saaPrivateWMSE σ2 h p F G Ω k := by
  rw [one_sub_avg_eq_avg_one_sub hM, saaPrivateWMSE_def]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun m _ =>
    privateWMSE_ge_one_sub_rate hσ (h m k) hp F k (G.priv m k) (hΩ.2 m k))
    (Nat.cast_nonneg M)

/-- Sample-average private-stream WMSE equality at the optimal MMSE equalizer and weight
ensembles for `M > 0`. -/
theorem saaPrivateWMSE_mmse_eq {N K M : ℕ} (hM : 0 < M) {σ2 : ℝ} (hσ : 0 < σ2)
    (h : Fin M → ChannelEnsemble N K) {p : PowerAllocation K} (hp : ∀ j, 0 ≤ p.priv j)
    (F : RISPrecoder N K) (k : Fin K) :
    saaPrivateWMSE σ2 h p F (mmseEqualizerEnsemble σ2 h p F) (mmseWeightEnsemble σ2 h p F) k =
      1 - (∑ m : Fin M, privateRate σ2 (h m k) p F k) / M := by
  rw [one_sub_avg_eq_avg_one_sub hM, saaPrivateWMSE_def]
  exact congrArg (· / (M : ℝ))
    (Finset.sum_congr rfl fun m _ => privateWMSE_mmse_eq hσ (h m k) hp F k)

/-- Feasibility predicate for the SAA-WMMSE reformulated optimization problem, enforcing
common-stream decoding constraints, per-user QoS rate constraints, nonnegativity of common rates,
transmit power budget feasibility, unit-modulus RIS precoder bounds, and positive MSE weights. -/
def IsP3Feasible {N K M : ℕ} (σ2 P_t : ℝ) (R_th : Fin K → ℝ)
    (h : Fin M → ChannelEnsemble N K) (p : PowerAllocation K) (F : RISPrecoder N K)
    (c : CommonRateAllocation K) (G : EqualizerEnsemble K M) (Ω : WeightEnsemble K M) : Prop :=
  (∀ k : Fin K, saaCommonWMSE σ2 h p F G Ω k + c.total ≤ 1) ∧
    (∀ k : Fin K, saaPrivateWMSE σ2 h p F G Ω k - c.rate k ≤ 1 - R_th k) ∧
    c.IsNonneg ∧ p.IsFeasible P_t ∧ F.IsUnitModulus ∧ Ω.IsPos

/-- Definitional equality for `IsP3Feasible`. -/
theorem isP3Feasible_def {N K M : ℕ} (σ2 P_t : ℝ) (R_th : Fin K → ℝ)
    (h : Fin M → ChannelEnsemble N K) (p : PowerAllocation K) (F : RISPrecoder N K)
    (c : CommonRateAllocation K) (G : EqualizerEnsemble K M) (Ω : WeightEnsemble K M) :
    IsP3Feasible σ2 P_t R_th h p F c G Ω =
      ((∀ k : Fin K, saaCommonWMSE σ2 h p F G Ω k + c.total ≤ 1) ∧
        (∀ k : Fin K, saaPrivateWMSE σ2 h p F G Ω k - c.rate k ≤ 1 - R_th k) ∧
        c.IsNonneg ∧ p.IsFeasible P_t ∧ F.IsUnitModulus ∧ Ω.IsPos) := rfl

/-- Logical equivalence unfolding `IsP3Feasible`. -/
@[simp]
theorem isP3Feasible_iff {N K M : ℕ} (σ2 P_t : ℝ) (R_th : Fin K → ℝ)
    (h : Fin M → ChannelEnsemble N K) (p : PowerAllocation K) (F : RISPrecoder N K)
    (c : CommonRateAllocation K) (G : EqualizerEnsemble K M) (Ω : WeightEnsemble K M) :
    IsP3Feasible σ2 P_t R_th h p F c G Ω ↔
      (∀ k : Fin K, saaCommonWMSE σ2 h p F G Ω k + c.total ≤ 1) ∧
        (∀ k : Fin K, saaPrivateWMSE σ2 h p F G Ω k - c.rate k ≤ 1 - R_th k) ∧
        c.IsNonneg ∧ p.IsFeasible P_t ∧ F.IsUnitModulus ∧ Ω.IsPos := Iff.rfl

/-- Objective function `∑_{k ∈ K} u_k (\bar{ξ}_{p,k}^{(M)} - C_k)` of the SAA-WMMSE problem. -/
def p3Objective {N K M : ℕ} (σ2 : ℝ) (u : Fin K → ℝ) (h : Fin M → ChannelEnsemble N K)
    (p : PowerAllocation K) (F : RISPrecoder N K) (c : CommonRateAllocation K)
    (G : EqualizerEnsemble K M) (Ω : WeightEnsemble K M) : ℝ :=
  ∑ k : Fin K, u k * (saaPrivateWMSE σ2 h p F G Ω k - c.rate k)

/-- Definitional equality for `p3Objective`. -/
theorem p3Objective_def {N K M : ℕ} (σ2 : ℝ) (u : Fin K → ℝ) (h : Fin M → ChannelEnsemble N K)
    (p : PowerAllocation K) (F : RISPrecoder N K) (c : CommonRateAllocation K)
    (G : EqualizerEnsemble K M) (Ω : WeightEnsemble K M) : p3Objective σ2 u h p F c G Ω =
      ∑ k : Fin K, u k * (saaPrivateWMSE σ2 h p F G Ω k - c.rate k) := rfl

/-- Per-user expansion of `p3Objective` at the optimal MMSE equalizer and weight ensembles for
`M > 0`. -/
theorem p3Objective_eq_at_mmse_sum {N K M : ℕ} (hM : 0 < M) {σ2 : ℝ} (hσ : 0 < σ2)
    (u : Fin K → ℝ) (h : Fin M → ChannelEnsemble N K) {p : PowerAllocation K}
    (hp : ∀ j, 0 ≤ p.priv j) (F : RISPrecoder N K) (c : CommonRateAllocation K) :
    p3Objective σ2 u h p F c (mmseEqualizerEnsemble σ2 h p F) (mmseWeightEnsemble σ2 h p F) =
      ∑ k : Fin K, u k * (1 - (c.rate k + (∑ m : Fin M, privateRate σ2 (h m k) p F k) / M)) := by
  rw [p3Objective_def]
  exact Finset.sum_congr rfl fun k _ => by rw [saaPrivateWMSE_mmse_eq hM hσ h hp F k]; ring

/-- Evaluation of `p3Objective` at the optimal MMSE equalizer and weight ensembles for `M > 0`,
relating it directly to the sample-average weighted sum rate. -/
theorem p3Objective_eq_at_mmse {N K M : ℕ} (hM : 0 < M) {σ2 : ℝ} (hσ : 0 < σ2)
    (u : Fin K → ℝ) (h : Fin M → ChannelEnsemble N K) {p : PowerAllocation K}
    (hp : ∀ j, 0 ≤ p.priv j) (F : RISPrecoder N K) (c : CommonRateAllocation K) :
    p3Objective σ2 u h p F c (mmseEqualizerEnsemble σ2 h p F) (mmseWeightEnsemble σ2 h p F) =
      (∑ k : Fin K, u k) - (∑ m : Fin M, weightedSumRate σ2 u (h m) p F c) / M := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rw [p3Objective_eq_at_mmse_sum hM hσ u h hp F c]
  have hterm : ∀ k : Fin K,
      u k * (1 - (c.rate k + (∑ m : Fin M, privateRate σ2 (h m k) p F k) / M)) =
      u k - (∑ m : Fin M, u k * userSumRate σ2 (h m k) p F c k) / M := by
    intro k
    have hconst : (∑ _m : Fin M, u k * c.rate k) / (M : ℝ) = u k * c.rate k := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hMpos.ne']
    have hsplit : (∑ m : Fin M, u k * userSumRate σ2 (h m k) p F c k) / (M : ℝ) =
        u k * c.rate k + (∑ m : Fin M, u k * privateRate σ2 (h m k) p F k) / (M : ℝ) := by
      simp_rw [userSumRate_def, mul_add, Finset.sum_add_distrib, add_div, hconst]
    rw [hsplit, ← Finset.mul_sum]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_div]
  congr 1; congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ => (weightedSumRate_def σ2 u (h m) p F c).symm

/-- Global optimality of `(mmseEqualizerEnsemble, mmseWeightEnsemble)` in `p3Objective` over all
equalizer ensembles `G` and positive weight ensembles `Ω`. -/
theorem p3Objective_ge_at_mmse {N K M : ℕ} (hM : 0 < M) {σ2 : ℝ} (hσ : 0 < σ2)
    {u : Fin K → ℝ} (hu : ∀ k, 0 ≤ u k) (h : Fin M → ChannelEnsemble N K)
    {p : PowerAllocation K} (hp : ∀ j, 0 ≤ p.priv j) (F : RISPrecoder N K)
    (c : CommonRateAllocation K) (G : EqualizerEnsemble K M)
    {Ω : WeightEnsemble K M} (hΩ : Ω.IsPos) :
    p3Objective σ2 u h p F c (mmseEqualizerEnsemble σ2 h p F) (mmseWeightEnsemble σ2 h p F) ≤
      p3Objective σ2 u h p F c G Ω := by
  rw [p3Objective_def, p3Objective_def]
  refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hu k)
  rw [saaPrivateWMSE_mmse_eq hM hσ h hp F k]
  linarith [saaPrivateWMSE_ge_one_sub_avgRate hM hσ h hp F G hΩ k]

/-- Forward feasibility bridge: any `(p, F, c)` feasible for the SAA rate-constrained problem
lifts to a feasible solution `(p, F, c, G^{MSE}, Ω^{MSE})` of the SAA-WMMSE problem. -/
theorem p3_feasible_of_rate_feasible {N K M : ℕ} (hM : 0 < M) {σ2 P_t : ℝ} (hσ : 0 < σ2)
    (R_th : Fin K → ℝ) (h : Fin M → ChannelEnsemble N K)
    {p : PowerAllocation K} {F : RISPrecoder N K} {c : CommonRateAllocation K}
    (hc : c.IsNonneg) (hp : p.IsFeasible P_t) (hF : F.IsUnitModulus)
    (hcomm : ∀ k : Fin K, c.total ≤ (∑ m : Fin M, commonRate σ2 (h m k) p F) / M)
    (hqos : ∀ k : Fin K, R_th k ≤ c.rate k + (∑ m : Fin M, privateRate σ2 (h m k) p F k) / M) :
    IsP3Feasible σ2 P_t R_th h p F c
      (mmseEqualizerEnsemble σ2 h p F) (mmseWeightEnsemble σ2 h p F) := by
  refine ⟨fun k => ?_, fun k => ?_, hc, hp, hF, mmseWeightEnsemble_isPos hσ h hp.1 hp.2.1 F⟩
  · rw [saaCommonWMSE_mmse_eq hM hσ h hp.1 hp.2.1 F k]; linarith [hcomm k]
  · rw [saaPrivateWMSE_mmse_eq hM hσ h hp.2.1 F k]; linarith [hqos k]

/-- Converse feasibility bridge: any feasible solution `(p, F, c, G, Ω)` of the SAA-WMMSE problem
projects to a feasible solution `(p, F, c)` of the SAA rate-constrained problem. -/
theorem rate_feasible_of_p3_feasible {N K M : ℕ} (hM : 0 < M) {σ2 P_t : ℝ} (hσ : 0 < σ2)
    {R_th : Fin K → ℝ} {h : Fin M → ChannelEnsemble N K} {p : PowerAllocation K}
    {F : RISPrecoder N K} {c : CommonRateAllocation K} {G : EqualizerEnsemble K M}
    {Ω : WeightEnsemble K M} (hfeas : IsP3Feasible σ2 P_t R_th h p F c G Ω) :
    c.IsNonneg ∧ p.IsFeasible P_t ∧ F.IsUnitModulus ∧
      (∀ k : Fin K, c.total ≤ (∑ m : Fin M, commonRate σ2 (h m k) p F) / M) ∧
      (∀ k : Fin K, R_th k ≤ c.rate k + (∑ m : Fin M, privateRate σ2 (h m k) p F k) / M) := by
  rcases hfeas with ⟨h19b, h19c, hc, hp, hF, hΩ⟩
  refine ⟨hc, hp, hF, fun k => ?_, fun k => ?_⟩
  · linarith [saaCommonWMSE_ge_one_sub_avgRate hM hσ h hp.1 hp.2.1 F G hΩ k, h19b k]
  · linarith [saaPrivateWMSE_ge_one_sub_avgRate hM hσ h hp.2.1 F G hΩ k, h19c k]

end
end Papers.arxiv_2307_12307
