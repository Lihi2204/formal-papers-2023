module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Piet Groeneboom and Geurt Jongbloed, "Confidence intervals in monotone regression",
arXiv:2303.17988 (v1), https://arxiv.org/abs/2303.17988. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.CentralLimitTheorem.RandomWeightLyapunov
public import Papers.arxiv_2303_17988.AsymptoticLinearity
public import Papers.arxiv_2303_17988.ResidualVariance

import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Variance

/-!
# Asymptotic Normality of the SLSE, Studentized SLSE, and Example 1 Witness

This module formalizes Theorem 1 (`\label{th:limit_SLSE}`, `SLSE.tex` lines 210--230), the
asymptotic normality of the Studentized SLSE pivot (`SLSE.tex` eq. (19)
`\label{eq:studentquantSLSE}`, lines 427--435), and a complete joint non-vacuity witness on
Example 1 (`SLSE.tex` Example 1 `\label{example1}`, lines 303--307) for Groeneboom and Jongbloed
(`arXiv:2303.17988v1`).

## Main declarations

- `Papers.arxiv_2303_17988.tendstoInDistribution_slse`: Theorem 1,
  establishing
  $n^{2/5} (\tilde{f}_{n, h_n}(t) - f_0(t)) \xrightarrow{d} \mathcal{N}(\beta, \sigma^2)$ with
  $\beta = \frac{1}{2} c^2 f_0''(t) \int u^2 K(u)\,\mathrm{d}u$ and
  $\sigma^2 = \frac{\sigma_0^2}{c g(t)} \int K(u)^2\,\mathrm{d}u$.
- `Papers.arxiv_2303_17988.tendstoInDistribution_slse_studentized`: Studentized SLSE asymptotic
  normality (`SLSE.tex` eq. (19) `\label{eq:studentquantSLSE}`), showing that dividing by the
  oversmoothed residual standard deviation $\hat{\sigma}_{n,0}$ eliminates $\sigma_0^2$ from the
  asymptotic variance.
- `Papers.arxiv_2303_17988.exists_example1_slse_asymptotic_witness`: constructs a non-degenerate
  probability space realizing Example 1 ($f_0(x) = x^2 + x/5$, $X_i \sim \mathrm{Uniform}[0, 1]$,
  $\varepsilon_i \sim \mathcal{N}(0, 0.01)$, triweight kernel $K$, $t = 1/2$, $h_n = 0.5 n^{-1/5}$,
  $h_{0,n} = 0.7 n^{-1/9}$) and verifies all hypotheses and conclusions of Theorem 1, Lemma 1,
  and residual variance consistency simultaneously.

## Source correspondence

From `SLSE.tex` (`arXiv:2303.17988v1`):

- Section `\ref{section:smoot_est}`, Theorem `\ref{th:limit_SLSE}` (lines 210--230) and Appendix
  `\ref{section:appendix}` (lines 670--751): `tendstoInDistribution_slse`.
- Section `\ref{section:smoot_boot}`, eq. (19) (`\label{eq:studentquantSLSE}`, lines 427--435):
  `tendstoInDistribution_slse_studentized`.
- Section `\ref{section:smoot_boot}`, Example `\ref{example1}` (lines 303--307) and Remark 1
  (lines 233--235): `exists_example1_slse_asymptotic_witness`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2303_17988

open ProbabilityTheory

/-! ### Auxiliary Measurability, Gaussian Shift, and Variance Concentration Lemmas -/

section Helpers

private lemma tendsto_measureReal_of_ae_notMem {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E : ℕ → Set Ω}
    (hE_meas : ∀ n, NullMeasurableSet (E n) P)
    (hae : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ω ∉ E n) :
    Tendsto (fun n : ℕ ↦ P.real (E n)) atTop (𝓝 0) := by
  let B : ℕ → Set Ω := fun k ↦ toMeasurable P (⋃ m ≥ k, E m)
  let A : ℕ → Set Ω := fun n ↦ ⋂ k ≤ n, B k
  have hB_meas : ∀ k, MeasurableSet (B k) := fun _ ↦ measurableSet_toMeasurable P _
  have hA_meas : ∀ n, MeasurableSet (A n) := fun n ↦
    MeasurableSet.biInter (Set.to_countable _) fun k _ ↦ hB_meas k
  have hA_anti : Antitone A := fun a b hab ω hω ↦
    Set.mem_iInter₂.mpr fun k hk ↦ Set.mem_iInter₂.mp hω k (le_trans hk hab)
  have hE_sub_A : ∀ n, E n ⊆ A n := fun n ω hω ↦
    Set.mem_iInter₂.mpr fun k hk ↦
      subset_toMeasurable P _ (Set.mem_iUnion₂.mpr ⟨n, hk, hω⟩)
  have hlim := tendsto_measure_iInter_atTop (fun n ↦ (hA_meas n).nullMeasurableSet) hA_anti
    ⟨0, measure_ne_top P (A 0)⟩
  have hinter_zero : P (⋂ n, A n) = 0 := by
    have hsub : (⋂ n, A n) ⊆
        (⋂ k, ⋃ m ≥ k, E m) ∪ (⋃ k, B k \ ⋃ m ≥ k, E m) := by
      intro ω hω
      by_cases h_in : ω ∈ ⋂ k, ⋃ m ≥ k, E m
      · exact Or.inl h_in
      · refine Or.inr ?_
        simp only [Set.mem_iInter, not_forall] at h_in
        obtain ⟨k, hk⟩ := h_in
        refine Set.mem_iUnion.mpr ⟨k, ?_, hk⟩
        have hAk : ω ∈ A k := Set.mem_iInter.mp hω k
        exact Set.mem_iInter₂.mp hAk k le_rfl
    have hnull1 : P (⋂ k, ⋃ m ≥ k, E m) = 0 := by
      rw [ae_iff] at hae
      refine measure_mono_null (fun ω hω ↦ ?_) hae
      intro hev
      rw [eventually_atTop] at hev
      obtain ⟨k, hk⟩ := hev
      simp only [Set.mem_iInter, Set.mem_iUnion, exists_prop] at hω
      obtain ⟨m, hkm, hm⟩ := hω k
      exact hk m hkm hm
    have hnull2 : P (⋃ k, B k \ ⋃ m ≥ k, E m) = 0 := by
      refine measure_iUnion_null fun k ↦ ?_
      let S : Set Ω := ⋃ m ≥ k, E m
      have hS_null : NullMeasurableSet S P :=
        NullMeasurableSet.iUnion fun m ↦ NullMeasurableSet.iUnion fun _ ↦ hE_meas m
      rw [measure_sdiff (subset_toMeasurable P S) hS_null (measure_ne_top P S),
        measure_toMeasurable, tsub_self]
    exact measure_mono_null hsub (measure_union_null hnull1 hnull2)
  rw [hinter_zero] at hlim
  have hA_real : Tendsto (fun n : ℕ ↦ P.real (A n)) atTop (𝓝 0) :=
    (tendsto_measure_zero_iff_tendsto_measureReal_zero (P := fun _ : ℕ ↦ P)).mp hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hA_real ?_ ?_
  · filter_upwards with _; exact measureReal_nonneg
  · filter_upwards with n; exact measureReal_mono (hE_sub_A n) (measure_ne_top P _)

private lemma tendstoInDistribution_congr_eventually {ι Ω' Ω'' : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {l : Filter ι} {X Y : ∀ i, Ω i → ℝ} {Z : Ω' → ℝ} {W : Ω'' → ℝ}
    (hX : TendstoInDistribution X l Z P P')
    (hY_meas : ∀ i, AEMeasurable (Y i) (P i))
    (hXY : ∀ᶠ i in l, X i =ᵐ[P i] Y i)
    (hW_meas : AEMeasurable W P'')
    (hZW : P''.map W = P'.map Z) :
    TendstoInDistribution Y l W P P'' where
  forall_aemeasurable := hY_meas
  aemeasurable_limit := hW_meas
  tendsto := by
    have hmap_ev : (fun i ↦ (⟨(P i).map (X i), inferInstance⟩ : ProbabilityMeasure ℝ)) =ᶠ[l]
        fun i ↦ ⟨(P i).map (Y i), inferInstance⟩ :=
      hXY.mono fun i hi ↦ by simp [Measure.map_congr hi]
    have hlim_eq : (⟨P'.map Z, inferInstance⟩ : ProbabilityMeasure ℝ) =
        ⟨P''.map W, inferInstance⟩ := Subtype.ext hZW.symm
    exact hlim_eq ▸ hX.tendsto.congr' hmap_ev

private lemma hasLaw_id_self {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    HasLaw id μ μ :=
  ⟨aemeasurable_id, Measure.map_id⟩

private lemma hasLaw_id_gaussianReal_add_const (β : ℝ) (v : ℝ≥0) :
    HasLaw (fun x : ℝ ↦ x + β) (gaussianReal β v) (gaussianReal 0 v) := by
  simpa using gaussianReal_add_const (hasLaw_id_self (gaussianReal 0 v)) β

private lemma hasLaw_id_gaussianReal_div_const (β : ℝ) (v : ℝ≥0) (s : ℝ) :
    HasLaw (fun x : ℝ ↦ x / s) (gaussianReal (β / s) (v / ⟨s ^ 2, sq_nonneg s⟩))
      (gaussianReal β v) :=
  gaussianReal_div_const (hasLaw_id_self (gaussianReal β v)) s

private lemma integrable_pow_four_of_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {c : ℝ≥0}
    (hX : HasSubgaussianMGF X c P) :
    Integrable (fun ω ↦ X ω ^ 4) P ∧ ∫ ω, X ω ^ 4 ∂P ≤ 48 * Real.exp ((c : ℝ) / 2) := by
  have hpt : ∀ ω : Ω, ‖X ω ^ 4‖ ≤ 24 * (Real.exp (1 * X ω) + Real.exp ((-1) * X ω)) := fun ω ↦ by
    rw [Real.norm_of_nonneg (by positivity)]
    have hsum := Real.sum_le_exp_of_nonneg (abs_nonneg (X ω)) 5
    have hmem : 4 ∈ Finset.range 5 := Finset.mem_range.mpr (by omega)
    have hterm : |X ω| ^ 4 / (Nat.factorial 4 : ℝ) ≤ Real.exp |X ω| :=
      (Finset.single_le_sum (f := fun i ↦ |X ω| ^ i / (Nat.factorial i : ℝ))
        (fun i _ ↦ by positivity) hmem).trans hsum
    have hpow4 : |X ω| ^ 4 = X ω ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs, ← pow_mul]
    have hfact : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [hpow4, hfact] at hterm
    have hexp_abs : Real.exp |X ω| ≤ Real.exp (1 * X ω) + Real.exp ((-1) * X ω) := by
      rcases le_total 0 (X ω) with h0 | h0
      · rw [abs_of_nonneg h0, one_mul]
        linarith [Real.exp_pos ((-1) * X ω)]
      · rw [abs_of_nonpos h0, show -X ω = (-1) * X ω by ring]
        linarith [Real.exp_pos (1 * X ω)]
    linarith
  have hdom : Integrable (fun ω ↦ 24 * (Real.exp (1 * X ω) + Real.exp ((-1) * X ω))) P :=
    ((hX.integrable_exp_mul 1).add (hX.integrable_exp_mul (-1))).const_mul 24
  have hint : Integrable (fun ω ↦ X ω ^ 4) P :=
    Integrable.mono' hdom (hX.aemeasurable.pow_const 4).aestronglyMeasurable
      (Eventually.of_forall hpt)
  have hmgf1 : ∫ ω, Real.exp (1 * X ω) ∂P ≤ Real.exp ((c : ℝ) / 2) := by
    simpa [mgf] using hX.mgf_le 1
  have hmgf2 : ∫ ω, Real.exp ((-1) * X ω) ∂P ≤ Real.exp ((c : ℝ) / 2) := by
    simpa [mgf] using hX.mgf_le (-1)
  have hint_le : ∫ ω, X ω ^ 4 ∂P ≤
      ∫ ω, 24 * (Real.exp (1 * X ω) + Real.exp ((-1) * X ω)) ∂P :=
    integral_mono hint hdom fun ω ↦ by
      simpa [Real.norm_of_nonneg (by positivity : 0 ≤ X ω ^ 4)] using hpt ω
  rw [integral_const_mul, integral_add (hX.integrable_exp_mul 1) (hX.integrable_exp_mul (-1))]
    at hint_le
  exact ⟨hint, by linarith⟩

private def f₀Ext (f₀ : ℝ → ℝ) (u : ℝ) : ℝ :=
  if u < 0 then f₀ 0 else if u ≤ 1 then f₀ u else f₀ 1

private lemma measurable_f₀Ext {f₀ : ℝ → ℝ} (hf₀_mono : MonotoneOn f₀ (Set.Icc (0 : ℝ) 1)) :
    Measurable (f₀Ext f₀) := by
  have hmono : Monotone (f₀Ext f₀) := by
    intro u v huv
    dsimp only [f₀Ext]
    split_ifs <;> first | exact le_rfl | linarith |
      exact hf₀_mono (by constructor <;> linarith) (by constructor <;> linarith) (by linarith)
  exact hmono.measurable

private lemma aemeasurable_comp_sample_of_ae_mem_Icc {Ω α : Type*} [MeasurableSpace Ω]
    {P : Measure Ω}
    {f₀ : ℝ → ℝ} {X ε : ℕ → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hε_meas : ∀ i, Measurable (ε i))
    (hf₀_mono : MonotoneOn f₀ (Set.Icc (0 : ℝ) 1))
    (hae_Icc : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1)
    {n : ℕ} {g : (Fin n → ℝ) × (Fin n → ℝ) → α} [MeasurableSpace α] (hg : Measurable g) :
    AEMeasurable (fun ω ↦ g (fun j : Fin n ↦ X j.val ω,
      fun j : Fin n ↦ f₀ (X j.val ω) + ε j.val ω)) P := by
  have hae_all : ∀ᵐ ω ∂P, ∀ i : ℕ, X i ω ∈ Set.Icc (0 : ℝ) 1 := ae_all_iff.mpr hae_Icc
  have hX_pi : Measurable (fun ω (j : Fin n) ↦ X j.val ω) :=
    Measurable.of_eval fun j ↦ hX_meas j.val
  have hY_pi : Measurable (fun ω (j : Fin n) ↦ f₀Ext f₀ (X j.val ω) + ε j.val ω) :=
    Measurable.of_eval fun j ↦
      ((measurable_f₀Ext hf₀_mono).comp (hX_meas j.val)).add (hε_meas j.val)
  refine (hg.comp (hX_pi.prodMk hY_pi)).aemeasurable.congr ?_
  filter_upwards [hae_all] with ω hω
  exact congrArg (fun y ↦ g (fun j : Fin n ↦ X j.val ω, y))
    (funext fun j ↦ by
      have hj := hω j.val
      simp [f₀Ext, ite_eq_right (not_lt.mpr hj.1), ite_eq_left hj.2])

private lemma aemeasurable_slse_eval {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω}
    {K f₀ : ℝ → ℝ} (hK : IsSmoothSymmKernel K)
    {X ε : ℕ → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hε_meas : ∀ i, Measurable (ε i))
    (hf₀_mono : MonotoneOn f₀ (Set.Icc (0 : ℝ) 1))
    (hae_Icc : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1)
    {h : ℝ} (hh : 0 < h) (h₀ t : ℝ) (n : ℕ) :
    AEMeasurable (fun ω ↦ slse K h h₀ (fun j : Fin n ↦ X j.val ω)
      (fun j : Fin n ↦ f₀ (X j.val ω) + ε j.val ω) t) P :=
  aemeasurable_comp_sample_of_ae_mem_Icc hX_meas hε_meas hf₀_mono hae_Icc
    (measurable_slse_eval hK hh h₀ t)

private lemma aemeasurable_slseResidualVar_eval {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω}
    {K f₀ : ℝ → ℝ} (hK : IsSmoothSymmKernel K)
    {X ε : ℕ → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hε_meas : ∀ i, Measurable (ε i))
    (hf₀_mono : MonotoneOn f₀ (Set.Icc (0 : ℝ) 1))
    (hae_Icc : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1)
    {h₀ : ℝ} (hh₀ : 0 < h₀) (n : ℕ) :
    AEMeasurable (fun ω ↦ slseResidualVar K h₀ (fun j : Fin n ↦ X j.val ω)
      (fun j : Fin n ↦ f₀ (X j.val ω) + ε j.val ω)) P :=
  aemeasurable_comp_sample_of_ae_mem_Icc hX_meas hε_meas hf₀_mono hae_Icc
    (measurable_slseResidualVar hK hh₀)

private lemma measurable_indicator_of_continuousOn {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) :
    Measurable ((Set.Icc (0 : ℝ) 1).indicator g) := by
  have hsub : Measurable ((Set.Icc (0 : ℝ) 1).domRestrict g) :=
    (continuousOn_iff_continuous_domRestrict.mp hg).measurable
  have heq : (Set.Icc (0 : ℝ) 1).indicator g =
      fun u ↦ if hu : u ∈ Set.Icc (0 : ℝ) 1 then
        (Set.Icc (0 : ℝ) 1).domRestrict g ⟨u, hu⟩ else 0 := by
    ext u; by_cases hu : u ∈ Set.Icc (0 : ℝ) 1 <;> simp [hu]
  rw [heq]
  exact Measurable.dite hsub measurable_const measurableSet_Icc

private lemma tendsto_prob_inv_mul_sum_psi_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {K g : ℝ → ℝ} (hK : IsSmoothSymmKernel K)
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P)
    (hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hg_pos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < g u)
    (hX_map : ∀ i, P.map (X i) =
      volume.withDensity (fun u ↦ ENNReal.ofReal (Set.indicator (Set.Icc (0 : ℝ) 1) g u)))
    {t c : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hc : 0 < c)
    {h : ℕ → ℝ}
    (hh_asymp : Tendsto (fun n : ℕ ↦ h n / (c * (n : ℝ) ^ (-(1 / 5 : ℝ)))) atTop (𝓝 1)) :
    ∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ ↦ P {ω | δ <
      |h n * ((n : ℝ)⁻¹ * ∑ j : Fin n,
          (scaledKernel K (h n) (t - X j.val ω) / g (X j.val ω)) ^ 2) -
        (g t)⁻¹ * ∫ u, K u ^ 2|}) atTop (𝓝 0) := by
  obtain ⟨g_min, g_max, hg_min, hg_max, hg_bounds, _, _, hae_Icc⟩ :=
    density_bounds_Icc hX_meas hg_cont hg_pos hX_map
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound
  have hM₀_nn : 0 ≤ M₀ := le_trans (abs_nonneg (K 0)) (hM₀ 0)
  have hh_pos : ∀ᶠ n in atTop, 0 < h n := by
    filter_upwards [hh_asymp.eventually (Ioi_mem_nhds zero_lt_one),
      eventually_gt_atTop 0] with n hn hn0
    have hden : 0 < c * (n : ℝ) ^ (-(1 / 5 : ℝ)) := by
      have : (0 : ℝ) < n := Nat.cast_pos.mpr hn0; positivity
    exact (div_pos_iff_of_pos_right hden).mp hn
  have hh_lb : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) * c * (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤ h n := by
    filter_upwards [hh_asymp.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      eventually_gt_atTop 0] with n hn hn0
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
    have hden : 0 < c * (n : ℝ) ^ (-(1 / 5 : ℝ)) := by positivity
    rw [lt_div_iff₀ hden] at hn; linarith
  have hh_ub : ∀ᶠ n : ℕ in atTop, h n ≤ 2 * c * (n : ℝ) ^ (-(1 / 5 : ℝ)) := by
    filter_upwards [hh_asymp.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)),
      eventually_gt_atTop 0] with n hn hn0
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
    have hden : 0 < c * (n : ℝ) ^ (-(1 / 5 : ℝ)) := by positivity
    rw [div_lt_iff₀ hden] at hn; linarith
  have hh_zero : Tendsto h atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦ 2 * c * (n : ℝ) ^ (-(1 / 5 : ℝ))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp
        tendsto_natCast_atTop_atTop).const_mul (2 * c)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (hh_pos.mono fun _ h ↦ h.le) hh_ub
  let gExt : ℝ → ℝ := fun u ↦ max g_min ((Set.Icc (0 : ℝ) 1).indicator g u)
  have hgExt_meas : Measurable gExt :=
    measurable_const.max (measurable_indicator_of_continuousOn hg_cont)
  have hgExt_eq : ∀ u ∈ Set.Icc (0 : ℝ) 1, gExt u = g u := fun u hu ↦ by
    simp only [gExt, Set.indicator_of_mem hu, max_eq_right (hg_bounds u hu).1]
  have hgExt_ge : ∀ u : ℝ, g_min ≤ gExt u := fun _ ↦ le_max_left _ _
  let L : ℝ := (g t)⁻¹ * ∫ u, K u ^ 2
  have hmean_lim := tendsto_mul_integral_scaledKernel_sq_div_density hK ht hg_cont hg_pos hh_pos
    hh_zero
  intro δ hδ
  rw [tendsto_measure_zero_iff_tendsto_measureReal_zero]
  have hmean_ev : ∀ᶠ n : ℕ in atTop,
      |h n * (∫ x in Set.Icc (0 : ℝ) 1, (scaledKernel K (h n) (t - x) / g x) ^ 2 * g x) - L| <
        δ / 2 :=
    (Metric.tendsto_nhds.mp hmean_lim (δ / 2) (half_pos hδ)).mono fun _ hn ↦ by
      simpa [Real.dist_eq] using hn
  have hvar_zero : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (M₀ ^ 4 / (h n ^ 2 * g_min ^ 4)))
      atTop (𝓝 0) := by
    let C_v : ℝ := M₀ ^ 4 / (((1 / 2 : ℝ) * c) ^ 2 * g_min ^ 4)
    have hlim : Tendsto (fun n : ℕ ↦ C_v * (n : ℝ) ^ (-(3 / 5 : ℝ))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 5)).comp
        tendsto_natCast_atTop_atTop).const_mul C_v
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [hh_pos] with n hn; positivity
    · filter_upwards [hh_pos, hh_lb, eventually_gt_atTop 0] with n hn hlb hn0
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
      have hsq_ge : ((1 / 2 : ℝ) * c) ^ 2 * ((n : ℝ) ^ (-(1 / 5 : ℝ))) ^ 2 ≤ h n ^ 2 := by
        have h1 : ((1 / 2 : ℝ) * c * (n : ℝ) ^ (-(1 / 5 : ℝ))) ^ 2 ≤ h n ^ 2 := by
          nlinarith [show 0 ≤ (1 / 2 : ℝ) * c * (n : ℝ) ^ (-(1 / 5 : ℝ)) by positivity]
        linarith [show ((1 / 2 : ℝ) * c * (n : ℝ) ^ (-(1 / 5 : ℝ))) ^ 2 =
          ((1 / 2 : ℝ) * c) ^ 2 * ((n : ℝ) ^ (-(1 / 5 : ℝ))) ^ 2 by ring]
      have hpow_eq : (n : ℝ)⁻¹ * (((n : ℝ) ^ (-(1 / 5 : ℝ))) ^ 2)⁻¹ =
          (n : ℝ) ^ (-(3 / 5 : ℝ)) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le,
          ← Real.rpow_neg hn_pos.le, ← Real.rpow_neg_one, ← Real.rpow_add hn_pos]
        norm_num
      calc (n : ℝ)⁻¹ * (M₀ ^ 4 / (h n ^ 2 * g_min ^ 4))
          ≤ (n : ℝ)⁻¹ * (M₀ ^ 4 /
              ((((1 / 2 : ℝ) * c) ^ 2 * ((n : ℝ) ^ (-(1 / 5 : ℝ))) ^ 2) * g_min ^ 4)) := by
            gcongr
        _ = C_v * ((n : ℝ)⁻¹ * (((n : ℝ) ^ (-(1 / 5 : ℝ))) ^ 2)⁻¹) := by
            dsimp only [C_v]; ring
        _ = C_v * (n : ℝ) ^ (-(3 / 5 : ℝ)) := by rw [hpow_eq]
  have hbound : ∀ᶠ n : ℕ in atTop,
      P.real {ω | δ <
        |h n * ((n : ℝ)⁻¹ * ∑ j : Fin n,
            (scaledKernel K (h n) (t - X j.val ω) / g (X j.val ω)) ^ 2) - L|} ≤
      ((n : ℝ)⁻¹ * (M₀ ^ 4 / (h n ^ 2 * g_min ^ 4))) / (δ / 2) ^ 2 := by
    filter_upwards [eventually_gt_atTop 0, hh_pos, hmean_ev] with n hn0 hn hn_mean
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
    let Y : Fin n → Ω → ℝ := fun j ω ↦
      h n * (scaledKernel K (h n) (t - X j.val ω) / gExt (X j.val ω)) ^ 2
    have hY_meas : ∀ j : Fin n, Measurable (Y j) := fun j ↦ by
      dsimp only [Y]
      exact measurable_const.mul
        ((((measurable_scaledKernel hK.continuous.measurable (h n)).comp
          (measurable_const.sub (hX_meas j.val))).div
          (hgExt_meas.comp (hX_meas j.val))).pow_const 2)
    have hY_bd : ∀ (j : Fin n) (ω : Ω), |Y j ω| ≤ M₀ ^ 2 / (h n * g_min ^ 2) := fun j ω ↦ by
      dsimp only [Y]
      rw [abs_mul, abs_of_pos hn, abs_pow, abs_div]
      have hK_bd : |scaledKernel K (h n) (t - X j.val ω)| ≤ M₀ / h n := by
        rw [scaledKernel_apply, abs_mul, abs_inv, abs_of_pos hn, div_eq_mul_inv]
        exact (mul_le_mul_of_nonneg_left (hM₀ _) (inv_nonneg.mpr hn.le)).trans_eq (by ring)
      have hdiv_bd : |scaledKernel K (h n) (t - X j.val ω)| / |gExt (X j.val ω)| ≤
          (M₀ / h n) / g_min :=
        div_le_div₀ (by positivity) hK_bd hg_min
          ((le_abs_self _).trans' (hgExt_ge (X j.val ω)))
      calc h n * (|scaledKernel K (h n) (t - X j.val ω)| / |gExt (X j.val ω)|) ^ 2
          ≤ h n * ((M₀ / h n) / g_min) ^ 2 := by gcongr
        _ = M₀ ^ 2 / (h n * g_min ^ 2) := by field_simp [hn.ne', hg_min.ne']
    have hY_lp : ∀ j : Fin n, MemLp (Y j) 2 P := fun j ↦
      MemLp.of_bound (hY_meas j).aestronglyMeasurable (M₀ ^ 2 / (h n * g_min ^ 2))
        (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hY_bd j ω)
    have hY_indep : Pairwise fun i j : Fin n ↦ Y i ⟂ᵢ[P] Y j := fun i j hij ↦ by
      have hφ : Measurable (fun u : ℝ ↦ h n * (scaledKernel K (h n) (t - u) / gExt u) ^ 2) :=
        measurable_const.mul (((measurable_scaledKernel hK.continuous.measurable (h n)).comp
          (measurable_const.sub measurable_id)).div hgExt_meas |>.pow_const 2)
      exact (hX_indep.indepFun (Fin.val_injective.ne hij)).comp hφ hφ
    have hY_mean : ∀ j : Fin n, ∫ ω, Y j ω ∂P =
        h n * ∫ x in Set.Icc (0 : ℝ) 1, (scaledKernel K (h n) (t - x) / g x) ^ 2 * g x := by
      intro j
      let φ : ℝ → ℝ := fun u ↦ h n * (scaledKernel K (h n) (t - u) / gExt u) ^ 2
      have hφ_meas : Measurable φ :=
        measurable_const.mul (((measurable_scaledKernel hK.continuous.measurable (h n)).comp
          (measurable_const.sub measurable_id)).div hgExt_meas |>.pow_const 2)
      have hφ_bd : ∀ u : ℝ, |φ u| ≤ M₀ ^ 2 / (h n * g_min ^ 2) := fun u ↦ by
        dsimp only [φ]
        rw [abs_mul, abs_of_pos hn, abs_pow, abs_div]
        have hK_bd : |scaledKernel K (h n) (t - u)| ≤ M₀ / h n := by
          rw [scaledKernel_apply, abs_mul, abs_inv, abs_of_pos hn, div_eq_mul_inv]
          exact (mul_le_mul_of_nonneg_left (hM₀ _) (inv_nonneg.mpr hn.le)).trans_eq (by ring)
        have hdiv_bd : |scaledKernel K (h n) (t - u)| / |gExt u| ≤ (M₀ / h n) / g_min :=
          div_le_div₀ (by positivity) hK_bd hg_min ((le_abs_self _).trans' (hgExt_ge u))
        calc h n * (|scaledKernel K (h n) (t - u)| / |gExt u|) ^ 2
            ≤ h n * ((M₀ / h n) / g_min) ^ 2 := by gcongr
          _ = M₀ ^ 2 / (h n * g_min ^ 2) := by field_simp [hn.ne', hg_min.ne']
      have hφ_int : Integrable φ (P.map (X j.val)) :=
        Integrable.of_bound hφ_meas.aestronglyMeasurable (M₀ ^ 2 / (h n * g_min ^ 2))
          (ae_of_all _ fun u ↦ by simpa [Real.norm_eq_abs] using hφ_bd u)
      have hdens_meas :
          Measurable (fun u ↦ ENNReal.ofReal (Set.indicator (Set.Icc (0 : ℝ) 1) g u)) :=
        ENNReal.measurable_ofReal.comp (measurable_indicator_of_continuousOn hg_cont)
      change ∫ ω, φ (X j.val ω) ∂P = _
      rw [← integral_map (hX_meas j.val).aemeasurable hφ_int.aestronglyMeasurable, hX_map j.val,
        integral_withDensity_eq_integral_toReal_smul hdens_meas
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      have hrew : (fun u ↦ (ENNReal.ofReal (Set.indicator (Set.Icc (0 : ℝ) 1) g u)).toReal • φ u) =
          (Set.Icc (0 : ℝ) 1).indicator
            (fun u ↦ h n * ((scaledKernel K (h n) (t - u) / g u) ^ 2 * g u)) := by
        ext u
        by_cases hu : u ∈ Set.Icc (0 : ℝ) 1
        · simp only [Set.indicator_of_mem hu, ENNReal.toReal_ofReal (hg_pos u hu).le, smul_eq_mul,
            φ, hgExt_eq u hu]
          ring
        · simp [hu]
      rw [hrew, integral_indicator measurableSet_Icc, integral_const_mul]
    have hY_var : ∀ j : Fin n, Var[Y j; P] ≤ M₀ ^ 4 / (h n ^ 2 * g_min ^ 4) := fun j ↦ by
      have hvs := variance_eq_sub (hY_lp j)
      simp only [Pi.pow_apply] at hvs
      have hsq_le : ∫ ω, Y j ω ^ 2 ∂P ≤ M₀ ^ 4 / (h n ^ 2 * g_min ^ 4) := by
        calc ∫ ω, Y j ω ^ 2 ∂P
            ≤ ∫ _ω : Ω, M₀ ^ 4 / (h n ^ 2 * g_min ^ 4) ∂P :=
              integral_mono ((hY_lp j).integrable_sq) (integrable_const _) fun ω ↦ by
                calc Y j ω ^ 2 = |Y j ω| ^ 2 := (sq_abs _).symm
                  _ ≤ (M₀ ^ 2 / (h n * g_min ^ 2)) ^ 2 :=
                      pow_le_pow_left₀ (abs_nonneg _) (hY_bd j ω) 2
                  _ = M₀ ^ 4 / (h n ^ 2 * g_min ^ 4) := by ring
          _ = M₀ ^ 4 / (h n ^ 2 * g_min ^ 4) := by simp [Measure.real]
      linarith [sq_nonneg (∫ ω, Y j ω ∂P)]
    let Z : Ω → ℝ := fun ω ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, Y j ω
    have hZ_lp : MemLp Z 2 P := by
      have hsum_lp : MemLp (fun ω ↦ ∑ j : Fin n, Y j ω) 2 P := by
        have haux : ∀ s : Finset (Fin n), MemLp (fun ω ↦ ∑ j ∈ s, Y j ω) 2 P := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp [memLp_const (0 : ℝ)]
          | @insert a s ha ih =>
            simp_rw [Finset.sum_insert ha]
            exact (hY_lp a).add ih
        exact haux Finset.univ
      exact hsum_lp.const_mul (n : ℝ)⁻¹
    have hZ_mean : ∫ ω, Z ω ∂P =
        h n * ∫ x in Set.Icc (0 : ℝ) 1, (scaledKernel K (h n) (t - x) / g x) ^ 2 * g x := by
      dsimp only [Z]
      rw [integral_const_mul,
        integral_finsetSum Finset.univ fun j _ ↦ (hY_lp j).integrable one_le_two]
      simp_rw [hY_mean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn_pos.ne']
    have hZ_var : Var[Z; P] ≤ (n : ℝ)⁻¹ * (M₀ ^ 4 / (h n ^ 2 * g_min ^ 4)) := by
      dsimp only [Z]
      have hfn_eq : (∑ j : Fin n, Y j) = fun ω ↦ ∑ j : Fin n, Y j ω :=
        funext fun ω ↦ Finset.sum_apply ω Finset.univ Y
      rw [variance_const_mul, ← hfn_eq,
        IndepFun.variance_sum (s := Finset.univ) (fun j _ ↦ hY_lp j)
          (fun i _ j _ hij ↦ hY_indep hij)]
      calc ((n : ℝ)⁻¹) ^ 2 * ∑ j : Fin n, Var[Y j; P]
          ≤ ((n : ℝ)⁻¹) ^ 2 * ∑ _j : Fin n, (M₀ ^ 4 / (h n ^ 2 * g_min ^ 4)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hY_var j) (sq_nonneg _)
        _ = (n : ℝ)⁻¹ * (M₀ ^ 4 / (h n ^ 2 * g_min ^ 4)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hn_pos.ne']
    have hae_Icc_n : ∀ᵐ ω ∂P, ∀ j : Fin n, X j.val ω ∈ Set.Icc (0 : ℝ) 1 :=
      ae_all_iff.mpr fun j ↦ hae_Icc j.val
    have hae_Z : ∀ᵐ ω ∂P, Z ω =
        h n * ((n : ℝ)⁻¹ * ∑ j : Fin n,
          (scaledKernel K (h n) (t - X j.val ω) / g (X j.val ω)) ^ 2) := by
      filter_upwards [hae_Icc_n] with ω hω
      dsimp only [Z, Y]
      rw [← Finset.mul_sum, mul_left_comm]
      congr 2
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hgExt_eq _ (hω j)]
    have hsub_ae : {ω | δ < |h n * ((n : ℝ)⁻¹ * ∑ j : Fin n,
          (scaledKernel K (h n) (t - X j.val ω) / g (X j.val ω)) ^ 2) - L|} ≤ᵐ[P]
        {ω | δ / 2 < |Z ω - ∫ ω', Z ω' ∂P|} := by
      filter_upwards [hae_Z] with ω hω hgt
      change δ < _ at hgt
      rw [← hω] at hgt
      have htri : |Z ω - L| ≤ |Z ω - ∫ ω', Z ω' ∂P| + |(∫ ω', Z ω' ∂P) - L| := by
        rw [show Z ω - L = (Z ω - ∫ ω', Z ω' ∂P) + ((∫ ω', Z ω' ∂P) - L) by ring]
        exact abs_add_le _ _
      rw [hZ_mean] at htri ⊢
      linarith
    have hcheb : P.real {ω | δ / 2 < |Z ω - ∫ ω', Z ω' ∂P|} ≤ Var[Z; P] / (δ / 2) ^ 2 := by
      have hm_lp : MemLp (fun ω ↦ Z ω - ∫ ω', Z ω' ∂P) 2 P := hZ_lp.sub (memLp_const _)
      have hS : NullMeasurableSet {ω | δ / 2 < |Z ω - ∫ ω', Z ω' ∂P|} P :=
        nullMeasurableSet_lt aemeasurable_const
          (continuous_abs.measurable.comp_aemeasurable hm_lp.aemeasurable)
      have h1 : (δ / 2) ^ 2 * P.real {ω | δ / 2 < |Z ω - ∫ ω', Z ω' ∂P|} ≤
          ∫ ω in {ω | δ / 2 < |Z ω - ∫ ω', Z ω' ∂P|}, (Z ω - ∫ ω', Z ω' ∂P) ^ 2 ∂P := by
        calc (δ / 2) ^ 2 * P.real {ω | δ / 2 < |Z ω - ∫ ω', Z ω' ∂P|}
            = ∫ _ω in {ω | δ / 2 < |Z ω - ∫ ω', Z ω' ∂P|}, (δ / 2) ^ 2 ∂P := by
                rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ ∫ ω in {ω | δ / 2 < |Z ω - ∫ ω', Z ω' ∂P|}, (Z ω - ∫ ω', Z ω' ∂P) ^ 2 ∂P :=
                setIntegral_mono_on₀ integrableOn_const hm_lp.integrable_sq.integrableOn hS
                  fun ω hω ↦ by
                    have hω' : δ / 2 < |Z ω - ∫ ω', Z ω' ∂P| := hω
                    have hsq : (δ / 2) ^ 2 ≤ |Z ω - ∫ ω', Z ω' ∂P| ^ 2 :=
                      pow_le_pow_left₀ (half_pos hδ).le hω'.le 2
                    rwa [sq_abs] at hsq
      have h2 : ∫ ω in {ω | δ / 2 < |Z ω - ∫ ω', Z ω' ∂P|}, (Z ω - ∫ ω', Z ω' ∂P) ^ 2 ∂P ≤
          Var[Z; P] :=
        (setIntegral_le_integral hm_lp.integrable_sq (ae_of_all _ fun _ ↦ sq_nonneg _)).trans
          (variance_eq_integral hZ_lp.aemeasurable).symm.le
      rw [le_div_iff₀ (sq_pos_of_pos (half_pos hδ)), mul_comm]
      linarith
    have hm_le : P {ω | δ < |h n * ((n : ℝ)⁻¹ * ∑ j : Fin n,
          (scaledKernel K (h n) (t - X j.val ω) / g (X j.val ω)) ^ 2) - L|} ≤
        P {ω | δ / 2 < |Z ω - ∫ ω', Z ω' ∂P|} := measure_mono_ae hsub_ae
    exact ((ENNReal.toReal_mono (measure_ne_top P _) hm_le).trans hcheb).trans
      (div_le_div_of_nonneg_right hZ_var (sq_nonneg _))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hvar_zero.div_const ((δ / 2) ^ 2)) ?_ hbound
  · filter_upwards with _; exact measureReal_nonneg

end Helpers

/-! ### Theorem 1 and Studentized SLSE -/

section SLSEAsymptoticNormality

/-- **Theorem 1** (`\label{th:limit_SLSE}`, `SLSE.tex` lines 210--230):
under the monotone regression model $Y_i = f_0(X_i) + \varepsilon_i$ with continuous nondecreasing
$f_0$ on $[0, 1]$, strictly positive continuous covariate density $g$ on $[0, 1]$ with continuous
bounded derivative on $(0, 1)$, i.i.d. centered sub-Gaussian errors $\varepsilon_i$ with variance
$\sigma_0^2 > 0$, interior point $t \in (0, 1)$ with $f_0'(t) > 0$ and continuous $f_0''(t) \ne 0$,
smooth symmetric kernel $K$, and bandwidths $h_n \sim c n^{-1/5}$ ($c > 0$) and
$h_{0,n} \sim c_0 n^{-1/9}$ ($c_0 > 0$),
$$n^{2/5}\bigl(\tilde{f}_{n, h_n}(t) - f_0(t)\bigr) \xrightarrow{d} \mathcal{N}(\beta, \sigma^2),$$
where $\beta = \frac{1}{2} c^2 f_0''(t) \int u^2 K(u)\,\mathrm{d}u$ and
$\sigma^2 = \frac{\sigma_0^2}{c g(t)} \int K(u)^2\,\mathrm{d}u$. -/
theorem tendstoInDistribution_slse {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {K g f₀ f₀' f₀'' : ℝ → ℝ} (hK : IsSmoothSymmKernel K)
    {X ε : ℕ → Ω → ℝ} {cσ : ℝ≥0} {σ₀sq : ℝ} (hcσ : 0 < cσ) (hσ₀ : 0 < σ₀sq)
    (hX_meas : ∀ i, Measurable (X i)) (hε_meas : ∀ i, Measurable (ε i))
    (hX_indep : iIndepFun X P) (hε_indep : iIndepFun ε P)
    (hε_ident : ∀ i, IdentDistrib (ε i) (ε 0) P P)
    (hXε_indep : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ ε i ω) P)
    (hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hg_pos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < g u)
    (hg_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (deriv g u) u)
    (_hg_deriv_cont : ContinuousOn (deriv g) (Set.Ioo (0 : ℝ) 1))
    {M_g' : ℝ} (hg_deriv_bdd : ∀ u ∈ Set.Ioo (0 : ℝ) 1, |deriv g u| ≤ M_g')
    (hX_map : ∀ i, P.map (X i) =
      volume.withDensity (fun u ↦ ENNReal.ofReal (Set.indicator (Set.Icc (0 : ℝ) 1) g u)))
    (hε_sub : ∀ i, HasSubgaussianMGF (ε i) cσ P)
    (hε_mean : ∫ ω, ε 0 ω ∂P = 0)
    (hε_var : ∫ ω, (ε 0 ω) ^ 2 ∂P = σ₀sq)
    (hf₀_mono : MonotoneOn f₀ (Set.Icc (0 : ℝ) 1))
    (hf₀_cont : ContinuousOn f₀ (Set.Icc (0 : ℝ) 1))
    {t c c₀ : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hc : 0 < c) (_hc₀ : 0 < c₀)
    {U : Set ℝ} (hU : U ∈ 𝓝 t)
    (hf₀ : ∀ x ∈ U, HasDerivAt f₀ (f₀' x) x)
    (hf₀' : ∀ x ∈ U, HasDerivAt f₀' (f₀'' x) x)
    (hf₀'' : ContinuousOn f₀'' U)
    (hf₀'_pos : 0 < f₀' t)
    (_hf₀''_ne : f₀'' t ≠ 0)
    {h h₀ : ℕ → ℝ} (hh_pos_all : ∀ n, 0 < h n)
    (hh_asymp : Tendsto (fun n : ℕ ↦ h n / (c * (n : ℝ) ^ (-(1 / 5 : ℝ)))) atTop (𝓝 1))
    (_hh₀_asymp : Tendsto (fun n : ℕ ↦ h₀ n / (c₀ * (n : ℝ) ^ (-(1 / 9 : ℝ)))) atTop (𝓝 1))
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z
      (gaussianReal (asympBias K (f₀'' t) c)
        ⟨asympVar K σ₀sq (g t) c,
          (mul_pos (div_pos hσ₀ (mul_pos hc (hg_pos t (Set.Ioo_subset_Icc_self ht))))
            hK.integral_sq_pos).le⟩) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ (n : ℝ) ^ (2 / 5 : ℝ) *
        (slse K (h n) (h₀ n) (fun j : Fin n ↦ X j.val ω)
          (fun j : Fin n ↦ f₀ (X j.val ω) + ε j.val ω) t - f₀ t))
      atTop Z (fun _ ↦ P) P' := by
  obtain ⟨g_min, _, hg_min, _, hg_bounds, _, _, hae_Icc⟩ :=
    density_bounds_Icc hX_meas hg_cont hg_pos hX_map
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound
  have hM₀_nn : 0 ≤ M₀ := le_trans (abs_nonneg (K 0)) (hM₀ 0)
  have hgt_pos : 0 < g t := hg_pos t (Set.Ioo_subset_Icc_self ht)
  let v : ℝ := asympVar K σ₀sq (g t) c
  have hv_pos : 0 < v :=
    mul_pos (div_pos hσ₀ (mul_pos hc hgt_pos)) hK.integral_sq_pos
  let β : ℝ := asympBias K (f₀'' t) c
  obtain ⟨r_U, hr_U, hr_ball⟩ := Metric.mem_nhds_iff.mp hU
  have hf₀'_cont : ContinuousAt f₀' t :=
    (hf₀' t (mem_of_mem_nhds hU)).continuousAt
  obtain ⟨r_f', hr_f', hr_f'_ball⟩ :=
    Metric.continuousAt_iff.mp hf₀'_cont (f₀' t / 2) (half_pos hf₀'_pos)
  let δ₀ : ℝ := min (min t (1 - t)) (min r_U r_f') / 2
  have hδ₀_pos : 0 < δ₀ := by
    have h1 : 0 < min t (1 - t) := lt_min ht.1 (sub_pos.mpr ht.2)
    have h2 : 0 < min r_U r_f' := lt_min hr_U hr_f'
    positivity
  let a' : ℝ := t - δ₀
  let b' : ℝ := t + δ₀
  have hδ₀_le_t : δ₀ ≤ t := by
    have h1 : min (min t (1 - t)) (min r_U r_f') ≤ t :=
      (min_le_left _ _).trans (min_le_left _ _)
    dsimp [δ₀]; linarith [h1, ht.1]
  have hδ₀_le_1t : δ₀ ≤ 1 - t := by
    have h1 : min (min t (1 - t)) (min r_U r_f') ≤ 1 - t :=
      (min_le_left _ _).trans (min_le_right _ _)
    dsimp [δ₀]; linarith [h1, sub_pos.mpr ht.2]
  have ha'0 : 0 ≤ a' := by dsimp [a']; linarith
  have hb'1 : b' ≤ 1 := by dsimp [b']; linarith
  have ha't : a' < t := by dsimp [a']; linarith
  have htb' : t < b' := by dsimp [b']; linarith
  have hab_sub_U : Set.Icc a' b' ⊆ U := fun x hx ↦
    hr_ball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have : δ₀ < r_U := by
        dsimp [δ₀]; linarith [(min_le_right (min t (1 - t)) (min r_U r_f')).trans (min_le_left _ _)]
      constructor <;> linarith [hx.1, hx.2])
  have hf'_bounds : ∀ x ∈ Set.Icc a' b', f₀' t / 2 ≤ f₀' x ∧ f₀' x ≤ 3 * f₀' t / 2 := fun x hx ↦ by
    have hdist : dist x t < r_f' := by
      rw [Real.dist_eq, abs_lt]
      have : δ₀ < r_f' := by
        dsimp [δ₀]
        linarith [(min_le_right (min t (1 - t)) (min r_U r_f')).trans (min_le_right _ _)]
      constructor <;> linarith [hx.1, hx.2]
    have hb := abs_lt.mp (by simpa [Real.dist_eq] using hr_f'_ball hdist)
    exact ⟨by linarith, by linarith⟩
  have hf₀_cont_ab' : ContinuousOn f₀ (Set.Icc a' b') := fun x hx ↦
    (hf₀ x (hab_sub_U hx)).continuousAt.continuousWithinAt
  let m_slope : ℝ := f₀' t / 2
  let L_f : ℝ := 3 * f₀' t / 2
  have hm_slope : 0 < m_slope := half_pos hf₀'_pos
  have hLf : 0 ≤ L_f := by positivity
  have hf₀_strict : ∀ v₁ v₂, a' ≤ v₁ → v₁ ≤ v₂ → v₂ ≤ b' →
      m_slope * (v₂ - v₁) ≤ f₀ v₂ - f₀ v₁ := by
    intro v₁ v₂ hv1 h12 hv2
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · simp
    · have hsub : Set.Icc v₁ v₂ ⊆ Set.Icc a' b' := fun z hz ↦ ⟨hv1.trans hz.1, hz.2.trans hv2⟩
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f₀ f₀' hlt
        (fun z hz ↦ (hf₀ z (hab_sub_U (hsub hz))).continuousAt.continuousWithinAt)
        (fun z hz ↦ hf₀ z (hab_sub_U (hsub (Set.Ioo_subset_Icc_self hz))))
      have heq : f₀ v₂ - f₀ v₁ = f₀' ξ * (v₂ - v₁) :=
        ((eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hslope).symm
      rw [heq]
      exact mul_le_mul_of_nonneg_right
        (hf'_bounds ξ (hsub (Set.Ioo_subset_Icc_self hξ))).1 (sub_nonneg.mpr h12)
  have hf₀_lip : ∀ u ∈ Set.Icc a' b', ∀ v ∈ Set.Icc a' b', |f₀ u - f₀ v| ≤ L_f * |u - v| := by
    intro u hu v hv
    wlog huv : u ≤ v generalizing u v
    · calc |f₀ u - f₀ v| = |f₀ v - f₀ u| := abs_sub_comm _ _
        _ ≤ L_f * |v - u| := this v hv u hu (le_of_not_ge huv)
        _ = L_f * |u - v| := by rw [abs_sub_comm]
    rcases eq_or_lt_of_le huv with rfl | hlt
    · simp
    · have hsub : Set.Icc u v ⊆ Set.Icc a' b' := fun z hz ↦ ⟨hu.1.trans hz.1, hz.2.trans hv.2⟩
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f₀ f₀' hlt
        (fun z hz ↦ (hf₀ z (hab_sub_U (hsub hz))).continuousAt.continuousWithinAt)
        (fun z hz ↦ hf₀ z (hab_sub_U (hsub (Set.Ioo_subset_Icc_self hz))))
      have heq : f₀ u - f₀ v = -(f₀' ξ * (v - u)) := by
        linarith [(eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hslope]
      have hξ_mem := hsub (Set.Ioo_subset_Icc_self hξ)
      have hξ_nonneg : 0 ≤ f₀' ξ := le_trans hm_slope.le (hf'_bounds ξ hξ_mem).1
      rw [heq, abs_neg, abs_mul, abs_of_nonneg hξ_nonneg, abs_of_nonneg (sub_nonneg.mpr huv),
        show |u - v| = v - u by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv)]]
      exact mul_le_mul_of_nonneg_right (hf'_bounds ξ hξ_mem).2 (sub_nonneg.mpr huv)
  have hh_pos : ∀ᶠ n in atTop, 0 < h n := Eventually.of_forall hh_pos_all
  have hh_lb : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) * c * (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤ h n := by
    filter_upwards [hh_asymp.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      eventually_gt_atTop 0] with n hn hn0
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
    have hden : 0 < c * (n : ℝ) ^ (-(1 / 5 : ℝ)) := by positivity
    rw [lt_div_iff₀ hden] at hn; linarith
  have hh_ub : ∀ᶠ n : ℕ in atTop, h n ≤ 2 * c * (n : ℝ) ^ (-(1 / 5 : ℝ)) := by
    filter_upwards [hh_asymp.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)),
      eventually_gt_atTop 0] with n hn hn0
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
    have hden : 0 < c * (n : ℝ) ^ (-(1 / 5 : ℝ)) := by positivity
    rw [div_lt_iff₀ hden] at hn; linarith
  have hh_zero : Tendsto h atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦ 2 * c * (n : ℝ) ^ (-(1 / 5 : ℝ))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp
        tendsto_natCast_atTop_atTop).const_mul (2 * c)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (hh_pos.mono fun _ h ↦ h.le) hh_ub
  let gExt : ℝ → ℝ := fun u ↦ max g_min ((Set.Icc (0 : ℝ) 1).indicator g u)
  have hgExt_meas : Measurable gExt :=
    measurable_const.max (measurable_indicator_of_continuousOn hg_cont)
  have hgExt_eq : ∀ u ∈ Set.Icc (0 : ℝ) 1, gExt u = g u := fun u hu ↦ by
    dsimp only [gExt]
    rw [Set.indicator_of_mem hu, max_eq_right (hg_bounds u hu).1]
  have hgExt_ge : ∀ u : ℝ, g_min ≤ gExt u := fun _ ↦ le_max_left _ _
  let a : ∀ n : ℕ, Ω → Fin n → ℝ := fun n ω j ↦
    (n : ℝ) ^ (-(3 / 5 : ℝ)) * (scaledKernel K (h n) (t - X j.val ω) / gExt (X j.val ω))
  let εArr : ∀ n : ℕ, Ω → Fin n → ℝ := fun _ ω j ↦ ε j.val ω
  have ha_meas : ∀ n : ℕ, AEMeasurable (a n) P := fun n ↦
    (Measurable.of_eval fun j : Fin n ↦
      measurable_const.mul
        (((measurable_scaledKernel hK.continuous.measurable (h n)).comp
          (measurable_const.sub (hX_meas j.val))).div
          (hgExt_meas.comp (hX_meas j.val)))).aemeasurable
  have hεArr_meas : ∀ (n : ℕ) (j : Fin n), AEMeasurable (fun ω ↦ εArr n ω j) P :=
    fun _ j ↦ (hε_meas j.val).aemeasurable
  have hεArr_indep : ∀ n : ℕ, iIndepFun (fun j ω ↦ εArr n ω j) P :=
    fun n ↦ hε_indep.precomp Fin.val_injective
  have haεArr_indep : ∀ n : ℕ, IndepFun (a n) (εArr n) P := fun n ↦ by
    have h1 : Measurable (fun (x : ℕ → ℝ) (j : Fin n) ↦
        (n : ℝ) ^ (-(3 / 5 : ℝ)) * (scaledKernel K (h n) (t - x j.val) / gExt (x j.val))) :=
      Measurable.of_eval fun j ↦
        measurable_const.mul
          (((measurable_scaledKernel hK.continuous.measurable (h n)).comp
            (measurable_const.sub (measurable_pi_apply j.val))).div
            (hgExt_meas.comp (measurable_pi_apply j.val)))
    have h2 : Measurable (fun (e : ℕ → ℝ) (j : Fin n) ↦ e j.val) :=
      Measurable.of_eval fun j ↦ measurable_pi_apply j.val
    exact hXε_indep.comp h1 h2
  obtain ⟨hε0_int4, hε0_fourth_le⟩ := integrable_pow_four_of_hasSubgaussianMGF (hε_sub 0)
  have hεArr_int4 : ∀ (n : ℕ) (j : Fin n), Integrable (fun ω ↦ (εArr n ω j) ^ 4) P := fun _ j ↦
    ((hε_ident j.val).comp (measurable_id.pow_const 4)).integrable_iff.mpr hε0_int4
  have hεArr_mean : ∀ (n : ℕ) (j : Fin n), ∫ ω, εArr n ω j ∂P = 0 := fun _ j ↦
    ((hε_ident j.val).integral_eq).trans hε_mean
  have hεArr_var : ∀ (n : ℕ) (j : Fin n), ∫ ω, (εArr n ω j) ^ 2 ∂P = σ₀sq := fun _ j ↦
    (((hε_ident j.val).comp (measurable_id.pow_const 2)).integral_eq).trans hε_var
  have hεArr_fourth : ∀ (n : ℕ) (j : Fin n),
      ∫ ω, (εArr n ω j) ^ 4 ∂P ≤ 48 * Real.exp ((cσ : ℝ) / 2) := fun _ j ↦
    (((hε_ident j.val).comp (measurable_id.pow_const 4)).integral_eq).trans_le hε0_fourth_le
  have hae_Icc_all : ∀ᵐ ω ∂P, ∀ i : ℕ, X i ω ∈ Set.Icc (0 : ℝ) 1 := ae_all_iff.mpr hae_Icc
  have hvar_prob : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n : ℕ ↦ P {ω | δ < |σ₀sq * (∑ j : Fin n, (a n ω j) ^ 2) - v|}) atTop (𝓝 0) := by
    let L_psi : ℝ := (g t)⁻¹ * ∫ u, K u ^ 2
    have hpsi_prob := tendsto_prob_inv_mul_sum_psi_sq hK hX_meas hX_indep hg_cont hg_pos hX_map
      ht hc hh_asymp
    have hratio_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 5 : ℝ)) / h n) atTop (𝓝 c⁻¹) := by
      have hinv := (Tendsto.inv₀ hh_asymp one_ne_zero).const_mul c⁻¹
      rw [inv_one, mul_one] at hinv
      refine hinv.congr' ?_
      filter_upwards [hh_pos, eventually_gt_atTop 0] with n hn hn0
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
      have hr : (n : ℝ) ^ (-(1 / 5 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
      field_simp [hc.ne', hn.ne', hr]
    intro δ hδ
    have hprod_prob := tendsto_prob_mul
      (X := fun (n : ℕ) (_ : Ω) ↦ (n : ℝ) ^ (-(1 / 5 : ℝ)) / h n)
      (Y := fun (n : ℕ) (ω : Ω) ↦ h n * ((n : ℝ)⁻¹ * ∑ j : Fin n,
        (scaledKernel K (h n) (t - X j.val ω) / g (X j.val ω)) ^ 2))
      (a := c⁻¹) (b := L_psi)
      (fun ε hε ↦ tendsto_const_nhds.congr'
        ((Metric.tendsto_nhds.mp hratio_lim ε hε).mono fun n hn ↦ by
          have hemp : {ω : Ω | ε < |(n : ℝ) ^ (-(1 / 5 : ℝ)) / h n - c⁻¹|} = ∅ := by
            ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
            exact (by simpa [Real.dist_eq] using hn : |(n : ℝ) ^ (-(1 / 5 : ℝ)) / h n - c⁻¹| < ε).le
          dsimp only; rw [hemp, measure_empty]))
      hpsi_prob
    have hscale_prob := tendsto_prob_const_mul σ₀sq hprod_prob δ hδ
    have hv_eq : σ₀sq * (c⁻¹ * L_psi) = v := by
      dsimp only [v, L_psi]; rw [asympVar_def]; field_simp [hc.ne', hgt_pos.ne']
    rw [hv_eq] at hscale_prob
    refine hscale_prob.congr' ?_
    filter_upwards [hh_pos, eventually_gt_atTop 0] with n hn hn0
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
    have hnr : (n : ℝ) ^ (-(1 / 5 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    have hpow_eq : ((n : ℝ) ^ (-(3 / 5 : ℝ))) ^ 2 = (n : ℝ) ^ (-(1 / 5 : ℝ)) * (n : ℝ)⁻¹ := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le,
        ← Real.rpow_neg_one, ← Real.rpow_add hn_pos]
      norm_num
    refine measure_congr ?_
    filter_upwards [hae_Icc_all] with ω hω
    have hsum_eq : ∑ j : Fin n, (a n ω j) ^ 2 =
        ((n : ℝ) ^ (-(1 / 5 : ℝ)) / h n) *
          (h n * ((n : ℝ)⁻¹ * ∑ j : Fin n,
            (scaledKernel K (h n) (t - X j.val ω) / g (X j.val ω)) ^ 2)) := by
      dsimp only [a]
      simp_rw [mul_pow, ← Finset.mul_sum, hpow_eq, hgExt_eq _ (hω _)]
      field_simp [hn.ne', hn_pos.ne', hnr]
    simp only [hsum_eq]
  have hfourth_prob : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n : ℕ ↦ P {ω | δ < ∑ j : Fin n, (a n ω j) ^ 4}) atTop (𝓝 0) := by
    let C_4 : ℝ := (M₀ / (((1 / 2 : ℝ) * c) * g_min)) ^ 4
    have hC4_nn : 0 ≤ C_4 := by positivity
    have hrate4 : Tendsto (fun n : ℕ ↦ C_4 * (n : ℝ) ^ (-(3 / 5 : ℝ))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 5)).comp
        tendsto_natCast_atTop_atTop).const_mul C_4
    intro δ hδ
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hh_pos, hh_lb, eventually_gt_atTop 0,
      hrate4.eventually (gt_mem_nhds hδ)] with n hn hlb hn0 hlt
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
    have hnr : (n : ℝ) ^ (-(1 / 5 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    have hemp : {ω : Ω | δ < ∑ j : Fin n, (a n ω j) ^ 4} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have hterm : ∀ j : Fin n, (a n ω j) ^ 4 ≤
          ((n : ℝ) ^ (-(3 / 5 : ℝ))) ^ 4 * (M₀ / (((1 / 2 : ℝ) * c * (n : ℝ) ^ (-(1 / 5 : ℝ))) *
            g_min)) ^ 4 := fun j ↦ by
        dsimp only [a]
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h1 : |scaledKernel K (h n) (t - X j.val ω) / gExt (X j.val ω)| ≤
            M₀ / (((1 / 2 : ℝ) * c * (n : ℝ) ^ (-(1 / 5 : ℝ))) * g_min) := by
          rw [abs_div, scaledKernel_apply, abs_mul, abs_inv, abs_of_pos hn]
          calc (h n)⁻¹ * |K ((t - X j.val ω) / h n)| / |gExt (X j.val ω)|
              ≤ (h n)⁻¹ * M₀ / g_min :=
                div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (hM₀ _) (by positivity))
                  hg_min ((le_abs_self _).trans' (hgExt_ge _))
            _ = M₀ / (h n * g_min) := by field_simp [hn.ne', hg_min.ne']
            _ ≤ M₀ / (((1 / 2 : ℝ) * c * (n : ℝ) ^ (-(1 / 5 : ℝ))) * g_min) := by
                gcongr
        calc (scaledKernel K (h n) (t - X j.val ω) / gExt (X j.val ω)) ^ 4
            = ((scaledKernel K (h n) (t - X j.val ω) / gExt (X j.val ω)) ^ 2) ^ 2 := by ring
          _ = (|scaledKernel K (h n) (t - X j.val ω) / gExt (X j.val ω)| ^ 2) ^ 2 := by
              rw [sq_abs]
          _ = |scaledKernel K (h n) (t - X j.val ω) / gExt (X j.val ω)| ^ 4 := by ring
          _ ≤ (M₀ / (((1 / 2 : ℝ) * c * (n : ℝ) ^ (-(1 / 5 : ℝ))) * g_min)) ^ 4 :=
                pow_le_pow_left₀ (abs_nonneg _) h1 4
      have hpow_eq : (n : ℝ) * ((n : ℝ) ^ (-(3 / 5 : ℝ))) ^ 4 *
          (((n : ℝ) ^ (-(1 / 5 : ℝ)))⁻¹) ^ 4 = (n : ℝ) ^ (-(3 / 5 : ℝ)) := by
        have h1 : ((n : ℝ) ^ (-(3 / 5 : ℝ))) ^ 4 = (n : ℝ) ^ (-(12 / 5 : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
        have h2 : (((n : ℝ) ^ (-(1 / 5 : ℝ)))⁻¹) ^ 4 = (n : ℝ) ^ (4 / 5 : ℝ) := by
          rw [← Real.rpow_neg hn_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
        rw [h1, h2,
          show (n : ℝ) * (n : ℝ) ^ (-(12 / 5 : ℝ)) * (n : ℝ) ^ (4 / 5 : ℝ) =
            (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(12 / 5 : ℝ)) * (n : ℝ) ^ (4 / 5 : ℝ) by
            rw [Real.rpow_one],
          ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
        norm_num
      calc ∑ j : Fin n, (a n ω j) ^ 4
          ≤ ∑ _j : Fin n, ((n : ℝ) ^ (-(3 / 5 : ℝ))) ^ 4 *
              (M₀ / (((1 / 2 : ℝ) * c * (n : ℝ) ^ (-(1 / 5 : ℝ))) * g_min)) ^ 4 :=
            Finset.sum_le_sum fun j _ ↦ hterm j
        _ = C_4 * ((n : ℝ) * ((n : ℝ) ^ (-(3 / 5 : ℝ))) ^ 4 *
              (((n : ℝ) ^ (-(1 / 5 : ℝ)))⁻¹) ^ 4) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            dsimp only [C_4]; ring
        _ = C_4 * (n : ℝ) ^ (-(3 / 5 : ℝ)) := by rw [hpow_eq]
        _ ≤ δ := hlt.le
    rw [hemp, measure_empty]
  have hprob_g0 : IsProbabilityMeasure (gaussianReal 0 ⟨v, hv_pos.le⟩) :=
    instIsProbabilityMeasureGaussianReal 0 ⟨v, hv_pos.le⟩
  have hclt := tendstoInDistribution_weightedSum_gaussianReal hσ₀ hv_pos ha_meas hεArr_meas
    hεArr_indep haεArr_indep hεArr_int4 hεArr_mean hεArr_var hεArr_fourth hvar_prob hfourth_prob
    (hasLaw_id_self (gaussianReal 0 ⟨v, hv_pos.le⟩))
  let R : ℕ → Ω → ℝ := fun n ω ↦
    (n : ℝ) ^ (2 / 5 : ℝ) *
      ((∫ u in Set.Icc (0 : ℝ) 1, (scaledKernel K (h n) (t - u) / g u) *
          (isotonicStepFun (fun j : Fin n ↦ X j.val ω)
            (fun j : Fin n ↦ f₀ (X j.val ω) + ε j.val ω) u - f₀ u) * g u) -
        (n : ℝ)⁻¹ * ∑ j : Fin n, (scaledKernel K (h n) (t - X j.val ω) / g (X j.val ω)) *
          ε j.val ω) +
    (n : ℝ) ^ (2 / 5 : ℝ) * ((∫ x, scaledKernel K (h n) (t - x) * f₀ x) - f₀ t)
  have hrem_ae := tendsto_rpow_two_fifths_mul_slse_remainder_ae hK hcσ hX_meas hε_meas hX_indep
    hε_indep hXε_indep hg_cont hg_pos hg_deriv hg_deriv_bdd hX_map hε_sub hf₀_mono ht hc ha'0 ha't
    htb' hb'1 hm_slope hLf hf₀_cont_ab' hf₀_strict hf₀_lip hh_asymp
  have hbias_lim := tendsto_rpow_two_fifths_mul_conv_sub hK hc hU hf₀ hf₀'
    ((hf₀'' t (mem_of_mem_nhds hU)).continuousAt hU) hh_asymp
  have hR_meas : ∀ n : ℕ, AEMeasurable (R n) P := fun n ↦ by
    have h1 : AEMeasurable (fun ω ↦ ∫ u in Set.Icc (0 : ℝ) 1,
        (scaledKernel K (h n) (t - u) / g u) *
          (isotonicStepFun (fun j : Fin n ↦ X j.val ω)
            (fun j : Fin n ↦ f₀ (X j.val ω) + ε j.val ω) u - f₀ u) * g u) P := by
      have heq_int : ∀ ω, (∫ u in Set.Icc (0 : ℝ) 1,
          (scaledKernel K (h n) (t - u) / g u) *
            (isotonicStepFun (fun j : Fin n ↦ X j.val ω)
              (fun j : Fin n ↦ f₀ (X j.val ω) + ε j.val ω) u - f₀ u) * g u) =
          (∫ u in Set.Icc (0 : ℝ) 1, scaledKernel K (h n) (t - u) *
            isotonicStepFun (fun j : Fin n ↦ X j.val ω)
              (fun j : Fin n ↦ f₀ (X j.val ω) + ε j.val ω) u) -
          (∫ u in Set.Icc (0 : ℝ) 1, scaledKernel K (h n) (t - u) * f₀ u) := fun ω ↦ by
        have hK_cont : Continuous (fun u : ℝ ↦ scaledKernel K (h n) (t - u)) :=
          continuous_const.mul
            (hK.continuous.comp ((continuous_const.sub continuous_id).div_const _))
        have hcongr : EqOn (fun u ↦ (scaledKernel K (h n) (t - u) / g u) *
              (isotonicStepFun (fun j : Fin n ↦ X j.val ω)
                (fun j : Fin n ↦ f₀ (X j.val ω) + ε j.val ω) u - f₀ u) * g u)
            (fun u ↦ scaledKernel K (h n) (t - u) *
              isotonicStepFun (fun j : Fin n ↦ X j.val ω)
                (fun j : Fin n ↦ f₀ (X j.val ω) + ε j.val ω) u -
              scaledKernel K (h n) (t - u) * f₀ u) (Set.Icc (0 : ℝ) 1) := fun u hu ↦ by
          have hgu : g u ≠ 0 := (hg_pos u hu).ne'
          field_simp [hgu]
        rw [setIntegral_congr_fun measurableSet_Icc hcongr]
        exact integral_sub
          (f := fun u ↦ scaledKernel K (h n) (t - u) *
            isotonicStepFun (fun j : Fin n ↦ X j.val ω)
              (fun j : Fin n ↦ f₀ (X j.val ω) + ε j.val ω) u)
          (g := fun u ↦ scaledKernel K (h n) (t - u) * f₀ u)
          ((integrable_scaledKernel_mul_isotonicStepFun hK (hh_pos_all n) _ _ t).integrableOn)
          ((hK_cont.continuousOn.mul hf₀_cont).integrableOn_Icc)
      simp_rw [heq_int]
      have h_int_meas : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
          ∫ u in Set.Icc (0 : ℝ) 1,
            scaledKernel K (h n) (t - u) * isotonicStepFun p.1 p.2 u) := by
        have hK_meas : Measurable (fun u : ℝ ↦ scaledKernel K (h n) (t - u)) :=
          (measurable_scaledKernel hK.continuous.measurable (h n)).comp
            (measurable_const.sub measurable_id)
        have hjoint : Measurable (fun q : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ ↦
            scaledKernel K (h n) (t - q.2) * isotonicStepFun q.1.1 q.1.2 q.2) :=
          (hK_meas.comp measurable_snd).mul measurable_isotonicStepFun_uncurry
        exact hjoint.stronglyMeasurable.integral_prod_right.measurable
      let c_f₀ : ℝ := ∫ u in Set.Icc (0 : ℝ) 1, scaledKernel K (h n) (t - u) * f₀ u
      exact (aemeasurable_comp_sample_of_ae_mem_Icc hX_meas hε_meas hf₀_mono hae_Icc
        h_int_meas).sub (aemeasurable_const : AEMeasurable (fun _ : Ω ↦ c_f₀) P)
    have h2 : AEMeasurable (fun ω ↦ (n : ℝ)⁻¹ * ∑ j : Fin n,
        (scaledKernel K (h n) (t - X j.val ω) / g (X j.val ω)) * ε j.val ω) P := by
      have hae_all : ∀ᵐ ω ∂P, ∀ i : ℕ, X i ω ∈ Set.Icc (0 : ℝ) 1 := ae_all_iff.mpr hae_Icc
      refine ((measurable_const : Measurable (fun _ : Ω ↦ (n : ℝ)⁻¹)).mul
        (Finset.measurable_sum Finset.univ fun (j : Fin n) _ ↦
          (((measurable_scaledKernel hK.continuous.measurable (h n)).comp
            ((measurable_const : Measurable (fun _ : Ω ↦ t)).sub (hX_meas j.val))).div
            (hgExt_meas.comp (hX_meas j.val))).mul (hε_meas j.val))).aemeasurable.congr ?_
      filter_upwards [hae_all] with ω hω
      dsimp only [Pi.mul_apply, Pi.div_apply, Pi.sub_apply, Function.comp_apply]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hgExt_eq _ (hω j.val)]
    exact (aemeasurable_const.mul (h1.sub h2)).add aemeasurable_const
  have hR_prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ P {ω | ε < |R n ω - β|}) atTop (𝓝 0) := by
    intro ε hε
    rw [tendsto_measure_zero_iff_tendsto_measureReal_zero]
    have hae_R : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ R n ω) atTop (𝓝 β) := by
      filter_upwards [hrem_ae] with ω hω
      simpa only [R, β, zero_add, asympBias_eq] using hω.add hbias_lim
    have hae_not : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ω ∉ {ω' | ε < |R n ω' - β|} := by
      filter_upwards [hae_R] with ω hω
      filter_upwards [Metric.tendsto_nhds.mp hω ε hε] with n hn
      simp only [not_lt]
      exact (by simpa [Real.dist_eq] using hn : |R n ω - β| < ε).le
    exact tendsto_measureReal_of_ae_notMem
      (fun n ↦ nullMeasurableSet_lt aemeasurable_const ((hR_meas n).sub aemeasurable_const).norm)
      hae_not
  have hprob_gβ : IsProbabilityMeasure (gaussianReal β ⟨v, hv_pos.le⟩) :=
    instIsProbabilityMeasureGaussianReal β ⟨v, hv_pos.le⟩
  have hW_plus_R_id := tendstoInDistribution_add_const_of_tendsto_prob hclt
    (hasLaw_id_self (gaussianReal 0 ⟨v, hv_pos.le⟩)) hR_meas hR_prob
    (hasLaw_id_self (gaussianReal β ⟨v, hv_pos.le⟩))
  have hsmall_t : ∀ᶠ n : ℕ in atTop, h n < min t (1 - t) := by
    have hmargin : 0 < min t (1 - t) := lt_min ht.1 (sub_pos.mpr ht.2)
    filter_upwards [Metric.tendsto_nhds.mp hh_zero _ hmargin, hh_pos] with n hn hpos
    simpa [Real.dist_eq, abs_of_pos hpos] using hn
  have hhalf_ev : ∀ᶠ n : ℕ in atTop, h n ≤ 1 / 2 := by
    filter_upwards [hsmall_t] with n hn
    linarith [min_le_left t (1 - t), min_le_right t (1 - t)]
  have hev_ae : ∀ᶠ n : ℕ in atTop,
      (fun ω ↦ (∑ j : Fin n, a n ω j * εArr n ω j) + R n ω) =ᵐ[P]
      fun ω ↦ (n : ℝ) ^ (2 / 5 : ℝ) *
        (slse K (h n) (h₀ n) (fun j : Fin n ↦ X j.val ω)
          (fun j : Fin n ↦ f₀ (X j.val ω) + ε j.val ω) t - f₀ t) := by
    filter_upwards [hh_pos, hsmall_t, hhalf_ev, eventually_gt_atTop 0] with n hn hst hh12 hn0
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
    have ht_Icc : t ∈ Set.Icc (h n) (1 - h n) :=
      ⟨(lt_of_lt_of_le hst (min_le_left _ _)).le,
       by linarith [lt_of_lt_of_le hst (min_le_right t (1 - t))]⟩
    have hpow_fac : (n : ℝ) ^ (2 / 5 : ℝ) * (n : ℝ)⁻¹ = (n : ℝ) ^ (-(3 / 5 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hn_pos]; norm_num
    have hK_cont : Continuous (fun u : ℝ ↦ scaledKernel K (h n) (t - u)) :=
      continuous_const.mul (hK.continuous.comp ((continuous_const.sub continuous_id).div_const _))
    have h_ind_f : (fun x ↦ scaledKernel K (h n) (t - x) * f₀ x) =
        (Set.Icc (0 : ℝ) 1).indicator (fun x ↦ scaledKernel K (h n) (t - x) * f₀ x) := by
      ext x
      by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx, scaledKernel_eq_zero_of_not_mem_window hK hn fun hw ↦ hx
          ⟨by linarith [hw.1, min_le_left t (1 - t)], by linarith [hw.2, min_le_right t (1 - t)]⟩,
          zero_mul]
    have h_ind_fhat : ∀ (x y : Fin n → ℝ),
        (fun u ↦ scaledKernel K (h n) (t - u) * isotonicStepFun x y u) =
        (Set.Icc (0 : ℝ) 1).indicator
          (fun u ↦ scaledKernel K (h n) (t - u) * isotonicStepFun x y u) := fun x y ↦ by
      ext u
      by_cases hu : u ∈ Set.Icc (0 : ℝ) 1
      · rw [Set.indicator_of_mem hu]
      · rw [Set.indicator_of_notMem hu, scaledKernel_eq_zero_of_not_mem_window hK hn fun hw ↦ hu
          ⟨by linarith [hw.1, min_le_left t (1 - t)], by linarith [hw.2, min_le_right t (1 - t)]⟩,
          zero_mul]
    filter_upwards [hae_Icc_all] with ω hω
    set x_vec : Fin n → ℝ := fun j ↦ X j.val ω
    set y_vec : Fin n → ℝ := fun j ↦ f₀ (X j.val ω) + ε j.val ω
    dsimp only [R]
    rw [slse_eq_slseInterior_of_mem_Icc K x_vec y_vec ht_Icc, slseInterior_apply, h_ind_fhat,
      integral_indicator measurableSet_Icc, h_ind_f, integral_indicator measurableSet_Icc]
    have hint_sub : (∫ u in Set.Icc (0 : ℝ) 1, (scaledKernel K (h n) (t - u) / g u) *
          (isotonicStepFun x_vec y_vec u - f₀ u) * g u) =
        (∫ u in Set.Icc (0 : ℝ) 1, scaledKernel K (h n) (t - u) * isotonicStepFun x_vec y_vec u) -
          ∫ u in Set.Icc (0 : ℝ) 1, scaledKernel K (h n) (t - u) * f₀ u := by
      have hcongr : EqOn (fun u ↦ (scaledKernel K (h n) (t - u) / g u) *
            (isotonicStepFun x_vec y_vec u - f₀ u) * g u)
          (fun u ↦ scaledKernel K (h n) (t - u) * isotonicStepFun x_vec y_vec u -
            scaledKernel K (h n) (t - u) * f₀ u) (Set.Icc (0 : ℝ) 1) := fun u hu ↦ by
        have hgu : g u ≠ 0 := (hg_pos u hu).ne'
        field_simp [hgu]
      rw [setIntegral_congr_fun measurableSet_Icc hcongr]
      exact integral_sub
        (f := fun u ↦ scaledKernel K (h n) (t - u) * isotonicStepFun x_vec y_vec u)
        (g := fun u ↦ scaledKernel K (h n) (t - u) * f₀ u)
        ((integrable_scaledKernel_mul_isotonicStepFun hK hn x_vec y_vec t).integrableOn)
        ((hK_cont.continuousOn.mul hf₀_cont).integrableOn_Icc)
    have hsum_cancel : (∑ j : Fin n, a n ω j * εArr n ω j) +
        (n : ℝ) ^ (2 / 5 : ℝ) * (-(n : ℝ)⁻¹ * ∑ j : Fin n,
          (scaledKernel K (h n) (t - X j.val ω) / g (X j.val ω)) * ε j.val ω) = 0 := by
      dsimp only [a, εArr]
      simp_rw [hgExt_eq _ (hω _), mul_assoc]
      rw [← Finset.mul_sum, ← hpow_fac]
      ring
    rw [hint_sub]
    calc (∑ j : Fin n, a n ω j * εArr n ω j) +
          ((n : ℝ) ^ (2 / 5 : ℝ) *
              (((∫ u in Set.Icc (0 : ℝ) 1,
                    scaledKernel K (h n) (t - u) * isotonicStepFun x_vec y_vec u) -
                  ∫ u in Set.Icc (0 : ℝ) 1, scaledKernel K (h n) (t - u) * f₀ u) -
                (n : ℝ)⁻¹ * ∑ j : Fin n,
                  (scaledKernel K (h n) (t - X j.val ω) / g (X j.val ω)) * ε j.val ω) +
            (n : ℝ) ^ (2 / 5 : ℝ) *
              ((∫ x in Set.Icc (0 : ℝ) 1, scaledKernel K (h n) (t - x) * f₀ x) - f₀ t))
        = ((∑ j : Fin n, a n ω j * εArr n ω j) +
            (n : ℝ) ^ (2 / 5 : ℝ) * (-(n : ℝ)⁻¹ * ∑ j : Fin n,
              (scaledKernel K (h n) (t - X j.val ω) / g (X j.val ω)) * ε j.val ω)) +
          (n : ℝ) ^ (2 / 5 : ℝ) *
            ((∫ u in Set.Icc (0 : ℝ) 1,
                scaledKernel K (h n) (t - u) * isotonicStepFun x_vec y_vec u) - f₀ t) := by
            ring
      _ = (n : ℝ) ^ (2 / 5 : ℝ) *
            ((∫ u in Set.Icc (0 : ℝ) 1,
                scaledKernel K (h n) (t - u) * isotonicStepFun x_vec y_vec u) - f₀ t) := by
            rw [hsum_cancel, zero_add]
  exact tendstoInDistribution_congr_eventually (Z := id) (W := Z) hW_plus_R_id
    (fun n ↦ ((aemeasurable_slse_eval hK hX_meas hε_meas hf₀_mono hae_Icc
      (hh_pos_all n) (h₀ n) t n).sub_const _).const_mul _)
    hev_ae hZ.aemeasurable (by simpa [β, v] using hZ.map_eq)

/-- **Studentized SLSE asymptotic normality** (`SLSE.tex` eq. (19) `\label{eq:studentquantSLSE}`,
lines 427--435): under the assumptions of Theorem 1 with $h_0(n) > 0$, dividing
$n^{2/5}(\tilde{f}_{n, h_n}(t) - f_0(t))$ by the oversmoothed residual standard deviation
$\hat{\sigma}_{n,0} = \sqrt{n^{-1} \sum_{i=1}^n \tilde{E}_i^2}$ eliminates $\sigma_0^2$ from the
limiting variance:
$$n^{2/5} \frac{\tilde{f}_{n, h_n}(t) - f_0(t)}{\hat{\sigma}_{n,0}}
\xrightarrow{d} \mathcal{N}\!\left(\frac{\beta}{\sigma_0}, \frac{\sigma^2}{\sigma_0^2}\right),$$
where $\sigma^2 / \sigma_0^2 = (c g(t))^{-1} \int K(u)^2\,\mathrm{d}u$. -/
theorem tendstoInDistribution_slse_studentized {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {K g f₀ f₀' f₀'' : ℝ → ℝ} (hK : IsSmoothSymmKernel K)
    {X ε : ℕ → Ω → ℝ} {cσ : ℝ≥0} {σ₀sq : ℝ} (hcσ : 0 < cσ) (hσ₀ : 0 < σ₀sq)
    (hX_meas : ∀ i, Measurable (X i)) (hε_meas : ∀ i, Measurable (ε i))
    (hX_indep : iIndepFun X P) (hε_indep : iIndepFun ε P)
    (hε_ident : ∀ i, IdentDistrib (ε i) (ε 0) P P)
    (hXε_indep : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ ε i ω) P)
    (hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hg_pos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < g u)
    (hg_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (deriv g u) u)
    (hg_deriv_cont : ContinuousOn (deriv g) (Set.Ioo (0 : ℝ) 1))
    {M_g' : ℝ} (hg_deriv_bdd : ∀ u ∈ Set.Ioo (0 : ℝ) 1, |deriv g u| ≤ M_g')
    (hX_map : ∀ i, P.map (X i) =
      volume.withDensity (fun u ↦ ENNReal.ofReal (Set.indicator (Set.Icc (0 : ℝ) 1) g u)))
    (hε_sub : ∀ i, HasSubgaussianMGF (ε i) cσ P)
    (hε_mean : ∫ ω, ε 0 ω ∂P = 0)
    (hε_var : ∫ ω, (ε 0 ω) ^ 2 ∂P = σ₀sq)
    (hf₀_mono : MonotoneOn f₀ (Set.Icc (0 : ℝ) 1))
    (hf₀_cont : ContinuousOn f₀ (Set.Icc (0 : ℝ) 1))
    {t c c₀ : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hc : 0 < c) (hc₀ : 0 < c₀)
    {U : Set ℝ} (hU : U ∈ 𝓝 t)
    (hf₀ : ∀ x ∈ U, HasDerivAt f₀ (f₀' x) x)
    (hf₀' : ∀ x ∈ U, HasDerivAt f₀' (f₀'' x) x)
    (hf₀'' : ContinuousOn f₀'' U)
    (hf₀'_pos : 0 < f₀' t)
    (hf₀''_ne : f₀'' t ≠ 0)
    {h h₀ : ℕ → ℝ} (hh_pos_all : ∀ n, 0 < h n) (hh₀_pos_all : ∀ n, 0 < h₀ n)
    (hh_asymp : Tendsto (fun n : ℕ ↦ h n / (c * (n : ℝ) ^ (-(1 / 5 : ℝ)))) atTop (𝓝 1))
    (hh₀_asymp : Tendsto (fun n : ℕ ↦ h₀ n / (c₀ * (n : ℝ) ^ (-(1 / 9 : ℝ)))) atTop (𝓝 1))
    {W : Ω' → ℝ}
    (hW : HasLaw W
      (gaussianReal (asympBias K (f₀'' t) c / √σ₀sq)
        ⟨asympVar K 1 (g t) c,
          (mul_pos (div_pos one_pos (mul_pos hc (hg_pos t (Set.Ioo_subset_Icc_self ht))))
            hK.integral_sq_pos).le⟩) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦
        let s := √(slseResidualVar K (h₀ n) (fun j : Fin n ↦ X j.val ω)
          (fun j : Fin n ↦ f₀ (X j.val ω) + ε j.val ω))
        if 0 < s then
          (n : ℝ) ^ (2 / 5 : ℝ) *
            (slse K (h n) (h₀ n) (fun j : Fin n ↦ X j.val ω)
              (fun j : Fin n ↦ f₀ (X j.val ω) + ε j.val ω) t - f₀ t) / s
        else 0)
      atTop W (fun _ ↦ P) P' := by
  obtain ⟨_, _, _, _, _, _, _, hae_Icc⟩ := density_bounds_Icc hX_meas hg_cont hg_pos hX_map
  have hgt_pos : 0 < g t := hg_pos t (Set.Ioo_subset_Icc_self ht)
  let v : ℝ := asympVar K σ₀sq (g t) c
  have hv_pos : 0 < v := mul_pos (div_pos hσ₀ (mul_pos hc hgt_pos)) hK.integral_sq_pos
  let β : ℝ := asympBias K (f₀'' t) c
  have hprob_g : IsProbabilityMeasure (gaussianReal β ⟨v, hv_pos.le⟩) :=
    instIsProbabilityMeasureGaussianReal β ⟨v, hv_pos.le⟩
  have hclt := tendstoInDistribution_slse hK hcσ hσ₀ hX_meas hε_meas hX_indep hε_indep hε_ident
    hXε_indep hg_cont hg_pos hg_deriv hg_deriv_cont hg_deriv_bdd hX_map hε_sub hε_mean hε_var
    hf₀_mono hf₀_cont ht hc hc₀ hU hf₀ hf₀' hf₀'' hf₀'_pos hf₀''_ne hh_pos_all hh_asymp
    hh₀_asymp (hasLaw_id_self (gaussianReal β ⟨v, hv_pos.le⟩))
  have hvar_ae := tendsto_slseResidualVar_ae hK hcσ hX_meas hε_meas hX_indep hε_indep hε_ident
    hXε_indep hg_cont hg_pos hX_map hε_sub hf₀_mono hf₀_cont hc₀ hh₀_asymp
  have hvar_lim : (∫ ω', (ε 0 ω') ^ 2 ∂P) - (∫ ω', ε 0 ω' ∂P) ^ 2 = σ₀sq := by
    rw [hε_var, hε_mean]; ring
  rw [hvar_lim] at hvar_ae
  let S : ℕ → Ω → ℝ := fun n ω ↦
    √(slseResidualVar K (h₀ n) (fun j : Fin n ↦ X j.val ω)
      (fun j : Fin n ↦ f₀ (X j.val ω) + ε j.val ω))
  have hS_meas : ∀ n : ℕ, AEMeasurable (S n) P := fun n ↦
    Real.continuous_sqrt.measurable.comp_aemeasurable
      (aemeasurable_slseResidualVar_eval hK hX_meas hε_meas hf₀_mono hae_Icc (hh₀_pos_all n) n)
  have hS_prob : ∀ ε' : ℝ, 0 < ε' →
      Tendsto (fun n : ℕ ↦ P {ω | ε' < |S n ω - √σ₀sq|}) atTop (𝓝 0) := by
    intro ε' hε'
    rw [tendsto_measure_zero_iff_tendsto_measureReal_zero]
    have hae_S : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ S n ω) atTop (𝓝 (√σ₀sq)) := by
      filter_upwards [hvar_ae] with ω hω
      exact (Real.continuous_sqrt.tendsto σ₀sq).comp hω
    have hae_not : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ω ∉ {ω' | ε' < |S n ω' - √σ₀sq|} := by
      filter_upwards [hae_S] with ω hω
      filter_upwards [Metric.tendsto_nhds.mp hω ε' hε'] with n hn
      simp only [not_lt]
      exact (by simpa [Real.dist_eq] using hn : |S n ω - √σ₀sq| < ε').le
    exact tendsto_measureReal_of_ae_notMem
      (fun n ↦ nullMeasurableSet_lt aemeasurable_const ((hS_meas n).sub aemeasurable_const).norm)
      hae_not
  have hdiv := tendstoInDistribution_ite_pos_div (Real.sqrt_pos.mpr hσ₀) hclt hS_meas hS_prob
  have hv_div_eq : (⟨v, hv_pos.le⟩ : ℝ≥0) / ⟨√σ₀sq ^ 2, sq_nonneg _⟩ =
      ⟨asympVar K 1 (g t) c,
        (mul_pos (div_pos one_pos (mul_pos hc hgt_pos)) hK.integral_sq_pos).le⟩ := by
    ext
    change v / √σ₀sq ^ 2 = asympVar K 1 (g t) c
    rw [Real.sq_sqrt hσ₀.le]
    dsimp only [v]; rw [asympVar_def, asympVar_def]
    field_simp [hσ₀.ne', hc.ne', hgt_pos.ne']
  have hlim_map : P'.map W =
      (gaussianReal β ⟨v, hv_pos.le⟩).map (fun ω' : ℝ ↦ id ω' / √σ₀sq) := by
    have hlaw_div :
        HasLaw (fun x : ℝ ↦ x / √σ₀sq)
          (gaussianReal (β / √σ₀sq)
            ⟨asympVar K 1 (g t) c,
              (mul_pos (div_pos one_pos (mul_pos hc hgt_pos)) hK.integral_sq_pos).le⟩)
          (gaussianReal β ⟨v, hv_pos.le⟩) :=
      hv_div_eq ▸ hasLaw_id_gaussianReal_div_const β ⟨v, hv_pos.le⟩ √σ₀sq
    exact hW.map_eq.trans hlaw_div.map_eq.symm
  exact tendstoInDistribution_congr_eventually (W := W) hdiv hdiv.forall_aemeasurable
    (Eventually.of_forall fun _ ↦ EventuallyEq.rfl) hW.aemeasurable hlim_map

end SLSEAsymptoticNormality

/-! ### Example 1 Joint Non-Vacuity Witness -/

section Example1Witness

/-- **Joint non-vacuity witness on Example 1** (`SLSE.tex` Example 1 `\label{example1}`, lines
303--307, and Remark 1, lines 233--235): on the canonical product probability space carrying i.i.d.
$\mathrm{Uniform}[0, 1]$ covariates $X_i$ and independent i.i.d. $\mathcal{N}(0, 0.01)$ errors
$\varepsilon_i$ with regression function $f_0(x) = x^2 + x/5$, triweight kernel $K$, interior point
$t = 1/2$, and bandwidths $h_n = 0.5 n^{-1/5}$, $h_{0,n} = 0.7 n^{-1/9}$, all hypotheses of
Theorem 1 and residual variance consistency hold simultaneously, giving
$$n^{2/5}\bigl(\tilde{f}_{n, h_n}(1/2) - f_0(1/2)\bigr)
\xrightarrow{d} \mathcal{N}\!\left(\frac{1}{36}, \frac{7}{429}\right)
\quad\text{and}\quad
\hat{\sigma}_{n,0}^2 \xrightarrow{\text{a.s.}} \frac{1}{100}.$$ -/
theorem exists_example1_slse_asymptotic_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X ε : ℕ → Ω → ℝ),
      let f₀ : ℝ → ℝ := fun x ↦ x ^ 2 + x / 5
      let h : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 5 : ℝ))
      let h₀ : ℕ → ℝ := fun n ↦ (7 / 10 : ℝ) * (n : ℝ) ^ (-(1 / 9 : ℝ))
      let vEx1 : ℝ≥0 := ⟨7 / 429, by norm_num⟩
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ (n : ℝ) ^ (2 / 5 : ℝ) *
          (slse triweightKernel (h n) (h₀ n) (fun j : Fin n ↦ X j.val ω)
            (fun j : Fin n ↦ f₀ (X j.val ω) + ε j.val ω) (1 / 2) - f₀ (1 / 2)))
        atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal (1 / 36) vEx1) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
        slseResidualVar triweightKernel (h₀ n) (fun j : Fin n ↦ X j.val ω)
          (fun j : Fin n ↦ f₀ (X j.val ω) + ε j.val ω)) atTop (𝓝 (1 / 100 : ℝ))) := by
  let μX0 : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hμX0_univ : μX0 Set.univ = 1 := by
    simp [μX0, Real.volume_Icc]
  have hμX0_prob : IsProbabilityMeasure μX0 := ⟨hμX0_univ⟩
  let vNoise : ℝ≥0 := ⟨1 / 100, by norm_num⟩
  let μE0 : Measure ℝ := gaussianReal 0 vNoise
  have : IsProbabilityMeasure μE0 := instIsProbabilityMeasureGaussianReal 0 vNoise
  let μ_cell : Bool → ℕ → Measure ℝ := fun b _ ↦ if b then μX0 else μE0
  have : ∀ b i, IsProbabilityMeasure (μ_cell b i) := fun b _ ↦ by
    cases b <;> dsimp [μ_cell] <;> infer_instance
  let Ω := Bool → ℕ → ℝ
  let P : Measure Ω := Measure.infinitePi fun b : Bool ↦ Measure.infinitePi (μ_cell b)
  let X : ℕ → Ω → ℝ := fun i ω ↦ ω true i
  let ε : ℕ → Ω → ℝ := fun i ω ↦ ω false i
  have hX_meas : ∀ i, Measurable (X i) := fun i ↦
    (measurable_pi_apply i).comp (measurable_pi_apply true)
  have hε_meas : ∀ i, Measurable (ε i) := fun i ↦
    (measurable_pi_apply i).comp (measurable_pi_apply false)
  have hcell_map : ∀ (b : Bool) (i : ℕ), P.map (fun ω : Ω ↦ ω b i) = μ_cell b i := fun b i ↦ by
    have hcomp : (fun ω : Ω ↦ ω b i) = (fun f : ℕ → ℝ ↦ f i) ∘ (fun ω : Ω ↦ ω b) := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply i) (measurable_pi_apply b),
      Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
  have hX_map : ∀ i, P.map (X i) =
      volume.withDensity (fun u ↦ ENNReal.ofReal (Set.indicator (Set.Icc (0 : ℝ) 1)
        (fun _ ↦ (1 : ℝ)) u)) := fun i ↦ by
    have hXi : P.map (X i) = μX0 := hcell_map true i
    rw [hXi]
    ext s hs
    simp only [μX0, Measure.restrict_apply hs, withDensity_apply _ hs]
    have hrew :
        (fun x : ℝ ↦ ENNReal.ofReal (Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℝ)) x)) =
          (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext x; by_cases hx : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [hx]
    rw [hrew, lintegral_indicator measurableSet_Icc, lintegral_const, one_mul,
      Measure.restrict_restrict measurableSet_Icc, Measure.restrict_apply_univ, Set.inter_comm]
  have hε_law : ∀ i, HasLaw (ε i) μE0 P := fun i ↦
    ⟨(hε_meas i).aemeasurable, hcell_map false i⟩
  have huncurry : iIndepFun (fun (p : Bool × ℕ) (ω : Ω) ↦ ω p.1 p.2) P :=
    iIndepFun_uncurry_infinitePi' μ_cell (fun _ _ ↦ measurable_id)
  have hX_indep : iIndepFun X P :=
    huncurry.precomp (fun i j h ↦ (Prod.mk.inj h).2)
  have hε_indep : iIndepFun ε P :=
    huncurry.precomp (fun i j h ↦ (Prod.mk.inj h).2)
  have hε_ident : ∀ i, IdentDistrib (ε i) (ε 0) P P := fun i ↦
    ⟨(hε_meas i).aemeasurable, (hε_meas 0).aemeasurable,
      (hε_law i).map_eq.trans (hε_law 0).map_eq.symm⟩
  have hXε_indep : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ ε i ω) P :=
    (iIndepFun_infinitePi (X := fun (_ : Bool) (f : ℕ → ℝ) ↦ f)
      (fun _ ↦ measurable_id)).indepFun (by decide : true ≠ false)
  have hε_sub : ∀ i, HasSubgaussianMGF (ε i) vNoise P := fun i ↦
    { integrable_exp_mul := fun u ↦ by
        have hint := integrable_exp_mul_gaussianReal (μ := 0) (v := vNoise) u
        have hcont : Continuous (fun x : ℝ ↦ Real.exp (u * x)) := by fun_prop
        refine (integrable_map_measure hcont.aestronglyMeasurable (hε_meas i).aemeasurable).mp ?_
        rwa [(hε_law i).map_eq]
      mgf_le := fun u ↦ by
        rw [mgf_gaussianReal (hε_law i) u]; simp }
  have hε_mean : ∫ ω, ε 0 ω ∂P = 0 := by
    rw [(hε_law 0).integral_eq]; exact integral_id_gaussianReal
  have hε_var : ∫ ω, (ε 0 ω) ^ 2 ∂P = 1 / 100 := by
    have hcont : Continuous (fun x : ℝ ↦ x ^ 2) := by fun_prop
    rw [← integral_map (hε_meas 0).aemeasurable hcont.aestronglyMeasurable, (hε_law 0).map_eq]
    have hv := variance_fun_id_gaussianReal (μ := 0) (v := vNoise)
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
    have hvn : (vNoise : ℝ) = 1 / 100 := rfl
    simpa [μE0, hvn] using hv
  let f₀ : ℝ → ℝ := fun x ↦ x ^ 2 + x / 5
  let f₀' : ℝ → ℝ := fun x ↦ 2 * x + 1 / 5
  let f₀'' : ℝ → ℝ := fun _ ↦ 2
  have hf₀_mono : MonotoneOn f₀ (Set.Icc (0 : ℝ) 1) := fun x hx y hy hxy ↦ by
    dsimp only [f₀]
    nlinarith [hx.1, hy.1]
  have hf₀_cont : ContinuousOn f₀ (Set.Icc (0 : ℝ) 1) := by dsimp [f₀]; fun_prop
  have hf₀_deriv : ∀ x ∈ Set.univ, HasDerivAt f₀ (f₀' x) x := fun x _ ↦ by
    have hd := (hasDerivAt_pow 2 x).add ((hasDerivAt_id x).div_const 5)
    have heq : (↑2 : ℝ) * x ^ (2 - 1) + 1 / 5 = f₀' x := by dsimp [f₀']; norm_num
    exact heq ▸ hd
  have hf₀'_deriv : ∀ x ∈ Set.univ, HasDerivAt f₀' (f₀'' x) x := fun x _ ↦ by
    have hd := ((hasDerivAt_id x).const_mul 2).add_const (1 / 5 : ℝ)
    have heq : (2 : ℝ) * 1 = f₀'' x := by dsimp [f₀'']; ring
    exact heq ▸ hd
  have hbias_ex1 : asympBias triweightKernel (f₀'' (1 / 2)) (1 / 2) = 1 / 36 := by
    rw [asympBias_eq, integral_sq_mul_triweightKernel]; dsimp [f₀'']; norm_num
  have hvar_ex1 : asympVar triweightKernel (1 / 100) ((fun _ : ℝ ↦ (1 : ℝ)) (1 / 2)) (1 / 2) =
      7 / 429 := by
    rw [asympVar_eq, integral_triweightKernel_sq]; norm_num
  let h : ℕ → ℝ := fun n ↦ if n = 0 then 1 else (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 5 : ℝ))
  let h₀ : ℕ → ℝ := fun n ↦ if n = 0 then 1 else (7 / 10 : ℝ) * (n : ℝ) ^ (-(1 / 9 : ℝ))
  have hh_pos_all : ∀ n, 0 < h n := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [h]
    · simp only [h, hn.ne', ↓reduceIte]; positivity
  have hh₀_pos_all : ∀ n, 0 < h₀ n := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [h₀]
    · simp only [h₀, hn.ne', ↓reduceIte]; positivity
  have hh_asymp : Tendsto (fun n : ℕ ↦ h n / ((1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 5 : ℝ))))
      atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hden : (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 5 : ℝ)) ≠ 0 := by positivity
    simp only [h, hn.ne', ↓reduceIte, div_self hden]
  have hh₀_asymp : Tendsto (fun n : ℕ ↦ h₀ n / ((7 / 10 : ℝ) * (n : ℝ) ^ (-(1 / 9 : ℝ))))
      atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hden : (7 / 10 : ℝ) * (n : ℝ) ^ (-(1 / 9 : ℝ)) ≠ 0 := by positivity
    simp only [h₀, hn.ne', ↓reduceIte, div_self hden]
  let vEx1 : ℝ≥0 := ⟨7 / 429, by norm_num⟩
  have : IsProbabilityMeasure (gaussianReal (1 / 36) vEx1) :=
    instIsProbabilityMeasureGaussianReal (1 / 36) vEx1
  have hvNoise_pos : (0 : ℝ≥0) < vNoise := by exact_mod_cast (by norm_num : (0 : ℝ) < 1 / 100)
  have hclt_raw := tendstoInDistribution_slse isSmoothSymmKernel_triweightKernel
    hvNoise_pos (by norm_num : (0 : ℝ) < 1 / 100)
    hX_meas hε_meas hX_indep hε_indep hε_ident hXε_indep
    continuousOn_const (fun _ _ ↦ zero_lt_one)
    (fun u _ ↦ by simpa using hasDerivAt_const u (1 : ℝ))
    (by rw [deriv_const']; exact continuousOn_const)
    (M_g' := 0) (fun u _ ↦ by simp) hX_map hε_sub hε_mean hε_var hf₀_mono hf₀_cont
    (t := 1 / 2) (c := 1 / 2) (c₀ := 7 / 10)
    ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    Filter.univ_mem hf₀_deriv hf₀'_deriv continuousOn_const
    (by dsimp [f₀']; norm_num) (by dsimp [f₀'']; norm_num)
    hh_pos_all hh_asymp hh₀_asymp
    (by
      have hv_eq : (⟨asympVar triweightKernel (1 / 100) ((fun _ : ℝ ↦ (1 : ℝ)) (1 / 2)) (1 / 2),
          (mul_pos (div_pos (by norm_num) (mul_pos (by norm_num) zero_lt_one))
            isSmoothSymmKernel_triweightKernel.integral_sq_pos).le⟩ : ℝ≥0) = vEx1 := by
        ext; exact hvar_ex1
      rw [hbias_ex1, hv_eq]
      exact hasLaw_id_self (gaussianReal (1 / 36) vEx1))
  have hvar_raw := tendsto_slseResidualVar_ae isSmoothSymmKernel_triweightKernel
    hvNoise_pos hX_meas hε_meas hX_indep hε_indep hε_ident hXε_indep
    continuousOn_const (fun _ _ ↦ zero_lt_one) hX_map hε_sub hf₀_mono hf₀_cont
    (by norm_num : (0 : ℝ) < 7 / 10) hh₀_asymp
  rw [hε_var, hε_mean, show (1 / 100 : ℝ) - 0 ^ 2 = 1 / 100 by norm_num] at hvar_raw
  refine ⟨Ω, inferInstance, P, inferInstance, X, ε, ?_, ?_⟩
  · refine tendstoInDistribution_congr_eventually (P'' := gaussianReal (1 / 36) vEx1) hclt_raw
      (fun n ↦ by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · exact (aemeasurable_const (b := (0 : ℝ))).congr (.of_forall fun _ ↦ by norm_num)
        · refine ((aemeasurable_slse_eval isSmoothSymmKernel_triweightKernel hX_meas hε_meas
              hf₀_mono
              (fun i ↦ by
                have h0 : (P.map (X i)) (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
                  rw [hX_map i, withDensity_apply _ measurableSet_Icc.compl]
                  refine setLIntegral_eq_zero measurableSet_Icc.compl fun u hu ↦ ?_
                  simp [Set.indicator_of_notMem hu]
                rw [ae_iff]
                simpa [Set.preimage] using
                  (Measure.map_apply (hX_meas i) measurableSet_Icc.compl).symm.trans h0)
              (by positivity) _ (1 / 2) n).sub_const _).const_mul _)
      ?_ aemeasurable_id rfl
    filter_upwards [eventually_gt_atTop 0] with n hn
    filter_upwards with ω
    simp [h, h₀, hn.ne', f₀]
  · filter_upwards [hvar_raw] with ω hω
    refine hω.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [h₀, hn.ne', ↓reduceIte, f₀]

end Example1Witness

end Papers.arxiv_2303_17988
