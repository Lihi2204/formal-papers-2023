module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donatas Surgailis, "Scaling transition for
   singular linear random fields on $\mathbb{Z}^2$: spectral approach", arXiv:2301.02015,
   https://arxiv.org/abs/2301.02015. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2301.02015/README.md.
-/

public import Papers.arxiv_2301_02015.SpectralLimits

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.MeasureTheory.Function.TendstoInDistribution

/-!
# Finite-Dimensional Distribution Uniqueness up to Scaling Constants

Establishes convergence-of-types uniqueness of FDD scaling limits toward non-degenerate centered
Gaussian processes (used for the absence of scaling transition in Theorem 4) and eventual
non-vanishing of normalizing sequences for non-trivial FDD limits.

## Main declarations
- `eventually_ne_zero_of_tendstoFDD_nontrivial`: if $(d(\lambda))^{-1} Y_\lambda \to V$ in FDD
  with $V$ non-trivial, then $d(\lambda) \ne 0$ eventually.
- `eqFDD_of_tendstoFDD_gaussian`: convergence of types up to a positive constant $a > 0$ for FDD
  limits toward a centered Gaussian process with positive coordinate variances.

## Source correspondence
- `arxiv_surgailis_2023_01.tex`: Definition 1,
  Eq. (2.1), Theorem 4 (absence of scaling transition).
-/

public section

namespace Papers.arxiv_2301_02015

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

section FDDUniqueness

/-- If normalized variables $(d(\lambda))^{-1} Y_\lambda$ converge in FDD to a non-trivial field
$V$, then $d(\lambda) \ne 0$ eventually as $\lambda \to \infty$. -/
theorem eventually_ne_zero_of_tendstoFDD_nontrivial {Ω Ω' : Type*}
    {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : ℝ → PosQuad → Ω → ℝ} {d : ℝ → ℝ} {V : PosQuad → Ω' → ℝ}
    (hT : TendstoFDD (fun lam x ω ↦ (d lam)⁻¹ * Y lam x ω) P V P')
    (hV_nt : IsNontrivialRF V P') :
    ∀ᶠ lam in atTop, d lam ≠ 0 := by
  by_contra hnot
  have hfreq : ∃ᶠ lam in atTop, d lam = 0 := by
    simpa only [Filter.not_eventually, not_not] using hnot
  obtain ⟨x, hx⟩ := hV_nt
  let hbase := (hT {x}).continuous_comp (continuous_apply ⟨x, Finset.mem_singleton_self x⟩)
  let fP : ℝ → ProbabilityMeasure ℝ := fun lam ↦
    ⟨P.map fun ω ↦ (d lam)⁻¹ * Y lam x ω,
      (Measure.isProbabilityMeasure_map_iff (hbase.forall_aemeasurable lam)).mpr inferInstance⟩
  let pV : ProbabilityMeasure ℝ := ⟨P'.map (V x), inferInstance⟩
  let p0 : ProbabilityMeasure ℝ := ⟨Measure.dirac 0, inferInstance⟩
  have hev : Tendsto fP atTop (𝓝 pV) := by
    have htd : TendstoInDistribution (fun lam ω ↦ (d lam)⁻¹ * Y lam x ω) atTop (V x)
        (fun _ ↦ P) P' :=
      hbase.congr' hbase.forall_aemeasurable
        (.of_forall fun lam ↦ .of_forall fun ω ↦ by simp [Finset.restrict_def])
        (.of_forall fun ω' ↦ by simp [Finset.restrict_def])
    exact htd.tendsto
  let F : Filter ℝ := atTop ⊓ Filter.principal {lam | d lam = 0}
  have hF_ne : F.NeBot := Filter.inf_principal_neBot_iff.mpr fun s hs ↦ by
    obtain ⟨a, ha, has⟩ := (hfreq.and_eventually hs).exists
    exact ⟨a, has, ha⟩
  have hF1 : Tendsto fP F (𝓝 pV) := hev.mono_left inf_le_left
  have hF2 : Tendsto fP F (𝓝 p0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [inf_le_right (b := Filter.principal {lam | d lam = 0})
      (Filter.mem_principal_self _)] with lam hlam
    refine Subtype.ext ?_
    dsimp only [fP, p0]
    simp [hlam, Measure.map_const]
  have heq : pV = p0 := tendsto_nhds_unique hF1 hF2
  exact hx (congrArg ProbabilityMeasure.toMeasure heq)

private lemma extraction_subseq_nat {r : ℕ → ℝ} (h : ∀ M : ℝ, ∃ᶠ n in atTop, M < |r n|) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : ℕ, ((k : ℝ) + 1) < |r (φ k)| := by
  have hstep : ∀ k : ℕ, ∀ m : ℕ, ∃ n > m, ((k : ℝ) + 1) < |r n| := fun k m ↦ by
    obtain ⟨n, hr, hn_gt⟩ := ((h ((k : ℝ) + 1)).and_eventually (eventually_gt_atTop m)).exists
    exact ⟨n, hn_gt, hr⟩
  choose F hF_gt hF_lt using hstep
  let φ : ℕ → ℕ := Nat.rec (F 0 0) fun k prev ↦ F (k + 1) prev
  refine ⟨φ, strictMono_nat_of_lt_succ fun k ↦ hF_gt (k + 1) (φ k), fun k ↦ ?_⟩
  cases k with
  | zero => exact hF_lt 0 0
  | succ k => exact hF_lt (k + 1) (φ k)

private lemma extraction_subseq_nat_lt {r : ℕ → ℝ}
    (h : ∀ δ : ℝ, 0 < δ → ∃ᶠ n in atTop, |r n| < δ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : ℕ, |r (φ k)| < ((k : ℝ) + 1)⁻¹ := by
  have hstep : ∀ k : ℕ, ∀ m : ℕ, ∃ n > m, |r n| < ((k : ℝ) + 1)⁻¹ := fun k m ↦ by
    obtain ⟨n, hr, hn_gt⟩ := ((h ((k : ℝ) + 1)⁻¹ (by positivity)).and_eventually
      (eventually_gt_atTop m)).exists
    exact ⟨n, hn_gt, hr⟩
  choose F hF_gt hF_lt using hstep
  let φ : ℕ → ℕ := Nat.rec (F 0 0) fun k prev ↦ F (k + 1) prev
  refine ⟨φ, strictMono_nat_of_lt_succ fun k ↦ hF_gt (k + 1) (φ k), fun k ↦ ?_⟩
  cases k with
  | zero => exact hF_lt 0 0
  | succ k => exact hF_lt (k + 1) (φ k)

private lemma hasLaw_neg_of_centered_gaussian {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {V : PosQuad → Ω' → ℝ}
    (hV_meas : ∀ x, Measurable (V x)) (hV_gp : IsGaussianProcess V P')
    (hV_mean : ∀ x, ∫ ω', V x ω' ∂P' = 0) :
    EqFDD (fun x ω' ↦ -V x ω') P' V P' := by
  let K : PosQuad → PosQuad → ℝ := fun x y ↦ cov[V x, V y; P']
  have hK : IsCovarianceKernel K :=
    isCovarianceKernel_covariance P' fun x ↦ (hV_gp.hasGaussianLaw_eval x).memLp_two
  have hVneg_gp : IsGaussianProcess (fun x ω' ↦ -V x ω') P' := by
    simpa using hV_gp.smul (fun _ ↦ (-1 : ℝ))
  have hVneg_meas : ∀ x, Measurable (fun ω' ↦ -V x ω') := fun x ↦ (hV_meas x).neg
  have hVneg_mean : ∀ x, ∫ ω', -V x ω' ∂P' = 0 := fun x ↦ by
    rw [integral_neg, hV_mean x, neg_zero]
  have hVneg_cov : ∀ x y, cov[fun ω' ↦ -V x ω', fun ω' ↦ -V y ω'; P'] = K x y := fun x y ↦ by
    change cov[-(V x), -(V y); P'] = K x y
    simp only [K, covariance_neg_left, covariance_neg_right, neg_neg]
  have h1 := (map_eq_gaussianProcessLaw_of_isGaussianProcess hVneg_meas hVneg_gp hVneg_mean
    hVneg_cov).2
  have h2 := (map_eq_gaussianProcessLaw_of_isGaussianProcess hV_meas hV_gp hV_mean
    fun _ _ ↦ rfl).2
  have hmap : P'.map (fun ω' x ↦ -V x ω') = P'.map (fun ω' x ↦ V x ω') := by
    rw [h1, h2]
  intro I
  have heq := congrArg (Measure.map I.restrict) hmap
  rwa [Measure.map_map (Finset.measurable_restrict I) (measurable_pi_iff.mpr hVneg_meas),
    Measure.map_map (Finset.measurable_restrict I) (measurable_pi_iff.mpr hV_meas)] at heq

/-- Convergence of types for FDD limits toward a non-degenerate centered Gaussian process:
if $(d_1(\lambda))^{-1} Y_\lambda \stackrel{\mathrm{fdd}}{\to} V_1$ and
$(d_2(\lambda))^{-1} Y_\lambda \stackrel{\mathrm{fdd}}{\to} V_2$ where $V_1$ is centered Gaussian
with positive coordinate variances and $V_2$ is non-trivial, then $V_2 \stackrel{\mathrm{fdd}}{=}
a V_1$ for some $a > 0$. -/
theorem eqFDD_of_tendstoFDD_gaussian {Ω Ω₁ Ω₂ : Type*}
    {mΩ : MeasurableSpace Ω} {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {Y : ℝ → PosQuad → Ω → ℝ} {d₁ d₂ : ℝ → ℝ}
    {V₁ : PosQuad → Ω₁ → ℝ} {V₂ : PosQuad → Ω₂ → ℝ}
    (hT₁ : TendstoFDD (fun lam x ω ↦ (d₁ lam)⁻¹ * Y lam x ω) P V₁ P₁)
    (hT₂ : TendstoFDD (fun lam x ω ↦ (d₂ lam)⁻¹ * Y lam x ω) P V₂ P₂)
    (hV₁_meas : ∀ x, Measurable (V₁ x)) (hV₁_gp : IsGaussianProcess V₁ P₁)
    (hV₁_mean : ∀ x, ∫ ω, V₁ x ω ∂P₁ = 0) (hV₁_pos : ∀ x, 0 < Var[V₁ x; P₁])
    (hV₂_nt : IsNontrivialRF V₂ P₂) :
    ∃ a : ℝ, 0 < a ∧ EqFDD V₂ P₂ (fun x ω ↦ a * V₁ x ω) P₁ := by
  have hV₁_nt : IsNontrivialRF V₁ P₁ := by
    let x₀ : PosQuad := mkPosQuad 1 1 zero_lt_one zero_lt_one
    refine ⟨x₀, ?_⟩
    rw [(hV₁_gp.hasGaussianLaw_eval x₀).map_eq_gaussianReal, hV₁_mean x₀,
      ← gaussianReal_zero_var 0, ne_eq, gaussianReal_ext_iff]
    rintro ⟨_, hv⟩
    exact (hV₁_pos x₀).not_ge (Real.toNNReal_eq_zero.mp hv)
  have hd₁ : ∀ᶠ lam in atTop, d₁ lam ≠ 0 := eventually_ne_zero_of_tendstoFDD_nontrivial hT₁ hV₁_nt
  have hd₂ : ∀ᶠ lam in atTop, d₂ lam ≠ 0 := eventually_ne_zero_of_tendstoFDD_nontrivial hT₂ hV₂_nt
  obtain ⟨x₁, hx₁_nt⟩ := hV₂_nt
  let v₁ : ℝ≥0 := (Var[V₁ x₁; P₁]).toNNReal
  have hv₁_pos : 0 < (v₁ : ℝ) := by
    dsimp only [v₁]; rw [Real.coe_toNNReal _ (variance_nonneg _ _)]; exact hV₁_pos x₁
  have hv₁_ne : v₁ ≠ 0 := NNReal.coe_ne_zero.mp hv₁_pos.ne'
  have hV₁x_law : HasLaw (V₁ x₁) (gaussianReal 0 v₁) P₁ :=
    ⟨(hV₁_meas x₁).aemeasurable, by
      rw [(hV₁_gp.hasGaussianLaw_eval x₁).map_eq_gaussianReal, hV₁_mean x₁]⟩
  let lamSeq : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hlamSeq : Tendsto lamSeq atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  let X₁ : ℕ → Ω → ℝ := fun n ω ↦ (d₁ (lamSeq n))⁻¹ * Y (lamSeq n) x₁ ω
  let X₂ : ℕ → Ω → ℝ := fun n ω ↦ (d₂ (lamSeq n))⁻¹ * Y (lamSeq n) x₁ ω
  let r : ℕ → ℝ := fun n ↦ d₂ (lamSeq n) / d₁ (lamSeq n)
  have hr_ne : ∀ᶠ n in atTop, d₁ (lamSeq n) ≠ 0 ∧ d₂ (lamSeq n) ≠ 0 :=
    (hlamSeq.eventually hd₁).and (hlamSeq.eventually hd₂)
  have hX₁_td : TendstoInDistribution X₁ atTop (V₁ x₁) (fun _ ↦ P) P₁ := by
    have hbase := ((hT₁ {x₁}).continuous_comp
      (continuous_apply ⟨x₁, Finset.mem_singleton_self x₁⟩)).comp_tendsto hlamSeq
    exact hbase.congr' (fun k ↦ hbase.forall_aemeasurable k)
      (.of_forall fun k ↦ .of_forall fun ω ↦ by simp [Finset.restrict_def, X₁])
      (.of_forall fun ω' ↦ by simp [Finset.restrict_def])
  have hX₂_td : TendstoInDistribution X₂ atTop (V₂ x₁) (fun _ ↦ P) P₂ := by
    have hbase := ((hT₂ {x₁}).continuous_comp
      (continuous_apply ⟨x₁, Finset.mem_singleton_self x₁⟩)).comp_tendsto hlamSeq
    exact hbase.congr' (fun k ↦ hbase.forall_aemeasurable k)
      (.of_forall fun k ↦ .of_forall fun ω ↦ by simp [Finset.restrict_def, X₂])
      (.of_forall fun ω' ↦ by simp [Finset.restrict_def])
  have hr_bdd_above : ∃ R > 0, ∀ᶠ n in atTop, |r n| ≤ R := by
    by_contra hnot
    have hfreq : ∀ M : ℝ, ∃ᶠ n in atTop, M < |r n| := fun M ↦ by
      by_contra hnot_f
      have hev : ∀ᶠ n in atTop, |r n| ≤ M := by
        simpa [Filter.not_eventually] using hnot_f
      exact hnot ⟨max M 1, by positivity, hev.mono fun n hn ↦ hn.trans (le_max_left _ _)⟩
    obtain ⟨φ, hφ_mono, hφ_gt⟩ := extraction_subseq_nat hfreq
    have h_meas_zero : TendstoInMeasure P (fun k ↦ X₂ (φ k)) atTop (fun _ ↦ (0 : ℝ)) := by
      rw [tendstoInMeasure_iff_measureReal_norm]
      intro ε hε
      rw [Metric.tendsto_atTop]
      intro η hη
      have hcdf_top := (tendsto_cdf_atTop (μ := gaussianReal 0 v₁)).eventually
        (eventually_gt_nhds (by linarith : 1 - η / 3 < 1))
      have hcdf_bot := (tendsto_cdf_atBot (μ := gaussianReal 0 v₁)).eventually
        (eventually_lt_nhds (by positivity : 0 < η / 3))
      obtain ⟨M, hM1, hM_top, hM_bot⟩ :=
        ((eventually_ge_atTop (1 : ℝ)).and
          (hcdf_top.and (tendsto_neg_atTop_atBot.eventually hcdf_bot))).exists
      have hpolya := (tendstoInDistribution_iff_tendsto_sSup_abs_cdf_gaussianReal_sub hv₁_ne
        (fun k ↦ hX₁_td.forall_aemeasurable (φ k)) hV₁x_law).mp ⟨fun k ↦
          hX₁_td.forall_aemeasurable (φ k), hX₁_td.aemeasurable_limit,
          hX₁_td.tendsto.comp hφ_mono.tendsto_atTop⟩
      obtain ⟨K₁, hK₁⟩ := (Metric.tendsto_atTop.mp hpolya) (η / 6) (by positivity)
      obtain ⟨K₂, hK₂⟩ := exists_nat_gt ((M + 1) / ε)
      obtain ⟨K₃, hK₃⟩ := (hφ_mono.tendsto_atTop.eventually hr_ne).exists_forall_of_atTop
      refine ⟨max K₁ (max K₂ K₃), fun k hk ↦ ?_⟩
      have hk1 : K₁ ≤ k := le_trans (le_max_left _ _) hk
      have hk2 : K₂ ≤ k := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hk)
      have hk3 : K₃ ≤ k := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk)
      obtain ⟨hd1, hd2⟩ := hK₃ k hk3
      have hMeps : M + 1 ≤ ε * |r (φ k)| := by
        have hlt : (M + 1) / ε < (k : ℝ) + 1 :=
          lt_of_lt_of_le hK₂ (by exact_mod_cast Nat.le_succ_of_le hk2)
        exact ((div_lt_iff₀ hε).mp (lt_trans hlt (hφ_gt k))).le.trans_eq (mul_comm _ _)
      have hsub : {ω | ε ≤ ‖X₂ (φ k) ω - 0‖} ⊆ {ω | M + 1 ≤ |X₁ (φ k) ω|} := fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs] at hω
        have hrel : X₁ (φ k) ω = r (φ k) * X₂ (φ k) ω := by
          dsimp only [X₁, X₂, r]; field_simp [hd1, hd2]
        rw [Set.mem_ofPred_eq, hrel, abs_mul, mul_comm]
        exact hMeps.trans (mul_le_mul_of_nonneg_right hω (abs_nonneg _))
      have hsplit : {ω | M + 1 ≤ |X₁ (φ k) ω|} ⊆
          {ω | X₁ (φ k) ω ≤ -M} ∪ {ω | M < X₁ (φ k) ω} := fun ω hω ↦ by
        simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
        rcases le_or_gt 0 (X₁ (φ k) ω) with h | h
        · exact Or.inr (by rw [abs_of_nonneg h] at hω; linarith)
        · exact Or.inl (by rw [abs_of_neg h] at hω; linarith)
      have hle_split : P.real {ω | M + 1 ≤ |X₁ (φ k) ω|} ≤
          P.real {ω | X₁ (φ k) ω ≤ -M} + (1 - P.real {ω | X₁ (φ k) ω ≤ M}) := by
        have hcompl : P.real {ω | M < X₁ (φ k) ω} = 1 - P.real {ω | X₁ (φ k) ω ≤ M} := by
          rw [show {ω | M < X₁ (φ k) ω} = {ω | X₁ (φ k) ω ≤ M}ᶜ from by ext; simp [not_le],
            measureReal_compl₀ (nullMeasurableSet_le (hX₁_td.forall_aemeasurable (φ k))
              aemeasurable_const), probReal_univ]
        refine (measureReal_mono hsplit).trans ((measureReal_union_le _ _).trans_eq ?_)
        rw [hcompl]
      have hsup_lt := hK₁ k hk1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sSup_nonneg fun _ hy ↦ by
        rcases hy with ⟨_, rfl⟩; exact abs_nonneg _)] at hsup_lt
      have hbdd : BddAbove (Set.range fun t : ℝ ↦
          |P.real {ω | X₁ (φ k) ω ≤ t} - (cdf (gaussianReal 0 v₁) t : ℝ)|) :=
        ⟨2, Set.forall_mem_range.mpr fun t ↦ abs_sub_le_iff.mpr
          ⟨by linarith [measureReal_le_one (μ := P) (s := {ω | X₁ (φ k) ω ≤ t}),
              cdf_nonneg (gaussianReal 0 v₁) t],
           by linarith [measureReal_nonneg (μ := P) (s := {ω | X₁ (φ k) ω ≤ t}),
              cdf_le_one (gaussianReal 0 v₁) t]⟩⟩
      have hcdf_diff : ∀ t : ℝ,
          |P.real {ω | X₁ (φ k) ω ≤ t} - (cdf (gaussianReal 0 v₁) t : ℝ)| < η / 6 := fun t ↦
        lt_of_le_of_lt (le_csSup hbdd ⟨t, rfl⟩) hsup_lt
      have ht1 : P.real {ω | X₁ (φ k) ω ≤ -M} < η / 3 + η / 6 := by
        linarith [(abs_lt.mp (hcdf_diff (-M))).2, hM_bot]
      have ht2 : 1 - P.real {ω | X₁ (φ k) ω ≤ M} < η / 3 + η / 6 := by
        linarith [(abs_lt.mp (hcdf_diff M)).1, hM_top]
      rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
      exact (measureReal_mono hsub).trans_lt (hle_split.trans_lt (by linarith))
    have hX₂_sub : TendstoInDistribution (fun k ↦ X₂ (φ k)) atTop (V₂ x₁) (fun _ ↦ P) P₂ :=
      ⟨fun k ↦ hX₂_td.forall_aemeasurable (φ k), hX₂_td.aemeasurable_limit,
        hX₂_td.tendsto.comp hφ_mono.tendsto_atTop⟩
    have h0_td : TendstoInDistribution (fun k ↦ X₂ (φ k)) atTop (fun _ : Ω ↦ (0 : ℝ))
        (fun _ ↦ P) P :=
      h_meas_zero.tendstoInDistribution_of_aemeasurable
        (fun k ↦ hX₂_td.forall_aemeasurable (φ k)) aemeasurable_const
    have heq_prob : (⟨P₂.map (V₂ x₁), inferInstance⟩ : ProbabilityMeasure ℝ) =
        (⟨P.map (fun _ : Ω ↦ (0 : ℝ)), inferInstance⟩ : ProbabilityMeasure ℝ) :=
      tendsto_nhds_unique (X := ProbabilityMeasure ℝ) hX₂_sub.tendsto h0_td.tendsto
    have hdirac : P₂.map (V₂ x₁) = Measure.dirac 0 := by
      simpa [Measure.map_const] using congrArg ProbabilityMeasure.toMeasure heq_prob
    exact hx₁_nt hdirac
  have hr_bdd_below : ∃ r₀ > 0, ∀ᶠ n in atTop, r₀ ≤ |r n| := by
    by_contra hnot
    have hfreq : ∀ δ : ℝ, 0 < δ → ∃ᶠ n in atTop, |r n| < δ := fun δ hδ ↦ by
      by_contra hnot_f
      have hev : ∀ᶠ n in atTop, δ ≤ |r n| := by
        simpa [Filter.not_eventually] using hnot_f
      exact hnot ⟨δ, hδ, hev⟩
    obtain ⟨φ, hφ_mono, hφ_lt⟩ := extraction_subseq_nat_lt hfreq
    have h_meas_zero : TendstoInMeasure P (fun k ↦ X₁ (φ k)) atTop (fun _ ↦ (0 : ℝ)) := by
      rw [tendstoInMeasure_iff_measureReal_norm]
      intro ε hε
      rw [Metric.tendsto_atTop]
      intro η hη
      have h_iInter : ⋂ M : ℕ, {ω' : Ω₂ | (M : ℝ) ≤ |V₂ x₁ ω'|} = ∅ := by
        ext ω'; simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall,
          Set.mem_ofPred_eq, not_le]
        exact exists_nat_gt |V₂ x₁ ω'|
      have hV2_abs_ae : AEMeasurable (fun ω' : Ω₂ ↦ |V₂ x₁ ω'|) P₂ :=
        continuous_abs.measurable.comp_aemeasurable hX₂_td.aemeasurable_limit
      have htend_tail : Tendsto (fun M : ℕ ↦ P₂ {ω' : Ω₂ | (M : ℝ) ≤ |V₂ x₁ ω'|})
          atTop (𝓝 0) := by
        have hm := tendsto_measure_iInter_atTop (μ := P₂)
          (fun M : ℕ ↦ nullMeasurableSet_le aemeasurable_const hV2_abs_ae)
          (fun m n hmn ω' hω ↦ le_trans (by exact_mod_cast hmn : (m : ℝ) ≤ (n : ℝ)) hω)
          ⟨0, ne_of_lt (measure_lt_top P₂ _)⟩
        simpa [Function.comp_def, h_iInter] using hm
      obtain ⟨M, hM⟩ := ENNReal.tendsto_atTop_zero.mp htend_tail (ENNReal.ofReal (η / 3))
        (ENNReal.ofReal_pos.mpr (by positivity))
      let F : ℝ → ℝ := fun t ↦ max 0 (min 1 (|t| - (M : ℝ)))
      have hF_lip : LipschitzWith 1 F := by
        have h1 : LipschitzWith 1 (fun t : ℝ ↦ |t| - (M : ℝ)) :=
          LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by
            simpa [Real.dist_eq, sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub t₁ t₂
        have h2 := (LipschitzWith.const 1).min h1
        have h3 := (LipschitzWith.const 0).max h2
        have hc : (max (0 : ℝ≥0) (max (0 : ℝ≥0) 1)) = 1 := by simp
        exact hc ▸ h3
      have hF_bdd : ∀ t₁ t₂ : ℝ, dist (F t₁) (F t₂) ≤ 1 := fun t₁ t₂ ↦ by
        rw [Real.dist_eq, abs_le]
        have h01 : ∀ s : ℝ, 0 ≤ F s ∧ F s ≤ 1 := fun s ↦ ⟨le_max_left _ _,
          max_le zero_le_one (min_le_left _ _)⟩
        exact ⟨by linarith [(h01 t₁).1, (h01 t₂).2], by linarith [(h01 t₁).2, (h01 t₂).1]⟩
      have hX₂_sub : TendstoInDistribution (fun k ↦ X₂ (φ k)) atTop (V₂ x₁) (fun _ ↦ P) P₂ :=
        ⟨fun k ↦ hX₂_td.forall_aemeasurable (φ k), hX₂_td.aemeasurable_limit,
          hX₂_td.tendsto.comp hφ_mono.tendsto_atTop⟩
      have hF_int_lim := (tendsto_iff_forall_lipschitz_integral_tendsto.mp hX₂_sub.tendsto)
        F ⟨1, hF_bdd⟩ ⟨1, hF_lip⟩
      have hP₂_F_le : ∫ t, F t ∂(P₂.map (V₂ x₁)) ≤ η / 3 := by
        rw [integral_map hX₂_td.aemeasurable_limit
          hF_lip.continuous.measurable.aestronglyMeasurable]
        let g₂ := hX₂_td.aemeasurable_limit.mk (V₂ x₁)
        have hg₂_meas : Measurable g₂ := hX₂_td.aemeasurable_limit.measurable_mk
        have hg₂_ae : V₂ x₁ =ᵐ[P₂] g₂ := hX₂_td.aemeasurable_limit.ae_eq_mk
        let S_M : Set Ω₂ := {ω' | (M : ℝ) ≤ |g₂ ω'|}
        have hS_M : MeasurableSet S_M :=
          measurableSet_le measurable_const (continuous_abs.measurable.comp hg₂_meas)
        have hle_ind : ∀ ω' : Ω₂, F (g₂ ω') ≤ S_M.indicator (fun _ ↦ (1 : ℝ)) ω' := fun ω' ↦ by
          by_cases hω : ω' ∈ S_M
          · rw [Set.indicator_of_mem hω]
            exact max_le zero_le_one (min_le_left _ _)
          · rw [Set.indicator_of_notMem hω]
            have hlt : |g₂ ω'| < (M : ℝ) := not_le.mp hω
            dsimp only [F]
            rw [max_eq_left (min_le_of_right_le (by linarith))]
        have hF_meas : AEStronglyMeasurable (fun ω' : Ω₂ ↦ F (g₂ ω')) P₂ :=
          (hF_lip.continuous.measurable.comp hg₂_meas).aestronglyMeasurable
        have hS_eq : P₂.real S_M = P₂.real {ω' : Ω₂ | (M : ℝ) ≤ |V₂ x₁ ω'|} := by
          simp only [Measure.real_def]
          congr 1
          refine measure_congr ?_
          filter_upwards [hg₂_ae] with ω' hω
          simp [S_M, hω]
        calc ∫ ω', F (V₂ x₁ ω') ∂P₂
            = ∫ ω', F (g₂ ω') ∂P₂ :=
              integral_congr_ae (hg₂_ae.mono fun ω' hω ↦ congrArg F hω)
          _ ≤ ∫ ω', S_M.indicator (fun _ ↦ (1 : ℝ)) ω' ∂P₂ := by
              refine integral_mono (Integrable.of_bound hF_meas 1 (.of_forall fun ω' ↦ by
                rw [Real.norm_of_nonneg (le_max_left _ _)]
                exact max_le zero_le_one (min_le_left _ _))) ?_ hle_ind
              exact (integrable_const (1 : ℝ)).indicator hS_M
          _ = P₂.real S_M := by
              rw [integral_indicator hS_M, setIntegral_const, smul_eq_mul, mul_one,
                Measure.real_def]
          _ = P₂.real {ω' : Ω₂ | (M : ℝ) ≤ |V₂ x₁ ω'|} := hS_eq
          _ ≤ η / 3 := by
              rw [Measure.real_def]
              exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hM M le_rfl)).trans_eq
                (ENNReal.toReal_ofReal (by positivity : 0 ≤ η / 3))
      obtain ⟨K₁, hK₁⟩ := (Metric.tendsto_atTop.mp hF_int_lim) (η / 3) (by positivity)
      obtain ⟨K₂, hK₂⟩ := exists_nat_gt (((M : ℝ) + 1) / ε)
      obtain ⟨K₃, hK₃⟩ := (hφ_mono.tendsto_atTop.eventually hr_ne).exists_forall_of_atTop
      refine ⟨max K₁ (max K₂ K₃), fun k hk ↦ ?_⟩
      have hk1 : K₁ ≤ k := le_trans (le_max_left _ _) hk
      have hk2 : K₂ ≤ k := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hk)
      have hk3 : K₃ ≤ k := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk)
      obtain ⟨hd1, hd2⟩ := hK₃ k hk3
      have h_ind_le : P.real {ω | ε ≤ ‖X₁ (φ k) ω - 0‖} ≤
          ∫ t, F t ∂(P.map (X₂ (φ k))) := by
        rw [integral_map (hX₂_td.forall_aemeasurable (φ k))
          hF_lip.continuous.measurable.aestronglyMeasurable]
        have h1_lt : (M : ℝ) + 1 < ε * ((k : ℝ) + 1) := by
          have hk1' : ((M : ℝ) + 1) / ε < (k : ℝ) + 1 :=
            lt_of_lt_of_le hK₂ (by exact_mod_cast Nat.le_succ_of_le hk2)
          simpa only [mul_comm] using (div_lt_iff₀ hε).mp hk1'
        have hlt_r : |r (φ k)| * ((M : ℝ) + 1) < ε := by
          have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          calc |r (φ k)| * ((M : ℝ) + 1)
              < ((k : ℝ) + 1)⁻¹ * ((M : ℝ) + 1) :=
                mul_lt_mul_of_pos_right (hφ_lt k) (by positivity)
            _ < ((k : ℝ) + 1)⁻¹ * (ε * ((k : ℝ) + 1)) :=
                mul_lt_mul_of_pos_left h1_lt (inv_pos.mpr hk_pos)
            _ = ε := by field_simp [hk_pos.ne']
        let gₖ := (hX₂_td.forall_aemeasurable (φ k)).mk (X₂ (φ k))
        have hgₖ_meas : Measurable gₖ := (hX₂_td.forall_aemeasurable (φ k)).measurable_mk
        have hgₖ_ae : X₂ (φ k) =ᵐ[P] gₖ := (hX₂_td.forall_aemeasurable (φ k)).ae_eq_mk
        let S_k : Set Ω := {ω | (M : ℝ) + 1 ≤ |gₖ ω|}
        have hS_k : MeasurableSet S_k :=
          measurableSet_le measurable_const (continuous_abs.measurable.comp hgₖ_meas)
        have hsub : {ω | ε ≤ ‖X₁ (φ k) ω - 0‖} ⊆ {ω | (M : ℝ) + 1 ≤ |X₂ (φ k) ω|} :=
            fun ω hω ↦ by
          simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs] at hω
          have hrel : X₁ (φ k) ω = r (φ k) * X₂ (φ k) ω := by
            dsimp only [X₁, X₂, r]; field_simp [hd1, hd2]
          rw [hrel, abs_mul] at hω
          dsimp only [Set.mem_ofPred_eq]
          by_contra hlt_M
          have : |r (φ k)| * |X₂ (φ k) ω| ≤ |r (φ k)| * ((M : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left (not_le.mp hlt_M).le (abs_nonneg _)
          linarith
        have hle_F : ∀ ω : Ω, S_k.indicator (fun _ ↦ (1 : ℝ)) ω ≤ F (gₖ ω) := fun ω ↦ by
          by_cases hω : ω ∈ S_k
          · rw [Set.indicator_of_mem hω]
            dsimp only [F]
            rw [min_eq_left (by linarith [show (M : ℝ) + 1 ≤ |gₖ ω| from hω]),
              max_eq_right zero_le_one]
          · rw [Set.indicator_of_notMem hω]; exact le_max_left _ _
        have hFk_meas : AEStronglyMeasurable (fun ω : Ω ↦ F (gₖ ω)) P :=
          (hF_lip.continuous.measurable.comp hgₖ_meas).aestronglyMeasurable
        have hS_eq_k : P.real {ω | (M : ℝ) + 1 ≤ |X₂ (φ k) ω|} = P.real S_k := by
          simp only [Measure.real_def]
          congr 1
          refine measure_congr ?_
          filter_upwards [hgₖ_ae] with ω hω
          simp [S_k, hω]
        calc P.real {ω | ε ≤ ‖X₁ (φ k) ω - 0‖}
            ≤ P.real {ω | (M : ℝ) + 1 ≤ |X₂ (φ k) ω|} := measureReal_mono hsub
          _ = P.real S_k := hS_eq_k
          _ = ∫ ω, S_k.indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
              rw [integral_indicator hS_k, setIntegral_const, smul_eq_mul, mul_one,
                Measure.real_def]
          _ ≤ ∫ ω, F (gₖ ω) ∂P :=
              integral_mono ((integrable_const (1 : ℝ)).indicator hS_k)
                (Integrable.of_bound hFk_meas 1 (.of_forall fun ω ↦ by
                  rw [Real.norm_of_nonneg (le_max_left _ _)]
                  exact max_le zero_le_one (min_le_left _ _))) hle_F
          _ = ∫ ω, F (X₂ (φ k) ω) ∂P :=
              integral_congr_ae (hgₖ_ae.symm.mono fun ω hω ↦ congrArg F hω)
      have hd_lt := hK₁ k hk1
      change dist (∫ t, F t ∂(P.map (X₂ (φ k)))) (∫ t, F t ∂(P₂.map (V₂ x₁))) < η / 3 at hd_lt
      rw [Real.dist_eq] at hd_lt
      rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
      linarith [(abs_lt.mp hd_lt).2]
    have hX₁_sub : TendstoInDistribution (fun k ↦ X₁ (φ k)) atTop (V₁ x₁) (fun _ ↦ P) P₁ :=
      ⟨fun k ↦ hX₁_td.forall_aemeasurable (φ k), hX₁_td.aemeasurable_limit,
        hX₁_td.tendsto.comp hφ_mono.tendsto_atTop⟩
    have h0_td : TendstoInDistribution (fun k ↦ X₁ (φ k)) atTop (fun _ : Ω ↦ (0 : ℝ))
        (fun _ ↦ P) P :=
      h_meas_zero.tendstoInDistribution_of_aemeasurable
        (fun k ↦ hX₁_td.forall_aemeasurable (φ k)) aemeasurable_const
    have heq_prob : (⟨P₁.map (V₁ x₁), inferInstance⟩ : ProbabilityMeasure ℝ) =
        (⟨P.map (fun _ : Ω ↦ (0 : ℝ)), inferInstance⟩ : ProbabilityMeasure ℝ) :=
      tendsto_nhds_unique (X := ProbabilityMeasure ℝ) hX₁_sub.tendsto h0_td.tendsto
    have hdirac : gaussianReal 0 v₁ = Measure.dirac 0 := by
      simpa [hV₁x_law.map_eq, Measure.map_const] using
        congrArg ProbabilityMeasure.toMeasure heq_prob
    rw [← gaussianReal_zero_var 0, gaussianReal_ext_iff] at hdirac
    exact hv₁_ne hdirac.2
  obtain ⟨R, hR_pos, hr_hi⟩ := hr_bdd_above
  obtain ⟨r₀, hr₀_pos, hr_lo⟩ := hr_bdd_below
  obtain ⟨c, hc_mem, φ, hφ_mono, hφ_lim⟩ := (isCompact_Icc (a := -R) (b := R)).tendsto_subseq'
    (x := r) (hr_hi.mono fun n hn ↦ abs_le.mp hn).frequently
  have hc_ne : c ≠ 0 := by
    have hr_ev : ∀ᶠ k in atTop, r₀ ≤ |r (φ k)| := hφ_mono.tendsto_atTop.eventually hr_lo
    have hc_abs : r₀ ≤ |c| := ge_of_tendsto (continuous_abs.tendsto c |>.comp hφ_lim) hr_ev
    exact abs_pos.mp (lt_of_lt_of_le hr₀_pos hc_abs)
  let a : ℝ := |c|⁻¹
  have ha_pos : 0 < a := inv_pos.mpr (abs_pos.mpr hc_ne)
  refine ⟨a, ha_pos, fun I ↦ ?_⟩
  have hT₁_sub : TendstoInDistribution
      (fun k ω ↦ I.restrict fun x ↦ (d₁ (lamSeq (φ k)))⁻¹ * Y (lamSeq (φ k)) x ω) atTop
      (fun ω₁ ↦ I.restrict (V₁ · ω₁)) (fun _ ↦ P) P₁ :=
    (hT₁ I).comp_tendsto (hlamSeq.comp hφ_mono.tendsto_atTop)
  have hT₂_sub : TendstoInDistribution
      (fun k ω ↦ I.restrict fun x ↦ (d₂ (lamSeq (φ k)))⁻¹ * Y (lamSeq (φ k)) x ω) atTop
      (fun ω₂ ↦ I.restrict (V₂ · ω₂)) (fun _ ↦ P) P₂ :=
    (hT₂ I).comp_tendsto (hlamSeq.comp hφ_mono.tendsto_atTop)
  have hinv_lim : Tendsto (fun k ↦ (r (φ k))⁻¹) atTop (𝓝 c⁻¹) := hφ_lim.inv₀ hc_ne
  have h_meas_r : TendstoInMeasure P (fun k (_ : Ω) ↦ (r (φ k))⁻¹) atTop (fun _ ↦ c⁻¹) := by
    rw [tendstoInMeasure_iff_measureReal_norm]
    intro ε hε
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hinv_lim (Metric.ball_mem_nhds c⁻¹ hε)] with k hk
    have hemp : {ω : Ω | ε ≤ ‖(r (φ k))⁻¹ - c⁻¹‖} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ (hω : ε ≤ ‖(r (φ k))⁻¹ - c⁻¹‖) ↦
        not_le.mpr (Metric.mem_ball.mp hk) (by simpa [Real.dist_eq] using hω)
    rw [hemp, measureReal_empty]
  have h_smul := hT₁_sub.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : (I → ℝ) × ℝ ↦ p.2 • p.1) (continuous_snd.smul continuous_fst)
    h_meas_r (fun _ ↦ aemeasurable_const)
  have h_congr : TendstoInDistribution
      (fun k ω ↦ I.restrict fun x ↦ (d₂ (lamSeq (φ k)))⁻¹ * Y (lamSeq (φ k)) x ω) atTop
      (fun ω₁ ↦ I.restrict fun x ↦ c⁻¹ * V₁ x ω₁) (fun _ ↦ P) P₁ := by
    refine h_smul.congr' hT₂_sub.forall_aemeasurable ?_
      (.of_forall fun ω' ↦ by ext i; simp [Finset.restrict_def])
    filter_upwards [hφ_mono.tendsto_atTop.eventually hr_ne] with k ⟨hd1, hd2⟩
    refine .of_forall fun ω ↦ ?_
    ext i
    simp only [Finset.restrict_def, Pi.smul_apply, smul_eq_mul, r]
    field_simp [hd1, hd2]
  have heq_c : (⟨P₂.map (fun ω ↦ I.restrict (V₂ · ω)), inferInstance⟩ :
      ProbabilityMeasure (I → ℝ)) =
      (⟨P₁.map (fun ω ↦ I.restrict fun x ↦ c⁻¹ * V₁ x ω), inferInstance⟩ :
      ProbabilityMeasure (I → ℝ)) :=
    tendsto_nhds_unique (X := ProbabilityMeasure (I → ℝ)) hT₂_sub.tendsto h_congr.tendsto
  have h_c_eq := congrArg ProbabilityMeasure.toMeasure heq_c
  change P₂.map (fun ω ↦ I.restrict (V₂ · ω)) =
    P₁.map (fun ω ↦ I.restrict fun x ↦ c⁻¹ * V₁ x ω) at h_c_eq
  rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
  · have hc_abs : c⁻¹ = -a := by
      dsimp only [a]; rw [abs_of_neg hc_neg, inv_neg, neg_neg]
    have h_symm := hasLaw_neg_of_centered_gaussian hV₁_meas hV₁_gp hV₁_mean I
    have ha_map : P₁.map (fun ω ↦ I.restrict fun x ↦ (-a) * V₁ x ω) =
        P₁.map (fun ω ↦ I.restrict fun x ↦ a * V₁ x ω) := by
      let S : (I → ℝ) → (I → ℝ) := fun f i ↦ a * f i
      have hS : Measurable S :=
        (continuous_pi fun _ ↦ continuous_const.mul (continuous_apply _)).measurable
      have hc1 : (fun ω ↦ I.restrict fun x ↦ (-a) * V₁ x ω) =
          S ∘ (fun ω ↦ I.restrict fun x ↦ -V₁ x ω) := by
        ext ω i; simp [S, Finset.restrict_def, mul_neg]
      have hc2 : (fun ω ↦ I.restrict fun x ↦ a * V₁ x ω) =
          S ∘ (fun ω ↦ I.restrict fun x ↦ V₁ x ω) := by
        ext ω i; simp [S, Finset.restrict_def]
      have hm_neg : Measurable (fun ω ↦ I.restrict fun x ↦ -V₁ x ω) :=
        measurable_pi_iff.mpr fun i ↦ (hV₁_meas i.1).neg
      have hm_pos : Measurable (fun ω ↦ I.restrict fun x ↦ V₁ x ω) :=
        measurable_pi_iff.mpr fun i ↦ hV₁_meas i.1
      rw [hc1, hc2, ← Measure.map_map hS hm_neg, ← Measure.map_map hS hm_pos, h_symm]
    rw [h_c_eq, hc_abs, ha_map]
  · have hc_abs : c⁻¹ = a := by
      dsimp only [a]; rw [abs_of_pos hc_pos]
    rw [hc_abs] at h_c_eq
    exact h_c_eq

end FDDUniqueness

end Papers.arxiv_2301_02015
