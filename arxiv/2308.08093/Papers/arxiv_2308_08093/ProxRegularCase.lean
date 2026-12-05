module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Guillermo Garrido, Emilio Vilches,
   "Catching-up Algorithm with Approximate Projections for Moreau's Sweeping Processes",
   arXiv:2308.08093, https://arxiv.org/abs/2308.08093. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08093.ProxRegularCauchy
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Prox-Regular Case: Theorem 2 and Remark 2

This module establishes the main convergence theorem and explicit convergence rate of Section 4 of
Juan Guillermo Garrido and Emilio Vilches,
*"Catching-up Algorithm with Approximate Projections for Moreau's Sweeping Processes"*
(`arXiv:2308.08093`), using only standard Lean axioms:

- `thm2_prox`: Theorem 2, uniform convergence of the catching-up algorithm
  to the unique absolutely continuous solution of the perturbed sweeping process.
- `remark2_rate_of_convergence`: Remark 2, explicit convergence rate `O(√ε_n + μ_n + √ε_n / μ_n)`
  in squared uniform norm for `L_C μ_n < ρ / 2`.
-/

namespace Papers.arxiv_2308_08093

open scoped ENNReal InnerProductSpace Pointwise
open Filter Metric Set Topology MeasureTheory PaperLib

public section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### Theorem 2 and Remark 2 (`Rate of convergence`) -/

/-- Theorem 2: in the uniformly `ρ`-prox-regular case under the one-sided
monotonicity assumption `\eqref{monotonicity}`, the catching-up sequence `(x_n)` converges
uniformly on `[0, T]` to the unique absolutely continuous solution `x` of the perturbed sweeping
process. -/
theorem thm2_prox [CompleteSpace H] {T ρ L_C L_h γ : ℝ} {C : ℝ → Set H}
    {F : ℝ → H → Set H} {h : H → ℝ} {f : ℝ → H → H} {ε : ℕ → ℝ} {k : ℝ → ℝ}
    {x₀ : H} {nodes : ℕ → ℕ → H}
    (hT : 0 < T) (hρ : 0 < ρ) (hC : IsHausdorffLipschitz T L_C C)
    (hC_prox : ∀ t ∈ Set.Icc (0 : ℝ) T,
      Optimization.IsUniformlyProxRegular (C t) (ENNReal.ofReal ρ))
    (hF : IsValidPerturbation T F) (hH1 : HypH1 T F)
    (hH2 : HypH2 T F h L_h) (hH3 : HypH3 T F γ f)
    (hε : IsAdmissibleTolerance T ε) (hx₀ : x₀ ∈ C 0)
    (hnodes : IsCatchingUpNodes T C f ε x₀ nodes)
    (hk_nn : ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ k t)
    (hk_int : IntervalIntegrable k volume 0 T)
    (hmono : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x x' : H, ∀ y ∈ F t x, ∀ y' ∈ F t x',
      ⟪y - y', x - x'⟫_ℝ ≤ k t * ‖x - x'‖ ^ 2) :
    ∃ x : ℝ → H,
      TendstoUniformlyOn (fun n ↦ catchingUpCurve T f nodes n) x atTop (Set.Icc (0 : ℝ) T) ∧
      IsPerturbedSweepingSol T C F x₀ x ∧
      ∀ y : ℝ → H, IsPerturbedSweepingSol T C F x₀ y → ∀ t ∈ Set.Icc (0 : ℝ) T, y t = x t := by
  obtain ⟨digamma, D, hdig_pos, hD_nn, hcauchy⟩ :=
    thm2_cauchy_estimate hT hρ hC hC_prox hH2 hH3 hε hx₀ hnodes hk_nn hk_int hmono
  obtain ⟨c, K₁, _, K₃, K₄, K₅, K₆, hc, hK₁, _, hK₃, hK₄, _, hK₆, hεc, _, hnode_h, hx_ii, _,
    _, hx_v, hx_delta, _, hinf_C, hx_ac, hx_deriv_bd⟩ :=
    thm1_constants hT hC hH2 hH3 hε hx₀ hnodes
  obtain ⟨vseq, hv_mem, hv_close, hv_ae⟩ :=
    exists_thm1_d_curve hT hC hH2 hH3 hε hx₀ hnodes
  obtain ⟨hLC_nn, hC_necl, _⟩ := isHausdorffLipschitz_iff.mp hC
  obtain ⟨hLh_nn, hh_nn, hh_lip, hH2_ae⟩ := hypH2_iff.mp hH2
  obtain ⟨hγ_pos, hf_approx, _⟩ := hypH3_iff.mp hH3
  have hμ_lim : Tendsto (fun n : ℕ ↦ stepSize T n) atTop (𝓝 0) := tendsto_stepSize_zero T
  obtain ⟨hratio_lim, hsqrt_lim⟩ := tendsto_sqrt_eps_and_ratio hT hε
  let r : ℕ → ℝ := fun n ↦ Real.sqrt (ε n) + stepSize T n + Real.sqrt (ε n) / stepSize T n
  have hr_lim : Tendsto r atTop (𝓝 0) := by
    have := (hsqrt_lim.add hμ_lim).add hratio_lim
    simpa [r] using this
  let E_exp : ℝ := Real.exp ((16 * digamma / ρ) * T + 4 * ∫ s in (0 : ℝ)..T, k s)
  have hE_pos : 0 < E_exp := Real.exp_pos _
  -- Uniform Cauchyness of `(catchingUpCurve T f nodes n)` on `[0, T]`
  have hunif_cauchy : ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        ‖catchingUpCurve T f nodes n t - catchingUpCurve T f nodes m t‖ < η := by
    intro η hη
    have hLC_ev : ∀ᶠ n in atTop, L_C * stepSize T n < ρ / 4 := by
      have hlim : Tendsto (fun n ↦ L_C * stepSize T n) atTop (𝓝 0) := by
        simpa using hμ_lim.const_mul L_C
      exact hlim (Iio_mem_nhds (by positivity))
    have hr_ev : ∀ᶠ n in atTop, D * (2 * r n) * E_exp < η ^ 2 := by
      have hlim : Tendsto (fun n ↦ D * (2 * r n) * E_exp) atTop (𝓝 0) := by
        simpa using ((hr_lim.const_mul 2).const_mul D).mul_const E_exp
      exact hlim (Iio_mem_nhds (sq_pos_of_pos hη))
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hLC_ev
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hr_ev
    refine ⟨max N₁ N₂, fun m hm n hn t ht ↦ ?_⟩
    have hmn_small : L_C * (stepSize T n + stepSize T m) < ρ / 2 := by
      have h1 := hN₁ n ((le_max_left N₁ N₂).trans hn)
      have h2 := hN₁ m ((le_max_left N₁ N₂).trans hm)
      linarith
    have hsq := hcauchy m n hmn_small t ht
    have hrm_le : D * (r n + r m) * E_exp < η ^ 2 := by
      have h1 := hN₂ n ((le_max_right N₁ N₂).trans hn)
      have h2 := hN₂ m ((le_max_right N₁ N₂).trans hm)
      rcases le_total (r n) (r m) with hle | hle
      · calc D * (r n + r m) * E_exp ≤ D * (2 * r m) * E_exp := by
              have : r n + r m ≤ 2 * r m := by linarith
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hD_nn) hE_pos.le
          _ < η ^ 2 := h2
      · calc D * (r n + r m) * E_exp ≤ D * (2 * r n) * E_exp := by
              have : r n + r m ≤ 2 * r n := by linarith
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hD_nn) hE_pos.le
          _ < η ^ 2 := h1
    have hlt_sq : ‖catchingUpCurve T f nodes n t - catchingUpCurve T f nodes m t‖ ^ 2 < η ^ 2 :=
      hsq.trans_lt hrm_le
    nlinarith [norm_nonneg (catchingUpCurve T f nodes n t - catchingUpCurve T f nodes m t)]
  have hpt_conv : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∃ y : H, Tendsto (fun n ↦ catchingUpCurve T f nodes n t) atTop (𝓝 y) := by
    intro t ht
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun η hη ↦ ?_)
    obtain ⟨N, hN⟩ := hunif_cauchy η hη
    exact ⟨N, fun n hn m hm ↦ by simpa [dist_eq_norm] using hN m hm n hn t ht⟩
  classical
  let x : ℝ → H := fun t ↦ if ht : t ∈ Set.Icc (0 : ℝ) T then (hpt_conv t ht).choose else 0
  have hx_pt : ∀ t ∈ Set.Icc (0 : ℝ) T,
      Tendsto (fun n ↦ catchingUpCurve T f nodes n t) atTop (𝓝 (x t)) := by
    intro t ht
    simp only [x, ht, ↓reduceDIte]
    exact (hpt_conv t ht).choose_spec
  have hx_unif :
      TendstoUniformlyOn (fun n ↦ catchingUpCurve T f nodes n) x atTop (Set.Icc (0 : ℝ) T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    obtain ⟨N, hN⟩ := hunif_cauchy (η / 2) (half_pos hη)
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn t ht ↦ ?_⟩
    have hlim_n :
        Tendsto (fun m ↦ ‖catchingUpCurve T f nodes n t - catchingUpCurve T f nodes m t‖)
          atTop (𝓝 ‖catchingUpCurve T f nodes n t - x t‖) :=
      (tendsto_const_nhds.sub (hx_pt t ht)).norm
    have hle : ‖catchingUpCurve T f nodes n t - x t‖ ≤ η / 2 :=
      le_of_tendsto hlim_n
        (Filter.eventually_atTop.mpr ⟨N, fun m hm ↦ (hN m hm n hn t ht).le⟩)
    rw [dist_eq_norm, norm_sub_rev]
    linarith
  -- Initial value `x 0 = x₀`
  have hx0 : x 0 = x₀ := by
    have hconst : ∀ n, catchingUpCurve T f nodes n 0 = x₀ := fun n ↦ by
      rw [← gridPoint_zero T n, catchingUpCurve_gridPoint hT f nodes n 0 (Nat.zero_le _),
        (isCatchingUpNodes_iff.mp hnodes n).1]
    have hlim := hx_pt 0 ⟨le_rfl, hT.le⟩
    simp_rw [hconst] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  -- Viability `x t ∈ C t` for all `t ∈ [0, T]`
  have hx_mem : ∀ t ∈ Set.Icc (0 : ℝ) T, x t ∈ C t := by
    intro t ht
    have hdist_lim : Tendsto (fun n ↦ Metric.infDist (catchingUpCurve T f nodes n t) (C t))
        atTop (𝓝 (Metric.infDist (x t) (C t))) :=
      (Metric.continuous_infDist_pt (C t)).continuousAt.tendsto.comp (hx_pt t ht)
    have hupper : Tendsto (fun n ↦ (K₅ + 2 * L_C) * stepSize T n + 2 * Real.sqrt (ε n))
        atTop (𝓝 0) := by
      simpa using (hμ_lim.const_mul (K₅ + 2 * L_C)).add (hsqrt_lim.const_mul 2)
    have hle0 : Metric.infDist (x t) (C t) ≤ 0 :=
      le_of_tendsto_of_tendsto' hdist_lim hupper (fun n ↦ hinf_C n t ht)
    have heq0 : Metric.infDist (x t) (C t) = 0 := le_antisymm hle0 Metric.infDist_nonneg
    exact ((hC_necl t ht).2.mem_iff_infDist_zero (hC_necl t ht).1).mpr heq0
  -- Mazur's lemma and AC regularity of `x`
  obtain ⟨hx_ac_lim, φ, hφ_mono, J, w, hJw, hmazur⟩ :=
    exists_mazur_ae_tendsto_of_ae_norm_le hT hK₆.le hx_ac hx_deriv_bd hx_pt
  -- Differential inclusion a.e. on `[0, T]` via Lemmas 2 and 3
  let κ₂ : ℝ := h x₀ + L_h * K₁ + Real.sqrt γ
  have hκ₂_pos : 0 < κ₂ := by
    have h1 : 0 ≤ h x₀ := hh_nn x₀
    have h2 : 0 ≤ L_h * K₁ := mul_nonneg hLh_nn hK₁.le
    have h3 : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ_pos
    dsimp only [κ₂]; linarith
  let κ₁ : ℝ := 4 * c + L_C + κ₂
  have hκ₁_pos : 0 < κ₁ := by dsimp only [κ₁]; linarith
  have hlam_le : ∀ n t, 0 ≤ thm1Lambda T L_C γ h f ε nodes n t / stepSize T n ∧
      thm1Lambda T L_C γ h f ε nodes n t / stepSize T n ≤ κ₁ := by
    intro n t
    have hμn : 0 < stepSize T n := stepSize_pos hT n
    rw [thm1Lambda_def, catchingUpCurve_deltaStep hT]
    have hh_le : h (nodes n (stepIndex T n t)) ≤ h x₀ + L_h * K₁ :=
      hnode_h n _ (Nat.le_succ_of_le (stepIndex_le T n t))
    have hh_n_nn : 0 ≤ h (nodes n (stepIndex T n t)) := hh_nn _
    have hrew : (4 * Real.sqrt (ε n) +
        (L_C + h (nodes n (stepIndex T n t)) + Real.sqrt γ) * stepSize T n) / stepSize T n =
        4 * (Real.sqrt (ε n) / stepSize T n) +
          (L_C + h (nodes n (stepIndex T n t)) + Real.sqrt γ) := by
      field_simp [hμn.ne']
    rw [hrew]
    refine ⟨by positivity, ?_⟩
    dsimp only [κ₁, κ₂]
    linarith [hεc n]
  have hf_ae_all : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) T),
      ∀ n : ℕ, ‖f t (catchingUpCurve T f nodes n (deltaStep T n t))‖ ≤ κ₂ := by
    rw [ae_all_iff]
    intro n
    have hall : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) T),
        ∀ j ∈ Finset.range (n + 1), ‖f t (nodes n j)‖ ≤ h (nodes n j) + Real.sqrt γ :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun j _ ↦ ae_norm_f_le hH2 hH3 (nodes n j)
    filter_upwards [hall] with t ht
    rw [catchingUpCurve_deltaStep hT]
    have hj := stepIndex_lt_succ T n t
    have h1 := ht _ (Finset.mem_range.mpr hj)
    have h2 := hnode_h n _ hj.le
    dsimp only [κ₂]; linarith
  have hv_ae_all : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) T),
      ∀ n : ℕ,
        ∃ u ∈ proximalSubdiff (fun y ↦ Metric.infDist y (C (thetaStep T n t))) (vseq n t),
        ∃ b ∈ Metric.closedBall (0 : H) 1,
          deriv (catchingUpCurve T f nodes n) t =
            -((thm1Lambda T L_C γ h f ε nodes n t / stepSize T n) • u) +
              f t (catchingUpCurve T f nodes n (deltaStep T n t)) +
              (3 * Real.sqrt (ε n) / stepSize T n) • b :=
    ae_all_iff.mpr hv_ae
  have hx_incl : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) T),
      deriv x t ∈ -(VariationalAnalysis.clarkeNormalCone (C t) (x t)) + F t (x t) := by
    filter_upwards [hmazur, hv_ae_all, hf_ae_all, hH2_ae, ae_restrict_mem measurableSet_Icc]
      with t ht_mazur ht_v ht_f ht_H2 ht_Icc
    -- Setup sets `A_seq k`, `B_seq k`, `A`, `B`
    let A_seq : ℕ → Set H := fun k ↦
      (-κ₁) • VariationalAnalysis.clarkeGradSubdiff
        (fun z ↦ Metric.infDist z (C (thetaStep T (φ k) t))) (vseq (φ k) t)
    let B_seq : ℕ → Set H := fun k ↦
      F t (catchingUpCurve T f nodes (φ k) (deltaStep T (φ k) t)) ∩ Metric.closedBall 0 κ₂
    let A : Set H :=
      (-κ₁) • VariationalAnalysis.clarkeGradSubdiff (fun z ↦ Metric.infDist z (C t)) (x t)
    let B : Set H := F t (x t) ∩ Metric.closedBall 0 κ₂
    -- Auxiliary properties of `(-κ₁) • ∂ d_S(z)`
    have hA_props : ∀ (S : Set H) (z : H),
        ((-κ₁) • VariationalAnalysis.clarkeGradSubdiff (fun y ↦ Metric.infDist y S) z).Nonempty ∧
        IsClosed ((-κ₁) • VariationalAnalysis.clarkeGradSubdiff (fun y ↦ Metric.infDist y S) z) ∧
        Convex ℝ ((-κ₁) • VariationalAnalysis.clarkeGradSubdiff (fun y ↦ Metric.infDist y S) z) ∧
        ∀ a ∈ (-κ₁) • VariationalAnalysis.clarkeGradSubdiff (fun y ↦ Metric.infDist y S) z,
          ‖a‖ ≤ κ₁ := by
      intro S z
      have hlip := isLocallyLipschitzWithAt_infDist S z
      have hne_c := hlip.nonempty_clarkeGradSubdiff
      have hcl_c := VariationalAnalysis.isClosed_clarkeGradSubdiff (fun y ↦ Metric.infDist y S) z
      have hcv_c := VariationalAnalysis.convex_clarkeGradSubdiff (fun y ↦ Metric.infDist y S) z
      have hne0 : (-κ₁ : ℝ) ≠ 0 := by linarith
      refine ⟨hne_c.smul_set, ?_, hcv_c.smul (-κ₁), fun a ha ↦ ?_⟩
      · exact (Homeomorph.smulOfNeZero (-κ₁) hne0).isClosed_image.mpr hcl_c
      · rcases Set.mem_smul_set.mp ha with ⟨g, hg, rfl⟩
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hκ₁_pos]
        have hg1 := hlip.norm_le_of_mem_clarkeGradSubdiff hg
        nlinarith
    have hB_seq_props : ∀ k, (B_seq k).Nonempty ∧ IsClosed (B_seq k) ∧ Convex ℝ (B_seq k) := by
      intro k
      have hF_k := isValidPerturbation_iff.mp hF t ht_Icc
        (catchingUpCurve T f nodes (φ k) (deltaStep T (φ k) t))
      refine ⟨⟨f t (catchingUpCurve T f nodes (φ k) (deltaStep T (φ k) t)),
          (mem_approxProjSet_iff.mp (hf_approx t ht_Icc _)).1,
          by simpa [Metric.mem_closedBall, dist_zero_right] using ht_f (φ k)⟩,
        hF_k.2.1.inter Metric.isClosed_closedBall,
        hF_k.2.2.inter (convex_closedBall 0 κ₂)⟩
    have hx_sub_x0 : ‖x t - x₀‖ ≤ K₁ := by
      have hθ_lim : Tendsto (fun n ↦ catchingUpCurve T f nodes n (thetaStep T n t))
          atTop (𝓝 (x t)) := by
        have hdiff : Tendsto (fun n ↦ catchingUpCurve T f nodes n (thetaStep T n t) -
            catchingUpCurve T f nodes n t) atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
            (by simpa using (hμ_lim.const_mul K₄).add (hsqrt_lim.const_mul 2))
          rw [norm_sub_rev]
          exact hx_v n t ht_Icc
        simpa using hdiff.add (hx_pt t ht_Icc)
      exact le_of_tendsto (hθ_lim.sub tendsto_const_nhds).norm
        (Eventually.of_forall fun n ↦ hx_ii n t ht_Icc)
    have hB_props : B.Nonempty ∧ IsClosed B ∧ Convex ℝ B := by
      have hF_x := isValidPerturbation_iff.mp hF t ht_Icc (x t)
      have hh_x : h (x t) ≤ h x₀ + L_h * K₁ := by
        have h1 := (le_abs_self (h (x t) - h x₀)).trans (hh_lip (x t) x₀)
        have h2 := mul_le_mul_of_nonneg_left hx_sub_x0 hLh_nn
        linarith
      have hfx_norm : ‖f t (x t)‖ ≤ κ₂ := by
        have h1 := norm_sub_le_of_mem_approxProjSet hγ_pos.le (hf_approx t ht_Icc (x t))
        rw [zero_sub, norm_neg] at h1
        have h2 := ht_H2 (x t)
        dsimp only [κ₂]; linarith
      refine ⟨⟨f t (x t), (mem_approxProjSet_iff.mp (hf_approx t ht_Icc (x t))).1,
          by simpa [Metric.mem_closedBall, dist_zero_right] using hfx_norm⟩,
        hF_x.2.1.inter Metric.isClosed_closedBall,
        hF_x.2.2.inter (convex_closedBall 0 κ₂)⟩
    -- Define `G : ℝ → Set H` for Lemma 3 using `xseq k = 1 / (k + 1) → 0`
    let xseq : ℕ → ℝ := fun k ↦ (1 : ℝ) / ((k : ℝ) + 1)
    have hxseq_inj : Function.Injective xseq := by
      intro i j hij
      have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have heq : (i : ℝ) + 1 = (j : ℝ) + 1 := by
        dsimp only [xseq] at hij
        field_simp [hi.ne', hj.ne'] at hij
        linarith
      exact Nat.cast_injective (add_right_cancel heq)
    have hxseq_ne0 : ∀ k, xseq k ≠ 0 := fun k ↦ by dsimp only [xseq]; positivity
    let G : ℝ → Set H := fun s ↦
      if hs : ∃ k : ℕ, xseq k = s then A_seq hs.choose + B_seq hs.choose else A + B
    have hG_at : ∀ k, G (xseq k) = A_seq k + B_seq k := by
      intro k
      have hex : ∃ j : ℕ, xseq j = xseq k := ⟨k, rfl⟩
      simp only [G, hex, ↓reduceDIte]
      have hch : hex.choose = k := hxseq_inj hex.choose_spec
      rw [hch]
    have hG_zero : G 0 = A + B := by
      have hnot : ¬ ∃ k : ℕ, xseq k = 0 := fun ⟨k, hk⟩ ↦ hxseq_ne0 k hk
      simp only [G, hnot, ↓reduceDIte]
    have hG_valid : ∀ s : ℝ, (G s).Nonempty ∧ IsClosed (G s) ∧ Convex ℝ (G s) := by
      intro s
      dsimp only [G]
      split_ifs with hs
      · obtain ⟨hAne, hAcl, hAcv, hAbd⟩ := hA_props _ _
        obtain ⟨hBne, hBcl, hBcv⟩ := hB_seq_props hs.choose
        exact ⟨hAne.add hBne, isClosed_add_of_bounded_convex hAcl hAcv hAbd hBcl hBcv,
          hAcv.add hBcv⟩
      · obtain ⟨hAne, hAcl, hAcv, hAbd⟩ := hA_props _ _
        obtain ⟨hBne, hBcl, hBcv⟩ := hB_props
        exact ⟨hAne.add hBne, isClosed_add_of_bounded_convex hAcl hAcv hAbd hBcl hBcv,
          hAcv.add hBcv⟩
    let εseq : ℕ → ℝ := fun k ↦ 3 * Real.sqrt (ε (φ k)) / stepSize T (φ k)
    have hεseq_nn : ∀ k, 0 ≤ εseq k := fun k ↦ by
      dsimp only [εseq]; exact div_nonneg (by positivity) (stepSize_pos hT (φ k)).le
    have hεseq_lim : Tendsto εseq atTop (𝓝 0) := by
      have h := (hratio_lim.comp hφ_mono.tendsto_atTop).const_mul 3
      rw [mul_zero] at h
      refine h.congr fun k ↦ ?_
      dsimp only [εseq, Function.comp_def]; ring
    have hderiv_mem : ∀ k, deriv (catchingUpCurve T f nodes (φ k)) t ∈
        G (xseq k) + Metric.closedBall 0 (εseq k) := by
      intro k
      rw [hG_at k]
      obtain ⟨u, hu, b, hb, hdeq⟩ := ht_v (φ k)
      rw [Metric.mem_closedBall, dist_zero_right] at hb
      have hlam_k := hlam_le (φ k) t
      have hv_k := hv_mem (φ k) t ht_Icc
      let lam : ℝ := thm1Lambda T L_C γ h f ε nodes (φ k) t / stepSize T (φ k)
      have hu_scaled : (lam / κ₁) • u ∈
          VariationalAnalysis.clarkeGradSubdiff
            (fun z ↦ Metric.infDist z (C (thetaStep T (φ k) t))) (vseq (φ k) t) := by
        apply proximalSubdiff_infDist_subset_clarkeGradSubdiff hv_k
        rw [← proximalNormalCone_inter_ball_eq_proximalSubdiff_infDist hv_k] at hu ⊢
        refine ⟨Optimization.smul_mem_proximalNormalCone (div_nonneg hlam_k.1 hκ₁_pos.le) hu.1, ?_⟩
        have hu2 := hu.2
        rw [Metric.mem_closedBall, dist_zero_right] at hu2 ⊢
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hlam_k.1 hκ₁_pos.le)]
        have hdiv : lam / κ₁ ≤ 1 := (div_le_one hκ₁_pos).mpr hlam_k.2
        nlinarith [norm_nonneg u, hu2]
      have hmemA : -(lam • u) ∈ A_seq k := by
        refine Set.mem_smul_set.mpr ⟨(lam / κ₁) • u, hu_scaled, ?_⟩
        rw [smul_smul, neg_mul, mul_div_cancel₀ _ hκ₁_pos.ne', neg_smul]
      have hmemB : f t (catchingUpCurve T f nodes (φ k) (deltaStep T (φ k) t)) ∈ B_seq k :=
        ⟨(mem_approxProjSet_iff.mp (hf_approx t ht_Icc _)).1,
          by simpa [Metric.mem_closedBall, dist_zero_right] using ht_f (φ k)⟩
      have hmemErr : (3 * Real.sqrt (ε (φ k)) / stepSize T (φ k)) • b ∈
          Metric.closedBall (0 : H) (εseq k) := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (hεseq_nn k)]
        calc εseq k * ‖b‖ ≤ εseq k * 1 := mul_le_mul_of_nonneg_left hb (hεseq_nn k)
          _ = εseq k := mul_one _
      rw [hdeq]
      exact Set.add_mem_add (Set.add_mem_add hmemA hmemB) hmemErr
    have hconv_hull : ∀ m : ℕ,
        (∑ k ∈ J m, w m k • deriv (catchingUpCurve T f nodes (φ k)) t) ∈
          convexHull ℝ (⋃ k ≥ m, (G (xseq k) + Metric.closedBall 0 (εseq k))) := by
      intro m
      obtain ⟨_, hw_mem, hw_sum⟩ := hJw m
      refine (convex_convexHull ℝ _).sum_mem (fun k hk ↦ (hw_mem k hk).2) hw_sum fun k hk ↦ ?_
      exact subset_convexHull ℝ _ (Set.mem_iUnion₂.mpr ⟨k, (hw_mem k hk).1, hderiv_mem k⟩)
    -- Verify support-function upper semicontinuity for Lemma 3
    have hsup : ∀ ξ : H, Filter.limsup (fun k ↦ supportFun ξ (G (xseq k))) atTop ≤
        supportFun ξ (G 0) := by
      intro ξ
      simp_rw [hG_at]
      rw [hG_zero]
      have hA_bd_sup : ∀ k, supportFun ξ (A_seq k) ≤ ((‖ξ‖ * κ₁ : ℝ) : EReal) := by
        intro k
        refine supportFun_le_iff.mpr fun z hz ↦ EReal.coe_le_coe_iff.mpr ?_
        have hzb := (hA_props _ _).2.2.2 z hz
        exact (real_inner_le_norm ξ z).trans (mul_le_mul_of_nonneg_left hzb (norm_nonneg ξ))
      have hB_bd_sup : ∀ k, supportFun ξ (B_seq k) ≤ ((‖ξ‖ * κ₂ : ℝ) : EReal) := by
        intro k
        refine supportFun_le_iff.mpr fun z ⟨_, hzb⟩ ↦ EReal.coe_le_coe_iff.mpr ?_
        rw [Metric.mem_closedBall, dist_zero_right] at hzb
        exact (real_inner_le_norm ξ z).trans (mul_le_mul_of_nonneg_left hzb (norm_nonneg ξ))
      have hsub_add : Filter.limsup (fun k ↦ supportFun ξ (A_seq k + B_seq k)) atTop ≤
          Filter.limsup (fun k ↦ supportFun ξ (A_seq k)) atTop +
            Filter.limsup (fun k ↦ supportFun ξ (B_seq k)) atTop :=
        (Filter.limsup_le_limsup (Eventually.of_forall fun k ↦ supportFun_add_le ξ _ _)
          (by isBoundedDefault) (by isBoundedDefault)).trans
          (ereal_limsup_add_le hA_bd_sup hB_bd_sup)
      -- First term via Lemma 2
      have hsub_fam : IsEquiUniformlySubsmooth
          (Option.elim' (C t) (fun k ↦ C (thetaStep T (φ k) t))) := by
        refine isEquiUniformlySubsmooth_of_isUniformlyProxRegular (ENNReal.ofReal_pos.mpr hρ) ?_
        intro o
        cases o with
        | none => exact hC_prox t ht_Icc
        | some k => exact hC_prox _ (thetaStep_mem_Icc hT (φ k) t)
      have hv_lim : Tendsto (fun k ↦ vseq (φ k) t) atTop (𝓝 (x t)) := by
        have hdiff : Tendsto (fun k ↦ vseq (φ k) t - catchingUpCurve T f nodes (φ k) t)
            atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
            (by
              have h1 := (hμ_lim.comp hφ_mono.tendsto_atTop).const_mul K₄
              have h2 := (hsqrt_lim.comp hφ_mono.tendsto_atTop).const_mul 4
              simpa using h1.add h2)
          have heq : vseq (φ k) t - catchingUpCurve T f nodes (φ k) t =
              (vseq (φ k) t - catchingUpCurve T f nodes (φ k) (thetaStep T (φ k) t)) +
                (catchingUpCurve T f nodes (φ k) (thetaStep T (φ k) t) -
                  catchingUpCurve T f nodes (φ k) t) := by abel
          rw [heq]
          have h1 := (hv_close (φ k) t ht_Icc).le
          have h2 : ‖catchingUpCurve T f nodes (φ k) (thetaStep T (φ k) t) -
              catchingUpCurve T f nodes (φ k) t‖ ≤
              K₄ * stepSize T (φ k) + 2 * Real.sqrt (ε (φ k)) := by
            rw [norm_sub_rev]; exact hx_v (φ k) t ht_Icc
          calc ‖(vseq (φ k) t - catchingUpCurve T f nodes (φ k) (thetaStep T (φ k) t)) +
                (catchingUpCurve T f nodes (φ k) (thetaStep T (φ k) t) -
                  catchingUpCurve T f nodes (φ k) t)‖
              ≤ ‖vseq (φ k) t - catchingUpCurve T f nodes (φ k) (thetaStep T (φ k) t)‖ +
                ‖catchingUpCurve T f nodes (φ k) (thetaStep T (φ k) t) -
                  catchingUpCurve T f nodes (φ k) t‖ := norm_add_le _ _
            _ ≤ K₄ * stepSize T (φ k) + 4 * Real.sqrt (ε (φ k)) := by linarith
        simpa using hdiff.add ((hx_pt t ht_Icc).comp hφ_mono.tendsto_atTop)
      have hdist_C : ∀ z ∈ C t,
          Tendsto (fun k ↦ Metric.infDist z (C (thetaStep T (φ k) t))) atTop (𝓝 0) := by
        intro z hz
        refine squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun k ↦ ?_)
          (by simpa using (hμ_lim.comp hφ_mono.tendsto_atTop).const_mul L_C)
        calc Metric.infDist z (C (thetaStep T (φ k) t))
            ≤ L_C * |thetaStep T (φ k) t - t| :=
              hC.infDist_le_of_mem (thetaStep_mem_Icc hT (φ k) t) ht_Icc hz
          _ ≤ L_C * stepSize T (φ k) :=
              mul_le_mul_of_nonneg_left (abs_thetaStep_sub_le hT (φ k) ht_Icc) hLC_nn
      have hlimA : Filter.limsup (fun k ↦ supportFun ξ (A_seq k)) atTop ≤ supportFun ξ A :=
        lemma2_upper_semicontinuity
          (fun k ↦ (hC_necl _ (thetaStep_mem_Icc hT (φ k) t)).1)
          (hC_necl t ht_Icc).1 hsub_fam hdist_C tendsto_const_nhds hv_lim
          (fun k ↦ hv_mem (φ k) t ht_Icc) (hx_mem t ht_Icc) ξ
      -- Second term via `limsup_supportFun_inter_closedBall_le`
      have hx_delta_lim :
          Tendsto (fun k ↦ catchingUpCurve T f nodes (φ k) (deltaStep T (φ k) t))
            atTop (𝓝 (x t)) := by
        have hdiff : Tendsto (fun k ↦
            catchingUpCurve T f nodes (φ k) (deltaStep T (φ k) t) -
              catchingUpCurve T f nodes (φ k) t) atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
            (by
              have h1 := (hμ_lim.comp hφ_mono.tendsto_atTop).const_mul (K₃ + K₄)
              have h2 := (hsqrt_lim.comp hφ_mono.tendsto_atTop).const_mul 3
              simpa using h1.add h2)
          rw [norm_sub_rev]
          exact hx_delta (φ k) t ht_Icc
        simpa using hdiff.add ((hx_pt t ht_Icc).comp hφ_mono.tendsto_atTop)
      have hlimB : Filter.limsup (fun k ↦ supportFun ξ (B_seq k)) atTop ≤ supportFun ξ B :=
        limsup_supportFun_inter_closedBall_le (hypH1_iff.mp hH1 t ht_Icc) hx_delta_lim
          (isValidPerturbation_iff.mp hF t ht_Icc (x t)).2.1
          (isValidPerturbation_iff.mp hF t ht_Icc (x t)).2.2 tendsto_const_nhds ξ
      calc Filter.limsup (fun k ↦ supportFun ξ (A_seq k + B_seq k)) atTop
          ≤ Filter.limsup (fun k ↦ supportFun ξ (A_seq k)) atTop +
              Filter.limsup (fun k ↦ supportFun ξ (B_seq k)) atTop := hsub_add
        _ ≤ supportFun ξ A + supportFun ξ B := add_le_add hlimA hlimB
        _ = supportFun ξ (A + B) := (supportFun_add (hA_props _ _).1 hB_props.1).symm
    have hdx_AB : deriv x t ∈ A + B := by
      have hmem := lemma3_convergence hG_valid hεseq_nn
        tendsto_one_div_add_atTop_nhds_zero_nat
        (tendsto_toWeakSpace_of_tendsto ht_mazur) hεseq_lim hconv_hull hsup
      rwa [hG_zero] at hmem
    rcases Set.mem_add.mp hdx_AB with ⟨a, ha, b, hb, hab⟩
    rcases Set.mem_smul_set.mp ha with ⟨g, hg, rfl⟩
    refine Set.mem_add.mpr ⟨(-κ₁) • g, ?_, b, hb.1, hab⟩
    rw [neg_smul]
    refine Set.mem_neg.mpr ?_
    rw [neg_neg]
    have hg_nc : g ∈ VariationalAnalysis.clarkeNormalCone (C t) (x t) :=
      (clarkeGradSubdiff_infDist_subset_clarkeNormalCone_inter_ball (hx_mem t ht_Icc) hg).1
    rw [VariationalAnalysis.clarkeNormalCone_of_mem (hx_mem t ht_Icc)] at hg_nc ⊢
    exact Metric.smul_mem_polarCone hκ₁_pos.le hg_nc
  have hx_sol : IsPerturbedSweepingSol T C F x₀ x :=
    isPerturbedSweepingSol_iff.mpr ⟨hx_ac_lim, hx0, hx_mem, hx_incl⟩
  exact ⟨x, hx_unif, hx_sol, fun y hy t ht ↦
    thm2_prox_unique hT hρ hC_prox hF hH2 hk_nn hk_int hmono hy hx_sol t ht⟩

/-- Remark 2 (`Rate of convergence`): under the hypotheses of Theorem 2, for the unique sweeping
solution `x` (which is the uniform limit of `(x_n)`), there exist `digamma > 0` and `D ≥ 0` such
that for all `n : ℕ` with `L_C * stepSize T n < ρ / 2` (equivalently `n + 1 > 2 * L_C * T / ρ`)
and all `t ∈ [0, T]`,
`‖x_n(t) - x(t)‖² ≤ D * (√ε_n + μ_n + √ε_n / μ_n) * exp((16 * digamma / ρ) * T + 4 ∫_0^T k)`. -/
theorem remark2_rate_of_convergence [CompleteSpace H] {T ρ L_C L_h γ : ℝ} {C : ℝ → Set H}
    {F : ℝ → H → Set H} {h : H → ℝ} {f : ℝ → H → H} {ε : ℕ → ℝ} {k : ℝ → ℝ}
    {x₀ : H} {nodes : ℕ → ℕ → H} {x : ℝ → H}
    (hT : 0 < T) (hρ : 0 < ρ) (hC : IsHausdorffLipschitz T L_C C)
    (hC_prox : ∀ t ∈ Set.Icc (0 : ℝ) T,
      Optimization.IsUniformlyProxRegular (C t) (ENNReal.ofReal ρ))
    (hF : IsValidPerturbation T F) (hH1 : HypH1 T F)
    (hH2 : HypH2 T F h L_h) (hH3 : HypH3 T F γ f)
    (hε : IsAdmissibleTolerance T ε) (hx₀ : x₀ ∈ C 0)
    (hnodes : IsCatchingUpNodes T C f ε x₀ nodes)
    (hk_nn : ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ k t)
    (hk_int : IntervalIntegrable k volume 0 T)
    (hmono : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x x' : H, ∀ y ∈ F t x, ∀ y' ∈ F t x',
      ⟪y - y', x - x'⟫_ℝ ≤ k t * ‖x - x'‖ ^ 2)
    (hx : IsPerturbedSweepingSol T C F x₀ x) :
    ∃ (digamma D : ℝ), 0 < digamma ∧ 0 ≤ D ∧
      ∀ n : ℕ, L_C * stepSize T n < ρ / 2 →
        ∀ t ∈ Set.Icc (0 : ℝ) T,
          ‖catchingUpCurve T f nodes n t - x t‖ ^ 2 ≤
            D * (Real.sqrt (ε n) + stepSize T n + Real.sqrt (ε n) / stepSize T n) *
              Real.exp ((16 * digamma / ρ) * T + 4 * ∫ s in (0 : ℝ)..T, k s) := by
  obtain ⟨x_lim, hx_unif, _, hx_uniq⟩ :=
    thm2_prox hT hρ hC hC_prox hF hH1 hH2 hH3 hε hx₀ hnodes hk_nn hk_int hmono
  obtain ⟨digamma, D, hdig_pos, hD_nn, hcauchy⟩ :=
    thm2_cauchy_estimate hT hρ hC hC_prox hH2 hH3 hε hx₀ hnodes hk_nn hk_int hmono
  have hμ_lim : Tendsto (fun m : ℕ ↦ stepSize T m) atTop (𝓝 0) := tendsto_stepSize_zero T
  obtain ⟨hratio_lim, hsqrt_lim⟩ := tendsto_sqrt_eps_and_ratio hT hε
  let r : ℕ → ℝ := fun m ↦ Real.sqrt (ε m) + stepSize T m + Real.sqrt (ε m) / stepSize T m
  have hr_lim : Tendsto r atTop (𝓝 0) := by
    have := (hsqrt_lim.add hμ_lim).add hratio_lim
    simpa [r] using this
  let E_exp : ℝ := Real.exp ((16 * digamma / ρ) * T + 4 * ∫ s in (0 : ℝ)..T, k s)
  refine ⟨digamma, D, hdig_pos, hD_nn, fun n hn t ht ↦ ?_⟩
  have hx_eq : x t = x_lim t := hx_uniq x hx t ht
  rw [hx_eq]
  have hx_pt : Tendsto (fun m ↦ catchingUpCurve T f nodes m t) atTop (𝓝 (x_lim t)) :=
    hx_unif.tendsto_at ht
  have hlhs_lim :
      Tendsto (fun m ↦ ‖catchingUpCurve T f nodes n t - catchingUpCurve T f nodes m t‖ ^ 2)
        atTop (𝓝 (‖catchingUpCurve T f nodes n t - x_lim t‖ ^ 2)) :=
    ((tendsto_const_nhds.sub hx_pt).norm).pow 2
  have hrhs_lim : Tendsto (fun m ↦ D * (r n + r m) * E_exp) atTop (𝓝 (D * r n * E_exp)) := by
    have h1 : Tendsto (fun m ↦ r n + r m) atTop (𝓝 (r n + 0)) := tendsto_const_nhds.add hr_lim
    rw [add_zero] at h1
    exact (h1.const_mul D).mul_const E_exp
  have hev : ∀ᶠ m in atTop, L_C * (stepSize T n + stepSize T m) < ρ / 2 := by
    have hlim : Tendsto (fun m ↦ L_C * (stepSize T n + stepSize T m)) atTop
        (𝓝 (L_C * (stepSize T n + 0))) :=
      (tendsto_const_nhds.add hμ_lim).const_mul L_C
    rw [add_zero] at hlim
    exact hlim (Iio_mem_nhds hn)
  exact le_of_tendsto_of_tendsto hlhs_lim hrhs_lim
    (hev.mono fun m hm ↦ hcauchy m n hm t ht)

end

end Papers.arxiv_2308_08093
