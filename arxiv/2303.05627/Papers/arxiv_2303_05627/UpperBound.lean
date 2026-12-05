module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheikh Tidiane Seck, Salha Mamane, "Strong
   uniform convergence rates of the linear wavelet estimator of a multivariate copula density",
   arXiv:2303.05627, https://arxiv.org/abs/2303.05627. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2303_05627.Estimators
public import Papers.arxiv_2303_05627.Hypotheses

import Papers.arxiv_2303_05627.UpperBoundAsymptotics
import Papers.arxiv_2303_05627.UpperBoundFluctuation
import Papers.arxiv_2303_05627.UpperBoundGrid

/-!
# Almost-Sure Uniform Upper Bound for `D_n` (Lemma 1)

This module proves Lemma 1 of Seck and Mamane (2023): combining the discrete grid maximal
Bernstein bound from `UpperBoundGrid` with the rational-neighborhood Giné–Guillou empirical-process
fluctuation bound from `UpperBoundFluctuation`, lifting via spatial Lipschitz continuity of `estDn`
and kernel `L²` norm perturbation bounds from `UpperBoundAsymptotics`, we establish almost surely
`limsup_{n → ∞} r_n * sup_{u ∈ (0, 1)ᵈ} |D_n(u)| / √[K²](u) ≤ √‖c‖_∞`.

All declarations are constructed in Lean 4 under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2303_05627

/-! ### 1. Spatial Continuity of `estDn` and Lifting Fluctuation from Rationals -/

private lemma continuous_estDn {d B : ℕ} [NeZero d] {φ : ℝ → ℝ} (h1 : WaveletH1 φ B)
    {C : ProbabilityTheory.MultivariateCopula d}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Fin d → ℝ → ℝ} {X : ℕ → Ω → Fin d → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hF_meas : ∀ m, Measurable (F m))
    (hU_law : ∀ i, μ.map (fun ω m ↦ F m (X i ω m)) = C.measure)
    (j₀ n : ℕ) (ω : Ω) :
    Continuous (fun u : Fin d → ℝ ↦ estDn μ d φ j₀ n F X ω u) := by
  obtain ⟨Φ, h2⟩ := h1.exists_waveletH2
  obtain ⟨_, _, ⟨M_raw, _, _, _, hΦM_raw, _⟩, _, _⟩ := (WaveletH2_def φ Φ).mp h2
  let M_K : ℝ := max 1 M_raw
  have hΦM : ∀ z : ℝ, Φ z ≤ M_K := fun z ↦ (hΦM_raw z).trans (le_max_right 1 M_raw)
  obtain ⟨L_K, hLK_nn, hLK⟩ := abs_tensorKernelZ_sub_le h1 (d := d)
  let L_tot : ℝ := (2 : ℝ) ^ (d * j₀) * (2 * L_K * (2 : ℝ) ^ j₀)
  have hL_tot_nn : 0 ≤ L_tot := by positivity
  refine (LipschitzWith.of_dist_le_mul (K := ⟨L_tot, hL_tot_nn⟩) fun u v ↦ ?_).continuous
  rw [Real.dist_eq]
  have hψ_int (w : Fin d → ℝ) : Integrable (fun s : Fin d → ℝ ↦
      tensorKernelZ d φ (fun m' ↦ (2 : ℝ) ^ j₀ * s m') (fun m' ↦ (2 : ℝ) ^ j₀ * w m'))
      C.measure :=
    Integrable.of_bound (measurable_rescaled_tensorKernelZ h1 j₀ w).aestronglyMeasurable
      (M_K ^ d) (Eventually.of_forall fun s ↦ by
        simpa [Real.norm_eq_abs] using abs_tensorKernelZ_le h2 hΦM _ _)
  have hdiff_kern (s : Fin d → ℝ) :
      |centeredKernel d φ j₀ C u s - centeredKernel d φ j₀ C v s| ≤
        2 * L_K * (2 : ℝ) ^ j₀ * dist u v := by
    let f : (Fin d → ℝ) → (Fin d → ℝ) → ℝ := fun w s' ↦
      tensorKernelZ d φ (fun m' ↦ (2 : ℝ) ^ j₀ * s' m') (fun m' ↦ (2 : ℝ) ^ j₀ * w m')
    have hf_lip (s' : Fin d → ℝ) : |f u s' - f v s'| ≤ L_K * (2 : ℝ) ^ j₀ * dist u v := by
      have hsmul : (fun m' ↦ (2 : ℝ) ^ j₀ * u m') - (fun m' ↦ (2 : ℝ) ^ j₀ * v m') =
          ((2 : ℝ) ^ j₀) • (u - v) := by ext m'; simp [mul_sub]
      calc |f u s' - f v s'|
          ≤ L_K * ‖(fun m' ↦ (2 : ℝ) ^ j₀ * u m') - (fun m' ↦ (2 : ℝ) ^ j₀ * v m')‖ :=
            hLK _ _ _
        _ = L_K * ((2 : ℝ) ^ j₀ * ‖u - v‖) := by
            rw [hsmul, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        _ = L_K * (2 : ℝ) ^ j₀ * dist u v := by rw [dist_eq_norm]; ring
    have hint_le : |∫ s', (f u s' - f v s') ∂C.measure| ≤ L_K * (2 : ℝ) ^ j₀ * dist u v :=
      abs_integral_le_integral_abs.trans
        ((integral_mono ((hψ_int u).sub (hψ_int v)).abs (integrable_const _)
          (fun s' ↦ hf_lip s')).trans_eq (by simp))
    have heq : centeredKernel d φ j₀ C u s - centeredKernel d φ j₀ C v s =
        (f u s - f v s) - ∫ s', (f u s' - f v s') ∂C.measure := by
      simp only [centeredKernel_apply]
      rw [integral_sub (hψ_int u) (hψ_int v)]
      dsimp only [f]; ring
    rw [heq]
    calc |(f u s - f v s) - ∫ s', (f u s' - f v s') ∂C.measure|
        ≤ |f u s - f v s| + |∫ s', (f u s' - f v s') ∂C.measure| := abs_sub _ _
      _ ≤ L_K * (2 : ℝ) ^ j₀ * dist u v + L_K * (2 : ℝ) ^ j₀ * dist u v :=
          add_le_add (hf_lip s) hint_le
      _ = 2 * L_K * (2 : ℝ) ^ j₀ * dist u v := by ring
  rw [estDn_eq_sum_centeredKernel h1 hX_meas hF_meas hU_law j₀ n ω u,
    estDn_eq_sum_centeredKernel h1 hX_meas hF_meas hU_law j₀ n ω v,
    ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
  have hsum_le : |∑ i ∈ Finset.range n, (centeredKernel d φ j₀ C u (fun m' ↦ F m' (X i ω m')) -
      centeredKernel d φ j₀ C v (fun m' ↦ F m' (X i ω m')))| ≤
      (n : ℝ) * (2 * L_K * (2 : ℝ) ^ j₀ * dist u v) :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ hdiff_kern _).trans_eq
      (by simp [nsmul_eq_mul]))
  refine (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans ?_
  by_cases hn : n = 0
  · subst hn; simp only [CharP.cast_eq_zero, div_zero, zero_mul, mul_zero]
    exact mul_nonneg hL_tot_nn dist_nonneg
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hinv : ((2 : ℝ) ^ (d * j₀) / (n : ℝ)) * ((n : ℝ) * (2 * L_K * (2 : ℝ) ^ j₀ * dist u v)) =
        L_tot * dist u v := by
      dsimp only [L_tot]; field_simp [hn_pos.ne']
    exact hinv.le

private lemma exists_rat_mem_Icc_abs_sub_le {a b x ε : ℝ} (hab : a < b) (hxa : a ≤ x)
    (hxb : x ≤ b) (hε : 0 < ε) : ∃ q : ℚ, a ≤ (q : ℝ) ∧ (q : ℝ) ≤ b ∧ |(q : ℝ) - x| ≤ ε := by
  by_cases hlt : x < b
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min hlt (lt_add_of_pos_right x hε))
    exact ⟨q, hxa.trans hq1.le, hq2.le.trans (min_le_left _ _),
      abs_sub_le_iff.mpr ⟨by linarith [hq2.trans_le (min_le_right _ _)], by linarith⟩⟩
  · obtain rfl := le_antisymm hxb (not_lt.mp hlt)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt hab (sub_lt_self x hε))
    exact ⟨q, (le_max_left _ _).trans hq1.le, hq2.le,
      abs_sub_le_iff.mpr ⟨by linarith, by linarith [(le_max_right _ _).trans hq1.le]⟩⟩

private lemma ae_eventually_fluc_rateSeq_estDn_le
    {d : ℕ} [NeZero d] {φ : ℝ → ℝ} {B : ℕ} (h1 : WaveletH1 φ B)
    {j : ℕ → ℕ} (hj : ResolutionH4 d j)
    {C : ProbabilityTheory.MultivariateCopula d} {c : (Fin d → ℝ) → ℝ}
    (hc_dens : IsCopulaDensity d C c)
    (hc_bdd : ∃ M : ℝ, ∀ u ∈ unitOpenCube d, |c u| ≤ M)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Fin d → ℝ → ℝ} {X : ℕ → Ω → Fin d → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : ProbabilityTheory.iIndepFun X μ)
    (hF_meas : ∀ m, Measurable (F m))
    (hU_law : ∀ i, μ.map (fun ω m ↦ F m (X i ω m)) = C.measure)
    {lam : ℝ} (hlam : 1 < lam) :
    ∃ C_fluc : ℝ, 0 ≤ C_fluc ∧ ∀ (m : ℕ), 1 ≤ m → ∀ᵐ ω ∂μ, ∀ᶠ k : ℕ in atTop,
      ∀ j₀ ∈ Finset.Icc (j (dyadicBlock lam (k - 1))) (j (dyadicBlock lam k)),
      ∀ p : Fin d → Fin (Nat.ceil ((m : ℝ) * (2 : ℝ) ^ j₀)),
      ∀ n ∈ Finset.Icc (dyadicBlock lam (k - 1)) (dyadicBlock lam k), j n = j₀ →
      ∀ u : Fin d → ℝ,
        (∀ coord : Fin d,
          |(2 : ℝ) ^ j₀ * u coord -
            (2 : ℝ) ^ j₀ * gridPoint (Nat.ceil ((m : ℝ) * (2 : ℝ) ^ j₀)) p coord| ≤
            (m : ℝ)⁻¹) →
        rateSeq d j n *
          |estDn μ d φ (j n) n F X ω u -
            estDn μ d φ (j n) n F X ω
              (gridPoint (Nat.ceil ((m : ℝ) * (2 : ℝ) ^ j₀)) p)| ≤
          C_fluc * Real.sqrt (lam * copulaSupNorm d c) * (m : ℝ)⁻¹ := by
  obtain ⟨C_fluc, hCfluc_nn, hae_rat⟩ := ae_eventually_fluc_rat_rateSeq_estDn_le h1 hj hc_dens
    hc_bdd hX_meas hX_indep hF_meas hU_law hlam
  refine ⟨C_fluc, hCfluc_nn, fun m hm ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hδm_pos : (0 : ℝ) < (m : ℝ)⁻¹ := inv_pos.mpr hm_pos
  filter_upwards [hae_rat m hm] with ω hω
  refine hω.mono fun k hk j₀ hj₀ p n hn hjn u hu_box ↦ ?_
  let Mgrid : ℕ := Nat.ceil ((m : ℝ) * (2 : ℝ) ^ j₀)
  let w_p : Fin d → ℝ := fun coord ↦ (2 : ℝ) ^ j₀ * gridPoint Mgrid p coord
  have h_app (r : ℕ) (coord : Fin d) : ∃ q : ℚ,
      |((q : ℝ)) - w_p coord| ≤ (m : ℝ)⁻¹ ∧
        |((q : ℝ)) - (2 : ℝ) ^ j₀ * u coord| ≤ ((r : ℝ) + 1)⁻¹ := by
    have hab : w_p coord - (m : ℝ)⁻¹ < w_p coord + (m : ℝ)⁻¹ := by linarith
    have hbox := abs_le.mp (hu_box coord)
    change -(m : ℝ)⁻¹ ≤ (2 : ℝ) ^ j₀ * u coord - w_p coord ∧
      (2 : ℝ) ^ j₀ * u coord - w_p coord ≤ (m : ℝ)⁻¹ at hbox
    obtain ⟨q, hq1, hq2, hq3⟩ := exists_rat_mem_Icc_abs_sub_le (x := (2 : ℝ) ^ j₀ * u coord)
      hab (by linarith) (by linarith) (by positivity : (0 : ℝ) < ((r : ℝ) + 1)⁻¹)
    exact ⟨q, abs_le.mpr ⟨by linarith, by linarith⟩, hq3⟩
  choose q hq_box hq_close using h_app
  let v : ℕ → Fin d → ℝ := fun r coord ↦ ((q r coord : ℝ)) * ((2 : ℝ) ^ j₀)⁻¹
  have hv_tendsto : Tendsto v atTop (𝓝 u) := by
    rw [tendsto_pi_nhds]; intro coord
    have hinv_lim : Tendsto (fun r : ℕ ↦ ((r : ℝ) + 1)⁻¹ * ((2 : ℝ) ^ j₀)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).mul_const ((2 : ℝ) ^ j₀)⁻¹
    have hnorm : Tendsto (fun r : ℕ ↦ v r coord - u coord) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (Eventually.of_forall fun r ↦ ?_) hinv_lim
      rw [Real.norm_eq_abs, show v r coord - u coord =
          ((q r coord : ℝ) - (2 : ℝ) ^ j₀ * u coord) * ((2 : ℝ) ^ j₀)⁻¹ by
        dsimp only [v]; field_simp]
      have hpow_inv_pos : (0 : ℝ) < ((2 : ℝ) ^ j₀)⁻¹ := inv_pos.mpr (pow_pos two_pos j₀)
      rw [abs_mul, abs_of_pos hpow_inv_pos]
      exact mul_le_mul_of_nonneg_right (hq_close r coord) hpow_inv_pos.le
    simpa using hnorm.add_const (u coord)
  have h_cont : Continuous (fun w : Fin d → ℝ ↦ rateSeq d j n *
      |estDn μ d φ (j n) n F X ω w - estDn μ d φ (j n) n F X ω (gridPoint Mgrid p)|) :=
    continuous_const.mul
      ((continuous_estDn h1 hX_meas hF_meas hU_law (j n) n ω).sub continuous_const).abs
  refine le_of_tendsto (h_cont.continuousAt.tendsto.comp hv_tendsto)
    (Eventually.of_forall fun r ↦ hk j₀ hj₀ p n hn hjn (v r) ?_ ?_)
  · intro coord; refine ⟨q r coord, ?_⟩
    dsimp only [v]; field_simp
  · intro coord
    have heq : (2 : ℝ) ^ j₀ * v r coord = (q r coord : ℝ) := by
      dsimp only [v]; field_simp
    simpa [heq, w_p] using hq_box r coord

/-! ### 2. Almost-Sure Uniform Upper Bound (Lemma 1) -/

/-- **Asymptotic eventual upper bound**: under `(H.1)`, `(H.3)`, `(H.4)`, and bounded copula
density `c` on `(0, 1)ᵈ`, almost surely for every `ε > 0` eventually
`r_n * sup_{u ∈ (0, 1)ᵈ} (|D_n(u)| / √∫ K²(x, 2^{j_n} u) dx) ≤ √‖c‖_∞ + ε`. -/
theorem ae_eventually_rateSeq_sup_estDn_div_sqrt_le
    {d : ℕ} [NeZero d] {φ : ℝ → ℝ} {B : ℕ} (h1 : WaveletH1 φ B) (h3 : WaveletH3 φ)
    {j : ℕ → ℕ} (hj : ResolutionH4 d j)
    {C : ProbabilityTheory.MultivariateCopula d} {c : (Fin d → ℝ) → ℝ}
    (hc_dens : IsCopulaDensity d C c)
    (hc_bdd : ∃ M : ℝ, ∀ u ∈ unitOpenCube d, |c u| ≤ M)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Fin d → ℝ → ℝ} {X : ℕ → Ω → Fin d → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : ProbabilityTheory.iIndepFun X μ)
    (hF_meas : ∀ m, Measurable (F m))
    (hU_law : ∀ i, μ.map (fun ω m ↦ F m (X i ω m)) = C.measure) :
    ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      sSup ((fun u ↦ rateSeq d j n *
        (|estDn μ d φ (j n) n F X ω u| / Real.sqrt (kernelSqIntegral d φ (j n) u))) ''
          unitOpenCube d) ≤ Real.sqrt (copulaSupNorm d c) + ε := by
  obtain ⟨hj_mono, _, _, _⟩ := (ResolutionH4_def d j).mp hj
  obtain ⟨Φ, h2⟩ := h1.exists_waveletH2
  obtain ⟨D₁, _, hD₁_pos, _, hK_bd⟩ := kernelSqIntegral_bounds (d := d) h2 h3
  obtain ⟨L_sq, hLsq_nn, hLsq⟩ := abs_kernelSqIntegral_sub_le h1 d
  have hc_nn : 0 ≤ copulaSupNorm d c := copulaSupNorm_nonneg d c
  let lam (r : ℕ) : ℝ := 1 + ((r : ℝ) + 1)⁻¹
  let η (r : ℕ) : ℝ := ((r : ℝ) + 2)⁻¹
  have hlam (r : ℕ) : 1 < lam r := by
    dsimp only [lam]; linarith [show (0 : ℝ) < ((r : ℝ) + 1)⁻¹ by positivity]
  have hη0 (r : ℕ) : 0 < η r := by dsimp only [η]; positivity
  have hη1 (r : ℕ) : η r < 1 := by
    dsimp only [η]; exact inv_lt_one_of_one_lt₀ (by linarith [show (0 : ℝ) ≤ (r : ℝ) by positivity])
  have h_fluc_all : ∀ r : ℕ, ∃ C_fluc : ℝ, 0 ≤ C_fluc ∧ ∀ (m : ℕ), 1 ≤ m → ∀ᵐ ω ∂μ,
      ∀ᶠ k : ℕ in atTop,
      ∀ j₀ ∈ Finset.Icc (j (dyadicBlock (lam r) (k - 1))) (j (dyadicBlock (lam r) k)),
      ∀ p : Fin d → Fin (Nat.ceil ((m : ℝ) * (2 : ℝ) ^ j₀)),
      ∀ n ∈ Finset.Icc (dyadicBlock (lam r) (k - 1)) (dyadicBlock (lam r) k), j n = j₀ →
      ∀ u : Fin d → ℝ,
        (∀ coord : Fin d,
          |(2 : ℝ) ^ j₀ * u coord -
            (2 : ℝ) ^ j₀ * gridPoint (Nat.ceil ((m : ℝ) * (2 : ℝ) ^ j₀)) p coord| ≤
            (m : ℝ)⁻¹) →
        rateSeq d j n *
          |estDn μ d φ (j n) n F X ω u -
            estDn μ d φ (j n) n F X ω
              (gridPoint (Nat.ceil ((m : ℝ) * (2 : ℝ) ^ j₀)) p)| ≤
          C_fluc * Real.sqrt (lam r * copulaSupNorm d c) * (m : ℝ)⁻¹ :=
    fun r ↦ ae_eventually_fluc_rateSeq_estDn_le h1 hj hc_dens hc_bdd hX_meas hX_indep hF_meas
      hU_law (hlam r)
  choose C_fluc hCfluc_nn hfluc_ae using h_fluc_all
  have h_sup_bound (r m : ℕ) (hm : 1 ≤ m) : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      sSup ((fun u ↦ rateSeq d j n *
        (|estDn μ d φ (j n) n F X ω u| / Real.sqrt (kernelSqIntegral d φ (j n) u))) ''
          unitOpenCube d) ≤
        Real.sqrt (lam r * (1 + η r) * copulaSupNorm d c) +
          (C_fluc r * Real.sqrt (lam r * copulaSupNorm d c) / Real.sqrt D₁ +
            Real.sqrt (lam r * (1 + η r) * copulaSupNorm d c) * L_sq / (2 * D₁)) *
            (m : ℝ)⁻¹ := by
    have hgrid := ae_eventually_grid_rateSeq_estDn_le h1 h3 hj hc_dens hc_bdd hX_meas hX_indep
      hF_meas hU_law (hlam r) (hη0 r) (hη1 r) m hm
    filter_upwards [hgrid, hfluc_ae r m hm] with ω hω_grid hω_fluc
    refine eventually_of_eventually_dyadicBlock (hlam r) ?_
    filter_upwards [hω_grid, hω_fluc] with k hk_grid hk_fluc n hn
    have hjn_mem : j n ∈ Finset.Icc (j (dyadicBlock (lam r) (k - 1))) (j (dyadicBlock (lam r) k)) :=
      Finset.mem_Icc.mpr ⟨hj_mono (Finset.mem_Icc.mp hn).1, hj_mono (Finset.mem_Icc.mp hn).2⟩
    have hne : ((fun u ↦ rateSeq d j n *
        (|estDn μ d φ (j n) n F X ω u| / Real.sqrt (kernelSqIntegral d φ (j n) u))) ''
          unitOpenCube d).Nonempty :=
      ⟨_, ⟨fun _ ↦ 1 / 2, mem_unitOpenCube.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩, rfl⟩⟩
    refine csSup_le hne ?_
    rintro _ ⟨u, hu, rfl⟩
    let j₀ : ℕ := j n
    let Mgrid : ℕ := Nat.ceil ((m : ℝ) * (2 : ℝ) ^ j₀)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hMgrid_pos : 0 < Mgrid := Nat.ceil_pos.mpr (by positivity)
    obtain ⟨p, hp⟩ := exists_gridPoint_dist_le hMgrid_pos hu
    let u_p : Fin d → ℝ := gridPoint Mgrid p
    have huv_scaled (coord : Fin d) :
        |(2 : ℝ) ^ j₀ * u coord - (2 : ℝ) ^ j₀ * u_p coord| ≤ (m : ℝ)⁻¹ := by
      have hM_ge : (m : ℝ) * (2 : ℝ) ^ j₀ ≤ (Mgrid : ℝ) := Nat.le_ceil _
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
      calc (2 : ℝ) ^ j₀ * |u coord - u_p coord|
          ≤ (2 : ℝ) ^ j₀ * (1 / (2 * (Mgrid : ℝ))) :=
            mul_le_mul_of_nonneg_left (hp coord) (by positivity)
        _ ≤ (2 : ℝ) ^ j₀ * (1 / (2 * ((m : ℝ) * (2 : ℝ) ^ j₀))) := by gcongr
        _ = (2 * (m : ℝ))⁻¹ := by field_simp
        _ ≤ (m : ℝ)⁻¹ := by gcongr; linarith
    have hgrid_pt := hk_grid j₀ hjn_mem p n hn rfl
    have hfluc_pt := hk_fluc j₀ hjn_mem p n hn rfl u huv_scaled
    have hK_u : D₁ ≤ kernelSqIntegral d φ j₀ u := (hK_bd j₀ u).1
    have hK_p : D₁ ≤ kernelSqIntegral d φ j₀ u_p := (hK_bd j₀ u_p).1
    have hsKu_pos : 0 < Real.sqrt (kernelSqIntegral d φ j₀ u) :=
      Real.sqrt_pos.mpr (lt_of_lt_of_le hD₁_pos hK_u)
    have hsKp_pos : 0 < Real.sqrt (kernelSqIntegral d φ j₀ u_p) :=
      Real.sqrt_pos.mpr (lt_of_lt_of_le hD₁_pos hK_p)
    have hr_nn : 0 ≤ rateSeq d j n := by rw [rateSeq_apply]; exact Real.sqrt_nonneg _
    have hm_inv_le1 : (m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hm)
    have hK_diff : |kernelSqIntegral d φ j₀ u - kernelSqIntegral d φ j₀ u_p| ≤ L_sq * (m : ℝ)⁻¹ :=
      hLsq j₀ u u_p (by positivity) hm_inv_le1 huv_scaled
    have h_pert := (sqrt_mul_abs_inv_sqrt_sub_le hD₁_pos hK_u hK_p).trans
      (div_le_div_of_nonneg_right hK_diff (by positivity))
    have hterm1 : rateSeq d j n * (|estDn μ d φ j₀ n F X ω u - estDn μ d φ j₀ n F X ω u_p| /
        Real.sqrt (kernelSqIntegral d φ j₀ u)) ≤
        (C_fluc r * Real.sqrt (lam r * copulaSupNorm d c) / Real.sqrt D₁) * (m : ℝ)⁻¹ := by
      have hdiv : rateSeq d j n * |estDn μ d φ j₀ n F X ω u - estDn μ d φ j₀ n F X ω u_p| /
          Real.sqrt (kernelSqIntegral d φ j₀ u) ≤
          (C_fluc r * Real.sqrt (lam r * copulaSupNorm d c) * (m : ℝ)⁻¹) / Real.sqrt D₁ :=
        div_le_div₀
          (mul_nonneg (mul_nonneg (hCfluc_nn r) (Real.sqrt_nonneg _))
            (inv_nonneg.mpr hm_pos.le))
          hfluc_pt (Real.sqrt_pos.mpr hD₁_pos) (Real.sqrt_le_sqrt hK_u)
      calc rateSeq d j n * (|estDn μ d φ j₀ n F X ω u - estDn μ d φ j₀ n F X ω u_p| /
            Real.sqrt (kernelSqIntegral d φ j₀ u))
          = rateSeq d j n * |estDn μ d φ j₀ n F X ω u - estDn μ d φ j₀ n F X ω u_p| /
              Real.sqrt (kernelSqIntegral d φ j₀ u) := by ring
        _ ≤ (C_fluc r * Real.sqrt (lam r * copulaSupNorm d c) * (m : ℝ)⁻¹) / Real.sqrt D₁ := hdiv
        _ = (C_fluc r * Real.sqrt (lam r * copulaSupNorm d c) / Real.sqrt D₁) * (m : ℝ)⁻¹ := by
            ring
    have hterm3 : rateSeq d j n * |estDn μ d φ j₀ n F X ω u_p| *
        |1 / Real.sqrt (kernelSqIntegral d φ j₀ u) -
          1 / Real.sqrt (kernelSqIntegral d φ j₀ u_p)| ≤
        (Real.sqrt (lam r * (1 + η r) * copulaSupNorm d c) * L_sq / (2 * D₁)) * (m : ℝ)⁻¹ := by
      have heq : rateSeq d j n * |estDn μ d φ j₀ n F X ω u_p| *
          |1 / Real.sqrt (kernelSqIntegral d φ j₀ u) -
            1 / Real.sqrt (kernelSqIntegral d φ j₀ u_p)| =
          (rateSeq d j n * (|estDn μ d φ j₀ n F X ω u_p| /
            Real.sqrt (kernelSqIntegral d φ j₀ u_p))) *
          (Real.sqrt (kernelSqIntegral d φ j₀ u_p) *
            |1 / Real.sqrt (kernelSqIntegral d φ j₀ u) -
              1 / Real.sqrt (kernelSqIntegral d φ j₀ u_p)|) := by
        field_simp [hsKp_pos.ne']
      rw [heq]
      calc (rateSeq d j n * (|estDn μ d φ j₀ n F X ω u_p| /
              Real.sqrt (kernelSqIntegral d φ j₀ u_p))) *
            (Real.sqrt (kernelSqIntegral d φ j₀ u_p) *
              |1 / Real.sqrt (kernelSqIntegral d φ j₀ u) -
                1 / Real.sqrt (kernelSqIntegral d φ j₀ u_p)|)
          ≤ Real.sqrt (lam r * (1 + η r) * copulaSupNorm d c) * (L_sq * (m : ℝ)⁻¹ / (2 * D₁)) :=
            mul_le_mul hgrid_pt h_pert (by positivity) (by positivity)
        _ = (Real.sqrt (lam r * (1 + η r) * copulaSupNorm d c) * L_sq / (2 * D₁)) *
              (m : ℝ)⁻¹ := by ring
    have hsplit_main :
        rateSeq d j n * (|estDn μ d φ j₀ n F X ω u| / Real.sqrt (kernelSqIntegral d φ j₀ u)) ≤
        rateSeq d j n * (|estDn μ d φ j₀ n F X ω u - estDn μ d φ j₀ n F X ω u_p| /
          Real.sqrt (kernelSqIntegral d φ j₀ u)) +
        rateSeq d j n * (|estDn μ d φ j₀ n F X ω u_p| /
          Real.sqrt (kernelSqIntegral d φ j₀ u_p)) +
        rateSeq d j n * |estDn μ d φ j₀ n F X ω u_p| *
          |1 / Real.sqrt (kernelSqIntegral d φ j₀ u) -
            1 / Real.sqrt (kernelSqIntegral d φ j₀ u_p)| := by
      have htri : |estDn μ d φ j₀ n F X ω u| ≤
          |estDn μ d φ j₀ n F X ω u - estDn μ d φ j₀ n F X ω u_p| +
            |estDn μ d φ j₀ n F X ω u_p| := by
        simpa [sub_add_cancel] using abs_add_le
          (estDn μ d φ j₀ n F X ω u - estDn μ d φ j₀ n F X ω u_p) (estDn μ d φ j₀ n F X ω u_p)
      have htri2 : |estDn μ d φ j₀ n F X ω u_p| / Real.sqrt (kernelSqIntegral d φ j₀ u) ≤
          |estDn μ d φ j₀ n F X ω u_p| / Real.sqrt (kernelSqIntegral d φ j₀ u_p) +
          |estDn μ d φ j₀ n F X ω u_p| * |1 / Real.sqrt (kernelSqIntegral d φ j₀ u) -
            1 / Real.sqrt (kernelSqIntegral d φ j₀ u_p)| := by
        have h1d : 1 / Real.sqrt (kernelSqIntegral d φ j₀ u) ≤
            1 / Real.sqrt (kernelSqIntegral d φ j₀ u_p) +
            |1 / Real.sqrt (kernelSqIntegral d φ j₀ u) -
              1 / Real.sqrt (kernelSqIntegral d φ j₀ u_p)| := by
          linarith [le_abs_self (1 / Real.sqrt (kernelSqIntegral d φ j₀ u) -
            1 / Real.sqrt (kernelSqIntegral d φ j₀ u_p))]
        calc |estDn μ d φ j₀ n F X ω u_p| / Real.sqrt (kernelSqIntegral d φ j₀ u)
            = |estDn μ d φ j₀ n F X ω u_p| * (1 / Real.sqrt (kernelSqIntegral d φ j₀ u)) := by
              rw [mul_one_div]
          _ ≤ |estDn μ d φ j₀ n F X ω u_p| * (1 / Real.sqrt (kernelSqIntegral d φ j₀ u_p) +
              |1 / Real.sqrt (kernelSqIntegral d φ j₀ u) -
                1 / Real.sqrt (kernelSqIntegral d φ j₀ u_p)|) :=
              mul_le_mul_of_nonneg_left h1d (abs_nonneg _)
          _ = |estDn μ d φ j₀ n F X ω u_p| / Real.sqrt (kernelSqIntegral d φ j₀ u_p) +
              |estDn μ d φ j₀ n F X ω u_p| * |1 / Real.sqrt (kernelSqIntegral d φ j₀ u) -
                1 / Real.sqrt (kernelSqIntegral d φ j₀ u_p)| := by
              rw [mul_add, mul_one_div]
      calc rateSeq d j n * (|estDn μ d φ j₀ n F X ω u| / Real.sqrt (kernelSqIntegral d φ j₀ u))
          ≤ rateSeq d j n * ((|estDn μ d φ j₀ n F X ω u - estDn μ d φ j₀ n F X ω u_p| +
              |estDn μ d φ j₀ n F X ω u_p|) / Real.sqrt (kernelSqIntegral d φ j₀ u)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right htri hsKu_pos.le) hr_nn
        _ = rateSeq d j n * (|estDn μ d φ j₀ n F X ω u - estDn μ d φ j₀ n F X ω u_p| /
              Real.sqrt (kernelSqIntegral d φ j₀ u)) +
            rateSeq d j n * (|estDn μ d φ j₀ n F X ω u_p| /
              Real.sqrt (kernelSqIntegral d φ j₀ u)) := by ring
        _ ≤ rateSeq d j n * (|estDn μ d φ j₀ n F X ω u - estDn μ d φ j₀ n F X ω u_p| /
              Real.sqrt (kernelSqIntegral d φ j₀ u)) +
            rateSeq d j n * (|estDn μ d φ j₀ n F X ω u_p| /
              Real.sqrt (kernelSqIntegral d φ j₀ u_p) +
              |estDn μ d φ j₀ n F X ω u_p| * |1 / Real.sqrt (kernelSqIntegral d φ j₀ u) -
                1 / Real.sqrt (kernelSqIntegral d φ j₀ u_p)|) := by gcongr
        _ = _ := by ring
    change rateSeq d j n * (|estDn μ d φ j₀ n F X ω u| / Real.sqrt (kernelSqIntegral d φ j₀ u)) ≤ _
    linarith [hsplit_main, hterm1, hgrid_pt, hterm3]
  have h_all : ∀ᵐ ω ∂μ, ∀ (r m : ℕ), 1 ≤ m → ∀ᶠ n : ℕ in atTop,
      sSup ((fun u ↦ rateSeq d j n *
        (|estDn μ d φ (j n) n F X ω u| / Real.sqrt (kernelSqIntegral d φ (j n) u))) ''
          unitOpenCube d) ≤
        Real.sqrt (lam r * (1 + η r) * copulaSupNorm d c) +
          (C_fluc r * Real.sqrt (lam r * copulaSupNorm d c) / Real.sqrt D₁ +
            Real.sqrt (lam r * (1 + η r) * copulaSupNorm d c) * L_sq / (2 * D₁)) *
            (m : ℝ)⁻¹ :=
    ae_all_iff.mpr fun r ↦ ae_all_iff.mpr fun m ↦ by
      by_cases hm : 1 ≤ m
      · exact (h_sup_bound r m hm).mono fun ω hω _ ↦ hω
      · exact Eventually.of_forall fun _ hle ↦ (hm hle).elim
  have hlam_lim : Tendsto lam atTop (𝓝 1) := by
    simpa [lam] using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hη_lim : Tendsto η atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hr_lim : Tendsto (fun r : ℕ ↦ Real.sqrt (lam r * (1 + η r) * copulaSupNorm d c)) atTop
      (𝓝 (Real.sqrt (copulaSupNorm d c))) := by
    have hin : Tendsto (fun r : ℕ ↦ lam r * (1 + η r) * copulaSupNorm d c) atTop
        (𝓝 (copulaSupNorm d c)) := by
      simpa using (hlam_lim.mul ((tendsto_const_nhds (x := (1 : ℝ))).add hη_lim)).mul_const
        (copulaSupNorm d c)
    exact Real.continuous_sqrt.continuousAt.tendsto.comp hin
  filter_upwards [h_all] with ω hω ε hε
  obtain ⟨r, hr⟩ := (hr_lim.eventually (gt_mem_nhds
    (by linarith : Real.sqrt (copulaSupNorm d c) < Real.sqrt (copulaSupNorm d c) + ε / 2))).exists
  let K_r : ℝ := C_fluc r * Real.sqrt (lam r * copulaSupNorm d c) / Real.sqrt D₁ +
    Real.sqrt (lam r * (1 + η r) * copulaSupNorm d c) * L_sq / (2 * D₁)
  have hlim_m : Tendsto (fun m : ℕ ↦ K_r * (m : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul K_r
  obtain ⟨m, hm1, hm_lt⟩ := ((eventually_ge_atTop 1).and
    (hlim_m.eventually (gt_mem_nhds (half_pos hε)))).exists
  exact (hω r m hm1).mono fun n hn ↦ hn.trans (by linarith)

/-- **Asymptotic upper bound (Lemma 1)**: under `(H.1)`, `(H.3)`, `(H.4)`, and bounded copula
density `c` on `(0, 1)ᵈ`, almost surely
`limsup_{n → ∞} r_n * sup_{u ∈ (0, 1)ᵈ} (|D_n(u)| / √∫ K²(x, 2^{j_n} u) dx) ≤ √‖c‖_∞`. -/
theorem ae_limsup_rateSeq_sup_estDn_div_sqrt_le
    {d : ℕ} [NeZero d] {φ : ℝ → ℝ} {B : ℕ} (h1 : WaveletH1 φ B) (h3 : WaveletH3 φ)
    {j : ℕ → ℕ} (hj : ResolutionH4 d j)
    {C : ProbabilityTheory.MultivariateCopula d} {c : (Fin d → ℝ) → ℝ}
    (hc_dens : IsCopulaDensity d C c)
    (hc_bdd : ∃ M : ℝ, ∀ u ∈ unitOpenCube d, |c u| ≤ M)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Fin d → ℝ → ℝ} {X : ℕ → Ω → Fin d → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : ProbabilityTheory.iIndepFun X μ)
    (hF_meas : ∀ m, Measurable (F m))
    (hU_law : ∀ i, μ.map (fun ω m ↦ F m (X i ω m)) = C.measure) :
    ∀ᵐ ω ∂μ, Filter.limsup (fun n : ℕ ↦
      sSup ((fun u ↦ rateSeq d j n *
        (|estDn μ d φ (j n) n F X ω u| / Real.sqrt (kernelSqIntegral d φ (j n) u))) ''
          unitOpenCube d)) atTop ≤ Real.sqrt (copulaSupNorm d c) := by
  filter_upwards [ae_eventually_rateSeq_sup_estDn_div_sqrt_le h1 h3 hj hc_dens hc_bdd hX_meas
    hX_indep hF_meas hU_law] with ω hω
  let S : ℕ → ℝ := fun n ↦ sSup ((fun u ↦ rateSeq d j n *
    (|estDn μ d φ (j n) n F X ω u| / Real.sqrt (kernelSqIntegral d φ (j n) u))) '' unitOpenCube d)
  have hS_nn (n : ℕ) : 0 ≤ S n := Real.sSup_nonneg (by
    rintro _ ⟨u, _, rfl⟩
    exact mul_nonneg (by rw [rateSeq_apply]; exact Real.sqrt_nonneg _)
      (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)))
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) atTop S :=
    Filter.isCoboundedUnder_le_of_le atTop hS_nn
  have h_eps (ε : ℝ) (hε : 0 < ε) :
      Filter.limsup S atTop ≤ Real.sqrt (copulaSupNorm d c) + ε :=
    Filter.limsup_le_of_le hcob (hω ε hε)
  by_contra hlt
  have hgap : 0 < Filter.limsup S atTop - Real.sqrt (copulaSupNorm d c) :=
    sub_pos.mpr (lt_of_not_ge hlt)
  linarith [h_eps ((Filter.limsup S atTop - Real.sqrt (copulaSupNorm d c)) / 2) (by linarith)]

end Papers.arxiv_2303_05627
