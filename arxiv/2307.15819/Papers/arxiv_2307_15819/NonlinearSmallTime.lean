module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Duca, Eugenio Pozzoli,
   "Small-Time Controllability for the Nonlinear Schrödinger Equation on \(\mathbb{R}^N\) via
   Bilinear Electromagnetic Fields", arXiv:2307.15819v2, https://arxiv.org/abs/2307.15819v2, DOI:
   https://doi.org/10.1137/23m1590305. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_15819.LinearSmallTime
public import Papers.arxiv_2307_15819.MildBootstrap

import TauCeti.Analysis.ODE.Gronwall

/-!
# Small-Time Limits in the Nonlinear Case (Proposition 4.1)

This module formalizes Section 4 (`sec:NLS`, Proposition 4.1 / `\label{lemma:limit-nonlinear1}`)
of `arXiv:2307.15819`: for any `s > N/2`, `\kappa \in \mathbb{R}`, `p \in \mathbb{N}`,
`\psi_0 \in H^s(\mathbb{R}^N, \mathbb{C})`, and `u \in \mathbb{R}`, high-amplitude constant
controls of duration `\delta` with amplitude `u / \delta` generate mild solutions `\psi_\delta` on
all of `[0, \delta]` for sufficiently small `\delta > 0` satisfying
`\lim_{\delta \to 0^+} \psi_\delta(\delta) = \exp(-i u Q_j)\psi_0` in `H^s`, for both the
momentum generators `Q_j = P_j` (`j : Fin N`) and the potential generator `Q_0 = h_{\vec{0}}`.

## Main declarations

* `Papers.«arxiv-2307.15819».tendsto_nonlinearSmallTimeLimit_momentum`: Proposition 4.1
  (`lemma:limit-nonlinear1`), Case `j \ge 1` (`Q_j = P_j`).
* `Papers.«arxiv-2307.15819».tendsto_nonlinearSmallTimeLimit_potential`: Proposition 4.1
  (`lemma:limit-nonlinear1`), Case `j = 0` (`Q_0 = h_{\vec{0}}`).

## Source correspondence

* Section 4 (`sec:NLS`, lines 441–560 of `revised_ale_2.tex`): Proposition 4.1
  (`\label{lemma:limit-nonlinear1}`).

## Formalization notes

* In eqs. (4.3)–(4.5) and (4.7)–(4.9) of the proof of Proposition 4.1, the paper estimates
  `\|(-\Delta)^{s/2} \int \dots\|_{L^2}^2` using the homogeneous Sobolev seminorm rather than the
  full `H^s` norm, and omits an `H^s` algebra constant factor in the nonlinear term; the estimates
  hold in full `H^s` norm using the unitarity of the linear propagators and the Banach-algebra
  bound `algebraConst`.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped SchwartzMap FourierTransform BesselPotentialSpace ENNReal NNReal Topology

namespace Papers.arxiv_2307_15819

private lemma real_smul_eq_ofReal_smul_nl {N : ℕ} {s : ℝ} (r : ℝ) (ψ : StateSpace N s) :
    r • ψ = (r : ℂ) • ψ :=
  BesselPotentialSpace.ext (DFunLike.ext _ _ fun g ↦ by
    rw [BesselPotentialSpace.toDistr_smul, BesselPotentialSpace.toDistr_smul]
    simp [Complex.real_smul])

private lemma controlPropagator_const_zero_apply {N : ℕ} {s : ℝ} (u : Fin N → ℝ) (δ t : ℝ)
    (ψ₀ : StateSpace N s) :
    controlPropagator N s (constControl N 0 ((1 / δ) • u)) t 0 ψ₀ =
      freePropagator N s t ((t / δ) • u) ψ₀ := by
  have hmom : controlMomentumIntegral N (constControl N 0 ((1 / δ) • u)) 0 t = (t / δ) • u := by
    ext j
    simp only [controlMomentumIntegral_def, constControl_apply, Pi.smul_apply, smul_eq_mul,
      intervalIntegral.integral_const, sub_zero, one_div]
    ring
  rw [controlPropagator_def, sub_zero, hmom]

private lemma controlPropagator_const_potential_apply {N : ℕ} {s : ℝ} (u₀ : ℝ) (t τ : ℝ) :
    controlPropagator N s (constControl N u₀ 0) t τ = freePropagator N s (t - τ) 0 := by
  have hmom : controlMomentumIntegral N (constControl N u₀ 0) τ t = 0 := by
    ext j
    simp [controlMomentumIntegral_def]
  rw [controlPropagator_def, hmom]

private lemma tendsto_piSingle_snd_mul {N : ℕ} (j : Fin N) (u : ℝ) (q₀ : ℝ × ℝ) :
    Tendsto (fun q : ℝ × ℝ ↦ (Pi.single j (q.2 * u) : Fin N → ℝ))
      (𝓝 q₀) (𝓝 (Pi.single j (q₀.2 * u))) := by
  rw [tendsto_pi_nhds]
  intro k
  by_cases hkj : k = j
  · subst hkj
    have hcont : Continuous (fun q : ℝ × ℝ ↦ q.2 * u) := continuous_snd.mul continuous_const
    simpa only [Pi.single_eq_same] using hcont.continuousAt.tendsto
  · simp [Pi.single_eq_of_ne hkj]

private lemma continuousOn_freePropagator_potentialDiff {N : ℕ} {s : ℝ} {δ y : ℝ}
    (u : ℝ) {w : ℝ → StateSpace N s} (hw : ContinuousOn w (Icc 0 y)) :
    ContinuousOn (fun z ↦
        (-Complex.I) • freePropagator N s (δ * (y - z)) 0 ((u : ℂ) • potentialMulOp N s (w z)))
      (Icc 0 y) := by
  refine ContinuousOn.smul (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (-Complex.I : ℂ)) _)
    fun z₀ hz₀ ↦ ?_
  have hfst : Tendsto (fun z : ℝ ↦ δ * (y - z)) (𝓝[Icc 0 y] z₀) (𝓝 (δ * (y - z₀))) :=
    (continuous_const.mul (continuous_const.sub continuous_id)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hsnd : Tendsto (fun z : ℝ ↦ (u : ℂ) • potentialMulOp N s (w z))
      (𝓝[Icc 0 y] z₀) (𝓝 ((u : ℂ) • potentialMulOp N s (w z₀))) :=
    ((potentialMulOp N s).continuous.const_smul (u : ℂ)).continuousAt.tendsto.comp (hw z₀ hz₀)
  have hU : Tendsto (fun z : ℝ ↦ freePropagator N s (δ * (y - z)) 0
      ((u : ℂ) • potentialMulOp N s (w z₀)))
      (𝓝[Icc 0 y] z₀)
      (𝓝 (freePropagator N s (δ * (y - z₀)) 0 ((u : ℂ) • potentialMulOp N s (w z₀)))) :=
    tendsto_freePropagator_apply N s hfst tendsto_const_nhds _
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hbd : ∀ z : ℝ,
      ‖freePropagator N s (δ * (y - z)) 0 ((u : ℂ) • potentialMulOp N s (w z)) -
        freePropagator N s (δ * (y - z₀)) 0 ((u : ℂ) • potentialMulOp N s (w z₀))‖ ≤
        ‖(u : ℂ) • potentialMulOp N s (w z) - (u : ℂ) • potentialMulOp N s (w z₀)‖ +
        ‖freePropagator N s (δ * (y - z)) 0 ((u : ℂ) • potentialMulOp N s (w z₀)) -
          freePropagator N s (δ * (y - z₀)) 0 ((u : ℂ) • potentialMulOp N s (w z₀))‖ := by
    intro z
    have htri :
        freePropagator N s (δ * (y - z)) 0 ((u : ℂ) • potentialMulOp N s (w z)) -
          freePropagator N s (δ * (y - z₀)) 0 ((u : ℂ) • potentialMulOp N s (w z₀)) =
          freePropagator N s (δ * (y - z)) 0
            ((u : ℂ) • potentialMulOp N s (w z) - (u : ℂ) • potentialMulOp N s (w z₀)) +
          (freePropagator N s (δ * (y - z)) 0 ((u : ℂ) • potentialMulOp N s (w z₀)) -
            freePropagator N s (δ * (y - z₀)) 0 ((u : ℂ) • potentialMulOp N s (w z₀))) := by
      rw [map_sub]; abel
    rw [htri]
    exact (norm_add_le _ _).trans_eq (by rw [norm_freePropagator_apply])
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hbd ?_
  simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hsnd).add
    (tendsto_iff_norm_sub_tendsto_zero.mp hU)

/-- **Proposition 4.1 (`lemma:limit-nonlinear1`, momentum case `j \ge 1`).**
For `s > N/2`, `\kappa \in \mathbb{R}`, `p \in \mathbb{N}`, `\psi_0 \in H^s(\mathbb{R}^N,
\mathbb{C})`, `j : Fin N`, and `u \in \mathbb{R}`, there exists `\delta_0 > 0` such that for
every `0 < \delta < \delta_0`, `(NLS)` with constant control `(0, e_j (u / \delta))` admits a
mild solution `\psi_\delta` on `[0, \delta]`, and `\psi_\delta(\delta) \to \exp(-i u P_j) \psi_0`
in `H^s(\mathbb{R}^N, \mathbb{C})` as `\delta \to 0^+`. -/
theorem tendsto_nonlinearSmallTimeLimit_momentum (N : ℕ) {s : ℝ} (hs : (N : ℝ) / 2 < s)
    (κ : ℝ) (p : ℕ) (ψ₀ : StateSpace N s) (j : Fin N) (u : ℝ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
      (∀ δ ∈ Ioo (0 : ℝ) δ₀, ∃ ψ : ℝ → StateSpace N s,
        IsNlsMildSolution N hs κ p (constControl N 0 (Pi.single j (u / δ))) ψ₀ δ ψ) ∧
      ∀ ψ : ℝ → ℝ → StateSpace N s,
        (∀ δ ∈ Ioo (0 : ℝ) δ₀,
          IsNlsMildSolution N hs κ p (constControl N 0 (Pi.single j (u / δ))) ψ₀ δ (ψ δ)) →
        Tendsto (fun δ ↦ ψ δ δ) (𝓝[>] 0) (𝓝 (freePropagator N s 0 (Pi.single j u) ψ₀)) := by
  let Cnl : ℝ :=
    2 * κ ^ 2 * algebraConst N hs ^ (4 * p) * 2 ^ (4 * p + 2) * (‖ψ₀‖ ^ (4 * p + 2) + 1) + 1
  have ha := (pos_algebraConst N hs).le
  have hCnl_pos : 0 < Cnl := by dsimp only [Cnl]; positivity
  let φ : ℝ → StateSpace N s := fun t ↦ freePropagator N s 0 (Pi.single j (t * u)) ψ₀
  have hφ_norm : ∀ t : ℝ, ‖φ t‖ = ‖ψ₀‖ := fun t ↦ norm_freePropagator_apply N s 0 _ ψ₀
  have hdiff_small : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      ∀ t ∈ Icc (0 : ℝ) 1,
        2 * ‖freePropagator N s (δ * t) (Pi.single j (t * u)) ψ₀ -
          freePropagator N s 0 (Pi.single j (t * u)) ψ₀‖ ^ 2 + Cnl * δ ^ 2 < 1 := by
    have hcont_lin :
        Continuous (fun q : ℝ × ℝ ↦
          2 * ‖freePropagator N s (q.1 * q.2) (Pi.single j (q.2 * u)) ψ₀ -
            freePropagator N s 0 (Pi.single j (q.2 * u)) ψ₀‖ ^ 2 + Cnl * q.1 ^ 2) := by
      have hc1 : Continuous (fun q : ℝ × ℝ ↦
          freePropagator N s (q.1 * q.2) (Pi.single j (q.2 * u)) ψ₀) :=
        continuous_iff_continuousAt.mpr fun q₀ ↦
          tendsto_freePropagator_apply N s (continuous_fst.mul continuous_snd).continuousAt.tendsto
            (tendsto_piSingle_snd_mul j u q₀) ψ₀
      have hc2 : Continuous (fun q : ℝ × ℝ ↦
          freePropagator N s 0 (Pi.single j (q.2 * u)) ψ₀) :=
        continuous_iff_continuousAt.mpr fun q₀ ↦
          tendsto_freePropagator_apply N s tendsto_const_nhds
            (tendsto_piSingle_snd_mul j u q₀) ψ₀
      exact (continuous_const.mul ((continuous_norm.comp (hc1.sub hc2)).pow 2)).add
        (continuous_const.mul (continuous_fst.pow 2))
    let g : ℝ × ℝ → ℝ := fun q ↦
      2 * ‖freePropagator N s (q.1 * q.2) (Pi.single j (q.2 * u)) ψ₀ -
        freePropagator N s 0 (Pi.single j (q.2 * u)) ψ₀‖ ^ 2 + Cnl * q.1 ^ 2
    have hcomp : IsCompact ((Icc (-1 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) :=
      isCompact_Icc.prod isCompact_Icc
    obtain ⟨r₀, hr₀, hunif⟩ := Metric.uniformContinuousOn_iff.mp
      (hcomp.uniformContinuousOn_of_continuous hcont_lin.continuousOn) (1 / 2) (by norm_num)
    have hball : ∀ᶠ δ : ℝ in 𝓝 0, ∀ t ∈ Icc (0 : ℝ) 1, g (δ, t) < 1 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min zero_lt_one hr₀)] with δ hδ t ht
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hδ
      have hδ1 : |δ| < 1 := (lt_min_iff.mp hδ).1
      have hδr : |δ| < r₀ := (lt_min_iff.mp hδ).2
      have h1 := hunif (δ, t) ⟨abs_le.mp hδ1.le, ht⟩ (0, t) ⟨⟨by norm_num, by norm_num⟩, ht⟩
        (by
          rw [Prod.dist_eq, Real.dist_eq, sub_zero, dist_self, max_eq_left (abs_nonneg _)]
          exact hδr)
      change dist (g (δ, t)) (g (0, t)) < 1 / 2 at h1
      have h0 : g (0, t) = 0 := by dsimp only [g]; simp
      rw [h0, Real.dist_eq, sub_zero] at h1
      linarith [(abs_lt.mp h1).2]
    exact hball.filter_mono nhdsWithin_le_nhds
  obtain ⟨δ₀, hδ₀, hδ₀_prop⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hdiff_small
  have hsol_bound : ∀ δ ∈ Ioo (0 : ℝ) δ₀,
      ∀ (T : ℝ) (hT : 0 < T) (hTδ : T ≤ δ) (ψ : ℝ → StateSpace N s),
        IsNlsMildSolution N hs κ p (constControl N 0 (Pi.single j (u / δ))) ψ₀ T ψ →
        ∀ t ∈ Icc 0 T, ‖ψ t - φ (t / δ)‖ ≤ 1 := by
    intro δ hδ T hT hTδ ψ hψ
    have hδ_pos : 0 < δ := hδ.1
    let ctrl := constControl N 0 (Pi.single j (u / δ))
    have hkey_ineq : ∀ s_max ∈ Icc (0 : ℝ) (T / δ),
        (∀ r ∈ Icc 0 s_max, ‖ψ (δ * r) - φ r‖ ≤ 1) →
        ∀ r ∈ Icc 0 s_max,
          ‖ψ (δ * r) - φ r‖ ^ 2 ≤
            2 * ‖freePropagator N s (δ * r) (Pi.single j (r * u)) ψ₀ -
              freePropagator N s 0 (Pi.single j (r * u)) ψ₀‖ ^ 2 +
            Cnl * δ ^ 2 * r := by
      intro s_max hs_max hle1 r hr
      have hr1 : r ≤ 1 := hr.2.trans (hs_max.2.trans ((div_le_one hδ_pos).mpr hTδ))
      have hdr_le_T : δ * r ≤ T := by
        calc δ * r ≤ δ * s_max := mul_le_mul_of_nonneg_left hr.2 hδ_pos.le
          _ ≤ δ * (T / δ) := mul_le_mul_of_nonneg_left hs_max.2 hδ_pos.le
          _ = T := by field_simp [hδ_pos.ne']
      have hdr_mem : δ * r ∈ Icc 0 T := ⟨mul_nonneg hδ_pos.le hr.1, hdr_le_T⟩
      rw [hψ.duhamel hdr_mem]
      have hprop_eq : controlPropagator N s ctrl (δ * r) 0 ψ₀ =
          freePropagator N s (δ * r) (Pi.single j (r * u)) ψ₀ := by
        have hctrl_smul : ctrl = constControl N 0 ((1 / δ) • Pi.single j u) := by
          ext t k
          · rfl
          · simp only [ctrl, constControl_apply, Pi.smul_apply, smul_eq_mul, one_div]
            by_cases hkj : k = j
            · subst hkj; simp [div_eq_inv_mul, mul_comm]
            · simp [hkj]
        rw [hctrl_smul, controlPropagator_const_zero_apply]
        congr 2; ext k
        by_cases hkj : k = j
        · subst hkj
          simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same]
          field_simp [hδ_pos.ne']
        · simp [hkj]
      have hlin_eq : ∫ τ in (0 : ℝ)..(δ * r), nlsRhs N hs κ p ctrl (δ * r) τ (ψ τ) =
          ∫ τ in (0 : ℝ)..(δ * r),
            (-Complex.I) • controlPropagator N s ctrl (δ * r) τ (nlsNonlin N hs κ p (ψ τ)) := by
        refine intervalIntegral.integral_congr fun τ _ ↦ ?_
        rw [nlsRhs_def]
        change (-Complex.I) • controlPropagator N s ctrl (δ * r) τ
          (((ctrl τ).1 : ℂ) • potentialMulOp N s (ψ τ) + nlsNonlin N hs κ p (ψ τ)) = _
        simp only [ctrl, constControl_apply, Complex.ofReal_zero, zero_smul, zero_add]
      rw [hprop_eq, hlin_eq, add_sub_right_comm]
      have hadd := norm_add_sq_le_two
        (freePropagator N s (δ * r) (Pi.single j (r * u)) ψ₀ - φ r)
        (∫ τ in (0 : ℝ)..(δ * r),
          (-Complex.I) • controlPropagator N s ctrl (δ * r) τ (nlsNonlin N hs κ p (ψ τ)))
      have hnl_est := norm_integral_nlsNonlin_sq_le hs κ p ctrl 0 (Pi.single j (u / δ)) rfl
        hr.1 hδ_pos hdr_le_T hψ.continuousOn
      have hr0 : 0 ≤ r := hr.1
      have hr_pos_int :
          ∫ y in (0 : ℝ)..r, ‖ψ (δ * y)‖ ^ (4 * p + 2) ≤
            (2 ^ (4 * p + 2) * (‖ψ₀‖ ^ (4 * p + 2) + 1)) * r := by
        have hmaps : Set.MapsTo (fun y : ℝ ↦ δ * y) (Icc 0 r) (Icc 0 T) := fun y hy ↦
          ⟨mul_nonneg hδ_pos.le hy.1,
            (mul_le_mul_of_nonneg_left hy.2 hδ_pos.le).trans hdr_le_T⟩
        have hcont_pow : ContinuousOn (fun y ↦ ‖ψ (δ * y)‖ ^ (4 * p + 2)) (Icc 0 r) :=
          (continuous_norm.comp_continuousOn
            (hψ.continuousOn.comp (continuous_const.mul continuous_id).continuousOn hmaps)).pow _
        refine (intervalIntegral.integral_mono_on hr.1 (hcont_pow.intervalIntegrable_of_Icc hr.1)
          (intervalIntegrable_const (c := 2 ^ (4 * p + 2) * (‖ψ₀‖ ^ (4 * p + 2) + 1)))
          fun y hy ↦ ?_).trans_eq (by simp; ring)
        have hy_le : ‖ψ (δ * y) - φ y‖ ≤ 1 := hle1 y ⟨hy.1, hy.2.trans hr.2⟩
        have htri : ψ (δ * y) = φ y + (ψ (δ * y) - φ y) := (add_sub_cancel (φ y) (ψ (δ * y))).symm
        rw [htri]
        refine (norm_pow_add_le_pow (φ y) (ψ (δ * y) - φ y) (4 * p + 2)).trans ?_
        rw [hφ_norm y]
        gcongr
        exact pow_le_one₀ (norm_nonneg _) hy_le
      have hnl_final :
          2 * ‖∫ τ in (0 : ℝ)..(δ * r),
              (-Complex.I) • controlPropagator N s ctrl (δ * r) τ (nlsNonlin N hs κ p (ψ τ))‖ ^ 2 ≤
            Cnl * δ ^ 2 * r := by
        calc 2 * ‖∫ τ in (0 : ℝ)..(δ * r),
                (-Complex.I) • controlPropagator N s ctrl (δ * r) τ (nlsNonlin N hs κ p (ψ τ))‖ ^ 2
            ≤ 2 * (κ ^ 2 * algebraConst N hs ^ (4 * p) * δ ^ 2 * r *
                ∫ y in (0 : ℝ)..r, ‖ψ (δ * y)‖ ^ (4 * p + 2)) := by
              gcongr
          _ ≤ 2 * (κ ^ 2 * algebraConst N hs ^ (4 * p) * δ ^ 2 * r *
                ((2 ^ (4 * p + 2) * (‖ψ₀‖ ^ (4 * p + 2) + 1)) * r)) := by
              gcongr
          _ ≤ 2 * (κ ^ 2 * algebraConst N hs ^ (4 * p) * δ ^ 2 * r *
                ((2 ^ (4 * p + 2) * (‖ψ₀‖ ^ (4 * p + 2) + 1)) * 1)) := by
              gcongr
          _ ≤ Cnl * δ ^ 2 * r := by
              have h1 : 2 * κ ^ 2 * algebraConst N hs ^ (4 * p) *
                  2 ^ (4 * p + 2) * (‖ψ₀‖ ^ (4 * p + 2) + 1) ≤ Cnl := by
                dsimp only [Cnl]; linarith
              calc 2 * (κ ^ 2 * algebraConst N hs ^ (4 * p) * δ ^ 2 * r *
                    (2 ^ (4 * p + 2) * (‖ψ₀‖ ^ (4 * p + 2) + 1) * 1))
                  = (2 * κ ^ 2 * algebraConst N hs ^ (4 * p) *
                      2 ^ (4 * p + 2) * (‖ψ₀‖ ^ (4 * p + 2) + 1)) * (δ ^ 2 * r) := by ring
                _ ≤ Cnl * (δ ^ 2 * r) := by gcongr
                _ = Cnl * δ ^ 2 * r := by ring
      dsimp only [φ] at hadd ⊢
      linarith [hadd]
    have h_open_lt : ∀ r ∈ Icc (0 : ℝ) (T / δ), ‖ψ (δ * r) - φ r‖ < 1 := by
      let S_bad : Set ℝ := {r ∈ Icc 0 (T / δ) | 1 ≤ ‖ψ (δ * r) - φ r‖}
      by_contra hnot
      simp only [not_forall, not_lt] at hnot
      obtain ⟨r_bad, hr_bad, hge_bad⟩ := hnot
      have hS_ne : S_bad.Nonempty := ⟨r_bad, hr_bad, hge_bad⟩
      have hS_bdd : BddBelow S_bad := ⟨0, fun x hx ↦ hx.1.1⟩
      let r₀ := sInf S_bad
      have hr₀_mem : r₀ ∈ Icc 0 (T / δ) :=
        ⟨le_csInf hS_ne fun x hx ↦ hx.1.1,
          (csInf_le hS_bdd (show r_bad ∈ S_bad from ⟨hr_bad, hge_bad⟩)).trans hr_bad.2⟩
      have hmaps : Set.MapsTo (fun y : ℝ ↦ δ * y) (Icc 0 (T / δ)) (Icc 0 T) := fun y hy ↦
        ⟨mul_nonneg hδ_pos.le hy.1,
          (mul_le_mul_of_nonneg_left hy.2 hδ_pos.le).trans_eq (by field_simp [hδ_pos.ne'])⟩
      have hφ_cont : Continuous φ :=
        continuous_iff_continuousAt.mpr fun y₀ ↦
          tendsto_freePropagator_apply N s tendsto_const_nhds (by
            rw [tendsto_pi_nhds]; intro k
            by_cases hkj : k = j
            · subst hkj
              simpa only [Pi.single_eq_same] using
                (by fun_prop : Continuous fun y : ℝ ↦ y * u).continuousAt.tendsto
            · simp [Pi.single_eq_of_ne hkj]) ψ₀
      have hdiff_cont : ContinuousOn (fun y ↦ ‖ψ (δ * y) - φ y‖) (Icc 0 (T / δ)) :=
        continuous_norm.comp_continuousOn
          ((hψ.continuousOn.comp (continuous_const.mul continuous_id).continuousOn hmaps).sub
            hφ_cont.continuousOn)
      have hbefore : ∀ y ∈ Ico 0 r₀, ‖ψ (δ * y) - φ y‖ < 1 := by
        intro y hy
        by_contra hge
        push Not at hge
        have hy_le : r₀ ≤ y := csInf_le hS_bdd ⟨⟨hy.1, hy.2.le.trans hr₀_mem.2⟩, hge⟩
        linarith [hy.2]
      have hle_at_r₀ : ‖ψ (δ * r₀) - φ r₀‖ ≤ 1 := by
        rcases eq_or_lt_of_le hr₀_mem.1 with h0 | hpos
        · have hz : r₀ = 0 := h0.symm
          rw [hz, mul_zero, hψ.apply_zero]
          simp [φ]
        · have hlim : Tendsto (fun y ↦ ‖ψ (δ * y) - φ y‖) (𝓝[<] r₀) (𝓝 ‖ψ (δ * r₀) - φ r₀‖) := by
            rw [← nhdsWithin_Ioo_eq_nhdsLT hpos]
            exact (hdiff_cont r₀ hr₀_mem).tendsto.mono_left
              (nhdsWithin_mono _ (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hr₀_mem.2)))
          refine le_of_tendsto hlim ?_
          filter_upwards [Ioo_mem_nhdsLT hpos] with y hy
          exact (hbefore y ⟨hy.1.le, hy.2⟩).le
      have hle_on : ∀ y ∈ Icc 0 r₀, ‖ψ (δ * y) - φ y‖ ≤ 1 := fun y hy ↦ by
        rcases eq_or_lt_of_le hy.2 with rfl | hlt
        · exact hle_at_r₀
        · exact (hbefore y ⟨hy.1, hlt⟩).le
      have hr₀_ge1 : 1 ≤ ‖ψ (δ * r₀) - φ r₀‖ := by
        have hsub_cl : IsClosed {y ∈ Icc 0 (T / δ) | 1 ≤ ‖ψ (δ * y) - φ y‖} :=
          hdiff_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
        exact (hsub_cl.csInf_mem hS_ne hS_bdd).2
      have hsq_lt : ‖ψ (δ * r₀) - φ r₀‖ ^ 2 < 1 := by
        have h1 := hkey_ineq r₀ hr₀_mem hle_on r₀ ⟨hr₀_mem.1, le_rfl⟩
        have hr₀_1 : r₀ ≤ 1 := hr₀_mem.2.trans ((div_le_one hδ_pos).mpr hTδ)
        have h_small := hδ₀_prop hδ r₀ ⟨hr₀_mem.1, hr₀_1⟩
        have hCnl_r : Cnl * δ ^ 2 * r₀ ≤ Cnl * δ ^ 2 := by
          have : 0 ≤ Cnl * δ ^ 2 := by positivity
          exact mul_le_of_le_one_right this hr₀_1
        linarith
      nlinarith [norm_nonneg (ψ (δ * r₀) - φ r₀)]
    intro t ht
    let r := t / δ
    have hr_mem : r ∈ Icc 0 (T / δ) :=
      ⟨div_nonneg ht.1 hδ_pos.le, div_le_div_of_nonneg_right ht.2 hδ_pos.le⟩
    have htr : δ * r = t := mul_div_cancel₀ t hδ_pos.ne'
    have h1 := (h_open_lt r hr_mem).le
    rwa [htr] at h1
  refine ⟨δ₀, hδ₀, fun δ hδ ↦ ?_, fun ψ hψ ↦ ?_⟩
  · refine exists_isNlsMildSolution_const_of_bound hs κ p 0 (Pi.single j (u / δ)) ψ₀ hδ.1
      (by positivity : 0 ≤ ‖ψ₀‖ + 1) fun T hT hTδ ψ' hψ' t ht ↦ ?_
    have h1 := hsol_bound δ hδ T hT hTδ ψ' hψ' t ht
    calc ‖ψ' t‖ = ‖φ (t / δ) + (ψ' t - φ (t / δ))‖ := by rw [add_sub_cancel]
      _ ≤ ‖φ (t / δ)‖ + ‖ψ' t - φ (t / δ)‖ := norm_add_le _ _
      _ ≤ ‖ψ₀‖ + 1 := by rw [hφ_norm]; linarith
  · rw [Metric.tendsto_nhds]
    intro ε hε
    have hlim_lin : Tendsto (fun δ : ℝ ↦
        2 * ‖freePropagator N s δ (Pi.single j u) ψ₀ -
          freePropagator N s 0 (Pi.single j u) ψ₀‖ ^ 2 + Cnl * δ ^ 2)
        (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun δ : ℝ ↦
          2 * ‖freePropagator N s δ (Pi.single j u) ψ₀ -
            freePropagator N s 0 (Pi.single j u) ψ₀‖ ^ 2 + Cnl * δ ^ 2) := by
        have hU : Continuous (fun δ : ℝ ↦ freePropagator N s δ (Pi.single j u) ψ₀) :=
          continuous_iff_continuousAt.mpr fun _ ↦
            tendsto_freePropagator_apply N s continuousAt_id tendsto_const_nhds ψ₀
        exact (continuous_const.mul ((continuous_norm.comp (hU.sub continuous_const)).pow 2)).add
          (continuous_const.mul (continuous_pow 2))
      have h0 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using h0
    filter_upwards [Ioo_mem_nhdsGT hδ₀,
      Metric.tendsto_nhds.mp hlim_lin (ε ^ 2) (sq_pos_of_pos hε)] with δ hδ hsmall
    have hδ_pos : 0 < δ := hδ.1
    have hψδ := hψ δ hδ
    have hle1 : ∀ r ∈ Icc (0 : ℝ) 1, ‖ψ δ (δ * r) - φ r‖ ≤ 1 := fun r hr ↦ by
      have hdr_mem : δ * r ∈ Icc 0 δ :=
        ⟨mul_nonneg hδ_pos.le hr.1, mul_le_of_le_one_right hδ_pos.le hr.2⟩
      have hbd := hsol_bound δ hδ δ hδ_pos le_rfl (ψ δ) hψδ (δ * r) hdr_mem
      have hdiv : (δ * r) / δ = r := mul_div_cancel_left₀ r hδ_pos.ne'
      rwa [hdiv] at hbd
    have h1 : ‖ψ δ δ - φ 1‖ ^ 2 ≤
        2 * ‖freePropagator N s δ (Pi.single j u) ψ₀ -
          freePropagator N s 0 (Pi.single j u) ψ₀‖ ^ 2 + Cnl * δ ^ 2 := by
      let ctrl := constControl N 0 (Pi.single j (u / δ))
      have hδ_mem : δ ∈ Icc 0 δ := ⟨hδ_pos.le, le_rfl⟩
      rw [hψδ.duhamel hδ_mem]
      have hprop_eq : controlPropagator N s ctrl δ 0 ψ₀ =
          freePropagator N s δ (Pi.single j u) ψ₀ := by
        have hctrl_smul : ctrl = constControl N 0 ((1 / δ) • Pi.single j u) := by
          ext t k
          · rfl
          · simp only [ctrl, constControl_apply, Pi.smul_apply, smul_eq_mul, one_div]
            by_cases hkj : k = j
            · subst hkj; simp [div_eq_inv_mul, mul_comm]
            · simp [hkj]
        rw [hctrl_smul, controlPropagator_const_zero_apply]
        congr 2; ext k
        by_cases hkj : k = j
        · subst hkj
          simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same]
          field_simp [hδ_pos.ne']
        · simp [hkj]
      have hlin_eq : ∫ τ in (0 : ℝ)..δ, nlsRhs N hs κ p ctrl δ τ (ψ δ τ) =
          ∫ τ in (0 : ℝ)..δ,
            (-Complex.I) • controlPropagator N s ctrl δ τ (nlsNonlin N hs κ p (ψ δ τ)) := by
        refine intervalIntegral.integral_congr fun τ _ ↦ ?_
        rw [nlsRhs_def]
        change (-Complex.I) • controlPropagator N s ctrl δ τ
          (((ctrl τ).1 : ℂ) • potentialMulOp N s (ψ δ τ) + nlsNonlin N hs κ p (ψ δ τ)) = _
        simp only [ctrl, constControl_apply, Complex.ofReal_zero, zero_smul, zero_add]
      have hφ1 : φ 1 = freePropagator N s 0 (Pi.single j u) ψ₀ := by simp [φ]
      rw [hprop_eq, hlin_eq, add_sub_right_comm, hφ1]
      have hadd := norm_add_sq_le_two
        (freePropagator N s δ (Pi.single j u) ψ₀ - freePropagator N s 0 (Pi.single j u) ψ₀)
        (∫ τ in (0 : ℝ)..δ,
          (-Complex.I) • controlPropagator N s ctrl δ τ (nlsNonlin N hs κ p (ψ δ τ)))
      have hnl_est := by
        simpa only [mul_one] using
          norm_integral_nlsNonlin_sq_le hs κ p ctrl 0 (Pi.single j (u / δ)) rfl
            zero_le_one hδ_pos (mul_one δ).le hψδ.continuousOn
      have hr_pos_int :
          ∫ y in (0 : ℝ)..1, ‖ψ δ (δ * y)‖ ^ (4 * p + 2) ≤
            (2 ^ (4 * p + 2) * (‖ψ₀‖ ^ (4 * p + 2) + 1)) * 1 := by
        have hmaps : Set.MapsTo (fun y : ℝ ↦ δ * y) (Icc 0 1) (Icc 0 δ) := fun y hy ↦
          ⟨mul_nonneg hδ_pos.le hy.1, mul_le_of_le_one_right hδ_pos.le hy.2⟩
        have hcont_pow : ContinuousOn (fun y ↦ ‖ψ δ (δ * y)‖ ^ (4 * p + 2)) (Icc 0 1) :=
          (continuous_norm.comp_continuousOn
            (hψδ.continuousOn.comp (continuous_const.mul continuous_id).continuousOn hmaps)).pow _
        refine (intervalIntegral.integral_mono_on zero_le_one
          (hcont_pow.intervalIntegrable_of_Icc zero_le_one)
          (intervalIntegrable_const (c := 2 ^ (4 * p + 2) * (‖ψ₀‖ ^ (4 * p + 2) + 1)))
          fun y hy ↦ ?_).trans_eq (by simp [mul_comm])
        have hy_le : ‖ψ δ (δ * y) - φ y‖ ≤ 1 := hle1 y hy
        have htri : ψ δ (δ * y) = φ y + (ψ δ (δ * y) - φ y) := (add_sub_cancel (φ y) _).symm
        rw [htri]
        refine (norm_pow_add_le_pow (φ y) (ψ δ (δ * y) - φ y) (4 * p + 2)).trans ?_
        rw [hφ_norm y]
        gcongr
        exact pow_le_one₀ (norm_nonneg _) hy_le
      have hnl_final :
          2 * ‖∫ τ in (0 : ℝ)..δ,
              (-Complex.I) • controlPropagator N s ctrl δ τ (nlsNonlin N hs κ p (ψ δ τ))‖ ^ 2 ≤
            Cnl * δ ^ 2 := by
        calc 2 * ‖∫ τ in (0 : ℝ)..δ,
                (-Complex.I) • controlPropagator N s ctrl δ τ (nlsNonlin N hs κ p (ψ δ τ))‖ ^ 2
            ≤ 2 * (κ ^ 2 * algebraConst N hs ^ (4 * p) * δ ^ 2 *
                ∫ y in (0 : ℝ)..1, ‖ψ δ (δ * y)‖ ^ (4 * p + 2)) := by gcongr
          _ ≤ 2 * (κ ^ 2 * algebraConst N hs ^ (4 * p) * δ ^ 2 *
                ((2 ^ (4 * p + 2) * (‖ψ₀‖ ^ (4 * p + 2) + 1)) * 1)) := by gcongr
          _ ≤ Cnl * δ ^ 2 := by
              have h1 : 2 * κ ^ 2 * algebraConst N hs ^ (4 * p) *
                  2 ^ (4 * p + 2) * (‖ψ₀‖ ^ (4 * p + 2) + 1) ≤ Cnl := by
                dsimp only [Cnl]; linarith
              calc 2 * (κ ^ 2 * algebraConst N hs ^ (4 * p) * δ ^ 2 *
                    (2 ^ (4 * p + 2) * (‖ψ₀‖ ^ (4 * p + 2) + 1) * 1))
                  = (2 * κ ^ 2 * algebraConst N hs ^ (4 * p) *
                      2 ^ (4 * p + 2) * (‖ψ₀‖ ^ (4 * p + 2) + 1)) * δ ^ 2 := by ring
                _ ≤ Cnl * δ ^ 2 := by gcongr
      linarith [hadd]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hsmall
    have hlt_sq : ‖ψ δ δ - freePropagator N s 0 (Pi.single j u) ψ₀‖ ^ 2 < ε ^ 2 := by
      simpa [φ] using h1.trans_lt hsmall
    rw [dist_eq_norm]
    exact (abs_lt_of_sq_lt_sq' hlt_sq hε.le).2

private lemma nonlinearSmallTime_potential_key_ineq (N : ℕ) {s : ℝ} (hs : (N : ℝ) / 2 < s)
    (κ : ℝ) (p : ℕ) (ψ₀ : StateSpace N s) (u : ℝ)
    {Mφ : ℝ} (hMφ0 : 0 ≤ Mφ)
    (hφ_bd : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖expMulCLM N hs (-(((t * u : ℝ) : ℂ) • (Complex.I • hermiteMultiSobolev N s 0))) ψ₀‖ ≤ Mφ)
    {δ T : ℝ} (hδ_pos : 0 < δ) (hδ_le1 : δ ≤ 1) (_hT : 0 < T) (hTδ : T ≤ δ)
    (ψ : ℝ → StateSpace N s)
    (hψ : IsNlsMildSolution N hs κ p (constControl N (u / δ) 0) ψ₀ T ψ)
    (s_max : ℝ) (hs_max : s_max ∈ Icc (0 : ℝ) (T / δ))
    (hle1 : ∀ r ∈ Icc 0 s_max,
      ‖ψ (δ * r) -
        expMulCLM N hs (-(((r * u : ℝ) : ℂ) • (Complex.I • hermiteMultiSobolev N s 0))) ψ₀‖ ≤ 1)
    (r : ℝ) (hr : r ∈ Icc 0 s_max) :
    ‖ψ (δ * r) -
        expMulCLM N hs (-(((r * u : ℝ) : ℂ) • (Complex.I • hermiteMultiSobolev N s 0))) ψ₀‖ ^ 2 ≤
      ((4 * (1 + u ^ 2 * ‖potentialMulOp N s‖ ^ 2) + 1) *
          sSup ((fun t : ℝ ↦
            ‖linearPotentialPropagator N s (u / δ) (δ * t) ψ₀ -
              expMulCLM N hs
                (-(((t * u : ℝ) : ℂ) • (Complex.I • hermiteMultiSobolev N s 0))) ψ₀‖ ^ 2) ''
            Icc (0 : ℝ) 1) +
        (4 * κ ^ 2 * algebraConst N hs ^ (4 * p) * 2 ^ (4 * p + 2) *
          (Mφ ^ (4 * p + 2) + 1) + 1) * δ ^ 2) *
        Real.exp (((4 * u ^ 2 * ‖potentialMulOp N s‖ ^ 2 + 1) +
          (4 * κ ^ 2 * algebraConst N hs ^ (4 * p) * 2 ^ (4 * p + 2) *
            (Mφ ^ (4 * p + 2) + 1) + 1)) * r) := by
  let φ : ℝ → StateSpace N s := fun t ↦
    expMulCLM N hs (-(((t * u : ℝ) : ℂ) • (Complex.I • hermiteMultiSobolev N s 0))) ψ₀
  have hφ_cont : Continuous φ :=
    continuous_iff_continuousAt.mpr fun t₀ ↦ tendsto_expMulCLM_apply hs
      ((by fun_prop : Continuous fun t : ℝ ↦
        -(((t * u : ℝ) : ℂ) • (Complex.I • hermiteMultiSobolev N s 0))).continuousAt.tendsto) ψ₀
  have hφ_norm_pow : ∀ t ∈ Icc (0 : ℝ) 1, ‖φ t‖ ^ (4 * p + 2) ≤ Mφ ^ (4 * p + 2) := fun t ht ↦
    pow_le_pow_left₀ (norm_nonneg _) (hφ_bd t ht) _
  let K_u : ℝ := 4 * (1 + u ^ 2 * ‖potentialMulOp N s‖ ^ 2) + 1
  let K_g : ℝ := 4 * u ^ 2 * ‖potentialMulOp N s‖ ^ 2 + 1
  let K_nl : ℝ :=
    4 * κ ^ 2 * algebraConst N hs ^ (4 * p) * 2 ^ (4 * p + 2) * (Mφ ^ (4 * p + 2) + 1) + 1
  have ha := (pos_algebraConst N hs).le
  have hKu_pos : 0 < K_u := by dsimp only [K_u]; positivity
  have hKg_pos : 0 < K_g := by dsimp only [K_g]; positivity
  have hKnl_pos : 0 < K_nl := by dsimp only [K_nl]; positivity
  let C_gr : ℝ := K_g + K_nl
  have hCgr_nn : 0 ≤ C_gr := by dsimp only [C_gr]; positivity
  let ctrl := constControl N (u / δ) 0
  let supLin := sSup ((fun t : ℝ ↦
    ‖linearPotentialPropagator N s (u / δ) (δ * t) ψ₀ - φ t‖ ^ 2) '' Icc (0 : ℝ) 1)
  have hsup_bdd : BddAbove ((fun t : ℝ ↦
      ‖linearPotentialPropagator N s (u / δ) (δ * t) ψ₀ - φ t‖ ^ 2) '' Icc (0 : ℝ) 1) := by
    refine isCompact_Icc.bddAbove_image ((continuous_norm.comp_continuousOn ?_).pow 2)
    exact ((continuousOn_linearPotentialPropagator_apply N s (u / δ) ψ₀).comp
      (continuous_const.mul continuous_id).continuousOn
      fun t (ht : t ∈ Icc 0 1) ↦ mul_nonneg hδ_pos.le ht.1).sub hφ_cont.continuousOn
  have hsup_nn : 0 ≤ supLin := Real.sSup_nonneg (by rintro _ ⟨t, _, rfl⟩; positivity)
  have hlin_pt : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖linearPotentialPropagator N s (u / δ) (δ * t) ψ₀ - φ t‖ ^ 2 ≤ supLin := fun t ht ↦
    le_csSup hsup_bdd ⟨t, ht, rfl⟩
  have hmaps_s : Set.MapsTo (fun y : ℝ ↦ δ * y) (Icc 0 s_max) (Icc 0 T) := fun y hy ↦
    ⟨mul_nonneg hδ_pos.le hy.1,
      (mul_le_mul_of_nonneg_left hy.2 hδ_pos.le).trans
        ((mul_le_mul_of_nonneg_left hs_max.2 hδ_pos.le).trans_eq (by field_simp [hδ_pos.ne']))⟩
  have hdiff_cont : ContinuousOn (fun y ↦ ‖ψ (δ * y) - φ y‖ ^ 2) (Icc 0 s_max) :=
    (continuous_norm.comp_continuousOn
      ((hψ.continuousOn.comp (continuous_const.mul continuous_id).continuousOn hmaps_s).sub
        hφ_cont.continuousOn)).pow 2
  have hgron : ∀ y ∈ Icc (0 : ℝ) s_max,
      ‖ψ (δ * y) - φ y‖ ^ 2 ≤
        (K_u * supLin + K_nl * δ ^ 2) +
          C_gr * ∫ z in (0 : ℝ)..y, ‖ψ (δ * z) - φ z‖ ^ 2 := by
    intro y hy
    have hy1 : y ≤ 1 := hy.2.trans (hs_max.2.trans ((div_le_one hδ_pos).mpr hTδ))
    have hdy_le_T : δ * y ≤ T := (hmaps_s hy).2
    have hdy_mem : δ * y ∈ Icc 0 T := hmaps_s hy
    have hdy_nn : 0 ≤ δ * y := mul_nonneg hδ_pos.le hy.1
    rw [hψ.duhamel hdy_mem]
    have hlin_duh := linearPotentialPropagator_duhamel N s (u / δ) ψ₀ hdy_nn
    have hU_eq : controlPropagator N s ctrl (δ * y) 0 ψ₀ =
        freePropagator N s (δ * y) 0 ψ₀ := by
      rw [controlPropagator_const_potential_apply, sub_zero]
    have hrhs_split : ∫ τ in (0 : ℝ)..(δ * y), nlsRhs N hs κ p ctrl (δ * y) τ (ψ τ) =
        (∫ τ in (0 : ℝ)..(δ * y), (-Complex.I) • freePropagator N s (δ * y - τ) 0
          ((u / δ) • potentialMulOp N s (ψ τ))) +
        (∫ τ in (0 : ℝ)..(δ * y), (-Complex.I) • freePropagator N s (δ * y - τ) 0
          (nlsNonlin N hs κ p (ψ τ))) := by
      have hint_all := intervalIntegrable_nlsRhs hs κ p _hT.le
        (IsPiecewiseConstantOn.const _hT.le (u / δ) 0).intervalIntegrable.1
        (IsPiecewiseConstantOn.const _hT.le (u / δ) 0).intervalIntegrable.2
        hψ.continuousOn hdy_mem
      have hcont_1 : ContinuousOn (fun τ ↦ (-Complex.I) • freePropagator N s (δ * y - τ) 0
            (((u / δ : ℝ) : ℂ) • potentialMulOp N s (ψ τ))) (Icc 0 (δ * y)) := by
        refine ContinuousOn.smul
          (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (-Complex.I : ℂ)) _) fun τ₀ hτ₀ ↦ ?_
        have hτT : τ₀ ∈ Icc 0 T := ⟨hτ₀.1, hτ₀.2.trans hdy_le_T⟩
        have hfst : Tendsto (fun τ : ℝ ↦ δ * y - τ) (𝓝[Icc 0 (δ * y)] τ₀)
            (𝓝 (δ * y - τ₀)) :=
          (continuous_const.sub continuous_id).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds
        have hsnd : Tendsto (fun τ : ℝ ↦ ((u / δ : ℝ) : ℂ) • potentialMulOp N s (ψ τ))
            (𝓝[Icc 0 (δ * y)] τ₀)
            (𝓝 (((u / δ : ℝ) : ℂ) • potentialMulOp N s (ψ τ₀))) :=
          ((potentialMulOp N s).continuous.const_smul
            ((u / δ : ℝ) : ℂ)).continuousAt.tendsto.comp
            ((hψ.continuousOn τ₀ hτT).tendsto.mono_left
              (nhdsWithin_mono _ (Icc_subset_Icc_right hdy_le_T)))
        have hU : Tendsto (fun τ : ℝ ↦ freePropagator N s (δ * y - τ) 0
            (((u / δ : ℝ) : ℂ) • potentialMulOp N s (ψ τ₀)))
            (𝓝[Icc 0 (δ * y)] τ₀)
            (𝓝 (freePropagator N s (δ * y - τ₀) 0
              (((u / δ : ℝ) : ℂ) • potentialMulOp N s (ψ τ₀)))) :=
          tendsto_freePropagator_apply N s hfst tendsto_const_nhds _
        rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
        have hbd : ∀ τ : ℝ,
            ‖freePropagator N s (δ * y - τ) 0
                (((u / δ : ℝ) : ℂ) • potentialMulOp N s (ψ τ)) -
              freePropagator N s (δ * y - τ₀) 0
                (((u / δ : ℝ) : ℂ) • potentialMulOp N s (ψ τ₀))‖ ≤
              ‖((u / δ : ℝ) : ℂ) • potentialMulOp N s (ψ τ) -
                ((u / δ : ℝ) : ℂ) • potentialMulOp N s (ψ τ₀)‖ +
              ‖freePropagator N s (δ * y - τ) 0
                  (((u / δ : ℝ) : ℂ) • potentialMulOp N s (ψ τ₀)) -
                freePropagator N s (δ * y - τ₀) 0
                  (((u / δ : ℝ) : ℂ) • potentialMulOp N s (ψ τ₀))‖ := by
          intro τ
          have htri :
              freePropagator N s (δ * y - τ) 0
                  (((u / δ : ℝ) : ℂ) • potentialMulOp N s (ψ τ)) -
                freePropagator N s (δ * y - τ₀) 0
                  (((u / δ : ℝ) : ℂ) • potentialMulOp N s (ψ τ₀)) =
                freePropagator N s (δ * y - τ) 0
                  (((u / δ : ℝ) : ℂ) • potentialMulOp N s (ψ τ) -
                    ((u / δ : ℝ) : ℂ) • potentialMulOp N s (ψ τ₀)) +
                (freePropagator N s (δ * y - τ) 0
                    (((u / δ : ℝ) : ℂ) • potentialMulOp N s (ψ τ₀)) -
                  freePropagator N s (δ * y - τ₀) 0
                    (((u / δ : ℝ) : ℂ) • potentialMulOp N s (ψ τ₀))) := by
            rw [map_sub]; abel
          rw [htri]
          exact (norm_add_le _ _).trans_eq (by rw [norm_freePropagator_apply])
        refine squeeze_zero (fun _ ↦ norm_nonneg _) hbd ?_
        simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hsnd).add
          (tendsto_iff_norm_sub_tendsto_zero.mp hU)
      have h1_int : IntervalIntegrable (fun τ ↦ (-Complex.I) • freePropagator N s (δ * y - τ) 0
          ((u / δ) • potentialMulOp N s (ψ τ))) volume 0 (δ * y) := by
        simpa only [real_smul_eq_ofReal_smul_nl] using
          hcont_1.intervalIntegrable_of_Icc hdy_nn
      have h2_int : IntervalIntegrable (fun τ ↦ (-Complex.I) • freePropagator N s (δ * y - τ) 0
          (nlsNonlin N hs κ p (ψ τ))) volume 0 (δ * y) := by
        have hfun_eq : (fun τ ↦ (-Complex.I) • freePropagator N s (δ * y - τ) 0
            (nlsNonlin N hs κ p (ψ τ))) =
            fun τ ↦ nlsRhs N hs κ p ctrl (δ * y) τ (ψ τ) -
              (-Complex.I) • freePropagator N s (δ * y - τ) 0
                ((u / δ) • potentialMulOp N s (ψ τ)) := by
          funext τ
          rw [nlsRhs_def]
          simp only [ctrl, constControl_apply, controlPropagator_const_potential_apply,
            map_add, smul_add, add_sub_cancel_left]
        rw [hfun_eq]
        exact hint_all.sub h1_int
      have hcongr : (fun τ ↦ nlsRhs N hs κ p ctrl (δ * y) τ (ψ τ)) =
          fun τ ↦ (-Complex.I) • freePropagator N s (δ * y - τ) 0
            ((u / δ) • potentialMulOp N s (ψ τ)) +
            (-Complex.I) • freePropagator N s (δ * y - τ) 0 (nlsNonlin N hs κ p (ψ τ)) := by
        funext τ
        rw [nlsRhs_def]
        simp only [ctrl, constControl_apply, controlPropagator_const_potential_apply,
          map_add, smul_add]
      rw [hcongr]
      exact intervalIntegral.integral_add h1_int h2_int
    have hlin_scaled :
        (∫ τ in (0 : ℝ)..(δ * y), (-Complex.I) • freePropagator N s (δ * y - τ) 0
          ((u / δ) • potentialMulOp N s (ψ τ))) -
        (∫ τ in (0 : ℝ)..(δ * y), (-Complex.I) • freePropagator N s (δ * y - τ) 0
          ((u / δ) • potentialMulOp N s
            (linearPotentialPropagator N s (u / δ) τ ψ₀))) =
        ∫ z in (0 : ℝ)..y, (-Complex.I) • freePropagator N s (δ * (y - z)) 0
          ((u : ℂ) • potentialMulOp N s
            (ψ (δ * z) - linearPotentialPropagator N s (u / δ) (δ * z) ψ₀)) := by
      have hrescale : ∀ w : ℝ → StateSpace N s,
          (∫ τ in (0 : ℝ)..(δ * y), (-Complex.I) • freePropagator N s (δ * y - τ) 0
            ((u / δ) • potentialMulOp N s (w τ))) =
          ∫ z in (0 : ℝ)..y, (-Complex.I) • freePropagator N s (δ * (y - z)) 0
            ((u : ℂ) • potentialMulOp N s (w (δ * z))) := fun w ↦ by
        have hs1 := intervalIntegral.smul_integral_comp_mul_left
          (f := fun τ ↦ (-Complex.I) • freePropagator N s (δ * y - τ) 0
            ((u / δ) • potentialMulOp N s (w τ))) δ (a := 0) (b := y)
        rw [mul_zero] at hs1
        rw [← hs1, ← intervalIntegral.integral_smul]
        refine intervalIntegral.integral_congr fun z _ ↦ ?_
        rw [real_smul_eq_ofReal_smul_nl (u / δ), ← IsScalarTower.algebraMap_smul ℂ δ,
          map_smul, map_smul, show δ * y - δ * z = δ * (y - z) by ring]
        refine BesselPotentialSpace.ext (DFunLike.ext _ _ fun g ↦ ?_)
        simp only [BesselPotentialSpace.toDistr_smul, FunLike.coe_smul, Pi.smul_apply,
          smul_eq_mul]
        rw [← mul_assoc, ← mul_assoc, ← mul_assoc]; congr 1
        change (δ : ℂ) * (-Complex.I) * ((u / δ : ℝ) : ℂ) = (-Complex.I) * (u : ℂ)
        rw [Complex.ofReal_div, mul_comm (δ : ℂ) (-Complex.I), mul_assoc,
          mul_div_cancel₀ (u : ℂ) (Complex.ofReal_ne_zero.mpr hδ_pos.ne')]
      have hcont_l := continuousOn_freePropagator_potentialDiff (δ := δ) (y := y)
        (w := fun z ↦ linearPotentialPropagator N s (u / δ) (δ * z) ψ₀) u
        ((continuousOn_linearPotentialPropagator_apply N s (u / δ) ψ₀).comp
          (continuous_const.mul continuous_id).continuousOn
          fun z hz ↦ mul_nonneg hδ_pos.le hz.1)
      have hcont_ψ := continuousOn_freePropagator_potentialDiff (δ := δ) (y := y)
        (w := fun z ↦ ψ (δ * z)) u
        (hψ.continuousOn.comp (continuous_const.mul continuous_id).continuousOn
          fun z (hz : z ∈ Icc 0 y) ↦ hmaps_s ⟨hz.1, hz.2.trans hy.2⟩)
      rw [hrescale ψ, hrescale (fun τ ↦ linearPotentialPropagator N s (u / δ) τ ψ₀),
        ← intervalIntegral.integral_sub (hcont_ψ.intervalIntegrable_of_Icc hy.1)
          (hcont_l.intervalIntegrable_of_Icc hy.1)]
      refine intervalIntegral.integral_congr fun z _ ↦ ?_
      simp only [← smul_sub, ← map_sub]
    have hterm0 :
        controlPropagator N s ctrl (δ * y) 0 ψ₀ +
            (∫ τ in (0 : ℝ)..(δ * y), nlsRhs N hs κ p ctrl (δ * y) τ (ψ τ)) - φ y =
          (linearPotentialPropagator N s (u / δ) (δ * y) ψ₀ - φ y) +
          (∫ z in (0 : ℝ)..y, (-Complex.I) • freePropagator N s (δ * (y - z)) 0
            ((u : ℂ) • potentialMulOp N s
              (φ z - linearPotentialPropagator N s (u / δ) (δ * z) ψ₀))) +
          (∫ z in (0 : ℝ)..y, (-Complex.I) • freePropagator N s (δ * (y - z)) 0
            ((u : ℂ) • potentialMulOp N s (ψ (δ * z) - φ z))) +
          (∫ τ in (0 : ℝ)..(δ * y), (-Complex.I) • freePropagator N s (δ * y - τ) 0
            (nlsNonlin N hs κ p (ψ τ))) := by
      have hlin_pt_split :
          (∫ z in (0 : ℝ)..y, (-Complex.I) • freePropagator N s (δ * (y - z)) 0
            ((u : ℂ) • potentialMulOp N s
              (ψ (δ * z) - linearPotentialPropagator N s (u / δ) (δ * z) ψ₀))) =
          (∫ z in (0 : ℝ)..y, (-Complex.I) • freePropagator N s (δ * (y - z)) 0
            ((u : ℂ) • potentialMulOp N s
              (φ z - linearPotentialPropagator N s (u / δ) (δ * z) ψ₀))) +
          (∫ z in (0 : ℝ)..y, (-Complex.I) • freePropagator N s (δ * (y - z)) 0
            ((u : ℂ) • potentialMulOp N s (ψ (δ * z) - φ z))) := by
        have hcontA := continuousOn_freePropagator_potentialDiff (δ := δ) (y := y)
          (w := fun z ↦ φ z - linearPotentialPropagator N s (u / δ) (δ * z) ψ₀) u
          (hφ_cont.continuousOn.sub
            ((continuousOn_linearPotentialPropagator_apply N s (u / δ) ψ₀).comp
              (continuous_const.mul continuous_id).continuousOn
              fun z hz ↦ mul_nonneg hδ_pos.le hz.1))
        have hcontB := continuousOn_freePropagator_potentialDiff (δ := δ) (y := y)
          (w := fun z ↦ ψ (δ * z) - φ z) u
          ((hψ.continuousOn.comp (continuous_const.mul continuous_id).continuousOn
            fun z (hz : z ∈ Icc 0 y) ↦ hmaps_s ⟨hz.1, hz.2.trans hy.2⟩).sub
            hφ_cont.continuousOn)
        rw [← intervalIntegral.integral_add (hcontA.intervalIntegrable_of_Icc hy.1)
          (hcontB.intervalIntegrable_of_Icc hy.1)]
        refine intervalIntegral.integral_congr fun z _ ↦ ?_
        simp only [← smul_add, ← map_add]
        congr 5; abel
      have h_lhs : controlPropagator N s ctrl (δ * y) 0 ψ₀ +
            ∫ τ in (0 : ℝ)..(δ * y), nlsRhs N hs κ p ctrl (δ * y) τ (ψ τ) =
          freePropagator N s (δ * y) 0 ψ₀ +
            ((∫ τ in (0 : ℝ)..(δ * y), (-Complex.I) • freePropagator N s (δ * y - τ) 0
              ((u / δ) • potentialMulOp N s (ψ τ))) +
            (∫ τ in (0 : ℝ)..(δ * y), (-Complex.I) • freePropagator N s (δ * y - τ) 0
              (nlsNonlin N hs κ p (ψ τ)))) :=
        congrArg₂ (· + ·) hU_eq hrhs_split
      have hlin_rw : freePropagator N s (δ * y) 0 ψ₀ +
          (∫ τ in (0 : ℝ)..(δ * y), (-Complex.I) • freePropagator N s (δ * y - τ) 0
            ((u / δ) • potentialMulOp N s (ψ τ))) =
          linearPotentialPropagator N s (u / δ) (δ * y) ψ₀ +
          ((∫ τ in (0 : ℝ)..(δ * y), (-Complex.I) • freePropagator N s (δ * y - τ) 0
            ((u / δ) • potentialMulOp N s (ψ τ))) -
           (∫ τ in (0 : ℝ)..(δ * y), (-Complex.I) • freePropagator N s (δ * y - τ) 0
            ((u / δ) • potentialMulOp N s (linearPotentialPropagator N s (u / δ) τ ψ₀)))) := by
        rw [hlin_duh]; abel
      refine (congrArg (· - φ y) h_lhs).trans ?_
      calc freePropagator N s (δ * y) 0 ψ₀ +
            ((∫ τ in (0 : ℝ)..(δ * y), (-Complex.I) • freePropagator N s (δ * y - τ) 0
              ((u / δ) • potentialMulOp N s (ψ τ))) +
            (∫ τ in (0 : ℝ)..(δ * y), (-Complex.I) • freePropagator N s (δ * y - τ) 0
              (nlsNonlin N hs κ p (ψ τ)))) - φ y
          = (freePropagator N s (δ * y) 0 ψ₀ +
              (∫ τ in (0 : ℝ)..(δ * y), (-Complex.I) • freePropagator N s (δ * y - τ) 0
                ((u / δ) • potentialMulOp N s (ψ τ)))) +
              (∫ τ in (0 : ℝ)..(δ * y), (-Complex.I) • freePropagator N s (δ * y - τ) 0
                (nlsNonlin N hs κ p (ψ τ))) - φ y := by abel
        _ = (linearPotentialPropagator N s (u / δ) (δ * y) ψ₀ +
              ((∫ τ in (0 : ℝ)..(δ * y), (-Complex.I) • freePropagator N s (δ * y - τ) 0
                ((u / δ) • potentialMulOp N s (ψ τ))) -
               (∫ τ in (0 : ℝ)..(δ * y), (-Complex.I) • freePropagator N s (δ * y - τ) 0
                ((u / δ) • potentialMulOp N s
                  (linearPotentialPropagator N s (u / δ) τ ψ₀))))) +
              (∫ τ in (0 : ℝ)..(δ * y), (-Complex.I) • freePropagator N s (δ * y - τ) 0
                (nlsNonlin N hs κ p (ψ τ))) - φ y := by rw [hlin_rw]
        _ = (linearPotentialPropagator N s (u / δ) (δ * y) ψ₀ - φ y) +
              (∫ z in (0 : ℝ)..y, (-Complex.I) • freePropagator N s (δ * (y - z)) 0
                ((u : ℂ) • potentialMulOp N s
                  (φ z - linearPotentialPropagator N s (u / δ) (δ * z) ψ₀))) +
              (∫ z in (0 : ℝ)..y, (-Complex.I) • freePropagator N s (δ * (y - z)) 0
                ((u : ℂ) • potentialMulOp N s (ψ (δ * z) - φ z))) +
              (∫ τ in (0 : ℝ)..(δ * y), (-Complex.I) • freePropagator N s (δ * y - τ) 0
                (nlsNonlin N hs κ p (ψ τ))) := by
            rw [hlin_scaled, hlin_pt_split]; abel
    rw [show (controlPropagator N s (constControl N (u / δ) 0) (δ * y) 0) ψ₀ +
        (∫ τ in (0 : ℝ)..(δ * y), nlsRhs N hs κ p (constControl N (u / δ) 0) (δ * y) τ (ψ τ)) -
        φ y =
      (linearPotentialPropagator N s (u / δ) (δ * y) ψ₀ - φ y) +
        (∫ z in (0 : ℝ)..y, (-Complex.I) • freePropagator N s (δ * (y - z)) 0
          ((u : ℂ) • potentialMulOp N s
            (φ z - linearPotentialPropagator N s (u / δ) (δ * z) ψ₀))) +
        (∫ z in (0 : ℝ)..y, (-Complex.I) • freePropagator N s (δ * (y - z)) 0
          ((u : ℂ) • potentialMulOp N s (ψ (δ * z) - φ z))) +
        (∫ τ in (0 : ℝ)..(δ * y), (-Complex.I) • freePropagator N s (δ * y - τ) 0
          (nlsNonlin N hs κ p (ψ τ))) from hterm0]
    have ha_bd :
        ‖linearPotentialPropagator N s (u / δ) (δ * y) ψ₀ - φ y‖ ^ 2 ≤ supLin :=
      hlin_pt y ⟨hy.1, hy1⟩
    have hb_bd :
        ‖∫ z in (0 : ℝ)..y, (-Complex.I) • freePropagator N s (δ * (y - z)) 0
            ((u : ℂ) • potentialMulOp N s
              (φ z - linearPotentialPropagator N s (u / δ) (δ * z) ψ₀))‖ ^ 2 ≤
          u ^ 2 * ‖potentialMulOp N s‖ ^ 2 * supLin := by
      let hb_fn : ℝ → ℝ := fun z ↦
        ‖φ z - linearPotentialPropagator N s (u / δ) (δ * z) ψ₀‖
      have hcont_diff : ContinuousOn
          (fun z ↦ φ z - linearPotentialPropagator N s (u / δ) (δ * z) ψ₀) (Icc 0 y) :=
        hφ_cont.continuousOn.sub
          ((continuousOn_linearPotentialPropagator_apply N s (u / δ) ψ₀).comp
            (continuous_const.mul continuous_id).continuousOn
            fun z hz ↦ mul_nonneg hδ_pos.le hz.1)
      have hcont_b : ContinuousOn hb_fn (Icc 0 y) := continuous_norm.comp_continuousOn hcont_diff
      have hcont_int := continuousOn_freePropagator_potentialDiff (δ := δ) (y := y) u
        hcont_diff
      have hnorm_b :
          ‖∫ z in (0 : ℝ)..y, (-Complex.I) • freePropagator N s (δ * (y - z)) 0
              ((u : ℂ) • potentialMulOp N s
                (φ z - linearPotentialPropagator N s (u / δ) (δ * z) ψ₀))‖ ≤
            (|u| * ‖potentialMulOp N s‖) * ∫ z in (0 : ℝ)..y, hb_fn z := by
        rw [← intervalIntegral.integral_const_mul]
        refine (intervalIntegral.norm_integral_le_integral_norm hy.1).trans ?_
        refine intervalIntegral.integral_mono_on hy.1
          ((continuous_norm.comp_continuousOn hcont_int).intervalIntegrable_of_Icc hy.1)
          ((hcont_b.intervalIntegrable_of_Icc hy.1).const_mul _) fun z _ ↦ ?_
        rw [norm_smul, norm_neg, Complex.norm_I, one_mul, norm_freePropagator_apply,
          norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
        gcongr
        exact (potentialMulOp N s).le_opNorm _
      have hcs_b := sq_integral_le_sub_mul_integral_sq hy.1 hcont_b
      rw [sub_zero] at hcs_b
      have hbd_b : ∫ z in (0 : ℝ)..y, hb_fn z ^ 2 ≤ y * supLin := by
        refine (intervalIntegral.integral_mono_on hy.1
          ((hcont_b.pow 2).intervalIntegrable_of_Icc hy.1)
          (intervalIntegrable_const (c := supLin)) fun z hz ↦ ?_).trans_eq (by simp)
        dsimp only [hb_fn, Pi.pow_apply]
        rw [norm_sub_rev]
        exact hlin_pt z ⟨hz.1, hz.2.trans hy1⟩
      have hsq_int :
          ‖∫ z in (0 : ℝ)..y, (-Complex.I) • freePropagator N s (δ * (y - z)) 0
              ((u : ℂ) • potentialMulOp N s
                (φ z - linearPotentialPropagator N s (u / δ) (δ * z) ψ₀))‖ ^ 2 ≤
            (|u| * ‖potentialMulOp N s‖) ^ 2 * (y * (y * supLin)) := by
        refine (pow_le_pow_left₀ (norm_nonneg _) hnorm_b 2).trans ?_
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (hcs_b.trans (mul_le_mul_of_nonneg_left hbd_b hy.1))
          (by positivity)
      refine hsq_int.trans ?_
      rw [mul_pow, sq_abs]
      have hmul : y * (y * supLin) = y ^ 2 * supLin := by ring
      rw [hmul]
      have hysq : y ^ 2 ≤ 1 := pow_le_one₀ hy.1 hy1
      have hprod_nn : 0 ≤ u ^ 2 * ‖potentialMulOp N s‖ ^ 2 * supLin := by positivity
      calc u ^ 2 * ‖potentialMulOp N s‖ ^ 2 * (y ^ 2 * supLin)
          = (u ^ 2 * ‖potentialMulOp N s‖ ^ 2 * supLin) * y ^ 2 := by ring
        _ ≤ (u ^ 2 * ‖potentialMulOp N s‖ ^ 2 * supLin) * 1 :=
            mul_le_mul_of_nonneg_left hysq hprod_nn
        _ = u ^ 2 * ‖potentialMulOp N s‖ ^ 2 * supLin := mul_one _
    have hc_bd :
        ‖∫ z in (0 : ℝ)..y, (-Complex.I) • freePropagator N s (δ * (y - z)) 0
            ((u : ℂ) • potentialMulOp N s (ψ (δ * z) - φ z))‖ ^ 2 ≤
          u ^ 2 * ‖potentialMulOp N s‖ ^ 2 * ∫ z in (0 : ℝ)..y, ‖ψ (δ * z) - φ z‖ ^ 2 := by
      let hc_fn : ℝ → ℝ := fun z ↦ ‖ψ (δ * z) - φ z‖
      have hcont_diff : ContinuousOn (fun z ↦ ψ (δ * z) - φ z) (Icc 0 y) :=
        (hψ.continuousOn.comp (continuous_const.mul continuous_id).continuousOn
          (fun z (hz : z ∈ Icc 0 y) ↦ hmaps_s ⟨hz.1, hz.2.trans hy.2⟩)).sub hφ_cont.continuousOn
      have hcont_c : ContinuousOn hc_fn (Icc 0 y) := continuous_norm.comp_continuousOn hcont_diff
      have hcont_int := continuousOn_freePropagator_potentialDiff (δ := δ) (y := y) u
        hcont_diff
      have hnorm_c :
          ‖∫ z in (0 : ℝ)..y, (-Complex.I) • freePropagator N s (δ * (y - z)) 0
              ((u : ℂ) • potentialMulOp N s (ψ (δ * z) - φ z))‖ ≤
            (|u| * ‖potentialMulOp N s‖) * ∫ z in (0 : ℝ)..y, hc_fn z := by
        rw [← intervalIntegral.integral_const_mul]
        refine (intervalIntegral.norm_integral_le_integral_norm hy.1).trans ?_
        refine intervalIntegral.integral_mono_on hy.1
          ((continuous_norm.comp_continuousOn hcont_int).intervalIntegrable_of_Icc hy.1)
          ((hcont_c.intervalIntegrable_of_Icc hy.1).const_mul _) fun z _ ↦ ?_
        rw [norm_smul, norm_neg, Complex.norm_I, one_mul, norm_freePropagator_apply,
          norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
        gcongr
        exact (potentialMulOp N s).le_opNorm _
      have hcs_c := sq_integral_le_sub_mul_integral_sq hy.1 hcont_c
      rw [sub_zero] at hcs_c
      refine (pow_le_pow_left₀ (norm_nonneg _) hnorm_c 2).trans ?_
      rw [mul_pow, mul_pow, sq_abs]
      have hy_int_nn : 0 ≤ ∫ z in (0 : ℝ)..y, hc_fn z ^ 2 :=
        intervalIntegral.integral_nonneg hy.1 fun _ _ ↦ sq_nonneg _
      calc u ^ 2 * ‖potentialMulOp N s‖ ^ 2 * (∫ z in (0 : ℝ)..y, hc_fn z) ^ 2
          ≤ u ^ 2 * ‖potentialMulOp N s‖ ^ 2 * (y * ∫ z in (0 : ℝ)..y, hc_fn z ^ 2) := by
            gcongr
        _ ≤ u ^ 2 * ‖potentialMulOp N s‖ ^ 2 * (1 * ∫ z in (0 : ℝ)..y, hc_fn z ^ 2) := by
            gcongr
        _ = u ^ 2 * ‖potentialMulOp N s‖ ^ 2 * ∫ z in (0 : ℝ)..y, ‖ψ (δ * z) - φ z‖ ^ 2 := by
            ring
    have hd_bd :
        ‖∫ τ in (0 : ℝ)..(δ * y), (-Complex.I) • freePropagator N s (δ * y - τ) 0
            (nlsNonlin N hs κ p (ψ τ))‖ ^ 2 ≤
          κ ^ 2 * algebraConst N hs ^ (4 * p) * δ ^ 2 * 2 ^ (4 * p + 2) *
            ((Mφ ^ (4 * p + 2) + 1) + ∫ z in (0 : ℝ)..y, ‖ψ (δ * z) - φ z‖ ^ 2) := by
      have hraw := norm_integral_nlsNonlin_sq_le hs κ p ctrl (u / δ) 0 rfl hy.1 hδ_pos
        hdy_le_T hψ.continuousOn
      have hrw : ∀ τ, controlPropagator N s ctrl (δ * y) τ =
          freePropagator N s (δ * y - τ) 0 := fun τ ↦
        controlPropagator_const_potential_apply (u / δ) (δ * y) τ
      simp_rw [hrw] at hraw
      have hint_pow :
          ∫ z in (0 : ℝ)..y, ‖ψ (δ * z)‖ ^ (4 * p + 2) ≤
            2 ^ (4 * p + 2) *
              ((Mφ ^ (4 * p + 2) + 1) + ∫ z in (0 : ℝ)..y, ‖ψ (δ * z) - φ z‖ ^ 2) := by
        have hcont_pow : ContinuousOn (fun z ↦ ‖ψ (δ * z)‖ ^ (4 * p + 2)) (Icc 0 y) :=
          (continuous_norm.comp_continuousOn
            (hψ.continuousOn.comp (continuous_const.mul continuous_id).continuousOn
              fun z (hz : z ∈ Icc 0 y) ↦ hmaps_s ⟨hz.1, hz.2.trans hy.2⟩)).pow _
        have hcont_rhs : ContinuousOn (fun z ↦ 2 ^ (4 * p + 2) *
            (Mφ ^ (4 * p + 2) + ‖ψ (δ * z) - φ z‖ ^ 2)) (Icc 0 y) :=
          continuousOn_const.mul (continuousOn_const.add
            (hdiff_cont.mono (Icc_subset_Icc_right hy.2)))
        have hmono := intervalIntegral.integral_mono_on hy.1
          (hcont_pow.intervalIntegrable_of_Icc (μ := volume) hy.1)
          (hcont_rhs.intervalIntegrable_of_Icc (μ := volume) hy.1) fun z hz ↦ ?_
        · rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_add (intervalIntegrable_const (c := Mφ ^ (4 * p + 2)))
              ((hdiff_cont.mono (Icc_subset_Icc_right hy.2)).intervalIntegrable_of_Icc hy.1),
            intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
          refine hmono.trans ?_
          have h1 : y * Mφ ^ (4 * p + 2) ≤ Mφ ^ (4 * p + 2) + 1 := by
            have hmnn : 0 ≤ Mφ ^ (4 * p + 2) := pow_nonneg hMφ0 _
            nlinarith
          gcongr
        · have h1 := hφ_norm_pow z ⟨hz.1, hz.2.trans hy1⟩
          have hle1_z : ‖ψ (δ * z) - φ z‖ ≤ 1 := hle1 z ⟨hz.1, hz.2.trans hy.2⟩
          have h2 : ‖ψ (δ * z) - φ z‖ ^ (4 * p + 2) ≤ ‖ψ (δ * z) - φ z‖ ^ 2 := by
            have h4p2 : 2 ≤ 4 * p + 2 := by omega
            exact pow_le_pow_of_le_one (norm_nonneg _) hle1_z h4p2
          calc ‖ψ (δ * z)‖ ^ (4 * p + 2)
              = ‖φ z + (ψ (δ * z) - φ z)‖ ^ (4 * p + 2) := by rw [add_sub_cancel]
            _ ≤ 2 ^ (4 * p + 2) * (‖φ z‖ ^ (4 * p + 2) + ‖ψ (δ * z) - φ z‖ ^ (4 * p + 2)) :=
                norm_pow_add_le_pow (φ z) (ψ (δ * z) - φ z) (4 * p + 2)
            _ ≤ 2 ^ (4 * p + 2) * (Mφ ^ (4 * p + 2) + ‖ψ (δ * z) - φ z‖ ^ 2) := by gcongr
      calc ‖∫ τ in (0 : ℝ)..(δ * y), (-Complex.I) • freePropagator N s (δ * y - τ) 0
              (nlsNonlin N hs κ p (ψ τ))‖ ^ 2
          ≤ κ ^ 2 * algebraConst N hs ^ (4 * p) * δ ^ 2 * y *
              ∫ z in (0 : ℝ)..y, ‖ψ (δ * z)‖ ^ (4 * p + 2) := hraw
        _ ≤ κ ^ 2 * algebraConst N hs ^ (4 * p) * δ ^ 2 * 1 *
              (2 ^ (4 * p + 2) * ((Mφ ^ (4 * p + 2) + 1) +
                ∫ z in (0 : ℝ)..y, ‖ψ (δ * z) - φ z‖ ^ 2)) := by
            have hnn_int : 0 ≤ ∫ z in (0 : ℝ)..y, ‖ψ (δ * z)‖ ^ (4 * p + 2) :=
              intervalIntegral.integral_nonneg hy.1 fun _ _ ↦ pow_nonneg (norm_nonneg _) _
            gcongr
        _ = _ := by ring
    have hsum_bd := norm_add4_sq_le_four
      (linearPotentialPropagator N s (u / δ) (δ * y) ψ₀ - φ y)
      (∫ z in (0 : ℝ)..y, (-Complex.I) • freePropagator N s (δ * (y - z)) 0
        ((u : ℂ) • potentialMulOp N s
          (φ z - linearPotentialPropagator N s (u / δ) (δ * z) ψ₀)))
      (∫ z in (0 : ℝ)..y, (-Complex.I) • freePropagator N s (δ * (y - z)) 0
        ((u : ℂ) • potentialMulOp N s (ψ (δ * z) - φ z)))
      (∫ τ in (0 : ℝ)..(δ * y), (-Complex.I) • freePropagator N s (δ * y - τ) 0
        (nlsNonlin N hs κ p (ψ τ)))
    have hnl_c1 :
        4 * (κ ^ 2 * algebraConst N hs ^ (4 * p) * δ ^ 2 * 2 ^ (4 * p + 2) *
          (Mφ ^ (4 * p + 2) + 1)) ≤ K_nl * δ ^ 2 := by
      have h1 : 4 * κ ^ 2 * algebraConst N hs ^ (4 * p) * 2 ^ (4 * p + 2) *
          (Mφ ^ (4 * p + 2) + 1) ≤ K_nl := by
        dsimp only [K_nl]; linarith
      calc 4 * (κ ^ 2 * algebraConst N hs ^ (4 * p) * δ ^ 2 * 2 ^ (4 * p + 2) *
            (Mφ ^ (4 * p + 2) + 1))
          = (4 * κ ^ 2 * algebraConst N hs ^ (4 * p) * 2 ^ (4 * p + 2) *
              (Mφ ^ (4 * p + 2) + 1)) * δ ^ 2 := by ring
        _ ≤ K_nl * δ ^ 2 := by gcongr
    have hnl_c2 :
        4 * (κ ^ 2 * algebraConst N hs ^ (4 * p) * δ ^ 2 * 2 ^ (4 * p + 2)) ≤ K_nl := by
      have hδsq : δ ^ 2 ≤ 1 := pow_le_one₀ hδ_pos.le hδ_le1
      have hmnn : 0 ≤ Mφ ^ (4 * p + 2) := pow_nonneg hMφ0 _
      calc 4 * (κ ^ 2 * algebraConst N hs ^ (4 * p) * δ ^ 2 * 2 ^ (4 * p + 2))
          ≤ 4 * (κ ^ 2 * algebraConst N hs ^ (4 * p) * 1 * 2 ^ (4 * p + 2)) := by gcongr
        _ ≤ 4 * (κ ^ 2 * algebraConst N hs ^ (4 * p) * 1 * 2 ^ (4 * p + 2) *
              (Mφ ^ (4 * p + 2) + 1)) := by
            have hc0 : 0 ≤ 4 * (κ ^ 2 * algebraConst N hs ^ (4 * p) * 1 * 2 ^ (4 * p + 2)) :=
              by positivity
            exact (le_mul_of_one_le_right hc0 (le_add_of_nonneg_left hmnn)).trans_eq (by ring)
        _ ≤ K_nl := by dsimp only [K_nl]; linarith
    have hint_nn : 0 ≤ ∫ z in (0 : ℝ)..y, ‖ψ (δ * z) - φ z‖ ^ 2 :=
      intervalIntegral.integral_nonneg hy.1 fun _ _ ↦ sq_nonneg _
    have hcomb_lin :
        4 * (supLin + u ^ 2 * ‖potentialMulOp N s‖ ^ 2 * supLin) ≤ K_u * supLin := by
      have h1 : 4 * (1 + u ^ 2 * ‖potentialMulOp N s‖ ^ 2) ≤ K_u := by dsimp only [K_u]; linarith
      calc 4 * (supLin + u ^ 2 * ‖potentialMulOp N s‖ ^ 2 * supLin)
          = (4 * (1 + u ^ 2 * ‖potentialMulOp N s‖ ^ 2)) * supLin := by ring
        _ ≤ K_u * supLin := mul_le_mul_of_nonneg_right h1 hsup_nn
    have hcomb_gr :
        4 * (u ^ 2 * ‖potentialMulOp N s‖ ^ 2) ≤ K_g := by
      dsimp only [K_g]; linarith
    have hcomb_int :
        (4 * (u ^ 2 * ‖potentialMulOp N s‖ ^ 2) +
          4 * (κ ^ 2 * algebraConst N hs ^ (4 * p) * δ ^ 2 * 2 ^ (4 * p + 2))) *
          (∫ z in (0 : ℝ)..y, ‖ψ (δ * z) - φ z‖ ^ 2) ≤
        C_gr * ∫ z in (0 : ℝ)..y, ‖ψ (δ * z) - φ z‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by dsimp only [C_gr]; linarith) hint_nn
    calc ‖(linearPotentialPropagator N s (u / δ) (δ * y) ψ₀ - φ y) +
            (∫ z in (0 : ℝ)..y, (-Complex.I) • freePropagator N s (δ * (y - z)) 0
              ((u : ℂ) • potentialMulOp N s
                (φ z - linearPotentialPropagator N s (u / δ) (δ * z) ψ₀))) +
            (∫ z in (0 : ℝ)..y, (-Complex.I) • freePropagator N s (δ * (y - z)) 0
              ((u : ℂ) • potentialMulOp N s (ψ (δ * z) - φ z))) +
            (∫ τ in (0 : ℝ)..(δ * y), (-Complex.I) • freePropagator N s (δ * y - τ) 0
              (nlsNonlin N hs κ p (ψ τ)))‖ ^ 2
        ≤ 4 * (supLin + u ^ 2 * ‖potentialMulOp N s‖ ^ 2 * supLin +
            u ^ 2 * ‖potentialMulOp N s‖ ^ 2 * (∫ z in (0 : ℝ)..y, ‖ψ (δ * z) - φ z‖ ^ 2) +
            κ ^ 2 * algebraConst N hs ^ (4 * p) * δ ^ 2 * 2 ^ (4 * p + 2) *
              ((Mφ ^ (4 * p + 2) + 1) + ∫ z in (0 : ℝ)..y, ‖ψ (δ * z) - φ z‖ ^ 2)) :=
          hsum_bd.trans (mul_le_mul_of_nonneg_left
            (add_le_add (add_le_add (add_le_add ha_bd hb_bd) hc_bd) hd_bd) (by norm_num))
      _ = 4 * (supLin + u ^ 2 * ‖potentialMulOp N s‖ ^ 2 * supLin) +
            4 * (κ ^ 2 * algebraConst N hs ^ (4 * p) * δ ^ 2 * 2 ^ (4 * p + 2) *
              (Mφ ^ (4 * p + 2) + 1)) +
            (4 * (u ^ 2 * ‖potentialMulOp N s‖ ^ 2) +
              4 * (κ ^ 2 * algebraConst N hs ^ (4 * p) * δ ^ 2 * 2 ^ (4 * p + 2))) *
              ∫ z in (0 : ℝ)..y, ‖ψ (δ * z) - φ z‖ ^ 2 := by ring
      _ ≤ K_u * supLin + K_nl * δ ^ 2 + C_gr * ∫ z in (0 : ℝ)..y, ‖ψ (δ * z) - φ z‖ ^ 2 :=
          add_le_add (add_le_add hcomb_lin hnl_c1) hcomb_int
  have hgr := TauCeti.le_mul_exp_of_le_add_mul_integral hdiff_cont hCgr_nn hgron r hr
  simpa only [sub_zero, mul_comm (Real.exp (C_gr * r))] using hgr

/-- **Proposition 4.1 (`lemma:limit-nonlinear1`, potential case `j = 0`).**
For `s > N/2`, `\kappa \in \mathbb{R}`, `p \in \mathbb{N}`, `\psi_0 \in H^s(\mathbb{R}^N,
\mathbb{C})`, and `u \in \mathbb{R}`, there exists `\delta_0 > 0` such that for every
`0 < \delta < \delta_0`, `(NLS)` with constant control `(u / \delta, 0)` admits a mild solution
`\psi_\delta` on `[0, \delta]`, and `\psi_\delta(\delta) \to \exp(-i u h_{\vec{0}}) \psi_0` in
`H^s(\mathbb{R}^N, \mathbb{C})` as `\delta \to 0^+`. -/
theorem tendsto_nonlinearSmallTimeLimit_potential (N : ℕ) {s : ℝ} (hs : (N : ℝ) / 2 < s)
    (κ : ℝ) (p : ℕ) (ψ₀ : StateSpace N s) (u : ℝ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
      (∀ δ ∈ Ioo (0 : ℝ) δ₀, ∃ ψ : ℝ → StateSpace N s,
        IsNlsMildSolution N hs κ p (constControl N (u / δ) 0) ψ₀ δ ψ) ∧
      ∀ ψ : ℝ → ℝ → StateSpace N s,
        (∀ δ ∈ Ioo (0 : ℝ) δ₀,
          IsNlsMildSolution N hs κ p (constControl N (u / δ) 0) ψ₀ δ (ψ δ)) →
        Tendsto (fun δ ↦ ψ δ δ) (𝓝[>] 0)
          (𝓝 (expMulCLM N hs (-((u : ℂ) • (Complex.I • hermiteMultiSobolev N s 0))) ψ₀)) := by
  let φ : ℝ → StateSpace N s := fun t ↦
    expMulCLM N hs (-(((t * u : ℝ) : ℂ) • (Complex.I • hermiteMultiSobolev N s 0))) ψ₀
  have hφ_cont : Continuous φ :=
    continuous_iff_continuousAt.mpr fun t₀ ↦ tendsto_expMulCLM_apply hs
      ((by fun_prop : Continuous fun t : ℝ ↦
        -(((t * u : ℝ) : ℂ) • (Complex.I • hermiteMultiSobolev N s 0))).continuousAt.tendsto) ψ₀
  obtain ⟨M_φ, hM_φ_bd⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hφ_cont.continuousOn : ContinuousOn φ (Icc 0 1))
  let Mφ : ℝ := max 0 M_φ
  have hMφ0 : 0 ≤ Mφ := le_max_left 0 M_φ
  have hφ_bd : ∀ t ∈ Icc (0 : ℝ) 1, ‖φ t‖ ≤ Mφ := fun t ht ↦
    (hM_φ_bd t ht).trans (le_max_right 0 M_φ)
  have hφ_norm_pow : ∀ t ∈ Icc (0 : ℝ) 1, ‖φ t‖ ^ (4 * p + 2) ≤ Mφ ^ (4 * p + 2) := fun t ht ↦
    pow_le_pow_left₀ (norm_nonneg _) (hφ_bd t ht) _
  let K_u : ℝ := 4 * (1 + u ^ 2 * ‖potentialMulOp N s‖ ^ 2) + 1
  let K_g : ℝ := 4 * u ^ 2 * ‖potentialMulOp N s‖ ^ 2 + 1
  let K_nl : ℝ :=
    4 * κ ^ 2 * algebraConst N hs ^ (4 * p) * 2 ^ (4 * p + 2) * (Mφ ^ (4 * p + 2) + 1) + 1
  have ha := (pos_algebraConst N hs).le
  have hKu_pos : 0 < K_u := by dsimp only [K_u]; positivity
  have hKg_pos : 0 < K_g := by dsimp only [K_g]; positivity
  have hKnl_pos : 0 < K_nl := by dsimp only [K_nl]; positivity
  let C_gr : ℝ := K_g + K_nl
  have hCgr_nn : 0 ≤ C_gr := by dsimp only [C_gr]; positivity
  let E_gr : ℝ := Real.exp (C_gr * 1)
  have hEgr_pos : 0 < E_gr := Real.exp_pos _
  have hlin_lim : Tendsto (fun δ : ℝ ↦
      sSup ((fun t : ℝ ↦ ‖linearPotentialPropagator N s (u / δ) (δ * t) ψ₀ - φ t‖ ^ 2) ''
        Icc (0 : ℝ) 1)) (𝓝[>] 0) (𝓝 0) := by
    have hIoo := tendsto_sup_linearPotentialSmallTimeLimit N hs ψ₀ u
    refine hIoo.congr' (eventually_mem_nhdsWithin.mono fun δ (hδ : 0 < δ) ↦ ?_)
    let d : ℝ → ℝ := fun t ↦ ‖linearPotentialPropagator N s (u / δ) (δ * t) ψ₀ - φ t‖ ^ 2
    have hd_cont : ContinuousOn d (Icc 0 1) := by
      refine (continuous_norm.comp_continuousOn ?_).pow 2
      exact ((continuousOn_linearPotentialPropagator_apply N s (u / δ) ψ₀).comp
        (continuous_const.mul continuous_id).continuousOn
        fun t (ht : t ∈ Icc 0 1) ↦ mul_nonneg hδ.le ht.1).sub hφ_cont.continuousOn
    have hne : (d '' Ioo (0 : ℝ) 1).Nonempty := ⟨d (1 / 2), ⟨1 / 2, by norm_num, rfl⟩⟩
    have hbdd_icc : BddAbove (d '' Icc (0 : ℝ) 1) := isCompact_Icc.bddAbove_image hd_cont
    have hle1 : sSup (d '' Ioo (0 : ℝ) 1) ≤ sSup (d '' Icc (0 : ℝ) 1) :=
      csSup_le_csSup hbdd_icc hne (Set.image_mono Ioo_subset_Icc_self)
    have hle2 : sSup (d '' Icc (0 : ℝ) 1) ≤ sSup (d '' Ioo (0 : ℝ) 1) := by
      refine csSup_le ⟨d 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      have hcl : t ∈ closure (Ioo (0 : ℝ) 1) := by rw [closure_Ioo zero_ne_one]; exact ht
      have hex : ∀ n : ℕ, ∃ y ∈ Ioo (0 : ℝ) 1, dist y t < 1 / ((n : ℝ) + 1) := by
        intro n
        obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.mp hcl (1 / ((n : ℝ) + 1)) (by positivity)
        exact ⟨y, hy, by rwa [dist_comm]⟩
      choose seq hseq_mem hseq_dist using hex
      have hseq_lim : Tendsto seq atTop (𝓝 t) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / ε)
        filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
        refine (hseq_dist n).trans ?_
        have hn' : (N₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [div_lt_iff₀ hpos]
        have h1 : 1 < (N₀ : ℝ) * ε := (div_lt_iff₀ hε).mp hN₀
        nlinarith
      have hlim_seq : Tendsto (fun n ↦ d (seq n)) atTop (𝓝 (d t)) :=
        (hd_cont t ht).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          hseq_lim (.of_forall fun n ↦ Ioo_subset_Icc_self (hseq_mem n)))
      have hbdd_ioo : BddAbove (d '' Ioo (0 : ℝ) 1) :=
        hbdd_icc.mono (Set.image_mono Ioo_subset_Icc_self)
      exact le_of_tendsto hlim_seq (.of_forall fun n ↦ le_csSup hbdd_ioo ⟨seq n, hseq_mem n, rfl⟩)
    exact le_antisymm hle1 hle2
  have hsmall_ev : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      E_gr * (K_u * sSup ((fun t : ℝ ↦
        ‖linearPotentialPropagator N s (u / δ) (δ * t) ψ₀ - φ t‖ ^ 2) '' Icc (0 : ℝ) 1) +
        K_nl * δ ^ 2) < 1 := by
    have hlim_expr : Tendsto (fun δ : ℝ ↦
        E_gr * (K_u * sSup ((fun t : ℝ ↦
          ‖linearPotentialPropagator N s (u / δ) (δ * t) ψ₀ - φ t‖ ^ 2) '' Icc (0 : ℝ) 1) +
          K_nl * δ ^ 2)) (𝓝[>] 0) (𝓝 0) := by
      have hδ2 : Tendsto (fun δ : ℝ ↦ K_nl * δ ^ 2) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous (fun δ : ℝ ↦ K_nl * δ ^ 2) :=
          continuous_const.mul (continuous_pow 2)
        have h0 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa using h0
      simpa using ((hlin_lim.const_mul K_u).add hδ2).const_mul E_gr
    exact (tendsto_order.mp hlim_expr).2 1 one_pos
  obtain ⟨δ₁, hδ₁, hδ₁_prop⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hsmall_ev
  let δ₀ : ℝ := min δ₁ 1
  have hδ₀ : 0 < δ₀ := lt_min hδ₁ zero_lt_one
  have hδ₀_prop : ∀ δ ∈ Ioo (0 : ℝ) δ₀,
      E_gr * (K_u * sSup ((fun t : ℝ ↦
        ‖linearPotentialPropagator N s (u / δ) (δ * t) ψ₀ - φ t‖ ^ 2) '' Icc (0 : ℝ) 1) +
        K_nl * δ ^ 2) < 1 := fun δ hδ ↦
    hδ₁_prop ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩
  have hδ₀_le1 : ∀ δ ∈ Ioo (0 : ℝ) δ₀, δ ≤ 1 := fun _ hδ ↦
    hδ.2.le.trans (min_le_right _ _)
  have hkey_ineq : ∀ δ ∈ Ioo (0 : ℝ) δ₀,
      ∀ (T : ℝ) (hT : 0 < T) (hTδ : T ≤ δ) (ψ : ℝ → StateSpace N s),
        IsNlsMildSolution N hs κ p (constControl N (u / δ) 0) ψ₀ T ψ →
        ∀ s_max ∈ Icc (0 : ℝ) (T / δ),
          (∀ r ∈ Icc 0 s_max, ‖ψ (δ * r) - φ r‖ ≤ 1) →
          ∀ r ∈ Icc 0 s_max,
            ‖ψ (δ * r) - φ r‖ ^ 2 ≤
              (K_u * sSup ((fun t : ℝ ↦
                ‖linearPotentialPropagator N s (u / δ) (δ * t) ψ₀ - φ t‖ ^ 2) '' Icc (0 : ℝ) 1) +
                K_nl * δ ^ 2) * Real.exp (C_gr * r) :=
    fun δ hδ T hT hTδ ψ hψ s_max hs_max hle1 r hr ↦
      nonlinearSmallTime_potential_key_ineq N hs κ p ψ₀ u hMφ0 hφ_bd
        hδ.1 (hδ₀_le1 δ hδ) hT hTδ ψ hψ s_max hs_max hle1 r hr
  have hsol_bound : ∀ δ ∈ Ioo (0 : ℝ) δ₀,
      ∀ (T : ℝ) (hT : 0 < T) (hTδ : T ≤ δ) (ψ : ℝ → StateSpace N s),
        IsNlsMildSolution N hs κ p (constControl N (u / δ) 0) ψ₀ T ψ →
        ∀ t ∈ Icc 0 T, ‖ψ t - φ (t / δ)‖ ≤ 1 := by
    intro δ hδ T hT hTδ ψ hψ
    have hδ_pos : 0 < δ := hδ.1
    let supLin := sSup ((fun t : ℝ ↦
      ‖linearPotentialPropagator N s (u / δ) (δ * t) ψ₀ - φ t‖ ^ 2) '' Icc (0 : ℝ) 1)
    have hsup_nn : 0 ≤ supLin := Real.sSup_nonneg (by rintro _ ⟨t, _, rfl⟩; positivity)
    have h_open_lt : ∀ r ∈ Icc (0 : ℝ) (T / δ), ‖ψ (δ * r) - φ r‖ < 1 := by
      let S_bad : Set ℝ := {r ∈ Icc 0 (T / δ) | 1 ≤ ‖ψ (δ * r) - φ r‖}
      by_contra hnot
      simp only [not_forall, not_lt] at hnot
      obtain ⟨r_bad, hr_bad, hge_bad⟩ := hnot
      have hS_ne : S_bad.Nonempty := ⟨r_bad, hr_bad, hge_bad⟩
      have hS_bdd : BddBelow S_bad := ⟨0, fun x hx ↦ hx.1.1⟩
      let r₀ := sInf S_bad
      have hr₀_mem : r₀ ∈ Icc 0 (T / δ) :=
        ⟨le_csInf hS_ne fun x hx ↦ hx.1.1,
          (csInf_le hS_bdd (show r_bad ∈ S_bad from ⟨hr_bad, hge_bad⟩)).trans hr_bad.2⟩
      have hmaps : Set.MapsTo (fun y : ℝ ↦ δ * y) (Icc 0 (T / δ)) (Icc 0 T) := fun y hy ↦
        ⟨mul_nonneg hδ_pos.le hy.1,
          (mul_le_mul_of_nonneg_left hy.2 hδ_pos.le).trans_eq (by field_simp [hδ_pos.ne'])⟩
      have hdiff_cont : ContinuousOn (fun y ↦ ‖ψ (δ * y) - φ y‖) (Icc 0 (T / δ)) :=
        continuous_norm.comp_continuousOn
          ((hψ.continuousOn.comp (continuous_const.mul continuous_id).continuousOn hmaps).sub
            hφ_cont.continuousOn)
      have hbefore : ∀ y ∈ Ico 0 r₀, ‖ψ (δ * y) - φ y‖ < 1 := by
        intro y hy
        by_contra hge
        push Not at hge
        have hy_le : r₀ ≤ y := csInf_le hS_bdd ⟨⟨hy.1, hy.2.le.trans hr₀_mem.2⟩, hge⟩
        linarith [hy.2]
      have hle_at_r₀ : ‖ψ (δ * r₀) - φ r₀‖ ≤ 1 := by
        rcases eq_or_lt_of_le hr₀_mem.1 with h0 | hpos
        · have hz : r₀ = 0 := h0.symm
          rw [hz, mul_zero, hψ.apply_zero]
          simp [φ]
        · have hlim : Tendsto (fun y ↦ ‖ψ (δ * y) - φ y‖) (𝓝[<] r₀) (𝓝 ‖ψ (δ * r₀) - φ r₀‖) := by
            rw [← nhdsWithin_Ioo_eq_nhdsLT hpos]
            exact (hdiff_cont r₀ hr₀_mem).tendsto.mono_left
              (nhdsWithin_mono _ (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hr₀_mem.2)))
          refine le_of_tendsto hlim ?_
          filter_upwards [Ioo_mem_nhdsLT hpos] with y hy
          exact (hbefore y ⟨hy.1.le, hy.2⟩).le
      have hle_on : ∀ y ∈ Icc 0 r₀, ‖ψ (δ * y) - φ y‖ ≤ 1 := fun y hy ↦ by
        rcases eq_or_lt_of_le hy.2 with rfl | hlt
        · exact hle_at_r₀
        · exact (hbefore y ⟨hy.1, hlt⟩).le
      have hr₀_ge1 : 1 ≤ ‖ψ (δ * r₀) - φ r₀‖ := by
        have hsub_cl : IsClosed {y ∈ Icc 0 (T / δ) | 1 ≤ ‖ψ (δ * y) - φ y‖} :=
          hdiff_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
        exact (hsub_cl.csInf_mem hS_ne hS_bdd).2
      have hsq_lt : ‖ψ (δ * r₀) - φ r₀‖ ^ 2 < 1 := by
        have h1 := hkey_ineq δ hδ T hT hTδ ψ hψ r₀ hr₀_mem hle_on r₀ ⟨hr₀_mem.1, le_rfl⟩
        have hr₀_1 : r₀ ≤ 1 := hr₀_mem.2.trans ((div_le_one hδ_pos).mpr hTδ)
        have h_small := hδ₀_prop δ hδ
        have h_exp : Real.exp (C_gr * r₀) ≤ E_gr :=
          Real.exp_le_exp.mpr (by nlinarith)
        have hsum_nn : 0 ≤ K_u * supLin + K_nl * δ ^ 2 := by positivity
        have h2 : (K_u * supLin + K_nl * δ ^ 2) * Real.exp (C_gr * r₀) ≤
            E_gr * (K_u * supLin + K_nl * δ ^ 2) := by
          rw [mul_comm E_gr]
          exact mul_le_mul_of_nonneg_left h_exp hsum_nn
        linarith
      nlinarith [norm_nonneg (ψ (δ * r₀) - φ r₀)]
    intro t ht
    let r := t / δ
    have hr_mem : r ∈ Icc 0 (T / δ) :=
      ⟨div_nonneg ht.1 hδ_pos.le, div_le_div_of_nonneg_right ht.2 hδ_pos.le⟩
    have htr : δ * r = t := mul_div_cancel₀ t hδ_pos.ne'
    have h1 := (h_open_lt r hr_mem).le
    rwa [htr] at h1
  refine ⟨δ₀, hδ₀, fun δ hδ ↦ ?_, fun ψ hψ ↦ ?_⟩
  · refine exists_isNlsMildSolution_const_of_bound hs κ p (u / δ) 0 ψ₀ hδ.1
      (by positivity : 0 ≤ Mφ + 1) fun T hT hTδ ψ' hψ' t ht ↦ ?_
    have h1 := hsol_bound δ hδ T hT hTδ ψ' hψ' t ht
    have htdiv : t / δ ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg ht.1 hδ.1.le, (div_le_one hδ.1).mpr (ht.2.trans hTδ)⟩
    calc ‖ψ' t‖ = ‖φ (t / δ) + (ψ' t - φ (t / δ))‖ := by rw [add_sub_cancel]
      _ ≤ ‖φ (t / δ)‖ + ‖ψ' t - φ (t / δ)‖ := norm_add_le _ _
      _ ≤ Mφ + 1 := by linarith [hφ_bd (t / δ) htdiv]
  · rw [Metric.tendsto_nhds]
    intro ε hε
    have hlim_rhs : Tendsto (fun δ : ℝ ↦
        E_gr * (K_u * sSup ((fun t : ℝ ↦
          ‖linearPotentialPropagator N s (u / δ) (δ * t) ψ₀ - φ t‖ ^ 2) '' Icc (0 : ℝ) 1) +
          K_nl * δ ^ 2)) (𝓝[>] 0) (𝓝 0) := by
      have hδ2 : Tendsto (fun δ : ℝ ↦ K_nl * δ ^ 2) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous (fun δ : ℝ ↦ K_nl * δ ^ 2) :=
          continuous_const.mul (continuous_pow 2)
        have h0 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa using h0
      simpa using ((hlin_lim.const_mul K_u).add hδ2).const_mul E_gr
    filter_upwards [Ioo_mem_nhdsGT hδ₀,
      Metric.tendsto_nhds.mp hlim_rhs (ε ^ 2) (sq_pos_of_pos hε)] with δ hδ hsmall
    have hδ_pos : 0 < δ := hδ.1
    have hψδ := hψ δ hδ
    have hle1 : ∀ r ∈ Icc (0 : ℝ) 1, ‖ψ δ (δ * r) - φ r‖ ≤ 1 := fun r hr ↦ by
      have hdr_mem : δ * r ∈ Icc 0 δ :=
        ⟨mul_nonneg hδ_pos.le hr.1, mul_le_of_le_one_right hδ_pos.le hr.2⟩
      have hbd := hsol_bound δ hδ δ hδ_pos le_rfl (ψ δ) hψδ (δ * r) hdr_mem
      have hdiv : (δ * r) / δ = r := mul_div_cancel_left₀ r hδ_pos.ne'
      rwa [hdiv] at hbd
    have h1_mem : (1 : ℝ) ∈ Icc 0 (δ / δ) := ⟨zero_le_one, by rw [div_self hδ_pos.ne']⟩
    have hgr := hkey_ineq δ hδ δ hδ_pos le_rfl (ψ δ) hψδ 1 h1_mem hle1 1 ⟨zero_le_one, le_rfl⟩
    rw [mul_one, mul_comm _ E_gr] at hgr
    have hrhs_nn : 0 ≤ E_gr * (K_u * sSup ((fun t : ℝ ↦
        ‖linearPotentialPropagator N s (u / δ) (δ * t) ψ₀ - φ t‖ ^ 2) '' Icc (0 : ℝ) 1) +
        K_nl * δ ^ 2) :=
      mul_nonneg hEgr_pos.le (add_nonneg
        (mul_nonneg hKu_pos.le (Real.sSup_nonneg (by rintro _ ⟨t, _, rfl⟩; positivity)))
        (by positivity))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hrhs_nn] at hsmall
    have hlt_sq : ‖ψ δ δ - expMulCLM N hs (-((u : ℂ) • (Complex.I • hermiteMultiSobolev N s 0)))
        ψ₀‖ ^ 2 < ε ^ 2 := by
      simpa [φ] using hgr.trans_lt hsmall
    rw [dist_eq_norm]
    exact (abs_lt_of_sq_lt_sq' hlt_sq hε.le).2

end Papers.arxiv_2307_15819
