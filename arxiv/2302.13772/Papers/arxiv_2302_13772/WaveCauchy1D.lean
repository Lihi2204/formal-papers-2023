module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heiko Gimperlein, Michael Oberguggenberger,
   "Solutions to semilinear wave equations of very low regularity", arXiv:2302.13772,
   https://arxiv.org/abs/2302.13772, DOI: https://doi.org/10.1016/j.jde.2024.06.019. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13772.WellPosedness1D

import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Local Well-Posedness and Cauchy Theory for the 1D Semilinear Wave Equation

This module completes the formalization of Section 6 (`\label{sec:1DNLW}`, Theorem
`\ref{thm:1DNLW}`) and Main Theorem (b) of Heiko Gimperlein and Michael Oberguggenberger,
*"Solutions to semilinear wave equations of very low regularity"* (`arXiv:2302.13772`):

* Banach contraction fixed-point existence on `Metric.closedBall u_lin 1` (`\mathcal{B}_T`) in
  `C([-T, T], H^s_Γ(ℝ))` (`exists_duhamelWaveSolution1D_on_ball`) via
  `ContractingWith.exists_fixedPoint`.
* Gronwall local Lipschitz stability (`duhamelWaveSolution1D_gronwall_stability`) via
  `norm_le_gronwallBound_of_norm_deriv_right_le`.
* **Theorem `\ref{thm:1DNLW}`** (`thm_1DNLW`) and **Main Theorem (b)** (`mainTheorem_b`) on
  `Γ = [0, ∞)` (`positiveOrthantCone 1`), together with concrete well-posedness corollaries below
  `L^2(ℝ)` (`p = 2, -1/2 < s < 0`) and below `s_{\mathrm{sob}}` (`p = 3, 0 < s < 1/6`).

## Main declarations

* `Papers.arxiv_2302_13772.thm_1DNLW`: Theorem `\ref{thm:1DNLW}` (local existence,
  uniqueness, and local Lipschitz continuity in `H^s_Γ(ℝ)`).
* `Papers.arxiv_2302_13772.isAcuteCone_positiveOrthantCone`: acuteness of `[0, ∞)^n`.
* `Papers.arxiv_2302_13772.mainTheorem_b`: Main Theorem (b) on `Γ = [0, ∞)`.
* `Papers.arxiv_2302_13772.wellPosedness1D_below_L2`,
  `Papers.arxiv_2302_13772.wellPosedness1D_below_sobolevThreshold_cubic`: explicit low-regularity
  well-posedness witnesses below `L^2(ℝ)` and `s_{\mathrm{sob}}`.

## Source correspondence

`main.tex`:
* Section 1 (Main Theorem (b), lines 189–194): `mainTheorem_b`.
* Section 6 (`\label{sec:1DNLW}`, Eq. `\eqref{eq:1DNLW}`, Theorem `\ref{thm:1DNLW}`,
  lines 531–585): `thm_1DNLW`, `wellPosedness1D_below_L2`,
  `wellPosedness1D_below_sobolevThreshold_cubic`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_13772

open Complex Filter FourierTransform MeasureTheory Metric Set TopologicalSpace Topology
open scoped BesselPotentialSpace BoundedContinuousFunction ContDiff Distributions ENNReal
  FourierTransform NNReal RealInnerProductSpace SchwartzMap

section WaveCauchy1D

private theorem continuous_duhamelIntegral {Γ : ProperCone ℝ Space1D} {p : ℕ} {s : ℝ}
    (hadm : LowRegularityAdmissible p s) (hΓ : IsAcuteCone Γ)
    (g : ℝ → ConeSobolevSpace Space1D Γ s) (hg : Continuous g) :
    Continuous (fun r : ℝ ↦
      ∫ τ in (0 : ℝ)..r, sincWaveOp s (r - τ) (conePowerOp hadm hΓ (g τ))) := by
  let f₁ : ℝ × ℝ → ℝ := fun q ↦ q.1 - q.2
  let f₂ : ℝ × ℝ → ConeSobolevSpace Space1D Γ (s - 1) := fun q ↦ conePowerOp hadm hΓ (g q.2)
  have hf₁ : Continuous f₁ := continuous_fst.sub continuous_snd
  have hf₂ : Continuous f₂ := (continuous_conePowerOp hadm hΓ).comp (hg.comp continuous_snd)
  let f₁₂ : ℝ × ℝ → ℝ × ConeSobolevSpace Space1D Γ (s - 1) := fun q ↦ (f₁ q, f₂ q)
  have hf₁₂ : Continuous f₁₂ := hf₁.prodMk hf₂
  let K : ℝ × ℝ → ConeSobolevSpace Space1D Γ s := fun q ↦ sincWaveOp s (f₁₂ q).1 (f₁₂ q).2
  have hK : Continuous K := Continuous.comp (continuous_sincWaveOp_uncurry s) hf₁₂
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun r τ ↦ K (r, τ)) hK continuous_id

private theorem exists_duhamelWaveSolution1D_on_ball
    {Γ : ProperCone ℝ Space1D} (hΓ : IsAcuteCone Γ)
    {p : ℕ} {s : ℝ} (hadm : LowRegularityAdmissible p s)
    {σ_sign : ℝ} (hσ_abs : |σ_sign| = 1)
    {C_pow C_diff R₀ T : ℝ}
    (hC_pow : 0 < C_pow) (hpow_le : ∀ u, ‖conePowerOp hadm hΓ u‖ ≤ C_pow * ‖u‖ ^ p)
    (hC_diff : 0 < C_diff)
    (hdiff_le : ∀ u v,
      ‖conePowerOp hadm hΓ u - conePowerOp hadm hΓ v‖ ≤ C_diff * (‖u‖ + ‖v‖) ^ (p - 1) * ‖u - v‖)
    (hT_pos : 0 < T) (hT_le_half : T ≤ 1 / 2)
    (hT_pow_bound : 3 * C_pow * R₀ ^ p * T ≤ 1 / 2)
    (hT_diff_bound : 3 * C_diff * (2 * R₀) ^ (p - 1) * T ≤ 1 / 2)
    (u₀ v₀ : ConeSobolevSpace Space1D Γ s)
    (u₁ v₁ : ConeSobolevSpace Space1D Γ (s - 1))
    (hR₀_def : R₀ = ‖u₀‖ + 2 * ‖u₁‖ + 4)
    (hv₀ : ‖v₀ - u₀‖ < 1) (hv₁ : ‖v₁ - u₁‖ < 1) :
    ∃ (u : ℝ → ConeSobolevSpace Space1D Γ s),
      IsDuhamelWaveSolution1D hadm hΓ σ_sign v₀ v₁ T u ∧
      ∀ t ∈ Set.Icc (-T) T, ‖u t‖ ≤ R₀ := by
  have hR₀_pos : 0 < R₀ := by rw [hR₀_def]; positivity
  let I_T : Set ℝ := Set.Icc (-T) T
  have : CompactSpace I_T := isCompact_iff_compactSpace.mp isCompact_Icc
  have : Nonempty I_T := ⟨⟨0, ⟨by linarith, by linarith⟩⟩⟩
  let clamp : ℝ → I_T := fun τ ↦
    ⟨max (-T) (min T τ), ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩⟩
  have hclamp_cont : Continuous clamp :=
    Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
  have hclamp_eq : ∀ {τ : ℝ} (hτ : τ ∈ I_T), clamp τ = ⟨τ, hτ⟩ := by
    intro τ hτ
    apply Subtype.ext
    dsimp [clamp]
    rw [min_eq_right hτ.2, max_eq_right hτ.1]
  have hv_lin_bound : ∀ t ∈ I_T, ‖cosWaveOp s t v₀ + sincWaveOp s t v₁‖ + 1 ≤ R₀ := by
    intro t ht
    have ht_abs : |t| ≤ T := abs_le.mpr ht
    have h0 : ‖v₀‖ ≤ ‖u₀‖ + 1 := by
      have := norm_sub_norm_le v₀ u₀
      linarith
    have h1 : ‖v₁‖ ≤ ‖u₁‖ + 1 := by
      have := norm_sub_norm_le v₁ u₁
      linarith
    calc
      ‖cosWaveOp s t v₀ + sincWaveOp s t v₁‖ + 1
          ≤ ‖cosWaveOp s t v₀‖ + ‖sincWaveOp s t v₁‖ + 1 := by
            linarith [norm_add_le (cosWaveOp s t v₀) (sincWaveOp s t v₁)]
      _ ≤ ‖v₀‖ + (1 + |t|) * ‖v₁‖ + 1 := by
            linarith [norm_cosWaveOp_le s t v₀, norm_sincWaveOp_le s t v₁]
      _ ≤ (‖u₀‖ + 1) + 2 * (‖u₁‖ + 1) + 1 := by
            nlinarith [norm_nonneg v₁]
      _ = R₀ := by rw [hR₀_def]; ring
  let u_lin : C(I_T, ConeSobolevSpace Space1D Γ s) :=
    ⟨fun t ↦ cosWaveOp s (t : ℝ) v₀ + sincWaveOp s (t : ℝ) v₁,
      ((continuous_cosWaveOp s v₀).comp continuous_subtype_val).add
        ((continuous_sincWaveOp s v₁).comp continuous_subtype_val)⟩
  let Φ_map : C(I_T, ConeSobolevSpace Space1D Γ s) → C(I_T, ConeSobolevSpace Space1D Γ s) :=
    fun f ↦
      ⟨fun t ↦ u_lin t +
          σ_sign • ∫ τ in (0 : ℝ)..(t : ℝ),
            sincWaveOp s ((t : ℝ) - τ) (conePowerOp hadm hΓ (f (clamp τ))),
        u_lin.continuous.add
          (((continuous_duhamelIntegral hadm hΓ (fun τ ↦ f (clamp τ))
            (f.continuous.comp hclamp_cont)).comp continuous_subtype_val).const_smul σ_sign)⟩
  let B_T : Set C(I_T, ConeSobolevSpace Space1D Γ s) := Metric.closedBall u_lin 1
  have hB_maps : MapsTo Φ_map B_T B_T := by
    intro f hf
    rw [Metric.mem_closedBall, dist_eq_norm] at hf ⊢
    rw [ContinuousMap.norm_le _ zero_le_one]
    intro t
    dsimp [Φ_map]
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hσ_abs, one_mul]
    have ht_abs : |(t : ℝ)| ≤ T := abs_le.mpr t.2
    have hker_bound : ∀ τ ∈ uIoc (0 : ℝ) (t : ℝ),
        ‖sincWaveOp s ((t : ℝ) - τ) (conePowerOp hadm hΓ (f (clamp τ)))‖ ≤
          (1 + 2 * T) * (C_pow * R₀ ^ p) := by
      intro τ hτ
      have hτ_abs : |τ| ≤ T := by
        rcases le_total 0 (t : ℝ) with ht0 | ht0
        · rw [uIoc_of_le ht0] at hτ
          rw [abs_of_pos hτ.1]
          exact hτ.2.trans ((le_abs_self _).trans ht_abs)
        · rw [uIoc_of_ge ht0] at hτ
          rw [abs_of_nonpos hτ.2]
          linarith [hτ.1, t.2.1]
      have hf_norm : ‖f (clamp τ)‖ ≤ R₀ := by
        have h1 : ‖f (clamp τ) - u_lin (clamp τ)‖ ≤ 1 :=
          (ContinuousMap.norm_coe_le_norm (f - u_lin) (clamp τ)).trans hf
        have h2 : ‖f (clamp τ)‖ ≤ ‖u_lin (clamp τ)‖ + 1 := by
          have := norm_sub_norm_le (f (clamp τ)) (u_lin (clamp τ))
          linarith
        exact h2.trans (hv_lin_bound _ (clamp τ).2)
      have hr_abs : |(t : ℝ) - τ| ≤ 2 * T :=
        (abs_sub _ _).trans (by linarith)
      calc
        ‖sincWaveOp s ((t : ℝ) - τ) (conePowerOp hadm hΓ (f (clamp τ)))‖
            ≤ (1 + |(t : ℝ) - τ|) * ‖conePowerOp hadm hΓ (f (clamp τ))‖ :=
              norm_sincWaveOp_le s _ _
        _ ≤ (1 + 2 * T) * (C_pow * ‖f (clamp τ)‖ ^ p) := by
              gcongr
              exact hpow_le _
        _ ≤ (1 + 2 * T) * (C_pow * R₀ ^ p) := by gcongr
    calc
      ‖∫ τ in (0 : ℝ)..(t : ℝ),
          sincWaveOp s ((t : ℝ) - τ) (conePowerOp hadm hΓ (f (clamp τ)))‖
          ≤ ((1 + 2 * T) * (C_pow * R₀ ^ p)) * |(t : ℝ) - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const hker_bound
      _ ≤ ((1 + 2 * T) * (C_pow * R₀ ^ p)) * T := by
            rw [sub_zero]
            exact mul_le_mul_of_nonneg_left ht_abs (by positivity)
      _ ≤ 3 * C_pow * R₀ ^ p * T := by
            have h12T : 1 + 2 * T ≤ 3 := by linarith
            nlinarith [mul_nonneg (by positivity : 0 ≤ C_pow * R₀ ^ p) hT_pos.le]
      _ ≤ 1 := hT_pow_bound.trans (by norm_num)
  let Φ_ball : B_T → B_T := fun f ↦ ⟨Φ_map f.1, hB_maps f.2⟩
  have hB_contr : ContractingWith (1 / 2 : ℝ≥0) Φ_ball := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun ⟨f, hf⟩ ⟨g, hg⟩ ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hf hg
    simp only [Φ_ball, Subtype.dist_eq, dist_eq_norm]
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro t
    dsimp [Φ_map]
    have hsub_eq :
        (u_lin t + σ_sign • ∫ τ in (0 : ℝ)..(t : ℝ),
          sincWaveOp s ((t : ℝ) - τ) (conePowerOp hadm hΓ (f (clamp τ)))) -
        (u_lin t + σ_sign • ∫ τ in (0 : ℝ)..(t : ℝ),
          sincWaveOp s ((t : ℝ) - τ) (conePowerOp hadm hΓ (g (clamp τ)))) =
        σ_sign • ∫ τ in (0 : ℝ)..(t : ℝ),
          sincWaveOp s ((t : ℝ) - τ)
            (conePowerOp hadm hΓ (f (clamp τ)) - conePowerOp hadm hΓ (g (clamp τ))) := by
      rw [add_sub_add_left_eq_sub, ← smul_sub]
      congr 1
      have hint_f : IntervalIntegrable (fun τ : ℝ ↦
          sincWaveOp s ((t : ℝ) - τ) (conePowerOp hadm hΓ (f (clamp τ)))) volume 0 (t : ℝ) :=
        intervalIntegrable_duhamelKernel hadm hΓ (f.continuous.comp hclamp_cont).continuousOn
          (subset_univ _)
      have hint_g : IntervalIntegrable (fun τ : ℝ ↦
          sincWaveOp s ((t : ℝ) - τ) (conePowerOp hadm hΓ (g (clamp τ)))) volume 0 (t : ℝ) :=
        intervalIntegrable_duhamelKernel hadm hΓ (g.continuous.comp hclamp_cont).continuousOn
          (subset_univ _)
      rw [← intervalIntegral.integral_sub hint_f hint_g]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      rw [← map_sub]
    rw [← Submodule.coe_smul_of_tower, ← Submodule.coe_add, ← Submodule.coe_smul_of_tower,
      ← Submodule.coe_add, ← Submodule.coe_sub, congrArg Subtype.val hsub_eq,
      Submodule.coe_smul_of_tower, norm_smul, Real.norm_eq_abs, hσ_abs, one_mul]
    have ht_abs : |(t : ℝ)| ≤ T := abs_le.mpr t.2
    have hker_diff : ∀ τ ∈ uIoc (0 : ℝ) (t : ℝ),
        ‖sincWaveOp s ((t : ℝ) - τ)
          (conePowerOp hadm hΓ (f (clamp τ)) - conePowerOp hadm hΓ (g (clamp τ)))‖ ≤
          (1 + 2 * T) * (C_diff * (2 * R₀) ^ (p - 1) * ‖f - g‖) := by
      intro τ hτ
      have hτ_abs : |τ| ≤ T := by
        rcases le_total 0 (t : ℝ) with ht0 | ht0
        · rw [uIoc_of_le ht0] at hτ
          rw [abs_of_pos hτ.1]
          exact hτ.2.trans ((le_abs_self _).trans ht_abs)
        · rw [uIoc_of_ge ht0] at hτ
          rw [abs_of_nonpos hτ.2]
          linarith [hτ.1, t.2.1]
      have hf_norm : ‖f (clamp τ)‖ ≤ R₀ := by
        have h1 : ‖f (clamp τ) - u_lin (clamp τ)‖ ≤ 1 :=
          (ContinuousMap.norm_coe_le_norm (f - u_lin) (clamp τ)).trans hf
        have h2 : ‖f (clamp τ)‖ ≤ ‖u_lin (clamp τ)‖ + 1 := by
          have := norm_sub_norm_le (f (clamp τ)) (u_lin (clamp τ))
          linarith
        exact h2.trans (hv_lin_bound _ (clamp τ).2)
      have hg_norm : ‖g (clamp τ)‖ ≤ R₀ := by
        have h1 : ‖g (clamp τ) - u_lin (clamp τ)‖ ≤ 1 :=
          (ContinuousMap.norm_coe_le_norm (g - u_lin) (clamp τ)).trans hg
        have h2 : ‖g (clamp τ)‖ ≤ ‖u_lin (clamp τ)‖ + 1 := by
          have := norm_sub_norm_le (g (clamp τ)) (u_lin (clamp τ))
          linarith
        exact h2.trans (hv_lin_bound _ (clamp τ).2)
      have hr_abs : |(t : ℝ) - τ| ≤ 2 * T :=
        (abs_sub _ _).trans (by linarith)
      calc
        ‖sincWaveOp s ((t : ℝ) - τ)
            (conePowerOp hadm hΓ (f (clamp τ)) - conePowerOp hadm hΓ (g (clamp τ)))‖
            ≤ (1 + |(t : ℝ) - τ|) *
                ‖conePowerOp hadm hΓ (f (clamp τ)) - conePowerOp hadm hΓ (g (clamp τ))‖ :=
              norm_sincWaveOp_le s _ _
        _ ≤ (1 + 2 * T) *
              (C_diff * (‖f (clamp τ)‖ + ‖g (clamp τ)‖) ^ (p - 1) *
                ‖f (clamp τ) - g (clamp τ)‖) := by
              gcongr
              exact hdiff_le _ _
        _ ≤ (1 + 2 * T) * (C_diff * (2 * R₀) ^ (p - 1) * ‖f - g‖) := by
              gcongr
              · linarith
              · exact ContinuousMap.norm_coe_le_norm (f - g) (clamp τ)
    calc
      ‖∫ τ in (0 : ℝ)..(t : ℝ),
          sincWaveOp s ((t : ℝ) - τ)
            (conePowerOp hadm hΓ (f (clamp τ)) - conePowerOp hadm hΓ (g (clamp τ)))‖
          ≤ ((1 + 2 * T) * (C_diff * (2 * R₀) ^ (p - 1) * ‖f - g‖)) * |(t : ℝ) - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const hker_diff
      _ ≤ ((1 + 2 * T) * (C_diff * (2 * R₀) ^ (p - 1) * ‖f - g‖)) * T := by
            rw [sub_zero]
            exact mul_le_mul_of_nonneg_left ht_abs (by positivity)
      _ ≤ (3 * C_diff * (2 * R₀) ^ (p - 1) * T) * ‖f - g‖ := by
            have h12T : 1 + 2 * T ≤ 3 := by linarith
            have hcoeff :
                ((1 + 2 * T) * (C_diff * (2 * R₀) ^ (p - 1) * ‖f - g‖)) * T =
                  ((1 + 2 * T) * (C_diff * (2 * R₀) ^ (p - 1) * T)) * ‖f - g‖ := by ring
            rw [hcoeff]
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            nlinarith [mul_nonneg (by positivity : 0 ≤ C_diff * (2 * R₀) ^ (p - 1)) hT_pos.le]
      _ ≤ ((1 / 2 : ℝ≥0) : ℝ) * ‖f - g‖ := by
            norm_num
            exact mul_le_mul_of_nonneg_right hT_diff_bound (norm_nonneg _)
  have : CompleteSpace B_T := Metric.isClosed_closedBall.completeSpace_coe
  obtain ⟨⟨u_fix, hu_mem⟩, hu_fp, _⟩ :=
    hB_contr.exists_fixedPoint ⟨u_lin, Metric.mem_closedBall_self zero_le_one⟩
      (by simp [edist_ne_top])
  have hu_eq : Φ_map u_fix = u_fix := congrArg Subtype.val hu_fp
  let u_ext : ℝ → ConeSobolevSpace Space1D Γ s := fun t ↦ u_fix (clamp t)
  refine ⟨u_ext, ⟨u_fix.continuous.comp hclamp_cont |>.continuousOn, fun t ht ↦ ?_⟩,
    fun t ht ↦ ?_⟩
  · have h1 := congr_arg (fun f : C(I_T, ConeSobolevSpace Space1D Γ s) ↦ f ⟨t, ht⟩) hu_eq
    dsimp [Φ_map, u_lin] at h1
    change u_fix (clamp t) = cosWaveOp s t v₀ + sincWaveOp s t v₁ +
      σ_sign • ∫ τ in (0 : ℝ)..t, sincWaveOp s (t - τ) (conePowerOp hadm hΓ (u_fix (clamp τ)))
    rw [hclamp_eq ht]
    exact h1.symm
  · have h1 : ‖u_fix ⟨t, ht⟩ - u_lin ⟨t, ht⟩‖ ≤ 1 := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hu_mem
      exact (ContinuousMap.norm_coe_le_norm (u_fix - u_lin) ⟨t, ht⟩).trans hu_mem
    have h2 : ‖u_fix ⟨t, ht⟩‖ ≤ ‖u_lin ⟨t, ht⟩‖ + 1 := by
      have := norm_sub_norm_le (u_fix ⟨t, ht⟩) (u_lin ⟨t, ht⟩)
      linarith
    dsimp [u_ext]
    rw [hclamp_eq ht]
    exact h2.trans (hv_lin_bound t ht)

private theorem duhamelWaveSolution1D_gronwall_stability
    {Γ : ProperCone ℝ Space1D} (hΓ : IsAcuteCone Γ)
    {p : ℕ} {s : ℝ} (hadm : LowRegularityAdmissible p s)
    {σ_sign : ℝ} (hσ_abs : |σ_sign| = 1)
    {C_diff T : ℝ} (hC_diff : 0 < C_diff)
    (hdiff_le : ∀ u v,
      ‖conePowerOp hadm hΓ u - conePowerOp hadm hΓ v‖ ≤ C_diff * (‖u‖ + ‖v‖) ^ (p - 1) * ‖u - v‖)
    (hT_pos : 0 < T)
    (v₀ w₀ : ConeSobolevSpace Space1D Γ s)
    (v₁ w₁ : ConeSobolevSpace Space1D Γ (s - 1))
    (u_v u_w : ℝ → ConeSobolevSpace Space1D Γ s)
    (huv : IsDuhamelWaveSolution1D hadm hΓ σ_sign v₀ v₁ T u_v)
    (huw : IsDuhamelWaveSolution1D hadm hΓ σ_sign w₀ w₁ T u_w)
    (t : ℝ) (ht : t ∈ Set.Icc (-T) T) :
    ‖u_v t - u_w t‖ ≤
      (‖v₀ - w₀‖ + (1 + T) * ‖v₁ - w₁‖) *
        Real.exp ((1 + 2 * T) * C_diff *
          (sSup ((fun τ ↦ ‖u_v τ‖ + ‖u_w τ‖) '' Set.Icc (-T) T)) ^ (p - 1) * |t|) := by
  let I_T : Set ℝ := Set.Icc (-T) T
  let M_vw : ℝ := sSup ((fun τ ↦ ‖u_v τ‖ + ‖u_w τ‖) '' I_T)
  have hM_bdd : BddAbove ((fun τ ↦ ‖u_v τ‖ + ‖u_w τ‖) '' I_T) :=
    (isCompact_Icc.image_of_continuousOn
      (huv.1.norm.add huw.1.norm)).bddAbove
  have hM_ge : ∀ τ ∈ I_T, ‖u_v τ‖ + ‖u_w τ‖ ≤ M_vw := fun τ hτ ↦
    le_csSup hM_bdd ⟨τ, hτ, rfl⟩
  have hM_nonneg : 0 ≤ M_vw :=
    le_trans (by positivity) (hM_ge 0 ⟨by linarith, by linarith⟩)
  let δ₀ : ℝ := ‖v₀ - w₀‖ + (1 + T) * ‖v₁ - w₁‖
  have hδ₀_nonneg : 0 ≤ δ₀ := by positivity
  let K_lip : ℝ := (1 + 2 * T) * C_diff * M_vw ^ (p - 1)
  have hK_nonneg : 0 ≤ K_lip := by positivity
  have hdiff_int : ∀ r ∈ I_T,
      ‖u_v r - u_w r‖ ≤ δ₀ + K_lip * |∫ τ in (0 : ℝ)..r, ‖u_v τ - u_w τ‖| := by
    intro r hr
    rw [huv.2 r hr, huw.2 r hr]
    have hlin :
        ‖(cosWaveOp s r v₀ + sincWaveOp s r v₁) -
          (cosWaveOp s r w₀ + sincWaveOp s r w₁)‖ ≤ δ₀ := by
      have hr_abs : |r| ≤ T := abs_le.mpr hr
      calc
        ‖(cosWaveOp s r v₀ + sincWaveOp s r v₁) -
            (cosWaveOp s r w₀ + sincWaveOp s r w₁)‖
            = ‖cosWaveOp s r (v₀ - w₀) + sincWaveOp s r (v₁ - w₁)‖ := by
                rw [map_sub, map_sub]; congr 1; abel
        _ ≤ ‖cosWaveOp s r (v₀ - w₀)‖ + ‖sincWaveOp s r (v₁ - w₁)‖ := norm_add_le _ _
        _ ≤ ‖v₀ - w₀‖ + (1 + |r|) * ‖v₁ - w₁‖ :=
              add_le_add (norm_cosWaveOp_le s r _) (norm_sincWaveOp_le s r _)
        _ ≤ δ₀ := by
              dsimp [δ₀]
              gcongr
    have hint_v : IntervalIntegrable (fun τ : ℝ ↦
        sincWaveOp s (r - τ) (conePowerOp hadm hΓ (u_v τ))) volume 0 r :=
      intervalIntegrable_duhamelKernel hadm hΓ huv.1
        (uIcc_subset_Icc ⟨by linarith, by linarith⟩ hr)
    have hint_w : IntervalIntegrable (fun τ : ℝ ↦
        sincWaveOp s (r - τ) (conePowerOp hadm hΓ (u_w τ))) volume 0 r :=
      intervalIntegrable_duhamelKernel hadm hΓ huw.1
        (uIcc_subset_Icc ⟨by linarith, by linarith⟩ hr)
    let I_v := ∫ τ in (0 : ℝ)..r, sincWaveOp s (r - τ) (conePowerOp hadm hΓ (u_v τ))
    let I_w := ∫ τ in (0 : ℝ)..r, sincWaveOp s (r - τ) (conePowerOp hadm hΓ (u_w τ))
    have hnonlin : ‖σ_sign • I_v - σ_sign • I_w‖ ≤
        K_lip * |∫ τ in (0 : ℝ)..r, ‖u_v τ - u_w τ‖| := by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, hσ_abs, one_mul]
      dsimp [I_v, I_w]
      rw [← Submodule.coe_sub, ← intervalIntegral.integral_sub hint_v hint_w]
      have hsub_uIcc : uIcc 0 r ⊆ I_T := uIcc_subset_Icc ⟨by linarith, by linarith⟩ hr
      have hnorm_int : IntervalIntegrable (fun τ : ℝ ↦ K_lip * ‖u_v τ - u_w τ‖) volume 0 r :=
        ((huv.1.sub huw.1).norm.mono hsub_uIcc).intervalIntegrable.const_mul K_lip
      have hpt : ∀ τ ∈ uIcc 0 r,
          ‖sincWaveOp s (r - τ) (conePowerOp hadm hΓ (u_v τ)) -
            sincWaveOp s (r - τ) (conePowerOp hadm hΓ (u_w τ))‖ ≤
            K_lip * ‖u_v τ - u_w τ‖ := by
        intro τ hτ
        have hτ_mem : τ ∈ I_T := hsub_uIcc hτ
        have hrt_abs : |r - τ| ≤ 2 * T :=
          abs_le.mpr ⟨by linarith [hτ_mem.1, hτ_mem.2, hr.1, hr.2],
            by linarith [hτ_mem.1, hτ_mem.2, hr.1, hr.2]⟩
        rw [← map_sub]
        calc
          ‖sincWaveOp s (r - τ)
              (conePowerOp hadm hΓ (u_v τ) - conePowerOp hadm hΓ (u_w τ))‖
              ≤ (1 + |r - τ|) *
                  ‖conePowerOp hadm hΓ (u_v τ) - conePowerOp hadm hΓ (u_w τ)‖ :=
                norm_sincWaveOp_le s _ _
          _ ≤ (1 + 2 * T) *
                (C_diff * (‖u_v τ‖ + ‖u_w τ‖) ^ (p - 1) * ‖u_v τ - u_w τ‖) := by
                gcongr
                exact hdiff_le _ _
          _ ≤ K_lip * ‖u_v τ - u_w τ‖ := by
                dsimp [K_lip]
                rw [← mul_assoc, ← mul_assoc]
                refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg (u_v τ - u_w τ))
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                exact pow_le_pow_left₀ (by positivity) (hM_ge τ hτ_mem) _
      have hdiff_int : IntervalIntegrable
          (fun τ : ℝ ↦
            sincWaveOp s (r - τ) (conePowerOp hadm hΓ (u_v τ)) -
              sincWaveOp s (r - τ) (conePowerOp hadm hΓ (u_w τ))) volume 0 r :=
        hint_v.sub hint_w
      calc
        ‖∫ τ in (0 : ℝ)..r,
            (sincWaveOp s (r - τ) (conePowerOp hadm hΓ (u_v τ)) -
              sincWaveOp s (r - τ) (conePowerOp hadm hΓ (u_w τ)))‖
            ≤ |∫ τ in (0 : ℝ)..r, K_lip * ‖u_v τ - u_w τ‖| := by
              rcases le_total 0 r with hr0 | hr0
              · rw [abs_of_nonneg (intervalIntegral.integral_nonneg hr0
                  fun _ _ ↦ mul_nonneg hK_nonneg (norm_nonneg _))]
                exact intervalIntegral.norm_integral_le_of_norm_le hr0
                  (Filter.Eventually.of_forall fun τ hτ ↦
                    hpt τ (Icc_subset_uIcc (Ioc_subset_Icc_self hτ)))
                  hnorm_int
              · rw [intervalIntegral.integral_symm r 0, norm_neg,
                  intervalIntegral.integral_symm r 0, abs_neg,
                  abs_of_nonneg (intervalIntegral.integral_nonneg hr0
                    fun _ _ ↦ mul_nonneg hK_nonneg (norm_nonneg _))]
                refine intervalIntegral.norm_integral_le_of_norm_le hr0
                  (Filter.Eventually.of_forall fun τ hτ ↦ hpt τ ?_)
                  hnorm_int.symm
                rw [uIcc_comm]
                exact Icc_subset_uIcc (Ioc_subset_Icc_self hτ)
        _ = K_lip * |∫ τ in (0 : ℝ)..r, ‖u_v τ - u_w τ‖| := by
              rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_nonneg hK_nonneg]
    calc
      ‖(cosWaveOp s r v₀ + sincWaveOp s r v₁ + σ_sign • I_v) -
        (cosWaveOp s r w₀ + sincWaveOp s r w₁ + σ_sign • I_w)‖
          = ‖((cosWaveOp s r v₀ + sincWaveOp s r v₁) -
              (cosWaveOp s r w₀ + sincWaveOp s r w₁)) +
            (σ_sign • I_v - σ_sign • I_w)‖ := by
              rw [add_sub_add_comm]
      _ ≤ δ₀ + K_lip * |∫ τ in (0 : ℝ)..r, ‖u_v τ - u_w τ‖| :=
            (norm_add_le _ _).trans (add_le_add hlin hnonlin)
  have hgronwall_dir : ∀ (dir : ℝ), dir = 1 ∨ dir = -1 → ∀ r ∈ Set.Icc (0 : ℝ) T,
      ‖u_v (dir * r) - u_w (dir * r)‖ ≤ δ₀ * Real.exp (K_lip * r) := by
    intro dir hdir r hr
    let φ : ℝ → ℝ := fun τ ↦ ‖u_v (dir * τ) - u_w (dir * τ)‖
    have hφ_cont : ContinuousOn φ (Set.Icc 0 T) := by
      have hmap : MapsTo (fun τ : ℝ ↦ dir * τ) (Set.Icc 0 T) I_T := by
        intro τ hτ
        rcases hdir with rfl | rfl <;> constructor <;> linarith [hτ.1, hτ.2]
      exact (huv.1.sub huw.1).norm.comp
        (continuous_const_mul dir).continuousOn hmap
    let φ_ext : ℝ → ℝ := fun τ ↦ φ (max 0 (min T τ))
    have hφ_ext_cont : Continuous φ_ext :=
      hφ_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
        (fun τ ↦ ⟨le_max_left _ _, max_le hT_pos.le (min_le_left _ _)⟩)
    have hφ_ext_eq : ∀ τ ∈ Set.Icc (0 : ℝ) T, φ_ext τ = φ τ := by
      intro τ hτ
      dsimp [φ_ext]
      rw [min_eq_right hτ.2, max_eq_right hτ.1]
    let F : ℝ → ℝ := fun x ↦ ∫ τ in (0 : ℝ)..x, φ τ
    let F_ext : ℝ → ℝ := fun x ↦ ∫ τ in (0 : ℝ)..x, φ_ext τ
    have hF_eq_ext : ∀ x ∈ Set.Icc (0 : ℝ) T, F x = F_ext x := by
      intro x hx
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      have hτ_mem : τ ∈ Set.Icc (0 : ℝ) T :=
        (uIcc_subset_Icc ⟨le_rfl, hT_pos.le⟩ hx) hτ
      exact (hφ_ext_eq τ hτ_mem).symm
    have hF_deriv : ∀ x ∈ Set.Ico (0 : ℝ) T, HasDerivWithinAt F (φ x) (Set.Ici x) x := by
      intro x hx
      have hd_ext : HasDerivAt F_ext (φ_ext x) x :=
        intervalIntegral.integral_hasDerivAt_right (hφ_ext_cont.intervalIntegrable 0 x)
          (hφ_ext_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hφ_ext_cont.continuousAt
      rw [hφ_ext_eq x ⟨hx.1, hx.2.le⟩] at hd_ext
      have hev : F =ᶠ[𝓝[Set.Ici x] x] F_ext := by
        filter_upwards [Filter.mem_of_superset (Icc_mem_nhdsGE hx.2)
          (Set.Icc_subset_Icc_left hx.1)] with y hy
        exact hF_eq_ext y hy
      exact hd_ext.hasDerivWithinAt.congr_of_eventuallyEq hev
        (hF_eq_ext x ⟨hx.1, hx.2.le⟩)
    have hφ_le_F : ∀ x ∈ Set.Icc (0 : ℝ) T, φ x ≤ δ₀ + K_lip * F x := by
      intro x hx
      have hx_mem : dir * x ∈ I_T := by
        rcases hdir with rfl | rfl <;> constructor <;> linarith [hx.1, hx.2]
      have h1 := hdiff_int (dir * x) hx_mem
      have h_int_eq : |∫ τ in (0 : ℝ)..(dir * x), ‖u_v τ - u_w τ‖| = F x := by
        rcases hdir with rfl | rfl
        · dsimp [F, φ]
          simp only [one_mul]
          exact abs_of_nonneg (intervalIntegral.integral_nonneg hx.1 fun _ _ ↦ norm_nonneg _)
        · simp only [neg_one_mul]
          have hc := intervalIntegral.integral_comp_neg (fun τ ↦ ‖u_v (-τ) - u_w (-τ)‖)
            (a := 0) (b := -x)
          simp only [neg_zero, neg_neg] at hc
          rw [hc, intervalIntegral.integral_symm 0 x, abs_neg]
          dsimp [F, φ]
          simp only [neg_one_mul]
          exact abs_of_nonneg (intervalIntegral.integral_nonneg hx.1 fun _ _ ↦ norm_nonneg _)
      rw [h_int_eq] at h1
      exact h1
    have hF_cont : ContinuousOn F (Set.Icc 0 T) :=
      (intervalIntegral.continuous_primitive
        (fun a b ↦ hφ_ext_cont.intervalIntegrable a b) 0).continuousOn.congr hF_eq_ext
    have hgron := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := F) (f' := φ) (δ := 0) (K := K_lip) (ε := δ₀) (a := 0) (b := T)
      hF_cont hF_deriv (by simp [F])
      (fun x hx ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg
          (intervalIntegral.integral_nonneg hx.1 fun _ _ ↦ norm_nonneg _)]
        linarith [hφ_le_F x ⟨hx.1, hx.2.le⟩])
      r hr
    rw [sub_zero, Real.norm_of_nonneg
      (intervalIntegral.integral_nonneg hr.1 fun _ _ ↦ norm_nonneg _)] at hgron
    by_cases hK0 : K_lip = 0
    · have h0 := hφ_le_F r hr
      rw [hK0, zero_mul, add_zero] at h0
      rw [hK0, zero_mul, Real.exp_zero, mul_one]
      exact h0
    · rw [gronwallBound_of_K_ne_0 hK0] at hgron
      simp only [zero_mul, zero_add] at hgron
      calc
        φ r ≤ δ₀ + K_lip * F r := hφ_le_F r hr
        _ ≤ δ₀ + K_lip * (δ₀ / K_lip * (Real.exp (K_lip * r) - 1)) := by gcongr
        _ = δ₀ + δ₀ * (Real.exp (K_lip * r) - 1) := by
              rw [← mul_assoc, mul_div_cancel₀ _ hK0]
        _ = δ₀ * Real.exp (K_lip * r) := by ring
  rcases le_total 0 t with ht0 | ht0
  · rw [abs_of_nonneg ht0]
    have h1 := hgronwall_dir 1 (Or.inl rfl) t ⟨ht0, ht.2⟩
    simpa only [one_mul] using h1
  · rw [abs_of_nonpos ht0, mul_neg]
    have h1 := hgronwall_dir (-1) (Or.inr rfl) (-t) ⟨by linarith, by linarith [ht.1]⟩
    simpa only [neg_one_mul, neg_neg, mul_neg] using h1

/-- **Theorem `\ref{thm:1DNLW}`** (`arXiv:2302.13772`, Section 6, Eq. `\eqref{eq:1DNLW}`):
Suppose `(p, s)` lies in the range `\eqref{eq:rangesPS}` (`LowRegularityAdmissible p s`),
`Γ ⊂ ℝ` is a closed half-ray (`IsAcuteCone Γ`), `σ_sign ∈ {1, -1}`,
`u₀ ∈ H^s_Γ(ℝ)`, and `u₁ ∈ H^{s-1}_Γ(ℝ)`.
Then there exist `T > 0`, a solution
`u ∈ C([-T, T], H^s_Γ(ℝ)) ∩ C^1([-T, T], H^{s-1}_Γ(ℝ))` to `\eqref{eq:1DNLW}`
(`IsWaveSolution1D`), uniqueness of solutions on `[-T, T]`, and local Lipschitz continuity of
the solution map `(u₀, u₁) ↦ u` with respect to the `C([-T, T], H^s_Γ(ℝ))` norm. -/
theorem thm_1DNLW
    {Γ : ProperCone ℝ Space1D} (hΓ : IsAcuteCone Γ)
    {p : ℕ} {s : ℝ} (hadm : LowRegularityAdmissible p s)
    {σ_sign : ℝ} (hσ_sign : σ_sign = 1 ∨ σ_sign = -1)
    (u₀ : ConeSobolevSpace Space1D Γ s)
    (u₁ : ConeSobolevSpace Space1D Γ (s - 1)) :
    ∃ (T : ℝ), 0 < T ∧
      (∃ (u : ℝ → ConeSobolevSpace Space1D Γ s),
        IsWaveSolution1D hadm hΓ σ_sign u₀ u₁ T u) ∧
      (∀ (u v : ℝ → ConeSobolevSpace Space1D Γ s),
        IsWaveSolution1D hadm hΓ σ_sign u₀ u₁ T u →
        IsWaveSolution1D hadm hΓ σ_sign u₀ u₁ T v →
        ∀ t ∈ Set.Icc (-T) T, u t = v t) ∧
      (∃ (δ L : ℝ), 0 < δ ∧ 0 < L ∧
        ∀ (v₀ w₀ : ConeSobolevSpace Space1D Γ s)
          (v₁ w₁ : ConeSobolevSpace Space1D Γ (s - 1)),
          ‖v₀ - u₀‖ < δ → ‖v₁ - u₁‖ < δ →
          ‖w₀ - u₀‖ < δ → ‖w₁ - u₁‖ < δ →
          ∃ (u_v u_w : ℝ → ConeSobolevSpace Space1D Γ s),
            IsWaveSolution1D hadm hΓ σ_sign v₀ v₁ T u_v ∧
            IsWaveSolution1D hadm hΓ σ_sign w₀ w₁ T u_w ∧
            ∀ t ∈ Set.Icc (-T) T,
              ‖u_v t - u_w t‖ ≤ L * (‖v₀ - w₀‖ + ‖v₁ - w₁‖)) := by
  obtain ⟨C_pow, hC_pow, hpow_le⟩ := norm_conePowerOp_le hadm hΓ
  obtain ⟨C_diff, hC_diff, hdiff_le⟩ := norm_conePowerOp_sub_le hadm hΓ
  have hσ_abs : |σ_sign| = 1 := by
    rcases hσ_sign with rfl | rfl <;> simp
  let R₀ : ℝ := ‖u₀‖ + 2 * ‖u₁‖ + 4
  have hR₀_pos : 0 < R₀ := by dsimp [R₀]; positivity
  let K_step : ℝ := max (6 * C_pow * R₀ ^ p) (6 * C_diff * (2 * R₀) ^ (p - 1))
  have hK_step_pos : 0 < K_step := by dsimp [K_step]; positivity
  let T : ℝ := min (1 / 2) (1 / K_step)
  have hT_pos : 0 < T := lt_min (by norm_num) (one_div_pos.mpr hK_step_pos)
  have hT_le_half : T ≤ 1 / 2 := min_le_left _ _
  have hT_le_K : T ≤ 1 / K_step := min_le_right _ _
  have hT_pow_bound : 3 * C_pow * R₀ ^ p * T ≤ 1 / 2 := by
    have h1 : T ≤ 1 / (6 * C_pow * R₀ ^ p) :=
      hT_le_K.trans (one_div_le_one_div_of_le (by positivity) (le_max_left _ _))
    have h2 : T * (6 * C_pow * R₀ ^ p) ≤ 1 := (le_div_iff₀ (by positivity)).mp h1
    linarith
  have hT_diff_bound : 3 * C_diff * (2 * R₀) ^ (p - 1) * T ≤ 1 / 2 := by
    have h1 : T ≤ 1 / (6 * C_diff * (2 * R₀) ^ (p - 1)) :=
      hT_le_K.trans (one_div_le_one_div_of_le (by positivity) (le_max_right _ _))
    have h2 : T * (6 * C_diff * (2 * R₀) ^ (p - 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp h1
    linarith
  let I_T : Set ℝ := Set.Icc (-T) T
  have hexists_sol : ∀ (v₀ : ConeSobolevSpace Space1D Γ s)
      (v₁ : ConeSobolevSpace Space1D Γ (s - 1)),
      ‖v₀ - u₀‖ < 1 → ‖v₁ - u₁‖ < 1 →
      ∃ (u : ℝ → ConeSobolevSpace Space1D Γ s),
        IsWaveSolution1D hadm hΓ σ_sign v₀ v₁ T u ∧
        ∀ t ∈ I_T, ‖u t‖ ≤ R₀ := by
    intro v₀ v₁ hv₀ hv₁
    obtain ⟨u, hu, hbnd⟩ := exists_duhamelWaveSolution1D_on_ball hΓ hadm hσ_abs hC_pow hpow_le
      hC_diff hdiff_le hT_pos hT_le_half hT_pow_bound hT_diff_bound u₀ v₀ u₁ v₁ rfl hv₀ hv₁
    exact ⟨u, duhamelWaveSolution1D_mem_C1_and_pde hT_pos.le hu, hbnd⟩
  have hstability : ∀ (v₀ w₀ : ConeSobolevSpace Space1D Γ s)
      (v₁ w₁ : ConeSobolevSpace Space1D Γ (s - 1))
      (u_v u_w : ℝ → ConeSobolevSpace Space1D Γ s),
      IsDuhamelWaveSolution1D hadm hΓ σ_sign v₀ v₁ T u_v →
      IsDuhamelWaveSolution1D hadm hΓ σ_sign w₀ w₁ T u_w →
      ∀ t ∈ I_T,
        ‖u_v t - u_w t‖ ≤
          (‖v₀ - w₀‖ + (1 + T) * ‖v₁ - w₁‖) *
            Real.exp ((1 + 2 * T) * C_diff *
              (sSup ((fun τ ↦ ‖u_v τ‖ + ‖u_w τ‖) '' I_T)) ^ (p - 1) * |t|) :=
    fun v₀ w₀ v₁ w₁ u_v u_w huv huw t ht ↦
      duhamelWaveSolution1D_gronwall_stability hΓ hadm hσ_abs hC_diff hdiff_le hT_pos
        v₀ w₀ v₁ w₁ u_v u_w huv huw t ht
  obtain ⟨u₀_sol, hu₀_sol, _⟩ := hexists_sol u₀ u₁ (by simp) (by simp)
  refine ⟨T, hT_pos, ⟨u₀_sol, hu₀_sol⟩, ?_, ?_⟩
  · intro u v hu hv t ht
    have hst := hstability u₀ u₀ u₁ u₁ u v
      (isWaveSolution1D_to_isDuhamelWaveSolution1D hT_pos.le hu)
      (isWaveSolution1D_to_isDuhamelWaveSolution1D hT_pos.le hv) t ht
    simp only [sub_self, norm_zero, mul_zero, add_zero, zero_mul] at hst
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hst)
  · refine ⟨1, (1 + T) * Real.exp ((1 + 2 * T) * C_diff * (2 * R₀) ^ (p - 1) * T),
      zero_lt_one, by positivity, ?_⟩
    intro v₀ w₀ v₁ w₁ hv₀ hv₁ hw₀ hw₁
    obtain ⟨u_v, huv, huv_bnd⟩ := hexists_sol v₀ v₁ hv₀ hv₁
    obtain ⟨u_w, huw, huw_bnd⟩ := hexists_sol w₀ w₁ hw₀ hw₁
    refine ⟨u_v, u_w, huv, huw, fun t ht ↦ ?_⟩
    have ht_abs : |t| ≤ T := abs_le.mpr ht
    have hM_le : sSup ((fun τ ↦ ‖u_v τ‖ + ‖u_w τ‖) '' I_T) ≤ 2 * R₀ := by
      refine csSup_le ⟨‖u_v 0‖ + ‖u_w 0‖, ⟨0, ⟨by linarith, by linarith⟩, rfl⟩⟩ ?_
      rintro _ ⟨τ, hτ, rfl⟩
      linarith [huv_bnd τ hτ, huw_bnd τ hτ]
    have hM_nonneg : 0 ≤ sSup ((fun τ ↦ ‖u_v τ‖ + ‖u_w τ‖) '' I_T) := by
      have h0 := le_csSup
        ((isCompact_Icc.image_of_continuousOn (huv.1.norm.add huw.1.norm)).bddAbove)
        ⟨0, ⟨by linarith, by linarith⟩, rfl⟩
      exact le_trans (add_nonneg (norm_nonneg _) (norm_nonneg _)) h0
    have hst := hstability v₀ w₀ v₁ w₁ u_v u_w
      (isWaveSolution1D_to_isDuhamelWaveSolution1D hT_pos.le huv)
      (isWaveSolution1D_to_isDuhamelWaveSolution1D hT_pos.le huw) t ht
    have hexp_le :
        Real.exp ((1 + 2 * T) * C_diff *
          (sSup ((fun τ ↦ ‖u_v τ‖ + ‖u_w τ‖) '' I_T)) ^ (p - 1) * |t|) ≤
        Real.exp ((1 + 2 * T) * C_diff * (2 * R₀) ^ (p - 1) * T) := by
      gcongr
    have hdata_le : ‖v₀ - w₀‖ + (1 + T) * ‖v₁ - w₁‖ ≤
        (1 + T) * (‖v₀ - w₀‖ + ‖v₁ - w₁‖) := by
      nlinarith [norm_nonneg (v₀ - w₀)]
    calc
      ‖u_v t - u_w t‖
          ≤ (‖v₀ - w₀‖ + (1 + T) * ‖v₁ - w₁‖) *
              Real.exp ((1 + 2 * T) * C_diff *
                (sSup ((fun τ ↦ ‖u_v τ‖ + ‖u_w τ‖) '' I_T)) ^ (p - 1) * |t|) := hst
      _ ≤ ((1 + T) * (‖v₀ - w₀‖ + ‖v₁ - w₁‖)) *
            Real.exp ((1 + 2 * T) * C_diff * (2 * R₀) ^ (p - 1) * T) := by
            gcongr
      _ = (1 + T) * Real.exp ((1 + 2 * T) * C_diff * (2 * R₀) ^ (p - 1) * T) *
            (‖v₀ - w₀‖ + ‖v₁ - w₁‖) := by ring

/-- The positive orthant cone `positiveOrthantCone n` is acute (`Γ ∩ (-Γ) = {0}`). -/
theorem isAcuteCone_positiveOrthantCone (n : ℕ) : IsAcuteCone (positiveOrthantCone n) := by
  intro x hx hnx
  ext i
  have h1 : 0 ≤ x i := hx i
  have h2 : 0 ≤ (-x) i := hnx i
  simp only [PiLp.neg_apply, PiLp.zero_apply] at *
  linarith

/-- **Main Theorem (b)** (`arXiv:2302.13772`, Section 1):
Let `Γ = [0, ∞)` (`positiveOrthantCone 1` on `Space1D`) and
`H^s_Γ(ℝ) = {f ∈ H^s(ℝ) : \supp \widehat{f} ⊂ [0, ∞)}`.
Problem `\eqref{eq:NLW}` (`\partial_t^2 u - \partial_x^2 u = \pm u^p`) is locally well-posed in
`H^s_Γ(ℝ)` (`IsWaveSolution1D`) for `p = 2` and `s > -1/2`, and for `p ≥ 3` and
`s > 1/2 - 1/(2p - 4)` (`LowRegularityAdmissible p s`). -/
theorem mainTheorem_b
    {p : ℕ} {s : ℝ}
    (h_range : (p = 2 ∧ -(1 / 2 : ℝ) < s) ∨ (3 ≤ p ∧ 1 / 2 - 1 / (2 * (p : ℝ) - 4) < s))
    {σ_sign : ℝ} (hσ_sign : σ_sign = 1 ∨ σ_sign = -1)
    (u₀ : ConeSobolevSpace Space1D (positiveOrthantCone 1) s)
    (u₁ : ConeSobolevSpace Space1D (positiveOrthantCone 1) (s - 1)) :
    ∃ (T : ℝ), 0 < T ∧
      (∃ (u : ℝ → ConeSobolevSpace Space1D (positiveOrthantCone 1) s),
        IsWaveSolution1D h_range (isAcuteCone_positiveOrthantCone 1) σ_sign u₀ u₁ T u) ∧
      (∀ (u v : ℝ → ConeSobolevSpace Space1D (positiveOrthantCone 1) s),
        IsWaveSolution1D h_range (isAcuteCone_positiveOrthantCone 1) σ_sign u₀ u₁ T u →
        IsWaveSolution1D h_range (isAcuteCone_positiveOrthantCone 1) σ_sign u₀ u₁ T v →
        ∀ t ∈ Set.Icc (-T) T, u t = v t) ∧
      (∃ (δ L : ℝ), 0 < δ ∧ 0 < L ∧
        ∀ (v₀ w₀ : ConeSobolevSpace Space1D (positiveOrthantCone 1) s)
          (v₁ w₁ : ConeSobolevSpace Space1D (positiveOrthantCone 1) (s - 1)),
          ‖v₀ - u₀‖ < δ → ‖v₁ - u₁‖ < δ →
          ‖w₀ - u₀‖ < δ → ‖w₁ - u₁‖ < δ →
          ∃ (u_v u_w : ℝ → ConeSobolevSpace Space1D (positiveOrthantCone 1) s),
            IsWaveSolution1D h_range (isAcuteCone_positiveOrthantCone 1) σ_sign v₀ v₁ T u_v ∧
            IsWaveSolution1D h_range (isAcuteCone_positiveOrthantCone 1) σ_sign w₀ w₁ T u_w ∧
            ∀ t ∈ Set.Icc (-T) T,
              ‖u_v t - u_w t‖ ≤ L * (‖v₀ - w₀‖ + ‖v₁ - w₁‖)) :=
  thm_1DNLW (isAcuteCone_positiveOrthantCone 1) h_range hσ_sign u₀ u₁

/-- **Well-posedness below `L^2(ℝ)`** (`p = 2, s = -1/4 < 0 = s_{\mathrm{sob}}`):
explicit non-vacuity witness showing that `mainTheorem_b` applies strictly below `L^2(ℝ)`. -/
theorem wellPosedness1D_below_L2
    {σ_sign : ℝ} (hσ_sign : σ_sign = 1 ∨ σ_sign = -1)
    (u₀ : ConeSobolevSpace Space1D (positiveOrthantCone 1) (-1 / 4 : ℝ))
    (u₁ : ConeSobolevSpace Space1D (positiveOrthantCone 1) (-1 / 4 - 1 : ℝ)) :
    (-1 / 4 : ℝ) < sobolevThreshold1D 2 ∧
      ∃ (T : ℝ), 0 < T ∧
        ∃ (u : ℝ → ConeSobolevSpace Space1D (positiveOrthantCone 1) (-1 / 4 : ℝ)),
          IsWaveSolution1D
            (Or.inl ⟨rfl, by norm_num⟩) (isAcuteCone_positiveOrthantCone 1) σ_sign u₀ u₁ T u := by
  refine ⟨by rw [sobolevThreshold1D_def]; norm_num, ?_⟩
  obtain ⟨T, hT, hex, _, _⟩ :=
    mainTheorem_b (Or.inl ⟨rfl, by norm_num⟩) hσ_sign u₀ u₁
  exact ⟨T, hT, hex⟩

/-- **Well-posedness below `s_{\mathrm{sob}}` for cubic waves**
(`p = 3, s = 1/12 < 1/6 = s_{\mathrm{sob}}`):
explicit non-vacuity witness showing that `mainTheorem_b` improves `s_{\mathrm{sob}}`
for `p = 3`. -/
theorem wellPosedness1D_below_sobolevThreshold_cubic
    {σ_sign : ℝ} (hσ_sign : σ_sign = 1 ∨ σ_sign = -1)
    (u₀ : ConeSobolevSpace Space1D (positiveOrthantCone 1) (1 / 12 : ℝ))
    (u₁ : ConeSobolevSpace Space1D (positiveOrthantCone 1) (1 / 12 - 1 : ℝ)) :
    (1 / 12 : ℝ) < sobolevThreshold1D 3 ∧
      ∃ (T : ℝ), 0 < T ∧
        ∃ (u : ℝ → ConeSobolevSpace Space1D (positiveOrthantCone 1) (1 / 12 : ℝ)),
          IsWaveSolution1D (Or.inr ⟨le_rfl, by norm_num⟩)
            (isAcuteCone_positiveOrthantCone 1) σ_sign u₀ u₁ T u := by
  refine ⟨by rw [sobolevThreshold1D_def]; norm_num, ?_⟩
  obtain ⟨T, hT, hex, _, _⟩ :=
    mainTheorem_b (Or.inr ⟨le_rfl, by norm_num⟩) hσ_sign u₀ u₁
  exact ⟨T, hT, hex⟩

/-- For `p ≥ 4`, the 1D Sobolev threshold `s_{\mathrm{sob}}(p) = max(1/2 - 1/p, 0)` is at most
the lower bound `1/2 - 1/(2p - 4)` of `\eqref{eq:rangesPS}`, so `mainTheorem_b` improves
`s_{\mathrm{sob}}` only for `p = 2` and `p = 3` (Section 6, remark after Theorem `\ref{thm:1DNLW}`,
lines 587–589). -/
theorem sobolevThreshold1D_le_lowRegularityBound_of_four_le {p : ℕ} (hp : 4 ≤ p) :
    sobolevThreshold1D p ≤ 1 / 2 - 1 / (2 * (p : ℝ) - 4) := by
  have hp_real : (4 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp
  have hden1 : (0 : ℝ) < (p : ℝ) := by linarith
  have hden2 : (0 : ℝ) < 2 * (p : ℝ) - 4 := by linarith
  have h1 : 1 / (2 * (p : ℝ) - 4) ≤ 1 / (p : ℝ) :=
    one_div_le_one_div_of_le hden1 (by linarith)
  have h2 : 1 / (2 * (p : ℝ) - 4) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  rw [sobolevThreshold1D_def]
  exact max_le (by linarith) (by linarith)

/-- Every 1D cone-supported Sobolev space `H^s_{[0,∞)}(ℝ)` contains a nonzero element,
constructed as `𝓕⁻¹ φ` for a smooth compactly supported nonnegative bump `φ` supported inside
`(0, ∞)`. -/
theorem exists_nonzero_coneSobolevSpace_positiveOrthant1D (s : ℝ) :
    ∃ u : ConeSobolevSpace Space1D (positiveOrthantCone 1) s, u ≠ 0 := by
  let c : Space1D := EuclideanSpace.single (0 : Fin 1) (2 : ℝ)
  let χ : ContDiffBump c := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let φ : 𝓓((⊤ : Opens Space1D), ℝ) :=
    ⟨χ, χ.contDiff, χ.hasCompactSupport, fun _ _ ↦ trivial⟩
  let φs : 𝓢(Space1D, ℂ) := toSchwartzComplex φ
  let u_schwartz : 𝓢(Space1D, ℂ) := 𝓕⁻ φs
  have hu_mem : TemperedDistribution.MemSobolev s 2 (u_schwartz : 𝓢'(Space1D, ℂ)) :=
    u_schwartz.memSobolev
  let u_bessel : H^{s}(Space1D) := hu_mem.toBesselPotentialSpace
  have h𝓕u :
      FourierTransform.fourier (u_bessel : 𝓢'(Space1D, ℂ)) = (φs : 𝓢'(Space1D, ℂ)) := by
    rw [TemperedDistribution.MemSobolev.toBesselPotentialSpace_toDistr hu_mem,
      TemperedDistribution.fourier_toTemperedDistributionCLM_eq,
      FourierTransform.fourier_fourierInv_eq]
  have hsupp_van :
      Distribution.IsVanishingOn (φs : 𝓢'(Space1D, ℂ))
        ((positiveOrthantCone 1 : Set Space1D)ᶜ) := by
    intro ψ hψ
    rw [SchwartzMap.coe_apply]
    have hint0 : ∀ x : Space1D, ψ x • φs x = 0 := by
      intro x
      by_cases hx : x ∈ Metric.closedBall c (1 / 2)
      · have hdist : ‖x - c‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
        have hcoord : |x 0 - 2| ≤ 1 / 2 := by
          have hle := PiLp.norm_apply_le (x - c) (0 : Fin 1)
          have hc0 : c 0 = 2 := by simp [c]
          rw [PiLp.sub_apply, hc0, Real.norm_eq_abs] at hle
          exact hle.trans hdist
        have hx_cone : x ∈ (positiveOrthantCone 1 : Set Space1D) := by
          rw [SetLike.mem_coe, mem_positiveOrthantCone_iff]
          intro i
          rw [Fin.eq_zero i]
          linarith [(abs_le.mp hcoord).1]
        have hx_not_supp : x ∉ tsupport (ψ : Space1D → ℂ) := fun hmem ↦ hψ hmem hx_cone
        rw [image_eq_zero_of_notMem_tsupport hx_not_supp, zero_smul]
      · have hx_not_supp : x ∉ tsupport (χ : Space1D → ℝ) := by
          rwa [χ.tsupport_eq]
        have hχ0 : χ x = 0 := image_eq_zero_of_notMem_tsupport hx_not_supp
        have hφ0 : φs x = 0 := by
          rw [toSchwartzComplex_apply]
          change (χ x : ℂ) = 0
          simp [hχ0]
        rw [hφ0, smul_zero]
    simp_rw [hint0, integral_zero]
  have hu_cone : u_bessel ∈ ConeSobolevSpace Space1D (positiveOrthantCone 1) s := by
    rw [mem_coneSobolevSpace_iff, h𝓕u]
    exact (disjoint_compl_left_iff_subset.mp
      ((tempered_isVanishingOn_iff_disjoint_dsupport (φs : 𝓢'(Space1D, ℂ))
        (positiveOrthantCone 1).isClosed.isOpen_compl).mp hsupp_van))
  refine ⟨⟨u_bessel, hu_cone⟩, fun hu0 ↦ ?_⟩
  have hb0 : u_bessel = 0 := congrArg Subtype.val hu0
  have hd0 : (u_bessel : 𝓢'(Space1D, ℂ)) = 0 := by simp [hb0]
  have hφ_zero : (φs : 𝓢'(Space1D, ℂ)) φs = 0 := by
    rw [← h𝓕u, hd0, FourierTransform.fourier_zero]
    rfl
  rw [SchwartzMap.coe_apply] at hφ_zero
  have hpt : (fun x : Space1D ↦ φs x • φs x) = fun x : Space1D ↦ (((χ x) ^ 2 : ℝ) : ℂ) := by
    funext x
    rw [toSchwartzComplex_apply]
    change (χ x : ℂ) * (χ x : ℂ) = (((χ x) ^ 2 : ℝ) : ℂ)
    push_cast
    ring
  have hre_eq :
      (∫ x : Space1D, φs x • φs x) = ((∫ x : Space1D, (χ x) ^ 2 : ℝ) : ℂ) := by
    rw [hpt]
    exact integral_ofReal
  have hint_zero : ∫ x : Space1D, (χ x) ^ 2 = 0 := by
    rw [hre_eq] at hφ_zero
    exact Complex.ofReal_eq_zero.mp hφ_zero
  have hint_pos : 0 < ∫ x : Space1D, (χ x) ^ 2 :=
    (χ.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (χ.hasCompactSupport.comp_left (g := fun t : ℝ ↦ t ^ 2) (zero_pow two_ne_zero))
      (fun _ ↦ sq_nonneg _)
      (x := c)
      (by
        have hc1 : χ c = 1 :=
          χ.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
        simp [hc1])
  exact hint_pos.ne' hint_zero

/-- Unconditional non-vacuity witness for `mainTheorem_b` at both low-regularity regimes
(`p = 2, s = -1/4 < 0 = s_{\mathrm{sob}}(2)` and `p = 3, s = 1/12 < 1/6 = s_{\mathrm{sob}}(3)`),
exhibiting nonzero Cauchy data `(u₀, u₁)` and a nontrivial solution `u` (`u 0 = u₀ ≠ 0`). -/
theorem mainTheorem_b_nonvacuous_witness
    {σ_sign : ℝ} (hσ_sign : σ_sign = 1 ∨ σ_sign = -1) :
    ((-1 / 4 : ℝ) < sobolevThreshold1D 2 ∧
      ∃ (u₀ : ConeSobolevSpace Space1D (positiveOrthantCone 1) (-1 / 4 : ℝ))
        (u₁ : ConeSobolevSpace Space1D (positiveOrthantCone 1) (-1 / 4 - 1 : ℝ)),
        u₀ ≠ 0 ∧ u₁ ≠ 0 ∧
        ∃ (T : ℝ), 0 < T ∧
          ∃ (u : ℝ → ConeSobolevSpace Space1D (positiveOrthantCone 1) (-1 / 4 : ℝ)),
            IsWaveSolution1D (Or.inl ⟨rfl, by norm_num⟩)
              (isAcuteCone_positiveOrthantCone 1) σ_sign u₀ u₁ T u ∧
            u 0 = u₀ ∧ u 0 ≠ 0) ∧
    ((1 / 12 : ℝ) < sobolevThreshold1D 3 ∧
      ∃ (u₀ : ConeSobolevSpace Space1D (positiveOrthantCone 1) (1 / 12 : ℝ))
        (u₁ : ConeSobolevSpace Space1D (positiveOrthantCone 1) (1 / 12 - 1 : ℝ)),
        u₀ ≠ 0 ∧ u₁ ≠ 0 ∧
        ∃ (T : ℝ), 0 < T ∧
          ∃ (u : ℝ → ConeSobolevSpace Space1D (positiveOrthantCone 1) (1 / 12 : ℝ)),
            IsWaveSolution1D (Or.inr ⟨le_rfl, by norm_num⟩)
              (isAcuteCone_positiveOrthantCone 1) σ_sign u₀ u₁ T u ∧
            u 0 = u₀ ∧ u 0 ≠ 0) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨u₀, hu₀⟩ := exists_nonzero_coneSobolevSpace_positiveOrthant1D (-1 / 4 : ℝ)
    obtain ⟨u₁, hu₁⟩ := exists_nonzero_coneSobolevSpace_positiveOrthant1D (-1 / 4 - 1 : ℝ)
    obtain ⟨hs, T, hT, u, hu⟩ := wellPosedness1D_below_L2 hσ_sign u₀ u₁
    exact ⟨hs, u₀, u₁, hu₀, hu₁, T, hT, u, hu, hu.2.1, hu.2.1 ▸ hu₀⟩
  · obtain ⟨u₀, hu₀⟩ := exists_nonzero_coneSobolevSpace_positiveOrthant1D (1 / 12 : ℝ)
    obtain ⟨u₁, hu₁⟩ := exists_nonzero_coneSobolevSpace_positiveOrthant1D (1 / 12 - 1 : ℝ)
    obtain ⟨hs, T, hT, u, hu⟩ := wellPosedness1D_below_sobolevThreshold_cubic hσ_sign u₀ u₁
    exact ⟨hs, u₀, u₁, hu₀, hu₁, T, hT, u, hu, hu.2.1, hu.2.1 ▸ hu₀⟩

/-- Unconditional joint-hypothesis non-degeneracy witness combining nontriviality of
`H^s_{[0,∞)}(ℝ)` for all `s : ℝ` with nonzero `mainTheorem_b` solutions for both `p = 2, s = -1/4`
and `p = 3, s = 1/12`. -/
theorem exists_nonzero_coneSobolevSpace_and_mainTheorem_b_witness :
    (∀ s : ℝ, ∃ u : ConeSobolevSpace Space1D (positiveOrthantCone 1) s, u ≠ 0) ∧
      (∀ {σ_sign : ℝ}, σ_sign = 1 ∨ σ_sign = -1 →
        ((-1 / 4 : ℝ) < sobolevThreshold1D 2 ∧
          ∃ (u₀ : ConeSobolevSpace Space1D (positiveOrthantCone 1) (-1 / 4 : ℝ))
            (u₁ : ConeSobolevSpace Space1D (positiveOrthantCone 1) (-1 / 4 - 1 : ℝ)),
            u₀ ≠ 0 ∧ u₁ ≠ 0 ∧
            ∃ (T : ℝ), 0 < T ∧
              ∃ (u : ℝ → ConeSobolevSpace Space1D (positiveOrthantCone 1) (-1 / 4 : ℝ)),
                IsWaveSolution1D (Or.inl ⟨rfl, by norm_num⟩)
                  (isAcuteCone_positiveOrthantCone 1) σ_sign u₀ u₁ T u ∧
                u 0 = u₀ ∧ u 0 ≠ 0) ∧
        ((1 / 12 : ℝ) < sobolevThreshold1D 3 ∧
          ∃ (u₀ : ConeSobolevSpace Space1D (positiveOrthantCone 1) (1 / 12 : ℝ))
            (u₁ : ConeSobolevSpace Space1D (positiveOrthantCone 1) (1 / 12 - 1 : ℝ)),
            u₀ ≠ 0 ∧ u₁ ≠ 0 ∧
            ∃ (T : ℝ), 0 < T ∧
              ∃ (u : ℝ → ConeSobolevSpace Space1D (positiveOrthantCone 1) (1 / 12 : ℝ)),
                IsWaveSolution1D (Or.inr ⟨le_rfl, by norm_num⟩)
                  (isAcuteCone_positiveOrthantCone 1) σ_sign u₀ u₁ T u ∧
                u 0 = u₀ ∧ u 0 ≠ 0)) :=
  ⟨exists_nonzero_coneSobolevSpace_positiveOrthant1D, fun hσ ↦ mainTheorem_b_nonvacuous_witness hσ⟩

end WaveCauchy1D

end Papers.arxiv_2302_13772
