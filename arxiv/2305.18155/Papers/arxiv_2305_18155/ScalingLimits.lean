module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malte Henkel, Stoimen Stoimenov, "Dynamical
   symmetries in the non-equilibrium dynamics of the directed spherical model", arXiv:2305.18155
   (v1), https://arxiv.org/abs/2305.18155v1, DOI: https://doi.org/10.1016/j.nuclphysb.2023.116379.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18155.CorrelatorRelevance
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Section 3 Scaling Limits & Thermal-Noise Correlator Limit (`arXiv:2305.18155v1`, Sec. 3)

Top-level Section 3 (`sec:reponse-corr`, L432–617) module for Henkel and Stoimenov, *Dynamical
symmetries in the non-equilibrium dynamics of the directed spherical model* (`arXiv:2305.18155v1`,
*Nucl. Phys. B* **997**, 116379 (2023)), re-exporting `ScalingLimitsResponse`,
`ResponseFourierInversion`, `CorrelatorFourierTransform`, and `CorrelatorRelevance`, and proving:
1. Thermal-noise-relevant meta-Schrödinger two-time correlator scaling limit (`gl:C-therm`,
   `L597–608`).
2. Meta-conformal collapse of the Kummer factor ${}_1\mathrm{F}_1(1+\digamma; 2+\digamma;
   2\vec{q}_\perp^2 s) \to 1$ (`L520–521`).

All declarations live strictly in `namespace Papers.arxiv_2305_18155`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_18155

open Filter MeasureTheory Set
open scoped Topology

section CorrelatorScalingLimits

private lemma continuous_confluentHypergeometric {a b : ℝ} (hb : ∀ kn : ℕ, (kn : ℝ) ≠ -b) :
    Continuous (SpecialFunctions.confluentHypergeometric a b : ℝ → ℝ) := by
  have h := (SpecialFunctions.confluentHypergeometricSeries ℝ a b).continuousOn
  rw [SpecialFunctions.confluentHypergeometricSeries_radius_top ℝ a b hb, Metric.eball_top,
    continuousOn_univ] at h
  exact h.congr fun x => by
    rw [SpecialFunctions.confluentHypergeometric_sum_eq,
      SpecialFunctions.confluentHypergeometric_eq_tsum]

private lemma intervalIntegrable_kummerKernel {a b : ℝ} (ha : 0 < a) (hab : a < b) (x : ℝ) :
    IntervalIntegrable
      (fun u : ℝ => Real.exp (x * u) * u ^ (a - 1) * (1 - u) ^ (b - a - 1)) volume 0 1 :=
  ((TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha (sub_pos.mpr hab) (u := 0) (v := 1)
    (by simp) (by simp)).continuousOn_mul (by fun_prop : ContinuousOn
      (fun u : ℝ => Real.exp (x * u)) (Set.uIcc 0 1))).congr fun _ _ => (mul_assoc _ _ _).symm

private lemma confluentHypergeometric_pos_of_lt {a b : ℝ} (ha : 0 < a) (hab : a < b) (x : ℝ) :
    0 < SpecialFunctions.confluentHypergeometric a b x := by
  rw [confluentHypergeometric_eq_beta_integral ha hab x]
  exact mul_pos (inv_pos.mpr (ProbabilityTheory.beta_pos ha (sub_pos.mpr hab)))
    (intervalIntegral.intervalIntegral_pos_of_pos_on (intervalIntegrable_kummerKernel ha hab x)
      (fun u hu => mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hu.1 _))
        (Real.rpow_pos_of_pos (sub_pos.mpr hu.2) _)) zero_lt_one)

private lemma kummerInitCoeff_pos {α : ℝ} (hα1 : -1 < α) : 0 < kummerInitCoeff α := by
  rw [kummerInitCoeff_def]
  exact div_pos (pow_pos (Real.Gamma_pos_of_pos (by linarith)) 2)
    (Real.Gamma_pos_of_pos (by linarith))

private lemma dispOmegaSymm_neg {d : ℕ} (q : Fin d → ℝ) :
    dispOmegaSymm (-q) = dispOmegaSymm q := by
  simp only [dispOmegaSymm_def, Pi.neg_apply, Real.cos_neg]

private lemma twoTimeCorr_exp_preferredBias {d : ℕ} [NeZero d] (v t s : ℝ) (q : Fin d → ℝ) :
    -dispOmega (preferredBias d v) q * (t : ℂ) - dispOmega (preferredBias d v) (-q) * (s : ℂ) =
      -(dispOmegaSymm q : ℂ) * ((t + s : ℝ) : ℂ) -
        2 * Complex.I * ((v * Real.sin (q 0) * (t - s) : ℝ) : ℂ) := by
  rw [dispOmega_preferredBias, dispOmega_preferredBias, dispOmegaSymm_neg, Pi.neg_apply,
    Real.sin_neg]
  push_cast; ring

private lemma tendsto_twoTimeCorr_exp_ratio {d : ℕ} [NeZero d] (v : ℝ) {y : ℝ} (hy : 1 < y)
    {k₀ : ℝ} {q : ℝ → Fin d → ℝ}
    (hq0 : ∀ᶠ s in atTop, q s 0 = (y * s - s)⁻¹ * k₀)
    (hdisp : Tendsto (fun s : ℝ => (dispOmegaSymm (q s) - perpNormSq (q s)) * (y * s + s))
      atTop (𝓝 0)) :
    Tendsto (fun s : ℝ =>
      Complex.exp (-dispOmega (preferredBias d v) (q s) * ((y * s : ℝ) : ℂ) -
          dispOmega (preferredBias d v) (-q s) * (s : ℂ)) /
        Complex.exp (-2 * Complex.I * ((v * q s 0 * (y * s - s) : ℝ) : ℂ) -
          ((perpNormSq (q s) * (y * s + s) : ℝ) : ℂ))) atTop (𝓝 1) := by
  have hsin_diff : Tendsto (fun s : ℝ => (Real.sin (q s 0) - q s 0) * (y * s - s)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbd : ∀ᶠ s : ℝ in atTop,
        ‖(Real.sin (q s 0) - q s 0) * (y * s - s)‖ ≤ |k₀| ^ 3 / 6 * (y * s - s)⁻¹ ^ 2 := by
      filter_upwards [eventually_gt_atTop 0, hq0] with s hs hqs
      have hτ : 0 < y * s - s := by nlinarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hτ]
      refine (mul_le_mul_of_nonneg_right (abs_sin_sub_self_le _) hτ.le).trans_eq ?_
      rw [hqs, abs_mul, abs_of_pos (inv_pos.mpr hτ), mul_pow]
      field_simp [hτ.ne']
    have hτ_lim : Tendsto (fun s : ℝ => y * s - s) atTop atTop :=
      (tendsto_id.const_mul_atTop (by linarith : 0 < y - 1)).congr fun s => by
        dsimp only [id]; ring
    have hlim : Tendsto (fun s : ℝ => |k₀| ^ 3 / 6 * (y * s - s)⁻¹ ^ 2) atTop (𝓝 0) := by
      simpa using ((tendsto_inv_atTop_zero.comp hτ_lim).pow 2).const_mul (|k₀| ^ 3 / 6)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => norm_nonneg _) hbd
  have hexp_diff : Tendsto (fun s : ℝ =>
      (-dispOmega (preferredBias d v) (q s) * ((y * s : ℝ) : ℂ) -
          dispOmega (preferredBias d v) (-q s) * (s : ℂ)) -
        (-2 * Complex.I * ((v * q s 0 * (y * s - s) : ℝ) : ℂ) -
          ((perpNormSq (q s) * (y * s + s) : ℝ) : ℂ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ =>
        -(((dispOmegaSymm (q s) - perpNormSq (q s)) * (y * s + s) : ℝ) : ℂ)) atTop (𝓝 0) := by
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hdisp).neg
    have h2 : Tendsto (fun s : ℝ =>
        2 * Complex.I * ((v * ((Real.sin (q s 0) - q s 0) * (y * s - s)) : ℝ) : ℂ))
        atTop (𝓝 0) := by
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (hsin_diff.const_mul v)).const_mul (2 * Complex.I)
    have hsub := h1.sub h2
    rw [sub_zero] at hsub
    refine hsub.congr fun s => ?_
    rw [twoTimeCorr_exp_preferredBias]; push_cast; ring
  have htot := Complex.continuous_exp.continuousAt.tendsto.comp hexp_diff
  rw [Complex.exp_zero] at htot
  exact htot.congr fun s => by dsimp only [Function.comp_def]; rw [Complex.exp_sub]

private lemma tendsto_g_sqrt_prefactor {g : ℝ → ℝ} {digamma gInf y : ℝ}
    (hg_pos : ∀ t : ℝ, 0 ≤ t → 0 < g t) (hgInf : 0 < gInf)
    (hg_lim : Tendsto (fun t : ℝ => t ^ (-digamma) * g t) atTop (𝓝 gInf)) (hy : 1 < y) :
    Tendsto (fun s : ℝ =>
      gInf / (Real.sqrt (g (y * s) * g s) * (y * s * s) ^ (-digamma / 2))) atTop (𝓝 1) := by
  have hy0 : 0 < y := by linarith
  have hyt : Tendsto (fun s : ℝ => y * s) atTop atTop := tendsto_id.const_mul_atTop hy0
  have hprod_lim : Tendsto (fun s : ℝ =>
      ((y * s) ^ (-digamma) * g (y * s)) * (s ^ (-digamma) * g s)) atTop (𝓝 (gInf * gInf)) :=
    (hg_lim.comp hyt).mul hg_lim
  have hsqrt_lim : Tendsto (fun s : ℝ =>
      Real.sqrt (g (y * s) * g s) * (y * s * s) ^ (-digamma / 2)) atTop (𝓝 gInf) := by
    have hs_eq : ∀ᶠ s : ℝ in atTop,
        Real.sqrt (g (y * s) * g s) * (y * s * s) ^ (-digamma / 2) =
          Real.sqrt (((y * s) ^ (-digamma) * g (y * s)) * (s ^ (-digamma) * g s)) :=
      (eventually_gt_atTop 0).mono fun s hs => by
        have hys : 0 < y * s := mul_pos hy0 hs
        have hpow : (y * s * s) ^ (-digamma / 2) =
            Real.sqrt ((y * s) ^ (-digamma) * s ^ (-digamma)) := by
          rw [← Real.mul_rpow hys.le hs.le, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
          congr 1; ring
        rw [hpow, ← Real.sqrt_mul (mul_pos (hg_pos _ hys.le) (hg_pos _ hs.le)).le]
        congr 1; ring
    have hsq_lim : Tendsto (fun s : ℝ =>
        Real.sqrt (((y * s) ^ (-digamma) * g (y * s)) * (s ^ (-digamma) * g s)))
        atTop (𝓝 gInf) := by
      have hs1 := Real.continuous_sqrt.continuousAt.tendsto.comp hprod_lim
      rwa [Real.sqrt_mul_self hgInf.le] at hs1
    exact hsq_lim.congr' (hs_eq.mono fun _ h => h.symm)
  have hdiv := (tendsto_const_nhds (x := gInf)).div hsqrt_lim hgInf.ne'
  rw [div_self hgInf.ne'] at hdiv
  exact hdiv

private lemma tendsto_integral_exp_disp_div_kummer {d : ℕ} {g : ℝ → ℝ} {digamma gInf y : ℝ}
    (h1d : 0 < 1 + digamma) (hg_cont : ContinuousOn g (Set.Ici 0))
    (hg_pos : ∀ t : ℝ, 0 ≤ t → 0 < g t) (hgInf : 0 < gInf)
    (hg_lim : Tendsto (fun t : ℝ => t ^ (-digamma) * g t) atTop (𝓝 gInf))
    (hy : 1 < y) (k : Fin d → ℝ) :
    Tendsto (fun s : ℝ =>
      (∫ τ in (0 : ℝ)..s, Real.exp (2 * dispOmegaSymm (msScaleQ (y * s - s) k) * τ) * g τ) /
        (gInf * ((1 + digamma)⁻¹ * s ^ (1 + digamma) *
          SpecialFunctions.confluentHypergeometric (1 + digamma) (2 + digamma)
            (2 * (y - 1)⁻¹ * perpNormSq k)))) atTop (𝓝 1) := by
  let F₀ : ℝ := (1 + digamma)⁻¹ *
    SpecialFunctions.confluentHypergeometric (1 + digamma) (2 + digamma)
      (2 * (y - 1)⁻¹ * perpNormSq k)
  have hF₀_pos : 0 < F₀ := mul_pos (inv_pos.mpr h1d)
    (confluentHypergeometric_pos_of_lt h1d (by linarith) _)
  have hτ : Tendsto (fun s : ℝ => y * s - s) atTop atTop :=
    (tendsto_id.const_mul_atTop (by linarith : 0 < y - 1)).congr fun s => by
      dsimp only [id]; ring
  have hdisp_τ := tendsto_dispOmegaSymm_mul_metaSchrodinger hτ k
  have hperp_eq : ∀ s : ℝ, 0 < s →
      perpNormSq (msScaleQ (y * s - s) k) * s = (y - 1)⁻¹ * perpNormSq k := fun s hs => by
    have hτ0 : 0 < y * s - s := by nlinarith
    rw [perpNormSq_def, perpNormSq_def, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [msScaleQ_apply]; split_ifs
    · simp
    · rw [mul_pow, ← Real.rpow_natCast ((y * s - s) ^ (-1 / 2 : ℝ)) 2, ← Real.rpow_mul hτ0.le,
        show (-1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
      field_simp [hτ0.ne', (by linarith : y - 1 ≠ 0)]
  have hdiff_s : Tendsto (fun s : ℝ =>
      (dispOmegaSymm (msScaleQ (y * s - s) k) - perpNormSq (msScaleQ (y * s - s) k)) * s)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => dispOmegaSymm (msScaleQ (y * s - s) k) * s) atTop
        (𝓝 ((y - 1)⁻¹ * perpNormSq k)) := by
      have hlim : Tendsto (fun s : ℝ => dispOmegaSymm (msScaleQ (y * s - s) k) * s) atTop
          (𝓝 (perpNormSq k * (y - 1)⁻¹)) :=
        (hdisp_τ.mul_const (y - 1)⁻¹).congr' ((eventually_gt_atTop 0).mono fun s hs => by
          dsimp only
          rw [mul_assoc, show (y * s - s) * (y - 1)⁻¹ = s by
            field_simp [(by linarith : y - 1 ≠ 0)]])
      rwa [mul_comm (perpNormSq k) (y - 1)⁻¹] at hlim
    have h2 : Tendsto (fun s : ℝ => perpNormSq (msScaleQ (y * s - s) k) * s) atTop
        (𝓝 ((y - 1)⁻¹ * perpNormSq k)) :=
      tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun s hs => (hperp_eq s hs).symm)
    simpa [sub_mul] using h1.sub h2
  have hdisp_s : Tendsto (fun s : ℝ => 2 * dispOmegaSymm (msScaleQ (y * s - s) k) * s) atTop
      (𝓝 (2 * (y - 1)⁻¹ * perpNormSq k)) := by
    have hlim : Tendsto (fun s : ℝ => 2 * dispOmegaSymm (msScaleQ (y * s - s) k) * s) atTop
        (𝓝 (2 * perpNormSq k * (y - 1)⁻¹)) :=
      ((hdisp_τ.const_mul 2).mul_const (y - 1)⁻¹).congr'
        ((eventually_gt_atTop 0).mono fun s hs => by
          dsimp only
          rw [mul_assoc 2, mul_assoc (dispOmegaSymm _),
            show (y * s - s) * (y - 1)⁻¹ = s by field_simp [(by linarith : y - 1 ≠ 0)],
            ← mul_assoc 2])
    rwa [show 2 * perpNormSq k * (y - 1)⁻¹ = 2 * (y - 1)⁻¹ * perpNormSq k by ring] at hlim
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := min (ε / 8) (1 / 4)
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ1 : δ ≤ 1 / 4 := min_le_right _ _
  have hδε : δ ≤ ε / 8 := min_le_left _ _
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp
    (hg_lim.eventually (Metric.ball_mem_nhds gInf (mul_pos hδ0 hgInf)))
  let R : ℝ := max R₀ 1
  have hR1 : 1 ≤ R := le_max_right _ _
  have hR0 : 0 < R := by linarith
  have hg_sand : ∀ τ : ℝ, R ≤ τ →
      (1 - δ) * gInf * τ ^ digamma ≤ g τ ∧ g τ ≤ (1 + δ) * gInf * τ ^ digamma := fun τ hτ => by
    have hτ0 : 0 < τ := lt_of_lt_of_le hR0 hτ
    have hd := hR₀ τ ((le_max_left R₀ 1).trans hτ)
    rw [Real.dist_eq, abs_lt] at hd
    have h1 : (1 - δ) * gInf ≤ τ ^ (-digamma) * g τ := by linarith
    have h2 : τ ^ (-digamma) * g τ ≤ (1 + δ) * gInf := by linarith
    have hm1 := mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hτ0 digamma).le
    have hm2 := mul_le_mul_of_nonneg_right h2 (Real.rpow_pos_of_pos hτ0 digamma).le
    rw [mul_assoc (τ ^ (-digamma)), mul_comm (g τ), ← mul_assoc (τ ^ (-digamma)),
      ← Real.rpow_add hτ0, neg_add_cancel, Real.rpow_zero, one_mul] at hm1 hm2
    exact ⟨by linarith, by linarith⟩
  let η : ℝ := min (-Real.log (1 - δ)) (Real.log (1 + δ))
  have hη0 : 0 < η := lt_min (neg_pos.mpr (Real.log_neg (by linarith) (by linarith)))
    (Real.log_pos (by linarith))
  let M : ℝ := 2 * (y - 1)⁻¹ * perpNormSq k + 1
  let I₀ : ℝ := ∫ τ in (0 : ℝ)..R, g τ
  let B_R : ℝ := Real.exp (2 * (y - 1)⁻¹ * perpNormSq k) * (R ^ (1 + digamma) / (1 + digamma))
  have hpow_lim : Tendsto (fun s : ℝ => s ^ (-(1 + digamma))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop h1d
  obtain ⟨S₁, hS₁⟩ := eventually_atTop.mp <|
    (hdiff_s.abs.const_mul 2) (Iic_mem_nhds (by simpa using hη0))
  have hS_diff : ∀ᶠ s : ℝ in atTop,
      2 * |dispOmegaSymm (msScaleQ (y * s - s) k) - perpNormSq (msScaleQ (y * s - s) k)| * s ≤
        η := by
    filter_upwards [eventually_ge_atTop (max S₁ 1)] with s hs
    have h1 := hS₁ s ((le_max_left S₁ 1).trans hs)
    have hs0 : 0 ≤ s := by linarith [le_max_right S₁ 1]
    simpa [abs_mul, abs_of_nonneg hs0, mul_assoc] using h1
  have hS_M : ∀ᶠ s : ℝ in atTop, 2 * dispOmegaSymm (msScaleQ (y * s - s) k) * s ≤ M :=
    hdisp_s (Iic_mem_nhds (by dsimp only [M]; linarith))
  have hS_I₀ : ∀ᶠ s : ℝ in atTop,
      (Real.exp M * I₀) / (gInf * F₀) * s ^ (-(1 + digamma)) ≤ δ :=
    (hpow_lim.const_mul ((Real.exp M * I₀) / (gInf * F₀))) (Iic_mem_nhds (by simpa using hδ0))
  have hS_BR : ∀ᶠ s : ℝ in atTop, (B_R / F₀) * s ^ (-(1 + digamma)) ≤ δ :=
    (hpow_lim.const_mul (B_R / F₀)) (Iic_mem_nhds (by simpa using hδ0))
  obtain ⟨S, hS⟩ := eventually_atTop.mp
    ((eventually_ge_atTop R).and (hS_diff.and (hS_M.and (hS_I₀.and hS_BR))))
  refine ⟨S, fun s hs => ?_⟩
  obtain ⟨hsR, hsd, hsM, hsI₀, hsBR⟩ := hS s hs
  have hs0 : 0 < s := lt_of_lt_of_le hR0 hsR
  have hs_den : 0 < gInf * F₀ * s ^ (1 + digamma) :=
    mul_pos (mul_pos hgInf hF₀_pos) (Real.rpow_pos_of_pos hs0 _)
  have hkum : ∫ τ in (0 : ℝ)..s, Real.exp (2 * perpNormSq (msScaleQ (y * s - s) k) * τ) *
      τ ^ digamma = F₀ * s ^ (1 + digamma) := by
    rw [integral_exp_mul_rpow_eq_confluentHypergeometric _ h1d hs0,
      mul_assoc 2, hperp_eq s hs0, ← mul_assoc 2]
    dsimp only [F₀]; ring
  have hkum_int0s : IntervalIntegrable (fun τ : ℝ =>
      Real.exp (2 * perpNormSq (msScaleQ (y * s - s) k) * τ) * τ ^ digamma) volume 0 s :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < digamma)).continuousOn_mul
      (by fun_prop)
  have hkum_int0R : IntervalIntegrable (fun τ : ℝ =>
      Real.exp (2 * perpNormSq (msScaleQ (y * s - s) k) * τ) * τ ^ digamma) volume 0 R :=
    hkum_int0s.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨hR0.le, hsR⟩)))
  have hkum_intRs : IntervalIntegrable (fun τ : ℝ =>
      Real.exp (2 * perpNormSq (msScaleQ (y * s - s) k) * τ) * τ ^ digamma) volume R s :=
    hkum_int0s.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨hR0.le, hsR⟩)))
  have hth_int0s : IntervalIntegrable (fun τ : ℝ =>
      Real.exp (2 * dispOmegaSymm (msScaleQ (y * s - s) k) * τ) * g τ) volume 0 s :=
    ((by fun_prop : Continuous fun τ : ℝ =>
      Real.exp (2 * dispOmegaSymm (msScaleQ (y * s - s) k) * τ)).continuousOn.mul
      (hg_cont.mono Set.Icc_subset_Ici_self)).intervalIntegrable_of_Icc hs0.le
  have hth_int0R :=
    hth_int0s.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨hR0.le, hsR⟩)))
  have hth_intRs :=
    hth_int0s.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨hR0.le, hsR⟩)))
  have hexp_pt : ∀ τ ∈ Set.Icc 0 s,
      1 - δ ≤ Real.exp (2 * (dispOmegaSymm (msScaleQ (y * s - s) k) -
          perpNormSq (msScaleQ (y * s - s) k)) * τ) ∧
        Real.exp (2 * (dispOmegaSymm (msScaleQ (y * s - s) k) -
          perpNormSq (msScaleQ (y * s - s) k)) * τ) ≤ 1 + δ := fun τ hτ => by
    have habs : |2 * (dispOmegaSymm (msScaleQ (y * s - s) k) -
        perpNormSq (msScaleQ (y * s - s) k)) * τ| ≤ η := by
      rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg hτ.1]
      exact (mul_le_mul_of_nonneg_left hτ.2 (by positivity)).trans (by simpa [mul_assoc] using hsd)
    obtain ⟨hl, hu⟩ := abs_le.mp habs
    have h1 : 1 - δ ≤ Real.exp (-η) := by
      calc 1 - δ = Real.exp (Real.log (1 - δ)) := (Real.exp_log (by linarith)).symm
        _ ≤ Real.exp (-η) := Real.exp_le_exp.mpr (by
            have : η ≤ -Real.log (1 - δ) := min_le_left _ _
            linarith)
    have h2 : Real.exp η ≤ 1 + δ := by
      calc Real.exp η ≤ Real.exp (Real.log (1 + δ)) := Real.exp_le_exp.mpr (min_le_right _ _)
        _ = 1 + δ := Real.exp_log (by linarith)
    exact ⟨h1.trans (Real.exp_le_exp.mpr hl), (Real.exp_le_exp.mpr hu).trans h2⟩
  have hRs_bounds :
      (1 - δ) ^ 2 * gInf * ∫ τ in R..s,
          Real.exp (2 * perpNormSq (msScaleQ (y * s - s) k) * τ) * τ ^ digamma ≤
        ∫ τ in R..s, Real.exp (2 * dispOmegaSymm (msScaleQ (y * s - s) k) * τ) * g τ ∧
      ∫ τ in R..s, Real.exp (2 * dispOmegaSymm (msScaleQ (y * s - s) k) * τ) * g τ ≤
        (1 + δ) ^ 2 * gInf * ∫ τ in R..s,
          Real.exp (2 * perpNormSq (msScaleQ (y * s - s) k) * τ) * τ ^ digamma := by
    refine ⟨?_, ?_⟩
    · rw [← intervalIntegral.integral_const_mul ((1 - δ) ^ 2 * gInf)]
      refine intervalIntegral.integral_mono_on hsR (hkum_intRs.const_mul _) hth_intRs fun τ hτ => ?_
      have hτ0 : 0 < τ := lt_of_lt_of_le hR0 hτ.1
      have hfac : Real.exp (2 * dispOmegaSymm (msScaleQ (y * s - s) k) * τ) =
          Real.exp (2 * (dispOmegaSymm (msScaleQ (y * s - s) k) -
            perpNormSq (msScaleQ (y * s - s) k)) * τ) *
            Real.exp (2 * perpNormSq (msScaleQ (y * s - s) k) * τ) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hfac]
      have h1 := (hexp_pt τ ⟨hτ0.le, hτ.2⟩).1
      have h2 := (hg_sand τ hτ.1).1
      have h3 : (1 - δ) ^ 2 * gInf * τ ^ digamma ≤
          Real.exp (2 * (dispOmegaSymm (msScaleQ (y * s - s) k) -
            perpNormSq (msScaleQ (y * s - s) k)) * τ) * g τ := by
        calc (1 - δ) ^ 2 * gInf * τ ^ digamma
          _ = (1 - δ) * ((1 - δ) * gInf * τ ^ digamma) := by ring
          _ ≤ Real.exp (2 * (dispOmegaSymm (msScaleQ (y * s - s) k) -
                perpNormSq (msScaleQ (y * s - s) k)) * τ) * ((1 - δ) * gInf * τ ^ digamma) :=
              mul_le_mul_of_nonneg_right h1 (mul_nonneg (mul_nonneg (by linarith) hgInf.le)
                (Real.rpow_nonneg hτ0.le _))
          _ ≤ Real.exp (2 * (dispOmegaSymm (msScaleQ (y * s - s) k) -
                perpNormSq (msScaleQ (y * s - s) k)) * τ) * g τ :=
              mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      calc (1 - δ) ^ 2 * gInf *
            (Real.exp (2 * perpNormSq (msScaleQ (y * s - s) k) * τ) * τ ^ digamma)
        _ = Real.exp (2 * perpNormSq (msScaleQ (y * s - s) k) * τ) *
              ((1 - δ) ^ 2 * gInf * τ ^ digamma) := by ring
        _ ≤ Real.exp (2 * perpNormSq (msScaleQ (y * s - s) k) * τ) *
              (Real.exp (2 * (dispOmegaSymm (msScaleQ (y * s - s) k) -
                perpNormSq (msScaleQ (y * s - s) k)) * τ) * g τ) :=
            mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
        _ = Real.exp (2 * (dispOmegaSymm (msScaleQ (y * s - s) k) -
              perpNormSq (msScaleQ (y * s - s) k)) * τ) *
              Real.exp (2 * perpNormSq (msScaleQ (y * s - s) k) * τ) * g τ := by ring
    · rw [← intervalIntegral.integral_const_mul ((1 + δ) ^ 2 * gInf)]
      refine intervalIntegral.integral_mono_on hsR hth_intRs (hkum_intRs.const_mul _) fun τ hτ => ?_
      have hτ0 : 0 < τ := lt_of_lt_of_le hR0 hτ.1
      have hfac : Real.exp (2 * dispOmegaSymm (msScaleQ (y * s - s) k) * τ) =
          Real.exp (2 * (dispOmegaSymm (msScaleQ (y * s - s) k) -
            perpNormSq (msScaleQ (y * s - s) k)) * τ) *
            Real.exp (2 * perpNormSq (msScaleQ (y * s - s) k) * τ) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hfac]
      have h1 := (hexp_pt τ ⟨hτ0.le, hτ.2⟩).2
      have h2 := (hg_sand τ hτ.1).2
      have h3 : Real.exp (2 * (dispOmegaSymm (msScaleQ (y * s - s) k) -
            perpNormSq (msScaleQ (y * s - s) k)) * τ) * g τ ≤ (1 + δ) ^ 2 * gInf * τ ^ digamma := by
        calc Real.exp (2 * (dispOmegaSymm (msScaleQ (y * s - s) k) -
              perpNormSq (msScaleQ (y * s - s) k)) * τ) * g τ
          _ ≤ (1 + δ) * g τ := mul_le_mul_of_nonneg_right h1 (hg_pos τ hτ0.le).le
          _ ≤ (1 + δ) * ((1 + δ) * gInf * τ ^ digamma) :=
              mul_le_mul_of_nonneg_left h2 (by linarith)
          _ = (1 + δ) ^ 2 * gInf * τ ^ digamma := by ring
      calc Real.exp (2 * (dispOmegaSymm (msScaleQ (y * s - s) k) -
              perpNormSq (msScaleQ (y * s - s) k)) * τ) *
            Real.exp (2 * perpNormSq (msScaleQ (y * s - s) k) * τ) * g τ
        _ = Real.exp (2 * perpNormSq (msScaleQ (y * s - s) k) * τ) *
              (Real.exp (2 * (dispOmegaSymm (msScaleQ (y * s - s) k) -
                perpNormSq (msScaleQ (y * s - s) k)) * τ) * g τ) := by ring
        _ ≤ Real.exp (2 * perpNormSq (msScaleQ (y * s - s) k) * τ) *
              ((1 + δ) ^ 2 * gInf * τ ^ digamma) := mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
        _ = (1 + δ) ^ 2 * gInf *
              (Real.exp (2 * perpNormSq (msScaleQ (y * s - s) k) * τ) * τ ^ digamma) := by ring
  have h0R_upper : ∫ τ in (0 : ℝ)..R, Real.exp (2 * dispOmegaSymm (msScaleQ (y * s - s) k) * τ) *
      g τ ≤ Real.exp M * I₀ := by
    have hiR : IntervalIntegrable (fun τ : ℝ => Real.exp M * g τ) volume 0 R :=
      ((hg_cont.mono Set.Icc_subset_Ici_self).const_mul (Real.exp M)).intervalIntegrable_of_Icc
        hR0.le
    rw [show Real.exp M * I₀ = ∫ τ in (0 : ℝ)..R, Real.exp M * g τ from
      (intervalIntegral.integral_const_mul _ _).symm]
    exact intervalIntegral.integral_mono_on hR0.le hth_int0R hiR fun τ hτ =>
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left
        (hτ.2.trans hsR) (mul_nonneg two_pos.le (dispOmegaSymm_nonneg _))).trans hsM))
        (hg_pos τ hτ.1).le
  have h0R_lower : 0 ≤ ∫ τ in (0 : ℝ)..R,
      Real.exp (2 * dispOmegaSymm (msScaleQ (y * s - s) k) * τ) * g τ :=
    intervalIntegral.integral_nonneg hR0.le fun τ hτ =>
      mul_nonneg (Real.exp_pos _).le (hg_pos τ hτ.1).le
  have hkum0R_le : ∫ τ in (0 : ℝ)..R,
      Real.exp (2 * perpNormSq (msScaleQ (y * s - s) k) * τ) * τ ^ digamma ≤ B_R := by
    have hiR : IntervalIntegrable (fun τ : ℝ =>
        Real.exp (2 * (y - 1)⁻¹ * perpNormSq k) * τ ^ digamma) volume 0 R :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < digamma)).const_mul _
    have hmon := intervalIntegral.integral_mono_on hR0.le hkum_int0R hiR fun τ hτ => by
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg hτ.1 _)
      have h1 : 2 * perpNormSq (msScaleQ (y * s - s) k) * τ ≤
          2 * perpNormSq (msScaleQ (y * s - s) k) * s :=
        mul_le_mul_of_nonneg_left (hτ.2.trans hsR) (mul_nonneg two_pos.le (perpNormSq_nonneg _))
      rw [mul_assoc 2 (perpNormSq _) s, hperp_eq s hs0, ← mul_assoc 2] at h1
      exact h1
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith : -1 < digamma)),
      show digamma + 1 = 1 + digamma by ring, Real.zero_rpow h1d.ne', sub_zero] at hmon
    exact hmon
  have hkumRs_le : ∫ τ in R..s,
      Real.exp (2 * perpNormSq (msScaleQ (y * s - s) k) * τ) * τ ^ digamma ≤
      F₀ * s ^ (1 + digamma) := by
    have hsp := intervalIntegral.integral_add_adjacent_intervals hkum_int0R hkum_intRs
    have h0R_nn : 0 ≤ ∫ τ in (0 : ℝ)..R,
        Real.exp (2 * perpNormSq (msScaleQ (y * s - s) k) * τ) * τ ^ digamma :=
      intervalIntegral.integral_nonneg hR0.le fun τ hτ =>
        mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hτ.1 _)
    linarith [hsp, hkum]
  have hkumRs_ge : (1 - δ) * (F₀ * s ^ (1 + digamma)) ≤ ∫ τ in R..s,
      Real.exp (2 * perpNormSq (msScaleQ (y * s - s) k) * τ) * τ ^ digamma := by
    have hsp := intervalIntegral.integral_add_adjacent_intervals hkum_int0R hkum_intRs
    have hBR_eq : B_R = (B_R / F₀ * s ^ (-(1 + digamma))) * (F₀ * s ^ (1 + digamma)) := by
      rw [Real.rpow_neg hs0.le]
      field_simp [hF₀_pos.ne', (Real.rpow_pos_of_pos hs0 _).ne']
    have hBR_le : B_R ≤ δ * (F₀ * s ^ (1 + digamma)) := by
      calc B_R = (B_R / F₀ * s ^ (-(1 + digamma))) * (F₀ * s ^ (1 + digamma)) := hBR_eq
        _ ≤ δ * (F₀ * s ^ (1 + digamma)) :=
            mul_le_mul_of_nonneg_right hsBR (mul_pos hF₀_pos (Real.rpow_pos_of_pos hs0 _)).le
    linarith [hsp, hkum, hkum0R_le]
  have hth_split : ∫ τ in (0 : ℝ)..s,
      Real.exp (2 * dispOmegaSymm (msScaleQ (y * s - s) k) * τ) * g τ =
      (∫ τ in (0 : ℝ)..R, Real.exp (2 * dispOmegaSymm (msScaleQ (y * s - s) k) * τ) * g τ) +
        (∫ τ in R..s, Real.exp (2 * dispOmegaSymm (msScaleQ (y * s - s) k) * τ) * g τ) :=
    (intervalIntegral.integral_add_adjacent_intervals hth_int0R hth_intRs).symm
  have hden_eq : gInf * ((1 + digamma)⁻¹ * s ^ (1 + digamma) *
      SpecialFunctions.confluentHypergeometric (1 + digamma) (2 + digamma)
        (2 * (y - 1)⁻¹ * perpNormSq k)) = gInf * F₀ * s ^ (1 + digamma) := by
    dsimp only [F₀]; ring
  rw [Real.dist_eq, hden_eq, hth_split]
  have hI₀_eq : Real.exp M * I₀ =
      ((Real.exp M * I₀) / (gInf * F₀) * s ^ (-(1 + digamma))) *
        (gInf * F₀ * s ^ (1 + digamma)) := by
    rw [Real.rpow_neg hs0.le]
    field_simp [hgInf.ne', hF₀_pos.ne', (Real.rpow_pos_of_pos hs0 (1 + digamma)).ne']
  have hI₀_le : Real.exp M * I₀ ≤ δ * (gInf * F₀ * s ^ (1 + digamma)) := by
    calc Real.exp M * I₀ = ((Real.exp M * I₀) / (gInf * F₀) * s ^ (-(1 + digamma))) *
          (gInf * F₀ * s ^ (1 + digamma)) := hI₀_eq
      _ ≤ δ * (gInf * F₀ * s ^ (1 + digamma)) := mul_le_mul_of_nonneg_right hsI₀ hs_den.le
  have hup : (∫ τ in (0 : ℝ)..R, Real.exp (2 * dispOmegaSymm (msScaleQ (y * s - s) k) * τ) * g τ) +
      (∫ τ in R..s, Real.exp (2 * dispOmegaSymm (msScaleQ (y * s - s) k) * τ) * g τ) ≤
      (1 + ε / 2) * (gInf * F₀ * s ^ (1 + digamma)) := by
    have h1 : ∫ τ in R..s, Real.exp (2 * dispOmegaSymm (msScaleQ (y * s - s) k) * τ) * g τ ≤
        (1 + δ) ^ 2 * (gInf * F₀ * s ^ (1 + digamma)) :=
      hRs_bounds.2.trans (by
        calc (1 + δ) ^ 2 * gInf *
              ∫ τ in R..s, Real.exp (2 * perpNormSq (msScaleQ (y * s - s) k) * τ) * τ ^ digamma
          _ ≤ (1 + δ) ^ 2 * gInf * (F₀ * s ^ (1 + digamma)) :=
              mul_le_mul_of_nonneg_left hkumRs_le (mul_nonneg (sq_nonneg _) hgInf.le)
          _ = (1 + δ) ^ 2 * (gInf * F₀ * s ^ (1 + digamma)) := by ring)
    have hcoef : δ + (1 + δ) ^ 2 ≤ 1 + ε / 2 := by nlinarith [hδ0, hδ1, hδε]
    calc _ ≤ δ * (gInf * F₀ * s ^ (1 + digamma)) +
            (1 + δ) ^ 2 * (gInf * F₀ * s ^ (1 + digamma)) :=
          add_le_add (h0R_upper.trans hI₀_le) h1
      _ = (δ + (1 + δ) ^ 2) * (gInf * F₀ * s ^ (1 + digamma)) := by ring
      _ ≤ (1 + ε / 2) * (gInf * F₀ * s ^ (1 + digamma)) :=
          mul_le_mul_of_nonneg_right hcoef hs_den.le
  have hlo : (1 - 3 * ε / 4) * (gInf * F₀ * s ^ (1 + digamma)) ≤
      (∫ τ in (0 : ℝ)..R, Real.exp (2 * dispOmegaSymm (msScaleQ (y * s - s) k) * τ) * g τ) +
        (∫ τ in R..s, Real.exp (2 * dispOmegaSymm (msScaleQ (y * s - s) k) * τ) * g τ) := by
    have h1 : (1 - δ) ^ 3 * (gInf * F₀ * s ^ (1 + digamma)) ≤
        ∫ τ in R..s, Real.exp (2 * dispOmegaSymm (msScaleQ (y * s - s) k) * τ) * g τ := by
      calc (1 - δ) ^ 3 * (gInf * F₀ * s ^ (1 + digamma))
        _ = (1 - δ) ^ 2 * gInf * ((1 - δ) * (F₀ * s ^ (1 + digamma))) := by ring
        _ ≤ (1 - δ) ^ 2 * gInf *
              ∫ τ in R..s, Real.exp (2 * perpNormSq (msScaleQ (y * s - s) k) * τ) * τ ^ digamma :=
            mul_le_mul_of_nonneg_left hkumRs_ge (mul_nonneg (sq_nonneg _) hgInf.le)
        _ ≤ _ := hRs_bounds.1
    have hcoef : 1 - 3 * ε / 4 ≤ (1 - δ) ^ 3 := by
      have hpow : 1 - 3 * δ ≤ (1 - δ) ^ 3 := by nlinarith [sq_nonneg δ]
      linarith
    linarith [mul_le_mul_of_nonneg_right hcoef hs_den.le]
  have hdiv1 : ((∫ τ in (0 : ℝ)..R, Real.exp (2 * dispOmegaSymm (msScaleQ (y * s - s) k) * τ) *
      g τ) + (∫ τ in R..s, Real.exp (2 * dispOmegaSymm (msScaleQ (y * s - s) k) * τ) * g τ)) /
      (gInf * F₀ * s ^ (1 + digamma)) - 1 < ε := by
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hs_den]
    calc _ ≤ (1 + ε / 2) * (gInf * F₀ * s ^ (1 + digamma)) := hup
      _ < (ε + 1) * (gInf * F₀ * s ^ (1 + digamma)) :=
          mul_lt_mul_of_pos_right (by linarith) hs_den
  have hdiv2 : -ε < ((∫ τ in (0 : ℝ)..R, Real.exp (2 * dispOmegaSymm (msScaleQ (y * s - s) k) * τ) *
      g τ) + (∫ τ in R..s, Real.exp (2 * dispOmegaSymm (msScaleQ (y * s - s) k) * τ) * g τ)) /
      (gInf * F₀ * s ^ (1 + digamma)) - 1 := by
    rw [lt_sub_iff_add_lt, lt_div_iff₀ hs_den]
    calc (-ε + 1) * (gInf * F₀ * s ^ (1 + digamma))
      _ < (1 - 3 * ε / 4) * (gInf * F₀ * s ^ (1 + digamma)) :=
          mul_lt_mul_of_pos_right (by linarith) hs_den
      _ ≤ _ := hlo
  exact abs_lt.mpr ⟨hdiv2, hdiv1⟩

/-- Thermal-noise-relevant meta-Schrödinger two-time correlator scaling limit (`gl:C-therm`,
L597–608) for $-1 - \digamma < \alpha < 0$, $q_0 = \tau^{-1} k_0$, $q_\perp = \tau^{-1/2} k_\perp$
($\tau = y s - s$). -/
theorem tendsto_twoTimeCorr_thermRelevant_metaSchrodinger {d : ℕ} [NeZero d] {g : ℝ → ℝ}
    {α digamma gInf : ℝ} (v : ℝ) {Tc y : ℝ} (hTc : 0 < Tc) (hy : 1 < y) (hα1 : -1 < α)
    (hα0 : α < 0) (htherm : -1 - digamma < α) (hg_cont : ContinuousOn g (Set.Ici 0))
    (hg_pos : ∀ t : ℝ, 0 ≤ t → 0 < g t) (hgInf : 0 < gInf)
    (hg_lim : Tendsto (fun t : ℝ => t ^ (-digamma) * g t) atTop (𝓝 gInf)) {k : Fin d → ℝ}
    (hk0 : k 0 ≠ 0) :
    Tendsto (fun s : ℝ =>
      twoTimeCorr (preferredBias d v) Tc g (fun r => initCorrFourier1D α (r 0))
          (y * s) s (msScaleQ (y * s - s) k) /
        corrThermFourier v Tc digamma (y * s) s
          (msScaleQ (y * s - s) k 0) (perpNormSq (msScaleQ (y * s - s) k))) atTop (𝓝 1) := by
  have h1d : 0 < 1 + digamma := by linarith
  have h1da : 0 < 1 + digamma + α := by linarith
  have hτ : Tendsto (fun s : ℝ => y * s - s) atTop atTop :=
    (tendsto_id.const_mul_atTop (by linarith : 0 < y - 1)).congr fun s => by
      dsimp only [id]; ring
  have hdisp_τ := tendsto_dispOmegaSymm_mul_metaSchrodinger hτ k
  have hperp_τ : ∀ᶠ s : ℝ in atTop,
      perpNormSq (msScaleQ (y * s - s) k) * (y * s - s) = perpNormSq k :=
    (eventually_gt_atTop 0).mono fun s hs => by
      have hτ0 : 0 < y * s - s := by nlinarith
      rw [perpNormSq_def, perpNormSq_def, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [msScaleQ_apply]; split_ifs
      · simp
      · rw [mul_pow, ← Real.rpow_natCast ((y * s - s) ^ (-1 / 2 : ℝ)) 2, ← Real.rpow_mul hτ0.le,
          show (-1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
        field_simp [hτ0.ne']
  have hdisp : Tendsto (fun s : ℝ =>
      (dispOmegaSymm (msScaleQ (y * s - s) k) - perpNormSq (msScaleQ (y * s - s) k)) *
        (y * s + s)) atTop (𝓝 0) := by
    have hdiff :=
      (hdisp_τ.sub (tendsto_const_nhds.congr' (hperp_τ.mono fun _ h => h.symm))).mul_const
        ((y + 1) / (y - 1))
    rw [sub_self, zero_mul] at hdiff
    exact hdiff.congr' ((eventually_gt_atTop 0).mono fun s hs => by
      dsimp only
      rw [← sub_mul, mul_assoc,
        show (y * s - s) * ((y + 1) / (y - 1)) = y * s + s by
          field_simp [(by linarith : y - 1 ≠ 0)]])
  have hexp := tendsto_twoTimeCorr_exp_ratio v hy (k₀ := k 0)
    (Eventually.of_forall fun _ => by rw [msScaleQ_apply]; simp) hdisp
  have hsqrt := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_g_sqrt_prefactor hg_pos hgInf hg_lim hy)
  let F₀ : ℝ := (1 + digamma)⁻¹ *
    SpecialFunctions.confluentHypergeometric (1 + digamma) (2 + digamma)
      (2 * (y - 1)⁻¹ * perpNormSq k)
  have hF₀_pos : 0 < F₀ := mul_pos (inv_pos.mpr h1d)
    (confluentHypergeometric_pos_of_lt h1d (by linarith) _)
  have hkum_lim := tendsto_integral_exp_disp_div_kummer h1d hg_cont hg_pos hgInf hg_lim hy k
  have hq0_lim : Tendsto (fun s : ℝ => msScaleQ (y * s - s) k 0) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa [msScaleQ_apply] using (tendsto_inv_atTop_zero.comp hτ).mul_const (k 0)
    · filter_upwards [eventually_gt_atTop 0] with s hs
      rw [msScaleQ_apply]; simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, ↓reduceIte]
      exact mul_ne_zero (inv_ne_zero (by nlinarith)) hk0
  have hinit_ratio : Tendsto (fun s : ℝ =>
      initCorrFourier1D α (msScaleQ (y * s - s) k 0) /
        (2 * Tc * gInf * F₀ * s ^ (1 + digamma))) atTop (𝓝 0) := by
    let C₀ : ℝ := kummerInitCoeff α * ((y - 1)⁻¹ * |k 0|) ^ α / (2 * Tc * gInf * F₀)
    have h1 := ((tendsto_initCorrFourier1D_div_smallMom hα1).comp hq0_lim).mul_const C₀
    have h2 := h1.mul (tendsto_rpow_neg_atTop h1da)
    rw [one_mul, mul_zero] at h2
    refine h2.congr' ((eventually_gt_atTop 0).mono fun s hs => ?_)
    have hq0_val : |msScaleQ (y * s - s) k 0| = ((y - 1)⁻¹ * |k 0|) * s⁻¹ := by
      rw [msScaleQ_apply]
      simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, ↓reduceIte, abs_mul,
        show y * s - s = (y - 1) * s by ring, mul_inv,
        abs_of_pos (inv_pos.mpr (by linarith : 0 < y - 1)), abs_of_pos (inv_pos.mpr hs)]
      ring
    have hq0_rpow : |msScaleQ (y * s - s) k 0| ^ α = ((y - 1)⁻¹ * |k 0|) ^ α * s ^ (-α) := by
      rw [hq0_val, Real.mul_rpow (by positivity) (inv_pos.mpr hs).le, Real.inv_rpow hs.le,
        ← Real.rpow_neg hs.le]
    have hs_rpow : s ^ (-(1 + digamma + α)) = s ^ (-α) * (s ^ (1 + digamma))⁻¹ := by
      rw [← Real.rpow_neg hs.le, ← Real.rpow_add hs]; congr 1; ring
    have hc_ne : kummerInitCoeff α ≠ 0 := (kummerInitCoeff_pos hα1).ne'
    have hB_pos : 0 < (y - 1)⁻¹ * |k 0| := mul_pos (inv_pos.mpr (by linarith)) (abs_pos.mpr hk0)
    have hB_ne : ((y - 1)⁻¹ * |k 0|) ^ α ≠ 0 := (Real.rpow_pos_of_pos hB_pos _).ne'
    have hs_a_ne : s ^ (-α) ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
    have hs_d_ne : s ^ (1 + digamma) ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
    dsimp only [Function.comp_def]
    rw [initCorrSmallMom_def, hq0_rpow, hs_rpow]
    dsimp only [C₀]
    field_simp [hc_ne, hB_ne, hs_a_ne, hs_d_ne, hTc.ne', hgInf.ne', hF₀_pos.ne']
  have hbr : Tendsto (fun s : ℝ =>
      initCorrFourier1D α (msScaleQ (y * s - s) k 0) /
          (2 * Tc * gInf * F₀ * s ^ (1 + digamma)) +
        (∫ τ in (0 : ℝ)..s, Real.exp (2 * dispOmegaSymm (msScaleQ (y * s - s) k) * τ) * g τ) /
          (gInf * F₀ * s ^ (1 + digamma))) atTop (𝓝 1) := by
    have hkum_lim' : Tendsto (fun s : ℝ =>
        (∫ τ in (0 : ℝ)..s, Real.exp (2 * dispOmegaSymm (msScaleQ (y * s - s) k) * τ) * g τ) /
          (gInf * F₀ * s ^ (1 + digamma))) atTop (𝓝 1) :=
      hkum_lim.congr fun s => by dsimp only [F₀]; ring
    have hsum := hinit_ratio.add hkum_lim'
    simpa only [zero_add] using hsum
  have htot := (hexp.mul hsqrt).mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hbr)
  simp only [mul_one, Complex.ofReal_one] at htot
  refine htot.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  have hy0 : 0 < y := by linarith
  have hys : 0 < y * s := mul_pos hy0 hs
  have hτ0 : 0 < y * s - s := by nlinarith
  have hperp_eq : 2 * perpNormSq (msScaleQ (y * s - s) k) * s = 2 * (y - 1)⁻¹ * perpNormSq k := by
    have hp : perpNormSq (msScaleQ (y * s - s) k) * s = (y - 1)⁻¹ * perpNormSq k := by
      rw [perpNormSq_def, perpNormSq_def, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [msScaleQ_apply]; split_ifs
      · simp
      · rw [mul_pow, ← Real.rpow_natCast ((y * s - s) ^ (-1 / 2 : ℝ)) 2, ← Real.rpow_mul hτ0.le,
          show (-1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
        field_simp [hτ0.ne', (by linarith : y - 1 ≠ 0)]
    calc 2 * perpNormSq (msScaleQ (y * s - s) k) * s
      _ = 2 * (perpNormSq (msScaleQ (y * s - s) k) * s) := by ring
      _ = 2 * ((y - 1)⁻¹ * perpNormSq k) := by rw [hp]
      _ = 2 * (y - 1)⁻¹ * perpNormSq k := by ring
  have hpow_match : (y * s * s) ^ (-digamma / 2) * s ^ (1 + digamma) =
      s * (s / (y * s)) ^ (digamma / 2) := by
    have hsy : s / (y * s) = y⁻¹ := by field_simp [hs.ne']
    rw [hsy, Real.inv_rpow hy0.le, ← Real.rpow_neg hy0.le, mul_assoc y s s,
      Real.mul_rpow hy0.le (mul_pos hs hs).le,
      show s * s = s ^ (2 : ℝ) by rw [Real.rpow_two]; ring, ← Real.rpow_mul hs.le,
      show (2 : ℝ) * (-digamma / 2) = -digamma by ring, mul_assoc (y ^ (-digamma / 2)),
      ← Real.rpow_add hs, show -digamma + (1 + digamma) = (1 : ℝ) by ring,
      Real.rpow_one, neg_div, mul_comm s]
  have hsq_ne : Real.sqrt (g (y * s) * g s) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos (hg_pos _ hys.le) (hg_pos _ hs.le))).ne'
  have hpow_ne1 : (y * s * s) ^ (-digamma / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (mul_pos hys hs) _).ne'
  have hpow_ne2 : s ^ (1 + digamma) ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
  have hpow_ne3 : (s / (y * s)) ^ (digamma / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (div_pos hs hys) _).ne'
  have hch_ne : SpecialFunctions.confluentHypergeometric (1 + digamma) (2 + digamma)
      (2 * (y - 1)⁻¹ * perpNormSq k) ≠ 0 :=
    (confluentHypergeometric_pos_of_lt h1d (by linarith) _).ne'
  rw [twoTimeCorr_def, corrThermFourier_def, hperp_eq]
  have hreal : (gInf / (Real.sqrt (g (y * s) * g s) * (y * s * s) ^ (-digamma / 2))) *
      (initCorrFourier1D α (msScaleQ (y * s - s) k 0) / (2 * Tc * gInf * F₀ * s ^ (1 + digamma)) +
        (∫ τ in (0 : ℝ)..s, Real.exp (2 * dispOmegaSymm (msScaleQ (y * s - s) k) * τ) * g τ) /
          (gInf * F₀ * s ^ (1 + digamma))) =
      ((initCorrFourier1D α (msScaleQ (y * s - s) k 0) +
          2 * Tc * ∫ τ in (0 : ℝ)..s,
            Real.exp (2 * dispOmegaSymm (msScaleQ (y * s - s) k) * τ) * g τ) /
        Real.sqrt (g (y * s) * g s)) /
        (2 * Tc / (1 + digamma) * s * (s / (y * s)) ^ (digamma / 2) *
          SpecialFunctions.confluentHypergeometric (1 + digamma) (2 + digamma)
            (2 * (y - 1)⁻¹ * perpNormSq k)) := by
    have hmul_match : (y * s * s) ^ (-digamma / 2) * s ^ (1 + digamma) =
        s * (s / (y * s)) ^ (digamma / 2) := hpow_match
    dsimp only [F₀] at *
    rw [show (2 * Tc * gInf * ((1 + digamma)⁻¹ *
          SpecialFunctions.confluentHypergeometric (1 + digamma) (2 + digamma)
            (2 * (y - 1)⁻¹ * perpNormSq k)) * s ^ (1 + digamma)) =
        2 * Tc * gInf * (1 + digamma)⁻¹ *
          SpecialFunctions.confluentHypergeometric (1 + digamma) (2 + digamma)
            (2 * (y - 1)⁻¹ * perpNormSq k) * s ^ (1 + digamma) by ring]
    calc (gInf / (Real.sqrt (g (y * s) * g s) * (y * s * s) ^ (-digamma / 2))) *
          (initCorrFourier1D α (msScaleQ (y * s - s) k 0) /
              (2 * Tc * gInf * (1 + digamma)⁻¹ *
                SpecialFunctions.confluentHypergeometric (1 + digamma) (2 + digamma)
                  (2 * (y - 1)⁻¹ * perpNormSq k) * s ^ (1 + digamma)) +
            (∫ τ in (0 : ℝ)..s, Real.exp (2 * dispOmegaSymm (msScaleQ (y * s - s) k) * τ) * g τ) /
              (gInf * ((1 + digamma)⁻¹ *
                SpecialFunctions.confluentHypergeometric (1 + digamma) (2 + digamma)
                  (2 * (y - 1)⁻¹ * perpNormSq k)) * s ^ (1 + digamma)))
      _ = (initCorrFourier1D α (msScaleQ (y * s - s) k 0) +
              2 * Tc * ∫ τ in (0 : ℝ)..s,
                Real.exp (2 * dispOmegaSymm (msScaleQ (y * s - s) k) * τ) * g τ) /
            (Real.sqrt (g (y * s) * g s) * (2 * Tc * (1 + digamma)⁻¹ *
              SpecialFunctions.confluentHypergeometric (1 + digamma) (2 + digamma)
                (2 * (y - 1)⁻¹ * perpNormSq k) *
              ((y * s * s) ^ (-digamma / 2) * s ^ (1 + digamma)))) := by
          field_simp [hsq_ne, hpow_ne1, hpow_ne2, hTc.ne', hgInf.ne', h1d.ne', hch_ne]
      _ = (initCorrFourier1D α (msScaleQ (y * s - s) k 0) +
              2 * Tc * ∫ τ in (0 : ℝ)..s,
                Real.exp (2 * dispOmegaSymm (msScaleQ (y * s - s) k) * τ) * g τ) /
            (Real.sqrt (g (y * s) * g s) * (2 * Tc * (1 + digamma)⁻¹ *
              SpecialFunctions.confluentHypergeometric (1 + digamma) (2 + digamma)
                (2 * (y - 1)⁻¹ * perpNormSq k) *
              (s * (s / (y * s)) ^ (digamma / 2)))) := by rw [hmul_match]
      _ = ((initCorrFourier1D α (msScaleQ (y * s - s) k 0) +
              2 * Tc * ∫ τ in (0 : ℝ)..s,
                Real.exp (2 * dispOmegaSymm (msScaleQ (y * s - s) k) * τ) * g τ) /
            Real.sqrt (g (y * s) * g s)) /
            (2 * Tc / (1 + digamma) * s * (s / (y * s)) ^ (digamma / 2) *
              SpecialFunctions.confluentHypergeometric (1 + digamma) (2 + digamma)
                (2 * (y - 1)⁻¹ * perpNormSq k)) := by
          field_simp [hsq_ne, hTc.ne', h1d.ne', hs.ne', hpow_ne3, hch_ne]
  have hreal_c :
      (((gInf / (Real.sqrt (g (y * s) * g s) * (y * s * s) ^ (-digamma / 2)) : ℝ) : ℂ) *
        ((initCorrFourier1D α (msScaleQ (y * s - s) k 0) /
            (2 * Tc * gInf * F₀ * s ^ (1 + digamma)) +
          (∫ τ in (0 : ℝ)..s, Real.exp (2 * dispOmegaSymm (msScaleQ (y * s - s) k) * τ) * g τ) /
            (gInf * F₀ * s ^ (1 + digamma)) : ℝ) : ℂ)) =
      ((((initCorrFourier1D α (msScaleQ (y * s - s) k 0) +
          2 * Tc * ∫ τ in (0 : ℝ)..s,
            Real.exp (2 * dispOmegaSymm (msScaleQ (y * s - s) k) * τ) * g τ) /
        Real.sqrt (g (y * s) * g s)) /
        (2 * Tc / (1 + digamma) * s * (s / (y * s)) ^ (digamma / 2) *
          SpecialFunctions.confluentHypergeometric (1 + digamma) (2 + digamma)
            (2 * (y - 1)⁻¹ * perpNormSq k)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, hreal]
  dsimp only [Function.comp_def]
  rw [mul_assoc, hreal_c, Complex.ofReal_div, Complex.ofReal_div]
  have hden_real_ne : (((2 * Tc / (1 + digamma) * s * (s / (y * s)) ^ (digamma / 2) *
      SpecialFunctions.confluentHypergeometric (1 + digamma) (2 + digamma)
        (2 * (y - 1)⁻¹ * perpNormSq k) : ℝ) : ℂ)) ≠ 0 := by
    exact_mod_cast (mul_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero
      hTc.ne') h1d.ne') hs.ne') hpow_ne3) hch_ne)
  have hsq_c : ((Real.sqrt (g (y * s) * g s) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsq_ne
  field_simp [Complex.exp_ne_zero, hden_real_ne, hsq_c]

/-- Meta-conformal collapse of the Kummer factor
${}_1\mathrm{F}_1(1+\digamma; 2+\digamma; 2\vec{q}_\perp^2 s) \to 1$ as $\vec{q}_\perp^2 s \to 0$
(L520–521). -/
theorem tendsto_confluentHypergeometric_metaConformal {digamma : ℝ} (h1d : 0 < 1 + digamma)
    {ι : Type*} {l : Filter ι} {qPerpSq s : ι → ℝ}
    (hq : Tendsto (fun i => qPerpSq i * s i) l (𝓝 0)) :
    Tendsto (fun i => SpecialFunctions.confluentHypergeometric (1 + digamma) (2 + digamma)
      (2 * qPerpSq i * s i)) l (𝓝 1) := by
  have hc : Continuous (SpecialFunctions.confluentHypergeometric (1 + digamma) (2 + digamma) :
      ℝ → ℝ) := continuous_confluentHypergeometric fun kn h => by
    have : 0 ≤ (kn : ℝ) := Nat.cast_nonneg kn; linarith
  simpa [Function.comp_def, SpecialFunctions.confluentHypergeometric_zero, mul_assoc] using
    hc.continuousAt.tendsto.comp (hq.const_mul 2)

end CorrelatorScalingLimits

end Papers.arxiv_2305_18155

end
