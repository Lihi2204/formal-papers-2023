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

public import Papers.arxiv_2302_13772.WavePropagators1D

import TauCeti.Analysis.Distribution.TemperedDistribution.Lp

/-!
# Time-Derivatives of 1D Linear Wave Propagators

This module formalizes the first and second time-derivatives of the 1D linear wave propagators
`cosWaveOp` and `sincWaveOp` into `H^{s-1}_Γ(ℝ)` and `H^{s-2}_Γ(ℝ)` for Section 6 of Heiko
Gimperlein and Michael Oberguggenberger, *"Solutions to semilinear
wave equations of very low regularity"* (`arXiv:2302.13772`):

* `Papers.arxiv_2302_13772.hasDerivAt_cosWaveOp`:
  `d/dt (cosWaveOp s t u) = cosDerivWaveOp s t u` in `H^{s-1}_Γ(ℝ)`.
* `Papers.arxiv_2302_13772.hasDerivAt_sincWaveOp`:
  `d/dt (sincWaveOp s t v) = cosWaveOp (s - 1) t v` in `H^{s-1}_Γ(ℝ)`.
* `Papers.arxiv_2302_13772.hasDerivAt_cosDerivWaveOp`:
  `d/dt (cosDerivWaveOp s t u) = ∂_x² (cosWaveOp s t u)` in `H^{s-2}_Γ(ℝ)`.
* `Papers.arxiv_2302_13772.hasDerivAt_cosWaveOp_sub_one`:
  `d/dt (cosWaveOp (s - 1) t v) = ∂_x² (sincWaveOp s t v)` in `H^{s-2}_Γ(ℝ)`.
* `Papers.arxiv_2302_13772.continuous_cosDerivWaveOp`: strong continuity in `H^{s-1}_Γ(ℝ)`.

## Source correspondence

`main.tex`:
* Section 6 (`\label{sec:1DNLW}`, Theorem `\ref{thm:1DNLW}`, lines 531–585).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2302_13772

open Complex Filter FourierTransform MeasureTheory Metric Set TopologicalSpace Topology
open scoped BesselPotentialSpace BoundedContinuousFunction ContDiff Distributions ENNReal
  FourierTransform NNReal RealInnerProductSpace SchwartzMap

section WavePropagatorsDerivs1D

private theorem exists_slope_eq_deriv {f f' : ℝ → ℝ}
    (hf : ∀ x : ℝ, HasDerivAt f (f' x) x) (t₀ : ℝ) {h : ℝ} (hh : h ≠ 0) :
    ∃ c : ℝ, |c - t₀| ≤ |h| ∧ h⁻¹ * (f (t₀ + h) - f t₀) = f' c := by
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun x ↦ (hf x).continuousAt
  rcases lt_or_gt_of_ne hh with hneg | hpos
  · obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope f f' (by linarith : t₀ + h < t₀)
      hcont.continuousOn fun x _ ↦ hf x
    refine ⟨c, ?_, ?_⟩
    · rw [abs_of_neg hneg]
      exact abs_le.mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩
    · rw [hsl]
      have hden : t₀ - (t₀ + h) = -h := by ring
      rw [hden]
      field_simp
      ring
  · obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope f f' (by linarith : t₀ < t₀ + h)
      hcont.continuousOn fun x _ ↦ hf x
    refine ⟨c, ?_, ?_⟩
    · rw [abs_of_pos hpos]
      exact abs_le.mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩
    · rw [hsl]
      have hden : (t₀ + h) - t₀ = h := by ring
      rw [hden]
      field_simp

private theorem toTemperedDistribution_rsmul (r : ℝ)
    (w : Lp ℂ 2 (volume : Measure Space1D)) :
    MeasureTheory.Lp.toTemperedDistribution (r • w) =
      r • MeasureTheory.Lp.toTemperedDistribution w := by
  ext ψ
  have hc : r • w = (r : ℂ) • w := (Complex.coe_smul r w).symm
  have hcr : r • MeasureTheory.Lp.toTemperedDistribution w =
      (r : ℂ) • MeasureTheory.Lp.toTemperedDistribution w :=
    (Complex.coe_smul r (MeasureTheory.Lp.toTemperedDistribution w)).symm
  rw [hc, hcr, MeasureTheory.Lp.toTemperedDistribution_smul]

private theorem fourier_sub_distr (x y : 𝓢'(Space1D, ℂ)) :
    FourierTransform.fourier (x - y) =
      FourierTransform.fourier x - FourierTransform.fourier y :=
  (fourierEquiv ℂ (𝓢'(Space1D, ℂ))).map_sub x y

private theorem fourier_rsmul_distr (r : ℝ) (x : 𝓢'(Space1D, ℂ)) :
    FourierTransform.fourier (r • x) = r • FourierTransform.fourier x := by
  have hc1 : r • x = (r : ℂ) • x := (Complex.coe_smul r x).symm
  have hc2 : r • FourierTransform.fourier x = (r : ℂ) • FourierTransform.fourier x :=
    (Complex.coe_smul r (FourierTransform.fourier x)).symm
  rw [hc1, hc2]
  exact (fourierEquiv ℂ (𝓢'(Space1D, ℂ))).map_smul (r : ℂ) x

private theorem smulLeftCLM_rsmul_distr (g : Space1D → ℂ) (r : ℝ) (x : 𝓢'(Space1D, ℂ)) :
    TemperedDistribution.smulLeftCLM ℂ g (r • x) =
      r • TemperedDistribution.smulLeftCLM ℂ g x := by
  have hc1 : r • x = (r : ℂ) • x := (Complex.coe_smul r x).symm
  have hc2 : r • TemperedDistribution.smulLeftCLM ℂ g x =
      (r : ℂ) • TemperedDistribution.smulLeftCLM ℂ g x :=
    (Complex.coe_smul r (TemperedDistribution.smulLeftCLM ℂ g x)).symm
  rw [hc1, hc2]
  exact (TemperedDistribution.smulLeftCLM ℂ g).map_smul (r : ℂ) x

private theorem toTemperedDistribution_memLp_top_smul_apply
    {C : ℝ} (g : Space1D → ℂ) (hg_growth : g.HasTemperateGrowth) (hg_bound : ∀ ξ, ‖g ξ‖ ≤ C)
    (hm : MemLp g ⊤ volume) (w : Lp ℂ 2 volume) (φ : 𝓢(Space1D, ℂ)) :
    MeasureTheory.Lp.toTemperedDistribution (hm.toLp g • w) φ =
      ∫ ξ : Space1D, φ ξ * (g ξ * (w : Space1D → ℂ) ξ) := by
  rw [MeasureTheory.Lp.toTemperedDistribution_apply]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_memLp_top_smul hg_growth hg_bound hm w] with ξ hξ
  rw [hξ, smul_eq_mul]

private theorem integrable_schwartz_mul_temperate_lp
    {C : ℝ} (g : Space1D → ℂ) (hg_growth : g.HasTemperateGrowth) (hg_bound : ∀ ξ, ‖g ξ‖ ≤ C)
    (w : Lp ℂ 2 (volume : Measure Space1D)) (φ : 𝓢(Space1D, ℂ)) :
    Integrable (fun ξ : Space1D ↦ φ ξ * (g ξ * (w : Space1D → ℂ) ξ)) volume := by
  have hi0 : Integrable (fun ξ : Space1D ↦ φ ξ • (w : Space1D → ℂ) ξ) volume :=
    memLp_one_iff_integrable.mp ((φ.memLp 2).smul (Lp.memLp w))
  have hint : Integrable (fun ξ : Space1D ↦ C * ‖φ ξ • (w : Space1D → ℂ) ξ‖) volume :=
    hi0.norm.const_mul C
  refine hint.mono'
    ((φ.continuous.aestronglyMeasurable.mul
      ((aestronglyMeasurable_of_hasTemperateGrowth hg_growth).mul
        (Lp.memLp w).aestronglyMeasurable)))
    (.of_forall fun ξ ↦ ?_)
  rw [norm_mul, norm_mul, smul_eq_mul, norm_mul]
  have hnn : 0 ≤ ‖φ ξ‖ * ‖(w : Space1D → ℂ) ξ‖ := by positivity
  calc
    ‖φ ξ‖ * (‖g ξ‖ * ‖(w : Space1D → ℂ) ξ‖)
        = ‖g ξ‖ * (‖φ ξ‖ * ‖(w : Space1D → ℂ) ξ‖) := by ring
    _ ≤ C * (‖φ ξ‖ * ‖(w : Space1D → ℂ) ξ‖) := mul_le_mul_of_nonneg_right (hg_bound ξ) hnn

private theorem hasDerivAt_coneWeightedMultiplierOp
    {Γ : ProperCone ℝ Space1D} (s δ : ℝ)
    (g dg : ℝ → Space1D → ℂ)
    (hg_growth : ∀ t, (g t).HasTemperateGrowth)
    (hdg_growth : ∀ t, (dg t).HasTemperateGrowth)
    {C₀ C₁ C_rem : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC_rem : 0 ≤ C_rem)
    (hg_bound : ∀ t ξ, ‖g t ξ * (((japaneseBracket ξ ^ δ : ℝ) : ℂ))‖ ≤ C₀)
    (hdg_bound : ∀ t ξ, ‖dg t ξ * (((japaneseBracket ξ ^ δ : ℝ) : ℂ))‖ ≤ C₁)
    (u : ConeSobolevSpace Space1D Γ s) (t₀ : ℝ)
    (hq_bound : ∀ (h : ℝ), h ≠ 0 → |h| ≤ 1 → ∀ ξ : Space1D,
      ‖(((h⁻¹ : ℝ) : ℂ) * (g (t₀ + h) ξ - g t₀ ξ) - dg t₀ ξ) *
        (((japaneseBracket ξ ^ δ : ℝ) : ℂ))‖ ≤ C_rem)
    (hq_tendsto : ∀ ξ : Space1D,
      Tendsto (fun h : ℝ ↦
        (((h⁻¹ : ℝ) : ℂ) * (g (t₀ + h) ξ - g t₀ ξ) - dg t₀ ξ) *
          (((japaneseBracket ξ ^ δ : ℝ) : ℂ))) (𝓝[≠] 0) (𝓝 0)) :
    HasDerivAt
      (fun t : ℝ ↦
        coneWeightedMultiplierOp (Γ := Γ) s δ (g t) (hg_growth t) hC₀ (hg_bound t) u)
      (coneWeightedMultiplierOp (Γ := Γ) s δ (dg t₀) (hdg_growth t₀) hC₁ (hdg_bound t₀) u)
      t₀ := by
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero,
    Filter.tendsto_iff_seq_tendsto]
  intro hn hhn
  rw [tendsto_nhdsWithin_iff] at hhn
  let h' : ℕ → ℝ := fun n ↦ if hn n = 0 ∨ 1 < |hn n| then 1 else hn n
  have hh'_ne : ∀ n, h' n ≠ 0 := fun n ↦ by
    dsimp [h']
    split_ifs with hcond
    · exact one_ne_zero
    · push Not at hcond
      exact hcond.1
  have hh'_abs : ∀ n, |h' n| ≤ 1 := fun n ↦ by
    dsimp [h']
    split_ifs with hcond
    · norm_num
    · push Not at hcond
      exact hcond.2
  have hh'_ev : ∀ᶠ n in atTop, h' n = hn n := by
    have hlt1 : ∀ᶠ n in atTop, |hn n| ≤ 1 := by
      have hnorm : Tendsto (fun n ↦ ‖hn n‖) atTop (𝓝 0) := by
        simpa using tendsto_iff_norm_sub_tendsto_zero.mp hhn.1
      have hlt : ∀ᶠ n in atTop, ‖hn n‖ < 1 := (tendsto_order.mp hnorm).2 1 zero_lt_one
      filter_upwards [hlt] with n hn1
      simpa [Real.norm_eq_abs] using hn1.le
    filter_upwards [hhn.2, hlt1] with n hne hle
    dsimp [h']
    rw [ite_eq_right_iff]
    intro hbad
    rcases hbad with h0 | hgt
    · exact absurd h0 hne
    · exact absurd hle (not_le_of_gt hgt)
  have hbr : (fun ξ : Space1D ↦ (((japaneseBracket ξ ^ δ : ℝ) : ℂ))).HasTemperateGrowth := by
    have heq : (fun ξ : Space1D ↦ (((japaneseBracket ξ ^ δ : ℝ) : ℂ))) =
        fun ξ : Space1D ↦ (((1 + ‖ξ‖ ^ 2) ^ (δ / 2) : ℝ) : ℂ) := by
      ext ξ; rw [japaneseBracket_rpow_eq]
    rw [heq]; fun_prop
  let q : ℕ → Space1D → ℂ := fun n ξ ↦
    (((h' n)⁻¹ : ℝ) : ℂ) * (g (t₀ + h' n) ξ - g t₀ ξ) - dg t₀ ξ
  have hq_growth : ∀ n, (q n).HasTemperateGrowth := fun n ↦ by
    have hfun : q n =
        (fun _ : Space1D ↦ (((h' n)⁻¹ : ℝ) : ℂ)) * (g (t₀ + h' n) - g t₀) - dg t₀ := by
      ext ξ; simp [q]
    rw [hfun]
    exact ((Function.HasTemperateGrowth.const _).mul
      ((hg_growth (t₀ + h' n)).sub (hg_growth t₀))).sub (hdg_growth t₀)
  let q_eff : ℕ → Space1D → ℂ := fun n ξ ↦
    q n ξ * (((japaneseBracket ξ ^ δ : ℝ) : ℂ))
  have hten_h' :
      Tendsto (fun n ↦
        ‖(h' n)⁻¹ •
          (coneWeightedMultiplierOp (Γ := Γ) s δ (g (t₀ + h' n))
              (hg_growth (t₀ + h' n)) hC₀ (hg_bound (t₀ + h' n)) u -
            coneWeightedMultiplierOp (Γ := Γ) s δ (g t₀)
              (hg_growth t₀) hC₀ (hg_bound t₀) u) -
          coneWeightedMultiplierOp (Γ := Γ) s δ (dg t₀)
            (hdg_growth t₀) hC₁ (hdg_bound t₀) u‖) atTop (𝓝 0) := by
    have hten := tendsto_lp_smul_of_tendsto_pointwise q_eff (fun _ ↦ 0)
      (fun n ↦ (hq_growth n).mul hbr) (by fun_prop)
      (fun n ξ ↦ hq_bound (h' n) (hh'_ne n) (hh'_abs n) ξ)
      (fun ξ ↦ by simpa using hC_rem)
      (fun ξ ↦ by
        have hseq := (Filter.tendsto_iff_seq_tendsto.mp (hq_tendsto ξ)) h'
          (tendsto_nhdsWithin_iff.mpr ⟨hhn.1.congr' (hh'_ev.mono fun _ h ↦ h.symm),
            Filter.Eventually.of_forall hh'_ne⟩)
        exact hseq)
      (fourierWeightLp u.1)
    rw [tendsto_iff_norm_sub_tendsto_zero] at hten
    refine hten.congr fun n ↦ ?_
    have h0_lp :
        (memLp_top_of_bound (μ := volume)
          (aestronglyMeasurable_of_hasTemperateGrowth (by fun_prop :
            (fun _ : Space1D ↦ (0 : ℂ)).HasTemperateGrowth))
          C_rem (.of_forall fun _ ↦ by simpa using hC_rem)).toLp (fun _ ↦ 0) •
          fourierWeightLp u.1 = 0 := by
      apply LinearMap.ker_eq_bot.mp MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot
      change MeasureTheory.Lp.toTemperedDistribution _ = MeasureTheory.Lp.toTemperedDistribution 0
      ext φ
      rw [MeasureTheory.Lp.toTemperedDistribution_zero, zero_apply,
        toTemperedDistribution_memLp_top_smul_apply (fun _ : Space1D ↦ (0 : ℂ))
          (by fun_prop) (fun _ ↦ by simpa using hC_rem)]
      simp
    rw [h0_lp, sub_zero]
    let dOp : ConeSobolevSpace Space1D Γ (s + δ) := (h' n)⁻¹ •
      (coneWeightedMultiplierOp (Γ := Γ) s δ (g (t₀ + h' n))
          (hg_growth (t₀ + h' n)) hC₀ (hg_bound (t₀ + h' n)) u -
        coneWeightedMultiplierOp (Γ := Γ) s δ (g t₀)
          (hg_growth t₀) hC₀ (hg_bound t₀) u) -
      coneWeightedMultiplierOp (Γ := Γ) s δ (dg t₀)
        (hdg_growth t₀) hC₁ (hdg_bound t₀) u
    have hdOp_norm : ‖dOp‖ = ‖fourierWeightLp dOp.1‖ := (norm_fourierWeightLp_eq dOp.1).symm
    change ‖_‖ = ‖dOp‖
    rw [hdOp_norm]
    refine congrArg norm ?_
    apply LinearMap.ker_eq_bot.mp MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot
    have h1 := fourierWeightLp_coneWeightedMultiplierOp s δ (g (t₀ + h' n))
      (hg_growth (t₀ + h' n)) hC₀ (hg_bound (t₀ + h' n)) u
    have h2 := fourierWeightLp_coneWeightedMultiplierOp s δ (g t₀)
      (hg_growth t₀) hC₀ (hg_bound t₀) u
    have h3 := fourierWeightLp_coneWeightedMultiplierOp s δ (dg t₀)
      (hdg_growth t₀) hC₁ (hdg_bound t₀) u
    have hfw_dOp :
        fourierWeightLp dOp.1 =
          (h' n)⁻¹ •
            (fourierWeightLp
              (coneWeightedMultiplierOp (Γ := Γ) s δ (g (t₀ + h' n))
                (hg_growth (t₀ + h' n)) hC₀ (hg_bound (t₀ + h' n)) u).1 -
             fourierWeightLp
              (coneWeightedMultiplierOp (Γ := Γ) s δ (g t₀)
                (hg_growth t₀) hC₀ (hg_bound t₀) u).1) -
          fourierWeightLp
            (coneWeightedMultiplierOp (Γ := Γ) s δ (dg t₀)
              (hdg_growth t₀) hC₁ (hdg_bound t₀) u).1 := by
      apply LinearMap.ker_eq_bot.mp MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot
      change MeasureTheory.Lp.toTemperedDistribution _ = MeasureTheory.Lp.toTemperedDistribution _
      rw [MeasureTheory.Lp.toTemperedDistribution_sub, toTemperedDistribution_rsmul,
        MeasureTheory.Lp.toTemperedDistribution_sub,
        fourierWeightLp_toTemperedDistribution, fourierWeightLp_toTemperedDistribution,
        fourierWeightLp_toTemperedDistribution, fourierWeightLp_toTemperedDistribution]
      let a₁ := coneWeightedMultiplierOp (Γ := Γ) s δ (g (t₀ + h' n))
        (hg_growth (t₀ + h' n)) hC₀ (hg_bound (t₀ + h' n)) u
      let a₂ := coneWeightedMultiplierOp (Γ := Γ) s δ (g t₀)
        (hg_growth t₀) hC₀ (hg_bound t₀) u
      let a₃ := coneWeightedMultiplierOp (Γ := Γ) s δ (dg t₀)
        (hdg_growth t₀) hC₁ (hdg_bound t₀) u
      have hdOp_eq : (dOp.1 : H^{s + δ}(Space1D)) = (h' n)⁻¹ • (a₁.1 - a₂.1) - a₃.1 := rfl
      have hfd : ((dOp.1 : H^{s + δ}(Space1D)) : 𝓢'(Space1D, ℂ)) =
          (h' n)⁻¹ • ((a₁.1 : 𝓢'(Space1D, ℂ)) - (a₂.1 : 𝓢'(Space1D, ℂ))) -
            (a₃.1 : 𝓢'(Space1D, ℂ)) := by
        rw [hdOp_eq, BesselPotentialSpace.toDistr_sub, BesselPotentialSpace.toDistr_smul,
          BesselPotentialSpace.toDistr_sub]
      have hfour : FourierTransform.fourier ((dOp.1 : H^{s + δ}(Space1D)) : 𝓢'(Space1D, ℂ)) =
          (h' n)⁻¹ • (FourierTransform.fourier (a₁.1 : 𝓢'(Space1D, ℂ)) -
            FourierTransform.fourier (a₂.1 : 𝓢'(Space1D, ℂ))) -
            FourierTransform.fourier (a₃.1 : 𝓢'(Space1D, ℂ)) := by
        rw [hfd, fourier_sub_distr, fourier_rsmul_distr, fourier_sub_distr]
      change TemperedDistribution.smulLeftCLM ℂ _
          (FourierTransform.fourier ((dOp.1 : H^{s + δ}(Space1D)) : 𝓢'(Space1D, ℂ))) = _
      rw [hfour, map_sub, smulLeftCLM_rsmul_distr, map_sub]
    change MeasureTheory.Lp.toTemperedDistribution _ = MeasureTheory.Lp.toTemperedDistribution _
    rw [hfw_dOp, h1, h2, h3]
    ext φ
    rw [MeasureTheory.Lp.toTemperedDistribution_sub, toTemperedDistribution_rsmul,
      MeasureTheory.Lp.toTemperedDistribution_sub,
      sub_apply, smul_apply, sub_apply,
      toTemperedDistribution_memLp_top_smul_apply (q_eff n) ((hq_growth n).mul hbr)
        (fun ξ ↦ hq_bound (h' n) (hh'_ne n) (hh'_abs n) ξ),
      toTemperedDistribution_memLp_top_smul_apply
        (fun ξ ↦ g (t₀ + h' n) ξ * (((japaneseBracket ξ ^ δ : ℝ) : ℂ)))
        ((hg_growth (t₀ + h' n)).mul hbr) (hg_bound (t₀ + h' n)),
      toTemperedDistribution_memLp_top_smul_apply
        (fun ξ ↦ g t₀ ξ * (((japaneseBracket ξ ^ δ : ℝ) : ℂ)))
        ((hg_growth t₀).mul hbr) (hg_bound t₀),
      toTemperedDistribution_memLp_top_smul_apply
        (fun ξ ↦ dg t₀ ξ * (((japaneseBracket ξ ^ δ : ℝ) : ℂ)))
        ((hdg_growth t₀).mul hbr) (hdg_bound t₀)]
    have hi1 := integrable_schwartz_mul_temperate_lp
      (fun ξ ↦ g (t₀ + h' n) ξ * (((japaneseBracket ξ ^ δ : ℝ) : ℂ)))
      ((hg_growth (t₀ + h' n)).mul hbr) (hg_bound (t₀ + h' n)) (fourierWeightLp u.1) φ
    have hi2 := integrable_schwartz_mul_temperate_lp
      (fun ξ ↦ g t₀ ξ * (((japaneseBracket ξ ^ δ : ℝ) : ℂ)))
      ((hg_growth t₀).mul hbr) (hg_bound t₀) (fourierWeightLp u.1) φ
    have hi3 := integrable_schwartz_mul_temperate_lp
      (fun ξ ↦ dg t₀ ξ * (((japaneseBracket ξ ^ δ : ℝ) : ℂ)))
      ((hdg_growth t₀).mul hbr) (hdg_bound t₀) (fourierWeightLp u.1) φ
    have hi12 : Integrable (fun a : Space1D ↦ (h' n)⁻¹ •
        (φ a * (g (t₀ + h' n) a * (((japaneseBracket a ^ δ : ℝ) : ℂ)) *
            (fourierWeightLp u.1 : Space1D → ℂ) a) -
          φ a * (g t₀ a * (((japaneseBracket a ^ δ : ℝ) : ℂ)) *
            (fourierWeightLp u.1 : Space1D → ℂ) a))) volume :=
      (hi1.sub hi2).smul (h' n)⁻¹
    rw [← integral_sub hi1 hi2, ← integral_smul, ← integral_sub hi12 hi3]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp [q_eff, q]
    ring
  exact hten_h'.congr' (hh'_ev.mono fun n hn_eq ↦ by simp only [Function.comp_apply, hn_eq])

private lemma tendsto_of_abs_sub_le_seq {t₀ : ℝ} {hn h' : ℕ → ℝ} {c : ℕ → ℝ}
    (hhn : Tendsto hn atTop (𝓝 0)) (hh'_ev : ∀ᶠ n in atTop, h' n = hn n)
    (hc_abs : ∀ n, |c n - t₀| ≤ |h' n|) :
    Tendsto c atTop (𝓝 t₀) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hh'_lim : Tendsto (fun n ↦ |h' n|) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n ↦ ‖hn n - 0‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hhn
    refine (h0.congr' (hh'_ev.mono fun n h ↦ ?_)).congr fun n ↦ Real.norm_eq_abs _
    simp [h]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh'_lim
    (fun _ ↦ norm_nonneg _) (fun n ↦ by simpa [Real.norm_eq_abs] using hc_abs n)

/-- Time-differentiability of `t ↦ cosWaveOp s t u` into `H^{s-1}_Γ(ℝ)` with derivative
`cosDerivWaveOp s t₀ u`. -/
theorem hasDerivAt_cosWaveOp {Γ : ProperCone ℝ Space1D} (s : ℝ)
    (u : ConeSobolevSpace Space1D Γ s) (t₀ : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ coneSobolevEmbed (by linarith : s - 1 ≤ s) (cosWaveOp s t u))
      (cosDerivWaveOp s t₀ u) t₀ := by
  have hcos_b : ∀ t ξ, ‖cosMultiplier t ξ * (((japaneseBracket ξ ^ (-1 : ℝ) : ℝ) : ℂ))‖ ≤ 1 := by
    intro t ξ
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (japaneseBracket_pos _).le _),
      Real.rpow_neg_one]
    have hinv : (japaneseBracket ξ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_japaneseBracket ξ)
    calc
      ‖cosMultiplier t ξ‖ * (japaneseBracket ξ)⁻¹ ≤ 1 * 1 :=
        mul_le_mul (norm_cosMultiplier_le_one t ξ) hinv (inv_nonneg.mpr (japaneseBracket_pos _).le)
          zero_le_one
      _ = 1 := one_mul 1
  have hmvt : ∀ (h : ℝ) (hh : h ≠ 0) (ξ : Space1D),
      ∃ c : ℝ, |c - t₀| ≤ |h| ∧
        ‖(((h⁻¹ : ℝ) : ℂ) * (cosMultiplier (t₀ + h) ξ - cosMultiplier t₀ ξ) -
            cosDerivMultiplier t₀ ξ) *
          (((japaneseBracket ξ ^ (-1 : ℝ) : ℝ) : ℂ))‖ ≤
        2 * Real.pi * |Real.sin (2 * Real.pi * c * ξ 0) - Real.sin (2 * Real.pi * t₀ * ξ 0)| := by
    intro h hh ξ
    have hderiv : ∀ τ : ℝ,
        HasDerivAt (fun τ : ℝ ↦ Real.cos (2 * Real.pi * τ * ξ 0))
          (-2 * Real.pi * ξ 0 * Real.sin (2 * Real.pi * τ * ξ 0)) τ := fun τ ↦ by
      have ha : HasDerivAt (fun τ : ℝ ↦ 2 * Real.pi * τ * ξ 0) (2 * Real.pi * ξ 0) τ := by
        simpa using ((hasDerivAt_id τ).const_mul (2 * Real.pi)).mul_const (ξ 0)
      refine (ha.cos).congr_deriv ?_
      ring
    obtain ⟨c, hc, hsl⟩ := exists_slope_eq_deriv hderiv t₀ hh
    refine ⟨c, hc, ?_⟩
    rw [cosMultiplier_def, cosMultiplier_def, cosDerivMultiplier_def]
    have hcast :
        (((h⁻¹ : ℝ) : ℂ) *
            (((Real.cos (2 * Real.pi * (t₀ + h) * ξ 0) : ℝ) : ℂ) -
              ((Real.cos (2 * Real.pi * t₀ * ξ 0) : ℝ) : ℂ)) -
          ((-2 * Real.pi * ξ 0 * Real.sin (2 * Real.pi * t₀ * ξ 0) : ℝ) : ℂ)) =
        (((h⁻¹ * (Real.cos (2 * Real.pi * (t₀ + h) * ξ 0) - Real.cos (2 * Real.pi * t₀ * ξ 0)) -
          (-2 * Real.pi * ξ 0 * Real.sin (2 * Real.pi * t₀ * ξ 0)) : ℝ) : ℂ)) := by
      push_cast; ring
    rw [hcast, hsl, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg (Real.rpow_nonneg (japaneseBracket_pos _).le _), Real.rpow_neg_one]
    have hdiff_eq :
        -2 * Real.pi * ξ 0 * Real.sin (2 * Real.pi * c * ξ 0) -
          -2 * Real.pi * ξ 0 * Real.sin (2 * Real.pi * t₀ * ξ 0) =
        (-2 * Real.pi * ξ 0) *
          (Real.sin (2 * Real.pi * c * ξ 0) - Real.sin (2 * Real.pi * t₀ * ξ 0)) := by ring
    rw [hdiff_eq, abs_mul, abs_mul, abs_mul, abs_neg, abs_two, abs_of_pos Real.pi_pos]
    have hξ_le : |ξ 0| * (japaneseBracket ξ)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (japaneseBracket_pos _)]
      have hnorm : |ξ 0| = ‖ξ‖ := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
      rw [hnorm]; exact norm_le_japaneseBracket ξ
    calc
      2 * Real.pi * |ξ 0| *
          |Real.sin (2 * Real.pi * c * ξ 0) - Real.sin (2 * Real.pi * t₀ * ξ 0)| *
          (japaneseBracket ξ)⁻¹
          = (2 * Real.pi *
              |Real.sin (2 * Real.pi * c * ξ 0) - Real.sin (2 * Real.pi * t₀ * ξ 0)|) *
              (|ξ 0| * (japaneseBracket ξ)⁻¹) := by ring
      _ ≤ (2 * Real.pi *
              |Real.sin (2 * Real.pi * c * ξ 0) - Real.sin (2 * Real.pi * t₀ * ξ 0)|) * 1 :=
            mul_le_mul_of_nonneg_left hξ_le (by positivity)
      _ = 2 * Real.pi *
            |Real.sin (2 * Real.pi * c * ξ 0) - Real.sin (2 * Real.pi * t₀ * ξ 0)| := mul_one _
  have hraw := hasDerivAt_coneWeightedMultiplierOp (Γ := Γ) s (-1)
    cosMultiplier cosDerivMultiplier hasTemperateGrowth_cosMultiplier
    hasTemperateGrowth_cosDerivMultiplier zero_le_one (by positivity)
    (by positivity : (0 : ℝ) ≤ 4 * Real.pi)
    hcos_b cosDerivMultiplier_bracket_bound u t₀
    (fun h hh _ ξ ↦ by
      obtain ⟨c, _, hb⟩ := hmvt h hh ξ
      refine hb.trans ?_
      have h1 := Real.abs_sin_le_one (2 * Real.pi * c * ξ 0)
      have h2 := Real.abs_sin_le_one (2 * Real.pi * t₀ * ξ 0)
      have hsin2 : |Real.sin (2 * Real.pi * c * ξ 0) - Real.sin (2 * Real.pi * t₀ * ξ 0)| ≤ 2 :=
        (abs_sub _ _).trans (by linarith)
      calc
        2 * Real.pi * |Real.sin (2 * Real.pi * c * ξ 0) - Real.sin (2 * Real.pi * t₀ * ξ 0)|
            ≤ 2 * Real.pi * 2 := mul_le_mul_of_nonneg_left hsin2 (by positivity)
        _ = 4 * Real.pi := by ring)
    (fun ξ ↦ by
      rw [tendsto_iff_norm_sub_tendsto_zero, Filter.tendsto_iff_seq_tendsto]
      intro hn hhn
      rw [tendsto_nhdsWithin_iff] at hhn
      let h' : ℕ → ℝ := fun n ↦ if hn n = 0 then 1 else hn n
      have hh'_ne : ∀ n, h' n ≠ 0 := fun n ↦ by
        dsimp [h']
        split_ifs with h0
        · exact one_ne_zero
        · exact h0
      have hh'_ev : ∀ᶠ n in atTop, h' n = hn n := by
        filter_upwards [hhn.2] with n hne
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hne
        dsimp [h']; exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hne
      choose c hc_abs hc_b using fun n ↦ hmvt (h' n) (hh'_ne n) ξ
      have hc_lim : Tendsto c atTop (𝓝 t₀) :=
        tendsto_of_abs_sub_le_seq hhn.1 hh'_ev hc_abs
      have hsin_lim : Tendsto (fun n ↦ 2 * Real.pi *
          |Real.sin (2 * Real.pi * c n * ξ 0) - Real.sin (2 * Real.pi * t₀ * ξ 0)|)
          atTop (𝓝 0) := by
        have hc_cont : Continuous (fun t : ℝ ↦ 2 * Real.pi *
            |Real.sin (2 * Real.pi * t * ξ 0) - Real.sin (2 * Real.pi * t₀ * ξ 0)|) := by
          fun_prop
        simpa [Function.comp_def] using (hc_cont.tendsto t₀).comp hc_lim
      have hten_h' := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsin_lim
        (fun _ ↦ norm_nonneg _) (fun n ↦ by
          have hb := hc_b n
          rw [← Real.norm_eq_abs] at hb ⊢
          exact hb)
      have hten_seq : Tendsto (fun n ↦
          ‖((((h' n)⁻¹ : ℝ) : ℂ) * (cosMultiplier (t₀ + h' n) ξ - cosMultiplier t₀ ξ) -
              cosDerivMultiplier t₀ ξ) *
            (((japaneseBracket ξ ^ (-1 : ℝ) : ℝ) : ℂ)) - 0‖) atTop (𝓝 0) := by
        simpa [sub_zero] using hten_h'
      exact hten_seq.congr' (hh'_ev.mono fun n h ↦ by simp only [Function.comp_apply, h]))
  let embL : ConeSobolevSpace Space1D Γ (s + (-1)) →L[ℂ] ConeSobolevSpace Space1D Γ (s - 1) :=
    coneSobolevEmbed (by linarith : s - 1 ≤ s + (-1))
  let f1 : ℝ → ConeSobolevSpace Space1D Γ (s + (-1)) := fun t ↦
    coneWeightedMultiplierOp (Γ := Γ) s (-1) (cosMultiplier t)
      (hasTemperateGrowth_cosMultiplier t) zero_le_one (hcos_b t) u
  have hcomp : HasDerivAt (fun t : ℝ ↦ embL (f1 t))
      (embL (coneWeightedMultiplierOp (Γ := Γ) s (-1) (cosDerivMultiplier t₀)
        (hasTemperateGrowth_cosDerivMultiplier t₀) (by positivity)
        (cosDerivMultiplier_bracket_bound t₀) u)) t₀ := by
    have hclm := (embL.restrictScalars ℝ).hasFDerivAt (x := f1 t₀)
    have hcomp0 := HasFDerivAt.comp_hasDerivAt (x := t₀) hclm hraw
    simpa [Function.comp_def] using hcomp0
  have hfun_eq : (fun t : ℝ ↦ embL (f1 t)) =
      fun t : ℝ ↦ coneSobolevEmbed (by linarith : s - 1 ≤ s) (cosWaveOp s t u) := by
    ext t
    dsimp [f1, embL]
    rw [coneSobolevEmbed_toDistr, coneWeightedMultiplierOp_toDistr,
      coneSobolevEmbed_toDistr, cosWaveOp_toDistr]
  have hval_eq : embL (coneWeightedMultiplierOp (Γ := Γ) s (-1) (cosDerivMultiplier t₀)
      (hasTemperateGrowth_cosDerivMultiplier t₀) (by positivity)
      (cosDerivMultiplier_bracket_bound t₀) u) = cosDerivWaveOp s t₀ u := by
    apply Subtype.ext; ext
    dsimp [embL]
    rw [coneSobolevEmbed_toDistr, coneWeightedMultiplierOp_toDistr, cosDerivWaveOp_toDistr]
  rw [hfun_eq, hval_eq] at hcomp
  exact hcomp

/-- Time-differentiability of `t ↦ sincWaveOp s t v` into `H^{s-1}_Γ(ℝ)` with derivative
`cosWaveOp (s - 1) t₀ v`. -/
theorem hasDerivAt_sincWaveOp {Γ : ProperCone ℝ Space1D} (s : ℝ)
    (v : ConeSobolevSpace Space1D Γ (s - 1)) (t₀ : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ coneSobolevEmbed (by linarith : s - 1 ≤ s) (sincWaveOp s t v))
      (cosWaveOp (s - 1) t₀ v) t₀ := by
  let g_loc : ℝ → Space1D → ℂ := fun t ↦ if |t - t₀| ≤ 1 then sincMultiplier t else 0
  have hg_growth : ∀ t, (g_loc t).HasTemperateGrowth := fun t ↦ by
    dsimp [g_loc]
    split_ifs
    · exact hasTemperateGrowth_sincMultiplier t
    · exact Function.HasTemperateGrowth.zero
  have hg_bound : ∀ t ξ,
      ‖g_loc t ξ * (((japaneseBracket ξ ^ (0 : ℝ) : ℝ) : ℂ))‖ ≤ |t₀| + 1 := by
    intro t ξ
    simp only [Real.rpow_zero, Complex.ofReal_one, mul_one]
    dsimp [g_loc]
    split_ifs with ht
    · rw [sincMultiplier_def, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have hs1 : |t| * |Real.sinc (2 * Real.pi * t * ξ 0)| ≤ |t| :=
        mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sinc_le_one _)
      have ht_le : |t| ≤ |t₀| + 1 := by
        have := abs_sub_abs_le_abs_sub t t₀
        linarith
      exact hs1.trans ht_le
    · change ‖(0 : ℂ)‖ ≤ |t₀| + 1
      rw [norm_zero]
      positivity
  have hmvt : ∀ (h : ℝ) (hh : h ≠ 0) (hh1 : |h| ≤ 1) (ξ : Space1D),
      ∃ c : ℝ, |c - t₀| ≤ |h| ∧
        ‖(((h⁻¹ : ℝ) : ℂ) * (g_loc (t₀ + h) ξ - g_loc t₀ ξ) - cosMultiplier t₀ ξ) *
          (((japaneseBracket ξ ^ (0 : ℝ) : ℝ) : ℂ))‖ ≤
        |Real.cos (2 * Real.pi * c * ξ 0) - Real.cos (2 * Real.pi * t₀ * ξ 0)| := by
    intro h hh hh1 ξ
    have hderiv : ∀ τ : ℝ,
        HasDerivAt (fun τ : ℝ ↦ τ * Real.sinc (2 * Real.pi * τ * ξ 0))
          (Real.cos (2 * Real.pi * τ * ξ 0)) τ := fun τ ↦ by
      by_cases hξ0 : ξ 0 = 0
      · simp only [hξ0, mul_zero, Real.sinc_zero, mul_one, Real.cos_zero]
        exact hasDerivAt_id τ
      · have hfn : (fun τ : ℝ ↦ τ * Real.sinc (2 * Real.pi * τ * ξ 0)) =
            fun τ : ℝ ↦ Real.sin (2 * Real.pi * τ * ξ 0) / (2 * Real.pi * ξ 0) := by
          ext τ
          by_cases hτ0 : τ = 0
          · simp [hτ0]
          · have hne : 2 * Real.pi * τ * ξ 0 ≠ 0 := mul_ne_zero
              (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hτ0) hξ0
            rw [Real.sinc_of_ne_zero hne]
            field_simp
        rw [hfn]
        have ha : HasDerivAt (fun τ : ℝ ↦ 2 * Real.pi * τ * ξ 0) (2 * Real.pi * ξ 0) τ := by
          simpa using ((hasDerivAt_id τ).const_mul (2 * Real.pi)).mul_const (ξ 0)
        refine ((ha.sin).div_const (2 * Real.pi * ξ 0)).congr_deriv ?_
        have hne2 : 2 * Real.pi * ξ 0 ≠ 0 :=
          mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hξ0
        field_simp
    obtain ⟨c, hc, hsl⟩ := exists_slope_eq_deriv hderiv t₀ hh
    refine ⟨c, hc, ?_⟩
    have hg1 : g_loc (t₀ + h) ξ = sincMultiplier (t₀ + h) ξ := by
      simp [g_loc, hh1]
    have hg0 : g_loc t₀ ξ = sincMultiplier t₀ ξ := by
      simp [g_loc]
    rw [hg1, hg0, sincMultiplier_def, sincMultiplier_def, cosMultiplier_def]
    have hcast :
        (((h⁻¹ : ℝ) : ℂ) *
            ((((t₀ + h) * Real.sinc (2 * Real.pi * (t₀ + h) * ξ 0) : ℝ) : ℂ) -
              ((t₀ * Real.sinc (2 * Real.pi * t₀ * ξ 0) : ℝ) : ℂ)) -
          ((Real.cos (2 * Real.pi * t₀ * ξ 0) : ℝ) : ℂ)) =
        (((h⁻¹ * ((t₀ + h) * Real.sinc (2 * Real.pi * (t₀ + h) * ξ 0) -
          t₀ * Real.sinc (2 * Real.pi * t₀ * ξ 0)) -
          Real.cos (2 * Real.pi * t₀ * ξ 0) : ℝ) : ℂ)) := by
      push_cast; ring
    rw [hcast, hsl, Real.rpow_zero, Complex.ofReal_one, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
  have hraw := hasDerivAt_coneWeightedMultiplierOp (Γ := Γ) (s - 1) 0
    g_loc cosMultiplier hg_growth hasTemperateGrowth_cosMultiplier
    (by positivity) zero_le_one (by norm_num : (0 : ℝ) ≤ 2)
    hg_bound cosMultiplier_bracket_bound v t₀
    (fun h hh hh1 ξ ↦ by
      obtain ⟨c, _, hb⟩ := hmvt h hh hh1 ξ
      refine hb.trans ?_
      have h1 := Real.abs_cos_le_one (2 * Real.pi * c * ξ 0)
      have h2 := Real.abs_cos_le_one (2 * Real.pi * t₀ * ξ 0)
      exact (abs_sub _ _).trans (by linarith))
    (fun ξ ↦ by
      rw [tendsto_iff_norm_sub_tendsto_zero, Filter.tendsto_iff_seq_tendsto]
      intro hn hhn
      rw [tendsto_nhdsWithin_iff] at hhn
      let h' : ℕ → ℝ := fun n ↦ if hn n = 0 ∨ 1 < |hn n| then 1 else hn n
      have hh'_ne : ∀ n, h' n ≠ 0 := fun n ↦ by
        dsimp [h']
        split_ifs with h0
        · exact one_ne_zero
        · push Not at h0
          exact h0.1
      have hh'_abs : ∀ n, |h' n| ≤ 1 := fun n ↦ by
        dsimp [h']
        split_ifs with h0
        · norm_num
        · push Not at h0
          exact h0.2
      have hh'_ev : ∀ᶠ n in atTop, h' n = hn n := by
        have hlt1 : ∀ᶠ n in atTop, |hn n| ≤ 1 := by
          have hnorm : Tendsto (fun n ↦ ‖hn n - 0‖) atTop (𝓝 0) :=
            tendsto_iff_norm_sub_tendsto_zero.mp hhn.1
          have hlt : ∀ᶠ n in atTop, ‖hn n - 0‖ < 1 := (tendsto_order.mp hnorm).2 1 zero_lt_one
          filter_upwards [hlt] with n hn1
          simpa [Real.norm_eq_abs] using hn1.le
        filter_upwards [hhn.2, hlt1] with n hne hle
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hne
        dsimp [h']; rw [ite_eq_right_iff]; intro hbad
        rcases hbad with h0 | hgt
        · exact absurd h0 hne
        · linarith
      choose c hc_abs hc_b using fun n ↦ hmvt (h' n) (hh'_ne n) (hh'_abs n) ξ
      have hc_lim : Tendsto c atTop (𝓝 t₀) :=
        tendsto_of_abs_sub_le_seq hhn.1 hh'_ev hc_abs
      have hcos_lim : Tendsto (fun n ↦
          |Real.cos (2 * Real.pi * c n * ξ 0) - Real.cos (2 * Real.pi * t₀ * ξ 0)|)
          atTop (𝓝 0) := by
        have hc_cont : Continuous (fun t : ℝ ↦
            |Real.cos (2 * Real.pi * t * ξ 0) - Real.cos (2 * Real.pi * t₀ * ξ 0)|) := by
          fun_prop
        simpa [Function.comp_def] using (hc_cont.tendsto t₀).comp hc_lim
      have hten_h' := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcos_lim
        (fun _ ↦ norm_nonneg _) (fun n ↦ by simpa using hc_b n)
      have hten_seq : Tendsto (fun n ↦
          ‖((((h' n)⁻¹ : ℝ) : ℂ) * (g_loc (t₀ + h' n) ξ - g_loc t₀ ξ) - cosMultiplier t₀ ξ) *
            (((japaneseBracket ξ ^ (0 : ℝ) : ℝ) : ℂ)) - 0‖) atTop (𝓝 0) := by
        simpa [Real.norm_eq_abs] using hten_h'
      exact hten_seq.congr' (hh'_ev.mono fun n h ↦ by simp only [Function.comp_apply, h]))
  let embL : ConeSobolevSpace Space1D Γ ((s - 1) + 0) →L[ℂ] ConeSobolevSpace Space1D Γ (s - 1) :=
    coneSobolevEmbed (by linarith : s - 1 ≤ (s - 1) + 0)
  let f1 : ℝ → ConeSobolevSpace Space1D Γ ((s - 1) + 0) := fun t ↦
    coneWeightedMultiplierOp (Γ := Γ) (s - 1) 0 (g_loc t) (hg_growth t) (by positivity)
      (hg_bound t) v
  have hcomp : HasDerivAt (fun t : ℝ ↦ embL (f1 t))
      (embL (coneWeightedMultiplierOp (Γ := Γ) (s - 1) 0 (cosMultiplier t₀)
        (hasTemperateGrowth_cosMultiplier t₀) zero_le_one
        (cosMultiplier_bracket_bound t₀) v)) t₀ := by
    have hclm := (embL.restrictScalars ℝ).hasFDerivAt (x := f1 t₀)
    have hcomp0 := HasFDerivAt.comp_hasDerivAt (x := t₀) hclm hraw
    simpa [Function.comp_def] using hcomp0
  have hval_eq : embL (coneWeightedMultiplierOp (Γ := Γ) (s - 1) 0 (cosMultiplier t₀)
      (hasTemperateGrowth_cosMultiplier t₀) zero_le_one
      (cosMultiplier_bracket_bound t₀) v) = cosWaveOp (s - 1) t₀ v := by
    apply Subtype.ext; ext
    dsimp [embL]
    rw [coneSobolevEmbed_toDistr, coneWeightedMultiplierOp_toDistr, cosWaveOp_toDistr]
  have hfun_eq : (fun t : ℝ ↦ embL (f1 t)) =ᶠ[𝓝 t₀]
      fun t : ℝ ↦ coneSobolevEmbed (by linarith : s - 1 ≤ s) (sincWaveOp s t v) := by
    filter_upwards [Metric.ball_mem_nhds t₀ zero_lt_one] with t ht
    rw [Metric.mem_ball, Real.dist_eq] at ht
    apply Subtype.ext; ext
    dsimp [f1, embL]
    rw [coneSobolevEmbed_toDistr, coneWeightedMultiplierOp_toDistr,
      coneSobolevEmbed_toDistr, sincWaveOp_toDistr]
    congr 1; ext ξ; simp [g_loc, ht.le]
  rw [hval_eq] at hcomp
  exact hcomp.congr_of_eventuallyEq hfun_eq.symm

/-- Identity `cosDerivWaveOp (s - 1) t v = spatialLaplacianConeOp s (sincWaveOp s t v)` in
`H^{s-2}_Γ(ℝ)`, reflecting `-2π ξ₀ sin(2π t ξ₀) = -(2π ξ₀)² · t sinc(2π t ξ₀)`. -/
theorem cosDerivWaveOp_eq_spatialLaplacian_sincWaveOp {Γ : ProperCone ℝ Space1D} (s : ℝ) (t : ℝ)
    (v : ConeSobolevSpace Space1D Γ (s - 1)) :
    coneSobolevEmbed (by linarith : s - 2 ≤ (s - 1) - 1) (cosDerivWaveOp (s - 1) t v) =
      spatialLaplacianConeOp s (sincWaveOp s t v) := by
  apply Subtype.ext; ext
  rw [coneSobolevEmbed_toDistr, cosDerivWaveOp_toDistr, spatialLaplacianConeOp_toDistr,
    sincWaveOp_toDistr,
    TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
      (hasTemperateGrowth_sincMultiplier t) hasTemperateGrowth_laplacianMultiplier1D]
  refine congrFun (congrArg DFunLike.coe
    (congrArg (fun m : Space1D → ℂ ↦
      TemperedDistribution.fourierMultiplierCLM ℂ m (v.1 : 𝓢'(Space1D, ℂ))) ?_)) _
  ext ξ
  simp only [Pi.mul_apply, cosDerivMultiplier_def, laplacianMultiplier1D_def, sincMultiplier_def]
  have hsinc : (2 * Real.pi * t * ξ 0) * Real.sinc (2 * Real.pi * t * ξ 0) =
      Real.sin (2 * Real.pi * t * ξ 0) := by
    by_cases h0 : 2 * Real.pi * t * ξ 0 = 0
    · simp [h0]
    · rw [Real.sinc_of_ne_zero h0, mul_div_cancel₀ _ h0]
  have hreal : -2 * Real.pi * ξ 0 * Real.sin (2 * Real.pi * t * ξ 0) =
      t * Real.sinc (2 * Real.pi * t * ξ 0) * -((2 * Real.pi * ξ 0) ^ 2) := by
    calc
      -2 * Real.pi * ξ 0 * Real.sin (2 * Real.pi * t * ξ 0)
          = -2 * Real.pi * ξ 0 * ((2 * Real.pi * t * ξ 0) * Real.sinc (2 * Real.pi * t * ξ 0)) := by
            rw [hsinc]
      _ = t * Real.sinc (2 * Real.pi * t * ξ 0) * -((2 * Real.pi * ξ 0) ^ 2) := by ring
  exact_mod_cast hreal

/-- Second time-derivative of `t ↦ cosWaveOp s t u` in `H^{s-2}_Γ(ℝ)`:
`d/dt cosDerivWaveOp s t u = ∂_x² (cosWaveOp s t u)`. -/
theorem hasDerivAt_cosDerivWaveOp {Γ : ProperCone ℝ Space1D} (s : ℝ)
    (u : ConeSobolevSpace Space1D Γ s) (t₀ : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ coneSobolevEmbed (by linarith : s - 2 ≤ s - 1) (cosDerivWaveOp s t u))
      (spatialLaplacianConeOp s (cosWaveOp s t₀ u)) t₀ := by
  let dg : ℝ → Space1D → ℂ := fun t ↦ laplacianMultiplier1D * cosMultiplier t
  have hdg_growth : ∀ t, (dg t).HasTemperateGrowth := fun t ↦
    hasTemperateGrowth_laplacianMultiplier1D.mul (hasTemperateGrowth_cosMultiplier t)
  have hdg_bound : ∀ t ξ,
      ‖dg t ξ * (((japaneseBracket ξ ^ (-2 : ℝ) : ℝ) : ℂ))‖ ≤ (2 * Real.pi) ^ 2 := by
    intro t ξ
    dsimp [dg]
    have hassoc : laplacianMultiplier1D ξ * cosMultiplier t ξ *
        (((japaneseBracket ξ ^ (-2 : ℝ) : ℝ) : ℂ)) =
        (laplacianMultiplier1D ξ * (((japaneseBracket ξ ^ (-2 : ℝ) : ℝ) : ℂ))) *
          cosMultiplier t ξ := by ring
    rw [hassoc, norm_mul]
    calc
      ‖laplacianMultiplier1D ξ * (((japaneseBracket ξ ^ (-2 : ℝ) : ℝ) : ℂ))‖ *
          ‖cosMultiplier t ξ‖
          ≤ (2 * Real.pi) ^ 2 * 1 :=
            mul_le_mul (laplacianMultiplier1D_bracket_bound ξ) (norm_cosMultiplier_le_one t ξ)
              (norm_nonneg _) (by positivity)
      _ = (2 * Real.pi) ^ 2 := mul_one _
  have hcosD_b : ∀ t ξ,
      ‖cosDerivMultiplier t ξ * (((japaneseBracket ξ ^ (-2 : ℝ) : ℝ) : ℂ))‖ ≤ 2 * Real.pi := by
    intro t ξ
    have heq : (((japaneseBracket ξ ^ (-2 : ℝ) : ℝ) : ℂ)) =
        (((japaneseBracket ξ ^ (-1 : ℝ) : ℝ) : ℂ)) *
          (((japaneseBracket ξ ^ (-1 : ℝ) : ℝ) : ℂ)) := by
      rw [← Complex.ofReal_mul]
      refine congrArg Complex.ofReal ?_
      rw [← Real.rpow_add (japaneseBracket_pos _)]
      norm_num
    rw [heq, ← mul_assoc, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (japaneseBracket_pos _).le _)]
    have hinv : japaneseBracket ξ ^ (-1 : ℝ) ≤ 1 := by
      rw [Real.rpow_neg_one]
      exact inv_le_one_of_one_le₀ (one_le_japaneseBracket ξ)
    calc
      ‖cosDerivMultiplier t ξ * (((japaneseBracket ξ ^ (-1 : ℝ) : ℝ) : ℂ))‖ *
          japaneseBracket ξ ^ (-1 : ℝ)
          ≤ (2 * Real.pi) * 1 :=
            mul_le_mul (cosDerivMultiplier_bracket_bound t ξ) hinv
              (Real.rpow_nonneg (japaneseBracket_pos _).le _) (by positivity)
      _ = 2 * Real.pi := mul_one _
  have hmvt : ∀ (h : ℝ) (hh : h ≠ 0) (ξ : Space1D),
      ∃ c : ℝ, |c - t₀| ≤ |h| ∧
        ‖(((h⁻¹ : ℝ) : ℂ) * (cosDerivMultiplier (t₀ + h) ξ - cosDerivMultiplier t₀ ξ) -
            dg t₀ ξ) *
          (((japaneseBracket ξ ^ (-2 : ℝ) : ℝ) : ℂ))‖ ≤
        (2 * Real.pi) ^ 2 *
          |Real.cos (2 * Real.pi * c * ξ 0) - Real.cos (2 * Real.pi * t₀ * ξ 0)| := by
    intro h hh ξ
    have hderiv : ∀ τ : ℝ,
        HasDerivAt (fun τ : ℝ ↦ -2 * Real.pi * ξ 0 * Real.sin (2 * Real.pi * τ * ξ 0))
          (-((2 * Real.pi * ξ 0) ^ 2) * Real.cos (2 * Real.pi * τ * ξ 0)) τ := fun τ ↦ by
      have ha : HasDerivAt (fun τ : ℝ ↦ 2 * Real.pi * τ * ξ 0) (2 * Real.pi * ξ 0) τ := by
        simpa using ((hasDerivAt_id τ).const_mul (2 * Real.pi)).mul_const (ξ 0)
      refine ((ha.sin).const_mul (-2 * Real.pi * ξ 0)).congr_deriv ?_
      ring
    obtain ⟨c, hc, hsl⟩ := exists_slope_eq_deriv hderiv t₀ hh
    refine ⟨c, hc, ?_⟩
    dsimp [dg]
    rw [cosDerivMultiplier_def, cosDerivMultiplier_def,
      laplacianMultiplier1D_def, cosMultiplier_def]
    have hcast :
        (((h⁻¹ : ℝ) : ℂ) *
            (((-2 * Real.pi * ξ 0 * Real.sin (2 * Real.pi * (t₀ + h) * ξ 0) : ℝ) : ℂ) -
              ((-2 * Real.pi * ξ 0 * Real.sin (2 * Real.pi * t₀ * ξ 0) : ℝ) : ℂ)) -
          ((-((2 * Real.pi * ξ 0) ^ 2) : ℝ) : ℂ) *
            ((Real.cos (2 * Real.pi * t₀ * ξ 0) : ℝ) : ℂ)) =
        (((h⁻¹ * (-2 * Real.pi * ξ 0 * Real.sin (2 * Real.pi * (t₀ + h) * ξ 0) -
            -2 * Real.pi * ξ 0 * Real.sin (2 * Real.pi * t₀ * ξ 0)) -
          (-((2 * Real.pi * ξ 0) ^ 2) * Real.cos (2 * Real.pi * t₀ * ξ 0)) : ℝ) : ℂ)) := by
      push_cast; ring
    rw [hcast, hsl, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg (Real.rpow_nonneg (japaneseBracket_pos _).le _)]
    have hrpow2 : japaneseBracket ξ ^ (-2 : ℝ) = (japaneseBracket ξ ^ (2 : ℕ))⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (japaneseBracket_pos _).le,
        Real.rpow_natCast]
    rw [hrpow2]
    have hξ_le : |ξ 0| ^ 2 * (japaneseBracket ξ ^ (2 : ℕ))⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (pow_pos (japaneseBracket_pos ξ) 2)]
      have hnorm : |ξ 0| = ‖ξ‖ := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
      rw [hnorm]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_japaneseBracket ξ) 2
    have h_abs :
        |-(2 * Real.pi * ξ 0) ^ 2 * Real.cos (2 * Real.pi * c * ξ 0) -
            -(2 * Real.pi * ξ 0) ^ 2 * Real.cos (2 * Real.pi * t₀ * ξ 0)| =
          (2 * Real.pi * |ξ 0|) ^ 2 *
            |Real.cos (2 * Real.pi * c * ξ 0) - Real.cos (2 * Real.pi * t₀ * ξ 0)| :=
      calc
        |-(2 * Real.pi * ξ 0) ^ 2 * Real.cos (2 * Real.pi * c * ξ 0) -
            -(2 * Real.pi * ξ 0) ^ 2 * Real.cos (2 * Real.pi * t₀ * ξ 0)|
            = |(-(2 * Real.pi * ξ 0) ^ 2) *
                (Real.cos (2 * Real.pi * c * ξ 0) - Real.cos (2 * Real.pi * t₀ * ξ 0))| :=
              congrArg abs (by ring)
        _ = (2 * Real.pi * |ξ 0|) ^ 2 *
              |Real.cos (2 * Real.pi * c * ξ 0) - Real.cos (2 * Real.pi * t₀ * ξ 0)| := by
              rw [abs_mul, abs_neg, abs_pow, abs_mul, abs_mul, abs_two, abs_of_pos Real.pi_pos]
    rw [h_abs]
    calc
      (2 * Real.pi * |ξ 0|) ^ 2 *
          |Real.cos (2 * Real.pi * c * ξ 0) - Real.cos (2 * Real.pi * t₀ * ξ 0)| *
          (japaneseBracket ξ ^ (2 : ℕ))⁻¹
          = ((2 * Real.pi) ^ 2 *
              |Real.cos (2 * Real.pi * c * ξ 0) - Real.cos (2 * Real.pi * t₀ * ξ 0)|) *
              (|ξ 0| ^ 2 * (japaneseBracket ξ ^ (2 : ℕ))⁻¹) := by ring
      _ ≤ ((2 * Real.pi) ^ 2 *
              |Real.cos (2 * Real.pi * c * ξ 0) - Real.cos (2 * Real.pi * t₀ * ξ 0)|) * 1 :=
            mul_le_mul_of_nonneg_left hξ_le (by positivity)
      _ = (2 * Real.pi) ^ 2 *
            |Real.cos (2 * Real.pi * c * ξ 0) - Real.cos (2 * Real.pi * t₀ * ξ 0)| := mul_one _
  have hraw := hasDerivAt_coneWeightedMultiplierOp (Γ := Γ) s (-2)
    cosDerivMultiplier dg hasTemperateGrowth_cosDerivMultiplier hdg_growth
    (by positivity) (by positivity) (by positivity : (0 : ℝ) ≤ (2 * Real.pi) ^ 2 * 2)
    hcosD_b hdg_bound u t₀
    (fun h hh _ ξ ↦ by
      obtain ⟨c, _, hb⟩ := hmvt h hh ξ
      refine hb.trans ?_
      have h1 := Real.abs_cos_le_one (2 * Real.pi * c * ξ 0)
      have h2 := Real.abs_cos_le_one (2 * Real.pi * t₀ * ξ 0)
      have hcos2 : |Real.cos (2 * Real.pi * c * ξ 0) - Real.cos (2 * Real.pi * t₀ * ξ 0)| ≤ 2 :=
        (abs_sub _ _).trans (by linarith)
      exact mul_le_mul_of_nonneg_left hcos2 (by positivity))
    (fun ξ ↦ by
      rw [tendsto_iff_norm_sub_tendsto_zero, Filter.tendsto_iff_seq_tendsto]
      intro hn hhn
      rw [tendsto_nhdsWithin_iff] at hhn
      let h' : ℕ → ℝ := fun n ↦ if hn n = 0 then 1 else hn n
      have hh'_ne : ∀ n, h' n ≠ 0 := fun n ↦ by
        dsimp [h']
        split_ifs with h0
        · exact one_ne_zero
        · exact h0
      have hh'_ev : ∀ᶠ n in atTop, h' n = hn n := by
        filter_upwards [hhn.2] with n hne
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hne
        dsimp [h']; exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hne
      choose c hc_abs hc_b using fun n ↦ hmvt (h' n) (hh'_ne n) ξ
      have hc_lim : Tendsto c atTop (𝓝 t₀) :=
        tendsto_of_abs_sub_le_seq hhn.1 hh'_ev hc_abs
      have hcos_lim : Tendsto (fun n ↦ (2 * Real.pi) ^ 2 *
          |Real.cos (2 * Real.pi * c n * ξ 0) - Real.cos (2 * Real.pi * t₀ * ξ 0)|)
          atTop (𝓝 0) := by
        have hc_cont : Continuous (fun t : ℝ ↦ (2 * Real.pi) ^ 2 *
            |Real.cos (2 * Real.pi * t * ξ 0) - Real.cos (2 * Real.pi * t₀ * ξ 0)|) := by
          fun_prop
        simpa [Function.comp_def] using (hc_cont.tendsto t₀).comp hc_lim
      have hten_h' := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcos_lim
        (fun _ ↦ norm_nonneg _) (fun n ↦ by
          have hb := hc_b n
          rw [← Real.norm_eq_abs] at hb ⊢
          exact hb)
      have hten_seq : Tendsto (fun n ↦
          ‖((((h' n)⁻¹ : ℝ) : ℂ) * (cosDerivMultiplier (t₀ + h' n) ξ - cosDerivMultiplier t₀ ξ) -
              dg t₀ ξ) *
            (((japaneseBracket ξ ^ (-2 : ℝ) : ℝ) : ℂ)) - 0‖) atTop (𝓝 0) := by
        simpa [sub_zero] using hten_h'
      exact hten_seq.congr' (hh'_ev.mono fun n h ↦ by simp only [Function.comp_apply, h]))
  let embL : ConeSobolevSpace Space1D Γ (s + (-2)) →L[ℂ] ConeSobolevSpace Space1D Γ (s - 2) :=
    coneSobolevEmbed (by linarith : s - 2 ≤ s + (-2))
  let f1 : ℝ → ConeSobolevSpace Space1D Γ (s + (-2)) := fun t ↦
    coneWeightedMultiplierOp (Γ := Γ) s (-2) (cosDerivMultiplier t)
      (hasTemperateGrowth_cosDerivMultiplier t) (by positivity) (hcosD_b t) u
  have hcomp : HasDerivAt (fun t : ℝ ↦ embL (f1 t))
      (embL (coneWeightedMultiplierOp (Γ := Γ) s (-2) (dg t₀) (hdg_growth t₀)
        (by positivity) (hdg_bound t₀) u)) t₀ := by
    have hclm := (embL.restrictScalars ℝ).hasFDerivAt (x := f1 t₀)
    have hcomp0 := HasFDerivAt.comp_hasDerivAt (x := t₀) hclm hraw
    simpa [Function.comp_def] using hcomp0
  have hfun_eq : (fun t : ℝ ↦ embL (f1 t)) =
      fun t : ℝ ↦ coneSobolevEmbed (by linarith : s - 2 ≤ s - 1) (cosDerivWaveOp s t u) := by
    ext t
    dsimp [f1, embL]
    rw [coneSobolevEmbed_toDistr, coneWeightedMultiplierOp_toDistr,
      coneSobolevEmbed_toDistr, cosDerivWaveOp_toDistr]
  have hval_eq : embL (coneWeightedMultiplierOp (Γ := Γ) s (-2) (dg t₀)
      (hdg_growth t₀) (by positivity) (hdg_bound t₀) u) =
      spatialLaplacianConeOp s (cosWaveOp s t₀ u) := by
    apply Subtype.ext; ext
    dsimp [embL, dg]
    rw [coneSobolevEmbed_toDistr, coneWeightedMultiplierOp_toDistr,
      spatialLaplacianConeOp_toDistr, cosWaveOp_toDistr,
      TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
        (hasTemperateGrowth_cosMultiplier t₀) hasTemperateGrowth_laplacianMultiplier1D]
    refine congrFun (congrArg DFunLike.coe
      (congrArg (fun m : Space1D → ℂ ↦
        TemperedDistribution.fourierMultiplierCLM ℂ m (u.1 : 𝓢'(Space1D, ℂ))) ?_)) _
    ext ξ; simp only [Pi.mul_apply]; ring
  rw [hfun_eq, hval_eq] at hcomp
  exact hcomp

/-- Second time-derivative of `t ↦ sincWaveOp s t v` in `H^{s-2}_Γ(ℝ)`:
`d/dt cosWaveOp (s - 1) t v = ∂_x² (sincWaveOp s t v)`. -/
theorem hasDerivAt_cosWaveOp_sub_one {Γ : ProperCone ℝ Space1D} (s : ℝ)
    (v : ConeSobolevSpace Space1D Γ (s - 1)) (t₀ : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ coneSobolevEmbed (by linarith : s - 2 ≤ s - 1) (cosWaveOp (s - 1) t v))
      (spatialLaplacianConeOp s (sincWaveOp s t₀ v)) t₀ := by
  have hd := hasDerivAt_cosWaveOp (s - 1) v t₀
  let emb12 : ConeSobolevSpace Space1D Γ ((s - 1) - 1) →L[ℂ] ConeSobolevSpace Space1D Γ (s - 2) :=
    coneSobolevEmbed (by linarith : s - 2 ≤ (s - 1) - 1)
  let f1 : ℝ → ConeSobolevSpace Space1D Γ ((s - 1) - 1) := fun t ↦
    coneSobolevEmbed (by linarith : (s - 1) - 1 ≤ s - 1) (cosWaveOp (s - 1) t v)
  have hcomp : HasDerivAt (fun t : ℝ ↦ emb12 (f1 t))
      (emb12 (cosDerivWaveOp (s - 1) t₀ v)) t₀ := by
    have hclm := (emb12.restrictScalars ℝ).hasFDerivAt (x := f1 t₀)
    have hcomp0 := HasFDerivAt.comp_hasDerivAt (x := t₀) hclm hd
    simpa [Function.comp_def] using hcomp0
  have heq : (fun t : ℝ ↦ emb12 (f1 t)) =
      fun t : ℝ ↦ coneSobolevEmbed (by linarith : s - 2 ≤ s - 1) (cosWaveOp (s - 1) t v) := by
    ext t
    dsimp [f1, emb12]
    rw [coneSobolevEmbed_toDistr, coneSobolevEmbed_toDistr, coneSobolevEmbed_toDistr]
  have hval : emb12 (cosDerivWaveOp (s - 1) t₀ v) =
      spatialLaplacianConeOp s (sincWaveOp s t₀ v) :=
    cosDerivWaveOp_eq_spatialLaplacian_sincWaveOp s t₀ v
  rw [heq, hval] at hcomp
  exact hcomp

/-- Strong continuity of `t ↦ cosDerivWaveOp s t u` in `H^{s-1}_Γ(ℝ)`. -/
theorem continuous_cosDerivWaveOp {Γ : ProperCone ℝ Space1D} (s : ℝ)
    (u : ConeSobolevSpace Space1D Γ s) :
    Continuous (fun t : ℝ ↦ cosDerivWaveOp s t u) := by
  refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
  rw [ContinuousAt, Filter.tendsto_iff_seq_tendsto]
  intro tn htn
  have hbr : (fun ξ : Space1D ↦ (((japaneseBracket ξ ^ (-1 : ℝ) : ℝ) : ℂ))).HasTemperateGrowth := by
    have heq : (fun ξ : Space1D ↦ (((japaneseBracket ξ ^ (-1 : ℝ) : ℝ) : ℂ))) =
        fun ξ : Space1D ↦ (((1 + ‖ξ‖ ^ 2) ^ ((-1 : ℝ) / 2) : ℝ) : ℂ) := by
      ext ξ; rw [japaneseBracket_rpow_eq]
    rw [heq]; fun_prop
  let q : ℕ → Space1D → ℂ := fun n ξ ↦
    (cosDerivMultiplier (tn n) ξ - cosDerivMultiplier t₀ ξ) *
      (((japaneseBracket ξ ^ (-1 : ℝ) : ℝ) : ℂ))
  have hq_growth : ∀ n, (q n).HasTemperateGrowth := fun n ↦
    ((hasTemperateGrowth_cosDerivMultiplier (tn n)).sub
      (hasTemperateGrowth_cosDerivMultiplier t₀)).mul hbr
  have hq_bound : ∀ n ξ, ‖q n ξ‖ ≤ 4 * Real.pi := fun n ξ ↦ by
    dsimp [q]
    rw [sub_mul]
    exact (norm_sub_le _ _).trans (by
      linarith [cosDerivMultiplier_bracket_bound (tn n) ξ, cosDerivMultiplier_bracket_bound t₀ ξ])
  have h0_bound : ∀ ξ : Space1D, ‖(0 : ℂ)‖ ≤ 4 * Real.pi := fun _ ↦ by
    rw [norm_zero]; positivity
  have hten := tendsto_lp_smul_of_tendsto_pointwise
    q (fun _ ↦ 0)
    hq_growth (by fun_prop) hq_bound h0_bound
    (fun ξ ↦ by
      dsimp [q]
      have hc : Continuous (fun t : ℝ ↦
          (cosDerivMultiplier t ξ - cosDerivMultiplier t₀ ξ) *
            (((japaneseBracket ξ ^ (-1 : ℝ) : ℝ) : ℂ))) := by
        simp only [cosDerivMultiplier_def]; fun_prop
      simpa [Function.comp_def] using (hc.tendsto t₀).comp htn)
    (fourierWeightLp u.1)
  rw [tendsto_iff_norm_sub_tendsto_zero] at hten ⊢
  refine hten.congr fun n ↦ ?_
  have h0_lp :
      (memLp_top_of_bound (μ := volume)
        (aestronglyMeasurable_of_hasTemperateGrowth (by fun_prop :
          (fun _ : Space1D ↦ (0 : ℂ)).HasTemperateGrowth))
        (4 * Real.pi) (.of_forall h0_bound)).toLp (fun _ ↦ 0) •
        fourierWeightLp u.1 = 0 := by
    apply LinearMap.ker_eq_bot.mp MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot
    change MeasureTheory.Lp.toTemperedDistribution _ = MeasureTheory.Lp.toTemperedDistribution 0
    ext φ
    rw [MeasureTheory.Lp.toTemperedDistribution_zero, zero_apply,
      toTemperedDistribution_memLp_top_smul_apply (fun _ : Space1D ↦ (0 : ℂ))
        (by fun_prop) h0_bound]
    simp
  rw [h0_lp, sub_zero]
  have hrhs_eq :
      ‖cosDerivWaveOp s (tn n) u - cosDerivWaveOp s t₀ u‖ =
        ‖fourierWeightLp (cosDerivWaveOp s (tn n) u - cosDerivWaveOp s t₀ u).1‖ :=
    (norm_fourierWeightLp_eq (cosDerivWaveOp s (tn n) u - cosDerivWaveOp s t₀ u).1).symm
  change ‖_‖ = ‖cosDerivWaveOp s (tn n) u - cosDerivWaveOp s t₀ u‖
  rw [hrhs_eq]
  refine congrArg norm ?_
  apply LinearMap.ker_eq_bot.mp MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot
  have h1 := fourierWeightLp_coneWeightedMultiplierOp (Γ := Γ) s (-1) (cosDerivMultiplier (tn n))
    (hasTemperateGrowth_cosDerivMultiplier (tn n)) (by positivity)
    (cosDerivMultiplier_bracket_bound (tn n)) u
  have h2 := fourierWeightLp_coneWeightedMultiplierOp (Γ := Γ) s (-1) (cosDerivMultiplier t₀)
    (hasTemperateGrowth_cosDerivMultiplier t₀) (by positivity)
    (cosDerivMultiplier_bracket_bound t₀) u
  have hfw_sub :
      fourierWeightLp (cosDerivWaveOp s (tn n) u - cosDerivWaveOp s t₀ u).1 =
        fourierWeightLp (cosDerivWaveOp s (tn n) u).1 -
          fourierWeightLp (cosDerivWaveOp s t₀ u).1 := by
    apply LinearMap.ker_eq_bot.mp MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot
    change MeasureTheory.Lp.toTemperedDistribution _ = MeasureTheory.Lp.toTemperedDistribution _
    rw [MeasureTheory.Lp.toTemperedDistribution_sub,
      fourierWeightLp_toTemperedDistribution, fourierWeightLp_toTemperedDistribution,
      fourierWeightLp_toTemperedDistribution, Submodule.coe_sub, BesselPotentialSpace.toDistr_sub,
      fourier_sub_distr, map_sub]
  have hfw_id : ∀ t,
      fourierWeightLp (cosDerivWaveOp s t u).1 =
        fourierWeightLp (coneWeightedMultiplierOp (Γ := Γ) s (-1) (cosDerivMultiplier t)
          (hasTemperateGrowth_cosDerivMultiplier t) (by positivity)
          (cosDerivMultiplier_bracket_bound t) u).1 := fun t ↦ by
    apply LinearMap.ker_eq_bot.mp MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot
    change MeasureTheory.Lp.toTemperedDistribution _ = MeasureTheory.Lp.toTemperedDistribution _
    rw [fourierWeightLp_toTemperedDistribution, fourierWeightLp_toTemperedDistribution,
      cosDerivWaveOp_toDistr, coneWeightedMultiplierOp_toDistr, show s - 1 = s + (-1) by ring]
  change MeasureTheory.Lp.toTemperedDistribution _ = MeasureTheory.Lp.toTemperedDistribution _
  rw [hfw_sub, hfw_id (tn n), hfw_id t₀, h1, h2]
  ext φ
  rw [MeasureTheory.Lp.toTemperedDistribution_sub, sub_apply,
    toTemperedDistribution_memLp_top_smul_apply (q n) (hq_growth n) (hq_bound n),
    toTemperedDistribution_memLp_top_smul_apply
      (fun ξ ↦ cosDerivMultiplier (tn n) ξ * (((japaneseBracket ξ ^ (-1 : ℝ) : ℝ) : ℂ)))
      ((hasTemperateGrowth_cosDerivMultiplier (tn n)).mul hbr)
      (cosDerivMultiplier_bracket_bound (tn n)),
    toTemperedDistribution_memLp_top_smul_apply
      (fun ξ ↦ cosDerivMultiplier t₀ ξ * (((japaneseBracket ξ ^ (-1 : ℝ) : ℝ) : ℂ)))
      ((hasTemperateGrowth_cosDerivMultiplier t₀).mul hbr)
      (cosDerivMultiplier_bracket_bound t₀)]
  have hi1 := integrable_schwartz_mul_temperate_lp
    (fun ξ ↦ cosDerivMultiplier (tn n) ξ * (((japaneseBracket ξ ^ (-1 : ℝ) : ℝ) : ℂ)))
    ((hasTemperateGrowth_cosDerivMultiplier (tn n)).mul hbr)
    (cosDerivMultiplier_bracket_bound (tn n)) (fourierWeightLp u.1) φ
  have hi2 := integrable_schwartz_mul_temperate_lp
    (fun ξ ↦ cosDerivMultiplier t₀ ξ * (((japaneseBracket ξ ^ (-1 : ℝ) : ℝ) : ℂ)))
    ((hasTemperateGrowth_cosDerivMultiplier t₀).mul hbr)
    (cosDerivMultiplier_bracket_bound t₀) (fourierWeightLp u.1) φ
  rw [← integral_sub hi1 hi2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp [q]
  ring

end WavePropagatorsDerivs1D

end Papers.arxiv_2302_13772
