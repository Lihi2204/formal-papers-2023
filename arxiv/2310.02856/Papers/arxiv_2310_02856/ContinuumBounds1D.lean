module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Osborne, Chao Yin, Andrew Lucas,
   "Locality bounds for quantum dynamics at low energy", arXiv:2310.02856,
   https://arxiv.org/abs/2310.02856, DOI: https://doi.org/10.1103/PhysRevB.109.094310. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02856.ContinuumHamiltonians
public import Papers.arxiv_2310_02856.SpectralLowEnergy
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# One-Dimensional Continuum Low-Energy Velocity Bounds

This module formalizes Section 2.1 of Andrew Osborne, Chao Yin, and Andrew
Lucas, *Locality bounds for quantum dynamics at low energy* (`arXiv:2310.02856v1`), together with
weighted Cauchy–Schwarz and Fourier-multiplier power interpolation helpers shared across all
continuum dimensions, in Lean with standard axioms.

## Main declarations

* **Shared helpers**: `norm_inner_l2BoundedRealMul_le_sqrt`,
  `norm_sq_fourierConj_mulRealLp_pow_sub_le`, `sqrt_mul_rpow_div_one_sub_eq`,
  `div_rpow_one_sub_two_mul_eq`, `clm_pow_apply`, `hasTemperateGrowth_gaussianReal`,
  `hasTemperateGrowth_gaussianEucl`, `schwartz_gaussian_toLp_ne_zero`.
* **Plane-wave dispersion**: `planeWave1D`, `iterate_deriv_planeWave1D`, `kinetic_planeWave1D_eq`.
* **Low-energy 1D kinetic and momentum moment bounds**: `re_inner_kinetic1D_lowEnergyProj_le`,
  `norm_inner_kinetic1D_lowEnergyProj_le`, `mul_norm_sq_momPow1D_lowEnergyProj_le`,
  `norm_sq_momPow1D_sub_lowEnergyProj_le`, `re_inner_sub_kinetic1D_lowEnergyProj_le`.
* **1D velocity commutator, sesquilinear form, and Ehrenfest identity**: `schwartzVel1D`,
  `commutator_posOp1D_schwartzHam1D`, `velocityForm1D`, `velocityForm1D_schwartz_eq`,
  `ehrenfest_posOp1D_schwartz`, `lowEnergyVelExp1D`.
* **Headline 1D bound, small-`a` divergence, wavepacket propagation, and witness**:
  `norm_crossTerm1D_lowEnergy_le`, `norm_lowEnergyVelExp1D_le`,
  `tendsto_continuum_velocity_prefactor_atTop_of_two_le`,
  `propagation_time_lower_bound_of_deriv_le`, `markov_spatial_tail_bound_1D`,
  `exists_continuum1D_witness`.

## Source correspondence

* `main.tex`, Subsection 2.1 (`\label{sec:oned}`, lines 148–275):
  line 166 (plane waves), `\label{eqn:cauchy_1}` / line 195,
  line 262, lines 271–272 (`a → 0⁺` divergence), and line 274
  (Markov spatial tail and propagation-time lower bound).

## Formalization Notes

None in Subsection 2.1 (see `ContinuumBoundsEven.lean` for the Subsection 2.2 `f²` commutator
erratum).
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology SchwartzMap
open scoped ComplexConjugate ContDiff ENNReal FourierTransform InnerProductSpace LineDeriv
  LinearPMap NNReal

namespace Papers.arxiv_2310_02856

/-! ### 0. Weighted Cauchy–Schwarz and Momentum Power Interpolation Helpers -/

section Helpers

/-- Weighted Cauchy–Schwarz inequality for a bounded nonnegative multiplication operator
`F := l2BoundedRealMul μ f hf_meas ha hfa hfb` (`0 ≤ a ≤ f x ≤ b`):
`‖⟪u, F w⟫_ℂ‖ ≤ Real.sqrt ((⟪u, F u⟫_ℂ).re * (⟪w, F w⟫_ℂ).re)`. -/
theorem norm_inner_l2BoundedRealMul_le_sqrt {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ) (hf_meas : AEMeasurable f μ)
    {a b : ℝ} (ha : 0 ≤ a) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b) (u w : Lp ℂ 2 μ) :
    ‖⟪u, l2BoundedRealMul μ f hf_meas ha hfa hfb w⟫_ℂ‖ ≤
      Real.sqrt ((⟪u, l2BoundedRealMul μ f hf_meas ha hfa hfb u⟫_ℂ).re *
        (⟪w, l2BoundedRealMul μ f hf_meas ha hfa hfb w⟫_ℂ).re) := by
  let g : X → ℝ := fun x ↦ Real.sqrt (f x)
  have hg_meas : AEMeasurable g μ := Real.continuous_sqrt.measurable.comp_aemeasurable hf_meas
  have hga : ∀ x, (0 : ℝ) ≤ g x := fun x ↦ Real.sqrt_nonneg _
  have hgb : ∀ x, g x ≤ Real.sqrt (max b 0) := fun x ↦
    Real.sqrt_le_sqrt ((hfb x).trans (le_max_left b 0))
  let F := l2BoundedRealMul μ f hf_meas ha hfa hfb
  let Fs := l2BoundedRealMul μ g hg_meas le_rfl hga hgb
  have h_eq : ⟪u, F w⟫_ℂ = ⟪Fs u, Fs w⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_l2BoundedRealMul μ f hf_meas ha hfa hfb w,
      coeFn_l2BoundedRealMul μ g hg_meas le_rfl hga hgb u,
      coeFn_l2BoundedRealMul μ g hg_meas le_rfl hga hgb w] with x hFw hFsu hFsw
    change ⟪(u : X → ℂ) x, (F w : X → ℂ) x⟫_ℂ = ⟪(Fs u : X → ℂ) x, (Fs w : X → ℂ) x⟫_ℂ
    rw [hFw, hFsu, hFsw, RCLike.inner_apply, RCLike.inner_apply]
    simp only [map_mul, starRingEnd_apply]
    have hconj : star (g x : ℂ) = (g x : ℂ) := Complex.conj_ofReal _
    rw [hconj]
    calc ((f x : ℂ) * (w : X → ℂ) x) * star ((u : X → ℂ) x)
        = (((g x : ℂ) * (g x : ℂ)) * (w : X → ℂ) x) * star ((u : X → ℂ) x) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (ha.trans (hfa x))]
      _ = ((g x : ℂ) * (w : X → ℂ) x) * ((g x : ℂ) * star ((u : X → ℂ) x)) := by ring
  have h_self (v : Lp ℂ 2 μ) : ‖Fs v‖ ^ 2 = (⟪v, F v⟫_ℂ).re := by
    rw [re_inner_l2BoundedRealMul_self, ← Complex.ofReal_inj]
    calc ((‖Fs v‖ ^ 2 : ℝ) : ℂ) = ⟪Fs v, Fs v⟫_ℂ := by simp [inner_self_eq_norm_sq_to_K]
      _ = ⟪v, F v⟫_ℂ := by
          rw [L2.inner_def, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [coeFn_l2BoundedRealMul μ f hf_meas ha hfa hfb v,
            coeFn_l2BoundedRealMul μ g hg_meas le_rfl hga hgb v] with x hFv hFsv
          change ⟪(Fs v : X → ℂ) x, (Fs v : X → ℂ) x⟫_ℂ = ⟪(v : X → ℂ) x, (F v : X → ℂ) x⟫_ℂ
          rw [hFv, hFsv, RCLike.inner_apply, RCLike.inner_apply]
          simp only [map_mul, starRingEnd_apply]
          have hconj : star (g x : ℂ) = (g x : ℂ) := Complex.conj_ofReal _
          rw [hconj]
          calc ((g x : ℂ) * (v : X → ℂ) x) * ((g x : ℂ) * star ((v : X → ℂ) x))
              = ((g x : ℂ) * (g x : ℂ)) * (v : X → ℂ) x * star ((v : X → ℂ) x) := by ring
            _ = ((f x : ℂ) * (v : X → ℂ) x) * star ((v : X → ℂ) x) := by
                rw [← Complex.ofReal_mul, Real.mul_self_sqrt (ha.trans (hfa x))]
      _ = (((⟪v, F v⟫_ℂ).re : ℝ) : ℂ) := by
          apply Complex.ext
          · rfl
          · exact im_inner_l2BoundedRealMul_self μ f hf_meas ha hfa hfb v
      _ = ((∫ x, f x * ‖(v : X → ℂ) x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
          rw [re_inner_l2BoundedRealMul_self]
  rw [h_eq, ← h_self u, ← h_self w, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  exact norm_inner_le_norm (Fs u) (Fs w)

/-- Fourier-multiplier power interpolation: for a measurable real symbol `k : E → ℝ` on a
Hilbert-unitary-conjugated multiplication operator `U (mulRealLp volume (k ^ m))`, if `1 ≤ α`,
`0 < a`, `0 ≤ C`, `n ≤ α`, and `a * ‖T α u‖² ≤ C * ‖u‖²`, then
`‖T (α - n) u‖² ≤ (C / a) ^ (1 - n / α) * ‖u‖²`. -/
lemma norm_sq_fourierConj_mulRealLp_pow_sub_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (k : E → ℝ) (hk : Measurable k) {α n : ℕ} (hα : 1 ≤ α) (hn : n ≤ α) {a C : ℝ}
    (ha : 0 < a) (hC : 0 ≤ C) {u : Lp ℂ 2 (volume : Measure E)}
    (hu : u ∈ (LinearPMap.unitaryConj
      (MeasureTheory.Lp.fourierTransformₗᵢ E ℂ).symm
      (MeasureTheory.mulRealLp volume (fun ξ : E ↦ (k ξ) ^ α))).domain)
    (hu_sub : u ∈ (LinearPMap.unitaryConj
      (MeasureTheory.Lp.fourierTransformₗᵢ E ℂ).symm
      (MeasureTheory.mulRealLp volume (fun ξ : E ↦ (k ξ) ^ (α - n)))).domain)
    (hdom : a * ‖LinearPMap.unitaryConj
      (MeasureTheory.Lp.fourierTransformₗᵢ E ℂ).symm
      (MeasureTheory.mulRealLp volume (fun ξ : E ↦ (k ξ) ^ α)) ⟨u, hu⟩‖ ^ 2 ≤ C * ‖u‖ ^ 2) :
    ‖LinearPMap.unitaryConj
      (MeasureTheory.Lp.fourierTransformₗᵢ E ℂ).symm
      (MeasureTheory.mulRealLp volume (fun ξ : E ↦ (k ξ) ^ (α - n))) ⟨u, hu_sub⟩‖ ^ 2 ≤
      (C / a) ^ (1 - (n : ℝ) / (α : ℝ)) * ‖u‖ ^ 2 := by
  set U := (MeasureTheory.Lp.fourierTransformₗᵢ E ℂ).symm
  set v : Lp ℂ 2 (volume : Measure E) := U.symm u
  have hv_norm : ‖v‖ = ‖u‖ := U.symm.norm_map u
  have hv_α : v ∈ (MeasureTheory.mulRealLp volume (fun ξ : E ↦ (k ξ) ^ α)).domain :=
    LinearPMap.mem_unitaryConj_domain_iff.mp hu
  have hv_sub : v ∈ (MeasureTheory.mulRealLp volume (fun ξ : E ↦ (k ξ) ^ (α - n))).domain :=
    LinearPMap.mem_unitaryConj_domain_iff.mp hu_sub
  have hnorm_m :
      ∀ (m : ℕ) (hm : v ∈ (MeasureTheory.mulRealLp volume (fun ξ : E ↦ (k ξ) ^ m)).domain)
      (hm' : u ∈ (LinearPMap.unitaryConj U
        (MeasureTheory.mulRealLp volume (fun ξ : E ↦ (k ξ) ^ m))).domain),
      ‖LinearPMap.unitaryConj U (MeasureTheory.mulRealLp volume (fun ξ : E ↦ (k ξ) ^ m))
        ⟨u, hm'⟩‖ =
      ‖MeasureTheory.mulRealLp volume (fun ξ : E ↦ (k ξ) ^ m) ⟨v, hm⟩‖ := by
    intro m hm hm'
    rw [LinearPMap.unitaryConj_apply, U.norm_map]
  rw [hnorm_m (α - n) hv_sub hu_sub]
  rw [hnorm_m α hv_α hu] at hdom
  rw [← hv_norm] at hdom ⊢
  by_cases hn0 : n = 0
  · subst hn0
    simp only [Nat.sub_zero, Nat.cast_zero, zero_div, sub_zero, Real.rpow_one]
    have heq : ‖MeasureTheory.mulRealLp volume (fun ξ : E ↦ (k ξ) ^ α) ⟨v, hv_sub⟩‖ =
        ‖MeasureTheory.mulRealLp volume (fun ξ : E ↦ (k ξ) ^ α) ⟨v, hv_α⟩‖ := rfl
    rw [heq, div_mul_eq_mul_div, le_div_iff₀' ha]
    exact hdom
  · by_cases hna : n = α
    · subst hna
      have hα_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [div_self hα_pos.ne', sub_self, Real.rpow_zero, one_mul]
      have h1 : MeasureTheory.mulRealLp volume (fun ξ : E ↦ (k ξ) ^ (n - n)) ⟨v, hv_sub⟩ = v := by
        apply Lp.ext
        filter_upwards [coeFn_mulRealLp_apply volume (fun ξ : E ↦ (k ξ) ^ (n - n)) ⟨v, hv_sub⟩]
          with ξ hξ
        rw [hξ, Nat.sub_self, pow_zero, Complex.ofReal_one, one_mul]
      rw [h1]
    · have hkn_ge : 1 ≤ α - n := by omega
      have hkn_le : α - n ≤ α := Nat.sub_le α n
      have hα_pos : (0 : ℝ) < (α : ℝ) := Nat.cast_pos.mpr (by omega)
      let ν : Measure E :=
        (volume : Measure E).withDensity (fun ξ ↦ ENNReal.ofReal (‖(v : E → ℂ) ξ‖ ^ 2))
      have hdens_meas : AEMeasurable (fun ξ : E ↦ ENNReal.ofReal (‖(v : E → ℂ) ξ‖ ^ 2)) volume :=
        ((Lp.aestronglyMeasurable v).norm.pow 2).aemeasurable.ennreal_ofReal
      have hν_univ : ν Set.univ = ‖v‖ₑ ^ 2 := by
        have h1 : (ν.map k) Set.univ = ν Set.univ := by
          rw [Measure.map_apply hk MeasurableSet.univ, preimage_univ]
        rw [← h1, ← mulRealLpPVM_diag volume k hk v, (mulRealLpPVM volume k hk).diag_univ]
      have hν_fin : IsFiniteMeasure ν :=
        ⟨by rw [hν_univ]; exact ENNReal.pow_lt_top eNorm_lt_top⟩
      have hν_real : ν.real Set.univ = ‖v‖ ^ 2 := by
        rw [measureReal_def, hν_univ, ENNReal.toReal_pow, toReal_eNorm]
      let g : E → ℝ := fun ξ ↦ (k ξ) ^ 2
      have hg_meas : Measurable g := hk.pow_const 2
      have hg0 : ∀ᵐ ξ ∂ν, 0 ≤ g ξ := Eventually.of_forall fun ξ ↦ sq_nonneg (k ξ)
      have hnorm_sq (m : ℕ)
          (hm : v ∈ (MeasureTheory.mulRealLp volume (fun ξ : E ↦ (k ξ) ^ m)).domain) :
          ‖MeasureTheory.mulRealLp volume (fun ξ : E ↦ (k ξ) ^ m) ⟨v, hm⟩‖ ^ 2 =
            ∫ ξ, (g ξ) ^ m ∂ν := by
        rw [norm_sq_mulRealLp_eq_integral_diag volume (fun ξ : E ↦ (k ξ) ^ m) (hk.pow_const m)
            ⟨v, hm⟩, mulRealLpPVM_diag,
          integral_map (hk.pow_const m).aemeasurable (continuous_pow 2).aestronglyMeasurable]
        exact integral_congr_ae (Eventually.of_forall fun ξ ↦ by dsimp only [g]; ring)
      have hgα_int : Integrable (fun ξ ↦ (g ξ) ^ α) ν := by
        rw [integrable_withDensity_iff_integrable_smul₀' hdens_meas
          (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
        have hmem := (mem_mulRealLp_domain_iff volume (fun ξ : E ↦ (k ξ) ^ α) v).mp hv_α
        have hint := (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
        refine hint.congr (Eventually.of_forall fun ξ ↦ ?_)
        dsimp only [g]
        rw [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      have hint_j := integral_pow_le_rpow_integral_pow hkn_ge hkn_le
        hg_meas.aestronglyMeasurable hg0 hgα_int
      have hcast : ((α - n : ℕ) : ℝ) / (α : ℝ) = 1 - (n : ℝ) / (α : ℝ) := by
        rw [Nat.cast_sub hn]; field_simp [hα_pos.ne']
      rw [hnorm_sq (α - n) hv_sub]
      rw [hcast] at hint_j
      rw [show 1 - (1 - (n : ℝ) / (α : ℝ)) = (n : ℝ) / (α : ℝ) by ring, hν_real] at hint_j
      have hdiv_le : ∫ ξ, (g ξ) ^ α ∂ν ≤ (C / a) * ‖v‖ ^ 2 := by
        rw [← hnorm_sq α hv_α, div_mul_eq_mul_div, le_div_iff₀' ha]; exact hdom
      have hexp_nn : 0 ≤ 1 - (n : ℝ) / (α : ℝ) := by
        have hle : (n : ℝ) ≤ (α : ℝ) := Nat.cast_le.mpr hn
        linarith [div_le_one_of_le₀ hle hα_pos.le]
      have hIα_nn : 0 ≤ ∫ ξ, (g ξ) ^ α ∂ν :=
        integral_nonneg_of_ae (hg0.mono fun ξ hξ ↦ pow_nonneg hξ α)
      calc ∫ ξ, (g ξ) ^ (α - n) ∂ν
          ≤ (‖v‖ ^ 2) ^ ((n : ℝ) / (α : ℝ)) *
              (∫ ξ, (g ξ) ^ α ∂ν) ^ (1 - (n : ℝ) / (α : ℝ)) := hint_j
        _ ≤ (‖v‖ ^ 2) ^ ((n : ℝ) / (α : ℝ)) *
              ((C / a) * ‖v‖ ^ 2) ^ (1 - (n : ℝ) / (α : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hIα_nn hdiv_le hexp_nn)
              (Real.rpow_nonneg (sq_nonneg _) _)
        _ = (C / a) ^ (1 - (n : ℝ) / (α : ℝ)) * ‖v‖ ^ 2 := by
            rw [Real.mul_rpow (div_nonneg hC ha.le) (sq_nonneg ‖v‖)]
            by_cases hv0 : ‖v‖ = 0
            · rw [hv0, sq_eq_zero_iff.mpr rfl]
              have hnpos : (n : ℝ) / (α : ℝ) ≠ 0 :=
                div_ne_zero (Nat.cast_ne_zero.mpr hn0) hα_pos.ne'
              rw [Real.zero_rpow hnpos, zero_mul, mul_zero]
            · have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_ne_zero hv0
              calc (‖v‖ ^ 2) ^ ((n : ℝ) / (α : ℝ)) *
                    ((C / a) ^ (1 - (n : ℝ) / (α : ℝ)) *
                      (‖v‖ ^ 2) ^ (1 - (n : ℝ) / (α : ℝ)))
                  = (C / a) ^ (1 - (n : ℝ) / (α : ℝ)) *
                      ((‖v‖ ^ 2) ^ ((n : ℝ) / (α : ℝ)) *
                        (‖v‖ ^ 2) ^ (1 - (n : ℝ) / (α : ℝ))) := by ring
                _ = (C / a) ^ (1 - (n : ℝ) / (α : ℝ)) * (‖v‖ ^ 2) ^ (1 : ℝ) := by
                      rw [← Real.rpow_add hv_pos]; congr 2; ring
                _ = (C / a) ^ (1 - (n : ℝ) / (α : ℝ)) * ‖v‖ ^ 2 := by rw [Real.rpow_one]

/-- Algebraic prefactor identity:
`Real.sqrt (C * ((C / a) ^ (1 - 1 / α))) = a ^ ((1 - α) / (2 * α)) * C ^ (1 - 1 / (2 * α))`. -/
lemma sqrt_mul_rpow_div_one_sub_eq {a C : ℝ} {α : ℕ} (ha : 0 < a) (hα : 1 ≤ α) (hC : 0 ≤ C) :
    Real.sqrt (C * (C / a) ^ (1 - 1 / (α : ℝ))) =
      a ^ ((1 - (α : ℝ)) / (2 * (α : ℝ))) * C ^ (1 - 1 / (2 * (α : ℝ))) := by
  have hα_pos : (0 : ℝ) < (α : ℝ) := Nat.cast_pos.mpr (by omega)
  have hα_ge : (1 : ℝ) ≤ (α : ℝ) := Nat.one_le_cast.mpr hα
  have hexp_ne : 1 - 1 / (2 * (α : ℝ)) ≠ 0 := by
    linarith [one_div_le_one_div_of_le two_pos (by linarith : (2 : ℝ) ≤ 2 * (α : ℝ))]
  by_cases hC0 : C = 0
  · subst hC0
    have hpow : (0 : ℝ) * (0 / a) ^ (1 - 1 / (α : ℝ)) = 0 := by rw [zero_mul]
    rw [hpow, Real.sqrt_zero, Real.zero_rpow hexp_ne, mul_zero]
  have hC_pos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
  rw [Real.sqrt_eq_rpow, Real.mul_rpow hC (Real.rpow_nonneg (div_nonneg hC ha.le) _),
    Real.div_rpow hC ha.le, Real.div_rpow (Real.rpow_nonneg hC _) (Real.rpow_nonneg ha.le _),
    ← Real.rpow_mul hC, ← Real.rpow_mul ha.le,
    Real.rpow_def_of_pos ha, Real.rpow_def_of_pos ha,
    Real.rpow_def_of_pos hC_pos, Real.rpow_def_of_pos hC_pos, Real.rpow_def_of_pos hC_pos]
  calc (Real.exp (Real.log C * (1 / 2)) *
        (Real.exp (Real.log C * ((1 - 1 / (α : ℝ)) * (1 / 2))) /
          Real.exp (Real.log a * ((1 - 1 / (α : ℝ)) * (1 / 2)))))
      = (Real.exp (-(Real.log a * ((1 - 1 / (α : ℝ)) * (1 / 2))))) *
          (Real.exp (Real.log C * (1 / 2)) *
            Real.exp (Real.log C * ((1 - 1 / (α : ℝ)) * (1 / 2)))) := by
          rw [div_eq_mul_inv, Real.exp_neg]; ring
    _ = Real.exp (Real.log a * ((1 - (α : ℝ)) / (2 * (α : ℝ)))) *
          Real.exp (Real.log C * (1 - 1 / (2 * (α : ℝ)))) := by
          rw [← Real.exp_add]
          congr 2
          · rw [← mul_neg]; congr 1; field_simp [hα_pos.ne']; ring
          · field_simp [hα_pos.ne']; ring

/-- Algebraic prefactor identity for the odd-$\alpha$ diagonal term:
`(C / a) ^ (1 - 1 / (2 * α)) = a ^ ((1 - 2 * α) / (2 * α)) * C ^ (1 - 1 / (2 * α))`. -/
lemma div_rpow_one_sub_two_mul_eq {a C : ℝ} {α : ℕ} (ha : 0 < a) (hα : 1 ≤ α) (hC : 0 ≤ C) :
    (C / a) ^ (1 - 1 / (2 * (α : ℝ))) =
      a ^ ((1 - 2 * (α : ℝ)) / (2 * (α : ℝ))) * C ^ (1 - 1 / (2 * (α : ℝ))) := by
  have hα_pos : (0 : ℝ) < (α : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp_ne : 1 - 1 / (2 * (α : ℝ)) ≠ 0 := by
    have h2 : (2 : ℝ) ≤ 2 * (α : ℝ) := by
      have : (1 : ℝ) ≤ (α : ℝ) := Nat.one_le_cast.mpr hα
      linarith
    linarith [one_div_le_one_div_of_le two_pos h2]
  by_cases hC0 : C = 0
  · subst hC0; rw [zero_div, Real.zero_rpow hexp_ne, mul_zero]
  rw [Real.div_rpow hC ha.le, div_eq_mul_inv, Real.rpow_def_of_pos ha, ← Real.exp_neg,
    Real.rpow_def_of_pos ha, mul_comm]
  congr 2
  rw [← mul_neg]
  congr 1
  field_simp [hα_pos.ne']
  ring

/-- Evaluation of the `k`-th operator power `T ^ k` of a continuous linear endomorphism as
function iteration `T^[k]`. -/
lemma clm_pow_apply {E' : Type*} [TopologicalSpace E'] [AddCommMonoid E'] [Module ℂ E']
    (T : E' →L[ℂ] E') : ∀ (k : ℕ) (x : E'), (T ^ k) x = (T^[k]) x
  | 0, _ => rfl
  | k + 1, x => by
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        clm_pow_apply T k x, Function.iterate_succ_apply']

end Helpers

/-! ### 1. Section 2.1 — One-Dimensional Continuum Bounds -/

section OneDimensional

/-- Plane-wave function `x ↦ exp(i k x)` on `ℝ`. -/
def planeWave1D (k : ℝ) : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))

/-- Definitional unfolding of `planeWave1D`. -/
theorem planeWave1D_def (k x : ℝ) :
    planeWave1D k x = Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by rfl

private lemma hasDerivAt_planeWave1D (k x : ℝ) :
    HasDerivAt (planeWave1D k) (Complex.I * (k : ℂ) * planeWave1D k x) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ Complex.I * (k : ℂ) * (y : ℂ))
      (Complex.I * (k : ℂ)) x := by
    have hid : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) (1 : ℂ) x := Complex.ofRealCLM.hasDerivAt
    simpa only [mul_one] using hid.const_mul (Complex.I * (k : ℂ))
  have hcexp := hlin.cexp
  convert hcexp using 1
  · ext y; simp [planeWave1D, mul_comm]
  · simp [planeWave1D, mul_comm]

/-- Classical momentum action `(-i d/dx)^m` on the plane wave `exp(i k x)` yields
`k^m * exp(i k x)`. -/
theorem iterate_deriv_planeWave1D (m : ℕ) (k x : ℝ) :
    ((fun ψ : ℝ → ℂ ↦ fun y ↦ (-Complex.I) * deriv ψ y)^[m]) (planeWave1D k) x =
      ((k : ℂ) ^ m) * planeWave1D k x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hd : HasDerivAt (fun y : ℝ ↦ (k : ℂ) ^ m * planeWave1D k y)
        ((k : ℂ) ^ m * (Complex.I * (k : ℂ) * planeWave1D k x)) x :=
      (hasDerivAt_planeWave1D k x).const_mul ((k : ℂ) ^ m)
    have heq : ((fun ψ : ℝ → ℂ ↦ fun z ↦ (-Complex.I) * deriv ψ z)^[m]) (planeWave1D k) =
        fun y : ℝ ↦ (k : ℂ) ^ m * planeWave1D k y :=
      funext fun y ↦ ih y
    rw [heq, hd.deriv]
    calc (-Complex.I) * ((k : ℂ) ^ m * (Complex.I * (k : ℂ) * planeWave1D k x))
        = ((-Complex.I) * Complex.I) * ((k : ℂ) ^ m * (k : ℂ)) * planeWave1D k x := by ring
      _ = (k : ℂ) ^ (m + 1) * planeWave1D k x := by
          rw [neg_mul, Complex.I_mul_I, neg_neg, one_mul, pow_succ]

/-- For constant coefficient `c_f : ℝ`, applying the kinetic operator `c_f (-i d/dx)^(2 α)` to
the plane wave `exp(i k x)` yields `(c_f * k^(2 α)) * exp(i k x)`. -/
theorem kinetic_planeWave1D_eq (α : ℕ) (c_f k x : ℝ) :
    (c_f : ℂ) * ((fun ψ : ℝ → ℂ ↦ fun y ↦ (-Complex.I) * deriv ψ y)^[2 * α])
        (planeWave1D k) x =
      ((c_f * k ^ (2 * α) : ℝ) : ℂ) * planeWave1D k x := by
  rw [iterate_deriv_planeWave1D (2 * α) k x, ← mul_assoc, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul]

section LowEnergyMomentBounds1D

/-- Every low-energy state `ℙ_ε φ` (`0 ≤ ε`) of `continuumHamiltonian1D` belongs to
`dom(momPow1D α)`. -/
theorem lowEnergyProj_continuumHamiltonian1D_mem_momPow1D (α : ℕ) (f V : ℝ → ℝ)
    (hf_meas : AEMeasurable f volume) (hV_loc : LocallyIntegrable V volume)
    (hV_nn : ∀ x, 0 ≤ V x)
    {a b : ℝ} (ha : 0 < a) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b)
    {ε : ℝ} (hε : 0 ≤ ε) (φ : Lp ℂ 2 (volume : Measure ℝ)) :
    lowEnergyProj (continuumHamiltonian1D α f V hf_meas hV_loc hV_nn ha hfa hfb)
      (isSelfAdjoint_continuumHamiltonian1D α f V hf_meas hV_loc hV_nn ha hfa hfb) ε φ ∈
      (momPow1D α).domain :=
  domain_continuumHamiltonian1D_le_momPow1D (lowEnergyProj_mem_domain
    (isSelfAdjoint_continuumHamiltonian1D α f V hf_meas hV_loc hV_nn ha hfa hfb)
    (isNonnegative_continuumHamiltonian1D α f V hf_meas hV_loc hV_nn ha hfa hfb) hε φ)

/-- Low-energy 1D kinetic energy bound:
`Re ⟪p^α ℙ_ε φ, f · p^α ℙ_ε φ⟫ ≤ ε * Re ⟪φ, ℙ_ε φ⟫`. -/
theorem re_inner_kinetic1D_lowEnergyProj_le (α : ℕ) (f V : ℝ → ℝ)
    (hf_meas : AEMeasurable f volume) (hV_loc : LocallyIntegrable V volume)
    (hV_nn : ∀ x, 0 ≤ V x)
    {a b : ℝ} (ha : 0 < a) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b)
    {ε : ℝ} (hε : 0 ≤ ε) (φ : Lp ℂ 2 (volume : Measure ℝ)) :
    let ψ_ε := lowEnergyProj (continuumHamiltonian1D α f V hf_meas hV_loc hV_nn ha hfa hfb)
      (isSelfAdjoint_continuumHamiltonian1D α f V hf_meas hV_loc hV_nn ha hfa hfb) ε φ
    let hψ := lowEnergyProj_continuumHamiltonian1D_mem_momPow1D α f V hf_meas hV_loc hV_nn
      ha hfa hfb hε φ
    (⟪momPow1D α ⟨ψ_ε, hψ⟩,
      l2BoundedRealMul volume f hf_meas ha.le hfa hfb (momPow1D α ⟨ψ_ε, hψ⟩)⟫_ℂ).re ≤
      ε * (⟪φ, ψ_ε⟫_ℂ).re := by
  intro ψ_ε hψ
  let H := continuumHamiltonian1D α f V hf_meas hV_loc hV_nn ha hfa hfb
  let hH := isSelfAdjoint_continuumHamiltonian1D α f V hf_meas hV_loc hV_nn ha hfa hfb
  let hH0 := isNonnegative_continuumHamiltonian1D α f V hf_meas hV_loc hV_nn ha hfa hfb
  have hHdom : ψ_ε ∈ H.domain := lowEnergyProj_mem_domain hH hH0 hε φ
  have hinner := inner_continuumHamiltonian1D ⟨ψ_ε, hHdom⟩ ⟨ψ_ε, hHdom⟩
  have hVnn : 0 ≤ (⟪MeasureTheory.mulRealLp volume (fun x ↦ Real.sqrt (V x))
      ⟨ψ_ε, domain_continuumHamiltonian1D_le_sqrt_V hHdom⟩,
      MeasureTheory.mulRealLp volume (fun x ↦ Real.sqrt (V x))
        ⟨ψ_ε, domain_continuumHamiltonian1D_le_sqrt_V hHdom⟩⟫_ℂ).re := by
    rw [← RCLike.re_to_complex, inner_self_eq_norm_sq]; exact sq_nonneg _
  have hle_H := re_inner_apply_lowEnergyProj_le hH hH0 hε φ
  rw [← re_inner_lowEnergyProj_self H hH ε φ] at hle_H
  have hre := congrArg Complex.re hinner
  rw [Complex.add_re] at hre
  exact (by linarith : _ ≤ (⟪ψ_ε, H ⟨ψ_ε, hHdom⟩⟫_ℂ).re).trans hle_H

/-- Norm version of the low-energy 1D kinetic energy bound:
`‖⟪p^α ℙ_ε φ, f · p^α ℙ_ε φ⟫‖ ≤ ε * (⟪φ, ℙ_ε φ⟫).re`. -/
theorem norm_inner_kinetic1D_lowEnergyProj_le (α : ℕ) (f V : ℝ → ℝ)
    (hf_meas : AEMeasurable f volume) (hV_loc : LocallyIntegrable V volume)
    (hV_nn : ∀ x, 0 ≤ V x)
    {a b : ℝ} (ha : 0 < a) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b)
    {ε : ℝ} (hε : 0 ≤ ε) (φ : Lp ℂ 2 (volume : Measure ℝ)) :
    let ψ_ε := lowEnergyProj (continuumHamiltonian1D α f V hf_meas hV_loc hV_nn ha hfa hfb)
      (isSelfAdjoint_continuumHamiltonian1D α f V hf_meas hV_loc hV_nn ha hfa hfb) ε φ
    let hψ := lowEnergyProj_continuumHamiltonian1D_mem_momPow1D α f V hf_meas hV_loc hV_nn
      ha hfa hfb hε φ
    ‖⟪momPow1D α ⟨ψ_ε, hψ⟩,
      l2BoundedRealMul volume f hf_meas ha.le hfa hfb (momPow1D α ⟨ψ_ε, hψ⟩)⟫_ℂ‖ ≤
      ε * (⟪φ, ψ_ε⟫_ℂ).re := by
  intro ψ_ε hψ
  set w := momPow1D α ⟨ψ_ε, hψ⟩
  set F := l2BoundedRealMul volume f hf_meas ha.le hfa hfb
  have him : (⟪w, F w⟫_ℂ).im = 0 := im_inner_l2BoundedRealMul_self volume f hf_meas ha.le hfa hfb w
  have hre_nn : 0 ≤ (⟪w, F w⟫_ℂ).re :=
    (mul_nonneg ha.le (sq_nonneg _)).trans
      (re_inner_l2BoundedRealMul_bounds volume f hf_meas ha.le hfa hfb w).1
  have hcomplex : ⟪w, F w⟫_ℂ = (((⟪w, F w⟫_ℂ).re : ℝ) : ℂ) :=
    Complex.ext (by simp) (by simp [him])
  rw [hcomplex, Complex.norm_real, Real.norm_of_nonneg hre_nn]
  exact re_inner_kinetic1D_lowEnergyProj_le α f V hf_meas hV_loc hV_nn ha hfa hfb hε φ

/-- Lower band bound on 1D kinetic form:
`a * ‖p^α ℙ_ε φ‖² ≤ Re ⟪p^α ℙ_ε φ, f · p^α ℙ_ε φ⟫`. -/
theorem mul_norm_sq_momPow1D_lowEnergyProj_le (α : ℕ) (f V : ℝ → ℝ)
    (hf_meas : AEMeasurable f volume) (hV_loc : LocallyIntegrable V volume)
    (hV_nn : ∀ x, 0 ≤ V x)
    {a b : ℝ} (ha : 0 < a) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b)
    {ε : ℝ} (hε : 0 ≤ ε) (φ : Lp ℂ 2 (volume : Measure ℝ)) :
    let ψ_ε := lowEnergyProj (continuumHamiltonian1D α f V hf_meas hV_loc hV_nn ha hfa hfb)
      (isSelfAdjoint_continuumHamiltonian1D α f V hf_meas hV_loc hV_nn ha hfa hfb) ε φ
    let hψ := lowEnergyProj_continuumHamiltonian1D_mem_momPow1D α f V hf_meas hV_loc hV_nn
      ha hfa hfb hε φ
    a * ‖momPow1D α ⟨ψ_ε, hψ⟩‖ ^ 2 ≤
      (⟪momPow1D α ⟨ψ_ε, hψ⟩,
        l2BoundedRealMul volume f hf_meas ha.le hfa hfb (momPow1D α ⟨ψ_ε, hψ⟩)⟫_ℂ).re :=
  (re_inner_l2BoundedRealMul_bounds volume f hf_meas ha.le hfa hfb _).1

/-- 1D momentum power interpolation: for `1 ≤ α` and `n ≤ α`,
`‖p^(α - n) ℙ_ε φ‖² ≤ (ε / a) ^ (1 - n / α) * Re ⟪φ, ℙ_ε φ⟫`. -/
theorem norm_sq_momPow1D_sub_lowEnergyProj_le {α : ℕ} (hα : 1 ≤ α) {n : ℕ} (hn : n ≤ α)
    (f V : ℝ → ℝ) (hf_meas : AEMeasurable f volume) (hV_loc : LocallyIntegrable V volume)
    (hV_nn : ∀ x, 0 ≤ V x)
    {a b : ℝ} (ha : 0 < a) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b)
    {ε : ℝ} (hε : 0 ≤ ε) (φ : Lp ℂ 2 (volume : Measure ℝ)) :
    let ψ_ε := lowEnergyProj (continuumHamiltonian1D α f V hf_meas hV_loc hV_nn ha hfa hfb)
      (isSelfAdjoint_continuumHamiltonian1D α f V hf_meas hV_loc hV_nn ha hfa hfb) ε φ
    let hψ_sub : ψ_ε ∈ (momPow1D (α - n)).domain :=
      momPow1D_domain_antitone (Nat.sub_le α n)
        (lowEnergyProj_continuumHamiltonian1D_mem_momPow1D α f V hf_meas hV_loc hV_nn
          ha hfa hfb hε φ)
    ‖momPow1D (α - n) ⟨ψ_ε, hψ_sub⟩‖ ^ 2 ≤
      (ε / a) ^ (1 - (n : ℝ) / (α : ℝ)) * (⟪φ, ψ_ε⟫_ℂ).re := by
  intro ψ_ε hψ_sub
  let H := continuumHamiltonian1D α f V hf_meas hV_loc hV_nn ha hfa hfb
  let hH := isSelfAdjoint_continuumHamiltonian1D α f V hf_meas hV_loc hV_nn ha hfa hfb
  let hH0 := isNonnegative_continuumHamiltonian1D α f V hf_meas hV_loc hV_nn ha hfa hfb
  have hHdom : ψ_ε ∈ H.domain := lowEnergyProj_mem_domain hH hH0 hε φ
  have hdom_α : ψ_ε ∈ (momPow1D α).domain := domain_continuumHamiltonian1D_le_momPow1D hHdom
  have hdom_bound : a * ‖momPow1D α ⟨ψ_ε, hdom_α⟩‖ ^ 2 ≤ ε * ‖ψ_ε‖ ^ 2 :=
    (kinetic_le_continuumHamiltonian1D ⟨ψ_ε, hHdom⟩).trans
      (re_inner_apply_lowEnergyProj_le hH hH0 hε φ)
  have hres := norm_sq_fourierConj_mulRealLp_pow_sub_le (E := ℝ) (fun ξ : ℝ ↦ 2 * Real.pi * ξ)
    (by fun_prop) hα hn ha hε hdom_α hψ_sub hdom_bound
  change ‖momPow1D (α - n) ⟨ψ_ε, hψ_sub⟩‖ ^ 2 ≤
    (ε / a) ^ (1 - (n : ℝ) / (α : ℝ)) * ‖ψ_ε‖ ^ 2 at hres
  exact hres.trans_eq (by rw [re_inner_lowEnergyProj_self H hH ε φ])

/-- Sub-leading 1D kinetic form bound: for `1 ≤ α`,
`Re ⟪p^(α - 1) ℙ_ε φ, f · p^(α - 1) ℙ_ε φ⟫ ≤ b * (ε / a) ^ (1 - 1 / α) * Re ⟪φ, ℙ_ε φ⟫`. -/
theorem re_inner_sub_kinetic1D_lowEnergyProj_le {α : ℕ} (hα : 1 ≤ α)
    (f V : ℝ → ℝ) (hf_meas : AEMeasurable f volume) (hV_loc : LocallyIntegrable V volume)
    (hV_nn : ∀ x, 0 ≤ V x)
    {a b : ℝ} (ha : 0 < a) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b)
    {ε : ℝ} (hε : 0 ≤ ε) (φ : Lp ℂ 2 (volume : Measure ℝ)) :
    let ψ_ε := lowEnergyProj (continuumHamiltonian1D α f V hf_meas hV_loc hV_nn ha hfa hfb)
      (isSelfAdjoint_continuumHamiltonian1D α f V hf_meas hV_loc hV_nn ha hfa hfb) ε φ
    let hψ_sub : ψ_ε ∈ (momPow1D (α - 1)).domain :=
      momPow1D_domain_antitone (Nat.sub_le α 1)
        (lowEnergyProj_continuumHamiltonian1D_mem_momPow1D α f V hf_meas hV_loc hV_nn
          ha hfa hfb hε φ)
    (⟪momPow1D (α - 1) ⟨ψ_ε, hψ_sub⟩,
      l2BoundedRealMul volume f hf_meas ha.le hfa hfb (momPow1D (α - 1) ⟨ψ_ε, hψ_sub⟩)⟫_ℂ).re ≤
      b * (ε / a) ^ (1 - 1 / (α : ℝ)) * (⟪φ, ψ_ε⟫_ℂ).re := by
  intro ψ_ε hψ_sub
  have hbd := (re_inner_l2BoundedRealMul_bounds volume f hf_meas ha.le hfa hfb
    (momPow1D (α - 1) ⟨ψ_ε, hψ_sub⟩)).2
  have hb_nn : 0 ≤ b := le_trans ha.le ((hfa 0).trans (hfb 0))
  have hpow := norm_sq_momPow1D_sub_lowEnergyProj_le hα (Nat.le_refl _ |>.trans hα)
    f V hf_meas hV_loc hV_nn ha hfa hfb hε φ
  simpa only [Nat.cast_one, mul_assoc] using hbd.trans (mul_le_mul_of_nonneg_left hpow hb_nn)

end LowEnergyMomentBounds1D

section VelocityAndEhrenfest1D

/-- Classical 1D velocity operator `α p^(α - 1) (f p + p f) p^(α - 1)` on `𝓢(ℝ, ℂ)`. -/
def schwartzVel1D (α : ℕ) (f : ℝ → ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  (α : ℂ) • ((schwartzMom1D ^ (α - 1)).comp
    (((smulLeftCLM ℂ (fun x : ℝ ↦ (f x : ℂ))).comp schwartzMom1D +
      schwartzMom1D.comp (smulLeftCLM ℂ (fun x : ℝ ↦ (f x : ℂ)))).comp
        (schwartzMom1D ^ (α - 1))))

/-- Pointwise evaluation of `schwartzVel1D` on a Schwartz function `φ`. -/
@[simp, grind =]
theorem schwartzVel1D_apply (α : ℕ) (f : ℝ → ℝ) (φ : 𝓢(ℝ, ℂ)) :
    schwartzVel1D α f φ =
      (α : ℂ) • (schwartzMom1D^[α - 1])
        (smulLeftCLM ℂ (fun x : ℝ ↦ (f x : ℂ)) (schwartzMom1D ((schwartzMom1D^[α - 1]) φ)) +
          schwartzMom1D (smulLeftCLM ℂ (fun x : ℝ ↦ (f x : ℂ))
            ((schwartzMom1D^[α - 1]) φ))) := by
  simp only [schwartzVel1D, smul_apply, ContinuousLinearMap.comp_apply, add_apply, clm_pow_apply]

/-- **1D velocity commutator identity**: for `1 ≤ α` and temperate
growth `f, V`, `-i [x, H] φ = α p^(α - 1) {f, p} p^(α - 1) φ` on `𝓢(ℝ, ℂ)`. -/
theorem commutator_posOp1D_schwartzHam1D {α : ℕ} (hα : 1 ≤ α) {f V : ℝ → ℝ}
    (hf_temp : f.HasTemperateGrowth) (hV_temp : V.HasTemperateGrowth) (φ : 𝓢(ℝ, ℂ)) :
    let X := smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ))
    (-Complex.I) • (X (schwartzHam1D α f V φ) - schwartzHam1D α f V (X φ)) =
      schwartzVel1D α f φ := by
  intro X
  have hf_c : (fun x : ℝ ↦ (f x : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp hf_temp
  have hV_c : (fun x : ℝ ↦ (V x : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp hV_temp
  have hx_c : (fun x : ℝ ↦ (x : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp (ContinuousLinearMap.id ℝ ℝ).hasTemperateGrowth
  have hcomm_fn : ∀ (g : ℝ → ℂ) (_ : g.HasTemperateGrowth) (ψ : 𝓢(ℝ, ℂ)),
      X (smulLeftCLM ℂ g ψ) = smulLeftCLM ℂ g (X ψ) := fun g hg ψ ↦ by
    ext x
    rw [smulLeftCLM_apply_apply hx_c, smulLeftCLM_apply_apply hg,
      smulLeftCLM_apply_apply hg, smulLeftCLM_apply_apply hx_c]
    simp only [smul_eq_mul]; ring
  set Mf := smulLeftCLM ℂ (fun x : ℝ ↦ (f x : ℂ))
  set MV := smulLeftCLM ℂ (fun x : ℝ ↦ (V x : ℂ))
  have h1 := schwartz_commutator_x_iterate_mom1D α (Mf ((schwartzMom1D^[α]) φ))
  have hX_split : X (schwartzHam1D α f V φ) - schwartzHam1D α f V (X φ) =
      ((α : ℂ) * Complex.I) •
        ((schwartzMom1D^[α - 1]) (Mf ((schwartzMom1D^[α]) φ)) +
          (schwartzMom1D^[α]) (Mf ((schwartzMom1D^[α - 1]) φ))) := by
    rw [schwartzHam1D_apply, schwartzHam1D_apply, X.map_add]
    have hV_cancel : X (MV φ) - MV (X φ) = 0 := by rw [hcomm_fn _ hV_c φ, sub_self]
    have h2' : (schwartzMom1D^[α]) (Mf (X ((schwartzMom1D^[α]) φ))) -
        (schwartzMom1D^[α]) (Mf ((schwartzMom1D^[α]) (X φ))) =
        ((α : ℂ) * Complex.I) • (schwartzMom1D^[α]) (Mf ((schwartzMom1D^[α - 1]) φ)) := by
      have h2m := congrArg (fun ψ ↦ (schwartzMom1D ^ α) (Mf ψ))
        (schwartz_commutator_x_iterate_mom1D α φ)
      simp only [map_sub, map_smul, clm_pow_apply] at h2m
      exact h2m
    calc X ((schwartzMom1D^[α]) (Mf ((schwartzMom1D^[α]) φ))) + X (MV φ) -
          ((schwartzMom1D^[α]) (Mf ((schwartzMom1D^[α]) (X φ))) + MV (X φ))
        = (X ((schwartzMom1D^[α]) (Mf ((schwartzMom1D^[α]) φ))) -
            (schwartzMom1D^[α]) (X (Mf ((schwartzMom1D^[α]) φ)))) +
          ((schwartzMom1D^[α]) (Mf (X ((schwartzMom1D^[α]) φ))) -
            (schwartzMom1D^[α]) (Mf ((schwartzMom1D^[α]) (X φ)))) +
          (X (MV φ) - MV (X φ)) := by
            rw [hcomm_fn _ hf_c]; abel
      _ = ((α : ℂ) * Complex.I) • (schwartzMom1D^[α - 1]) (Mf ((schwartzMom1D^[α]) φ)) +
            ((α : ℂ) * Complex.I) • (schwartzMom1D^[α]) (Mf ((schwartzMom1D^[α - 1]) φ)) + 0 := by
            rw [h1, h2', hV_cancel]
      _ = ((α : ℂ) * Complex.I) •
            ((schwartzMom1D^[α - 1]) (Mf ((schwartzMom1D^[α]) φ)) +
              (schwartzMom1D^[α]) (Mf ((schwartzMom1D^[α - 1]) φ))) := by
            rw [add_zero, ← smul_add]
  have hpow_succ : α - 1 + 1 = α := Nat.sub_add_cancel hα
  have hL : ∀ ψ : 𝓢(ℝ, ℂ),
      (schwartzMom1D^[α]) ψ = schwartzMom1D ((schwartzMom1D^[α - 1]) ψ) := fun ψ ↦ by
    nth_rw 1 [← hpow_succ, Function.iterate_succ_apply']
  have hR : ∀ ψ : 𝓢(ℝ, ℂ),
      (schwartzMom1D^[α]) ψ = (schwartzMom1D^[α - 1]) (schwartzMom1D ψ) := fun ψ ↦ by
    nth_rw 1 [← hpow_succ, Function.iterate_succ_apply]
  rw [hX_split, smul_smul, show (-Complex.I) * ((α : ℂ) * Complex.I) = (α : ℂ) by
      calc (-Complex.I) * ((α : ℂ) * Complex.I) = (α : ℂ) * (-(Complex.I * Complex.I)) := by ring
        _ = (α : ℂ) := by rw [Complex.I_mul_I, neg_neg, mul_one],
    schwartzVel1D_apply, hL φ, hR (Mf ((schwartzMom1D^[α - 1]) φ))]
  simp_rw [← clm_pow_apply schwartzMom1D (α - 1), ← map_add]
  rfl

/-- Sesquilinear velocity form on `dom(momPow1D α)` (`1 ≤ α`):
`B(u, w) = α * (⟪p^(α - 1) u, f · p^α w⟫ + ⟪p^α u, f · p^(α - 1) w⟫)`. -/
def velocityForm1D (α : ℕ) (f : ℝ → ℝ) (hf_meas : AEMeasurable f volume)
    {a b : ℝ} (ha : 0 < a) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b)
    (u w : (momPow1D α).domain) : ℂ :=
  let F := l2BoundedRealMul volume f hf_meas ha.le hfa hfb
  let hu_sub : (u : Lp ℂ 2 volume) ∈ (momPow1D (α - 1)).domain :=
    momPow1D_domain_antitone (Nat.sub_le α 1) u.2
  let hw_sub : (w : Lp ℂ 2 volume) ∈ (momPow1D (α - 1)).domain :=
    momPow1D_domain_antitone (Nat.sub_le α 1) w.2
  (α : ℂ) *
    (⟪momPow1D (α - 1) ⟨(u : _), hu_sub⟩, F (momPow1D α w)⟫_ℂ +
      ⟪momPow1D α u, F (momPow1D (α - 1) ⟨(w : _), hw_sub⟩)⟫_ℂ)

/-- Compatibility of `velocityForm1D` with `schwartzVel1D` on Schwartz functions. -/
theorem velocityForm1D_schwartz_eq {α : ℕ} (hα : 1 ≤ α) {f : ℝ → ℝ}
    (hf_temp : f.HasTemperateGrowth) {a b : ℝ} (ha : 0 < a)
    (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b) (φ ψ : 𝓢(ℝ, ℂ)) :
    velocityForm1D α f hf_temp.1.continuous.measurable.aemeasurable ha hfa hfb
        ⟨φ.toLp 2 volume, schwartz_mem_momPow1D_domain α φ⟩
        ⟨ψ.toLp 2 volume, schwartz_mem_momPow1D_domain α ψ⟩ =
      ⟪φ.toLp 2 volume, (schwartzVel1D α f ψ).toLp 2 volume⟫_ℂ := by
  have hpow_succ : α - 1 + 1 = α := Nat.sub_add_cancel hα
  have hR : ∀ χ : 𝓢(ℝ, ℂ),
      (schwartzMom1D^[α]) χ = (schwartzMom1D^[α - 1]) (schwartzMom1D χ) := fun χ ↦ by
    nth_rw 1 [← hpow_succ, Function.iterate_succ_apply]
  have hL : ∀ χ : 𝓢(ℝ, ℂ),
      (schwartzMom1D^[α]) χ = schwartzMom1D ((schwartzMom1D^[α - 1]) χ) := fun χ ↦ by
    nth_rw 1 [← hpow_succ, Function.iterate_succ_apply']
  have hm_sub : ∀ χ : 𝓢(ℝ, ℂ),
      momPow1D (α - 1) ⟨χ.toLp 2 volume,
        momPow1D_domain_antitone (Nat.sub_le α 1) (schwartz_mem_momPow1D_domain α χ)⟩ =
      ((schwartzMom1D^[α - 1]) χ).toLp 2 volume := fun χ ↦ by
    simpa only using momPow1D_schwartz_apply (α - 1) χ
  simp only [velocityForm1D, momPow1D_schwartz_apply, hm_sub,
    l2BoundedRealMul_schwartz_apply hf_temp ha.le hfa hfb, schwartzVel1D_apply]
  rw [inner_iterate_schwartzMom1D_toLp, inner_iterate_schwartzMom1D_toLp, hL ψ]
  rw [hR (smulLeftCLM ℂ (fun x : ℝ ↦ (f x : ℂ)) ((schwartzMom1D^[α - 1]) ψ))]
  rw [← inner_add_right, ← inner_smul_right]
  simp only [← clm_pow_apply schwartzMom1D (α - 1), ← toLpCLM_apply (𝕜 := ℂ) (μ := volume),
    ← map_add, ← map_smul]

/-- **Ehrenfest commutator identity** for `continuumHamiltonian1D` and
`posOp1D` on Schwartz functions:
`-i * (⟪x φ, H φ⟫ - ⟪H φ, x φ⟫) = velocityForm1D α f ... φ φ`. -/
theorem ehrenfest_posOp1D_schwartz {α : ℕ} (hα : 1 ≤ α) {f V : ℝ → ℝ}
    (hf_temp : f.HasTemperateGrowth) (hV_temp : V.HasTemperateGrowth) (hV_nn : ∀ x, 0 ≤ V x)
    {a b : ℝ} (ha : 0 < a) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b) (φ : 𝓢(ℝ, ℂ)) :
    let hf_meas := hf_temp.1.continuous.measurable.aemeasurable
    let hV_loc := hV_temp.1.continuous.locallyIntegrable
    let H := continuumHamiltonian1D α f V hf_meas hV_loc hV_nn ha hfa hfb
    let hx_dom := schwartz_mem_posOp1D_domain φ
    let hH_dom :=
      schwartz_mem_continuumHamiltonian1D_domain (α := α) hf_temp hV_temp hV_nn ha hfa hfb φ
    (-Complex.I) * (⟪posOp1D ⟨φ.toLp 2 volume, hx_dom⟩, H ⟨φ.toLp 2 volume, hH_dom⟩⟫_ℂ -
        ⟪H ⟨φ.toLp 2 volume, hH_dom⟩, posOp1D ⟨φ.toLp 2 volume, hx_dom⟩⟫_ℂ) =
      velocityForm1D α f hf_meas ha hfa hfb
        ⟨φ.toLp 2 volume, schwartz_mem_momPow1D_domain α φ⟩
        ⟨φ.toLp 2 volume, schwartz_mem_momPow1D_domain α φ⟩ := by
  intro hf_meas hV_loc H hx_dom hH_dom
  have hSA := isSelfAdjoint_continuumHamiltonian1D α f V hf_meas hV_loc hV_nn ha hfa hfb
  have hX_sa := isSelfAdjoint_posOp1D
  let X := smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ))
  have hx_eq : posOp1D ⟨φ.toLp 2 volume, hx_dom⟩ = (X φ).toLp 2 volume := posOp1D_schwartz_apply φ
  have hH_eq : H ⟨φ.toLp 2 volume, hH_dom⟩ = (schwartzHam1D α f V φ).toLp 2 volume :=
    continuumHamiltonian1D_schwartz_apply hf_temp hV_temp hV_nn ha hfa hfb φ
  have hH_Xφ : H ⟨(X φ).toLp 2 volume,
      schwartz_mem_continuumHamiltonian1D_domain hf_temp hV_temp hV_nn ha hfa hfb (X φ)⟩ =
      (schwartzHam1D α f V (X φ)).toLp 2 volume :=
    continuumHamiltonian1D_schwartz_apply hf_temp hV_temp hV_nn ha hfa hfb (X φ)
  have hx_Hφ : posOp1D ⟨(schwartzHam1D α f V φ).toLp 2 volume,
      schwartz_mem_posOp1D_domain (schwartzHam1D α f V φ)⟩ =
      (X (schwartzHam1D α f V φ)).toLp 2 volume :=
    posOp1D_schwartz_apply (schwartzHam1D α f V φ)
  have h1 : ⟪posOp1D ⟨φ.toLp 2 volume, hx_dom⟩, H ⟨φ.toLp 2 volume, hH_dom⟩⟫_ℂ =
      ⟪φ.toLp 2 volume, (X (schwartzHam1D α f V φ)).toLp 2 volume⟫_ℂ := by
    rw [hH_eq]
    calc ⟪posOp1D ⟨φ.toLp 2 volume, hx_dom⟩, (schwartzHam1D α f V φ).toLp 2 volume⟫_ℂ
        = ⟪φ.toLp 2 volume, posOp1D ⟨(schwartzHam1D α f V φ).toLp 2 volume,
            schwartz_mem_posOp1D_domain (schwartzHam1D α f V φ)⟩⟫_ℂ :=
          hX_sa.isFormalAdjoint ⟨φ.toLp 2 volume, hx_dom⟩
            ⟨(schwartzHam1D α f V φ).toLp 2 volume, schwartz_mem_posOp1D_domain _⟩
      _ = ⟪φ.toLp 2 volume, (X (schwartzHam1D α f V φ)).toLp 2 volume⟫_ℂ := by rw [hx_Hφ]
  have h2 : ⟪H ⟨φ.toLp 2 volume, hH_dom⟩, posOp1D ⟨φ.toLp 2 volume, hx_dom⟩⟫_ℂ =
      ⟪φ.toLp 2 volume, (schwartzHam1D α f V (X φ)).toLp 2 volume⟫_ℂ := by
    rw [hx_eq]
    calc ⟪H ⟨φ.toLp 2 volume, hH_dom⟩, (X φ).toLp 2 volume⟫_ℂ
        = ⟪φ.toLp 2 volume, H ⟨(X φ).toLp 2 volume,
            schwartz_mem_continuumHamiltonian1D_domain hf_temp hV_temp hV_nn ha hfa hfb (X φ)⟩⟫_ℂ :=
          hSA.isFormalAdjoint ⟨φ.toLp 2 volume, hH_dom⟩
            ⟨(X φ).toLp 2 volume,
              schwartz_mem_continuumHamiltonian1D_domain hf_temp hV_temp hV_nn ha hfa hfb (X φ)⟩
      _ = ⟪φ.toLp 2 volume, (schwartzHam1D α f V (X φ)).toLp 2 volume⟫_ℂ := by rw [hH_Xφ]
  rw [h1, h2, velocityForm1D_schwartz_eq hα hf_temp ha hfa hfb φ φ,
    ← inner_sub_right, ← inner_smul_right,
    ← commutator_posOp1D_schwartzHam1D hα hf_temp hV_temp φ]
  simp only [← toLpCLM_apply (𝕜 := ℂ) (μ := volume), map_smul, map_sub]; rfl

/-- Low-energy time-evolved 1D velocity expectation value
`⟪ℙ_ε e^{i H t} v e^{-i H t} ℙ_ε⟫_φ = velocityForm1D α f (e^{-i H t} ℙ_ε φ, e^{-i H t} ℙ_ε φ)`
for `t : ℝ`, `0 ≤ ε`, and `φ : Lp ℂ 2 (volume : Measure ℝ)`. -/
def lowEnergyVelExp1D (α : ℕ) (f V : ℝ → ℝ)
    (hf_meas : AEMeasurable f volume) (hV_loc : LocallyIntegrable V volume)
    (hV_nn : ∀ x, 0 ≤ V x)
    {a b : ℝ} (ha : 0 < a) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b)
    {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ) (φ : Lp ℂ 2 (volume : Measure ℝ)) : ℂ :=
  let H := continuumHamiltonian1D α f V hf_meas hV_loc hV_nn ha hfa hfb
  let hH := isSelfAdjoint_continuumHamiltonian1D α f V hf_meas hV_loc hV_nn ha hfa hfb
  let hH0 := isNonnegative_continuumHamiltonian1D α f V hf_meas hV_loc hV_nn ha hfa hfb
  let ψ_t := timeEvolution H hH t (lowEnergyProj H hH ε φ)
  have hψ_dom : ψ_t ∈ (momPow1D α).domain :=
    domain_continuumHamiltonian1D_le_momPow1D
      (timeEvolution_lowEnergyProj_mem_domain hH hH0 hε φ t)
  velocityForm1D α f hf_meas ha hfa hfb ⟨ψ_t, hψ_dom⟩ ⟨ψ_t, hψ_dom⟩

private lemma lowEnergyProj_timeEvolution_lowEnergyProj_1D (α : ℕ) (f V : ℝ → ℝ)
    (hf_meas : AEMeasurable f volume) (hV_loc : LocallyIntegrable V volume)
    (hV_nn : ∀ x, 0 ≤ V x)
    {a b : ℝ} (ha : 0 < a) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b)
    (ε t : ℝ) (φ : Lp ℂ 2 (volume : Measure ℝ)) :
    let H := continuumHamiltonian1D α f V hf_meas hV_loc hV_nn ha hfa hfb
    let hH := isSelfAdjoint_continuumHamiltonian1D α f V hf_meas hV_loc hV_nn ha hfa hfb
    lowEnergyProj H hH ε (timeEvolution H hH t (lowEnergyProj H hH ε φ)) =
      timeEvolution H hH t (lowEnergyProj H hH ε φ) := by
  intro H hH
  have hcomm := congrArg (fun T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) ↦
    T (lowEnergyProj H hH ε φ)) (commute_timeEvolution_lowEnergyProj H hH t ε).eq
  change (timeEvolution H hH t) ((lowEnergyProj H hH ε) ((lowEnergyProj H hH ε) φ)) =
    (lowEnergyProj H hH ε) ((timeEvolution H hH t) ((lowEnergyProj H hH ε) φ)) at hcomm
  rw [lowEnergyProj_apply_self] at hcomm
  exact hcomm.symm

private lemma norm_sq_momPow1D_timeEvolution_lowEnergyProj_le {α : ℕ} (hα : 1 ≤ α) {n : ℕ}
    (hn : n ≤ α) (f V : ℝ → ℝ) (hf_meas : AEMeasurable f volume)
    (hV_loc : LocallyIntegrable V volume) (hV_nn : ∀ x, 0 ≤ V x)
    {a b : ℝ} (ha : 0 < a) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b)
    {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ) (φ : Lp ℂ 2 (volume : Measure ℝ)) :
    let H := continuumHamiltonian1D α f V hf_meas hV_loc hV_nn ha hfa hfb
    let hH := isSelfAdjoint_continuumHamiltonian1D α f V hf_meas hV_loc hV_nn ha hfa hfb
    let ψ_t := timeEvolution H hH t (lowEnergyProj H hH ε φ)
    let hψ_dom : ψ_t ∈ (momPow1D α).domain :=
      domain_continuumHamiltonian1D_le_momPow1D (timeEvolution_lowEnergyProj_mem_domain hH
        (isNonnegative_continuumHamiltonian1D α f V hf_meas hV_loc hV_nn ha hfa hfb) hε φ t)
    ‖momPow1D (α - n) ⟨ψ_t, momPow1D_domain_antitone (Nat.sub_le α n) hψ_dom⟩‖ ^ 2 ≤
      (ε / a) ^ (1 - (n : ℝ) / (α : ℝ)) * (⟪φ, lowEnergyProj H hH ε φ⟫_ℂ).re := by
  intro H hH ψ_t hψ_dom
  have hproj_eq := lowEnergyProj_timeEvolution_lowEnergyProj_1D α f V hf_meas hV_loc hV_nn
    ha hfa hfb ε t φ
  have h1 := norm_sq_momPow1D_sub_lowEnergyProj_le hα hn f V hf_meas hV_loc hV_nn
    ha hfa hfb hε ψ_t
  have hnorm_eq : (⟪ψ_t, lowEnergyProj H hH ε ψ_t⟫_ℂ).re =
      (⟪φ, lowEnergyProj H hH ε φ⟫_ℂ).re := by
    rw [re_inner_lowEnergyProj_self H hH ε ψ_t, hproj_eq,
      norm_timeEvolution_apply H hH t (lowEnergyProj H hH ε φ),
      re_inner_lowEnergyProj_self H hH ε φ]
  have hsub : ‖momPow1D (α - n) ⟨lowEnergyProj H hH ε ψ_t,
      momPow1D_domain_antitone (Nat.sub_le α n)
        (lowEnergyProj_continuumHamiltonian1D_mem_momPow1D α f V hf_meas hV_loc hV_nn
          ha hfa hfb hε ψ_t)⟩‖ =
      ‖momPow1D (α - n) ⟨ψ_t, momPow1D_domain_antitone (Nat.sub_le α n) hψ_dom⟩‖ := by
    congr 2; exact Subtype.ext hproj_eq
  dsimp only at h1
  rwa [hsub, hnorm_eq] at h1

private lemma re_inner_kinetic1D_timeEvolution_lowEnergyProj_le (α : ℕ) (f V : ℝ → ℝ)
    (hf_meas : AEMeasurable f volume) (hV_loc : LocallyIntegrable V volume)
    (hV_nn : ∀ x, 0 ≤ V x)
    {a b : ℝ} (ha : 0 < a) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b)
    {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ) (φ : Lp ℂ 2 (volume : Measure ℝ)) :
    let H := continuumHamiltonian1D α f V hf_meas hV_loc hV_nn ha hfa hfb
    let hH := isSelfAdjoint_continuumHamiltonian1D α f V hf_meas hV_loc hV_nn ha hfa hfb
    let ψ_t := timeEvolution H hH t (lowEnergyProj H hH ε φ)
    let hψ_dom : ψ_t ∈ (momPow1D α).domain :=
      domain_continuumHamiltonian1D_le_momPow1D (timeEvolution_lowEnergyProj_mem_domain hH
        (isNonnegative_continuumHamiltonian1D α f V hf_meas hV_loc hV_nn ha hfa hfb) hε φ t)
    (⟪momPow1D α ⟨ψ_t, hψ_dom⟩,
      l2BoundedRealMul volume f hf_meas ha.le hfa hfb (momPow1D α ⟨ψ_t, hψ_dom⟩)⟫_ℂ).re ≤
      ε * (⟪φ, lowEnergyProj H hH ε φ⟫_ℂ).re := by
  intro H hH ψ_t hψ_dom
  have hproj_eq := lowEnergyProj_timeEvolution_lowEnergyProj_1D α f V hf_meas hV_loc hV_nn
    ha hfa hfb ε t φ
  have h1 := re_inner_kinetic1D_lowEnergyProj_le α f V hf_meas hV_loc hV_nn ha hfa hfb hε ψ_t
  have hnorm_eq : (⟪ψ_t, lowEnergyProj H hH ε ψ_t⟫_ℂ).re =
      (⟪φ, lowEnergyProj H hH ε φ⟫_ℂ).re := by
    rw [re_inner_lowEnergyProj_self H hH ε ψ_t, hproj_eq,
      norm_timeEvolution_apply H hH t (lowEnergyProj H hH ε φ),
      re_inner_lowEnergyProj_self H hH ε φ]
  have hsub : (⟨lowEnergyProj H hH ε ψ_t,
      lowEnergyProj_continuumHamiltonian1D_mem_momPow1D α f V hf_meas hV_loc hV_nn
        ha hfa hfb hε ψ_t⟩ : (momPow1D α).domain) = ⟨ψ_t, hψ_dom⟩ :=
    Subtype.ext hproj_eq
  dsimp only at h1
  rwa [hsub, hnorm_eq] at h1

/-- Cross-term bound in 1D (line 262):
`‖⟪p^(α - 1) ψ_t, f · p^α ψ_t⟫‖ ≤ √(b a) * (ε / a) ^ (1 - 1 / (2 α)) * Re ⟪φ, ℙ_ε φ⟫`. -/
theorem norm_crossTerm1D_lowEnergy_le {α : ℕ} (hα : 1 ≤ α) (f V : ℝ → ℝ)
    (hf_meas : AEMeasurable f volume) (hV_loc : LocallyIntegrable V volume)
    (hV_nn : ∀ x, 0 ≤ V x)
    {a b : ℝ} (ha : 0 < a) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b)
    {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ) (φ : Lp ℂ 2 (volume : Measure ℝ)) :
    let H := continuumHamiltonian1D α f V hf_meas hV_loc hV_nn ha hfa hfb
    let hH := isSelfAdjoint_continuumHamiltonian1D α f V hf_meas hV_loc hV_nn ha hfa hfb
    let hH0 := isNonnegative_continuumHamiltonian1D α f V hf_meas hV_loc hV_nn ha hfa hfb
    let ψ_t := timeEvolution H hH t (lowEnergyProj H hH ε φ)
    let hψ_dom : ψ_t ∈ (momPow1D α).domain :=
      domain_continuumHamiltonian1D_le_momPow1D
        (timeEvolution_lowEnergyProj_mem_domain hH hH0 hε φ t)
    let hψ_sub : ψ_t ∈ (momPow1D (α - 1)).domain :=
      momPow1D_domain_antitone (Nat.sub_le α 1) hψ_dom
    ‖⟪momPow1D (α - 1) ⟨ψ_t, hψ_sub⟩,
        l2BoundedRealMul volume f hf_meas ha.le hfa hfb (momPow1D α ⟨ψ_t, hψ_dom⟩)⟫_ℂ‖ ≤
      Real.sqrt (b * a) * (ε / a) ^ (1 - 1 / (2 * (α : ℝ))) *
        (⟪φ, lowEnergyProj H hH ε φ⟫_ℂ).re := by
  intro H hH hH0 ψ_t hψ_dom hψ_sub
  set F := l2BoundedRealMul volume f hf_meas ha.le hfa hfb
  set u := momPow1D (α - 1) ⟨ψ_t, hψ_sub⟩
  set w := momPow1D α ⟨ψ_t, hψ_dom⟩
  set C := (⟪φ, lowEnergyProj H hH ε φ⟫_ℂ).re
  have hC_nn : 0 ≤ C := by
    change 0 ≤ (⟪φ, lowEnergyProj H hH ε φ⟫_ℂ).re
    rw [re_inner_lowEnergyProj_self H hH ε φ]; exact sq_nonneg _
  have hb_nn : 0 ≤ b := le_trans ha.le ((hfa 0).trans (hfb 0))
  have hcs := norm_inner_l2BoundedRealMul_le_sqrt volume f hf_meas ha.le hfa hfb u w
  have hu_le : (⟪u, F u⟫_ℂ).re ≤ b * (ε / a) ^ (1 - 1 / (α : ℝ)) * C := by
    have hbd := (re_inner_l2BoundedRealMul_bounds volume f hf_meas ha.le hfa hfb u).2
    have hmom := norm_sq_momPow1D_timeEvolution_lowEnergyProj_le hα (Nat.le_refl _ |>.trans hα)
      f V hf_meas hV_loc hV_nn ha hfa hfb hε t φ
    simpa only [Nat.cast_one, mul_assoc] using hbd.trans (mul_le_mul_of_nonneg_left hmom hb_nn)
  have hw_le : (⟪w, F w⟫_ℂ).re ≤ ε * C :=
    re_inner_kinetic1D_timeEvolution_lowEnergyProj_le α f V hf_meas hV_loc hV_nn
      ha hfa hfb hε t φ
  have hw_nn : 0 ≤ (⟪w, F w⟫_ℂ).re :=
    (mul_nonneg ha.le (sq_nonneg _)).trans
      (re_inner_l2BoundedRealMul_bounds volume f hf_meas ha.le hfa hfb w).1
  have hα_pos : (0 : ℝ) < (α : ℝ) := Nat.cast_pos.mpr (by omega)
  have hα_ge : (1 : ℝ) ≤ (α : ℝ) := Nat.one_le_cast.mpr hα
  have hprod : (⟪u, F u⟫_ℂ).re * (⟪w, F w⟫_ℂ).re ≤
      (b * a * ((ε / a) ^ (1 - 1 / (α : ℝ)) * (ε / a))) * C ^ 2 := by
    calc (⟪u, F u⟫_ℂ).re * (⟪w, F w⟫_ℂ).re
        ≤ (b * (ε / a) ^ (1 - 1 / (α : ℝ)) * C) * (ε * C) :=
          mul_le_mul hu_le hw_le hw_nn (by positivity)
      _ = (b * a * ((ε / a) ^ (1 - 1 / (α : ℝ)) * (ε / a))) * C ^ 2 := by
          field_simp [ha.ne']
  have hsqrt := hcs.trans (Real.sqrt_le_sqrt hprod)
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hC_nn] at hsqrt
  refine hsqrt.trans_eq ?_
  congr 1
  congr 1
  have hexp_ne : 1 - 1 / (2 * (α : ℝ)) ≠ 0 := by
    linarith [one_div_le_one_div_of_le two_pos (by linarith : (2 : ℝ) ≤ 2 * (α : ℝ))]
  by_cases hε0 : ε = 0
  · subst hε0
    have h01 : (0 / a) ^ (1 - 1 / (α : ℝ)) * (0 / a) = 0 := by rw [zero_div, mul_zero]
    rw [h01, Real.sqrt_zero, zero_div, Real.zero_rpow hexp_ne]
  · have hε_pos : 0 < ε := lt_of_le_of_ne hε (Ne.symm hε0)
    have hdiv_pos : 0 < ε / a := div_pos hε_pos ha
    rw [Real.sqrt_eq_rpow]
    calc ((ε / a) ^ (1 - 1 / (α : ℝ)) * (ε / a)) ^ (1 / 2 : ℝ)
        = ((ε / a) ^ (1 - 1 / (α : ℝ)) * (ε / a) ^ (1 : ℝ)) ^ (1 / 2 : ℝ) := by
          rw [Real.rpow_one]
      _ = ((ε / a) ^ (1 - 1 / (α : ℝ) + 1)) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hdiv_pos]
      _ = (ε / a) ^ ((1 - 1 / (α : ℝ) + 1) * (1 / 2)) := by
          rw [← Real.rpow_mul hdiv_pos.le]
      _ = (ε / a) ^ (1 - 1 / (2 * (α : ℝ))) := by
          congr 1; field_simp [hα_pos.ne']; ring

/-- **Headline 1D low-energy velocity bound**:
for `1 ≤ α`, `0 ≤ ε`, `t : ℝ`, and `φ : Lp ℂ 2 (volume : Measure ℝ)`,
`‖lowEnergyVelExp1D ... t φ‖ ≤ 2 α √b a^((1 - α)/(2 α)) ε^(1 - 1/(2 α)) Re ⟪φ, ℙ_ε φ⟫`. -/
theorem norm_lowEnergyVelExp1D_le {α : ℕ} (hα : 1 ≤ α) (f V : ℝ → ℝ)
    (hf_meas : AEMeasurable f volume) (hV_loc : LocallyIntegrable V volume)
    (hV_nn : ∀ x, 0 ≤ V x)
    {a b : ℝ} (ha : 0 < a) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b)
    {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ) (φ : Lp ℂ 2 (volume : Measure ℝ)) :
    let H := continuumHamiltonian1D α f V hf_meas hV_loc hV_nn ha hfa hfb
    let hH := isSelfAdjoint_continuumHamiltonian1D α f V hf_meas hV_loc hV_nn ha hfa hfb
    ‖lowEnergyVelExp1D α f V hf_meas hV_loc hV_nn ha hfa hfb hε t φ‖ ≤
      2 * (α : ℝ) * Real.sqrt b * a ^ ((1 - (α : ℝ)) / (2 * (α : ℝ))) *
        ε ^ (1 - 1 / (2 * (α : ℝ))) * (⟪φ, lowEnergyProj H hH ε φ⟫_ℂ).re := by
  intro H hH
  let hH0 := isNonnegative_continuumHamiltonian1D α f V hf_meas hV_loc hV_nn ha hfa hfb
  let ψ_t := timeEvolution H hH t (lowEnergyProj H hH ε φ)
  have hψ_dom : ψ_t ∈ (momPow1D α).domain :=
    domain_continuumHamiltonian1D_le_momPow1D
      (timeEvolution_lowEnergyProj_mem_domain hH hH0 hε φ t)
  have hψ_sub : ψ_t ∈ (momPow1D (α - 1)).domain :=
    momPow1D_domain_antitone (Nat.sub_le α 1) hψ_dom
  set F := l2BoundedRealMul volume f hf_meas ha.le hfa hfb
  set u := momPow1D (α - 1) ⟨ψ_t, hψ_sub⟩
  set w := momPow1D α ⟨ψ_t, hψ_dom⟩
  have hconj : ⟪w, F u⟫_ℂ = starRingEnd ℂ ⟪u, F w⟫_ℂ := by
    have hF_adj := ContinuousLinearMap.isSelfAdjoint_iff'.mp
      (isSelfAdjoint_l2BoundedRealMul volume f hf_meas ha.le hfa hfb)
    calc ⟪w, F u⟫_ℂ = ⟪F.adjoint w, u⟫_ℂ := (ContinuousLinearMap.adjoint_inner_left F u w).symm
      _ = ⟪F w, u⟫_ℂ := by rw [hF_adj]
      _ = starRingEnd ℂ ⟪u, F w⟫_ℂ := (inner_conj_symm _ _).symm
  have hnorm_conj : ‖⟪w, F u⟫_ℂ‖ = ‖⟪u, F w⟫_ℂ‖ := by
    rw [hconj, Complex.norm_conj]
  have hcross := norm_crossTerm1D_lowEnergy_le hα f V hf_meas hV_loc hV_nn ha hfa hfb hε t φ
  have hval : ‖lowEnergyVelExp1D α f V hf_meas hV_loc hV_nn ha hfa hfb hε t φ‖ ≤
      (α : ℝ) * (2 * (Real.sqrt (b * a) * (ε / a) ^ (1 - 1 / (2 * (α : ℝ))) *
        (⟪φ, lowEnergyProj H hH ε φ⟫_ℂ).re)) := by
    change ‖(α : ℂ) * (⟪u, F w⟫_ℂ + ⟪w, F u⟫_ℂ)‖ ≤ _
    rw [norm_mul, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg α)
    calc ‖⟪u, F w⟫_ℂ + ⟪w, F u⟫_ℂ‖
        ≤ ‖⟪u, F w⟫_ℂ‖ + ‖⟪w, F u⟫_ℂ‖ := norm_add_le _ _
      _ = 2 * ‖⟪u, F w⟫_ℂ‖ := by rw [hnorm_conj]; ring
      _ ≤ 2 * (Real.sqrt (b * a) * (ε / a) ^ (1 - 1 / (2 * (α : ℝ))) *
          (⟪φ, lowEnergyProj H hH ε φ⟫_ℂ).re) :=
          mul_le_mul_of_nonneg_left hcross zero_le_two
  refine hval.trans_eq ?_
  have hb_nn : 0 ≤ b := le_trans ha.le ((hfa 0).trans (hfb 0))
  have hα_pos : (0 : ℝ) < (α : ℝ) := Nat.cast_pos.mpr (by omega)
  have hα_ge : (1 : ℝ) ≤ (α : ℝ) := Nat.one_le_cast.mpr hα
  have hid' : Real.sqrt (b * a) * (ε / a) ^ (1 - 1 / (2 * (α : ℝ))) =
      Real.sqrt b * a ^ ((1 - (α : ℝ)) / (2 * (α : ℝ))) * ε ^ (1 - 1 / (2 * (α : ℝ))) := by
    have hexp_ne : 1 - 1 / (2 * (α : ℝ)) ≠ 0 := by
      linarith [one_div_le_one_div_of_le two_pos (by linarith : (2 : ℝ) ≤ 2 * (α : ℝ))]
    by_cases hε0 : ε = 0
    · subst hε0
      rw [zero_div, Real.zero_rpow hexp_ne, mul_zero, mul_zero]
    · rw [Real.sqrt_mul hb_nn, Real.div_rpow hε ha.le]
      have ha_pow : Real.sqrt a * a ^ (-(1 - 1 / (2 * (α : ℝ)))) =
          a ^ ((1 - (α : ℝ)) / (2 * (α : ℝ))) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add ha]
        congr 1; field_simp [hα_pos.ne']; ring
      calc Real.sqrt b * Real.sqrt a *
            (ε ^ (1 - 1 / (2 * (α : ℝ))) / a ^ (1 - 1 / (2 * (α : ℝ))))
          = Real.sqrt b * (Real.sqrt a * a ^ (-(1 - 1 / (2 * (α : ℝ))))) *
              ε ^ (1 - 1 / (2 * (α : ℝ))) := by
              rw [div_eq_mul_inv, ← Real.rpow_neg ha.le]; ring
        _ = Real.sqrt b * a ^ ((1 - (α : ℝ)) / (2 * (α : ℝ))) *
              ε ^ (1 - 1 / (2 * (α : ℝ))) := by rw [ha_pow]
  rw [hid']
  ring

/-- Divergence of the continuum butterfly-velocity prefactor as `a → 0⁺` for `α ≥ 2`
(`main.tex` lines 271–272). -/
theorem tendsto_continuum_velocity_prefactor_atTop_of_two_le {α : ℕ} (hα : 2 ≤ α)
    {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    Tendsto (fun a : ℝ ↦ 2 * (α : ℝ) * Real.sqrt b *
        a ^ ((1 - (α : ℝ)) / (2 * (α : ℝ))) * ε ^ (1 - 1 / (2 * (α : ℝ))))
      (𝓝[>] 0) atTop := by
  have hα_pos : (0 : ℝ) < (α : ℝ) := Nat.cast_pos.mpr (by omega)
  have hα_gt : (1 : ℝ) < (α : ℝ) := Nat.one_lt_cast.mpr (by omega)
  have hexp_neg : (1 - (α : ℝ)) / (2 * (α : ℝ)) < 0 :=
    div_neg_of_neg_of_pos (sub_neg.mpr hα_gt) (by positivity)
  have hlim_a : Tendsto (fun a : ℝ ↦ a ^ ((1 - (α : ℝ)) / (2 * (α : ℝ)))) (𝓝[>] 0) atTop :=
    tendsto_rpow_neg_nhdsGT_zero hexp_neg
  have hC_pos : 0 < 2 * (α : ℝ) * Real.sqrt b * ε ^ (1 - 1 / (2 * (α : ℝ))) := by
    positivity
  have hfun : (fun a : ℝ ↦ 2 * (α : ℝ) * Real.sqrt b *
      a ^ ((1 - (α : ℝ)) / (2 * (α : ℝ))) * ε ^ (1 - 1 / (2 * (α : ℝ)))) =
      fun a : ℝ ↦ (2 * (α : ℝ) * Real.sqrt b * ε ^ (1 - 1 / (2 * (α : ℝ)))) *
        a ^ ((1 - (α : ℝ)) / (2 * (α : ℝ))) := by
    ext a; ring
  rw [hfun]
  exact hlim_a.const_mul_atTop hC_pos

/-- Wavepacket propagation time lower bound from velocity bound (`main.tex` line 274):
if `x' = v` with `|v(t)| ≤ vmax` and `0 < vmax`, then moving distance `L ≤ |x T - x 0|` requires
`|T| ≥ L / vmax`. -/
theorem propagation_time_lower_bound_of_deriv_le (x v : ℝ → ℝ)
    (hx : ∀ t, HasDerivAt x (v t) t) {vmax L : ℝ} (hv : ∀ t, |v t| ≤ vmax)
    (hvmax : 0 < vmax) {T : ℝ} (hL : L ≤ |x T - x 0|) :
    L / vmax ≤ |T| := by
  have hdiff : Differentiable ℝ x := fun t ↦ (hx t).differentiableAt
  have hderiv : ∀ t, deriv x t = v t := fun t ↦ (hx t).deriv
  have hupper : ∀ t, deriv x t ≤ vmax := fun t ↦ by
    rw [hderiv]; exact (le_abs_self _).trans (hv t)
  have hlower : ∀ t, -vmax ≤ deriv x t := fun t ↦ by
    rw [hderiv]; linarith [neg_abs_le (v t), hv t]
  have hLip : |x T - x 0| ≤ vmax * |T| := by
    rcases le_total 0 T with hT | hT
    · have h1 := image_sub_le_mul_sub_of_deriv_le hdiff hupper hT
      have h2 := mul_sub_le_image_sub_of_le_deriv hdiff hlower hT
      rw [sub_zero] at h1 h2
      rw [abs_of_nonneg hT]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have h1 := image_sub_le_mul_sub_of_deriv_le hdiff hupper hT
      have h2 := mul_sub_le_image_sub_of_le_deriv hdiff hlower hT
      rw [zero_sub] at h1 h2
      rw [abs_of_nonpos hT]
      have h1' : -(x T - x 0) ≤ vmax * (-T) := by linarith
      have h2' : -(vmax * (-T)) ≤ -(x T - x 0) := by linarith
      rw [← abs_neg (x T - x 0)]
      exact abs_le.mpr ⟨h2', h1'⟩
  rw [div_le_iff₀ hvmax]
  exact hL.trans (by linarith)

/-- Markov spatial tail bound in 1D (`main.tex` line 274): for `ψ : L²(ℝ)`, `x₀ : ℝ`, `0 < L`,
if `|x - x₀| * ‖ψ(x)‖²` is integrable, then the weighted probability measure of
`{x | L ≤ |x - x₀|}` is at most `(∫ x, |x - x₀| * ‖ψ(x)‖²) / L`. -/
theorem markov_spatial_tail_bound_1D (ψ : Lp ℂ 2 (volume : Measure ℝ)) (x₀ : ℝ) {L : ℝ}
    (hL : 0 < L)
    (hint : Integrable (fun x : ℝ ↦ |x - x₀| * ‖(ψ : ℝ → ℂ) x‖ ^ 2) volume) :
    ((volume : Measure ℝ).withDensity (fun x ↦ ENNReal.ofReal (‖(ψ : ℝ → ℂ) x‖ ^ 2))).real
        {x : ℝ | L ≤ |x - x₀|} ≤
      (∫ x : ℝ, |x - x₀| * ‖(ψ : ℝ → ℂ) x‖ ^ 2) / L := by
  let ν : Measure ℝ :=
    (volume : Measure ℝ).withDensity (fun x ↦ ENNReal.ofReal (‖(ψ : ℝ → ℂ) x‖ ^ 2))
  have hdens_meas : AEMeasurable (fun x : ℝ ↦ ENNReal.ofReal (‖(ψ : ℝ → ℂ) x‖ ^ 2)) volume :=
    ((Lp.aestronglyMeasurable ψ).norm.pow 2).aemeasurable.ennreal_ofReal
  have hint_ν : Integrable (fun x : ℝ ↦ |x - x₀|) ν := by
    rw [integrable_withDensity_iff_integrable_smul₀' hdens_meas
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine hint.congr (Eventually.of_forall fun x ↦ ?_)
    change |x - x₀| * ‖(ψ : ℝ → ℂ) x‖ ^ 2 =
      (ENNReal.ofReal (‖(ψ : ℝ → ℂ) x‖ ^ 2)).toReal • |x - x₀|
    rw [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, mul_comm]
  have hint_eq : ∫ x : ℝ, |x - x₀| ∂ν = ∫ x : ℝ, |x - x₀| * ‖(ψ : ℝ → ℂ) x‖ ^ 2 := by
    rw [integral_withDensity_eq_integral_toReal_smul₀ hdens_meas
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    change (ENNReal.ofReal (‖(ψ : ℝ → ℂ) x‖ ^ 2)).toReal • |x - x₀| =
      |x - x₀| * ‖(ψ : ℝ → ℂ) x‖ ^ 2
    rw [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, mul_comm]
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := ν)
    (Eventually.of_forall fun x ↦ abs_nonneg (x - x₀)) hint_ν L
  rw [hint_eq, mul_comm] at hmarkov
  exact (le_div_iff₀ hL).mpr hmarkov

end VelocityAndEhrenfest1D

end OneDimensional

/-! ### 2. Gaussian Temperate-Growth Helpers and 1D Intended-Domain Witness -/

section NonVacuity1D

/-- The standard real Gaussian `x ↦ exp(-‖x‖²)` on `ℝ` has temperate growth. -/
lemma hasTemperateGrowth_gaussianReal :
    (fun x : ℝ ↦ Real.exp (-‖x‖ ^ 2)).HasTemperateGrowth := by
  have h1 : (fun x : ℝ ↦ Real.exp (-‖x‖ ^ 2)) =
      fun x : ℝ ↦ ((SchwartzMap.gaussian (V := ℝ) (b := (1 : ℂ)) (by norm_num) x).re) := by
    ext x
    rw [SchwartzMap.gaussian_apply, neg_one_mul, ← Complex.ofReal_pow, ← Complex.ofReal_neg]
    exact (Complex.exp_ofReal_re (-‖x‖ ^ 2)).symm
  rw [h1]
  exact Complex.reCLM.hasTemperateGrowth.comp
    (SchwartzMap.gaussian (V := ℝ) (b := (1 : ℂ)) (by norm_num)).hasTemperateGrowth

/-- The standard real Gaussian `x ↦ exp(-‖x‖²)` on `EuclideanSpace ℝ (Fin d)` has temperate
growth. -/
lemma hasTemperateGrowth_gaussianEucl (d : ℕ) :
    (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-‖x‖ ^ 2)).HasTemperateGrowth := by
  have h1 : (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-‖x‖ ^ 2)) =
      fun x ↦ ((SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin d))
        (b := (1 : ℂ)) (by norm_num) x).re) := by
    ext x
    rw [SchwartzMap.gaussian_apply, neg_one_mul, ← Complex.ofReal_pow, ← Complex.ofReal_neg]
    exact (Complex.exp_ofReal_re (-‖x‖ ^ 2)).symm
  rw [h1]
  exact Complex.reCLM.hasTemperateGrowth.comp
    (SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin d))
      (b := (1 : ℂ)) (by norm_num)).hasTemperateGrowth

/-- The `L²` class of the standard Schwartz Gaussian `x ↦ exp(-‖x‖²)` is nonzero on any
finite-dimensional real inner product space `E`. -/
lemma schwartz_gaussian_toLp_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    (SchwartzMap.gaussian (V := E) (b := (1 : ℂ)) (by norm_num)).toLp 2 (volume : Measure E) ≠
      0 := by
  intro h0
  have hzero : SchwartzMap.gaussian (V := E) (b := (1 : ℂ)) (by norm_num) = 0 := by
    apply SchwartzMap.injective_toLp 2 (volume : Measure E)
    simpa only [← toLpCLM_apply (𝕜 := ℂ) (μ := volume), map_zero] using h0
  have hat0 := congrArg (fun ψ : 𝓢(E, ℂ) ↦ ψ 0) hzero
  simp only [SchwartzMap.gaussian_apply, norm_zero, zero_apply] at hat0
  have h1 : Complex.exp (-(1 : ℂ) * ((0 : ℝ) : ℂ) ^ 2) = 1 := by simp
  rw [h1] at hat0
  exact one_ne_zero hat0

/-- Concrete intended-domain non-vacuity witness in 1D (`α = 2`, non-constant `f(x) = 1 + e^{-x²}`,
nonzero `V(x) = e^{-x²}`): `H` admits a nonzero low-energy state satisfying the headline bound
`norm_lowEnergyVelExp1D_le`. -/
theorem exists_continuum1D_witness :
    let f : ℝ → ℝ := fun x ↦ 1 + Real.exp (-‖x‖ ^ 2)
    let V : ℝ → ℝ := fun x ↦ Real.exp (-‖x‖ ^ 2)
    let hf_meas : AEMeasurable f volume :=
      ((Function.HasTemperateGrowth.const 1).add
        hasTemperateGrowth_gaussianReal).1.continuous.measurable.aemeasurable
    let hV_loc : LocallyIntegrable V volume :=
      hasTemperateGrowth_gaussianReal.1.continuous.locallyIntegrable
    have hV_nn : ∀ x, 0 ≤ V x := fun x ↦ Real.exp_nonneg _
    have hfa : ∀ x, (1 : ℝ) ≤ f x := fun x ↦ le_add_of_nonneg_right (Real.exp_nonneg _)
    have hfb : ∀ x, f x ≤ 2 := fun x ↦ by
      have hle : Real.exp (-‖x‖ ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x‖])
      linarith
    let H := continuumHamiltonian1D 2 f V hf_meas hV_loc hV_nn zero_lt_one hfa hfb
    let hH :=
      isSelfAdjoint_continuumHamiltonian1D 2 f V hf_meas hV_loc hV_nn zero_lt_one hfa hfb
    ∃ (ε : ℝ) (hε : 0 < ε) (ψ : Lp ℂ 2 (volume : Measure ℝ)),
      ψ ≠ 0 ∧ lowEnergyProj H hH ε ψ = ψ ∧
        ∀ t : ℝ,
          ‖lowEnergyVelExp1D 2 f V hf_meas hV_loc hV_nn zero_lt_one hfa hfb hε.le t ψ‖ ≤
            2 * 2 * Real.sqrt 2 * (1 : ℝ) ^ ((1 - (2 : ℝ)) / (2 * 2)) *
              ε ^ (1 - 1 / ((2 : ℝ) * 2)) * (⟪ψ, lowEnergyProj H hH ε ψ⟫_ℂ).re := by
  let f : ℝ → ℝ := fun x ↦ 1 + Real.exp (-‖x‖ ^ 2)
  let V : ℝ → ℝ := fun x ↦ Real.exp (-‖x‖ ^ 2)
  have hf_temp : f.HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const 1).add hasTemperateGrowth_gaussianReal
  have hV_temp : V.HasTemperateGrowth := hasTemperateGrowth_gaussianReal
  have hf_meas : AEMeasurable f volume := hf_temp.1.continuous.measurable.aemeasurable
  have hV_loc : LocallyIntegrable V volume := hV_temp.1.continuous.locallyIntegrable
  have hfa : ∀ x, (1 : ℝ) ≤ f x := fun x ↦ le_add_of_nonneg_right (Real.exp_nonneg _)
  have hfb : ∀ x, f x ≤ 2 := fun x ↦ by
    have hle : Real.exp (-‖x‖ ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x‖])
    linarith
  have hV_nn : ∀ x, 0 ≤ V x := fun x ↦ Real.exp_nonneg _
  let H := continuumHamiltonian1D 2 f V hf_meas hV_loc hV_nn zero_lt_one hfa hfb
  let hH := isSelfAdjoint_continuumHamiltonian1D 2 f V hf_meas hV_loc hV_nn zero_lt_one hfa hfb
  let φ₀ : 𝓢(ℝ, ℂ) := SchwartzMap.gaussian (b := (1 : ℂ)) (by norm_num)
  let u₀ : Lp ℂ 2 (volume : Measure ℝ) := φ₀.toLp 2 volume
  have hu₀_ne : u₀ ≠ 0 := schwartz_gaussian_toLp_ne_zero
  have hu₀_dom : u₀ ∈ H.domain :=
    schwartz_mem_continuumHamiltonian1D_domain hf_temp hV_temp hV_nn zero_lt_one hfa hfb φ₀
  let ε : ℝ := max ((⟪u₀, H ⟨u₀, hu₀_dom⟩⟫_ℂ).re / ‖u₀‖ ^ 2 + 1) 1
  have hε : 0 < ε := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hlt : (⟪u₀, H ⟨u₀, hu₀_dom⟩⟫_ℂ).re < ε * ‖u₀‖ ^ 2 := by
    have hn_pos : 0 < ‖u₀‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu₀_ne)
    have h1 : (⟪u₀, H ⟨u₀, hu₀_dom⟩⟫_ℂ).re / ‖u₀‖ ^ 2 < ε :=
      lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)
    exact (div_lt_iff₀ hn_pos).mp h1
  let ψ := lowEnergyProj H hH ε u₀
  have hψ_ne : ψ ≠ 0 := lowEnergyProj_ne_zero_of_re_inner_lt hH ⟨u₀, hu₀_dom⟩ hlt
  refine ⟨ε, hε, ψ, hψ_ne, lowEnergyProj_apply_self H hH ε u₀, fun t ↦ ?_⟩
  exact norm_lowEnergyVelExp1D_le (α := 2) (by omega) f V hf_meas hV_loc hV_nn
    zero_lt_one hfa hfb hε.le t ψ

end NonVacuity1D

end Papers.arxiv_2310_02856

end
