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

public import Papers.arxiv_2302_13772.ConeGeometry

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Analysis.Convolution.Young

/-!
# Special Products of Distributions in Cone-Supported Sobolev Spaces

This module formalizes Section 5 (*Special products of distributions*) of Heiko Gimperlein and
Michael Oberguggenberger, *"Solutions to semilinear wave equations of very low regularity"*
(`arXiv:2302.13772`):

* **Proposition `\ref{prop:product}`** (`prop_product_part_a`, `prop_product_part_b`,
  `prop_product`): bilinear Fourier-product estimates on `H^s_Γ(E)` for any closed, acute, convex
  cone `Γ : ProperCone ℝ E` in a finite-dimensional real inner product space `E`:
  * **(a)** for `s₁ ≤ 0`, `s₂ ≤ n / 2`, and `σ < -n / 2 + s₁ + s₂`,
    `‖f · g‖_{H^σ} ≤ C ‖f‖_{H^{s₁}} ‖g‖_{H^{s₂}}`;
  * **(b)** for `s₁ ≥ 0`, `s₂ ∈ ℝ`, `σ ≤ s₁`, and `σ < -n / 2 + s₂`,
    `‖f · g‖_{H^σ} ≤ C ‖f‖_{H^{s₁}} ‖g‖_{H^{s₂}}`.
* **Fractional Sobolev algebra regime (`s > n / 2`)** (`prop_product_gt_half_dim`):
  for `s > n / 2`, `H^s_Γ(E)` is closed under the Fourier product with
  `‖f · g‖_{H^s} ≤ C ‖f‖_{H^s} ‖g‖_{H^s}`.
* **Remark `\ref{rem:IntegerPowers}`** (`coneFourierPow`, `rem_integerPowers_nonpos`,
  `rem_integerPowers_pos_le_half_dim`, `rem_integerPowers_half_dim`,
  `rem_integerPowers_gt_half_dim`): Sobolev regularity and norm bounds `‖u^p‖_{H^σ} ≤ C ‖u‖_{H^s}^p`
  for all integer powers `p ≥ 1` across the regimes `s ≤ 0`, `0 < s ≤ n / 2`, `s = n / 2`, and
  `s > n / 2`.
* **Remark `\ref{rem:stosminus1}`** (`rem_stosminus1`): in space dimension `n = 1`, for `(p, s)`
  in the admissible low-regularity range `\eqref{eq:rangesPS}` (`LowRegularityAdmissible p s`),
  `u ∈ H^s_Γ(ℝ)` implies `u^p ∈ H^{s - 1}_Γ(ℝ)` with `‖u^p‖_{H^{s - 1}} ≤ C ‖u‖_{H^s}^p`.
-/

@[expose] public section

noncomputable section

open Complex Filter FourierTransform MeasureTheory Set TopologicalSpace
open scoped BesselPotentialSpace ContDiff Convolution Distributions ENNReal FourierTransform NNReal
  RealInnerProductSpace SchwartzMap Topology

namespace Papers.arxiv_2302_13772

private theorem japaneseBracket_continuous {E : Type*} [SeminormedAddCommGroup E] :
    Continuous (japaneseBracket : E → ℝ) :=
  continuous_japaneseBracket

section ProductBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- If `F, G : E → ℂ` vanish a.e. outside a closed convex cone `Γ : ProperCone ℝ E`, then their
pointwise convolution vanishes everywhere outside `Γ`. -/
theorem conv_eq_zero_of_notMem_cone {Γ : ProperCone ℝ E} {F G : E → ℂ}
    (hF : ∀ᵐ ξ ∂volume, ξ ∉ (Γ : Set E) → F ξ = 0)
    (hG : ∀ᵐ η ∂volume, η ∉ (Γ : Set E) → G η = 0)
    {ξ : E} (hξ : ξ ∉ (Γ : Set E)) :
    (∫ η : E, F (ξ - η) * G η) = 0 := by
  have hae_zero : (fun η : E ↦ F (ξ - η) * G η) =ᵐ[volume] 0 := by
    have hF_shift : ∀ᵐ η ∂volume, ξ - η ∉ (Γ : Set E) → F (ξ - η) = 0 :=
      (Measure.measurePreserving_sub_left volume ξ).quasiMeasurePreserving.ae hF
    filter_upwards [hF_shift, hG] with η hFη hGη
    by_cases hηΓ : η ∈ (Γ : Set E)
    · have hsubΓ : ξ - η ∉ (Γ : Set E) := by
        intro hmem
        have hsum : (ξ - η) + η ∈ (Γ : Set E) := Γ.add_mem hmem hηΓ
        rw [sub_add_cancel] at hsum
        exact hξ hsum
      simp [hFη hsubΓ]
    · simp [hGη hηΓ]
  rw [integral_congr_ae hae_zero]
  simp

private theorem ae_eq_zero_of_notMem_cone_of_mem_coneSobolevSpace
    {Γ : ProperCone ℝ E} {s : ℝ} (f : ConeSobolevSpace E Γ s) :
    ∀ᵐ ξ ∂volume, ξ ∉ (Γ : Set E) → (fourierWeightLp f.1 : E → ℂ) ξ = 0 := by
  have hsupp : Distribution.dsupport (fourierWeightLp f.1 : 𝓢'(E, ℂ)) ⊆ (Γ : Set E) := by
    rw [dsupport_fourierWeightLp_eq]
    exact f.2
  have hvan : Distribution.IsVanishingOn (fourierWeightLp f.1 : 𝓢'(E, ℂ)) (Γ : Set E)ᶜ :=
    fun φ hφ ↦ (tempered_isVanishingOn_compl_dsupport _) φ
      (hφ.trans (compl_subset_compl.mpr hsupp))
  refine Γ.isClosed.isOpen_compl.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (((Lp.memLp (fourierWeightLp f.1)).locallyIntegrable (by norm_num)).locallyIntegrableOn _)
    fun ψ hψ hψc hψ_supp ↦ ?_
  let ψs : 𝓢(E, ℂ) :=
    (hψc.comp_left rfl).toSchwartzMap (by fun_prop : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ ψ))
  have hψs_supp : tsupport (ψs : E → ℂ) ⊆ (Γ : Set E)ᶜ := by
    have hsupp_eq : Function.support (ψs : E → ℂ) = Function.support ψ := by
      ext x
      simp [ψs]
    simpa only [tsupport, hsupp_eq] using hψ_supp
  have hpair := hvan ψs hψs_supp
  change (fourierWeightLp f.1 : 𝓢'(E, ℂ)) ψs = 0 at hpair
  rw [MeasureTheory.Lp.toTemperedDistribution_apply] at hpair
  refine Eq.trans ?_ hpair
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  simp [ψs, smul_eq_mul, Complex.real_smul]

private theorem isPolyLocInt_mul_japaneseBracket_rpow {g : E → ℂ} (hg : IsPolyLocInt g) (r : ℝ) :
    IsPolyLocInt (fun x : E ↦ (((japaneseBracket x ^ r : ℝ) : ℂ)) * g x) := by
  have hc : Continuous (fun x : E ↦ (((japaneseBracket x ^ r : ℝ) : ℂ))) :=
    Complex.continuous_ofReal.comp
      (Continuous.rpow_const japaneseBracket_continuous
        (fun _ ↦ Or.inl (japaneseBracket_pos _).ne'))
  refine ⟨hc.aestronglyMeasurable.mul hg.1, ?_⟩
  obtain ⟨N, hint⟩ := hg.2
  let M : ℕ := N + max 0 ⌈r⌉₊
  have hc2 : Continuous (fun x : E ↦ japaneseBracket x ^ (-(M : ℝ))) :=
    Continuous.rpow_const japaneseBracket_continuous
      (fun _ ↦ Or.inl (japaneseBracket_pos _).ne')
  refine ⟨M, hint.mono' ((hc.aestronglyMeasurable.mul hg.1).norm.mul hc2.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ ?_)⟩
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
    (Real.rpow_nonneg (japaneseBracket_pos x).le _)),
    norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (japaneseBracket_pos x).le _),
    mul_comm (japaneseBracket x ^ r) ‖g x‖, mul_assoc,
    ← Real.rpow_add (japaneseBracket_pos x)]
  have hexp : r + -(M : ℝ) ≤ -(N : ℝ) := by
    have hr : r ≤ (max 0 ⌈r⌉₊ : ℕ) :=
      (Nat.le_ceil r).trans (Nat.cast_le.mpr (le_max_right 0 ⌈r⌉₊))
    dsimp only [M]
    rw [Nat.cast_add, neg_add]
    linarith
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (one_le_japaneseBracket x) hexp) (norm_nonneg _)

private theorem bracket_rpow_ratio_bound {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (r : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hlow : c₁ * x ≤ y) (hhigh : y ≤ c₂ * x) :
    x ^ r ≤ max (c₁ ^ (-r)) (c₂ ^ (-r)) * y ^ r := by
  by_cases hr : 0 ≤ r
  · have h1 := Real.rpow_le_rpow (by positivity) hlow hr
    rw [Real.mul_rpow hc₁.le hx.le] at h1
    have hinv : x ^ r ≤ c₁ ^ (-r) * y ^ r := by
      rw [Real.rpow_neg hc₁.le, inv_mul_eq_div, le_div_iff₀' (Real.rpow_pos_of_pos hc₁ _)]
      exact h1
    exact hinv.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hy.le _))
  · push Not at hr
    have h1 := Real.rpow_le_rpow_of_nonpos hy hhigh hr.le
    rw [Real.mul_rpow hc₂.le hx.le] at h1
    have hinv : x ^ r ≤ c₂ ^ (-r) * y ^ r := by
      rw [Real.rpow_neg hc₂.le, inv_mul_eq_div, le_div_iff₀' (Real.rpow_pos_of_pos hc₂ _)]
      exact h1
    exact hinv.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hy.le _))

private theorem real_sqrt_integral_norm_sq_eq_norm (f : Lp ℂ 2 (volume : Measure E)) :
    Real.sqrt (∫ x : E, ‖(f : E → ℂ) x‖ ^ 2) = ‖f‖ := by
  have he := (Lp.memLp f).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
  rw [ENNReal.toReal_ofNat] at he
  rw [Lp.norm_def, he, ENNReal.toReal_ofReal (by positivity)]
  simp [Real.sqrt_eq_rpow]

private theorem l2_inner_le_sqrt_mul_sqrt {Ψ w : E → ℝ} (hΨ : MemLp Ψ 2 volume)
    (hw : MemLp w 2 volume) (hΨ_nn : ∀ x, 0 ≤ Ψ x) (hw_nn : ∀ x, 0 ≤ w x) :
    ∫ x : E, Ψ x * w x ≤ Real.sqrt (∫ x : E, Ψ x ^ 2) * Real.sqrt (∫ x : E, w x ^ 2) := by
  have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
    (⟨by norm_num, by norm_num, by norm_num⟩ : Real.HolderConjugate 2 2)
    (Filter.Eventually.of_forall hΨ_nn) (Filter.Eventually.of_forall hw_nn)
    (by simpa using hΨ) (by simpa using hw)
  simpa [Real.sqrt_eq_rpow, Real.rpow_two] using hcs

private theorem exists_fourierProduct_of_weighted_bound
    {Γ : ProperCone ℝ E} {s₁ s₂ σ C : ℝ} (hC : 0 < C)
    (hbound : ∀ (f : ConeSobolevSpace E Γ s₁) (g : ConeSobolevSpace E Γ s₂),
      let F : E → ℂ := fun ξ ↦
        (((japaneseBracket ξ ^ (-s₁) : ℝ) : ℂ)) * (fourierWeightLp f.1 : E → ℂ) ξ
      let G : E → ℂ := fun η ↦
        (((japaneseBracket η ^ (-s₂) : ℝ) : ℂ)) * (fourierWeightLp g.1 : E → ℂ) η
      (∀ ξ : E, Integrable (fun η : E ↦ F (ξ - η) * G η) volume) ∧
      MemLp (fun ξ : E ↦
        (((japaneseBracket ξ ^ σ : ℝ) : ℂ)) * (∫ η : E, F (ξ - η) * G η)) 2 volume ∧
      eLpNorm (fun ξ : E ↦
        (((japaneseBracket ξ ^ σ : ℝ) : ℂ)) * (∫ η : E, F (ξ - η) * G η)) 2 volume ≤
        ENNReal.ofReal (C * ‖f‖ * ‖g‖))
    (f : ConeSobolevSpace E Γ s₁) (g : ConeSobolevSpace E Γ s₂) :
    HasFourierProduct (f.1 : 𝓢'(E, ℂ)) (g.1 : 𝓢'(E, ℂ))
        (fourierProduct (f.1 : 𝓢'(E, ℂ)) (g.1 : 𝓢'(E, ℂ))) ∧
      ∃ (w_sob : ConeSobolevSpace E Γ σ),
        (w_sob.1 : 𝓢'(E, ℂ)) = fourierProduct (f.1 : 𝓢'(E, ℂ)) (g.1 : 𝓢'(E, ℂ)) ∧
          ‖w_sob‖ ≤ C * ‖f‖ * ‖g‖ := by
  obtain ⟨hint_ξ, hmemLp_w, hnorm_w⟩ := hbound f g
  dsimp only at hint_ξ hmemLp_w hnorm_w
  let F : E → ℂ := fun ξ ↦
    (((japaneseBracket ξ ^ (-s₁) : ℝ) : ℂ)) * (fourierWeightLp f.1 : E → ℂ) ξ
  let G : E → ℂ := fun η ↦
    (((japaneseBracket η ^ (-s₂) : ℝ) : ℂ)) * (fourierWeightLp g.1 : E → ℂ) η
  let H_conv : E → ℂ := fun ξ ↦ ∫ η : E, F (ξ - η) * G η
  let W_conv : E → ℂ := fun ξ ↦ (((japaneseBracket ξ ^ σ : ℝ) : ℂ)) * H_conv ξ
  have hF_poly : IsPolyLocInt F :=
    isPolyLocInt_mul_japaneseBracket_rpow
      (isPolyLocInt_of_memLp (by norm_num) le_rfl (Lp.memLp (fourierWeightLp f.1))) (-s₁)
  have hG_poly : IsPolyLocInt G :=
    isPolyLocInt_mul_japaneseBracket_rpow
      (isPolyLocInt_of_memLp (by norm_num) le_rfl (Lp.memLp (fourierWeightLp g.1))) (-s₂)
  have hH_memLp_poly : IsPolyLocInt H_conv := by
    have heq : H_conv = fun ξ : E ↦ (((japaneseBracket ξ ^ (-σ) : ℝ) : ℂ)) * W_conv ξ := by
      ext ξ
      dsimp [W_conv]
      rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add (japaneseBracket_pos _),
        neg_add_cancel, Real.rpow_zero, Complex.ofReal_one, one_mul]
    rw [heq]
    exact isPolyLocInt_mul_japaneseBracket_rpow
      (isPolyLocInt_of_memLp (by norm_num) le_rfl hmemLp_w) (-σ)
  let w : 𝓢'(E, ℂ) := (fourierEquiv ℂ (𝓢'(E, ℂ))).symm (temperedOfPolyLocInt H_conv hH_memLp_poly)
  have h𝓕f : FourierTransform.fourier (f.1 : 𝓢'(E, ℂ)) = temperedOfPolyLocInt F hF_poly := by
    have h1 := fourierWeightLp_toTemperedDistribution f.1
    have htemp_neg :
        (fun ξ : E ↦ (((japaneseBracket ξ ^ (-s₁) : ℝ) : ℂ))).HasTemperateGrowth := by
      have heq : (fun ξ : E ↦ (((japaneseBracket ξ ^ (-s₁) : ℝ) : ℂ))) =
          fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ ((-s₁) / 2) : ℝ) : ℂ) := by
        ext ξ; rw [japaneseBracket_rpow_eq]
      rw [heq]; fun_prop
    have hmul : TemperedDistribution.smulLeftCLM ℂ
        (fun ξ : E ↦ (((japaneseBracket ξ ^ (-s₁) : ℝ) : ℂ)))
        (TemperedDistribution.smulLeftCLM ℂ
          (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s₁ / 2) : ℝ) : ℂ))
          (FourierTransform.fourier (f.1 : 𝓢'(E, ℂ)))) =
        FourierTransform.fourier (f.1 : 𝓢'(E, ℂ)) := by
      rw [TemperedDistribution.smulLeftCLM_smulLeftCLM_apply (by fun_prop) htemp_neg]
      have heq1 : ((fun ξ : E ↦ (((japaneseBracket ξ ^ (-s₁) : ℝ) : ℂ))) *
          fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s₁ / 2) : ℝ) : ℂ)) = 1 := by
        ext ξ
        simp only [Pi.mul_apply, Pi.one_apply, japaneseBracket_rpow_eq]
        norm_cast
        have hexp : -s₁ / 2 + s₁ / 2 = 0 := by ring
        rw [← Real.rpow_add (by positivity), hexp, Real.rpow_zero]
      rw [mul_comm] at heq1
      rw [heq1]
      ext ψ
      rw [TemperedDistribution.smulLeftCLM_apply_apply]
      congr 1
      ext x
      change ((SchwartzMap.smulLeftCLM ℂ (fun _ : E ↦ (1 : ℂ))) ψ) x = ψ x
      rw [SchwartzMap.smulLeftCLM_apply_apply (Function.HasTemperateGrowth.const (1 : ℂ))]
      simp
    rw [← hmul, ← h1]
    ext φ
    rw [TemperedDistribution.smulLeftCLM_apply_apply, MeasureTheory.Lp.toTemperedDistribution_apply,
      temperedOfPolyLocInt_apply]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp [F]
    rw [SchwartzMap.smulLeftCLM_apply_apply htemp_neg]
    ring
  have h𝓕g : FourierTransform.fourier (g.1 : 𝓢'(E, ℂ)) = temperedOfPolyLocInt G hG_poly := by
    have h1 := fourierWeightLp_toTemperedDistribution g.1
    have htemp_neg :
        (fun η : E ↦ (((japaneseBracket η ^ (-s₂) : ℝ) : ℂ))).HasTemperateGrowth := by
      have heq : (fun η : E ↦ (((japaneseBracket η ^ (-s₂) : ℝ) : ℂ))) =
          fun η : E ↦ (((1 + ‖η‖ ^ 2) ^ ((-s₂) / 2) : ℝ) : ℂ) := by
        ext η; rw [japaneseBracket_rpow_eq]
      rw [heq]; fun_prop
    have hmul : TemperedDistribution.smulLeftCLM ℂ
        (fun η : E ↦ (((japaneseBracket η ^ (-s₂) : ℝ) : ℂ)))
        (TemperedDistribution.smulLeftCLM ℂ
          (fun η : E ↦ (((1 + ‖η‖ ^ 2) ^ (s₂ / 2) : ℝ) : ℂ))
          (FourierTransform.fourier (g.1 : 𝓢'(E, ℂ)))) =
        FourierTransform.fourier (g.1 : 𝓢'(E, ℂ)) := by
      rw [TemperedDistribution.smulLeftCLM_smulLeftCLM_apply (by fun_prop) htemp_neg]
      have heq1 : ((fun η : E ↦ (((japaneseBracket η ^ (-s₂) : ℝ) : ℂ))) *
          fun η : E ↦ (((1 + ‖η‖ ^ 2) ^ (s₂ / 2) : ℝ) : ℂ)) = 1 := by
        ext η
        simp only [Pi.mul_apply, Pi.one_apply, japaneseBracket_rpow_eq]
        norm_cast
        have hexp : -s₂ / 2 + s₂ / 2 = 0 := by ring
        rw [← Real.rpow_add (by positivity), hexp, Real.rpow_zero]
      rw [mul_comm] at heq1
      rw [heq1]
      ext ψ
      rw [TemperedDistribution.smulLeftCLM_apply_apply]
      congr 1
      ext x
      change ((SchwartzMap.smulLeftCLM ℂ (fun _ : E ↦ (1 : ℂ))) ψ) x = ψ x
      rw [SchwartzMap.smulLeftCLM_apply_apply (Function.HasTemperateGrowth.const (1 : ℂ))]
      simp
    rw [← hmul, ← h1]
    ext φ
    rw [TemperedDistribution.smulLeftCLM_apply_apply, MeasureTheory.Lp.toTemperedDistribution_apply,
      temperedOfPolyLocInt_apply]
    refine integral_congr_ae (.of_forall fun η ↦ ?_)
    dsimp [G]
    rw [SchwartzMap.smulLeftCLM_apply_apply htemp_neg]
    ring
  have h𝓕w : FourierTransform.fourier w = temperedOfPolyLocInt H_conv hH_memLp_poly :=
    (fourierEquiv ℂ (𝓢'(E, ℂ))).apply_symm_apply _
  have hhas : HasFourierProduct (f.1 : 𝓢'(E, ℂ)) (g.1 : 𝓢'(E, ℂ)) w :=
    ⟨F, G, H_conv, hF_poly, hG_poly, hH_memLp_poly, h𝓕f, h𝓕g,
      Filter.Eventually.of_forall fun ξ ↦ ⟨hint_ξ ξ, rfl⟩, h𝓕w⟩
  have hprod_eq : fourierProduct (f.1 : 𝓢'(E, ℂ)) (g.1 : 𝓢'(E, ℂ)) = w :=
    fourierProduct_eq_of_hasFourierProduct hhas
  have hW_toLp :
      MeasureTheory.Lp.toTemperedDistribution (hmemLp_w.toLp _) =
        temperedOfPolyLocInt W_conv (isPolyLocInt_of_memLp (by norm_num) le_rfl hmemLp_w) := by
    ext φ
    rw [MeasureTheory.Lp.toTemperedDistribution_apply, temperedOfPolyLocInt_apply]
    refine integral_congr_ae (hmemLp_w.coeFn_toLp.mono fun ξ hξ ↦ ?_)
    dsimp only [W_conv, H_conv, F, G]
    rw [smul_eq_mul, hξ]
  have hw_sob : w.MemSobolev σ 2 := by
    rw [TemperedDistribution.memSobolev_iff_exists_smulLeftCLM_fourier]
    refine ⟨hmemLp_w.toLp _, ?_⟩
    rw [hW_toLp, h𝓕w]
    ext φ
    rw [temperedOfPolyLocInt_apply, TemperedDistribution.smulLeftCLM_apply_apply]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp [W_conv]
    rw [SchwartzMap.smulLeftCLM_apply_apply (by fun_prop), japaneseBracket_rpow_eq]
    ring
  have hw_cone : hw_sob.toBesselPotentialSpace ∈ ConeSobolevSpace E Γ σ := by
    rw [mem_coneSobolevSpace_iff, hw_sob.toBesselPotentialSpace_toDistr, h𝓕w]
    intro ξ hξ
    by_contra hnot
    let U : Set E := (Γ : Set E)ᶜ
    have hvan : Distribution.IsVanishingOn (temperedOfPolyLocInt H_conv hH_memLp_poly) U := by
      intro φ hφ
      rw [temperedOfPolyLocInt_apply]
      have hzero_on : ∀ y : E, (φ y : ℂ) * H_conv y = 0 := by
        intro y
        by_cases hyU : y ∈ U
        · have hyΓ : y ∉ (Γ : Set E) := hyU
          have hF_supp : ∀ᵐ z ∂volume, z ∉ (Γ : Set E) → F z = 0 := by
            filter_upwards [ae_eq_zero_of_notMem_cone_of_mem_coneSobolevSpace f] with z hz hzΓ
            simp [F, hz hzΓ]
          have hG_supp : ∀ᵐ η ∂volume, η ∉ (Γ : Set E) → G η = 0 := by
            filter_upwards [ae_eq_zero_of_notMem_cone_of_mem_coneSobolevSpace g] with η hη hηΓ
            simp [G, hη hηΓ]
          have hH0 : H_conv y = 0 := conv_eq_zero_of_notMem_cone hF_supp hG_supp hyΓ
          simp [hH0]
        · have hy_supp : y ∉ tsupport (φ : E → ℂ) := fun hym ↦ hyU (hφ hym)
          simp [image_eq_zero_of_notMem_tsupport hy_supp]
      simp [hzero_on]
    have hdisj :=
      (tempered_isVanishingOn_iff_disjoint_dsupport _ Γ.isClosed.isOpen_compl).mp hvan
    exact Set.disjoint_left.mp hdisj hnot hξ
  let w_sob : ConeSobolevSpace E Γ σ := ⟨hw_sob.toBesselPotentialSpace, hw_cone⟩
  refine ⟨hprod_eq.symm ▸ hhas, w_sob, ?_, ?_⟩
  · change (hw_sob.toBesselPotentialSpace : 𝓢'(E, ℂ)) = _
    rw [hw_sob.toBesselPotentialSpace_toDistr, hprod_eq]
  · change ‖hw_sob.toBesselPotentialSpace‖ ≤ C * ‖f‖ * ‖g‖
    rw [← norm_fourierWeightLp_eq hw_sob.toBesselPotentialSpace]
    have hLp_eq :
        fourierWeightLp hw_sob.toBesselPotentialSpace = hmemLp_w.toLp _ := by
      apply LinearMap.ker_eq_bot.mp MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot
      change MeasureTheory.Lp.toTemperedDistribution
          (fourierWeightLp hw_sob.toBesselPotentialSpace) =
        MeasureTheory.Lp.toTemperedDistribution (hmemLp_w.toLp _)
      rw [fourierWeightLp_toTemperedDistribution, hw_sob.toBesselPotentialSpace_toDistr,
        hW_toLp, h𝓕w]
      ext φ
      rw [temperedOfPolyLocInt_apply, TemperedDistribution.smulLeftCLM_apply_apply]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      dsimp [W_conv]
      rw [SchwartzMap.smulLeftCLM_apply_apply (by fun_prop), japaneseBracket_rpow_eq]
      ring
    rw [hLp_eq, Lp.norm_toLp]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hnorm_w).trans_eq
      (ENNReal.toReal_ofReal (by positivity))

private theorem weighted_convolution_of_two_term_weight
    {Γ : ProperCone ℝ E} (hΓ : IsAcuteCone Γ)
    {s₁ s₂ σ δ K₁ K₂ : ℝ} (hδ : (Module.finrank ℝ E : ℝ) / 2 < δ)
    (hK₁ : 0 < K₁) (hK₂ : 0 ≤ K₂)
    (hweight : ∀ (T : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (ξ η : E), T ξ ∈ positiveOrthantCone (Module.finrank ℝ E) →
      T η ∈ positiveOrthantCone (Module.finrank ℝ E) →
      japaneseBracket (T (ξ + η)) ^ σ ≤
        japaneseBracket (T ξ) ^ s₁ * japaneseBracket (T η) ^ s₂ *
          (K₁ * japaneseBracket (T η) ^ (-δ) + K₂ * japaneseBracket (T ξ) ^ (-δ))) :
    ∃ (C : ℝ), 0 < C ∧
      ∀ (f : ConeSobolevSpace E Γ s₁) (g : ConeSobolevSpace E Γ s₂),
        let F : E → ℂ := fun ξ ↦
          (((japaneseBracket ξ ^ (-s₁) : ℝ) : ℂ)) * (fourierWeightLp f.1 : E → ℂ) ξ
        let G : E → ℂ := fun η ↦
          (((japaneseBracket η ^ (-s₂) : ℝ) : ℂ)) * (fourierWeightLp g.1 : E → ℂ) η
        (∀ ξ : E, Integrable (fun η : E ↦ F (ξ - η) * G η) volume) ∧
        MemLp (fun ξ : E ↦
          (((japaneseBracket ξ ^ σ : ℝ) : ℂ)) * (∫ η : E, F (ξ - η) * G η)) 2 volume ∧
        eLpNorm (fun ξ : E ↦
          (((japaneseBracket ξ ^ σ : ℝ) : ℂ)) * (∫ η : E, F (ξ - η) * G η)) 2 volume ≤
          ENNReal.ofReal (C * ‖f‖ * ‖g‖) := by
  have hdim_nn : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) / 2 := by positivity
  have hδ_pos : 0 < δ := by linarith
  obtain ⟨T, c₁, c₂, hc₁_pos, hc₁_le_c₂, hT_mp, hT_cone, hT_br⟩ :=
    exists_measurePreserving_linearEquiv_cone_subset_orthant hΓ
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁_pos hc₁_le_c₂
  let C_br : ℝ :=
    max (c₁ ^ (-σ)) (c₂ ^ (-σ)) * max (c₁ ^ s₁) (c₂ ^ s₁) * max (c₁ ^ s₂) (c₂ ^ s₂)
  have hC_br_pos : 0 < C_br := by
    have : 0 < max (c₁ ^ (-σ)) (c₂ ^ (-σ)) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos hc₁_pos _) (le_max_left _ _)
    have : 0 < max (c₁ ^ s₁) (c₂ ^ s₁) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos hc₁_pos _) (le_max_left _ _)
    have : 0 < max (c₁ ^ s₂) (c₂ ^ s₂) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos hc₁_pos _) (le_max_left _ _)
    positivity
  let w_int : E → ℝ := fun η ↦ japaneseBracket (T η) ^ (-δ)
  have hw_le_one : ∀ η : E, w_int η ≤ 1 := fun η ↦
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_japaneseBracket _) (by linarith)
  have hw_nonneg : ∀ η : E, 0 ≤ w_int η := fun η ↦
    Real.rpow_nonneg (japaneseBracket_pos _).le _
  have hw_int : Integrable (fun η : E ↦ w_int η ^ 2) volume := by
    have hint_orth : Integrable
        (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ↦
          japaneseBracket y ^ (-2 * δ)) volume := by
      refine integrable_japaneseBracket_rpow ?_
      simp only [finrank_euclideanSpace, Fintype.card_fin]
      linarith
    let eHomeo : E ≃ₜ EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
      T.toContinuousLinearEquiv.toHomeomorph
    have hcomp := hT_mp.integrable_comp_emb
      (g := fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ↦ japaneseBracket y ^ (-2 * δ))
      eHomeo.isOpenEmbedding.measurableEmbedding
    rw [← hcomp] at hint_orth
    refine hint_orth.congr (Filter.Eventually.of_forall fun η ↦ ?_)
    dsimp [w_int]
    rw [← Real.rpow_two, ← Real.rpow_mul (japaneseBracket_pos _).le]
    congr 1
    ring
  have hw_mem : MemLp w_int 2 volume := by
    refine (memLp_two_iff_integrable_sq ?_).mpr hw_int
    exact (Continuous.rpow_const
      (japaneseBracket_continuous.comp T.toContinuousLinearEquiv.continuous)
      (fun _ ↦ Or.inl (japaneseBracket_pos _).ne')).aestronglyMeasurable
  let M_δ : ℝ := ‖hw_mem.toLp w_int‖ + 1
  let C : ℝ := C_br * (K₁ + K₂) * M_δ
  refine ⟨C, by positivity, fun f g ↦ ?_⟩
  dsimp only
  set Φ : E → ℝ := fun ξ ↦ ‖(fourierWeightLp f.1 : E → ℂ) ξ‖
  set Ψ : E → ℝ := fun η ↦ ‖(fourierWeightLp g.1 : E → ℂ) η‖
  have hΦ_mem : MemLp Φ 2 volume := (Lp.memLp (fourierWeightLp f.1)).norm
  have hΨ_mem : MemLp Ψ 2 volume := (Lp.memLp (fourierWeightLp g.1)).norm
  set H₁ : E → ℝ := fun η ↦ Ψ η * w_int η
  set H₂ : E → ℝ := fun ξ ↦ Φ ξ * w_int ξ
  have hH₁_int : Integrable H₁ volume := hΨ_mem.integrable_mul hw_mem
  have hH₂_int : Integrable H₂ volume := hΦ_mem.integrable_mul hw_mem
  have hw_L2 : Real.sqrt (∫ η : E, w_int η ^ 2) ≤ M_δ := by
    have he := hw_mem.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
    rw [ENNReal.toReal_ofNat] at he
    have hsqrt_eq : Real.sqrt (∫ η : E, w_int η ^ 2) = ‖hw_mem.toLp w_int‖ := by
      rw [Lp.norm_toLp, he, ENNReal.toReal_ofReal (by positivity)]
      have hfn : (fun η : E ↦ ‖w_int η‖ ^ (2 : ℝ)) = fun η : E ↦ w_int η ^ 2 := by
        ext η
        rw [Real.norm_of_nonneg (hw_nonneg η), Real.rpow_two]
      rw [hfn, Real.sqrt_eq_rpow]
      norm_num
    rw [hsqrt_eq]
    dsimp [M_δ]
    linarith
  have hH₁_norm : eLpNorm H₁ 1 volume ≤ ENNReal.ofReal (M_δ * ‖g‖) := by
    have hcs := l2_inner_le_sqrt_mul_sqrt hΨ_mem hw_mem (fun _ ↦ norm_nonneg _) hw_nonneg
    have hΨ_L2 : Real.sqrt (∫ η : E, Ψ η ^ 2) = ‖g‖ :=
      (real_sqrt_integral_norm_sq_eq_norm (fourierWeightLp g.1)).trans (norm_fourierWeightLp_eq g.1)
    have h_enorm₁ : (fun η : E ↦ ‖H₁ η‖ₑ) = fun η : E ↦ ENNReal.ofReal (H₁ η) := by
      ext η
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (hw_nonneg η))]
    rw [eLpNorm_one_eq_lintegral_eNorm hH₁_int.aestronglyMeasurable, h_enorm₁,
      ← ofReal_integral_eq_lintegral_ofReal hH₁_int
        (Filter.Eventually.of_forall fun η ↦ mul_nonneg (norm_nonneg _) (hw_nonneg η))]
    refine ENNReal.ofReal_le_ofReal ?_
    calc
      ∫ η : E, H₁ η ≤ Real.sqrt (∫ η : E, Ψ η ^ 2) * Real.sqrt (∫ η : E, w_int η ^ 2) := hcs
      _ ≤ ‖g‖ * M_δ := by rw [hΨ_L2]; gcongr
      _ = M_δ * ‖g‖ := mul_comm _ _
  have hH₂_norm : eLpNorm H₂ 1 volume ≤ ENNReal.ofReal (M_δ * ‖f‖) := by
    have hcs := l2_inner_le_sqrt_mul_sqrt hΦ_mem hw_mem (fun _ ↦ norm_nonneg _) hw_nonneg
    have hΦ_L2 : Real.sqrt (∫ ξ : E, Φ ξ ^ 2) = ‖f‖ :=
      (real_sqrt_integral_norm_sq_eq_norm (fourierWeightLp f.1)).trans (norm_fourierWeightLp_eq f.1)
    have h_enorm₂ : (fun ξ : E ↦ ‖H₂ ξ‖ₑ) = fun ξ : E ↦ ENNReal.ofReal (H₂ ξ) := by
      ext ξ
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (hw_nonneg ξ))]
    rw [eLpNorm_one_eq_lintegral_eNorm hH₂_int.aestronglyMeasurable, h_enorm₂,
      ← ofReal_integral_eq_lintegral_ofReal hH₂_int
        (Filter.Eventually.of_forall fun ξ ↦ mul_nonneg (norm_nonneg _) (hw_nonneg ξ))]
    refine ENNReal.ofReal_le_ofReal ?_
    calc
      ∫ ξ : E, H₂ ξ ≤ Real.sqrt (∫ ξ : E, Φ ξ ^ 2) * Real.sqrt (∫ η : E, w_int η ^ 2) := hcs
      _ ≤ ‖f‖ * M_δ := by rw [hΦ_L2]; gcongr
      _ = M_δ * ‖f‖ := mul_comm _ _
  have hF_supp := ae_eq_zero_of_notMem_cone_of_mem_coneSobolevSpace f
  have hG_supp := ae_eq_zero_of_notMem_cone_of_mem_coneSobolevSpace g
  have hpointwise : ∀ ξ : E, ∀ᵐ η ∂volume,
      ‖(((japaneseBracket ξ ^ σ : ℝ) : ℂ)) *
        ((((japaneseBracket (ξ - η) ^ (-s₁) : ℝ) : ℂ)) * (fourierWeightLp f.1 : E → ℂ) (ξ - η) *
          ((((japaneseBracket η ^ (-s₂) : ℝ) : ℂ)) * (fourierWeightLp g.1 : E → ℂ) η))‖ ≤
        C_br * (K₁ * (H₁ η * Φ (ξ - η)) + K₂ * (H₂ (ξ - η) * Ψ η)) := by
    intro ξ
    have hF_shift : ∀ᵐ η ∂volume,
        ξ - η ∉ (Γ : Set E) → (fourierWeightLp f.1 : E → ℂ) (ξ - η) = 0 :=
      (Measure.measurePreserving_sub_left volume ξ).quasiMeasurePreserving.ae hF_supp
    filter_upwards [hF_shift, hG_supp] with η hFη hGη
    by_cases hηΓ : η ∈ (Γ : Set E)
    · by_cases hsubΓ : ξ - η ∈ (Γ : Set E)
      · have hT1 : T (ξ - η) ∈ positiveOrthantCone (Module.finrank ℝ E) := hT_cone _ hsubΓ
        have hT2 : T η ∈ positiveOrthantCone (Module.finrank ℝ E) := hT_cone _ hηΓ
        have hw := hweight T (ξ - η) η hT1 hT2
        rw [sub_add_cancel] at hw
        have hbr_ξ := bracket_rpow_ratio_bound hc₁_pos hc₂_pos σ
          (japaneseBracket_pos ξ) (japaneseBracket_pos (T ξ)) (hT_br ξ).1 (hT_br ξ).2
        have hbr_sub := bracket_rpow_ratio_bound hc₁_pos hc₂_pos (-s₁)
          (japaneseBracket_pos (ξ - η)) (japaneseBracket_pos (T (ξ - η)))
          (hT_br (ξ - η)).1 (hT_br (ξ - η)).2
        have hbr_η := bracket_rpow_ratio_bound hc₁_pos hc₂_pos (-s₂)
          (japaneseBracket_pos η) (japaneseBracket_pos (T η)) (hT_br η).1 (hT_br η).2
        have hbr_sub' : japaneseBracket (ξ - η) ^ (-s₁) ≤
            max (c₁ ^ s₁) (c₂ ^ s₁) * japaneseBracket (T (ξ - η)) ^ (-s₁) := by
          simpa only [neg_neg] using hbr_sub
        have hbr_η' : japaneseBracket η ^ (-s₂) ≤
            max (c₁ ^ s₂) (c₂ ^ s₂) * japaneseBracket (T η) ^ (-s₂) := by
          simpa only [neg_neg] using hbr_η
        have hcancel1 :
            japaneseBracket (T (ξ - η)) ^ (-s₁) * japaneseBracket (T (ξ - η)) ^ s₁ = 1 := by
          rw [← Real.rpow_add (japaneseBracket_pos _), neg_add_cancel, Real.rpow_zero]
        have hcancel2 : japaneseBracket (T η) ^ (-s₂) * japaneseBracket (T η) ^ s₂ = 1 := by
          rw [← Real.rpow_add (japaneseBracket_pos _), neg_add_cancel, Real.rpow_zero]
        have hbr_comb :
            japaneseBracket ξ ^ σ * japaneseBracket (ξ - η) ^ (-s₁) * japaneseBracket η ^ (-s₂) ≤
              C_br * (K₁ * w_int η + K₂ * w_int (ξ - η)) := by
          have ha1 : japaneseBracket ξ ^ σ * japaneseBracket (ξ - η) ^ (-s₁) ≤
              (max (c₁ ^ (-σ)) (c₂ ^ (-σ)) * japaneseBracket (T ξ) ^ σ) *
                (max (c₁ ^ s₁) (c₂ ^ s₁) * japaneseBracket (T (ξ - η)) ^ (-s₁)) :=
            mul_le_mul hbr_ξ hbr_sub'
              (Real.rpow_nonneg (japaneseBracket_pos _).le _)
              (mul_nonneg (le_trans (Real.rpow_pos_of_pos hc₁_pos _).le (le_max_left _ _))
                (Real.rpow_nonneg (japaneseBracket_pos _).le _))
          have ha2 :
              japaneseBracket ξ ^ σ * japaneseBracket (ξ - η) ^ (-s₁) * japaneseBracket η ^ (-s₂) ≤
                ((max (c₁ ^ (-σ)) (c₂ ^ (-σ)) * japaneseBracket (T ξ) ^ σ) *
                  (max (c₁ ^ s₁) (c₂ ^ s₁) * japaneseBracket (T (ξ - η)) ^ (-s₁))) *
                  (max (c₁ ^ s₂) (c₂ ^ s₂) * japaneseBracket (T η) ^ (-s₂)) :=
            mul_le_mul ha1 hbr_η'
              (Real.rpow_nonneg (japaneseBracket_pos _).le _)
              (mul_nonneg
                (mul_nonneg (le_trans (Real.rpow_pos_of_pos hc₁_pos _).le (le_max_left _ _))
                  (Real.rpow_nonneg (japaneseBracket_pos _).le _))
                (mul_nonneg (le_trans (Real.rpow_pos_of_pos hc₁_pos _).le (le_max_left _ _))
                  (Real.rpow_nonneg (japaneseBracket_pos _).le _)))
          have hb1 : japaneseBracket (T ξ) ^ σ * japaneseBracket (T (ξ - η)) ^ (-s₁) ≤
              (japaneseBracket (T (ξ - η)) ^ s₁ * japaneseBracket (T η) ^ s₂ *
                (K₁ * japaneseBracket (T η) ^ (-δ) + K₂ * japaneseBracket (T (ξ - η)) ^ (-δ))) *
                japaneseBracket (T (ξ - η)) ^ (-s₁) :=
            mul_le_mul_of_nonneg_right hw (Real.rpow_nonneg (japaneseBracket_pos _).le _)
          have hb2 :
              japaneseBracket (T ξ) ^ σ * japaneseBracket (T (ξ - η)) ^ (-s₁) *
                japaneseBracket (T η) ^ (-s₂) ≤
                ((japaneseBracket (T (ξ - η)) ^ s₁ * japaneseBracket (T η) ^ s₂ *
                  (K₁ * japaneseBracket (T η) ^ (-δ) +
                    K₂ * japaneseBracket (T (ξ - η)) ^ (-δ))) *
                  japaneseBracket (T (ξ - η)) ^ (-s₁)) *
                  japaneseBracket (T η) ^ (-s₂) :=
            mul_le_mul_of_nonneg_right hb1 (Real.rpow_nonneg (japaneseBracket_pos _).le _)
          calc
            japaneseBracket ξ ^ σ * japaneseBracket (ξ - η) ^ (-s₁) * japaneseBracket η ^ (-s₂)
                ≤ C_br * (japaneseBracket (T ξ) ^ σ * japaneseBracket (T (ξ - η)) ^ (-s₁) *
                    japaneseBracket (T η) ^ (-s₂)) := by
                  calc
                    japaneseBracket ξ ^ σ * japaneseBracket (ξ - η) ^ (-s₁) *
                        japaneseBracket η ^ (-s₂)
                        ≤ ((max (c₁ ^ (-σ)) (c₂ ^ (-σ)) * japaneseBracket (T ξ) ^ σ) *
                            (max (c₁ ^ s₁) (c₂ ^ s₁) * japaneseBracket (T (ξ - η)) ^ (-s₁))) *
                            (max (c₁ ^ s₂) (c₂ ^ s₂) * japaneseBracket (T η) ^ (-s₂)) := ha2
                    _ = C_br * (japaneseBracket (T ξ) ^ σ * japaneseBracket (T (ξ - η)) ^ (-s₁) *
                          japaneseBracket (T η) ^ (-s₂)) := by dsimp [C_br]; ring
            _ ≤ C_br * (K₁ * w_int η + K₂ * w_int (ξ - η)) := by
                  refine mul_le_mul_of_nonneg_left ?_ hC_br_pos.le
                  calc
                    japaneseBracket (T ξ) ^ σ * japaneseBracket (T (ξ - η)) ^ (-s₁) *
                        japaneseBracket (T η) ^ (-s₂)
                        ≤ ((japaneseBracket (T (ξ - η)) ^ s₁ * japaneseBracket (T η) ^ s₂ *
                            (K₁ * japaneseBracket (T η) ^ (-δ) +
                              K₂ * japaneseBracket (T (ξ - η)) ^ (-δ))) *
                            japaneseBracket (T (ξ - η)) ^ (-s₁)) *
                            japaneseBracket (T η) ^ (-s₂) := hb2
                    _ = (japaneseBracket (T (ξ - η)) ^ (-s₁) * japaneseBracket (T (ξ - η)) ^ s₁) *
                          (japaneseBracket (T η) ^ (-s₂) * japaneseBracket (T η) ^ s₂) *
                          (K₁ * w_int η + K₂ * w_int (ξ - η)) := by dsimp [w_int]; ring
                    _ = K₁ * w_int η + K₂ * w_int (ξ - η) := by rw [hcancel1, hcancel2]; ring
        rw [norm_mul, norm_mul, norm_mul, norm_mul,
          Complex.norm_real, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (japaneseBracket_pos _).le _),
          Real.norm_of_nonneg (Real.rpow_nonneg (japaneseBracket_pos _).le _),
          Real.norm_of_nonneg (Real.rpow_nonneg (japaneseBracket_pos _).le _)]
        calc
          japaneseBracket ξ ^ σ * (japaneseBracket (ξ - η) ^ (-s₁) * Φ (ξ - η) *
              (japaneseBracket η ^ (-s₂) * Ψ η))
              = (japaneseBracket ξ ^ σ * japaneseBracket (ξ - η) ^ (-s₁) *
                  japaneseBracket η ^ (-s₂)) * (Φ (ξ - η) * Ψ η) := by ring
          _ ≤ (C_br * (K₁ * w_int η + K₂ * w_int (ξ - η))) * (Φ (ξ - η) * Ψ η) :=
                mul_le_mul_of_nonneg_right hbr_comb (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ = C_br * (K₁ * (H₁ η * Φ (ξ - η)) + K₂ * (H₂ (ξ - η) * Ψ η)) := by
                dsimp [H₁, H₂]; ring
      · simp [hFη hsubΓ, Φ, H₂]
    · simp [hGη hηΓ, H₁, Ψ]
  have hint_ξ : ∀ ξ : E, Integrable
      (fun η : E ↦
        (((japaneseBracket (ξ - η) ^ (-s₁) : ℝ) : ℂ)) * (fourierWeightLp f.1 : E → ℂ) (ξ - η) *
          ((((japaneseBracket η ^ (-s₂) : ℝ) : ℂ)) * (fourierWeightLp g.1 : E → ℂ) η)) volume := by
    intro ξ
    have hbr_pos : 0 < japaneseBracket ξ ^ σ := Real.rpow_pos_of_pos (japaneseBracket_pos ξ) σ
    have hΦ_shift_mem : MemLp (fun η : E ↦ Φ (ξ - η)) 2 volume :=
      hΦ_mem.comp_measurePreserving (Measure.measurePreserving_sub_left volume ξ)
    have hmul_int : Integrable (fun η : E ↦ Ψ η * Φ (ξ - η)) volume :=
      hΨ_mem.integrable_mul hΦ_shift_mem
    have hdom_int : Integrable
        (fun η : E ↦ (C_br * (K₁ + K₂) * (japaneseBracket ξ ^ σ)⁻¹) *
          (Ψ η * Φ (ξ - η))) volume :=
      hmul_int.const_mul (C_br * (K₁ + K₂) * (japaneseBracket ξ ^ σ)⁻¹)
    have hmeas : AEStronglyMeasurable
        (fun η : E ↦
          (((japaneseBracket (ξ - η) ^ (-s₁) : ℝ) : ℂ)) * (fourierWeightLp f.1 : E → ℂ) (ξ - η) *
            ((((japaneseBracket η ^ (-s₂) : ℝ) : ℂ)) *
              (fourierWeightLp g.1 : E → ℂ) η)) volume := by
      have h1 : AEStronglyMeasurable
          (fun η : E ↦ (((japaneseBracket (ξ - η) ^ (-s₁) : ℝ) : ℂ)) *
            (fourierWeightLp f.1 : E → ℂ) (ξ - η)) volume := by
        have hc : Continuous (fun η : E ↦ (((japaneseBracket (ξ - η) ^ (-s₁) : ℝ) : ℂ))) :=
          Complex.continuous_ofReal.comp
            (Continuous.rpow_const
              (japaneseBracket_continuous.comp (continuous_const.sub continuous_id))
              (fun _ ↦ Or.inl (japaneseBracket_pos _).ne'))
        exact hc.aestronglyMeasurable.mul
          ((Lp.stronglyMeasurable (fourierWeightLp f.1)).comp_measurable
            (measurable_const.sub measurable_id)).aestronglyMeasurable
      have h2 : AEStronglyMeasurable
          (fun η : E ↦ (((japaneseBracket η ^ (-s₂) : ℝ) : ℂ)) *
            (fourierWeightLp g.1 : E → ℂ) η) volume := by
        have hc : Continuous (fun η : E ↦ (((japaneseBracket η ^ (-s₂) : ℝ) : ℂ))) :=
          Complex.continuous_ofReal.comp
            (Continuous.rpow_const japaneseBracket_continuous
              (fun _ ↦ Or.inl (japaneseBracket_pos _).ne'))
        exact hc.aestronglyMeasurable.mul (Lp.memLp (fourierWeightLp g.1)).aestronglyMeasurable
      exact h1.mul h2
    refine hdom_int.mono' hmeas ?_
    filter_upwards [hpointwise ξ] with η hη
    have hnorm_ξ : ‖(((japaneseBracket ξ ^ σ : ℝ) : ℂ))‖ = japaneseBracket ξ ^ σ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hbr_pos.le]
    rw [norm_mul, hnorm_ξ] at hη
    have h1 :
        ‖(((japaneseBracket (ξ - η) ^ (-s₁) : ℝ) : ℂ)) * (fourierWeightLp f.1 : E → ℂ) (ξ - η) *
          ((((japaneseBracket η ^ (-s₂) : ℝ) : ℂ)) * (fourierWeightLp g.1 : E → ℂ) η)‖ ≤
        (japaneseBracket ξ ^ σ)⁻¹ *
          (C_br * (K₁ * (H₁ η * Φ (ξ - η)) + K₂ * (H₂ (ξ - η) * Ψ η))) := by
      rw [inv_mul_eq_div, le_div_iff₀' hbr_pos]
      exact hη
    have hsum_le : K₁ * (H₁ η * Φ (ξ - η)) + K₂ * (H₂ (ξ - η) * Ψ η) ≤
        (K₁ + K₂) * (Ψ η * Φ (ξ - η)) := by
      dsimp [H₁, H₂]
      have hle1 : Ψ η * w_int η * Φ (ξ - η) ≤ Ψ η * Φ (ξ - η) :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) (hw_le_one η))
          (norm_nonneg _)
      have hle2 : Φ (ξ - η) * w_int (ξ - η) * Ψ η ≤ Ψ η * Φ (ξ - η) := by
        calc
          Φ (ξ - η) * w_int (ξ - η) * Ψ η = Ψ η * (Φ (ξ - η) * w_int (ξ - η)) := by ring
          _ ≤ Ψ η * Φ (ξ - η) :=
            mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _) (hw_le_one (ξ - η)))
              (norm_nonneg _)
      nlinarith
    calc
      ‖(((japaneseBracket (ξ - η) ^ (-s₁) : ℝ) : ℂ)) * (fourierWeightLp f.1 : E → ℂ) (ξ - η) *
          ((((japaneseBracket η ^ (-s₂) : ℝ) : ℂ)) * (fourierWeightLp g.1 : E → ℂ) η)‖
          ≤ (japaneseBracket ξ ^ σ)⁻¹ *
              (C_br * (K₁ * (H₁ η * Φ (ξ - η)) + K₂ * (H₂ (ξ - η) * Ψ η))) := h1
      _ ≤ (C_br * (K₁ + K₂) * (japaneseBracket ξ ^ σ)⁻¹) * (Ψ η * Φ (ξ - η)) := by
            have := mul_le_mul_of_nonneg_left hsum_le
              (mul_nonneg (inv_nonneg.mpr hbr_pos.le) hC_br_pos.le)
            linarith [show (japaneseBracket ξ ^ σ)⁻¹ *
              (C_br * (K₁ * (H₁ η * Φ (ξ - η)) + K₂ * (H₂ (ξ - η) * Ψ η))) =
              (japaneseBracket ξ ^ σ)⁻¹ * C_br *
                (K₁ * (H₁ η * Φ (ξ - η)) + K₂ * (H₂ (ξ - η) * Ψ η)) by ring,
              show (C_br * (K₁ + K₂) * (japaneseBracket ξ ^ σ)⁻¹) * (Ψ η * Φ (ξ - η)) =
              (japaneseBracket ξ ^ σ)⁻¹ * C_br * ((K₁ + K₂) * (Ψ η * Φ (ξ - η))) by ring]
  let L := ContinuousLinearMap.mul ℝ ℝ
  let conv₁ : E → ℝ := H₁ ⋆[L, volume] Φ
  let conv₂ : E → ℝ := H₂ ⋆[L, volume] Ψ
  have hL_le : ‖L‖ₑ ≤ 1 := by
    have hnormL : ‖L‖ ≤ ‖(1 : ℝ)‖ := by
      rw [norm_one]
      exact ContinuousLinearMap.opNorm_mul_le _ _
    exact (eNorm_le_iff_norm_le.mpr hnormL).trans_eq eNorm_one
  have hyoung₁ : eLpNorm conv₁ 2 volume ≤ ENNReal.ofReal (M_δ * ‖g‖ * ‖f‖) := by
    have hy1 := MeasureTheory.eLpNorm_convolution_le (L := L) (μ := volume)
      hH₁_int.aestronglyMeasurable hΦ_mem.aestronglyMeasurable (p := 2) (by norm_num)
    have hΦ_eLp : eLpNorm Φ 2 volume = ENNReal.ofReal ‖f‖ := by
      have hn : ‖fourierWeightLp f.1‖ = ‖f‖ := norm_fourierWeightLp_eq f.1
      rw [eLpNorm_norm (fun ξ ↦ (fourierWeightLp f.1 : E → ℂ) ξ) (Lp.aestronglyMeasurable _),
        ← hn, Lp.norm_def]
      exact (ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)).symm
    calc
      eLpNorm conv₁ 2 volume
          ≤ ‖L‖ₑ * eLpNorm H₁ 1 volume * eLpNorm Φ 2 volume := hy1
      _ ≤ 1 * ENNReal.ofReal (M_δ * ‖g‖) * ENNReal.ofReal ‖f‖ := by
            refine mul_le_mul (mul_le_mul hL_le hH₁_norm zero_le zero_le) hΦ_eLp.le
              zero_le zero_le
      _ = ENNReal.ofReal (M_δ * ‖g‖ * ‖f‖) := by
            rw [one_mul, ← ENNReal.ofReal_mul (by positivity)]
  have hyoung₂ : eLpNorm conv₂ 2 volume ≤ ENNReal.ofReal (M_δ * ‖f‖ * ‖g‖) := by
    have hy2 := MeasureTheory.eLpNorm_convolution_le (L := L) (μ := volume)
      hH₂_int.aestronglyMeasurable hΨ_mem.aestronglyMeasurable (p := 2) (by norm_num)
    have hΨ_eLp : eLpNorm Ψ 2 volume = ENNReal.ofReal ‖g‖ := by
      have hn : ‖fourierWeightLp g.1‖ = ‖g‖ := norm_fourierWeightLp_eq g.1
      rw [eLpNorm_norm (fun η ↦ (fourierWeightLp g.1 : E → ℂ) η) (Lp.aestronglyMeasurable _),
        ← hn, Lp.norm_def]
      exact (ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)).symm
    calc
      eLpNorm conv₂ 2 volume
          ≤ ‖L‖ₑ * eLpNorm H₂ 1 volume * eLpNorm Ψ 2 volume := hy2
      _ ≤ 1 * ENNReal.ofReal (M_δ * ‖f‖) * ENNReal.ofReal ‖g‖ := by
            refine mul_le_mul (mul_le_mul hL_le hH₂_norm zero_le zero_le) hΨ_eLp.le
              zero_le zero_le
      _ = ENNReal.ofReal (M_δ * ‖f‖ * ‖g‖) := by
            rw [one_mul, ← ENNReal.ofReal_mul (by positivity)]
  have hW_dom : ∀ ξ : E, ‖(((japaneseBracket ξ ^ σ : ℝ) : ℂ)) *
      (∫ η : E,
        (((japaneseBracket (ξ - η) ^ (-s₁) : ℝ) : ℂ)) * (fourierWeightLp f.1 : E → ℂ) (ξ - η) *
          ((((japaneseBracket η ^ (-s₂) : ℝ) : ℂ)) * (fourierWeightLp g.1 : E → ℂ) η))‖ ≤
      (C_br * K₁) * conv₁ ξ + (C_br * K₂) * conv₂ ξ := by
    intro ξ
    have hΦ_shift_mem : MemLp (fun η : E ↦ Φ (ξ - η)) 2 volume :=
      hΦ_mem.comp_measurePreserving (Measure.measurePreserving_sub_left volume ξ)
    have hterm1_int : Integrable (fun η : E ↦ (C_br * K₁) * (H₁ η * Φ (ξ - η))) volume := by
      refine ((hΨ_mem.integrable_mul hΦ_shift_mem).const_mul (C_br * K₁)).mono'
        ((by fun_prop : Continuous (fun _ : E ↦ C_br * K₁)).aestronglyMeasurable.mul
          (hH₁_int.aestronglyMeasurable.mul hΦ_shift_mem.aestronglyMeasurable)) ?_
      filter_upwards with η
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
        (mul_nonneg (mul_nonneg (norm_nonneg _) (hw_nonneg η)) (norm_nonneg _)))]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) (hw_le_one η))
          (norm_nonneg _)) (by positivity)
    have hterm2_int : Integrable (fun η : E ↦ (C_br * K₂) * (H₂ (ξ - η) * Ψ η)) volume := by
      have hH₂_shift : AEStronglyMeasurable (fun η : E ↦ H₂ (ξ - η)) volume :=
        ((Lp.stronglyMeasurable (fourierWeightLp f.1)).norm.mul
          (Continuous.rpow_const
            (japaneseBracket_continuous.comp T.toContinuousLinearEquiv.continuous)
            (fun _ ↦ Or.inl (japaneseBracket_pos _).ne')).stronglyMeasurable).comp_measurable
          (measurable_const.sub measurable_id) |>.aestronglyMeasurable
      refine ((hΦ_shift_mem.integrable_mul hΨ_mem).const_mul (C_br * K₂)).mono'
        ((by fun_prop : Continuous (fun _ : E ↦ C_br * K₂)).aestronglyMeasurable.mul
          (hH₂_shift.mul hΨ_mem.aestronglyMeasurable)) ?_
      filter_upwards with η
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
        (mul_nonneg (mul_nonneg (norm_nonneg ((fourierWeightLp f.1 : E → ℂ) (ξ - η)))
          (hw_nonneg (ξ - η))) (norm_nonneg _)))]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) (hw_le_one (ξ - η)))
          (norm_nonneg _)) (by positivity)
    have hpull : (((japaneseBracket ξ ^ σ : ℝ) : ℂ)) *
        (∫ η : E,
          (((japaneseBracket (ξ - η) ^ (-s₁) : ℝ) : ℂ)) * (fourierWeightLp f.1 : E → ℂ) (ξ - η) *
            ((((japaneseBracket η ^ (-s₂) : ℝ) : ℂ)) * (fourierWeightLp g.1 : E → ℂ) η)) =
        ∫ η : E, (((japaneseBracket ξ ^ σ : ℝ) : ℂ)) *
          ((((japaneseBracket (ξ - η) ^ (-s₁) : ℝ) : ℂ)) * (fourierWeightLp f.1 : E → ℂ) (ξ - η) *
            ((((japaneseBracket η ^ (-s₂) : ℝ) : ℂ)) * (fourierWeightLp g.1 : E → ℂ) η)) :=
      (integral_const_mul _ _).symm
    rw [hpull]
    calc
      ‖∫ η : E, (((japaneseBracket ξ ^ σ : ℝ) : ℂ)) *
          ((((japaneseBracket (ξ - η) ^ (-s₁) : ℝ) : ℂ)) * (fourierWeightLp f.1 : E → ℂ) (ξ - η) *
            ((((japaneseBracket η ^ (-s₂) : ℝ) : ℂ)) * (fourierWeightLp g.1 : E → ℂ) η))‖
          ≤ ∫ η : E, ((C_br * K₁) * (H₁ η * Φ (ξ - η)) + (C_br * K₂) * (H₂ (ξ - η) * Ψ η)) := by
            refine MeasureTheory.norm_integral_le_of_norm_le (hterm1_int.add hterm2_int) ?_
            filter_upwards [hpointwise ξ] with η hη
            exact hη.trans_eq (by ring)
      _ = (C_br * K₁) * conv₁ ξ + (C_br * K₂) * conv₂ ξ := by
            rw [integral_add hterm1_int hterm2_int, integral_const_mul, integral_const_mul]
            simp only [conv₁, conv₂, convolution, L, ContinuousLinearMap.mul_apply']
            congr 2
            have hsub := integral_sub_left_eq_self (fun t : E ↦ H₂ t * Ψ (ξ - t)) volume ξ
            simpa only [sub_sub_cancel] using hsub
  have hW_meas : AEStronglyMeasurable
      (fun ξ : E ↦ (((japaneseBracket ξ ^ σ : ℝ) : ℂ)) *
        (∫ η : E,
          (((japaneseBracket (ξ - η) ^ (-s₁) : ℝ) : ℂ)) * (fourierWeightLp f.1 : E → ℂ) (ξ - η) *
            ((((japaneseBracket η ^ (-s₂) : ℝ) : ℂ)) *
              (fourierWeightLp g.1 : E → ℂ) η))) volume := by
    have hc : Continuous (fun ξ : E ↦ (((japaneseBracket ξ ^ σ : ℝ) : ℂ))) :=
      Complex.continuous_ofReal.comp
        (Continuous.rpow_const japaneseBracket_continuous
          (fun _ ↦ Or.inl (japaneseBracket_pos _).ne'))
    have hprod_meas : AEStronglyMeasurable
        (Function.uncurry fun ξ η : E ↦
          (((japaneseBracket (ξ - η) ^ (-s₁) : ℝ) : ℂ)) * (fourierWeightLp f.1 : E → ℂ) (ξ - η) *
            ((((japaneseBracket η ^ (-s₂) : ℝ) : ℂ)) * (fourierWeightLp g.1 : E → ℂ) η))
        (volume.prod volume) := by
      have h1 : AEStronglyMeasurable
          (Function.uncurry fun ξ η : E ↦
            (((japaneseBracket (ξ - η) ^ (-s₁) : ℝ) : ℂ)) *
              (fourierWeightLp f.1 : E → ℂ) (ξ - η))
          (volume.prod volume) := by
        have hc1 :
            Continuous (fun p : E × E ↦ (((japaneseBracket (p.1 - p.2) ^ (-s₁) : ℝ) : ℂ))) :=
          Complex.continuous_ofReal.comp
            (Continuous.rpow_const
              (japaneseBracket_continuous.comp (continuous_fst.sub continuous_snd))
              (fun _ ↦ Or.inl (japaneseBracket_pos _).ne'))
        exact hc1.aestronglyMeasurable.mul
          ((Lp.stronglyMeasurable (fourierWeightLp f.1)).comp_measurable
            (measurable_fst.sub measurable_snd)).aestronglyMeasurable
      have h2 : AEStronglyMeasurable
          (Function.uncurry fun _ η : E ↦
            (((japaneseBracket η ^ (-s₂) : ℝ) : ℂ)) * (fourierWeightLp g.1 : E → ℂ) η)
          (volume.prod volume) := by
        have hc2 : Continuous (fun p : E × E ↦ (((japaneseBracket p.2 ^ (-s₂) : ℝ) : ℂ))) :=
          Complex.continuous_ofReal.comp
            (Continuous.rpow_const (japaneseBracket_continuous.comp continuous_snd)
              (fun _ ↦ Or.inl (japaneseBracket_pos _).ne'))
        exact hc2.aestronglyMeasurable.mul
          ((Lp.memLp (fourierWeightLp g.1)).aestronglyMeasurable.comp_snd)
      exact h1.mul h2
    exact hc.aestronglyMeasurable.mul hprod_meas.integral_prod_right'
  have heLp_le : eLpNorm
      (fun ξ : E ↦ (((japaneseBracket ξ ^ σ : ℝ) : ℂ)) *
        (∫ η : E,
          (((japaneseBracket (ξ - η) ^ (-s₁) : ℝ) : ℂ)) * (fourierWeightLp f.1 : E → ℂ) (ξ - η) *
            ((((japaneseBracket η ^ (-s₂) : ℝ) : ℂ)) * (fourierWeightLp g.1 : E → ℂ) η))) 2 volume ≤
      ENNReal.ofReal (C * ‖f‖ * ‖g‖) := by
    have hconv1_nn : ∀ ξ, 0 ≤ conv₁ ξ := fun ξ ↦ by
      dsimp [conv₁, convolution]
      exact integral_nonneg fun η ↦
        mul_nonneg (mul_nonneg (norm_nonneg _) (hw_nonneg η)) (norm_nonneg _)
    have hconv2_nn : ∀ ξ, 0 ≤ conv₂ ξ := fun ξ ↦ by
      dsimp [conv₂, convolution]
      exact integral_nonneg fun t ↦
        mul_nonneg (mul_nonneg (norm_nonneg _) (hw_nonneg t)) (norm_nonneg _)
    have hmono : eLpNorm
        (fun ξ : E ↦ (((japaneseBracket ξ ^ σ : ℝ) : ℂ)) *
          (∫ η : E,
            (((japaneseBracket (ξ - η) ^ (-s₁) : ℝ) : ℂ)) *
              (fourierWeightLp f.1 : E → ℂ) (ξ - η) *
              ((((japaneseBracket η ^ (-s₂) : ℝ) : ℂ)) *
                (fourierWeightLp g.1 : E → ℂ) η))) 2 volume ≤
        eLpNorm ((fun ξ : E ↦ (C_br * K₁) * conv₁ ξ) +
          (fun ξ : E ↦ (C_br * K₂) * conv₂ ξ)) 2 volume := by
      refine eLpNorm_mono hW_meas fun ξ ↦ ?_
      dsimp only [Pi.add_apply]
      rw [Real.norm_of_nonneg (add_nonneg (mul_nonneg (by positivity) (hconv1_nn ξ))
        (mul_nonneg (by positivity) (hconv2_nn ξ)))]
      exact hW_dom ξ
    have htri : eLpNorm ((fun ξ : E ↦ (C_br * K₁) * conv₁ ξ) +
        (fun ξ : E ↦ (C_br * K₂) * conv₂ ξ)) 2 volume ≤
        eLpNorm (fun ξ : E ↦ (C_br * K₁) * conv₁ ξ) 2 volume +
          eLpNorm (fun ξ : E ↦ (C_br * K₂) * conv₂ ξ) 2 volume :=
      eLpNorm_add_le (by norm_num)
    have hsmul1 : eLpNorm (fun ξ : E ↦ (C_br * K₁) * conv₁ ξ) 2 volume ≤
        ENNReal.ofReal (C_br * K₁) * ENNReal.ofReal (M_δ * ‖g‖ * ‖f‖) := by
      have hs1' : (fun ξ : E ↦ (C_br * K₁) * conv₁ ξ) = (C_br * K₁) • conv₁ := rfl
      rw [hs1', eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hyoung₁ zero_le
    have hsmul2 : eLpNorm (fun ξ : E ↦ (C_br * K₂) * conv₂ ξ) 2 volume ≤
        ENNReal.ofReal (C_br * K₂) * ENNReal.ofReal (M_δ * ‖f‖ * ‖g‖) := by
      have hs2' : (fun ξ : E ↦ (C_br * K₂) * conv₂ ξ) = (C_br * K₂) • conv₂ := rfl
      rw [hs2', eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hyoung₂ zero_le
    calc
      eLpNorm _ 2 volume
          ≤ eLpNorm (fun ξ : E ↦ (C_br * K₁) * conv₁ ξ) 2 volume +
              eLpNorm (fun ξ : E ↦ (C_br * K₂) * conv₂ ξ) 2 volume := hmono.trans htri
      _ ≤ ENNReal.ofReal (C_br * K₁) * ENNReal.ofReal (M_δ * ‖g‖ * ‖f‖) +
            ENNReal.ofReal (C_br * K₂) * ENNReal.ofReal (M_δ * ‖f‖ * ‖g‖) :=
            add_le_add hsmul1 hsmul2
      _ = ENNReal.ofReal (C * ‖f‖ * ‖g‖) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1
            dsimp [C]
            ring
  have hW_lt : eLpNorm
      (fun ξ : E ↦ (((japaneseBracket ξ ^ σ : ℝ) : ℂ)) *
        (∫ η : E,
          (((japaneseBracket (ξ - η) ^ (-s₁) : ℝ) : ℂ)) * (fourierWeightLp f.1 : E → ℂ) (ξ - η) *
            ((((japaneseBracket η ^ (-s₂) : ℝ) : ℂ)) *
              (fourierWeightLp g.1 : E → ℂ) η))) 2 volume < ⊤ :=
    lt_of_le_of_lt heLp_le ENNReal.ofReal_lt_top
  have hW_memLp : MemLp
      (fun ξ : E ↦ (((japaneseBracket ξ ^ σ : ℝ) : ℂ)) *
        (∫ η : E,
          (((japaneseBracket (ξ - η) ^ (-s₁) : ℝ) : ℂ)) * (fourierWeightLp f.1 : E → ℂ) (ξ - η) *
            ((((japaneseBracket η ^ (-s₂) : ℝ) : ℂ)) *
              (fourierWeightLp g.1 : E → ℂ) η))) 2 volume := by
    rw [memLp_iff]
    exact hW_lt
  exact ⟨hint_ξ, hW_memLp, heLp_le⟩

/-- **Proposition `\ref{prop:product}`(a)** (`arXiv:2302.13772`, Section 5). -/
theorem prop_product_part_a
    {Γ : ProperCone ℝ E} (hΓ : IsAcuteCone Γ)
    {s₁ s₂ σ : ℝ} (hs₁ : s₁ ≤ 0) (hs₂ : s₂ ≤ (Module.finrank ℝ E : ℝ) / 2)
    (hσ : σ < -((Module.finrank ℝ E : ℝ) / 2) + s₁ + s₂) :
    ∃ (C : ℝ), 0 < C ∧
      ∀ (f : ConeSobolevSpace E Γ s₁) (g : ConeSobolevSpace E Γ s₂),
        HasFourierProduct (f.1 : 𝓢'(E, ℂ)) (g.1 : 𝓢'(E, ℂ))
          (fourierProduct (f.1 : 𝓢'(E, ℂ)) (g.1 : 𝓢'(E, ℂ))) ∧
        ∃ (w_sob : ConeSobolevSpace E Γ σ),
          (w_sob.1 : 𝓢'(E, ℂ)) = fourierProduct (f.1 : 𝓢'(E, ℂ)) (g.1 : 𝓢'(E, ℂ)) ∧
            ‖w_sob‖ ≤ C * ‖f‖ * ‖g‖ := by
  obtain ⟨C, hC, hbound⟩ := weighted_convolution_of_two_term_weight hΓ
    (δ := s₁ + s₂ - σ) (K₁ := 1) (K₂ := 0) (by linarith) zero_lt_one le_rfl
    (fun T ξ η hξ hη ↦ by
      rw [map_add, zero_mul, add_zero, one_mul]
      have hw := orthant_weight_bound_a hs₁ hs₂ hσ hξ hη
      have hneg : σ - s₁ - s₂ = -(s₁ + s₂ - σ) := by ring
      simpa only [hneg] using hw)
  exact ⟨C, hC, fun f g ↦ exists_fourierProduct_of_weighted_bound hC hbound f g⟩

/-- **Proposition `\ref{prop:product}`(b)** (`arXiv:2302.13772`, Section 5). -/
theorem prop_product_part_b
    {Γ : ProperCone ℝ E} (hΓ : IsAcuteCone Γ)
    {s₁ s₂ σ : ℝ} (hs₁ : 0 ≤ s₁) (hσs₁ : σ ≤ s₁)
    (hσ : σ < -((Module.finrank ℝ E : ℝ) / 2) + s₂) :
    ∃ (C : ℝ), 0 < C ∧
      ∀ (f : ConeSobolevSpace E Γ s₁) (g : ConeSobolevSpace E Γ s₂),
        HasFourierProduct (f.1 : 𝓢'(E, ℂ)) (g.1 : 𝓢'(E, ℂ))
          (fourierProduct (f.1 : 𝓢'(E, ℂ)) (g.1 : 𝓢'(E, ℂ))) ∧
        ∃ (w_sob : ConeSobolevSpace E Γ σ),
          (w_sob.1 : 𝓢'(E, ℂ)) = fourierProduct (f.1 : 𝓢'(E, ℂ)) (g.1 : 𝓢'(E, ℂ)) ∧
            ‖w_sob‖ ≤ C * ‖f‖ * ‖g‖ := by
  obtain ⟨C, hC, hbound⟩ := weighted_convolution_of_two_term_weight hΓ
    (δ := s₂ - σ) (K₁ := (2 : ℝ) ^ s₁) (K₂ := 0) (by linarith) (by positivity) le_rfl
    (fun T ξ η hξ hη ↦ by
      rw [map_add, zero_mul, add_zero]
      have hw := orthant_weight_bound_b (s₂ := s₂) hs₁ hσs₁ hξ hη
      have hneg : σ - s₂ = -(s₂ - σ) := by ring
      calc
        japaneseBracket (T ξ + T η) ^ σ
            ≤ (2 : ℝ) ^ s₁ * japaneseBracket (T ξ) ^ s₁ * japaneseBracket (T η) ^ s₂ *
                japaneseBracket (T η) ^ (σ - s₂) := hw
        _ = japaneseBracket (T ξ) ^ s₁ * japaneseBracket (T η) ^ s₂ *
              ((2 : ℝ) ^ s₁ * japaneseBracket (T η) ^ (-(s₂ - σ))) := by rw [← hneg]; ring)
  exact ⟨C, hC, fun f g ↦ exists_fourierProduct_of_weighted_bound hC hbound f g⟩

/-- **Proposition `\ref{prop:product}`** (`arXiv:2302.13772`, Section 5, combined statement). -/
theorem prop_product
    {Γ : ProperCone ℝ E} (hΓ : IsAcuteCone Γ)
    {s₁ s₂ σ : ℝ}
    (hreg : (s₁ ≤ 0 ∧ s₂ ≤ (Module.finrank ℝ E : ℝ) / 2 ∧
        σ < -((Module.finrank ℝ E : ℝ) / 2) + s₁ + s₂) ∨
      (0 ≤ s₁ ∧ σ ≤ s₁ ∧ σ < -((Module.finrank ℝ E : ℝ) / 2) + s₂)) :
    ∃ (C : ℝ), 0 < C ∧
      ∀ (f : ConeSobolevSpace E Γ s₁) (g : ConeSobolevSpace E Γ s₂),
        HasFourierProduct (f.1 : 𝓢'(E, ℂ)) (g.1 : 𝓢'(E, ℂ))
          (fourierProduct (f.1 : 𝓢'(E, ℂ)) (g.1 : 𝓢'(E, ℂ))) ∧
        ∃ (w_sob : ConeSobolevSpace E Γ σ),
          (w_sob.1 : 𝓢'(E, ℂ)) = fourierProduct (f.1 : 𝓢'(E, ℂ)) (g.1 : 𝓢'(E, ℂ)) ∧
            ‖w_sob‖ ≤ C * ‖f‖ * ‖g‖ := by
  rcases hreg with ⟨hs₁, hs₂, hσ⟩ | ⟨hs₁, hσs₁, hσ⟩
  · exact prop_product_part_a hΓ hs₁ hs₂ hσ
  · exact prop_product_part_b hΓ hs₁ hσs₁ hσ

/-- **Fractional Sobolev algebra regime (`s > n / 2`, Remark `\ref{rem:IntegerPowers}`).** -/
theorem prop_product_gt_half_dim
    {Γ : ProperCone ℝ E} (hΓ : IsAcuteCone Γ)
    {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) / 2 < s) :
    ∃ (C : ℝ), 0 < C ∧
      ∀ (f g : ConeSobolevSpace E Γ s),
        HasFourierProduct (f.1 : 𝓢'(E, ℂ)) (g.1 : 𝓢'(E, ℂ))
          (fourierProduct (f.1 : 𝓢'(E, ℂ)) (g.1 : 𝓢'(E, ℂ))) ∧
        ∃ (w_sob : ConeSobolevSpace E Γ s),
          (w_sob.1 : 𝓢'(E, ℂ)) = fourierProduct (f.1 : 𝓢'(E, ℂ)) (g.1 : 𝓢'(E, ℂ)) ∧
            ‖w_sob‖ ≤ C * ‖f‖ * ‖g‖ := by
  have hs_pos : 0 < s := lt_of_le_of_lt (by positivity) hs
  obtain ⟨C, hC, hbound⟩ := weighted_convolution_of_two_term_weight hΓ
    (δ := s) (K₁ := (3 : ℝ) ^ s) (K₂ := (3 : ℝ) ^ s) hs (by positivity) (by positivity)
    (fun T ξ η _ _ ↦ by
      rw [map_add]
      have hw := orthant_weight_bound_gt_half_dim hs_pos.le (T ξ) (T η)
      have hcancel1 : japaneseBracket (T ξ) ^ s * japaneseBracket (T ξ) ^ (-s) = 1 := by
        rw [← Real.rpow_add (japaneseBracket_pos _), add_neg_cancel, Real.rpow_zero]
      have hcancel2 : japaneseBracket (T η) ^ s * japaneseBracket (T η) ^ (-s) = 1 := by
        rw [← Real.rpow_add (japaneseBracket_pos _), add_neg_cancel, Real.rpow_zero]
      calc
        japaneseBracket (T ξ + T η) ^ s
            ≤ (3 : ℝ) ^ s * (japaneseBracket (T ξ) ^ s + japaneseBracket (T η) ^ s) := hw
        _ = japaneseBracket (T ξ) ^ s * japaneseBracket (T η) ^ s *
              ((3 : ℝ) ^ s * japaneseBracket (T η) ^ (-s) +
                (3 : ℝ) ^ s * japaneseBracket (T ξ) ^ (-s)) := by
              calc
                (3 : ℝ) ^ s * (japaneseBracket (T ξ) ^ s + japaneseBracket (T η) ^ s)
                    = (3 : ℝ) ^ s *
                        (japaneseBracket (T ξ) ^ s * 1 + 1 * japaneseBracket (T η) ^ s) := by
                        ring
                _ = (3 : ℝ) ^ s * (japaneseBracket (T ξ) ^ s *
                      (japaneseBracket (T η) ^ s * japaneseBracket (T η) ^ (-s)) +
                      (japaneseBracket (T ξ) ^ s * japaneseBracket (T ξ) ^ (-s)) *
                        japaneseBracket (T η) ^ s) := by rw [hcancel1, hcancel2]
                _ = _ := by ring)
  exact ⟨C, hC, fun f g ↦ exists_fourierProduct_of_weighted_bound hC hbound f g⟩

/-! ### Integer Fourier powers (Remark `\ref{rem:IntegerPowers}` & Remark `\ref{rem:stosminus1}`) -/

/-- The `p`-fold Fourier power `u^p` (`p ≥ 1`), defined recursively by `coneFourierPow 1 u = u` and
`coneFourierPow (p + 1) u = fourierProduct (coneFourierPow p u) u`. -/
def coneFourierPow : ℕ → 𝓢'(E, ℂ) → 𝓢'(E, ℂ)
  | 0, _ => 0
  | 1, u => u
  | p + 2, u => fourierProduct (coneFourierPow (p + 1) u) u

@[simp]
theorem coneFourierPow_one (u : 𝓢'(E, ℂ)) : coneFourierPow 1 u = u := rfl

@[simp]
theorem coneFourierPow_succ_succ (p : ℕ) (u : 𝓢'(E, ℂ)) :
    coneFourierPow (p + 2) u = fourierProduct (coneFourierPow (p + 1) u) u := rfl

/-- **Remark `\ref{rem:IntegerPowers}` (Case `s ≤ 0`).** -/
theorem rem_integerPowers_nonpos
    {Γ : ProperCone ℝ E} (hΓ : IsAcuteCone Γ)
    {s σ : ℝ} (hs : s ≤ 0) {p : ℕ} (hp : 1 ≤ p)
    (hσ : σ < -((Module.finrank ℝ E : ℝ) / 2) * ((p : ℝ) - 1) + (p : ℝ) * s) :
    ∃ (C : ℝ), 0 < C ∧
      ∀ (u : ConeSobolevSpace E Γ s),
        ∃ (up : ConeSobolevSpace E Γ σ),
          (up.1 : 𝓢'(E, ℂ)) = coneFourierPow p (u.1 : 𝓢'(E, ℂ)) ∧
            ‖up‖ ≤ C * ‖u‖ ^ p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp
  clear hp
  induction k generalizing σ with
  | zero =>
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_left] at hσ
    have hσ_le : σ ≤ s := by linarith
    refine ⟨1, zero_lt_one, fun u ↦ ?_⟩
    refine ⟨coneSobolevEmbed hσ_le u, ?_, ?_⟩
    · exact sobolevEmbed_toDistr hσ_le u.1
    · simpa [one_mul, pow_one] using norm_coneSobolevEmbed_le hσ_le u
  | succ k ih =>
    set m := 1 + k
    let δ : ℝ :=
      (-((Module.finrank ℝ E : ℝ) / 2) * (((m + 1 : ℕ) : ℝ) - 1) +
        ((m + 1 : ℕ) : ℝ) * s - σ) / 2
    have hδ_pos : 0 < δ := by
      dsimp [δ, m]
      push_cast at hσ ⊢
      linarith
    let σ' : ℝ := -((Module.finrank ℝ E : ℝ) / 2) * ((m : ℝ) - 1) + (m : ℝ) * s - δ
    have hσ' : σ' < -((Module.finrank ℝ E : ℝ) / 2) * ((m : ℝ) - 1) + (m : ℝ) * s := by
      dsimp [σ']; linarith
    obtain ⟨C₁, hC₁, ih₁⟩ := ih hσ'
    have hσ'_le0 : σ' ≤ 0 := by
      dsimp [σ']
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by simp [m]
      nlinarith [show (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) / 2 by positivity]
    have hs_le_half : s ≤ (Module.finrank ℝ E : ℝ) / 2 := by
      linarith [show (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) / 2 by positivity]
    have hσ_step : σ < -((Module.finrank ℝ E : ℝ) / 2) + σ' + s := by
      dsimp [σ', δ, m]
      push_cast at hσ ⊢
      linarith
    obtain ⟨C₂, hC₂, hprod⟩ := prop_product_part_a hΓ hσ'_le0 hs_le_half hσ_step
    refine ⟨C₂ * C₁, by positivity, fun u ↦ ?_⟩
    obtain ⟨up, hup_eq, hnorm₁⟩ := ih₁ u
    obtain ⟨-, w_sob, hw_eq, hnorm₂⟩ := hprod up u
    refine ⟨w_sob, ?_, ?_⟩
    · have hm_eq : 1 + (k + 1) = (k + 1) + 1 := by ring
      have hm_eq' : m = k + 1 := by dsimp [m]; ring
      rw [hw_eq, hup_eq, hm_eq, hm_eq']
      exact (coneFourierPow_succ_succ k (u.1 : 𝓢'(E, ℂ))).symm
    · calc
        ‖w_sob‖ ≤ C₂ * ‖up‖ * ‖u‖ := hnorm₂
        _ ≤ C₂ * (C₁ * ‖u‖ ^ m) * ‖u‖ := by gcongr
        _ = (C₂ * C₁) * ‖u‖ ^ (1 + (k + 1)) := by
              have : 1 + (k + 1) = m + 1 := by dsimp [m]; ring
              rw [this, pow_succ]; ring

/-- **Remark `\ref{rem:IntegerPowers}` (Case `0 < s ≤ n / 2`).** -/
theorem rem_integerPowers_pos_le_half_dim
    {Γ : ProperCone ℝ E} (hΓ : IsAcuteCone Γ)
    {s σ : ℝ} (hs_pos : 0 < s) (hs_half : s ≤ (Module.finrank ℝ E : ℝ) / 2)
    {p : ℕ} (hp : 1 ≤ p)
    (hσ : σ < -((Module.finrank ℝ E : ℝ) / 2) * ((p : ℝ) - 1) + ((p : ℝ) - 1) * s) :
    ∃ (C : ℝ), 0 < C ∧
      ∀ (u : ConeSobolevSpace E Γ s),
        ∃ (up : ConeSobolevSpace E Γ σ),
          (up.1 : 𝓢'(E, ℂ)) = coneFourierPow p (u.1 : 𝓢'(E, ℂ)) ∧
            ‖up‖ ≤ C * ‖u‖ ^ p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp
  clear hp
  induction k generalizing σ with
  | zero =>
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_left] at hσ
    have hσ_le : σ ≤ s := by linarith
    refine ⟨1, zero_lt_one, fun u ↦ ?_⟩
    refine ⟨coneSobolevEmbed hσ_le u, ?_, ?_⟩
    · exact sobolevEmbed_toDistr hσ_le u.1
    · simpa [one_mul, pow_one] using norm_coneSobolevEmbed_le hσ_le u
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk_ne
    · simp only [Nat.cast_add, Nat.cast_one, zero_add] at hσ
      have hσ_le_s : σ ≤ s := by linarith
      have hσ_b : σ < -((Module.finrank ℝ E : ℝ) / 2) + s := by linarith
      obtain ⟨C₂, hC₂, hprod⟩ := prop_product_part_b hΓ hs_pos.le hσ_le_s hσ_b
      refine ⟨C₂, hC₂, fun u ↦ ?_⟩
      obtain ⟨-, w_sob, hw_eq, hnorm₂⟩ := hprod u u
      refine ⟨w_sob, hw_eq, ?_⟩
      calc
        ‖w_sob‖ ≤ C₂ * ‖u‖ * ‖u‖ := hnorm₂
        _ = C₂ * ‖u‖ ^ (1 + 1) := by ring
    · set m := 1 + k
      let δ : ℝ :=
        (-((Module.finrank ℝ E : ℝ) / 2) * (((m + 1 : ℕ) : ℝ) - 1) +
          (((m + 1 : ℕ) : ℝ) - 1) * s - σ) / 2
      have hδ_pos : 0 < δ := by
        dsimp [δ, m]
        push_cast at hσ ⊢
        linarith
      let σ' : ℝ := -((Module.finrank ℝ E : ℝ) / 2) * ((m : ℝ) - 1) + ((m : ℝ) - 1) * s - δ
      have hσ' : σ' < -((Module.finrank ℝ E : ℝ) / 2) * ((m : ℝ) - 1) + ((m : ℝ) - 1) * s := by
        dsimp [σ']; linarith
      obtain ⟨C₁, hC₁, ih₁⟩ := ih hσ'
      have hσ'_le0 : σ' ≤ 0 := by
        dsimp [σ']
        have hm2 : (2 : ℝ) ≤ (m : ℝ) := by
          have : 2 ≤ m := by omega
          exact_mod_cast this
        nlinarith [show (0 : ℝ) ≤ (m : ℝ) - 1 by linarith]
      have hσ_step : σ < -((Module.finrank ℝ E : ℝ) / 2) + σ' + s := by
        dsimp [σ', δ, m]
        push_cast at hσ ⊢
        linarith
      obtain ⟨C₂, hC₂, hprod⟩ := prop_product_part_a hΓ hσ'_le0 hs_half hσ_step
      refine ⟨C₂ * C₁, by positivity, fun u ↦ ?_⟩
      obtain ⟨up, hup_eq, hnorm₁⟩ := ih₁ u
      obtain ⟨-, w_sob, hw_eq, hnorm₂⟩ := hprod up u
      refine ⟨w_sob, ?_, ?_⟩
      · have hm_eq : 1 + (k + 1) = (k + 1) + 1 := by ring
        have hm_eq' : m = k + 1 := by dsimp [m]; ring
        rw [hw_eq, hup_eq, hm_eq, hm_eq']
        exact (coneFourierPow_succ_succ k (u.1 : 𝓢'(E, ℂ))).symm
      · calc
          ‖w_sob‖ ≤ C₂ * ‖up‖ * ‖u‖ := hnorm₂
          _ ≤ C₂ * (C₁ * ‖u‖ ^ m) * ‖u‖ := by gcongr
          _ = (C₂ * C₁) * ‖u‖ ^ (1 + (k + 1)) := by
                have : 1 + (k + 1) = m + 1 := by dsimp [m]; ring
                rw [this, pow_succ]; ring

/-- **Remark `\ref{rem:IntegerPowers}` (Borderline case `s = n / 2`).** -/
theorem rem_integerPowers_half_dim
    {Γ : ProperCone ℝ E} (hΓ : IsAcuteCone Γ)
    (hn : 0 < Module.finrank ℝ E)
    {p : ℕ} (hp : 1 ≤ p) {σ : ℝ} (hσ : σ < 0) :
    ∃ (C : ℝ), 0 < C ∧
      ∀ (u : ConeSobolevSpace E Γ ((Module.finrank ℝ E : ℝ) / 2)),
        ∃ (up : ConeSobolevSpace E Γ σ),
          (up.1 : 𝓢'(E, ℂ)) = coneFourierPow p (u.1 : 𝓢'(E, ℂ)) ∧
            ‖up‖ ≤ C * ‖u‖ ^ p := by
  have hs_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) / 2 := by positivity
  have hσ' : σ < -((Module.finrank ℝ E : ℝ) / 2) * ((p : ℝ) - 1) +
      ((p : ℝ) - 1) * ((Module.finrank ℝ E : ℝ) / 2) := by linarith
  exact rem_integerPowers_pos_le_half_dim hΓ hs_pos le_rfl hp hσ'

/-- **Remark `\ref{rem:IntegerPowers}` (Supercritical algebra case `s > n / 2`).** -/
theorem rem_integerPowers_gt_half_dim
    {Γ : ProperCone ℝ E} (hΓ : IsAcuteCone Γ)
    {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) / 2 < s) {p : ℕ} (hp : 1 ≤ p) :
    ∃ (C : ℝ), 0 < C ∧
      ∀ (u : ConeSobolevSpace E Γ s),
        ∃ (up : ConeSobolevSpace E Γ s),
          (up.1 : 𝓢'(E, ℂ)) = coneFourierPow p (u.1 : 𝓢'(E, ℂ)) ∧
            ‖up‖ ≤ C * ‖u‖ ^ p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp
  clear hp
  obtain ⟨C₀, hC₀, hprod⟩ := prop_product_gt_half_dim hΓ hs
  induction k with
  | zero =>
    refine ⟨1, zero_lt_one, fun u ↦ ⟨u, rfl, by simp⟩⟩
  | succ k ih =>
    obtain ⟨C₁, hC₁, ih₁⟩ := ih
    refine ⟨C₀ * C₁, by positivity, fun u ↦ ?_⟩
    obtain ⟨up, hup_eq, hnorm₁⟩ := ih₁ u
    obtain ⟨-, w_sob, hw_eq, hnorm₂⟩ := hprod up u
    refine ⟨w_sob, ?_, ?_⟩
    · have hm_eq : 1 + (k + 1) = (k + 1) + 1 := by ring
      have hm_eq' : 1 + k = k + 1 := by ring
      rw [hw_eq, hup_eq, hm_eq, hm_eq']
      exact (coneFourierPow_succ_succ k (u.1 : 𝓢'(E, ℂ))).symm
    · calc
        ‖w_sob‖ ≤ C₀ * ‖up‖ * ‖u‖ := hnorm₂
        _ ≤ C₀ * (C₁ * ‖u‖ ^ (1 + k)) * ‖u‖ := by gcongr
        _ = (C₀ * C₁) * ‖u‖ ^ (1 + (k + 1)) := by
              have : 1 + (k + 1) = (1 + k) + 1 := by ring
              rw [this, pow_succ]; ring

end ProductBounds

section OneDimPowerBounds

/-- **Remark `\ref{rem:stosminus1}`** (`arXiv:2302.13772`, Section 5, `\eqref{eq:rangesPS}`).
In space dimension `n = 1`, for any closed half-ray `Γ` (`IsAcuteCone Γ`) and any `(p, s)` in
`LowRegularityAdmissible p s`, `u ∈ H^s_Γ(ℝ)` implies `u^p ∈ H^{s - 1}_Γ(ℝ)` with
`‖u^p‖_{H^{s - 1}} ≤ C ‖u‖_{H^s}^p`. -/
theorem rem_stosminus1
    {Γ : ProperCone ℝ (EuclideanSpace ℝ (Fin 1))} (hΓ : IsAcuteCone Γ)
    {p : ℕ} {s : ℝ} (hadm : LowRegularityAdmissible p s) :
    ∃ (C : ℝ), 0 < C ∧
      ∀ (u : ConeSobolevSpace (EuclideanSpace ℝ (Fin 1)) Γ s),
        ∃ (up : ConeSobolevSpace (EuclideanSpace ℝ (Fin 1)) Γ (s - 1)),
          (up.1 : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ)) =
            coneFourierPow p (u.1 : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ)) ∧
            ‖up‖ ≤ C * ‖u‖ ^ p := by
  have hp1 : 1 ≤ p := by have := hadm.two_le; omega
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) / 2 = 1 / 2 := by simp
  by_cases hs_gt : (1 : ℝ) / 2 < s
  · obtain ⟨C, hC, hpow⟩ :=
      rem_integerPowers_gt_half_dim hΓ (by rw [hfin]; exact hs_gt) hp1
    refine ⟨C, hC, fun u ↦ ?_⟩
    obtain ⟨ups, hups_eq, hnorm_s⟩ := hpow u
    refine ⟨coneSobolevEmbed (by linarith : s - 1 ≤ s) ups, ?_, ?_⟩
    · change (sobolevEmbed (by linarith : s - 1 ≤ s) ups.1 :
        𝓢'(EuclideanSpace ℝ (Fin 1), ℂ)) = _
      rw [sobolevEmbed_toDistr, hups_eq]
    · exact (norm_coneSobolevEmbed_le (by linarith : s - 1 ≤ s) ups).trans hnorm_s
  · push Not at hs_gt
    by_cases hs_nonpos : s ≤ 0
    · have hstrict : s - 1 < -((Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) / 2) *
          ((p : ℝ) - 1) + (p : ℝ) * s := by
        rw [hfin]
        rcases hadm with ⟨rfl, hs⟩ | ⟨hp3, hs⟩
        · norm_num at hs ⊢; linarith
        · have hp_ge3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
          have hden_pos : (0 : ℝ) < 2 * (p : ℝ) - 4 := by linarith
          have hmul : (1 / 2 - 1 / (2 * (p : ℝ) - 4)) * (2 * (p : ℝ) - 4) <
              s * (2 * (p : ℝ) - 4) := mul_lt_mul_of_pos_right hs hden_pos
          have hsimp : (1 / 2 - 1 / (2 * (p : ℝ) - 4)) * (2 * (p : ℝ) - 4) = (p : ℝ) - 3 := by
            field_simp; ring
          nlinarith
      exact rem_integerPowers_nonpos hΓ hs_nonpos hp1 hstrict
    · push Not at hs_nonpos
      have hs_half : s ≤ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) / 2 := by
        rw [hfin]; exact hs_gt
      have hstrict : s - 1 < -((Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) / 2) *
          ((p : ℝ) - 1) + ((p : ℝ) - 1) * s := by
        rw [hfin]
        rcases hadm with ⟨rfl, hs⟩ | ⟨hp3, hs⟩
        · norm_num at hs ⊢; linarith
        · have hp_ge3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
          have hden_pos : (0 : ℝ) < 2 * (p : ℝ) - 4 := by linarith
          have hmul : (1 / 2 - 1 / (2 * (p : ℝ) - 4)) * (2 * (p : ℝ) - 4) <
              s * (2 * (p : ℝ) - 4) := mul_lt_mul_of_pos_right hs hden_pos
          have hsimp : (1 / 2 - 1 / (2 * (p : ℝ) - 4)) * (2 * (p : ℝ) - 4) = (p : ℝ) - 3 := by
            field_simp; ring
          nlinarith
      exact rem_integerPowers_pos_le_half_dim hΓ hs_nonpos hs_half hp1 hstrict

end OneDimPowerBounds

end Papers.arxiv_2302_13772
