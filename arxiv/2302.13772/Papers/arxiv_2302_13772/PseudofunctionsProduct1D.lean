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

public import Papers.arxiv_2302_13772.PseudofunctionsFourier1D

/-!
# Half-Line Fourier Support and Fourier Products of `(x + i0)^λ`

This module proves Remark `\ref{rem:xplusi0}` (`Section 3`, lines 305–308) of Heiko Gimperlein and
Michael Oberguggenberger, *"Solutions to semilinear wave equations of very low regularity"*
(`arXiv:2302.13772`):

* `dsupport_fourier_xPlusI0Tempered`: for every `λ < 0`,
  `\mathrm{dsupp}(\mathcal{F}((x + i0)^λ)) \subseteq [0, \infty)`, i.e.
  `(x + i0)^λ \in \mathcal{S}'_{[0,\infty)}(\mathbb{R})`.
* `hasFourierProduct_xPlusI0Tempered` and `fourierProduct_xPlusI0Tempered`: for `λ₁ < 0` and
  `λ₂ < 0`, `(x + i0)^{λ₁}` and `(x + i0)^{λ₂}` admit a Fourier product in
  `\mathcal{S}'(\mathbb{R}, \mathbb{C})` equal to `(x + i0)^{λ₁ + λ₂}`.
* `rem_xplusi0`: every integer power `p ≥ 1` of `(x + i0)^λ` (`λ < 0`) exists as a Fourier
  product and equals `(x + i0)^{p λ}` (and stays in `\mathcal{S}'_{[0,\infty)}(\mathbb{R})`).

## Source correspondence

`main.tex`:
* Section 3 (`Remark \ref{rem:xplusi0}`, lines 305–308): `dsupport_fourier_xPlusI0Tempered`,
  `hasFourierProduct_xPlusI0Tempered`, `fourierProduct_xPlusI0Tempered`, `xPlusI0FourierPow`,
  `rem_xplusi0`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2302_13772

open Complex Filter FourierTransform MeasureTheory Metric Set TopologicalSpace Topology
open scoped Distributions ENNReal FourierTransform NNReal SchwartzMap

section PseudofunctionsProduct1D

/-- **Fourier support of `(x + i0)^λ`** (`Section 3`, Remark `\ref{rem:xplusi0}`, line 306):
For every `λ < 0`, `\mathrm{dsupp}(\mathcal{F}((x + i0)^λ)) \subseteq [0, \infty)`. -/
theorem dsupport_fourier_xPlusI0Tempered {lam : ℝ} (hlam : lam < 0) :
    Distribution.dsupport (FourierTransform.fourier (xPlusI0Tempered lam)) ⊆
      (nonnegHalfLineCone : Set ℝ) := by
  rw [fourier_xPlusI0Tempered hlam]
  have hvan : Distribution.IsVanishingOn
      (((((2 * Real.pi) ^ (-lam) / Real.Gamma (-lam) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (lam : ℂ) * Real.pi / 2)) •
        xiPlusTempered (μ := ((-lam - 1 : ℝ) : ℂ)) (by simp; linarith))
      (nonnegHalfLineCone : Set ℝ)ᶜ := by
    intro φ hφ
    rw [smul_apply, xiPlusTempered_def, temperedOfPolyLocInt_apply, smul_eq_mul]
    have hzero : ∫ ξ : ℝ, φ ξ * xiPlusFun ((-lam - 1 : ℝ) : ℂ) ξ = 0 := by
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      by_cases hξ0 : 0 < ξ
      · have hnot : ξ ∉ tsupport (φ : ℝ → ℂ) := fun hmem ↦ by
          have hmem' := hφ hmem
          rw [Set.mem_compl_iff, SetLike.mem_coe, mem_nonnegHalfLineCone_iff] at hmem'
          linarith
        have hφ0 : φ ξ = 0 := image_eq_zero_of_notMem_tsupport hnot
        simp [hφ0]
      · dsimp only
        rw [xiPlusFun_def, ite_eq_right hξ0, mul_zero]; rfl
    rw [hzero, mul_zero]
  have hdisj := (tempered_isVanishingOn_iff_disjoint_dsupport _
    nonnegHalfLineCone.isClosed.isOpen_compl).mp hvan
  exact Set.disjoint_compl_left_iff_subset.mp hdisj

/-- **Fourier product law for `(x + i0)^λ`**
(`Remark \ref{rem:xplusi0}` & `Proposition \ref{prop:NLW1D}`):
For any `λ₁ < 0` and `λ₂ < 0`, `(x + i0)^{λ₁}` and `(x + i0)^{λ₂}` admit a Fourier product in
`\mathcal{S}'(\mathbb{R}, \mathbb{C})` equal to `(x + i0)^{λ₁ + λ₂}`. -/
theorem hasFourierProduct_xPlusI0Tempered {lam₁ lam₂ : ℝ} (hlam₁ : lam₁ < 0) (hlam₂ : lam₂ < 0) :
    HasFourierProduct (xPlusI0Tempered lam₁) (xPlusI0Tempered lam₂)
      (xPlusI0Tempered (lam₁ + lam₂)) := by
  let c : ℝ → ℂ := fun μ ↦
    (((2 * Real.pi) ^ (-μ) / Real.Gamma (-μ) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (μ : ℂ) * Real.pi / 2)
  let fu : ℝ → ℂ := fun ξ ↦ c lam₁ * xiPlusFun ((-lam₁ - 1 : ℝ) : ℂ) ξ
  let fv : ℝ → ℂ := fun η ↦ c lam₂ * xiPlusFun ((-lam₂ - 1 : ℝ) : ℂ) η
  let fw : ℝ → ℂ := fun ξ ↦ c (lam₁ + lam₂) * xiPlusFun ((-(lam₁ + lam₂) - 1 : ℝ) : ℂ) ξ
  have hfu : IsPolyLocInt fu := by
    have h1 := isPolyLocInt_xiPlusFun (μ := ((-lam₁ - 1 : ℝ) : ℂ)) (by simp; linarith)
    refine ⟨h1.1.const_mul _, ?_⟩
    obtain ⟨N, hN⟩ := h1.2
    refine ⟨N, (hN.const_mul ‖c lam₁‖).congr (Filter.Eventually.of_forall fun ξ ↦ ?_)⟩
    dsimp only [fu]; rw [norm_mul (c lam₁)]; ring
  have hfv : IsPolyLocInt fv := by
    have h1 := isPolyLocInt_xiPlusFun (μ := ((-lam₂ - 1 : ℝ) : ℂ)) (by simp; linarith)
    refine ⟨h1.1.const_mul _, ?_⟩
    obtain ⟨N, hN⟩ := h1.2
    refine ⟨N, (hN.const_mul ‖c lam₂‖).congr (Filter.Eventually.of_forall fun η ↦ ?_)⟩
    dsimp only [fv]; rw [norm_mul (c lam₂)]; ring
  have hfw : IsPolyLocInt fw := by
    have h1 := isPolyLocInt_xiPlusFun (μ := ((-(lam₁ + lam₂) - 1 : ℝ) : ℂ))
      (by simp; linarith)
    refine ⟨h1.1.const_mul _, ?_⟩
    obtain ⟨N, hN⟩ := h1.2
    refine ⟨N, (hN.const_mul ‖c (lam₁ + lam₂)‖).congr (Filter.Eventually.of_forall fun ξ ↦ ?_)⟩
    dsimp only [fw]; rw [norm_mul (c (lam₁ + lam₂))]; ring
  have hrepr : ∀ (μ : ℝ) (hμ : μ < 0) (hpoly : IsPolyLocInt
      (fun ξ : ℝ ↦ c μ * xiPlusFun ((-μ - 1 : ℝ) : ℂ) ξ)),
      FourierTransform.fourier (xPlusI0Tempered μ) = temperedOfPolyLocInt _ hpoly := by
    intro μ hμ hpoly
    rw [fourier_xPlusI0Tempered hμ]
    ext φ
    rw [smul_apply, xiPlusTempered_def, temperedOfPolyLocInt_apply, temperedOfPolyLocInt_apply,
      smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp [c]; ring
  refine ⟨fu, fv, fw, hfu, hfv, hfw, hrepr lam₁ hlam₁ hfu, hrepr lam₂ hlam₂ hfv,
    Filter.Eventually.of_forall fun ξ ↦ ?_, hrepr (lam₁ + lam₂) (by linarith) hfw⟩
  by_cases hξ0 : 0 < ξ
  · have hbeta_scaled := Complex.betaIntegral_scaled
      ((-lam₂ : ℝ) : ℂ) ((-lam₁ : ℝ) : ℂ) hξ0
    rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simp; linarith) (by simp; linarith),
      Complex.Gamma_ofReal, Complex.Gamma_ofReal] at hbeta_scaled
    have hsum_Gamma : ((-lam₂ : ℝ) : ℂ) + ((-lam₁ : ℝ) : ℂ) =
        ((-(lam₁ + lam₂) : ℝ) : ℂ) := by push_cast; ring
    rw [hsum_Gamma, Complex.Gamma_ofReal] at hbeta_scaled
    have hconv_integrable : Integrable (fun η : ℝ ↦ fu (ξ - η) * fv η) volume := by
      have hint_Ioo : IntegrableOn
          (fun η : ℝ ↦
            c lam₁ * c lam₂ *
              (((η : ℂ) ^ ((-lam₂ : ℂ) - 1)) * (((ξ : ℂ) - (η : ℂ)) ^ ((-lam₁ : ℂ) - 1))))
          (Set.Ioo 0 ξ) := by
        refine Integrable.const_mul ?_ (c lam₁ * c lam₂)
        have hIoo_split : Set.Ioo (0 : ℝ) ξ = Set.Ioo 0 (ξ / 2) ∪ Set.Ico (ξ / 2) ξ :=
          (Set.Ioo_union_Ico_eq_Ioo (half_pos hξ0) (half_lt_self hξ0).le).symm
        rw [hIoo_split]
        have hmeas_b : AEStronglyMeasurable
            (fun η : ℝ ↦
              ((η : ℂ) ^ ((-lam₂ : ℂ) - 1)) * (((ξ : ℂ) - (η : ℂ)) ^ ((-lam₁ : ℂ) - 1)))
            volume :=
          ((continuous_ofReal.measurable.pow_const _).mul
            ((measurable_const.sub continuous_ofReal.measurable).pow_const _)).aestronglyMeasurable
        refine IntegrableOn.union ?_ ?_
        · let M1 : ℝ := max ((ξ / 2) ^ (-lam₁ - 1)) (ξ ^ (-lam₁ - 1))
          have hM1_nn : 0 ≤ M1 := le_trans (Real.rpow_nonneg (half_pos hξ0).le _) (le_max_left _ _)
          have hr1 := (intervalIntegral.intervalIntegrable_rpow' (r := -lam₂ - 1)
            (by linarith) (a := 0) (b := ξ / 2)).1
          refine ((hr1.mono_set Set.Ioo_subset_Ioc_self).const_mul M1).mono'
            hmeas_b.restrict ?_
          refine ae_restrict_of_forall_mem measurableSet_Ioo fun η hη ↦ ?_
          have hη0 : 0 < η := hη.1
          have hξη0 : 0 < ξ - η := by linarith [hη.2]
          have hsubC : ((ξ : ℂ) - (η : ℂ)) = ((ξ - η : ℝ) : ℂ) := by push_cast; rfl
          have he1 : ((-lam₂ : ℂ) - 1) = ((-lam₂ - 1 : ℝ) : ℂ) := by push_cast; ring
          have he2 : ((-lam₁ : ℂ) - 1) = ((-lam₁ - 1 : ℝ) : ℂ) := by push_cast; ring
          rw [hsubC, he1, he2, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hη0,
            Complex.norm_cpow_eq_rpow_re_of_pos hξη0, Complex.ofReal_re, Complex.ofReal_re,
            mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hη0.le _)
          by_cases hpow_sign : 0 ≤ -lam₁ - 1
          · exact le_trans (Real.rpow_le_rpow hξη0.le (by linarith [hη.1]) hpow_sign)
              (le_max_right _ _)
          · push Not at hpow_sign
            exact le_trans (Real.rpow_le_rpow_of_nonpos (half_pos hξ0) (by linarith [hη.2])
              hpow_sign.le) (le_max_left _ _)
        · let M2 : ℝ := max ((ξ / 2) ^ (-lam₂ - 1)) (ξ ^ (-lam₂ - 1))
          have hr2 := (intervalIntegral.intervalIntegrable_rpow' (r := -lam₁ - 1)
            (by linarith) (a := 0) (b := ξ / 2)).1
          have hr2' : IntegrableOn (fun η : ℝ ↦ (ξ - η) ^ (-lam₁ - 1)) (Set.Ico (ξ / 2) ξ) := by
            have hset : (fun η : ℝ ↦ ξ - η) ⁻¹' Set.Ioc 0 (ξ / 2) = Set.Ico (ξ / 2) ξ := by
              ext η; simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_Ico]; constructor <;>
                intro h <;> constructor <;> linarith [h.1, h.2]
            rw [← hset]
            exact ((Measure.measurePreserving_sub_left volume ξ).integrableOn_comp_preimage
              (MeasurableEquiv.subLeft ξ).measurableEmbedding).mpr hr2
          refine (hr2'.const_mul M2).mono' hmeas_b.restrict ?_
          refine ae_restrict_of_forall_mem measurableSet_Ico fun η hη ↦ ?_
          have hη0 : 0 < η := lt_of_lt_of_le (half_pos hξ0) hη.1
          have hξη0 : 0 < ξ - η := sub_pos.mpr hη.2
          have hsubC : ((ξ : ℂ) - (η : ℂ)) = ((ξ - η : ℝ) : ℂ) := by push_cast; rfl
          have he1 : ((-lam₂ : ℂ) - 1) = ((-lam₂ - 1 : ℝ) : ℂ) := by push_cast; ring
          have he2 : ((-lam₁ : ℂ) - 1) = ((-lam₁ - 1 : ℝ) : ℂ) := by push_cast; ring
          rw [hsubC, he1, he2, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hη0,
            Complex.norm_cpow_eq_rpow_re_of_pos hξη0, Complex.ofReal_re, Complex.ofReal_re]
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hξη0.le _)
          by_cases hpow_sign : 0 ≤ -lam₂ - 1
          · exact le_trans (Real.rpow_le_rpow hη0.le hη.2.le hpow_sign) (le_max_right _ _)
          · push Not at hpow_sign
            exact le_trans (Real.rpow_le_rpow_of_nonpos (half_pos hξ0) hη.1 hpow_sign.le)
              (le_max_left _ _)
      rw [← integrableOn_univ, ← Set.union_compl_self (Set.Ioo 0 ξ)]
      refine IntegrableOn.union ?_ ?_
      · refine hint_Ioo.congr_fun (fun η hη ↦ ?_) measurableSet_Ioo
        have hη0 : 0 < η := hη.1
        have hξη0 : 0 < ξ - η := sub_pos.mpr hη.2
        dsimp [fu, fv]
        rw [xiPlusFun_def, xiPlusFun_def, ite_eq_left hξη0, ite_eq_left hη0]
        have hsubC : ((ξ - η : ℝ) : ℂ) = (ξ : ℂ) - (η : ℂ) := by push_cast; rfl
        have he1 : ((-lam₁ - 1 : ℝ) : ℂ) = (-lam₁ : ℂ) - 1 := by push_cast; ring
        have he2 : ((-lam₂ - 1 : ℝ) : ℂ) = (-lam₂ : ℂ) - 1 := by push_cast; ring
        rw [hsubC, he1, he2]; ring
      · refine (integrableOn_zero (μ := volume) (s := (Set.Ioo 0 ξ)ᶜ)).congr_fun
          (fun η hη ↦ ?_) measurableSet_Ioo.compl
        rw [Set.mem_compl_iff, Set.mem_Ioo, not_and_or, not_lt, not_lt] at hη
        dsimp [fu, fv]
        rcases hη with hle0 | hgeξ
        · have hnot : ¬ (0 < η) := not_lt.mpr hle0
          rw [xiPlusFun_def, xiPlusFun_def, ite_eq_right hnot, mul_zero, mul_zero]
        · have hnot : ¬ (0 < ξ - η) := by linarith
          rw [xiPlusFun_def, ite_eq_right hnot, mul_zero, zero_mul]
    refine ⟨hconv_integrable, ?_⟩
    rw [← integral_add_compl measurableSet_Ioo hconv_integrable]
    · have hcompl0 : (∫ η : ℝ in (Set.Ioo 0 ξ)ᶜ, fu (ξ - η) * fv η) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun η hη ↦ ?_
        rw [Set.mem_compl_iff, Set.mem_Ioo, not_and_or, not_lt, not_lt] at hη
        dsimp [fu, fv]
        rcases hη with hle0 | hgeξ
        · rw [xiPlusFun_def, xiPlusFun_def, ite_eq_right (not_lt.mpr hle0), mul_zero, mul_zero]
        · rw [xiPlusFun_def, ite_eq_right (show ¬ (0 < ξ - η) by linarith), mul_zero, zero_mul]
      rw [hcompl0, add_zero]
      have hIoo_eq : (∫ η : ℝ in Set.Ioo 0 ξ, fu (ξ - η) * fv η) =
          c lam₁ * c lam₂ *
            (∫ η in (0 : ℝ)..ξ,
              ((η : ℂ) ^ ((-lam₂ : ℂ) - 1)) * (((ξ : ℂ) - (η : ℂ)) ^ ((-lam₁ : ℂ) - 1))) := by
        rw [intervalIntegral.integral_of_le hξ0.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
          ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun η hη ↦ ?_
        have hη0 : 0 < η := hη.1
        have hξη0 : 0 < ξ - η := sub_pos.mpr hη.2
        dsimp [fu, fv]
        rw [xiPlusFun_def, xiPlusFun_def, ite_eq_left hξη0, ite_eq_left hη0]
        have hsubC : ((ξ - η : ℝ) : ℂ) = (ξ : ℂ) - (η : ℂ) := by push_cast; rfl
        have he1 : ((-lam₁ - 1 : ℝ) : ℂ) = (-lam₁ : ℂ) - 1 := by push_cast; ring
        have he2 : ((-lam₂ - 1 : ℝ) : ℂ) = (-lam₂ : ℂ) - 1 := by push_cast; ring
        rw [hsubC, he1, he2]; ring
      push_cast at hbeta_scaled
      rw [hIoo_eq, hbeta_scaled]
      dsimp [fw, c]
      rw [xiPlusFun_def, ite_eq_left hξ0]
      have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
      have hpow_2pi : (2 * Real.pi) ^ (-(lam₁ + lam₂)) =
          (2 * Real.pi) ^ (-lam₁) * (2 * Real.pi) ^ (-lam₂) := by
        rw [← Real.rpow_add h2pi_pos]; congr 1; ring
      have hexp_sum : Complex.exp (Complex.I * ((lam₁ + lam₂ : ℝ) : ℂ) * Real.pi / 2) =
          Complex.exp (Complex.I * (lam₁ : ℂ) * Real.pi / 2) *
            Complex.exp (Complex.I * (lam₂ : ℂ) * Real.pi / 2) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hexp_ξ : -((lam₁ : ℂ) + (lam₂ : ℂ)) - 1 =
          ((-(lam₁ + lam₂) - 1 : ℝ) : ℂ) := by push_cast; ring
      have hG1_ne : ((Real.Gamma (-lam₁) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (show 0 < -lam₁ by linarith)).ne'
      have hG2_ne : ((Real.Gamma (-lam₂) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (show 0 < -lam₂ by linarith)).ne'
      rw [hpow_2pi, hexp_sum, hexp_ξ, Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_div,
        Complex.ofReal_mul]
      field_simp
  · have hzero_fn : (fun η : ℝ ↦ fu (ξ - η) * fv η) = 0 := by
      ext η
      dsimp [fu, fv]
      by_cases hη0 : 0 < η
      · have hnot : ¬ (0 < ξ - η) := by linarith
        rw [xiPlusFun_def, ite_eq_right hnot, mul_zero, zero_mul]
      · rw [xiPlusFun_def, xiPlusFun_def, ite_eq_right hη0, mul_zero, mul_zero]
    rw [hzero_fn]
    refine ⟨integrable_zero _ _ _, ?_⟩
    dsimp [fw]
    rw [xiPlusFun_def, ite_eq_right hξ0, mul_zero]
    exact integral_zero ℝ ℂ |>.symm

/-- Explicit Fourier-product formula `(x + i0)^{λ₁} · (x + i0)^{λ₂} = (x + i0)^{λ₁ + λ₂}`
for `λ₁ < 0` and `λ₂ < 0`. -/
theorem fourierProduct_xPlusI0Tempered {lam₁ lam₂ : ℝ} (hlam₁ : lam₁ < 0) (hlam₂ : lam₂ < 0) :
    fourierProduct (xPlusI0Tempered lam₁) (xPlusI0Tempered lam₂) =
      xPlusI0Tempered (lam₁ + lam₂) :=
  fourierProduct_eq_of_hasFourierProduct (hasFourierProduct_xPlusI0Tempered hlam₁ hlam₂)

/-- `p`-fold Fourier-product power of `(x + i0)^λ` for `p ≥ 1`. -/
def xPlusI0FourierPow (lam : ℝ) : ℕ → 𝓢'(ℝ, ℂ)
  | 0 => xPlusI0Tempered 0
  | 1 => xPlusI0Tempered lam
  | p + 2 => fourierProduct (xPlusI0FourierPow lam (p + 1)) (xPlusI0Tempered lam)

@[simp]
theorem xPlusI0FourierPow_one (lam : ℝ) :
    xPlusI0FourierPow lam 1 = xPlusI0Tempered lam :=
  rfl

@[simp]
theorem xPlusI0FourierPow_succ_succ (lam : ℝ) (p : ℕ) :
    xPlusI0FourierPow lam (p + 2) =
      fourierProduct (xPlusI0FourierPow lam (p + 1)) (xPlusI0Tempered lam) :=
  rfl

/-- **Remark `\ref{rem:xplusi0}`** (`Section 3`, lines 305–308):
For every `λ < 0`, `(x + i0)^λ` belongs to `\mathcal{S}'_{[0,\infty)}(\mathbb{R})`, and every
positive integer power `p ≥ 1` exists in the sense of the Fourier product and equals
`(x + i0)^{p λ}` (and in particular stays in `\mathcal{S}'_{[0,\infty)}(\mathbb{R})`). -/
theorem rem_xplusi0 {lam : ℝ} (hlam : lam < 0) :
    xPlusI0Tempered lam ∈ ConeTemperedDistribution nonnegHalfLineCone ∧
      ∀ p : ℕ, 1 ≤ p →
        xPlusI0FourierPow lam p = xPlusI0Tempered ((p : ℝ) * lam) ∧
        xPlusI0FourierPow lam p ∈ ConeTemperedDistribution nonnegHalfLineCone := by
  refine ⟨dsupport_fourier_xPlusI0Tempered hlam, fun p hp ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  induction m with
  | zero =>
    simp only [xPlusI0FourierPow, Nat.cast_one, one_mul]
    exact ⟨trivial, dsupport_fourier_xPlusI0Tempered hlam⟩
  | succ m ih =>
    obtain ⟨heq, _⟩ := ih (by omega)
    have hm1_pos : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    have hmul_lt : ((m + 1 : ℕ) : ℝ) * lam < 0 := mul_neg_of_pos_of_neg hm1_pos hlam
    have hpow_eq : xPlusI0FourierPow lam (m + 2) = xPlusI0Tempered (((m + 2 : ℕ) : ℝ) * lam) := by
      simp only [xPlusI0FourierPow, heq, fourierProduct_xPlusI0Tempered hmul_lt hlam]
      congr 1; push_cast; ring
    have hm2_pos : (0 : ℝ) < (m + 2 : ℕ) := Nat.cast_pos.mpr (by omega)
    refine ⟨hpow_eq, ?_⟩
    rw [hpow_eq]
    exact dsupport_fourier_xPlusI0Tempered (mul_neg_of_pos_of_neg hm2_pos hlam)

end PseudofunctionsProduct1D

end Papers.arxiv_2302_13772
