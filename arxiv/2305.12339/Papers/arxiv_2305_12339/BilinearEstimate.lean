module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shirong Chen, Yi C. Huang, Shaozhen Xu, "On
   the bilinear estimate of Ozawa and Rogers for the one-dimensional Klein-Gordon equation and
   some related lower Jacobian estimates", arXiv:2305.12339, https://arxiv.org/abs/2305.12339v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_12339.PlancherelIdentity

import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Bilinear Estimates for the One-Dimensional Klein–Gordon Equation

This module formalizes Section 1 and Section 4 of
Chen, Huang, and Xu (`arXiv:2305.12339`), building on the Fourier definitions, change of variables,
canonical $L^2(\mathbb{R})$ unitary propagator `MeasureTheory.Lp.kleinGordonPropagator`, and
Ozawa–Rogers space-time Plancherel identity imported from
`Papers.arxiv_2305_12339.PlancherelIdentity`:
1. A general `ENNReal` (`∫⁻`) and `ℝ`-valued bilinear reduction from  for any
   symmetric weight $W(\xi_1, \xi_2)$ bounding $J(\xi_1, \xi_2)^{-1}$ on
   $\Omega = \{(\xi_1, \xi_2) \in \mathbb{R}^2 : \xi_1 < \xi_2\}$, together with its extension
   `bilinear_estimate_of_jacobian_inv_bound_lp` to arbitrary $L^2(\mathbb{R})$ initial data via
   frequency cutoff approximation and Fatou's lemma.
2. The new spherical-weight bilinear estimate in `ℝ`-valued product,
   inner-product, Fubini-iterated, `ENNReal` (`∫⁻`), general $L^2(\mathbb{R})$
   (`chen_huang_xu_bilinear_estimate_lp`, `chen_huang_xu_bilinear_estimate_lp_inner`), and
   $L^1 \cap L^2$ (`chen_huang_xu_bilinear_estimate_lp_of_memLp`) forms.
3. The classical Ozawa–Rogers bilinear estimate in `ℝ`-valued product,
   Fubini-iterated, `ENNReal` (`∫⁻`), general $L^2(\mathbb{R})$
   (`ozawa_rogers_bilinear_estimate_lp`), and $L^1 \cap L^2$
   (`ozawa_rogers_bilinear_estimate_lp_of_memLp`) forms.

## Main declarations

* `Papers.arxiv_2305_12339.bilinear_estimate_of_jacobian_inv_bound_ofHat`,
  `Papers.arxiv_2305_12339.bilinear_estimate_of_jacobian_inv_bound_ofHat_ennreal`,
  `Papers.arxiv_2305_12339.bilinear_estimate_of_jacobian_inv_bound`,
  `Papers.arxiv_2305_12339.bilinear_estimate_of_jacobian_inv_bound_lp`: general Jacobian-inverse
  bilinear reductions for frequency amplitudes, $L^1$ Fourier data, and general $L^2(\mathbb{R})$
  initial data.
* `Papers.arxiv_2305_12339.chen_huang_xu_bilinear_estimate`,
  `Papers.arxiv_2305_12339.chen_huang_xu_bilinear_estimate_inner`,
  `Papers.arxiv_2305_12339.chen_huang_xu_bilinear_estimate_iterated`,
  `Papers.arxiv_2305_12339.chen_huang_xu_bilinear_estimate_ennreal`,
  `Papers.arxiv_2305_12339.chen_huang_xu_bilinear_estimate_lp`,
  `Papers.arxiv_2305_12339.chen_huang_xu_bilinear_estimate_lp_inner`,
  `Papers.arxiv_2305_12339.chen_huang_xu_bilinear_estimate_lp_of_memLp`: Theorem `thm1` /
  .
* `Papers.arxiv_2305_12339.ozawa_rogers_bilinear_estimate`,
  `Papers.arxiv_2305_12339.ozawa_rogers_bilinear_estimate_iterated`,
  `Papers.arxiv_2305_12339.ozawa_rogers_bilinear_estimate_ennreal`,
  `Papers.arxiv_2305_12339.ozawa_rogers_bilinear_estimate_lp`,
  `Papers.arxiv_2305_12339.ozawa_rogers_bilinear_estimate_lp_of_memLp`: Theorem `thmA`.
-/

public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2305_12339

section BilinearEstimates

private theorem integrableOn_kernel_of_jacobian_inv_bound {g₁ g₂ : ℝ → ℂ} {W : ℝ × ℝ → ℝ}
    (hdisj : AEDisjoint volume (Function.support g₁) (Function.support g₂))
    (hg₁ : Integrable g₁) (hg₂ : Integrable g₂)
    (hW_symm : ∀ ξ₁ ξ₂ : ℝ, W (ξ₂, ξ₁) = W (ξ₁, ξ₂))
    (hW_bound : ∀ p ∈ upperHalfFreqPlane, (kgJacobianReal p.1 p.2)⁻¹ ≤ W p)
    (hrhs : Integrable (fun p : ℝ × ℝ ↦ ‖g₁ p.1‖ ^ 2 * ‖g₂ p.2‖ ^ 2 * W p)) :
    IntegrableOn (fun p : ℝ × ℝ ↦
      ‖symmFreqKernelOfHat g₁ g₂ p.1 p.2‖ ^ 2 / kgJacobianReal p.1 p.2) upperHalfFreqPlane := by
  have hswap_rhs : Integrable (fun p : ℝ × ℝ ↦ ‖g₁ p.2‖ ^ 2 * ‖g₂ p.1‖ ^ 2 * W p) := by
    have hmp : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume :=
      Measure.measurePreserving_swap
    have hcomp := (hmp.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mpr hrhs
    refine hcomp.congr (.of_forall fun p ↦ ?_)
    dsimp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap]
    change _ * W (p.2, p.1) = _
    rw [hW_symm]
  have hF_W_int : Integrable (fun p : ℝ × ℝ ↦ ‖symmFreqKernelOfHat g₁ g₂ p.1 p.2‖ ^ 2 * W p) := by
    have hsum_int : Integrable (fun p : ℝ × ℝ ↦
        (1 / 4 : ℝ) *
          (‖g₁ p.1‖ ^ 2 * ‖g₂ p.2‖ ^ 2 * W p + ‖g₁ p.2‖ ^ 2 * ‖g₂ p.1‖ ^ 2 * W p)) :=
      (hrhs.add hswap_rhs).const_mul (1 / 4 : ℝ)
    refine hsum_int.congr ?_
    filter_upwards [normSq_symmFreqKernelOfHat_ae_of_aedisjoint hdisj] with p hp
    rw [hp]
    ring
  have hF_meas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ ‖symmFreqKernelOfHat g₁ g₂ p.1 p.2‖ ^ 2 / kgJacobianReal p.1 p.2)
      (volume.restrict upperHalfFreqPlane) := by
    have hg₁_1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ g₁ p.1) volume :=
      hg₁.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have hg₁_2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ g₁ p.2) volume :=
      hg₁.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    have hg₂_1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ g₂ p.1) volume :=
      hg₂.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have hg₂_2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ g₂ p.2) volume :=
      hg₂.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    have hF : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
        ‖symmFreqKernelOfHat g₁ g₂ p.1 p.2‖ ^ 2) volume :=
      ((((hg₁_1.mul hg₂_2).add (hg₁_2.mul hg₂_1)).const_mul (1 / 2 : ℂ)).norm.pow 2)
    have hJ : Continuous (fun p : ℝ × ℝ ↦ kgJacobianReal p.1 p.2) := by
      simp only [kgJacobianReal_def]
      exact continuous_abs.comp
        ((continuous_unitSlope.comp continuous_fst).sub
          (continuous_unitSlope.comp continuous_snd))
    exact (hF.mul hJ.measurable.inv.aestronglyMeasurable).mono_measure Measure.restrict_le_self
  refine hF_W_int.integrableOn.mono' hF_meas ?_
  filter_upwards [ae_restrict_mem measurableSet_upperHalfFreqPlane] with p hp
  rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (kgJacobianReal_nonneg p.1 p.2)),
    div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (hW_bound p hp) (sq_nonneg _)

/-- General bilinear reduction from Equation  (`ozawa_rogers_plancherel_identity_ofHat`)
for frequency-space amplitudes with almost-everywhere disjoint supports and any symmetric weight
$W(\xi_1, \xi_2)$ bounding $J(\xi_1, \xi_2)^{-1}$ on $\Omega = \{\xi_1 < \xi_2\}$. -/
theorem bilinear_estimate_of_jacobian_inv_bound_ofHat {g₁ g₂ : ℝ → ℂ} {W : ℝ × ℝ → ℝ}
    (hdisj : AEDisjoint volume (Function.support g₁) (Function.support g₂))
    (hg₁ : Integrable g₁) (hg₂ : Integrable g₂)
    (hW_symm : ∀ ξ₁ ξ₂ : ℝ, W (ξ₂, ξ₁) = W (ξ₁, ξ₂))
    (hW_bound : ∀ p ∈ upperHalfFreqPlane, (kgJacobianReal p.1 p.2)⁻¹ ≤ W p)
    (hrhs : Integrable (fun p : ℝ × ℝ ↦ ‖g₁ p.1‖ ^ 2 * ‖g₂ p.2‖ ^ 2 * W p)) :
    ∫ q : ℝ × ℝ, ‖kgPropagatorOfHat g₁ q.1 q.2 * kgPropagatorOfHat g₂ q.1 q.2‖ ^ 2 ≤
      (2 * Real.pi)⁻¹ ^ 2 *
        ∫ p : ℝ × ℝ, ‖g₁ p.1‖ ^ 2 * ‖g₂ p.2‖ ^ 2 * W p := by
  have hswap_rhs : Integrable (fun p : ℝ × ℝ ↦ ‖g₁ p.2‖ ^ 2 * ‖g₂ p.1‖ ^ 2 * W p) := by
    have hmp : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume :=
      Measure.measurePreserving_swap
    have hcomp := (hmp.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mpr hrhs
    refine hcomp.congr (.of_forall fun p ↦ ?_)
    dsimp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap]
    change _ * W (p.2, p.1) = _
    rw [hW_symm]
  have hF_W_int : Integrable (fun p : ℝ × ℝ ↦ ‖symmFreqKernelOfHat g₁ g₂ p.1 p.2‖ ^ 2 * W p) := by
    have hsum_int : Integrable (fun p : ℝ × ℝ ↦
        (1 / 4 : ℝ) *
          (‖g₁ p.1‖ ^ 2 * ‖g₂ p.2‖ ^ 2 * W p + ‖g₁ p.2‖ ^ 2 * ‖g₂ p.1‖ ^ 2 * W p)) :=
      (hrhs.add hswap_rhs).const_mul (1 / 4 : ℝ)
    refine hsum_int.congr ?_
    filter_upwards [normSq_symmFreqKernelOfHat_ae_of_aedisjoint hdisj] with p hp
    rw [hp]
    ring
  have hpt_bound : ∀ p ∈ upperHalfFreqPlane,
      ‖symmFreqKernelOfHat g₁ g₂ p.1 p.2‖ ^ 2 / kgJacobianReal p.1 p.2 ≤
        ‖symmFreqKernelOfHat g₁ g₂ p.1 p.2‖ ^ 2 * W p := by
    intro p hp
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (hW_bound p hp) (sq_nonneg _)
  have hkernel : IntegrableOn (fun p : ℝ × ℝ ↦
      ‖symmFreqKernelOfHat g₁ g₂ p.1 p.2‖ ^ 2 / kgJacobianReal p.1 p.2) upperHalfFreqPlane :=
    integrableOn_kernel_of_jacobian_inv_bound hdisj hg₁ hg₂ hW_symm hW_bound hrhs
  have hfold : ∫ p in upperHalfFreqPlane, ‖symmFreqKernelOfHat g₁ g₂ p.1 p.2‖ ^ 2 * W p =
      (1 / 2 : ℝ) * ∫ p : ℝ × ℝ, ‖symmFreqKernelOfHat g₁ g₂ p.1 p.2‖ ^ 2 * W p := by
    have hsymm_FW : ∀ ξ₁ ξ₂ : ℝ,
        ‖symmFreqKernelOfHat g₁ g₂ ξ₂ ξ₁‖ ^ 2 * W (ξ₂, ξ₁) =
          ‖symmFreqKernelOfHat g₁ g₂ ξ₁ ξ₂‖ ^ 2 * W (ξ₁, ξ₂) := by
      intro ξ₁ ξ₂
      rw [symmFreqKernelOfHat_comm, hW_symm]
    have h2 := integral_eq_two_mul_setIntegral_upperHalf hF_W_int hsymm_FW
    rw [smul_eq_mul] at h2
    linarith
  have hrhs_fold : ∫ p : ℝ × ℝ, ‖symmFreqKernelOfHat g₁ g₂ p.1 p.2‖ ^ 2 * W p =
      (1 / 2 : ℝ) * ∫ p : ℝ × ℝ, ‖g₁ p.1‖ ^ 2 * ‖g₂ p.2‖ ^ 2 * W p := by
    have hmp : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume :=
      Measure.measurePreserving_swap
    have hswap_int :
        ∫ p : ℝ × ℝ, ‖g₁ p.2‖ ^ 2 * ‖g₂ p.1‖ ^ 2 * W p =
        ∫ p : ℝ × ℝ, ‖g₁ p.1‖ ^ 2 * ‖g₂ p.2‖ ^ 2 * W p := by
      rw [← hmp.integral_comp MeasurableEquiv.prodComm.measurableEmbedding
        (fun p : ℝ × ℝ ↦ ‖g₁ p.1‖ ^ 2 * ‖g₂ p.2‖ ^ 2 * W p)]
      refine integral_congr_ae (.of_forall fun p ↦ ?_)
      simp only [Prod.fst_swap, Prod.snd_swap]
      change _ = _ * W (p.2, p.1)
      rw [hW_symm]
    have hrew : (fun p : ℝ × ℝ ↦ ‖symmFreqKernelOfHat g₁ g₂ p.1 p.2‖ ^ 2 * W p) =ᵐ[volume]
        fun p : ℝ × ℝ ↦
          (1 / 4 : ℝ) *
            (‖g₁ p.1‖ ^ 2 * ‖g₂ p.2‖ ^ 2 * W p + ‖g₁ p.2‖ ^ 2 * ‖g₂ p.1‖ ^ 2 * W p) := by
      filter_upwards [normSq_symmFreqKernelOfHat_ae_of_aedisjoint hdisj] with p hp
      rw [hp]
      ring
    rw [integral_congr_ae hrew, integral_const_mul, integral_add hrhs hswap_rhs, hswap_int]
    ring
  calc
    ∫ q : ℝ × ℝ, ‖kgPropagatorOfHat g₁ q.1 q.2 * kgPropagatorOfHat g₂ q.1 q.2‖ ^ 2
      = 4 / (2 * Real.pi) ^ 2 *
          ∫ p in upperHalfFreqPlane,
            ‖symmFreqKernelOfHat g₁ g₂ p.1 p.2‖ ^ 2 / kgJacobianReal p.1 p.2 :=
        ozawa_rogers_plancherel_identity_ofHat hg₁ hg₂ hkernel
    _ ≤ 4 / (2 * Real.pi) ^ 2 *
          ∫ p in upperHalfFreqPlane, ‖symmFreqKernelOfHat g₁ g₂ p.1 p.2‖ ^ 2 * W p := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact setIntegral_mono_on hkernel hF_W_int.integrableOn measurableSet_upperHalfFreqPlane
          hpt_bound
    _ = 4 / (2 * Real.pi) ^ 2 *
          ((1 / 2 : ℝ) *
            ((1 / 2 : ℝ) *
              ∫ p : ℝ × ℝ, ‖g₁ p.1‖ ^ 2 * ‖g₂ p.2‖ ^ 2 * W p)) := by
        rw [hfold, hrhs_fold]
    _ = (2 * Real.pi)⁻¹ ^ 2 *
          ∫ p : ℝ × ℝ, ‖g₁ p.1‖ ^ 2 * ‖g₂ p.2‖ ^ 2 * W p := by
        ring

/-- General bilinear reduction from Equation  (`ozawa_rogers_plancherel_identity`) for
any symmetric weight $W(\xi_1, \xi_2)$ bounding $J(\xi_1, \xi_2)^{-1}$ on
$\Omega = \{\xi_1 < \xi_2\}$. -/
theorem bilinear_estimate_of_jacobian_inv_bound {f₁ f₂ : ℝ → ℂ} {W : ℝ × ℝ → ℝ}
    (hdisj : Disjoint (Function.support (fourierHat f₁)) (Function.support (fourierHat f₂)))
    (hf₁ : Integrable (fourierHat f₁)) (hf₂ : Integrable (fourierHat f₂))
    (hW_symm : ∀ ξ₁ ξ₂ : ℝ, W (ξ₂, ξ₁) = W (ξ₁, ξ₂))
    (hW_bound : ∀ p ∈ upperHalfFreqPlane, (kgJacobianReal p.1 p.2)⁻¹ ≤ W p)
    (hrhs : Integrable (fun p : ℝ × ℝ ↦ ‖fourierHat f₁ p.1‖ ^ 2 * ‖fourierHat f₂ p.2‖ ^ 2 * W p)) :
    ∫ q : ℝ × ℝ, ‖kgPropagator f₁ q.1 q.2 * kgPropagator f₂ q.1 q.2‖ ^ 2 ≤
      (2 * Real.pi)⁻¹ ^ 2 *
        ∫ p : ℝ × ℝ, ‖fourierHat f₁ p.1‖ ^ 2 * ‖fourierHat f₂ p.2‖ ^ 2 * W p :=
  bilinear_estimate_of_jacobian_inv_bound_ofHat hdisj.aedisjoint hf₁ hf₂ hW_symm hW_bound hrhs

private theorem bilinear_estimate_of_jacobian_inv_bound_iterated {f₁ f₂ : ℝ → ℂ} {W : ℝ × ℝ → ℝ}
    (hdisj : Disjoint (Function.support (fourierHat f₁)) (Function.support (fourierHat f₂)))
    (hf₁ : Integrable (fourierHat f₁)) (hf₂ : Integrable (fourierHat f₂))
    (hW_symm : ∀ ξ₁ ξ₂ : ℝ, W (ξ₂, ξ₁) = W (ξ₁, ξ₂))
    (hW_bound : ∀ p ∈ upperHalfFreqPlane, (kgJacobianReal p.1 p.2)⁻¹ ≤ W p)
    (hrhs : Integrable (fun p : ℝ × ℝ ↦ ‖fourierHat f₁ p.1‖ ^ 2 * ‖fourierHat f₂ p.2‖ ^ 2 * W p)) :
    ∫ t : ℝ, ∫ x : ℝ, ‖kgPropagator f₁ t x * kgPropagator f₂ t x‖ ^ 2 ≤
      (2 * Real.pi)⁻¹ ^ 2 *
        ∫ p : ℝ × ℝ, ‖fourierHat f₁ p.1‖ ^ 2 * ‖fourierHat f₂ p.2‖ ^ 2 * W p := by
  have hkernel := integrableOn_kernel_of_jacobian_inv_bound
    hdisj.aedisjoint hf₁ hf₂ hW_symm hW_bound hrhs
  have hint := integrable_norm_sq_kgPropagator_mul hf₁ hf₂ hkernel
  rw [Measure.volume_eq_prod] at hint
  rw [← integral_prod _ hint, ← Measure.volume_eq_prod]
  exact bilinear_estimate_of_jacobian_inv_bound hdisj hf₁ hf₂ hW_symm hW_bound hrhs

/-- General extended non-negative (`ENNReal`) bilinear reduction from Equation  for
frequency-space amplitudes with almost-everywhere disjoint supports and any measurable symmetric
weight $W(\xi_1, \xi_2)$ bounding $J(\xi_1, \xi_2)^{-1}$ on $\Omega = \{\xi_1 < \xi_2\}$. -/
theorem bilinear_estimate_of_jacobian_inv_bound_ofHat_ennreal {g₁ g₂ : ℝ → ℂ}
    {W : ℝ × ℝ → ℝ}
    (hdisj : AEDisjoint volume (Function.support g₁) (Function.support g₂))
    (hg₁ : Integrable g₁) (hg₂ : Integrable g₂)
    (hW_meas : AEStronglyMeasurable W volume)
    (hW_symm : ∀ ξ₁ ξ₂ : ℝ, W (ξ₂, ξ₁) = W (ξ₁, ξ₂))
    (hW_bound : ∀ p ∈ upperHalfFreqPlane, (kgJacobianReal p.1 p.2)⁻¹ ≤ W p) :
    ∫⁻ q : ℝ × ℝ, ‖kgPropagatorOfHat g₁ q.1 q.2 * kgPropagatorOfHat g₂ q.1 q.2‖ₑ ^ 2 ≤
      ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ 2) *
        ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (‖g₁ p.1‖ ^ 2 * ‖g₂ p.2‖ ^ 2 * W p) := by
  let Φ : ℝ × ℝ → ℝ := fun p ↦ ‖g₁ p.1‖ ^ 2 * ‖g₂ p.2‖ ^ 2 * W p
  have hae_ne : ∀ᵐ p : ℝ × ℝ ∂volume, p.1 ≠ p.2 :=
    compl_mem_ae_iff.mpr volume_diag_eq_zero
  have hW_nn : 0 ≤ᵐ[volume] W := by
    filter_upwards [hae_ne] with p hp_ne
    rcases lt_or_gt_of_ne hp_ne with hp1 | hp2
    · exact le_trans (inv_nonneg.mpr (kgJacobianReal_nonneg p.1 p.2)) (hW_bound p hp1)
    · have hmem : (p.2, p.1) ∈ upperHalfFreqPlane := hp2
      have hle := le_trans (inv_nonneg.mpr (kgJacobianReal_nonneg p.2 p.1))
        (hW_bound (p.2, p.1) hmem)
      rwa [hW_symm p.1 p.2] at hle
  have hΦ_nn : 0 ≤ᵐ[volume] Φ := by
    filter_upwards [hW_nn] with p hpW
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hpW
  have hΦ_meas : AEStronglyMeasurable Φ volume := by
    have hg₁_1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ g₁ p.1) volume :=
      hg₁.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have hg₂_2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ g₂ p.2) volume :=
      hg₂.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    exact ((hg₁_1.norm.pow 2).mul (hg₂_2.norm.pow 2)).mul hW_meas
  by_cases hrhs : Integrable Φ
  · have hkernel := integrableOn_kernel_of_jacobian_inv_bound hdisj hg₁ hg₂ hW_symm hW_bound hrhs
    have hint_lhs := integrable_norm_sq_kgPropagatorOfHat_mul hg₁ hg₂ hkernel
    have hle := bilinear_estimate_of_jacobian_inv_bound_ofHat hdisj hg₁ hg₂ hW_symm hW_bound hrhs
    have hofReal := ENNReal.ofReal_le_ofReal hle
    rw [ofReal_integral_eq_lintegral_ofReal hint_lhs (.of_forall fun _ ↦ sq_nonneg _),
      ENNReal.ofReal_mul (sq_nonneg _), ofReal_integral_eq_lintegral_ofReal hrhs hΦ_nn] at hofReal
    refine le_trans ?_ hofReal
    refine le_of_eq (lintegral_congr_ae (.of_forall fun q ↦ ?_))
    dsimp only
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  · have htop : ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (Φ p) = ⊤ := by
      have hnot_fin : ¬ HasFiniteIntegral Φ volume := fun hfin ↦ hrhs ⟨hΦ_meas, hfin⟩
      rw [hasFiniteIntegral_iff_eNorm, not_lt, top_le_iff] at hnot_fin
      rw [← hnot_fin]
      refine lintegral_congr_ae ?_
      filter_upwards [hΦ_nn] with p hp
      exact (Real.eNorm_eq_ofReal hp).symm
    have hc_ne : ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ 2) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      positivity
    rw [htop, ENNReal.mul_top hc_ne]
    exact le_top

private theorem chen_huang_xu_weight_bound {p : ℝ × ℝ} (hp : p ∈ upperHalfFreqPlane) :
    (kgJacobianReal p.1 p.2)⁻¹ ≤
      (1 - ((1 : ℝ) + p.1 * p.2) /
        (Real.sqrt (1 + p.1 ^ 2) * Real.sqrt (1 + p.2 ^ 2)))⁻¹ := by
  have hkg := kg_unit_vector_ineq (le_of_lt hp)
  have hden_pos : 0 < 1 - ((1 : ℝ) + p.1 * p.2) /
      (Real.sqrt (1 + p.1 ^ 2) * Real.sqrt (1 + p.2 ^ 2)) := by
    have hlt := inner_kgUnitVec_lt_one_of_ne (ne_of_lt hp)
    rw [inner_kgUnitVec] at hlt
    linarith
  have hJ_eq : kgJacobianReal p.1 p.2 =
      p.2 / Real.sqrt (1 + p.2 ^ 2) - p.1 / Real.sqrt (1 + p.1 ^ 2) := by
    rw [kgJacobianReal_def, abs_sub_comm, abs_of_pos (sub_pos.mpr (strictMono_unitSlope hp)),
      unitSlope_def, unitSlope_def]
  rw [hJ_eq]
  exact inv_anti₀ hden_pos hkg

private theorem ozawa_rogers_weight_bound {p : ℝ × ℝ} (hp : p ∈ upperHalfFreqPlane) :
    (kgJacobianReal p.1 p.2)⁻¹ ≤
      (1 + p.1 ^ 2) ^ ((3 : ℝ) / 4) * (1 + p.2 ^ 2) ^ ((3 : ℝ) / 4) / |p.2 - p.1| := by
  have hlt : p.1 < p.2 := hp
  have hor := ozawa_rogers_elementary_ineq (le_of_lt hlt)
  have hden_pos : 0 < (p.2 - p.1) /
      ((1 + p.2 ^ 2) ^ ((3 : ℝ) / 4) * (1 + p.1 ^ 2) ^ ((3 : ℝ) / 4)) := by
    have hsub : 0 < p.2 - p.1 := sub_pos.mpr hlt
    positivity
  have hJ_eq : kgJacobianReal p.1 p.2 =
      p.2 / Real.sqrt (1 + p.2 ^ 2) - p.1 / Real.sqrt (1 + p.1 ^ 2) := by
    rw [kgJacobianReal_def, abs_sub_comm, abs_of_pos (sub_pos.mpr (strictMono_unitSlope hlt)),
      unitSlope_def, unitSlope_def]
  have hinv := inv_anti₀ hden_pos hor
  rw [inv_div, ← abs_of_pos (sub_pos.mpr hlt), mul_comm ((1 + p.2 ^ 2) ^ _)] at hinv
  rwa [hJ_eq]

/-- **Theorem `thm1` / Equation  (Chen, Huang, and Xu)**:
Suppose $\mathrm{supp}(\widehat{f_1}) \cap \mathrm{supp}(\widehat{f_2}) = \emptyset$.
Then
$$\left\|e^{it\sqrt{1-\Delta}}f_1 e^{it\sqrt{1-\Delta}}f_2\right\|_{L^2_{t,x}(\mathbb{R}^{1+1})}^2
  \leq \frac{1}{(2\pi)^2} \int_{\mathbb{R}^2} |\widehat{f_1}(\xi_1)|^2 |\widehat{f_2}(\xi_2)|^2
  \left(1 - \frac{(1, \xi_1) \cdot (1, \xi_2)}{\sqrt{1+\xi_1^2}\sqrt{1+\xi_2^2}}\right)^{-1}
  d\xi_1\,d\xi_2.$$ -/
theorem chen_huang_xu_bilinear_estimate {f₁ f₂ : ℝ → ℂ}
    (hdisj : Disjoint (Function.support (fourierHat f₁)) (Function.support (fourierHat f₂)))
    (hf₁ : Integrable (fourierHat f₁)) (hf₂ : Integrable (fourierHat f₂))
    (hrhs : Integrable (fun p : ℝ × ℝ ↦
      ‖fourierHat f₁ p.1‖ ^ 2 * ‖fourierHat f₂ p.2‖ ^ 2 *
        (1 - ((1 : ℝ) + p.1 * p.2) /
          (Real.sqrt (1 + p.1 ^ 2) * Real.sqrt (1 + p.2 ^ 2)))⁻¹)) :
    ∫ q : ℝ × ℝ, ‖kgPropagator f₁ q.1 q.2 * kgPropagator f₂ q.1 q.2‖ ^ 2 ≤
      (2 * Real.pi)⁻¹ ^ 2 *
        ∫ p : ℝ × ℝ,
          ‖fourierHat f₁ p.1‖ ^ 2 * ‖fourierHat f₂ p.2‖ ^ 2 *
            (1 - ((1 : ℝ) + p.1 * p.2) /
              (Real.sqrt (1 + p.1 ^ 2) * Real.sqrt (1 + p.2 ^ 2)))⁻¹ :=
  bilinear_estimate_of_jacobian_inv_bound hdisj hf₁ hf₂
    (fun ξ₁ ξ₂ ↦ by dsimp only; ring) (fun _ hp ↦ chen_huang_xu_weight_bound hp) hrhs

/-- Spherical inner-product formulation of `chen_huang_xu_bilinear_estimate` using `⟪kgUnitVec
p.1, kgUnitVec p.2⟫_ℝ`. -/
theorem chen_huang_xu_bilinear_estimate_inner {f₁ f₂ : ℝ → ℂ}
    (hdisj : Disjoint (Function.support (fourierHat f₁)) (Function.support (fourierHat f₂)))
    (hf₁ : Integrable (fourierHat f₁)) (hf₂ : Integrable (fourierHat f₂))
    (hrhs : Integrable (fun p : ℝ × ℝ ↦
      ‖fourierHat f₁ p.1‖ ^ 2 * ‖fourierHat f₂ p.2‖ ^ 2 *
        (1 - ⟪kgUnitVec p.1, kgUnitVec p.2⟫_ℝ)⁻¹)) :
    ∫ q : ℝ × ℝ, ‖kgPropagator f₁ q.1 q.2 * kgPropagator f₂ q.1 q.2‖ ^ 2 ≤
      (2 * Real.pi)⁻¹ ^ 2 *
        ∫ p : ℝ × ℝ,
          ‖fourierHat f₁ p.1‖ ^ 2 * ‖fourierHat f₂ p.2‖ ^ 2 *
            (1 - ⟪kgUnitVec p.1, kgUnitVec p.2⟫_ℝ)⁻¹ := by
  simp only [inner_kgUnitVec] at hrhs ⊢
  exact chen_huang_xu_bilinear_estimate hdisj hf₁ hf₂ hrhs

/-- Fubini-iterated space-time form of `chen_huang_xu_bilinear_estimate`. -/
theorem chen_huang_xu_bilinear_estimate_iterated {f₁ f₂ : ℝ → ℂ}
    (hdisj : Disjoint (Function.support (fourierHat f₁)) (Function.support (fourierHat f₂)))
    (hf₁ : Integrable (fourierHat f₁)) (hf₂ : Integrable (fourierHat f₂))
    (hrhs : Integrable (fun p : ℝ × ℝ ↦
      ‖fourierHat f₁ p.1‖ ^ 2 * ‖fourierHat f₂ p.2‖ ^ 2 *
        (1 - ((1 : ℝ) + p.1 * p.2) /
          (Real.sqrt (1 + p.1 ^ 2) * Real.sqrt (1 + p.2 ^ 2)))⁻¹)) :
    ∫ t : ℝ, ∫ x : ℝ, ‖kgPropagator f₁ t x * kgPropagator f₂ t x‖ ^ 2 ≤
      (2 * Real.pi)⁻¹ ^ 2 *
        ∫ p : ℝ × ℝ,
          ‖fourierHat f₁ p.1‖ ^ 2 * ‖fourierHat f₂ p.2‖ ^ 2 *
            (1 - ((1 : ℝ) + p.1 * p.2) /
              (Real.sqrt (1 + p.1 ^ 2) * Real.sqrt (1 + p.2 ^ 2)))⁻¹ :=
  bilinear_estimate_of_jacobian_inv_bound_iterated hdisj hf₁ hf₂
    (fun ξ₁ ξ₂ ↦ by dsimp only; ring) (fun _ hp ↦ chen_huang_xu_weight_bound hp) hrhs

/-- Extended non-negative (`ENNReal`) form of `chen_huang_xu_bilinear_estimate`, holding
unconditionally without requiring integrability of the right-hand side. -/
theorem chen_huang_xu_bilinear_estimate_ennreal {f₁ f₂ : ℝ → ℂ}
    (hdisj : Disjoint (Function.support (fourierHat f₁)) (Function.support (fourierHat f₂)))
    (hf₁ : Integrable (fourierHat f₁)) (hf₂ : Integrable (fourierHat f₂)) :
    ∫⁻ q : ℝ × ℝ, ‖kgPropagator f₁ q.1 q.2 * kgPropagator f₂ q.1 q.2‖ₑ ^ 2 ≤
      ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ 2) *
        ∫⁻ p : ℝ × ℝ,
          ENNReal.ofReal
            (‖fourierHat f₁ p.1‖ ^ 2 * ‖fourierHat f₂ p.2‖ ^ 2 *
              (1 - ((1 : ℝ) + p.1 * p.2) /
                (Real.sqrt (1 + p.1 ^ 2) * Real.sqrt (1 + p.2 ^ 2)))⁻¹) := by
  have hW_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
      (1 - ((1 : ℝ) + p.1 * p.2) /
        (Real.sqrt (1 + p.1 ^ 2) * Real.sqrt (1 + p.2 ^ 2)))⁻¹) volume := by
    have hnum : Continuous (fun p : ℝ × ℝ ↦ (1 : ℝ) + p.1 * p.2) := by fun_prop
    have hden : Continuous (fun p : ℝ × ℝ ↦
        Real.sqrt (1 + p.1 ^ 2) * Real.sqrt (1 + p.2 ^ 2)) := by fun_prop
    exact (Measurable.const_sub (hnum.measurable.div hden.measurable) 1).inv.aestronglyMeasurable
  exact bilinear_estimate_of_jacobian_inv_bound_ofHat_ennreal
    hdisj.aedisjoint hf₁ hf₂ hW_meas
    (fun ξ₁ ξ₂ ↦ by dsimp only; ring)
    (fun _ hp ↦ chen_huang_xu_weight_bound hp)

/-- **Theorem `thmA` (Ozawa–Rogers bilinear estimate for the 1D Klein–Gordon equation)**:
Suppose $\mathrm{supp}(\widehat{f_1}) \cap \mathrm{supp}(\widehat{f_2}) = \emptyset$.
Then
$$\left\|e^{it\sqrt{1-\Delta}}f_1 e^{it\sqrt{1-\Delta}}f_2\right\|_{L^2_{t,x}(\mathbb{R}^{1+1})}^2
  \leq \frac{1}{(2\pi)^2} \int_{\mathbb{R}^2} |\widehat{f_1}(\xi_1)|^2 |\widehat{f_2}(\xi_2)|^2
  (1 + \xi_1^2)^{3/4}(1 + \xi_2^2)^{3/4} \frac{d\xi_1\,d\xi_2}{|\xi_2 - \xi_1|}.$$ -/
theorem ozawa_rogers_bilinear_estimate {f₁ f₂ : ℝ → ℂ}
    (hdisj : Disjoint (Function.support (fourierHat f₁)) (Function.support (fourierHat f₂)))
    (hf₁ : Integrable (fourierHat f₁)) (hf₂ : Integrable (fourierHat f₂))
    (hrhs : Integrable (fun p : ℝ × ℝ ↦
      ‖fourierHat f₁ p.1‖ ^ 2 * ‖fourierHat f₂ p.2‖ ^ 2 *
        (1 + p.1 ^ 2) ^ ((3 : ℝ) / 4) * (1 + p.2 ^ 2) ^ ((3 : ℝ) / 4) / |p.2 - p.1|)) :
    ∫ q : ℝ × ℝ, ‖kgPropagator f₁ q.1 q.2 * kgPropagator f₂ q.1 q.2‖ ^ 2 ≤
      (2 * Real.pi)⁻¹ ^ 2 *
        ∫ p : ℝ × ℝ,
          ‖fourierHat f₁ p.1‖ ^ 2 * ‖fourierHat f₂ p.2‖ ^ 2 *
            (1 + p.1 ^ 2) ^ ((3 : ℝ) / 4) * (1 + p.2 ^ 2) ^ ((3 : ℝ) / 4) / |p.2 - p.1| := by
  have hrhs' : Integrable (fun p : ℝ × ℝ ↦
      ‖fourierHat f₁ p.1‖ ^ 2 * ‖fourierHat f₂ p.2‖ ^ 2 *
        ((1 + p.1 ^ 2) ^ ((3 : ℝ) / 4) * (1 + p.2 ^ 2) ^ ((3 : ℝ) / 4) / |p.2 - p.1|)) := by
    refine hrhs.congr (.of_forall fun p ↦ ?_)
    dsimp only
    ring
  have hmain := bilinear_estimate_of_jacobian_inv_bound
    (W := fun p : ℝ × ℝ ↦
      (1 + p.1 ^ 2) ^ ((3 : ℝ) / 4) * (1 + p.2 ^ 2) ^ ((3 : ℝ) / 4) / |p.2 - p.1|)
    hdisj hf₁ hf₂
    (fun ξ₁ ξ₂ ↦ by dsimp only; rw [abs_sub_comm]; ring)
    (fun _ hp ↦ ozawa_rogers_weight_bound hp)
    hrhs'
  refine hmain.trans_eq ?_
  congr 1
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only
  ring

/-- Fubini-iterated space-time form of `ozawa_rogers_bilinear_estimate`. -/
theorem ozawa_rogers_bilinear_estimate_iterated {f₁ f₂ : ℝ → ℂ}
    (hdisj : Disjoint (Function.support (fourierHat f₁)) (Function.support (fourierHat f₂)))
    (hf₁ : Integrable (fourierHat f₁)) (hf₂ : Integrable (fourierHat f₂))
    (hrhs : Integrable (fun p : ℝ × ℝ ↦
      ‖fourierHat f₁ p.1‖ ^ 2 * ‖fourierHat f₂ p.2‖ ^ 2 *
        (1 + p.1 ^ 2) ^ ((3 : ℝ) / 4) * (1 + p.2 ^ 2) ^ ((3 : ℝ) / 4) / |p.2 - p.1|)) :
    ∫ t : ℝ, ∫ x : ℝ, ‖kgPropagator f₁ t x * kgPropagator f₂ t x‖ ^ 2 ≤
      (2 * Real.pi)⁻¹ ^ 2 *
        ∫ p : ℝ × ℝ,
          ‖fourierHat f₁ p.1‖ ^ 2 * ‖fourierHat f₂ p.2‖ ^ 2 *
            (1 + p.1 ^ 2) ^ ((3 : ℝ) / 4) * (1 + p.2 ^ 2) ^ ((3 : ℝ) / 4) / |p.2 - p.1| := by
  have hrhs' : Integrable (fun p : ℝ × ℝ ↦
      ‖fourierHat f₁ p.1‖ ^ 2 * ‖fourierHat f₂ p.2‖ ^ 2 *
        ((1 + p.1 ^ 2) ^ ((3 : ℝ) / 4) * (1 + p.2 ^ 2) ^ ((3 : ℝ) / 4) / |p.2 - p.1|)) := by
    refine hrhs.congr (.of_forall fun p ↦ ?_)
    dsimp only
    ring
  have hmain := bilinear_estimate_of_jacobian_inv_bound_iterated
    (W := fun p : ℝ × ℝ ↦
      (1 + p.1 ^ 2) ^ ((3 : ℝ) / 4) * (1 + p.2 ^ 2) ^ ((3 : ℝ) / 4) / |p.2 - p.1|)
    hdisj hf₁ hf₂
    (fun ξ₁ ξ₂ ↦ by dsimp only; rw [abs_sub_comm]; ring)
    (fun _ hp ↦ ozawa_rogers_weight_bound hp)
    hrhs'
  refine hmain.trans_eq ?_
  congr 1
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only
  ring

/-- Extended non-negative (`ENNReal`) form of `ozawa_rogers_bilinear_estimate`,
holding unconditionally without requiring integrability of the right-hand side. -/
theorem ozawa_rogers_bilinear_estimate_ennreal {f₁ f₂ : ℝ → ℂ}
    (hdisj : Disjoint (Function.support (fourierHat f₁)) (Function.support (fourierHat f₂)))
    (hf₁ : Integrable (fourierHat f₁)) (hf₂ : Integrable (fourierHat f₂)) :
    ∫⁻ q : ℝ × ℝ, ‖kgPropagator f₁ q.1 q.2 * kgPropagator f₂ q.1 q.2‖ₑ ^ 2 ≤
      ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ 2) *
        ∫⁻ p : ℝ × ℝ,
          ENNReal.ofReal
            (‖fourierHat f₁ p.1‖ ^ 2 * ‖fourierHat f₂ p.2‖ ^ 2 *
              (1 + p.1 ^ 2) ^ ((3 : ℝ) / 4) * (1 + p.2 ^ 2) ^ ((3 : ℝ) / 4) / |p.2 - p.1|) := by
  have hW_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
      (1 + p.1 ^ 2) ^ ((3 : ℝ) / 4) * (1 + p.2 ^ 2) ^ ((3 : ℝ) / 4) / |p.2 - p.1|) volume := by
    have hnum : Continuous (fun p : ℝ × ℝ ↦
        (1 + p.1 ^ 2) ^ ((3 : ℝ) / 4) * (1 + p.2 ^ 2) ^ ((3 : ℝ) / 4)) := by fun_prop
    have hden : Continuous (fun p : ℝ × ℝ ↦ |p.2 - p.1|) := by fun_prop
    exact (hnum.measurable.div hden.measurable).aestronglyMeasurable
  have hmain := bilinear_estimate_of_jacobian_inv_bound_ofHat_ennreal
    (W := fun p : ℝ × ℝ ↦
      (1 + p.1 ^ 2) ^ ((3 : ℝ) / 4) * (1 + p.2 ^ 2) ^ ((3 : ℝ) / 4) / |p.2 - p.1|)
    hdisj.aedisjoint hf₁ hf₂ hW_meas
    (fun ξ₁ ξ₂ ↦ by dsimp only; rw [abs_sub_comm]; ring)
    (fun _ hp ↦ ozawa_rogers_weight_bound hp)
  refine hmain.trans_eq ?_
  congr 1
  refine lintegral_congr_ae (.of_forall fun p ↦ congrArg ENNReal.ofReal ?_)
  ring

private theorem integrable_indicator_Icc_of_memLp {g : ℝ → ℂ}
    (hg : MemLp g 2 volume) (n : ℕ) :
    Integrable ((Set.Icc (-(n : ℝ)) n).indicator g) := by
  refine IntegrableOn.integrable_indicator ?_ measurableSet_Icc
  have hconst : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc (-(n : ℝ)) n) :=
    integrableOn_const (hs := by simp [Real.volume_Icc])
  have hsq : IntegrableOn (fun ξ : ℝ ↦ ‖g ξ‖ ^ 2) (Set.Icc (-(n : ℝ)) n) :=
    hg.norm.integrable_sq.integrableOn
  refine (hconst.add hsq).mono' hg.aestronglyMeasurable.restrict (.of_forall fun ξ ↦ ?_)
  rw [Pi.add_apply]
  nlinarith [sq_nonneg (‖g ξ‖ - 1), norm_nonneg (g ξ)]

private theorem tendsto_bochnerPlancherelSymm_indicator_Icc
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Tendsto (fun n : ℕ ↦
      (Lp.bochnerPlancherelEquiv ℝ ℂ).symm
        (((((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ)) •
          ((memLp_fourierHatLp f).indicator measurableSet_Icc.nullMeasurableSet).toLp
            ((Set.Icc (-(n : ℝ)) n).indicator (fourierHatLp f))))
      atTop (𝓝 f) := by
  let g : ℕ → ℝ → ℂ := fun n ↦ (Set.Icc (-(n : ℝ)) n).indicator (fourierHatLp f)
  have hg_memLp : ∀ n : ℕ, MemLp (g n) 2 volume := fun n ↦
    (memLp_fourierHatLp f).indicator measurableSet_Icc.nullMeasurableSet
  have heLp : Tendsto (fun n : ℕ ↦ eLpNorm (g n - fourierHatLp f) 2 volume) atTop (𝓝 0) := by
    refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (m := volume) (l := atTop) (C := 1)
      (by norm_num) (.of_forall fun n ↦ (hg_memLp n).aestronglyMeasurable)
      (memLp_fourierHatLp f) (.of_forall fun n ↦ .of_forall fun ξ ↦ ?_) (.of_forall fun ξ ↦ ?_)
    · simp only [ENNReal.coe_one, one_mul]
      by_cases hξ : ξ ∈ Set.Icc (-(n : ℝ)) n
      · simp [g, hξ]
      · simp [g, hξ]
    · refine tendsto_const_nhds.congr' ?_
      rw [Filter.EventuallyEq, eventually_atTop]
      refine ⟨Nat.ceil |ξ|, fun n hn ↦ ?_⟩
      have hle : |ξ| ≤ (n : ℝ) := (Nat.le_ceil |ξ|).trans (Nat.cast_le.mpr hn)
      have hmem : ξ ∈ Set.Icc (-(n : ℝ)) n := abs_le.mp hle
      exact (Set.indicator_of_mem hmem (fourierHatLp f)).symm
  have h_toLp : Tendsto (fun n : ℕ ↦ (hg_memLp n).toLp (g n)) atTop
      (𝓝 ((memLp_fourierHatLp f).toLp (fourierHatLp f))) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' g hg_memLp (fourierHatLp f)
      (memLp_fourierHatLp f)).mpr heLp
  let c : ℂ := (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ)
  have heq : c • (memLp_fourierHatLp f).toLp (fourierHatLp f) =
      Lp.bochnerPlancherelEquiv ℝ ℂ f := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul c ((memLp_fourierHatLp f).toLp (fourierHatLp f)),
      (memLp_fourierHatLp f).coeFn_toLp] with ξ hξ1 hξ2
    rw [hξ1, Pi.smul_apply, smul_eq_mul, hξ2, fourierHatLp_def]
    have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    have hpow : (2 * Real.pi) ^ (-(1 : ℝ) / 2) * (2 * Real.pi) ^ ((1 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hpi_pos]
      norm_num
    have hc1 : c * (((2 * Real.pi) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) = 1 := by
      dsimp only [c]
      rw [← Complex.ofReal_mul]
      exact mod_cast hpow
    rw [← mul_assoc, hc1, one_mul]
  have hsmul : Tendsto (fun n : ℕ ↦ c • (hg_memLp n).toLp (g n)) atTop
      (𝓝 (Lp.bochnerPlancherelEquiv ℝ ℂ f)) := by
    rw [← heq]
    exact h_toLp.const_smul c
  have hsymm := (Lp.bochnerPlancherelEquiv ℝ ℂ).symm.continuous.continuousAt.tendsto.comp hsmul
  simpa only [Function.comp_def, (Lp.bochnerPlancherelEquiv ℝ ℂ).symm_apply_apply] using hsymm

private theorem continuous_kgPropagatorOfHat {g : ℝ → ℂ} (hg : Integrable g) :
    Continuous (fun q : ℝ × ℝ ↦ kgPropagatorOfHat g q.1 q.2) := by
  have hfun : (fun q : ℝ × ℝ ↦ kgPropagatorOfHat g q.1 q.2) =
      fun q : ℝ × ℝ ↦
        (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
          ∫ ξ : ℝ, g ξ * Complex.exp (Complex.I * (q.2 * ξ + q.1 * Real.sqrt (1 + ξ ^ 2))) := by
    ext q
    exact kgPropagatorOfHat_def g q.1 q.2
  rw [hfun]
  refine continuous_const.mul ?_
  refine continuous_of_dominated (bound := fun ξ : ℝ ↦ ‖g ξ‖) ?_ ?_ hg.norm ?_
  · intro q
    exact hg.aestronglyMeasurable.mul (by fun_prop)
  · intro q
    refine .of_forall fun ξ ↦ ?_
    rw [norm_mul]
    have hre : (Complex.I * ((q.2 : ℂ) * (ξ : ℂ) + (q.1 : ℂ) * Real.sqrt (1 + ξ ^ 2))).re = 0 := by
      simp
    rw [Complex.norm_exp, hre, Real.exp_zero, mul_one]
  · refine .of_forall fun ξ ↦ ?_
    fun_prop

private theorem lintegral_mul_enorm_sq_le_liminf {u v : ℕ → Lp ℂ 2 (volume : Measure ℝ)}
    {u₀ v₀ : Lp ℂ 2 (volume : Measure ℝ)}
    (hu : Tendsto u atTop (𝓝 u₀)) (hv : Tendsto v atTop (𝓝 v₀)) :
    ∫⁻ x : ℝ, ‖u₀ x * v₀ x‖ₑ ^ 2 ≤
      liminf (fun n : ℕ ↦ ∫⁻ x : ℝ, ‖(u n) x * (v n) x‖ₑ ^ 2) atTop := by
  let F : ℕ → ℝ≥0∞ := fun n ↦ ∫⁻ x : ℝ, ‖(u n) x * (v n) x‖ₑ ^ 2
  obtain ⟨φ, hφ_lim, hφ_top⟩ := exists_seq_tendsto_liminf (f := atTop) (u := F)
  have hu_meas : TendstoInMeasure volume (fun k ↦ ⇑(u (φ k))) atTop (⇑u₀) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) ?_
    exact ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' u u₀).mp hu).comp hφ_top
  obtain ⟨ψ₁, hψ₁_mono, hψ₁_ae⟩ := hu_meas.exists_seq_tendsto_ae
  have hv_meas : TendstoInMeasure volume (fun j ↦ ⇑(v (φ (ψ₁ j)))) atTop (⇑v₀) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) ?_
    exact (((Lp.tendsto_Lp_iff_tendsto_eLpNorm' v v₀).mp hv).comp hφ_top).comp
      hψ₁_mono.tendsto_atTop
  obtain ⟨ψ₂, hψ₂_mono, hψ₂_ae⟩ := hv_meas.exists_seq_tendsto_ae
  let θ : ℕ → ℕ := fun m ↦ φ (ψ₁ (ψ₂ m))
  have hu_ae : ∀ᵐ x : ℝ ∂volume, Tendsto (fun m ↦ (u (θ m)) x) atTop (𝓝 (u₀ x)) := by
    filter_upwards [hψ₁_ae] with x hx
    exact hx.comp hψ₂_mono.tendsto_atTop
  have hprod_ae : ∀ᵐ x : ℝ ∂volume,
      Tendsto (fun m ↦ ‖(u (θ m)) x * (v (θ m)) x‖ₑ ^ 2) atTop (𝓝 (‖u₀ x * v₀ x‖ₑ ^ 2)) := by
    filter_upwards [hu_ae, hψ₂_ae] with x hxu hxv
    exact ((ENNReal.continuous_pow 2).continuousAt.tendsto).comp ((hxu.mul hxv).eNorm)
  have hlim_eq : (fun x : ℝ ↦ ‖u₀ x * v₀ x‖ₑ ^ 2) =ᵐ[volume]
      fun x : ℝ ↦ liminf (fun m ↦ ‖(u (θ m)) x * (v (θ m)) x‖ₑ ^ 2) atTop := by
    filter_upwards [hprod_ae] with x hx
    exact hx.liminf_eq.symm
  have h_meas : ∀ m : ℕ,
      AEMeasurable (fun x : ℝ ↦ ‖(u (θ m)) x * (v (θ m)) x‖ₑ ^ 2) volume := fun m ↦
    (((Lp.aestronglyMeasurable (u (θ m))).mul
      (Lp.aestronglyMeasurable (v (θ m)))).eNorm).pow_const 2
  have hF_lim : Tendsto (fun m ↦ F (θ m)) atTop (𝓝 (liminf F atTop)) :=
    (hφ_lim.comp hψ₁_mono.tendsto_atTop).comp hψ₂_mono.tendsto_atTop
  calc
    ∫⁻ x : ℝ, ‖u₀ x * v₀ x‖ₑ ^ 2
      = ∫⁻ x : ℝ, liminf (fun m ↦ ‖(u (θ m)) x * (v (θ m)) x‖ₑ ^ 2) atTop :=
        lintegral_congr_ae hlim_eq
    _ ≤ liminf (fun m ↦ F (θ m)) atTop := lintegral_liminf_le' h_meas
    _ = liminf F atTop := hF_lim.liminf_eq

/-- General $L^2(\mathbb{R})$ bilinear reduction from Equation  for arbitrary
$f_1, f_2 \in L^2(\mathbb{R})$ with almost-everywhere disjoint Fourier supports and any measurable
symmetric weight $W(\xi_1, \xi_2)$ bounding $J(\xi_1, \xi_2)^{-1}$ on
$\Omega = \{\xi_1 < \xi_2\}$. -/
theorem bilinear_estimate_of_jacobian_inv_bound_lp {f₁ f₂ : Lp ℂ 2 (volume : Measure ℝ)}
    {W : ℝ × ℝ → ℝ}
    (hdisj : AEDisjoint volume (Function.support (fourierHatLp f₁))
      (Function.support (fourierHatLp f₂)))
    (hW_meas : AEStronglyMeasurable W volume)
    (hW_symm : ∀ ξ₁ ξ₂ : ℝ, W (ξ₂, ξ₁) = W (ξ₁, ξ₂))
    (hW_bound : ∀ p ∈ upperHalfFreqPlane, (kgJacobianReal p.1 p.2)⁻¹ ≤ W p) :
    ∫⁻ t : ℝ, ∫⁻ x : ℝ,
        ‖(MeasureTheory.Lp.kleinGordonPropagator ℂ 1 t f₁) x *
          (MeasureTheory.Lp.kleinGordonPropagator ℂ 1 t f₂) x‖ₑ ^ 2 ≤
      ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ 2) *
        ∫⁻ p : ℝ × ℝ,
          ENNReal.ofReal (‖fourierHatLp f₁ p.1‖ ^ 2 * ‖fourierHatLp f₂ p.2‖ ^ 2 * W p) := by
  let g₁ : ℕ → ℝ → ℂ := fun n ↦ (Set.Icc (-(n : ℝ)) n).indicator (fourierHatLp f₁)
  let g₂ : ℕ → ℝ → ℂ := fun n ↦ (Set.Icc (-(n : ℝ)) n).indicator (fourierHatLp f₂)
  have hg₁_memLp : ∀ n : ℕ, MemLp (g₁ n) 2 volume := fun n ↦
    (memLp_fourierHatLp f₁).indicator measurableSet_Icc.nullMeasurableSet
  have hg₂_memLp : ∀ n : ℕ, MemLp (g₂ n) 2 volume := fun n ↦
    (memLp_fourierHatLp f₂).indicator measurableSet_Icc.nullMeasurableSet
  have hg₁_int : ∀ n : ℕ, Integrable (g₁ n) := fun n ↦
    integrable_indicator_Icc_of_memLp (memLp_fourierHatLp f₁) n
  have hg₂_int : ∀ n : ℕ, Integrable (g₂ n) := fun n ↦
    integrable_indicator_Icc_of_memLp (memLp_fourierHatLp f₂) n
  let c : ℂ := (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ)
  let f₁ₙ : ℕ → Lp ℂ 2 volume := fun n ↦
    (Lp.bochnerPlancherelEquiv ℝ ℂ).symm (c • (hg₁_memLp n).toLp (g₁ n))
  let f₂ₙ : ℕ → Lp ℂ 2 volume := fun n ↦
    (Lp.bochnerPlancherelEquiv ℝ ℂ).symm (c • (hg₂_memLp n).toLp (g₂ n))
  have hf₁_tend : Tendsto f₁ₙ atTop (𝓝 f₁) := tendsto_bochnerPlancherelSymm_indicator_Icc f₁
  have hf₂_tend : Tendsto f₂ₙ atTop (𝓝 f₂) := tendsto_bochnerPlancherelSymm_indicator_Icc f₂
  let F : ℕ → ℝ → ℝ≥0∞ := fun n t ↦
    ∫⁻ x : ℝ,
      ‖(MeasureTheory.Lp.kleinGordonPropagator ℂ 1 t (f₁ₙ n)) x *
        (MeasureTheory.Lp.kleinGordonPropagator ℂ 1 t (f₂ₙ n)) x‖ₑ ^ 2
  have hF_hat_eq : ∀ (n : ℕ) (t : ℝ),
      F n t = ∫⁻ x : ℝ, ‖kgPropagatorOfHat (g₁ n) t x * kgPropagatorOfHat (g₂ n) t x‖ₑ ^ 2 := by
    intro n t
    refine lintegral_congr_ae ?_
    filter_upwards [kgPropagatorOfHat_ae_eq_kleinGordonPropagator (hg₁_int n) (hg₁_memLp n) t,
      kgPropagatorOfHat_ae_eq_kleinGordonPropagator (hg₂_int n) (hg₂_memLp n) t] with x hx₁ hx₂
    rw [hx₁, hx₂]
  have hφ_cont : ∀ n : ℕ, Continuous (fun q : ℝ × ℝ ↦
      ‖kgPropagatorOfHat (g₁ n) q.1 q.2 * kgPropagatorOfHat (g₂ n) q.1 q.2‖ₑ ^ 2) := fun n ↦
    (ENNReal.continuous_pow 2).comp
      (((continuous_kgPropagatorOfHat (hg₁_int n)).mul
        (continuous_kgPropagatorOfHat (hg₂_int n))).eNorm)
  have hF_meas : ∀ n : ℕ, Measurable (F n) := by
    intro n
    have hfun : F n = fun t : ℝ ↦
        ∫⁻ x : ℝ, ‖kgPropagatorOfHat (g₁ n) t x * kgPropagatorOfHat (g₂ n) t x‖ₑ ^ 2 :=
      funext (hF_hat_eq n)
    rw [hfun]
    exact (hφ_cont n).measurable.lintegral_prod_right'
  have hae_ne : ∀ᵐ p : ℝ × ℝ ∂volume, p.1 ≠ p.2 :=
    compl_mem_ae_iff.mpr volume_diag_eq_zero
  have hW_nn : 0 ≤ᵐ[volume] W := by
    filter_upwards [hae_ne] with p hp_ne
    rcases lt_or_gt_of_ne hp_ne with hp1 | hp2
    · exact le_trans (inv_nonneg.mpr (kgJacobianReal_nonneg p.1 p.2)) (hW_bound p hp1)
    · have hmem : (p.2, p.1) ∈ upperHalfFreqPlane := hp2
      have hle := le_trans (inv_nonneg.mpr (kgJacobianReal_nonneg p.2 p.1))
        (hW_bound (p.2, p.1) hmem)
      rwa [hW_symm p.1 p.2] at hle
  let C_RHS : ℝ≥0∞ := ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ 2) *
    ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (‖fourierHatLp f₁ p.1‖ ^ 2 * ‖fourierHatLp f₂ p.2‖ ^ 2 * W p)
  have hF_bound : ∀ n : ℕ, ∫⁻ t : ℝ, F n t ≤ C_RHS := by
    intro n
    have hsupp₁ : Function.support (g₁ n) ⊆ Function.support (fourierHatLp f₁) := by
      intro ξ hξ
      dsimp only [g₁] at hξ
      by_cases hmem : ξ ∈ Set.Icc (-(n : ℝ)) n
      · simpa [hmem] using hξ
      · simp [hmem] at hξ
    have hsupp₂ : Function.support (g₂ n) ⊆ Function.support (fourierHatLp f₂) := by
      intro ξ hξ
      dsimp only [g₂] at hξ
      by_cases hmem : ξ ∈ Set.Icc (-(n : ℝ)) n
      · simpa [hmem] using hξ
      · simp [hmem] at hξ
    have hdisj_n : AEDisjoint volume (Function.support (g₁ n)) (Function.support (g₂ n)) :=
      measure_mono_null (Set.inter_subset_inter hsupp₁ hsupp₂) hdisj
    have htonelli : ∫⁻ t : ℝ, F n t =
        ∫⁻ q : ℝ × ℝ,
          ‖kgPropagatorOfHat (g₁ n) q.1 q.2 * kgPropagatorOfHat (g₂ n) q.1 q.2‖ₑ ^ 2 := by
      have hfun : F n = fun t : ℝ ↦
          ∫⁻ x : ℝ, ‖kgPropagatorOfHat (g₁ n) t x * kgPropagatorOfHat (g₂ n) t x‖ₑ ^ 2 :=
        funext (hF_hat_eq n)
      rw [hfun, ← lintegral_prod _ (hφ_cont n).measurable.aemeasurable, ← Measure.volume_eq_prod]
    have h_est := bilinear_estimate_of_jacobian_inv_bound_ofHat_ennreal hdisj_n
      (hg₁_int n) (hg₂_int n) hW_meas hW_symm hW_bound
    have hmono_int :
        ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (‖g₁ n p.1‖ ^ 2 * ‖g₂ n p.2‖ ^ 2 * W p) ≤
        ∫⁻ p : ℝ × ℝ,
          ENNReal.ofReal (‖fourierHatLp f₁ p.1‖ ^ 2 * ‖fourierHatLp f₂ p.2‖ ^ 2 * W p) := by
      refine lintegral_mono_ae ?_
      filter_upwards [hW_nn] with p hpW
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hpW)
      have h1 : ‖g₁ n p.1‖ ≤ ‖fourierHatLp f₁ p.1‖ := by
        dsimp only [g₁]
        by_cases hmem : p.1 ∈ Set.Icc (-(n : ℝ)) n <;> simp [hmem]
      have h2 : ‖g₂ n p.2‖ ≤ ‖fourierHatLp f₂ p.2‖ := by
        dsimp only [g₂]
        by_cases hmem : p.2 ∈ Set.Icc (-(n : ℝ)) n <;> simp [hmem]
      have hsq1 : ‖g₁ n p.1‖ ^ 2 ≤ ‖fourierHatLp f₁ p.1‖ ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (g₁ n p.1), norm_nonneg (fourierHatLp f₁ p.1)]) h1
      have hsq2 : ‖g₂ n p.2‖ ^ 2 ≤ ‖fourierHatLp f₂ p.2‖ ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (g₂ n p.2), norm_nonneg (fourierHatLp f₂ p.2)]) h2
      exact mul_le_mul hsq1 hsq2 (sq_nonneg _) (sq_nonneg _)
    calc
      ∫⁻ t : ℝ, F n t
        = ∫⁻ q : ℝ × ℝ,
            ‖kgPropagatorOfHat (g₁ n) q.1 q.2 * kgPropagatorOfHat (g₂ n) q.1 q.2‖ₑ ^ 2 := htonelli
      _ ≤ ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ 2) *
            ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (‖g₁ n p.1‖ ^ 2 * ‖g₂ n p.2‖ ^ 2 * W p) := h_est
      _ ≤ C_RHS := mul_le_mul_of_nonneg_left hmono_int (by positivity)
  have hpt_t : ∀ t : ℝ,
      ∫⁻ x : ℝ,
          ‖(MeasureTheory.Lp.kleinGordonPropagator ℂ 1 t f₁) x *
            (MeasureTheory.Lp.kleinGordonPropagator ℂ 1 t f₂) x‖ₑ ^ 2 ≤
        liminf (fun n : ℕ ↦ F n t) atTop := by
    intro t
    have hu_tend :
        Tendsto (fun n : ℕ ↦ MeasureTheory.Lp.kleinGordonPropagator ℂ 1 t (f₁ₙ n)) atTop
          (𝓝 (MeasureTheory.Lp.kleinGordonPropagator ℂ 1 t f₁)) :=
      (MeasureTheory.Lp.kleinGordonPropagator (E := ℝ) ℂ 1 t).continuous.continuousAt.tendsto.comp
        hf₁_tend
    have hv_tend :
        Tendsto (fun n : ℕ ↦ MeasureTheory.Lp.kleinGordonPropagator ℂ 1 t (f₂ₙ n)) atTop
          (𝓝 (MeasureTheory.Lp.kleinGordonPropagator ℂ 1 t f₂)) :=
      (MeasureTheory.Lp.kleinGordonPropagator (E := ℝ) ℂ 1 t).continuous.continuousAt.tendsto.comp
        hf₂_tend
    exact lintegral_mul_enorm_sq_le_liminf hu_tend hv_tend
  calc
    ∫⁻ t : ℝ, ∫⁻ x : ℝ,
        ‖(MeasureTheory.Lp.kleinGordonPropagator ℂ 1 t f₁) x *
          (MeasureTheory.Lp.kleinGordonPropagator ℂ 1 t f₂) x‖ₑ ^ 2
      ≤ ∫⁻ t : ℝ, liminf (fun n : ℕ ↦ F n t) atTop := lintegral_mono hpt_t
    _ ≤ liminf (fun n : ℕ ↦ ∫⁻ t : ℝ, F n t) atTop :=
        lintegral_liminf_le (fun n ↦ hF_meas n)
    _ ≤ C_RHS := liminf_le_of_frequently_le' (Frequently.of_forall hF_bound)

/-- **Theorem `thm1` / Equation  for general $L^2(\mathbb{R})$ initial data
(Chen, Huang, and Xu)**:
For arbitrary $f_1, f_2 \in L^2(\mathbb{R})$ with almost-everywhere disjoint Fourier supports,
$$\left\|e^{it\sqrt{1-\Delta}}f_1 e^{it\sqrt{1-\Delta}}f_2\right\|_{L^2_{t,x}(\mathbb{R}^{1+1})}^2
  \leq \frac{1}{(2\pi)^2} \int_{\mathbb{R}^2} |\widehat{f_1}(\xi_1)|^2 |\widehat{f_2}(\xi_2)|^2
  \left(1 - \frac{(1, \xi_1) \cdot (1, \xi_2)}{\sqrt{1+\xi_1^2}\sqrt{1+\xi_2^2}}\right)^{-1}
  d\xi_1\,d\xi_2.$$ -/
theorem chen_huang_xu_bilinear_estimate_lp {f₁ f₂ : Lp ℂ 2 (volume : Measure ℝ)}
    (hdisj : AEDisjoint volume (Function.support (fourierHatLp f₁))
      (Function.support (fourierHatLp f₂))) :
    ∫⁻ t : ℝ, ∫⁻ x : ℝ,
        ‖(MeasureTheory.Lp.kleinGordonPropagator ℂ 1 t f₁) x *
          (MeasureTheory.Lp.kleinGordonPropagator ℂ 1 t f₂) x‖ₑ ^ 2 ≤
      ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ 2) *
        ∫⁻ p : ℝ × ℝ,
          ENNReal.ofReal
            (‖fourierHatLp f₁ p.1‖ ^ 2 * ‖fourierHatLp f₂ p.2‖ ^ 2 *
              (1 - ((1 : ℝ) + p.1 * p.2) /
                (Real.sqrt (1 + p.1 ^ 2) * Real.sqrt (1 + p.2 ^ 2)))⁻¹) := by
  have hW_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
      (1 - ((1 : ℝ) + p.1 * p.2) /
        (Real.sqrt (1 + p.1 ^ 2) * Real.sqrt (1 + p.2 ^ 2)))⁻¹) volume := by
    have hnum : Continuous (fun p : ℝ × ℝ ↦ (1 : ℝ) + p.1 * p.2) := by fun_prop
    have hden : Continuous (fun p : ℝ × ℝ ↦
        Real.sqrt (1 + p.1 ^ 2) * Real.sqrt (1 + p.2 ^ 2)) := by fun_prop
    exact (Measurable.const_sub (hnum.measurable.div hden.measurable) 1).inv.aestronglyMeasurable
  exact bilinear_estimate_of_jacobian_inv_bound_lp hdisj hW_meas
    (fun ξ₁ ξ₂ ↦ by dsimp only; ring) (fun _ hp ↦ chen_huang_xu_weight_bound hp)

/-- Spherical inner-product formulation of `chen_huang_xu_bilinear_estimate_lp` for general
$L^2(\mathbb{R})$ initial data using `⟪kgUnitVec p.1, kgUnitVec p.2⟫_ℝ`.
-/
theorem chen_huang_xu_bilinear_estimate_lp_inner {f₁ f₂ : Lp ℂ 2 (volume : Measure ℝ)}
    (hdisj : AEDisjoint volume (Function.support (fourierHatLp f₁))
      (Function.support (fourierHatLp f₂))) :
    ∫⁻ t : ℝ, ∫⁻ x : ℝ,
        ‖(MeasureTheory.Lp.kleinGordonPropagator ℂ 1 t f₁) x *
          (MeasureTheory.Lp.kleinGordonPropagator ℂ 1 t f₂) x‖ₑ ^ 2 ≤
      ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ 2) *
        ∫⁻ p : ℝ × ℝ,
          ENNReal.ofReal
            (‖fourierHatLp f₁ p.1‖ ^ 2 * ‖fourierHatLp f₂ p.2‖ ^ 2 *
              (1 - ⟪kgUnitVec p.1, kgUnitVec p.2⟫_ℝ)⁻¹) := by
  simp only [inner_kgUnitVec]
  exact chen_huang_xu_bilinear_estimate_lp hdisj

/-- **Theorem `thm1` / Equation  for $L^1(\mathbb{R}) \cap L^2(\mathbb{R})$ initial
data (Chen, Huang, and Xu)**, expressed with `MeasureTheory.Lp.kleinGordonPropagator` on the left
and `fourierHat` on the right. -/
theorem chen_huang_xu_bilinear_estimate_lp_of_memLp {f₁ f₂ : ℝ → ℂ}
    (hf₁ : Integrable f₁) (hf₁₂ : MemLp f₁ 2)
    (hf₂ : Integrable f₂) (hf₂₂ : MemLp f₂ 2)
    (hdisj : Disjoint (Function.support (fourierHat f₁)) (Function.support (fourierHat f₂))) :
    ∫⁻ t : ℝ, ∫⁻ x : ℝ,
        ‖(MeasureTheory.Lp.kleinGordonPropagator ℂ 1 t (hf₁₂.toLp f₁)) x *
          (MeasureTheory.Lp.kleinGordonPropagator ℂ 1 t (hf₂₂.toLp f₂)) x‖ₑ ^ 2 ≤
      ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ 2) *
        ∫⁻ p : ℝ × ℝ,
          ENNReal.ofReal
            (‖fourierHat f₁ p.1‖ ^ 2 * ‖fourierHat f₂ p.2‖ ^ 2 *
              (1 - ((1 : ℝ) + p.1 * p.2) /
                (Real.sqrt (1 + p.1 ^ 2) * Real.sqrt (1 + p.2 ^ 2)))⁻¹) := by
  have hdisj_lp := aedisjoint_support_fourierHatLp_of_disjoint hf₁ hf₁₂ hf₂ hf₂₂ hdisj
  have hmain := chen_huang_xu_bilinear_estimate_lp hdisj_lp
  refine hmain.trans_eq ?_
  congr 1
  have h1 : ∀ᵐ p : ℝ × ℝ ∂volume, fourierHatLp (hf₁₂.toLp f₁) p.1 = fourierHat f₁ p.1 := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_fst.ae (fourierHatLp_toLp_ae_eq hf₁ hf₁₂)
  have h2 : ∀ᵐ p : ℝ × ℝ ∂volume, fourierHatLp (hf₂₂.toLp f₂) p.2 = fourierHat f₂ p.2 := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_snd.ae (fourierHatLp_toLp_ae_eq hf₂ hf₂₂)
  refine lintegral_congr_ae ?_
  filter_upwards [h1, h2] with p hp₁ hp₂
  rw [hp₁, hp₂]

/-- **Theorem `thmA` for general $L^2(\mathbb{R})$ initial data (Ozawa–Rogers bilinear estimate)**:
For arbitrary $f_1, f_2 \in L^2(\mathbb{R})$ with almost-everywhere disjoint Fourier supports,
$$\left\|e^{it\sqrt{1-\Delta}}f_1 e^{it\sqrt{1-\Delta}}f_2\right\|_{L^2_{t,x}(\mathbb{R}^{1+1})}^2
  \leq \frac{1}{(2\pi)^2} \int_{\mathbb{R}^2} |\widehat{f_1}(\xi_1)|^2 |\widehat{f_2}(\xi_2)|^2
  (1 + \xi_1^2)^{3/4}(1 + \xi_2^2)^{3/4} \frac{d\xi_1\,d\xi_2}{|\xi_2 - \xi_1|}.$$ -/
theorem ozawa_rogers_bilinear_estimate_lp {f₁ f₂ : Lp ℂ 2 (volume : Measure ℝ)}
    (hdisj : AEDisjoint volume (Function.support (fourierHatLp f₁))
      (Function.support (fourierHatLp f₂))) :
    ∫⁻ t : ℝ, ∫⁻ x : ℝ,
        ‖(MeasureTheory.Lp.kleinGordonPropagator ℂ 1 t f₁) x *
          (MeasureTheory.Lp.kleinGordonPropagator ℂ 1 t f₂) x‖ₑ ^ 2 ≤
      ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ 2) *
        ∫⁻ p : ℝ × ℝ,
          ENNReal.ofReal
            (‖fourierHatLp f₁ p.1‖ ^ 2 * ‖fourierHatLp f₂ p.2‖ ^ 2 *
              (1 + p.1 ^ 2) ^ ((3 : ℝ) / 4) * (1 + p.2 ^ 2) ^ ((3 : ℝ) / 4) / |p.2 - p.1|) := by
  have hW_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
      (1 + p.1 ^ 2) ^ ((3 : ℝ) / 4) * (1 + p.2 ^ 2) ^ ((3 : ℝ) / 4) / |p.2 - p.1|) volume := by
    have hnum : Continuous (fun p : ℝ × ℝ ↦
        (1 + p.1 ^ 2) ^ ((3 : ℝ) / 4) * (1 + p.2 ^ 2) ^ ((3 : ℝ) / 4)) := by fun_prop
    have hden : Continuous (fun p : ℝ × ℝ ↦ |p.2 - p.1|) := by fun_prop
    exact (hnum.measurable.div hden.measurable).aestronglyMeasurable
  have hmain := bilinear_estimate_of_jacobian_inv_bound_lp
    (W := fun p : ℝ × ℝ ↦
      (1 + p.1 ^ 2) ^ ((3 : ℝ) / 4) * (1 + p.2 ^ 2) ^ ((3 : ℝ) / 4) / |p.2 - p.1|)
    hdisj hW_meas
    (fun ξ₁ ξ₂ ↦ by dsimp only; rw [abs_sub_comm]; ring)
    (fun _ hp ↦ ozawa_rogers_weight_bound hp)
  refine hmain.trans_eq ?_
  congr 1
  refine lintegral_congr_ae (.of_forall fun p ↦ congrArg ENNReal.ofReal ?_)
  ring

/-- **Theorem `thmA` for $L^1(\mathbb{R}) \cap L^2(\mathbb{R})$ initial data (Ozawa–Rogers bilinear
estimate)**, expressed with `MeasureTheory.Lp.kleinGordonPropagator` on the left and `fourierHat`
on the right. -/
theorem ozawa_rogers_bilinear_estimate_lp_of_memLp {f₁ f₂ : ℝ → ℂ}
    (hf₁ : Integrable f₁) (hf₁₂ : MemLp f₁ 2)
    (hf₂ : Integrable f₂) (hf₂₂ : MemLp f₂ 2)
    (hdisj : Disjoint (Function.support (fourierHat f₁)) (Function.support (fourierHat f₂))) :
    ∫⁻ t : ℝ, ∫⁻ x : ℝ,
        ‖(MeasureTheory.Lp.kleinGordonPropagator ℂ 1 t (hf₁₂.toLp f₁)) x *
          (MeasureTheory.Lp.kleinGordonPropagator ℂ 1 t (hf₂₂.toLp f₂)) x‖ₑ ^ 2 ≤
      ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ 2) *
        ∫⁻ p : ℝ × ℝ,
          ENNReal.ofReal
            (‖fourierHat f₁ p.1‖ ^ 2 * ‖fourierHat f₂ p.2‖ ^ 2 *
              (1 + p.1 ^ 2) ^ ((3 : ℝ) / 4) * (1 + p.2 ^ 2) ^ ((3 : ℝ) / 4) / |p.2 - p.1|) := by
  have hdisj_lp := aedisjoint_support_fourierHatLp_of_disjoint hf₁ hf₁₂ hf₂ hf₂₂ hdisj
  have hmain := ozawa_rogers_bilinear_estimate_lp hdisj_lp
  refine hmain.trans_eq ?_
  congr 1
  have h1 : ∀ᵐ p : ℝ × ℝ ∂volume, fourierHatLp (hf₁₂.toLp f₁) p.1 = fourierHat f₁ p.1 := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_fst.ae (fourierHatLp_toLp_ae_eq hf₁ hf₁₂)
  have h2 : ∀ᵐ p : ℝ × ℝ ∂volume, fourierHatLp (hf₂₂.toLp f₂) p.2 = fourierHat f₂ p.2 := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_snd.ae (fourierHatLp_toLp_ae_eq hf₂ hf₂₂)
  refine lintegral_congr_ae ?_
  filter_upwards [h1, h2] with p hp₁ hp₂
  rw [hp₁, hp₂]

end BilinearEstimates

end Papers.arxiv_2305_12339
