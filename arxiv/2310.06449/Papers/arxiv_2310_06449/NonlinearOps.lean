module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Ghattassi, Nader Masmoudi, Eliot
   Pacherie, "Stability Analysis of a Non-Separable Mean-Field Games for Pedestrian Flow in
   Large Corridors", arXiv:2310.06449, https://arxiv.org/abs/2310.06449. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_06449.LinearSymbol
public import Papers.arxiv_2310_06449.WeightedDuhamel

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Frequency-Space Nonlinearities and Weighted Convolution Estimates

Nonlinear decay rate, `WeightedFourierPair` component API, divergence-form and
Hamilton-Jacobi frequency nonlinearities (`nl1Flux0`, `nl1Flux1`, `nl1Hat`, `nl2HatGen`,
`nl2Hat`, `nl2HatGH`), conjugate-symmetry preservation, `fbSplitWeight` separation, quartic
and Lipschitz bounds in $k = 3$, and tame Moser $k = 5$ bounds under standard Lean axioms for
Ghattassi, Masmoudi, and Pacherie (`arXiv:2310.06449v2`, Sections 3.2 and 3.3).

* **Source discrepancies**: Disproves the literal $\min(\varepsilon_1, \varepsilon_2)$ split-weight
  inequality (`PaperStabGMP.tex:1096`, `not_exists_fbSplitWeight_min_bound`).
-/

public section
noncomputable section
namespace Papers.arxiv_2310_06449

open Complex Filter Matrix MeasureTheory Metric Real Set
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace NNReal Real Topology

private lemma fin2 (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
private lemma abs_c_le (ξ : Plane) (j : Fin 2) : |ξ j| ≤ ‖ξ‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j
private lemma ppos (ξ : Plane) (k : ℕ) : 0 < (1 + ‖ξ‖) ^ k :=
  pow_pos (by linarith [norm_nonneg ξ]) k
private lemma pwb_nn {c T M : ℝ} {k : ℕ} {E : Type*} [NormedAddCommGroup E] {F : Plane → ℝ → E}
    (h : HasPointwiseWeightedBound c T k F M) : 0 ≤ M :=
  ((hasPointwiseWeightedBound_iff c T k F M).mp h).1
private lemma pwb_le {c T M : ℝ} {k : ℕ} {E : Type*} [NormedAddCommGroup E] {F : Plane → ℝ → E}
    (h : HasPointwiseWeightedBound c T k F M) {t : ℝ} (ht : t ∈ Icc 0 T) (ξ : Plane) :
    (1 + ‖ξ‖) ^ k * ‖F ξ t‖ ≤ M * fbDecayWeight c T ξ t :=
  ((hasPointwiseWeightedBound_iff c T k F M).mp h).2 t ht ξ
private lemma pwb_mk {c T M : ℝ} {k : ℕ} {E : Type*} [NormedAddCommGroup E] {F : Plane → ℝ → E}
    (hM : 0 ≤ M)
    (h : ∀ t ∈ Icc 0 T, ∀ ξ : Plane, (1 + ‖ξ‖) ^ k * ‖F ξ t‖ ≤ M * fbDecayWeight c T ξ t) :
    HasPointwiseWeightedBound c T k F M := (hasPointwiseWeightedBound_iff c T k F M).mpr ⟨hM, h⟩
private lemma pwb_mono {c T A B : ℝ} {k : ℕ} {E : Type*} [NormedAddCommGroup E] {F : Plane → ℝ → E}
    (h : HasPointwiseWeightedBound c T k F A) (hAB : A ≤ B) :
    HasPointwiseWeightedBound c T k F B := pwb_mk ((pwb_nn h).trans hAB) fun _ ht ξ ↦
  (pwb_le h ht ξ).trans (mul_le_mul_of_nonneg_right hAB (fbDecayWeight_nonneg _ _ _ _))
private lemma pwb_add {c T M₁ M₂ : ℝ} {k : ℕ} {f g : Plane → ℝ → ℂ}
    (hf : HasPointwiseWeightedBound c T k f M₁) (hg : HasPointwiseWeightedBound c T k g M₂) :
    HasPointwiseWeightedBound c T k (fun ξ t ↦ f ξ t + g ξ t) (M₁ + M₂) :=
  pwb_mk (add_nonneg (pwb_nn hf) (pwb_nn hg)) fun t ht ξ ↦ by
    linarith [pwb_le hf ht ξ, pwb_le hg ht ξ, mul_le_mul_of_nonneg_left
      (norm_add_le (f ξ t) (g ξ t)) (ppos ξ k).le, add_mul M₁ M₂ (fbDecayWeight c T ξ t)]
private lemma pwb_smul {c T M : ℝ} {k : ℕ} (a : ℝ) {f : Plane → ℝ → ℂ}
    (hf : HasPointwiseWeightedBound c T k f M) :
    HasPointwiseWeightedBound c T k (fun ξ t ↦ (a : ℂ) * f ξ t) (|a| * M) :=
  pwb_mk (mul_nonneg (abs_nonneg a) (pwb_nn hf)) fun t ht ξ ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_left_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (pwb_le hf ht ξ) (abs_nonneg a)
private lemma drv_r (t : ℝ) : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := by
  simpa using (hasDerivAt_id t).ofReal_comp
private lemma drv_cexp (a b : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ cexp (a * (s : ℂ) + b)) (a * cexp (a * (t : ℂ) + b)) t := by
  convert (((drv_r t).const_mul a).add_const b).cexp using 1; ring
private lemma prim_r {T : ℝ} (hT : 0 < T) {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 T))
    {t : ℝ} (ht : t ∈ Ioo 0 T) : HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..r, f s) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right ((hf.intervalIntegrable_of_Icc hT.le).mono_set
    (by rw [uIcc_of_le ht.1.le, uIcc_of_le hT.le]; exact Icc_subset_Icc_right ht.2.le))
    ⟨Icc 0 T, Icc_mem_nhds ht.1 ht.2, hf.aestronglyMeasurable measurableSet_Icc⟩
    (hf.continuousAt (Icc_mem_nhds ht.1 ht.2))
private lemma prim_l {T : ℝ} (hT : 0 < T) {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 T))
    {t : ℝ} (ht : t ∈ Ioo 0 T) : HasDerivAt (fun r ↦ ∫ s in r..T, f s) (-f t) t :=
  intervalIntegral.integral_hasDerivAt_left ((hf.intervalIntegrable_of_Icc hT.le).mono_set
    (by rw [uIcc_of_le ht.2.le, uIcc_of_le hT.le]; exact Icc_subset_Icc_left ht.1.le))
    ⟨Icc 0 T, Icc_mem_nhds ht.1 ht.2, hf.aestronglyMeasurable measurableSet_Icc⟩
    (hf.continuousAt (Icc_mem_nhds ht.1 ht.2))
private lemma norm_gmul (ξ : Plane) (z : ℂ) :
    ‖WithLp.toLp 2 (fun j : Fin 2 ↦ I * (ξ j : ℂ) * z)‖ = ‖ξ‖ * ‖z‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
    sq_abs, plane_norm_sq]; ring
private lemma const_of_deriv_zero {T : ℝ} (hT : 0 < T) {f : ℝ → ℂ} (hc : ContinuousOn f (Icc 0 T))
    (hd : ∀ s ∈ Ioo 0 T, HasDerivAt f 0 s) {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) :
    f a = f b := by
  have h1 : ∀ r ∈ Ioo 0 T, f r = f (T / 2) := fun r hr ↦ isOpen_Ioo.is_const_of_deriv_eq_zero
    isPreconnected_Ioo (fun u hu ↦ (hd u hu).differentiableAt.differentiableWithinAt)
    (fun u hu ↦ (hd u hu).deriv) hr ⟨by linarith, by linarith⟩
  have hcl (r : ℝ) (hr : r ∈ Icc 0 T) : f r = f (T / 2) := by
    have _ : (𝓝[Ioo 0 T] r).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp ((closure_Ioo hT.ne).symm ▸ hr)
    exact tendsto_nhds_unique ((hc r hr).mono Ioo_subset_Icc_self) (tendsto_const_nhds.congr'
      (eventuallyEq_nhdsWithin_iff.mpr (Eventually.of_forall fun u hu ↦ (h1 u hu).symm)))
  rw [hcl a ha, hcl b hb]

/-! ### Canonical nonlinear decay rate and `WeightedFourierPair` component API -/

/-- Canonical nonlinear exponential decay rate $c = c_{\mathrm{lin}} / 2 = c_\theta / 4$. -/
def nonlinearDecayRate (ρm ρbar : ℝ) : ℝ := linearDecayRate ρm ρbar / 2
theorem nonlinearDecayRate_def (ρm ρbar : ℝ) :
    nonlinearDecayRate ρm ρbar = linearDecayRate ρm ρbar / 2 := by rw [nonlinearDecayRate]
theorem nonlinearDecayRate_eq_thetaLowerConst (ρm ρbar : ℝ) :
    nonlinearDecayRate ρm ρbar = thetaLowerConst ρm ρbar / 4 := by
  rw [nonlinearDecayRate_def, linearDecayRate_def]; ring
theorem nonlinearDecayRate_pos {ρm ρbar : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2) :
    0 < nonlinearDecayRate ρm ρbar := half_pos (linearDecayRate_pos hρ₀ hρ)
theorem nonlinearDecayRate_le_linearDecayRate {ρm ρbar : ℝ} (hρ₀ : 0 < ρbar)
    (hρ : ρbar < ρm / 2) : nonlinearDecayRate ρm ρbar ≤ linearDecayRate ρm ρbar := by
  linarith [nonlinearDecayRate_pos hρ₀ hρ, nonlinearDecayRate_def ρm ρbar]
theorem lambda1_re_le_nonlinearDecayRate {ρm ρbar : ℝ} (hρ₀ : 0 < ρbar)
    (hρ : ρbar < ρm / 2) (ξ : Plane) :
    (lambda1 ρm ρbar ξ).re ≤ -2 * nonlinearDecayRate ρm ρbar * ‖ξ‖ := by
  rw [lambda1_re, nonlinearDecayRate_eq_thetaLowerConst]
  linarith [thetaLowerConst_mul_norm_le hρ₀ hρ ξ]
theorem nonlinearDecayRate_le_lambda2_re {ρm ρbar : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2)
    (ξ : Plane) : 2 * nonlinearDecayRate ρm ρbar * ‖ξ‖ ≤ (lambda2 ρm ρbar ξ).re := by
  rw [lambda2_re, nonlinearDecayRate_eq_thetaLowerConst]
  linarith [thetaLowerConst_mul_norm_le hρ₀ hρ ξ]

/-- Density Fourier component $\hat{\psi}$ of a `WeightedFourierPair`. -/
def pairPsi {c T : ℝ} (p : WeightedFourierPair c T) (ξ : Plane) (t : ℝ) : ℂ :=
  (p.toFun ξ t).ofLp.1
/-- Potential-gradient Fourier component $\widehat{\nabla \varphi}$ of a `WeightedFourierPair`. -/
def pairGradPhi {c T : ℝ} (p : WeightedFourierPair c T) (ξ : Plane) (t : ℝ) : ComplexPlane :=
  (p.toFun ξ t).ofLp.2
theorem pairPsi_apply {c T : ℝ} (p : WeightedFourierPair c T) (ξ : Plane) (t : ℝ) :
    pairPsi p ξ t = (p.toFun ξ t).ofLp.1 := by rw [pairPsi]
theorem pairGradPhi_apply {c T : ℝ} (p : WeightedFourierPair c T) (ξ : Plane) (t : ℝ) :
    pairGradPhi p ξ t = (p.toFun ξ t).ofLp.2 := by rw [pairGradPhi]
@[simp] theorem pairPsi_zero {c T : ℝ} : pairPsi (0 : WeightedFourierPair c T) = 0 := by
  ext; simp [pairPsi_apply]
@[simp] theorem pairGradPhi_zero {c T : ℝ} :
    pairGradPhi (0 : WeightedFourierPair c T) = 0 := by ext; simp [pairGradPhi_apply]
@[simp] theorem pairPsi_add {c T : ℝ} (p q : WeightedFourierPair c T) :
    pairPsi (p + q) = pairPsi p + pairPsi q := by ext; simp [pairPsi_apply]
@[simp] theorem pairGradPhi_add {c T : ℝ} (p q : WeightedFourierPair c T) :
    pairGradPhi (p + q) = pairGradPhi p + pairGradPhi q := by ext; simp [pairGradPhi_apply]
@[simp] theorem pairPsi_sub {c T : ℝ} (p q : WeightedFourierPair c T) :
    pairPsi (p - q) = pairPsi p - pairPsi q := by ext; simp [pairPsi_apply]
@[simp] theorem pairGradPhi_sub {c T : ℝ} (p q : WeightedFourierPair c T) :
    pairGradPhi (p - q) = pairGradPhi p - pairGradPhi q := by ext; simp [pairGradPhi_apply]
theorem continuousOn_pairPsi {c T : ℝ} (p : WeightedFourierPair c T) (ξ : Plane) :
    ContinuousOn (pairPsi p ξ) (Icc 0 T) :=
  (continuous_fst.comp (WithLp.prod_continuous_ofLp 1 ℂ ComplexPlane)).comp_continuousOn
    (p.continuousOn_time ξ)
theorem continuousOn_pairGradPhi {c T : ℝ} (p : WeightedFourierPair c T) (ξ : Plane) :
    ContinuousOn (pairGradPhi p ξ) (Icc 0 T) :=
  (continuous_snd.comp (WithLp.prod_continuous_ofLp 1 ℂ ComplexPlane)).comp_continuousOn
    (p.continuousOn_time ξ)
theorem aestronglyMeasurable_pairPsi {c T : ℝ} (p : WeightedFourierPair c T) {t : ℝ}
    (ht : t ∈ Icc 0 T) : AEStronglyMeasurable (fun ξ ↦ pairPsi p ξ t) volume :=
  (continuous_fst.comp (WithLp.prod_continuous_ofLp 1 ℂ ComplexPlane)).comp_aestronglyMeasurable
    (p.aestronglyMeasurable_freq t ht)
theorem aestronglyMeasurable_pairGradPhi {c T : ℝ} (p : WeightedFourierPair c T) {t : ℝ}
    (ht : t ∈ Icc 0 T) : AEStronglyMeasurable (fun ξ ↦ pairGradPhi p ξ t) volume :=
  (continuous_snd.comp (WithLp.prod_continuous_ofLp 1 ℂ ComplexPlane)).comp_aestronglyMeasurable
    (p.aestronglyMeasurable_freq t ht)
theorem pair_pointwise_sum_le {c T : ℝ} (p : WeightedFourierPair c T) {t : ℝ} (ht : t ∈ Icc 0 T)
    (ξ : Plane) :
    (1 + ‖ξ‖) ^ 3 * (‖pairPsi p ξ t‖ + ‖pairGradPhi p ξ t‖) ≤ ‖p‖ * fbDecayWeight c T ξ t := by
  have h := pwb_le p.hasPointwiseWeightedBound_norm ht ξ; rwa [WithLp.prod_norm_eq_of_L1] at h
/-- Constructor assembling a `WeightedFourierPair` from a joint $\ell^1$-bounded slice pair. -/
def ofPairSliceSum {c T M : ℝ} (ψ : Plane → ℝ → ℂ) (gφ : Plane → ℝ → ComplexPlane)
    (hψ_c : ∀ ξ, ContinuousOn (ψ ξ) (Icc 0 T)) (hgφ_c : ∀ ξ, ContinuousOn (gφ ξ) (Icc 0 T))
    (hψ_m : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (fun ξ ↦ ψ ξ t) volume)
    (hgφ_m : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (fun ξ ↦ gφ ξ t) volume) (hM : 0 ≤ M)
    (hb : ∀ t ∈ Icc 0 T, ∀ ξ, (1 + ‖ξ‖) ^ 3 * (‖ψ ξ t‖ + ‖gφ ξ t‖) ≤ M * fbDecayWeight c T ξ t) :
    WeightedFourierPair c T :=
  WeightedFourierSpace.ofSlice (fun ξ t ↦ WithLp.toLp 1 (ψ ξ t, gφ ξ t))
    (fun ξ ↦ (WithLp.prod_continuous_toLp 1 ℂ ComplexPlane).comp_continuousOn
      ((hψ_c ξ).prodMk (hgφ_c ξ)))
    (fun t ht ↦ (WithLp.prod_continuous_toLp 1 ℂ ComplexPlane).comp_aestronglyMeasurable
      ((hψ_m t ht).prodMk (hgφ_m t ht)))
    (pwb_mk hM fun t ht ξ ↦ by simpa [WithLp.prod_norm_eq_of_L1] using hb t ht ξ)
theorem pairPsi_ofPairSliceSum {c T M : ℝ} {ψ gφ hψ_c hgφ_c hψ_m hgφ_m hM hb}
    (ξ : Plane) {t : ℝ} (ht : t ∈ Icc 0 T) :
    pairPsi (ofPairSliceSum (c := c) (T := T) (M := M) ψ gφ hψ_c hgφ_c hψ_m hgφ_m hM hb) ξ t =
      ψ ξ t := by simp [pairPsi_apply, ofPairSliceSum, ht]
theorem pairGradPhi_ofPairSliceSum {c T M : ℝ} {ψ gφ hψ_c hgφ_c hψ_m hgφ_m hM hb}
    (ξ : Plane) {t : ℝ} (ht : t ∈ Icc 0 T) :
    pairGradPhi (ofPairSliceSum (c := c) (T := T) (M := M) ψ gφ hψ_c hgφ_c hψ_m hgφ_m hM hb) ξ t =
      gφ ξ t := by simp [pairGradPhi_apply, ofPairSliceSum, ht]
theorem norm_ofPairSliceSum_le {c T M : ℝ} {ψ gφ hψ_c hgφ_c hψ_m hgφ_m hM hb} :
    ‖ofPairSliceSum (c := c) (T := T) (M := M) ψ gφ hψ_c hgφ_c hψ_m hgφ_m hM hb‖ ≤ M :=
  WeightedFourierSpace.norm_le_of_bound _ (pwb_mk hM fun t ht ξ ↦ by
    simpa [ofPairSliceSum, ht, WithLp.prod_norm_eq_of_L1] using hb t ht ξ)

/-! ### Frequency-space nonlinearities and quartic/Lipschitz/Moser bounds -/

/-- First flux component of `nl1Hat` before multiplication by $i \xi_0$. -/
def nl1Flux0 (ρm ρbar : ℝ) (ψ : Plane → ℝ → ℂ) (g : Plane → ℝ → ComplexPlane) (ξ : Plane)
    (t : ℝ) : ℂ :=
  let f0 := saturation ρm ρbar; let ψ2 := freqConv ψ ψ; let ψ3 := freqConv ψ ψ2
  let g0 := fun ν s ↦ g ν s 0
  ((ρbar / f0 - 2 : ℝ) : ℂ) * ψ2 ξ t + ((1 / f0 : ℝ) : ℂ) * ψ3 ξ t +
    ((f0 ^ 2 - 2 * f0 * ρbar : ℝ) : ℂ) * freqConv ψ g0 ξ t +
    ((ρbar - 2 * f0 : ℝ) : ℂ) * freqConv ψ2 g0 ξ t + freqConv ψ3 g0 ξ t
theorem nl1Flux0_apply (ρm ρbar : ℝ) (ψ : Plane → ℝ → ℂ) (g : Plane → ℝ → ComplexPlane)
    (ξ : Plane) (t : ℝ) : nl1Flux0 ρm ρbar ψ g ξ t =
      ((ρbar / saturation ρm ρbar - 2 : ℝ) : ℂ) * freqConv ψ ψ ξ t +
        ((1 / saturation ρm ρbar : ℝ) : ℂ) * freqConv ψ (freqConv ψ ψ) ξ t +
        ((saturation ρm ρbar ^ 2 - 2 * saturation ρm ρbar * ρbar : ℝ) : ℂ) *
          freqConv ψ (fun ν s ↦ g ν s 0) ξ t + ((ρbar - 2 * saturation ρm ρbar : ℝ) : ℂ) *
          freqConv (freqConv ψ ψ) (fun ν s ↦ g ν s 0) ξ t +
        freqConv (freqConv ψ (freqConv ψ ψ)) (fun ν s ↦ g ν s 0) ξ t := by rw [nl1Flux0]
/-- Second flux component of `nl1Hat` before multiplication by $i \xi_1$. -/
def nl1Flux1 (ρm ρbar : ℝ) (ψ : Plane → ℝ → ℂ) (g : Plane → ℝ → ComplexPlane) (ξ : Plane)
    (t : ℝ) : ℂ :=
  let f0 := saturation ρm ρbar; let ψ2 := freqConv ψ ψ; let ψ3 := freqConv ψ ψ2
  let g1 := fun ν s ↦ g ν s 1
  ((f0 ^ 2 - 2 * f0 * ρbar : ℝ) : ℂ) * freqConv ψ g1 ξ t +
    ((ρbar - 2 * f0 : ℝ) : ℂ) * freqConv ψ2 g1 ξ t + freqConv ψ3 g1 ξ t
theorem nl1Flux1_apply (ρm ρbar : ℝ) (ψ : Plane → ℝ → ℂ) (g : Plane → ℝ → ComplexPlane)
    (ξ : Plane) (t : ℝ) : nl1Flux1 ρm ρbar ψ g ξ t =
      ((saturation ρm ρbar ^ 2 - 2 * saturation ρm ρbar * ρbar : ℝ) : ℂ) *
        freqConv ψ (fun ν s ↦ g ν s 1) ξ t + ((ρbar - 2 * saturation ρm ρbar : ℝ) : ℂ) *
        freqConv (freqConv ψ ψ) (fun ν s ↦ g ν s 1) ξ t +
      freqConv (freqConv ψ (freqConv ψ ψ)) (fun ν s ↦ g ν s 1) ξ t := by rw [nl1Flux1]
/-- Frequency-space density nonlinearity in divergence form $i \xi_0 F_0 + i \xi_1 F_1$. -/
def nl1Hat (ρm ρbar : ℝ) (ψ : Plane → ℝ → ℂ) (g : Plane → ℝ → ComplexPlane) (ξ : Plane)
    (t : ℝ) : ℂ :=
  I * (ξ 0 : ℂ) * nl1Flux0 ρm ρbar ψ g ξ t + I * (ξ 1 : ℂ) * nl1Flux1 ρm ρbar ψ g ξ t
theorem nl1Hat_apply (ρm ρbar : ℝ) (ψ : Plane → ℝ → ℂ) (g : Plane → ℝ → ComplexPlane)
    (ξ : Plane) (t : ℝ) : nl1Hat ρm ρbar ψ g ξ t = I * (ξ 0 : ℂ) * nl1Flux0 ρm ρbar ψ g ξ t +
      I * (ξ 1 : ℂ) * nl1Flux1 ρm ρbar ψ g ξ t := by rw [nl1Hat]
theorem nl1Hat_zero_freq (ρm ρbar : ℝ) (ψ : Plane → ℝ → ℂ) (g : Plane → ℝ → ComplexPlane)
    (t : ℝ) : nl1Hat ρm ρbar ψ g 0 t = 0 := by simp [nl1Hat_apply]
theorem norm_nl1Hat_le (ρm ρbar : ℝ) (ψ : Plane → ℝ → ℂ) (g : Plane → ℝ → ComplexPlane) (ξ : Plane)
    (t : ℝ) : ‖nl1Hat ρm ρbar ψ g ξ t‖ ≤
      ‖ξ‖ * (‖nl1Flux0 ρm ρbar ψ g ξ t‖ + ‖nl1Flux1 ρm ρbar ψ g ξ t‖) := by
  rw [nl1Hat_apply]; refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]; rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (abs_c_le ξ 0) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (abs_c_le ξ 1) (norm_nonneg _))
/-- Frequency-space squared gradient $g_0 * g_0 + g_1 * g_1 = \widehat{|\nabla \varphi|^2}$. -/
def gradSqHat (g : Plane → ℝ → ComplexPlane) (ξ : Plane) (t : ℝ) : ℂ :=
  freqConv (fun ν s ↦ g ν s 0) (fun ν s ↦ g ν s 0) ξ t +
    freqConv (fun ν s ↦ g ν s 1) (fun ν s ↦ g ν s 1) ξ t
theorem gradSqHat_apply (g : Plane → ℝ → ComplexPlane) (ξ : Plane) (t : ℝ) :
    gradSqHat g ξ t = freqConv (fun ν s ↦ g ν s 0) (fun ν s ↦ g ν s 0) ξ t +
      freqConv (fun ν s ↦ g ν s 1) (fun ν s ↦ g ν s 1) ξ t := by rw [gradSqHat]
/-- Parameterized frequency-space Hamilton-Jacobi nonlinearity $\widehat{\mathrm{NL}_2}$. -/
def nl2HatGen (ρm ρbar cPsiSq : ℝ) (ψ : Plane → ℝ → ℂ) (g : Plane → ℝ → ComplexPlane) (ξ : Plane)
    (t : ℝ) : ℂ :=
  ((1 / 2 * saturation ρm ρbar ^ 2 : ℝ) : ℂ) * gradSqHat g ξ t +
    ((1 / 2 : ℝ) : ℂ) * freqConv (freqConv ψ ψ) (gradSqHat g) ξ t +
    ((-saturation ρm ρbar : ℝ) : ℂ) * freqConv ψ (gradSqHat g) ξ t +
    (cPsiSq : ℂ) * freqConv ψ ψ ξ t +
    ((1 / saturation ρm ρbar : ℝ) : ℂ) * freqConv (fun ν s ↦ g ν s 0) (freqConv ψ ψ) ξ t +
    ((-2 : ℝ) : ℂ) * freqConv (fun ν s ↦ g ν s 0) ψ ξ t
theorem nl2HatGen_apply (ρm ρbar cP : ℝ) (ψ : Plane → ℝ → ℂ) (g : Plane → ℝ → ComplexPlane)
    (ξ : Plane) (t : ℝ) : nl2HatGen ρm ρbar cP ψ g ξ t =
      ((1 / 2 * saturation ρm ρbar ^ 2 : ℝ) : ℂ) * gradSqHat g ξ t +
        ((1 / 2 : ℝ) : ℂ) * freqConv (freqConv ψ ψ) (gradSqHat g) ξ t +
        ((-saturation ρm ρbar : ℝ) : ℂ) * freqConv ψ (gradSqHat g) ξ t +
        (cP : ℂ) * freqConv ψ ψ ξ t +
        ((1 / saturation ρm ρbar : ℝ) : ℂ) * freqConv (fun ν s ↦ g ν s 0) (freqConv ψ ψ) ξ t +
        ((-2 : ℝ) : ℂ) * freqConv (fun ν s ↦ g ν s 0) ψ ξ t := by rw [nl2HatGen]
/-- Frequency-space nonlinearity $\widehat{\mathrm{NL}_2}$ for `IsPerturbationSol`. -/
def nl2Hat (ρm ρbar : ℝ) := nl2HatGen ρm ρbar (1 / (2 * saturation ρm ρbar))
theorem nl2Hat_def (ρm ρbar : ℝ) :
    nl2Hat ρm ρbar = nl2HatGen ρm ρbar (1 / (2 * saturation ρm ρbar)) := by rw [nl2Hat]
/-- Frequency-space nonlinearity $\widehat{\mathrm{NL}_2}$ for `IsGHSystemSol`. -/
def nl2HatGH (ρm ρbar : ℝ) := nl2HatGen ρm ρbar (1 / (2 * saturation ρm ρbar ^ 2))
theorem nl2HatGH_def (ρm ρbar : ℝ) :
    nl2HatGH ρm ρbar = nl2HatGen ρm ρbar (1 / (2 * saturation ρm ρbar ^ 2)) := by rw [nl2HatGH]
@[simp] theorem nl1Flux0_zero (ρm ρbar : ℝ) : nl1Flux0 ρm ρbar 0 0 = 0 := by
  ext; simp [nl1Flux0_apply, freqConv_apply]
@[simp] theorem nl1Flux1_zero (ρm ρbar : ℝ) : nl1Flux1 ρm ρbar 0 0 = 0 := by
  ext; simp [nl1Flux1_apply, freqConv_apply]
@[simp] theorem nl1Hat_zero (ρm ρbar : ℝ) : nl1Hat ρm ρbar 0 0 = 0 := by
  ext; simp [nl1Hat_apply]
@[simp] theorem nl2HatGen_zero (ρm ρbar cP : ℝ) : nl2HatGen ρm ρbar cP 0 0 = 0 := by
  ext; simp [nl2HatGen_apply, gradSqHat_apply, freqConv_apply]
/-- Disproof of the literal $\min(\varepsilon_1, \varepsilon_2)$ weight bound on $[0, T]$. -/
theorem not_exists_fbSplitWeight_min_bound :
    ¬ ∃ K > 0, ∀ (c T : ℝ), 0 < c → 0 < T → ∀ ε₁ > 0, ∀ ε₂ > 0, ∀ t ∈ Icc 0 T, ∀ ν ξ : Plane,
      fbSplitWeight c T ε₁ ε₂ ν t * fbSplitWeight c T ε₁ ε₂ (ξ - ν) t ≤
        K * min ε₁ ε₂ * fbSplitWeight c T ε₁ ε₂ ξ t := by
  rintro ⟨K, _, hbd⟩
  have h := hbd 1 1 zero_lt_one zero_lt_one (K + 1) (by linarith) 1 zero_lt_one 0
    ⟨le_rfl, zero_le_one⟩ 0 0
  simp only [sub_zero, fbSplitWeight_apply, norm_zero, mul_zero, Real.exp_zero, mul_one,
    min_eq_right (by linarith : (1 : ℝ) ≤ K + 1)] at h; nlinarith
theorem star_freqConv {F G : Plane → ℝ → ℂ} {t : ℝ} (hF : ∀ ξ, star (F ξ t) = F (-ξ) t)
    (hG : ∀ ξ, star (G ξ t) = G (-ξ) t) (ξ : Plane) :
    star (freqConv F G ξ t) = freqConv F G (-ξ) t := by
  rw [freqConv_apply, freqConv_apply, RCLike.star_def, ← integral_conj,
    ← (Measure.measurePreserving_neg (volume : Measure Plane)).integral_comp
      measurableEmbedding_neg (fun ν : Plane ↦ F ν t * G (-ξ - ν) t)]
  congr 1; ext ν; change star (F ν t * G (ξ - ν) t) = F (-ν) t * G (-ξ - -ν) t
  rw [star_mul', hF ν, hG (ξ - ν)]; congr 2; abel
theorem star_nl1Flux0 {ρm ρbar : ℝ} {ψ : Plane → ℝ → ℂ} {g : Plane → ℝ → ComplexPlane} {t : ℝ}
    (hψ : ∀ ξ, star (ψ ξ t) = ψ (-ξ) t) (hg : ∀ ξ j, star (g ξ t j) = g (-ξ) t j) (ξ : Plane) :
    star (nl1Flux0 ρm ρbar ψ g ξ t) = nl1Flux0 ρm ρbar ψ g (-ξ) t := by
  have h2 := star_freqConv hψ hψ; have h3 := star_freqConv hψ h2
  simp only [nl1Flux0_apply, star_add, star_mul', RCLike.star_def, Complex.conj_ofReal, h2 ξ, h3 ξ]
  rw [← RCLike.star_def, star_freqConv hψ (hg · 0) ξ, star_freqConv h2 (hg · 0) ξ,
    star_freqConv h3 (hg · 0) ξ]
theorem star_nl1Flux1 {ρm ρbar : ℝ} {ψ : Plane → ℝ → ℂ} {g : Plane → ℝ → ComplexPlane} {t : ℝ}
    (hψ : ∀ ξ, star (ψ ξ t) = ψ (-ξ) t) (hg : ∀ ξ j, star (g ξ t j) = g (-ξ) t j) (ξ : Plane) :
    star (nl1Flux1 ρm ρbar ψ g ξ t) = nl1Flux1 ρm ρbar ψ g (-ξ) t := by
  have h2 := star_freqConv hψ hψ; have h3 := star_freqConv hψ h2
  simp only [nl1Flux1_apply, star_add, star_mul', RCLike.star_def, Complex.conj_ofReal]
  rw [← RCLike.star_def, star_freqConv hψ (hg · 1) ξ, star_freqConv h2 (hg · 1) ξ,
    star_freqConv h3 (hg · 1) ξ]
theorem star_nl1Hat {ρm ρbar : ℝ} {ψ : Plane → ℝ → ℂ} {g : Plane → ℝ → ComplexPlane} {t : ℝ}
    (hψ : ∀ ξ, star (ψ ξ t) = ψ (-ξ) t) (hg : ∀ ξ j, star (g ξ t j) = g (-ξ) t j) (ξ : Plane) :
    star (nl1Hat ρm ρbar ψ g ξ t) = nl1Hat ρm ρbar ψ g (-ξ) t := by
  have hn (j : Fin 2) : ((-ξ) j : ℂ) = -(ξ j : ℂ) := by simp
  simp only [nl1Hat_apply, star_add, star_mul', hn, star_nl1Flux0 hψ hg ξ, star_nl1Flux1 hψ hg ξ,
    RCLike.star_def, Complex.conj_I, Complex.conj_ofReal]; ring
theorem star_nl2HatGen {ρm ρbar cP : ℝ} {ψ : Plane → ℝ → ℂ} {g : Plane → ℝ → ComplexPlane} {t : ℝ}
    (hψ : ∀ ξ, star (ψ ξ t) = ψ (-ξ) t) (hg : ∀ ξ j, star (g ξ t j) = g (-ξ) t j) (ξ : Plane) :
    star (nl2HatGen ρm ρbar cP ψ g ξ t) = nl2HatGen ρm ρbar cP ψ g (-ξ) t := by
  have h2 := star_freqConv hψ hψ
  have hgs (ν) : star (gradSqHat g ν t) = gradSqHat g (-ν) t := by
    simp only [gradSqHat_apply, star_add]
    rw [star_freqConv (hg · 0) (hg · 0) ν, star_freqConv (hg · 1) (hg · 1) ν]
  simp only [nl2HatGen_apply, star_add, star_mul', RCLike.star_def, Complex.conj_ofReal, hgs ξ,
    h2 ξ]
  rw [← RCLike.star_def, star_freqConv h2 hgs ξ, star_freqConv hψ hgs ξ,
    star_freqConv (hg · 0) h2 ξ, star_freqConv (hg · 0) hψ ξ]

private def convK0 : ℝ :=
  max 1 (max (4 * japaneseConvConst 3) (128 * ∫ ν : Plane, 1 / (1 + ‖ν‖) ^ 3))
private lemma one_le_convK0 : 1 ≤ convK0 := le_max_left _ _
private lemma convK0_pos : 0 < convK0 := zero_lt_one.trans_le one_le_convK0
private lemma four_jap_le_convK0 : 4 * japaneseConvConst 3 ≤ convK0 :=
  (le_max_left _ _).trans (le_max_right _ _)
private lemma moser_le_convK0 : 128 * (∫ ν : Plane, 1 / (1 + ‖ν‖) ^ 3) ≤ convK0 :=
  (le_max_right _ _).trans (le_max_right _ _)
private def nlCoefSum (ρm ρbar cPsiSq : ℝ) : ℝ :=
  let f0 := saturation ρm ρbar
  |ρbar / f0 - 2| + |1 / f0| + |f0 ^ 2 - 2 * f0 * ρbar| + |ρbar - 2 * f0| +
    (1 / 2 * f0 ^ 2) + |f0| + |cPsiSq| + 4
/-- Explicit constant governing quartic $k = 3$, `fbSplitWeight`, Lipschitz, and tame $k = 5$
Moser bounds on `nl1Flux0`, `nl1Flux1`, and `nl2HatGen`. -/
def nlQuarticConst (ρm ρbar cPsiSq : ℝ) : ℝ := 8 * nlCoefSum ρm ρbar cPsiSq * convK0 ^ 3
theorem nlQuarticConst_pos (ρm ρbar cPsiSq : ℝ) : 0 < nlQuarticConst ρm ρbar cPsiSq := by
  have : 0 < nlCoefSum ρm ρbar cPsiSq := by dsimp [nlCoefSum]; positivity
  have := convK0_pos; rw [nlQuarticConst]; positivity
private abbrev FnPair := (Plane → ℝ → ℂ) × (Plane → ℝ → ℂ)
private structure NlAlg (C : FnPair → ℝ → ℝ → Prop) : Prop where
  conv : ∀ {f g M₁ D₁ M₂ D₂}, 0 ≤ M₁ → 0 ≤ D₁ → C f M₁ D₁ → C g M₂ D₂ →
    C (freqConv f.1 g.1, freqConv f.2 g.2) (convK0 * M₁ * M₂) (convK0 * (D₁ * M₂ + M₁ * D₂))
  add : ∀ {f g M₁ D₁ M₂ D₂}, C f M₁ D₁ → C g M₂ D₂ →
    C (fun ξ t ↦ f.1 ξ t + g.1 ξ t, fun ξ t ↦ f.2 ξ t + g.2 ξ t) (M₁ + M₂) (D₁ + D₂)
  smul : ∀ (a : ℝ) {f M D}, C f M D →
    C (fun ξ t ↦ (a : ℂ) * f.1 ξ t, fun ξ t ↦ (a : ℂ) * f.2 ξ t) (|a| * M) (|a| * D)
  mono : ∀ {f M D D'}, C f M D → D ≤ D' → C f M D'
private theorem NlAlg.nl_bounds {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) {C : FnPair → ℝ → ℝ → Prop}
    (A : NlAlg C) (ρm ρbar cPsiSq : ℝ) (ψ₁ ψ₂ : Plane → ℝ → ℂ) (g₁ g₂ : Plane → ℝ → ComplexPlane)
    (hψ : C (ψ₁, ψ₂) X Y) (hg0 : C (fun ν s ↦ g₁ ν s 0, fun ν s ↦ g₂ ν s 0) X Y)
    (hg1 : C (fun ν s ↦ g₁ ν s 1, fun ν s ↦ g₂ ν s 1) X Y) :
    let B := nlQuarticConst ρm ρbar cPsiSq * Y * (X + X ^ 2 + X ^ 3)
    (∃ M0, C (nl1Flux0 ρm ρbar ψ₁ g₁, nl1Flux0 ρm ρbar ψ₂ g₂) M0 B) ∧
      (∃ M1, C (nl1Flux1 ρm ρbar ψ₁ g₁, nl1Flux1 ρm ρbar ψ₂ g₂) M1 B) ∧
      (∃ M2, C (nl2HatGen ρm ρbar cPsiSq ψ₁ g₁, nl2HatGen ρm ρbar cPsiSq ψ₂ g₂) M2 B) := by
  intro B; have hK1 := one_le_convK0; have hK0 := convK0_pos.le; let f0 := saturation ρm ρbar
  let P := Y * (X + X ^ 2 + X ^ 3); let Q := convK0 ^ 3 * P
  have hq (a b : ℝ) (ha : a ≤ 8 * convK0 ^ 3) (hb : b ≤ P) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) :
      a * b ≤ 8 * Q := (mul_le_mul ha hb hb0 (by positivity)).trans_eq (by dsimp [Q]; ring)
  have hP1 : Y * X ≤ P := by dsimp [P]; nlinarith [sq_nonneg X, pow_nonneg hX 3]
  have hP2 : Y * X ^ 2 ≤ P := by dsimp [P]; nlinarith [pow_nonneg hX 3]
  have hP3 : Y * X ^ 3 ≤ P := by dsimp [P]; nlinarith [sq_nonneg X]
  have hK2 : convK0 ≤ convK0 ^ 3 := by nlinarith [sq_nonneg convK0]
  have hK3 : convK0 ^ 2 ≤ convK0 ^ 3 := by nlinarith [sq_nonneg convK0]
  have hd2 : convK0 * (Y * X + X * Y) ≤ 8 * Q := (le_of_eq (by ring)).trans
    (hq (2 * convK0) (Y * X) (by linarith) hP1 (by positivity) (by positivity))
  have hd3 : convK0 * (Y * (convK0 * X * X) + X * (convK0 * (Y * X + X * Y))) ≤ 8 * Q :=
    (le_of_eq (by ring)).trans (hq (3 * convK0 ^ 2) (Y * X ^ 2) (by linarith) hP2 (by positivity)
      (by positivity))
  have hd3' : convK0 * (convK0 * (Y * X + X * Y) * X + convK0 * X * X * Y) ≤ 8 * Q :=
    (le_of_eq (by ring)).trans hd3
  have hd4 : convK0 * (convK0 * (Y * (convK0 * X * X) + X * (convK0 * (Y * X + X * Y))) * X +
      convK0 * X * (convK0 * X * X) * Y) ≤ 8 * Q := (le_of_eq (by ring)).trans
    (hq (4 * convK0 ^ 3) (Y * X ^ 3) (by linarith [pow_nonneg hK0 3]) hP3 (by positivity)
      (by positivity))
  have hgs2 : convK0 * (Y * X + X * Y) + convK0 * (Y * X + X * Y) ≤ 8 * Q :=
    (le_of_eq (by ring)).trans (hq (4 * convK0) (Y * X) (by linarith) hP1 (by positivity)
      (by positivity))
  have hgs3 : convK0 * (Y * (convK0 * X * X + convK0 * X * X) +
      X * (convK0 * (Y * X + X * Y) + convK0 * (Y * X + X * Y))) ≤ 8 * Q :=
    (le_of_eq (by ring)).trans (hq (6 * convK0 ^ 2) (Y * X ^ 2) (by linarith) hP2 (by positivity)
      (by positivity))
  have hgs4 : convK0 * (convK0 * (Y * X + X * Y) * (convK0 * X * X + convK0 * X * X) +
      convK0 * X * X * (convK0 * (Y * X + X * Y) + convK0 * (Y * X + X * Y))) ≤ 8 * Q :=
    (le_of_eq (by ring)).trans (hq (8 * convK0 ^ 3) (Y * X ^ 3)
      (by linarith [pow_nonneg hK0 3]) hP3 (by positivity) (by positivity))
  have hψ2 := A.conv hX hY hψ hψ; have hψ3 := A.conv hX hY hψ hψ2
  have hgs := A.add (A.conv hX hY hg0 hg0) (A.conv hX hY hg1 hg1)
  have hB {s : ℝ} (hs : s ≤ nlCoefSum ρm ρbar cPsiSq) : s * (8 * Q) ≤ B :=
    (mul_le_mul_of_nonneg_right hs (by dsimp [Q, P]; positivity)).trans_eq
      (by dsimp [B, Q, P, nlQuarticConst]; ring)
  have r0 := A.add (A.add (A.add (A.add (A.smul (ρbar / f0 - 2) (A.mono hψ2 hd2))
    (A.smul (1 / f0) (A.mono hψ3 hd3)))
    (A.smul (f0 ^ 2 - 2 * f0 * ρbar) (A.mono (A.conv hX hY hψ hg0) hd2)))
    (A.smul (ρbar - 2 * f0) (A.mono (A.conv (by positivity) (by positivity) hψ2 hg0) hd3')))
    (A.mono (A.conv (by positivity) (by positivity) hψ3 hg0) hd4)
  have r1 := A.add (A.add (A.smul (f0 ^ 2 - 2 * f0 * ρbar) (A.mono (A.conv hX hY hψ hg1) hd2))
    (A.smul (ρbar - 2 * f0) (A.mono (A.conv (by positivity) (by positivity) hψ2 hg1) hd3')))
    (A.mono (A.conv (by positivity) (by positivity) hψ3 hg1) hd4)
  have r2 := A.add (A.add (A.add (A.add (A.add (A.smul (1 / 2 * f0 ^ 2) (A.mono hgs hgs2))
    (A.smul (1 / 2) (A.mono (A.conv (by positivity) (by positivity) hψ2 hgs) hgs4)))
    (A.smul (-f0) (A.mono (A.conv hX hY hψ hgs) hgs3))) (A.smul cPsiSq (A.mono hψ2 hd2)))
    (A.smul (1 / f0) (A.mono (A.conv hX hY hg0 hψ2) hd3)))
    (A.smul (-2) (A.mono (A.conv hX hY hg0 hψ) hd2))
  have hs0 : |ρbar / f0 - 2| + |1 / f0| + |f0 ^ 2 - 2 * f0 * ρbar| + |ρbar - 2 * f0| + 1 ≤
      nlCoefSum ρm ρbar cPsiSq := by
    dsimp [nlCoefSum, f0]; linarith [abs_nonneg f0, abs_nonneg cPsiSq, sq_nonneg f0]
  have hs1 : |f0 ^ 2 - 2 * f0 * ρbar| + |ρbar - 2 * f0| + 1 ≤ nlCoefSum ρm ρbar cPsiSq := by
    dsimp [nlCoefSum, f0]; linarith [abs_nonneg (ρbar / f0 - 2), abs_nonneg (1 / f0),
      abs_nonneg f0, abs_nonneg cPsiSq, sq_nonneg f0]
  have hs2 : 1 / 2 * f0 ^ 2 + 1 / 2 + |f0| + |cPsiSq| + |1 / f0| + 2 ≤
      nlCoefSum ρm ρbar cPsiSq := by
    dsimp [nlCoefSum, f0]; linarith [abs_nonneg (ρbar / f0 - 2),
      abs_nonneg (f0 ^ 2 - 2 * f0 * ρbar), abs_nonneg (ρbar - 2 * f0), sq_nonneg f0]
  have hr2 : (|1 / 2 * f0 ^ 2| + |1 / 2| + |(-f0)| + |cPsiSq| + |1 / f0| + |(-2)|) * (8 * Q) =
      (1 / 2 * f0 ^ 2 + 1 / 2 + |f0| + |cPsiSq| + |1 / f0| + 2) * (8 * Q) := by
    rw [abs_of_nonneg (by positivity : 0 ≤ 1 / 2 * f0 ^ 2), abs_neg,
      show |(1 / 2 : ℝ)| = 1 / 2 by norm_num, show |(-2 : ℝ)| = 2 by norm_num]
  exact ⟨⟨_, A.mono r0 ((le_of_eq (by ring)).trans (hB hs0))⟩,
    ⟨_, A.mono r1 ((le_of_eq (by ring)).trans (hB hs1))⟩,
    ⟨_, A.mono r2 ((le_of_eq (by rw [← hr2]; ring)).trans (hB hs2))⟩⟩

/-- Separated `fbSplitWeight` bounds on `nl1Flux0`, `nl1Flux1`, and `nl2HatGen` on $[0, T]$. -/
theorem nl_fbSplitWeight_le {c T ε₁ ε₂ : ℝ} (hc : 0 ≤ c) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (ρm ρbar cPsiSq : ℝ) {ψHat : Plane → ℝ → ℂ} {gφHat : Plane → ℝ → ComplexPlane} {B t : ℝ}
    (hB : 0 ≤ B) (ht : t ∈ Icc 0 T) (hψ_m : AEStronglyMeasurable (fun ξ ↦ ψHat ξ t) volume)
    (hg_m : AEStronglyMeasurable (fun ξ ↦ gφHat ξ t) volume)
    (hψ : ∀ᵐ ξ ∂volume, (1 + ‖ξ‖) ^ 3 * ‖ψHat ξ t‖ ≤ B * fbSplitWeight c T ε₁ ε₂ ξ t)
    (hg : ∀ᵐ ξ ∂volume, (1 + ‖ξ‖) ^ 3 * ‖gφHat ξ t‖ ≤ B * fbSplitWeight c T ε₁ ε₂ ξ t) :
    let S := ε₁ + ε₂; let M := nlQuarticConst ρm ρbar cPsiSq * B ^ 2 * S * (1 + B * S) ^ 2
    AEStronglyMeasurable (fun ξ ↦ nl1Flux0 ρm ρbar ψHat gφHat ξ t) volume ∧
      AEStronglyMeasurable (fun ξ ↦ nl1Flux1 ρm ρbar ψHat gφHat ξ t) volume ∧
      AEStronglyMeasurable (fun ξ ↦ nl2HatGen ρm ρbar cPsiSq ψHat gφHat ξ t) volume ∧
      ∀ ξ : Plane,
        (1 + ‖ξ‖) ^ 3 * ‖nl1Flux0 ρm ρbar ψHat gφHat ξ t‖ ≤ M * fbSplitWeight c T ε₁ ε₂ ξ t ∧
        (1 + ‖ξ‖) ^ 3 * ‖nl1Flux1 ρm ρbar ψHat gφHat ξ t‖ ≤ M * fbSplitWeight c T ε₁ ε₂ ξ t ∧
        (1 + ‖ξ‖) ^ 3 * ‖nl2HatGen ρm ρbar cPsiSq ψHat gφHat ξ t‖ ≤
          M * fbSplitWeight c T ε₁ ε₂ ξ t := by
  intro S M; have hS : 0 ≤ S := add_nonneg hε₁ hε₂; have hK0 := convK0_pos.le
  have hK : 2 * japaneseConvConst 3 ≤ convK0 :=
    (show 2 * japaneseConvConst 3 ≤ 4 * japaneseConvConst 3 by
      linarith [japaneseConvConst_pos (k := 3) le_rfl]).trans four_jap_le_convK0
  let C (f : FnPair) (M₀ D₀ : ℝ) : Prop := AEStronglyMeasurable (fun ξ ↦ f.1 ξ t) volume ∧
    ∃ d : ℝ, 0 ≤ d ∧ d ≤ D₀ ∧ S * d ≤ M₀ ∧
      ∀ ξ : Plane, (1 + ‖ξ‖) ^ 3 * ‖f.1 ξ t‖ ≤ d * fbSplitWeight c T ε₁ ε₂ ξ t
  have s_int {d : ℝ} (hd : 0 ≤ d) {F : Plane → ℝ → ℂ}
      (hm : AEStronglyMeasurable (fun ξ ↦ F ξ t) volume)
      (hb : ∀ ξ : Plane, (1 + ‖ξ‖) ^ 3 * ‖F ξ t‖ ≤ d * fbSplitWeight c T ε₁ ε₂ ξ t) :
      Integrable (fun ξ ↦ F ξ t) volume :=
    ((integrable_inv_one_add_norm_pow (k := 3) le_rfl).const_mul (d * S)).mono' hm
      (Eventually.of_forall fun ξ ↦ by
        rw [mul_one_div, le_div_iff₀' (ppos ξ 3)]
        have he1 := Real.exp_le_one_iff.mpr
          (by nlinarith [mul_nonneg hc ht.1, norm_nonneg ξ] : -c * ‖ξ‖ * t ≤ 0)
        have he2 := Real.exp_le_one_iff.mpr
          (by nlinarith [mul_nonneg hc (sub_nonneg.mpr ht.2), norm_nonneg ξ] :
            -c * ‖ξ‖ * (T - t) ≤ 0)
        exact (hb ξ).trans (mul_le_mul_of_nonneg_left
          (by rw [fbSplitWeight_apply]; dsimp [S]; nlinarith) hd))
  have alg : NlAlg C :=
    { conv := fun {f g M₁ D₁ M₂ D₂} hM₁ hD₁ ⟨hfm, d₁, hd₁, hd₁D, hSd₁, hfb⟩
          ⟨hgm, d₂, hd₂, hd₂D, hSd₂, hgb⟩ ↦
        ⟨aestronglyMeasurable_freqConv (s_int hd₁ hfm hfb) (s_int hd₂ hgm hgb),
          convK0 * S * d₁ * d₂, by positivity,
          (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left ((mul_le_mul hd₁D hSd₂
            (mul_nonneg hS hd₂) hD₁).trans (le_add_of_nonneg_right
            (mul_nonneg hM₁ (hd₂.trans hd₂D)))) hK0),
          (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left
            (mul_le_mul hSd₁ hSd₂ (mul_nonneg hS hd₂) hM₁) hK0).trans_eq (by ring)), fun ξ ↦
          (freqConv_fbSplitWeight_le hc hε₁ hε₂ le_rfl hd₁ hd₂ ht hfm hgm
            (Eventually.of_forall hfb) (Eventually.of_forall hgb) ξ).trans
              (by have := fbSplitWeight_nonneg hε₁ hε₂ c T ξ t
                  nlinarith [mul_le_mul_of_nonneg_right hK (mul_nonneg hS (mul_nonneg hd₁ hd₂))])⟩
      add := fun {f g _ _ _ _} ⟨hm₁, d₁, hd₁, hd₁D, _, hb₁⟩ ⟨hm₂, d₂, hd₂, hd₂D, _, hb₂⟩ ↦
        ⟨hm₁.add hm₂, d₁ + d₂, add_nonneg hd₁ hd₂, add_le_add hd₁D hd₂D, by linarith, fun ξ ↦ by
          linarith [hb₁ ξ, hb₂ ξ, mul_le_mul_of_nonneg_left
            (norm_add_le (f.1 ξ t) (g.1 ξ t)) (ppos ξ 3).le,
            add_mul d₁ d₂ (fbSplitWeight c T ε₁ ε₂ ξ t)]⟩
      smul := fun a {f _ _} ⟨hm, d, hd, hdD, hSd, hb⟩ ↦
        ⟨hm.const_mul _, |a| * d, by positivity, mul_le_mul_of_nonneg_left hdD (abs_nonneg a),
          (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hSd (abs_nonneg a)), fun ξ ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_left_comm, mul_assoc]
            exact mul_le_mul_of_nonneg_left (hb ξ) (abs_nonneg a)⟩
      mono := fun ⟨hm, d, hd, hdD, hSd, hb⟩ hle ↦ ⟨hm, d, hd, hdD.trans hle, hSd, hb⟩ }
  have mk_tr (F : Plane → ℂ) (hm : AEStronglyMeasurable F volume)
      (hb : ∀ᵐ ξ ∂volume, (1 + ‖ξ‖) ^ 3 * ‖F ξ‖ ≤ B * fbSplitWeight c T ε₁ ε₂ ξ t) :
      ∃ F' : Plane → ℝ → ℂ, (∀ᵐ ξ ∂volume, F' ξ t = F ξ) ∧ C (F', F') (B * S) B := by
    let F₀ := hm.mk F
    let E := {ξ : Plane | (1 + ‖ξ‖) ^ 3 * ‖F₀ ξ‖ ≤ B * fbSplitWeight c T ε₁ ε₂ ξ t}
    have hE : MeasurableSet E := measurableSet_le
      ((((continuous_const.add continuous_norm).pow 3).measurable).mul
        hm.stronglyMeasurable_mk.norm.measurable)
      (measurable_const.mul (by simp_rw [fbSplitWeight_apply]; fun_prop :
        Continuous fun ξ : Plane ↦ fbSplitWeight c T ε₁ ε₂ ξ t).measurable)
    refine ⟨fun ξ _ ↦ E.indicator F₀ ξ, ?_, (hm.stronglyMeasurable_mk.indicator hE
      ).aestronglyMeasurable, B, hB, le_rfl, le_of_eq (mul_comm S B), fun ξ ↦ ?_⟩
    · filter_upwards [hm.ae_eq_mk, hb] with ξ hmk _
      have hmk' : F ξ = F₀ ξ := hmk
      have hmem : ξ ∈ E := by change (1 + ‖ξ‖) ^ 3 * ‖F₀ ξ‖ ≤ _; rwa [← hmk']
      rw [Set.indicator_of_mem hmem, ← hmk']
    · by_cases hξ : ξ ∈ E
      · change (1 + ‖ξ‖) ^ 3 * ‖E.indicator F₀ ξ‖ ≤ _; rw [Set.indicator_of_mem hξ]; exact hξ
      · change (1 + ‖ξ‖) ^ 3 * ‖E.indicator F₀ ξ‖ ≤ _
        rw [Set.indicator_of_notMem hξ, norm_zero, mul_zero]
        exact mul_nonneg hB (fbSplitWeight_nonneg hε₁ hε₂ c T ξ t)
  obtain ⟨ψ', hψ_eq, hψ'⟩ := mk_tr (fun ξ ↦ ψHat ξ t) hψ_m hψ
  have hgb (j : Fin 2) :
      ∀ᵐ ξ ∂volume, (1 + ‖ξ‖) ^ 3 * ‖gφHat ξ t j‖ ≤ B * fbSplitWeight c T ε₁ ε₂ ξ t := by
    filter_upwards [hg] with ξ hξ
    exact (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (gφHat ξ t) j) (ppos ξ 3).le).trans hξ
  obtain ⟨g0', hg0_eq, hg0'⟩ := mk_tr (fun ξ ↦ gφHat ξ t 0)
    (((EuclideanSpace.proj (𝕜 := ℂ) 0).continuous).comp_aestronglyMeasurable hg_m) (hgb 0)
  obtain ⟨g1', hg1_eq, hg1'⟩ := mk_tr (fun ξ ↦ gφHat ξ t 1)
    (((EuclideanSpace.proj (𝕜 := ℂ) 1).continuous).comp_aestronglyMeasurable hg_m) (hgb 1)
  let g' : Plane → ℝ → ComplexPlane := fun ν s ↦
    WithLp.toLp 2 (fun j : Fin 2 ↦ if j = 0 then g0' ν s else g1' ν s)
  rcases alg.nl_bounds (by positivity) hB ρm ρbar cPsiSq ψ' ψ' g' g' hψ' hg0' hg1' with
    ⟨⟨_, hm0, d0, _, hd0, _, hb0⟩, ⟨_, hm1, d1, _, hd1, _, hb1⟩, ⟨_, hm2, d2, _, hd2, _, hb2⟩⟩
  have hfc {F₁ G₁ : Plane → ℝ → ℂ} (F₂ G₂ : Plane → ℝ → ℂ)
      (hF : ∀ᵐ ν ∂volume, F₁ ν t = F₂ ν t) (hG : ∀ᵐ ν ∂volume, G₁ ν t = G₂ ν t) (ξ : Plane) :
      freqConv F₁ G₁ ξ t = freqConv F₂ G₂ ξ t := by
    simp only [freqConv_apply]; refine integral_congr_ae ?_
    filter_upwards [hF, (Measure.measurePreserving_sub_left volume ξ).quasiMeasurePreserving.ae hG]
      with ν h1 h2; change G₁ (ξ - ν) t = G₂ (ξ - ν) t at h2; rw [h1, h2]
  have hg'_0 : (fun ν s ↦ g' ν s 0) = g0' := funext fun ν ↦ funext fun s ↦ rfl
  have hg'_1 : (fun ν s ↦ g' ν s 1) = g1' := funext fun ν ↦ funext fun s ↦ rfl
  have hgr0 : ∀ᵐ ν ∂volume, g0' ν t = (fun ν s ↦ gφHat ν s 0) ν t := hg0_eq
  have hgr1 : ∀ᵐ ν ∂volume, g1' ν t = (fun ν s ↦ gφHat ν s 1) ν t := hg1_eq
  have hψ2 : ∀ᵐ ν ∂volume, freqConv ψ' ψ' ν t = freqConv ψHat ψHat ν t :=
    Eventually.of_forall (hfc ψHat ψHat hψ_eq hψ_eq)
  have hψ3 : ∀ᵐ ν ∂volume, freqConv ψ' (freqConv ψ' ψ') ν t =
      freqConv ψHat (freqConv ψHat ψHat) ν t :=
    Eventually.of_forall (hfc ψHat (freqConv ψHat ψHat) hψ_eq hψ2)
  have heq0 (ξ : Plane) : nl1Flux0 ρm ρbar ψ' g' ξ t = nl1Flux0 ρm ρbar ψHat gφHat ξ t := by
    simp only [nl1Flux0_apply, hg'_0]
    rw [hfc ψHat ψHat hψ_eq hψ_eq, hfc ψHat (freqConv ψHat ψHat) hψ_eq hψ2,
      hfc ψHat (fun ν s ↦ gφHat ν s 0) hψ_eq hgr0,
      hfc (freqConv ψHat ψHat) (fun ν s ↦ gφHat ν s 0) hψ2 hgr0,
      hfc (freqConv ψHat (freqConv ψHat ψHat)) (fun ν s ↦ gφHat ν s 0) hψ3 hgr0]
  have heq1 (ξ : Plane) : nl1Flux1 ρm ρbar ψ' g' ξ t = nl1Flux1 ρm ρbar ψHat gφHat ξ t := by
    simp only [nl1Flux1_apply, hg'_1]
    rw [hfc ψHat (fun ν s ↦ gφHat ν s 1) hψ_eq hgr1,
      hfc (freqConv ψHat ψHat) (fun ν s ↦ gφHat ν s 1) hψ2 hgr1,
      hfc (freqConv ψHat (freqConv ψHat ψHat)) (fun ν s ↦ gφHat ν s 1) hψ3 hgr1]
  have hgs_eq (ξ : Plane) : gradSqHat g' ξ t = gradSqHat gφHat ξ t := by
    simp only [gradSqHat_apply, hg'_0, hg'_1]
    rw [hfc (fun ν s ↦ gφHat ν s 0) (fun ν s ↦ gφHat ν s 0) hgr0 hgr0,
      hfc (fun ν s ↦ gφHat ν s 1) (fun ν s ↦ gφHat ν s 1) hgr1 hgr1]
  have heq2 (ξ : Plane) :
      nl2HatGen ρm ρbar cPsiSq ψ' g' ξ t = nl2HatGen ρm ρbar cPsiSq ψHat gφHat ξ t := by
    simp only [nl2HatGen_apply, hg'_0]; rw [hgs_eq, hfc ψHat ψHat hψ_eq hψ_eq,
      hfc (freqConv ψHat ψHat) (gradSqHat gφHat) hψ2 (Eventually.of_forall hgs_eq),
      hfc ψHat (gradSqHat gφHat) hψ_eq (Eventually.of_forall hgs_eq),
      hfc (fun ν s ↦ gφHat ν s 0) (freqConv ψHat ψHat) hgr0 hψ2,
      hfc (fun ν s ↦ gφHat ν s 0) ψHat hgr0 hψ_eq]
  have hpoly : B * (B * S + (B * S) ^ 2 + (B * S) ^ 3) ≤ B ^ 2 * S * (1 + B * S) ^ 2 := by
    have hBS : 0 ≤ B * S := mul_nonneg hB hS
    nlinarith [sq_nonneg B, sq_nonneg (B * S)]
  have hM : nlQuarticConst ρm ρbar cPsiSq * B * (B * S + (B * S) ^ 2 + (B * S) ^ 3) ≤ M :=
    calc nlQuarticConst ρm ρbar cPsiSq * B * (B * S + (B * S) ^ 2 + (B * S) ^ 3)
        = nlQuarticConst ρm ρbar cPsiSq * (B * (B * S + (B * S) ^ 2 + (B * S) ^ 3)) := by ring
      _ ≤ nlQuarticConst ρm ρbar cPsiSq * (B ^ 2 * S * (1 + B * S) ^ 2) :=
          mul_le_mul_of_nonneg_left hpoly (nlQuarticConst_pos ρm ρbar cPsiSq).le
      _ = M := by dsimp [M]; ring
  refine ⟨by simpa only [funext heq0] using hm0, by simpa only [funext heq1] using hm1,
    by simpa only [funext heq2] using hm2, fun ξ ↦ ?_⟩
  have hw := fbSplitWeight_nonneg hε₁ hε₂ c T ξ t
  exact ⟨by rw [← heq0]; exact (hb0 ξ).trans (mul_le_mul_of_nonneg_right (hd0.trans hM) hw),
    by rw [← heq1]; exact (hb1 ξ).trans (mul_le_mul_of_nonneg_right (hd1.trans hM) hw),
    by rw [← heq2]; exact (hb2 ξ).trans (mul_le_mul_of_nonneg_right (hd2.trans hM) hw)⟩

theorem hasPointwiseWeightedBound_nl_of_lt_top {c T : ℝ} (hc : 0 ≤ c) (ρm ρbar cPsiSq : ℝ)
    {ψHat : Plane → ℝ → ℂ} {gφHat : Plane → ℝ → ComplexPlane}
    (hψ : weightedFourierENorm c T 3 ψHat < ⊤) (hg : weightedFourierENorm c T 3 gφHat < ⊤) :
    let B := weightedFourierNorm c T 3 ψHat + weightedFourierNorm c T 3 gφHat
    let M := 8 * nlQuarticConst ρm ρbar cPsiSq * B ^ 2 * (1 + B) ^ 2
    (∀ t ∈ Icc 0 T, AEStronglyMeasurable (fun ξ ↦ nl1Flux0 ρm ρbar ψHat gφHat ξ t) volume) ∧
      (∀ t ∈ Icc 0 T, AEStronglyMeasurable (fun ξ ↦ nl1Flux1 ρm ρbar ψHat gφHat ξ t) volume) ∧
      (∀ t ∈ Icc 0 T,
        AEStronglyMeasurable (fun ξ ↦ nl2HatGen ρm ρbar cPsiSq ψHat gφHat ξ t) volume) ∧
      HasPointwiseWeightedBound c T 3 (nl1Flux0 ρm ρbar ψHat gφHat) M ∧
      HasPointwiseWeightedBound c T 3 (nl1Flux1 ρm ρbar ψHat gφHat) M ∧
      HasPointwiseWeightedBound c T 3 (nl2HatGen ρm ρbar cPsiSq ψHat gφHat) M := by
  intro B M
  have hB : 0 ≤ B := add_nonneg (weightedFourierNorm_nonneg _ _ _ _)
    (weightedFourierNorm_nonneg _ _ _ _)
  have hQ := (nlQuarticConst_pos ρm ρbar cPsiSq).le; have hM : 0 ≤ M := by dsimp [M]; positivity
  have hM_le : nlQuarticConst ρm ρbar cPsiSq * B ^ 2 * (1 + 1) * (1 + B * (1 + 1)) ^ 2 ≤ M :=
    (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg B] :
      2 * (1 + B * 2) ^ 2 ≤ 8 * (1 + B) ^ 2) (mul_nonneg hQ (sq_nonneg B))).trans_eq
      (by dsimp [M]; ring))
  have hall (t : ℝ) (ht : t ∈ Icc 0 T) := nl_fbSplitWeight_le (ε₁ := 1) (ε₂ := 1) hc zero_le_one
    zero_le_one ρm ρbar cPsiSq hB ht (aestronglyMeasurable_of_weightedFourierENorm_lt_top hψ ht)
    (aestronglyMeasurable_of_weightedFourierENorm_lt_top hg ht)
    (by filter_upwards [ae_bound_of_weightedFourierENorm_lt_top hψ ht] with ξ hξ
        rw [fbSplitWeight_one_one]; exact hξ.trans (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (weightedFourierNorm_nonneg _ _ _ _))
          (fbDecayWeight_nonneg _ _ _ _)))
    (by filter_upwards [ae_bound_of_weightedFourierENorm_lt_top hg ht] with ξ hξ
        rw [fbSplitWeight_one_one]; exact hξ.trans (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left (weightedFourierNorm_nonneg _ _ _ _))
          (fbDecayWeight_nonneg _ _ _ _)))
  refine ⟨fun t ht ↦ (hall t ht).1, fun t ht ↦ (hall t ht).2.1, fun t ht ↦ (hall t ht).2.2.1,
    pwb_mk hM fun t ht ξ ↦ ((hall t ht).2.2.2 ξ).1.trans ?_,
    pwb_mk hM fun t ht ξ ↦ ((hall t ht).2.2.2 ξ).2.1.trans ?_,
    pwb_mk hM fun t ht ξ ↦ ((hall t ht).2.2.2 ξ).2.2.trans ?_⟩ <;>
    (rw [fbSplitWeight_one_one]; exact mul_le_mul_of_nonneg_right hM_le
      (fbDecayWeight_nonneg _ _ _ _))

private structure Reg3 (c T : ℝ) (F : Plane → ℝ → ℂ) (M : ℝ) : Prop where
  cont : ∀ ξ, ContinuousOn (F ξ) (Icc 0 T)
  meas : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (fun ξ ↦ F ξ t) volume
  pwb : HasPointwiseWeightedBound c T 3 F M
/-- Time regularity and quartic Lipschitz bounds on nonlinearities for `WeightedFourierPair`. -/
theorem nl_pair_lipschitz_and_reg {c T : ℝ} (hc : 0 ≤ c) (ρm ρbar cPsiSq : ℝ)
    (p q : WeightedFourierPair c T) {R : ℝ} (hp : ‖p‖ ≤ R) (hq : ‖q‖ ≤ R) :
    let L := nlQuarticConst ρm ρbar cPsiSq * ‖p - q‖ * (R + R ^ 2 + R ^ 3)
    (∀ ξ, ContinuousOn (nl1Flux0 ρm ρbar (pairPsi p) (pairGradPhi p) ξ) (Icc 0 T)) ∧
      (∀ ξ, ContinuousOn (nl1Flux1 ρm ρbar (pairPsi p) (pairGradPhi p) ξ) (Icc 0 T)) ∧
      (∀ ξ, ContinuousOn (nl2HatGen ρm ρbar cPsiSq (pairPsi p) (pairGradPhi p) ξ) (Icc 0 T)) ∧
      (∀ t ∈ Icc 0 T,
        AEStronglyMeasurable (fun ξ ↦ nl1Flux0 ρm ρbar (pairPsi p) (pairGradPhi p) ξ t) volume) ∧
      (∀ t ∈ Icc 0 T,
        AEStronglyMeasurable (fun ξ ↦ nl1Flux1 ρm ρbar (pairPsi p) (pairGradPhi p) ξ t) volume) ∧
      (∀ t ∈ Icc 0 T, AEStronglyMeasurable
        (fun ξ ↦ nl2HatGen ρm ρbar cPsiSq (pairPsi p) (pairGradPhi p) ξ t) volume) ∧
      HasPointwiseWeightedBound c T 3 (nl1Flux0 ρm ρbar (pairPsi p) (pairGradPhi p) -
        nl1Flux0 ρm ρbar (pairPsi q) (pairGradPhi q)) L ∧
      HasPointwiseWeightedBound c T 3 (nl1Flux1 ρm ρbar (pairPsi p) (pairGradPhi p) -
        nl1Flux1 ρm ρbar (pairPsi q) (pairGradPhi q)) L ∧
      HasPointwiseWeightedBound c T 3 (nl2HatGen ρm ρbar cPsiSq (pairPsi p) (pairGradPhi p) -
        nl2HatGen ρm ρbar cPsiSq (pairPsi q) (pairGradPhi q)) L := by
  intro L; have hK4 := four_jap_le_convK0; have hR : 0 ≤ R := (norm_nonneg p).trans hp
  have pwb_psi (r : WeightedFourierPair c T) : HasPointwiseWeightedBound c T 3 (pairPsi r) ‖r‖ :=
    pwb_mk (norm_nonneg r) fun t ht ξ ↦ by
      nlinarith [pair_pointwise_sum_le r ht ξ, norm_nonneg (pairGradPhi r ξ t), ppos ξ 3]
  have pwb_g (r : WeightedFourierPair c T) : HasPointwiseWeightedBound c T 3 (pairGradPhi r) ‖r‖ :=
    pwb_mk (norm_nonneg r) fun t ht ξ ↦ by
      nlinarith [pair_pointwise_sum_le r ht ξ, norm_nonneg (pairPsi r ξ t), ppos ξ 3]
  have reg_pair (r : WeightedFourierPair c T) :
      Reg3 c T (pairPsi r) ‖r‖ ∧ ∀ j : Fin 2, Reg3 c T (fun ν s ↦ pairGradPhi r ν s j) ‖r‖ :=
    ⟨⟨continuousOn_pairPsi r, fun t ht ↦ aestronglyMeasurable_pairPsi r ht, pwb_psi r⟩, fun j ↦
      ⟨fun ξ ↦ ((EuclideanSpace.proj (𝕜 := ℂ) j).continuous).comp_continuousOn
          (continuousOn_pairGradPhi r ξ),
        fun t ht ↦ ((EuclideanSpace.proj (𝕜 := ℂ) j).continuous).comp_aestronglyMeasurable
          (aestronglyMeasurable_pairGradPhi r ht),
        pwb_mk (norm_nonneg r) fun t ht ξ ↦ (mul_le_mul_of_nonneg_left
          (PiLp.norm_apply_le (pairGradPhi r ξ t) j) (ppos ξ 3).le).trans
          (pwb_le (pwb_g r) ht ξ)⟩⟩
  let C (f : FnPair) (M D : ℝ) : Prop := Reg3 c T f.1 M ∧ Reg3 c T f.2 M ∧
    HasPointwiseWeightedBound c T 3 (f.1 - f.2) D
  have rc_fn {F G : Plane → ℝ → ℂ} {MF MG : ℝ} (hF : Reg3 c T F MF) (hG : Reg3 c T G MG) :
      Reg3 c T (freqConv F G) (convK0 * MF * MG) :=
    ⟨continuousOn_freqConv hc le_rfl hF.meas hG.meas hF.cont hG.cont hF.pwb hG.pwb, fun _ ht ↦
      aestronglyMeasurable_freqConv (integrable_of_weightedFourierENorm_lt_top hc le_rfl
        (weightedFourierENorm_lt_top_of_pointwise hF.meas hF.pwb) ht)
        (integrable_of_weightedFourierENorm_lt_top hc le_rfl
          (weightedFourierENorm_lt_top_of_pointwise hG.meas hG.pwb) ht),
      pwb_mono (hasPointwiseWeightedBound_freqConv hc le_rfl hF.meas hG.meas hF.pwb hG.pwb)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK4 (pwb_nn hF.pwb))
          (pwb_nn hG.pwb))⟩
  have alg : NlAlg C :=
    { conv := fun {f g M₁ D₁ M₂ D₂} _ _ ⟨hf1, hf2, hfd⟩ ⟨hg1, hg2, hgd⟩ ↦
        ⟨rc_fn hf1 hg1, rc_fn hf2 hg2, by
          have hfm := fun s hs ↦ (hf1.meas s hs).sub (hf2.meas s hs)
          have hgm := fun s hs ↦ (hg1.meas s hs).sub (hg2.meas s hs)
          refine pwb_mk (by have := convK0_pos.le; have := pwb_nn hfd; have := pwb_nn hgd
                            have := pwb_nn hf2.pwb; have := pwb_nn hg1.pwb; positivity)
            fun t ht ξ ↦ ?_
          have hint {A B : Plane → ℝ → ℂ} {MA MB : ℝ}
              (hAm : AEStronglyMeasurable (fun ν ↦ A ν t) volume)
              (hBm : AEStronglyMeasurable (fun ν ↦ B ν t) volume)
              (hA : HasPointwiseWeightedBound c T 3 A MA)
              (hB : HasPointwiseWeightedBound c T 3 B MB) :
              Integrable (fun ν : Plane ↦ A ν t * B (ξ - ν) t) volume :=
            ((integrable_japanese_conv (k := 3) le_rfl ξ).const_mul (4 * MA * MB)).mono'
              (hAm.mul (hBm.comp_quasiMeasurePreserving
                (Measure.measurePreserving_sub_left volume ξ).quasiMeasurePreserving))
              (Eventually.of_forall fun ν ↦ by
                have hm := mul_le_mul (pwb_le hA ht ν) (pwb_le hB ht (ξ - ν)) (by positivity)
                  (mul_nonneg (pwb_nn hA) (fbDecayWeight_nonneg _ _ _ _))
                have hw : fbDecayWeight c T ν t * fbDecayWeight c T (ξ - ν) t ≤ 4 := by
                  nlinarith [fbDecayWeight_le_two hc ν ht, fbDecayWeight_le_two hc (ξ - ν) ht,
                    fbDecayWeight_nonneg c T ν t, fbDecayWeight_nonneg c T (ξ - ν) t]
                rw [mul_one_div, le_div_iff₀' (mul_pos (ppos ν 3) (ppos (ξ - ν) 3)), norm_mul]
                nlinarith [hm, mul_le_mul_of_nonneg_left hw (mul_nonneg (pwb_nn hA) (pwb_nn hB))])
          have hdec : freqConv f.1 g.1 ξ t - freqConv f.2 g.2 ξ t =
              freqConv (f.1 - f.2) g.1 ξ t + freqConv f.2 (g.1 - g.2) ξ t := by
            rw [freqConv_apply, freqConv_apply, freqConv_apply, freqConv_apply,
              ← integral_sub (hint (hf1.meas t ht) (hg1.meas t ht) hf1.pwb hg1.pwb)
                (hint (hf2.meas t ht) (hg2.meas t ht) hf2.pwb hg2.pwb),
              ← integral_add (hint (hfm t ht) (hg1.meas t ht) hfd hg1.pwb)
                (hint (hf2.meas t ht) (hgm t ht) hf2.pwb hgd)]
            congr 1; ext ν; simp only [Pi.sub_apply]; ring
          have s1 : (1 + ‖ξ‖) ^ 3 * ‖freqConv (f.1 - f.2) g.1 ξ t‖ ≤
              4 * japaneseConvConst 3 * D₁ * M₂ * fbDecayWeight c T ξ t :=
            pwb_le (hasPointwiseWeightedBound_freqConv hc (k := 3) le_rfl hfm hg1.meas hfd
              hg1.pwb) ht ξ
          have s2 : (1 + ‖ξ‖) ^ 3 * ‖freqConv f.2 (g.1 - g.2) ξ t‖ ≤
              4 * japaneseConvConst 3 * M₁ * D₂ * fbDecayWeight c T ξ t :=
            pwb_le (hasPointwiseWeightedBound_freqConv hc (k := 3) le_rfl hf2.meas hgm
              hf2.pwb hgd) ht ξ
          have hsum : 4 * japaneseConvConst 3 * D₁ * M₂ + 4 * japaneseConvConst 3 * M₁ * D₂ ≤
              convK0 * (D₁ * M₂ + M₁ * D₂) := by
            linarith [mul_le_mul_of_nonneg_right hK4 (mul_nonneg (pwb_nn hfd) (pwb_nn hg1.pwb)),
              mul_le_mul_of_nonneg_right hK4 (mul_nonneg (pwb_nn hf2.pwb) (pwb_nn hgd))]
          change (1 + ‖ξ‖) ^ 3 * ‖freqConv f.1 g.1 ξ t - freqConv f.2 g.2 ξ t‖ ≤ _
          calc (1 + ‖ξ‖) ^ 3 * ‖freqConv f.1 g.1 ξ t - freqConv f.2 g.2 ξ t‖
              = (1 + ‖ξ‖) ^ 3 * ‖freqConv (f.1 - f.2) g.1 ξ t + freqConv f.2 (g.1 - g.2) ξ t‖ := by
                  rw [hdec]
            _ ≤ (1 + ‖ξ‖) ^ 3 * (‖freqConv (f.1 - f.2) g.1 ξ t‖ +
                  ‖freqConv f.2 (g.1 - g.2) ξ t‖) :=
                  mul_le_mul_of_nonneg_left (norm_add_le _ _) (ppos ξ 3).le
            _ = (1 + ‖ξ‖) ^ 3 * ‖freqConv (f.1 - f.2) g.1 ξ t‖ +
                  (1 + ‖ξ‖) ^ 3 * ‖freqConv f.2 (g.1 - g.2) ξ t‖ := by ring
            _ ≤ (4 * japaneseConvConst 3 * D₁ * M₂ + 4 * japaneseConvConst 3 * M₁ * D₂) *
                  fbDecayWeight c T ξ t := by linarith
            _ ≤ convK0 * (D₁ * M₂ + M₁ * D₂) * fbDecayWeight c T ξ t :=
                  mul_le_mul_of_nonneg_right hsum (fbDecayWeight_nonneg c T ξ t)⟩
      add := fun {f g _ _ _ _} ⟨hf1, hf2, hfd⟩ ⟨hg1, hg2, hgd⟩ ↦
        ⟨⟨fun ξ ↦ (hf1.cont ξ).add (hg1.cont ξ), fun t ht ↦ (hf1.meas t ht).add (hg1.meas t ht),
            pwb_add hf1.pwb hg1.pwb⟩,
          ⟨fun ξ ↦ (hf2.cont ξ).add (hg2.cont ξ), fun t ht ↦ (hf2.meas t ht).add (hg2.meas t ht),
            pwb_add hf2.pwb hg2.pwb⟩,
          pwb_mk (pwb_nn (pwb_add hfd hgd)) fun t ht ξ ↦ by
            have h := pwb_le (pwb_add hfd hgd) ht ξ; simp only [Pi.sub_apply] at h ⊢
            change (1 + ‖ξ‖) ^ 3 * ‖(f.1 ξ t + g.1 ξ t) - (f.2 ξ t + g.2 ξ t)‖ ≤ _
            rwa [show f.1 ξ t + g.1 ξ t - (f.2 ξ t + g.2 ξ t) =
              (f.1 ξ t - f.2 ξ t) + (g.1 ξ t - g.2 ξ t) by ring]⟩
      smul := fun a {f _ _} ⟨hf1, hf2, hfd⟩ ↦
        ⟨⟨fun ξ ↦ continuousOn_const.mul (hf1.cont ξ), fun t ht ↦ (hf1.meas t ht).const_mul _,
            pwb_smul a hf1.pwb⟩,
          ⟨fun ξ ↦ continuousOn_const.mul (hf2.cont ξ), fun t ht ↦ (hf2.meas t ht).const_mul _,
            pwb_smul a hf2.pwb⟩,
          pwb_mk (pwb_nn (pwb_smul a hfd)) fun t ht ξ ↦ by
            have h := pwb_le (pwb_smul a hfd) ht ξ; simp only [Pi.sub_apply] at h ⊢
            change (1 + ‖ξ‖) ^ 3 * ‖(a : ℂ) * f.1 ξ t - (a : ℂ) * f.2 ξ t‖ ≤ _
            rwa [show (a : ℂ) * f.1 ξ t - (a : ℂ) * f.2 ξ t = (a : ℂ) * (f.1 ξ t - f.2 ξ t) by
              ring]⟩
      mono := fun ⟨h1, h2, hd⟩ hle ↦ ⟨h1, h2, pwb_mono hd hle⟩ }
  obtain ⟨hp1, hp2⟩ := reg_pair p; obtain ⟨hq1, hq2⟩ := reg_pair q
  have mono_r {F : Plane → ℝ → ℂ} {M : ℝ} (h : Reg3 c T F M) (hMR : M ≤ R) : Reg3 c T F R :=
    ⟨h.cont, h.meas, pwb_mono h.pwb hMR⟩
  have hdiff_g (j : Fin 2) : HasPointwiseWeightedBound c T 3
      ((fun ν s ↦ pairGradPhi p ν s j) - (fun ν s ↦ pairGradPhi q ν s j)) ‖p - q‖ :=
    pwb_mk (norm_nonneg _) fun t ht ξ ↦ by
      have hsub : ((fun ν s ↦ pairGradPhi p ν s j) - (fun ν s ↦ pairGradPhi q ν s j)) ξ t =
          pairGradPhi (p - q) ξ t j := by rw [pairGradPhi_sub]; rfl
      rw [hsub]; exact (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le _ j) (ppos ξ 3).le
        ).trans (pwb_le (pwb_g (p - q)) ht ξ)
  rcases alg.nl_bounds hR (norm_nonneg (p - q)) ρm ρbar cPsiSq (pairPsi p) (pairPsi q)
      (pairGradPhi p) (pairGradPhi q)
      ⟨mono_r hp1 hp, mono_r hq1 hq, by rw [← pairPsi_sub]; exact pwb_psi (p - q)⟩
      ⟨mono_r (hp2 0) hp, mono_r (hq2 0) hq, hdiff_g 0⟩
      ⟨mono_r (hp2 1) hp, mono_r (hq2 1) hq, hdiff_g 1⟩ with
    ⟨⟨_, r0, _, d0⟩, ⟨_, r1, _, d1⟩, ⟨_, r2, _, d2⟩⟩
  exact ⟨r0.cont, r1.cont, r2.cont, r0.meas, r1.meas, r2.meas, d0, d1, d2⟩

/-- Tame Moser $k = 5$ bounds on `nl1Flux0`, `nl1Flux1`, and `nl2HatGen` for Wave 2. -/
theorem weightedFourierNorm_five_nl_le {c T : ℝ} (hc : 0 ≤ c) (ρm ρbar cPsiSq : ℝ)
    {ψHat : Plane → ℝ → ℂ} {gφHat : Plane → ℝ → ComplexPlane}
    (hψ : weightedFourierENorm c T 5 ψHat < ⊤) (hg : weightedFourierENorm c T 5 gφHat < ⊤) :
    let Y3 := weightedFourierNorm c T 3 ψHat + weightedFourierNorm c T 3 gφHat
    let Y5 := weightedFourierNorm c T 5 ψHat + weightedFourierNorm c T 5 gφHat
    let B5 := nlQuarticConst ρm ρbar cPsiSq * Y5 * (Y3 + Y3 ^ 2 + Y3 ^ 3)
    weightedFourierENorm c T 5 (nl1Flux0 ρm ρbar ψHat gφHat) < ⊤ ∧
      weightedFourierENorm c T 5 (nl1Flux1 ρm ρbar ψHat gφHat) < ⊤ ∧
      weightedFourierENorm c T 5 (nl2HatGen ρm ρbar cPsiSq ψHat gφHat) < ⊤ ∧
      weightedFourierNorm c T 5 (nl1Flux0 ρm ρbar ψHat gφHat) ≤ B5 ∧
      weightedFourierNorm c T 5 (nl1Flux1 ρm ρbar ψHat gφHat) ≤ B5 ∧
      weightedFourierNorm c T 5 (nl2HatGen ρm ρbar cPsiSq ψHat gφHat) ≤ B5 := by
  intro Y3 Y5 B5
  have hY3 : 0 ≤ Y3 := add_nonneg (weightedFourierNorm_nonneg _ _ _ _)
    (weightedFourierNorm_nonneg _ _ _ _)
  have hY5 : 0 ≤ Y5 := add_nonneg (weightedFourierNorm_nonneg _ _ _ _)
    (weightedFourierNorm_nonneg _ _ _ _)
  let C (f : FnPair) (M₃ M₅ : ℝ) : Prop := weightedFourierENorm c T 5 f.1 < ⊤ ∧
    weightedFourierNorm c T 3 f.1 ≤ M₃ ∧ weightedFourierNorm c T 5 f.1 ≤ M₅
  have h35 {F : Plane → ℝ → ℂ} (hF : weightedFourierENorm c T 5 F < ⊤) :=
    (weightedFourierENorm_le_of_le c T (by omega : 3 ≤ 5) F).trans_lt hF
  have smul_eNorm (a : ℂ) (k : ℕ) (F : Plane → ℝ → ℂ) :
      weightedFourierENorm c T k (fun ξ t ↦ a * F ξ t) = ‖a‖ₑ * weightedFourierENorm c T k F := by
    simp only [weightedFourierENorm_def, ENNReal.mul_iSup]
    refine iSup_congr fun t ↦ iSup_congr fun _ ↦ ?_
    rw [show (fun ξ : Plane ↦ ((1 + ‖ξ‖) ^ k / fbDecayWeight c T ξ t) • (a * F ξ t)) =
      a • fun ξ : Plane ↦ ((1 + ‖ξ‖) ^ k / fbDecayWeight c T ξ t) • F ξ t from
      funext fun ξ ↦ by simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul]; ring,
      eLpNorm_const_smul]
  have alg : NlAlg C :=
    { conv := fun {f g _ _ _ _} _ _ ⟨hf5, hf3, hfd⟩ ⟨hg5, hg3, hgd⟩ ↦
        ⟨weightedFourierENorm_freqConv_lt_top hc (k := 5) (by omega) hf5 hg5,
         (weightedFourierNorm_freqConv_le hc (k := 3) le_rfl (h35 hf5) (h35 hg5)).trans
           ((le_of_eq (by ring)).trans ((mul_le_mul four_jap_le_convK0
             (mul_le_mul hf3 hg3 (weightedFourierNorm_nonneg _ _ _ _)
               ((weightedFourierNorm_nonneg c T 3 f.1).trans hf3))
             (mul_nonneg (weightedFourierNorm_nonneg _ _ _ _) (weightedFourierNorm_nonneg _ _ _ _))
             convK0_pos.le).trans_eq (by ring))),
         (weightedFourierNorm_five_freqConv_le hc hf5 hg5).trans (mul_le_mul moser_le_convK0
           (add_le_add (mul_le_mul hfd hg3 (weightedFourierNorm_nonneg _ _ _ _)
             ((weightedFourierNorm_nonneg c T 5 f.1).trans hfd)) (mul_le_mul hf3 hgd
             (weightedFourierNorm_nonneg _ _ _ _) ((weightedFourierNorm_nonneg c T 3 f.1).trans
             hf3))) (add_nonneg (mul_nonneg (weightedFourierNorm_nonneg _ _ _ _)
             (weightedFourierNorm_nonneg _ _ _ _)) (mul_nonneg (weightedFourierNorm_nonneg _ _ _ _)
             (weightedFourierNorm_nonneg _ _ _ _))) convK0_pos.le)⟩
      add := fun {f g _ _ _ _} ⟨hf5, hf3, hfd⟩ ⟨hg5, hg3, hgd⟩ ↦
        ⟨(weightedFourierENorm_add_le c T 5 f.1 g.1).trans_lt (ENNReal.add_lt_top.mpr ⟨hf5, hg5⟩),
          (weightedFourierNorm_add_le (h35 hf5) (h35 hg5)).trans (add_le_add hf3 hg3),
          (weightedFourierNorm_add_le hf5 hg5).trans (add_le_add hfd hgd)⟩
      smul := fun a {f _ _} ⟨hf5, hf3, hfd⟩ ↦ by
        have hnn : (‖(a : ℂ)‖ₑ).toReal = |a| := by
          rw [eNorm_eq_nnNorm, ENNReal.coe_toReal, coe_nnNorm, Complex.norm_real, Real.norm_eq_abs]
        refine ⟨by rw [smul_eNorm]; exact ENNReal.mul_lt_top ENNReal.coe_lt_top hf5, ?_, ?_⟩
        · change weightedFourierNorm c T 3 (fun ξ t ↦ (a : ℂ) * f.1 ξ t) ≤ |a| * _
          rw [weightedFourierNorm_def, smul_eNorm, ENNReal.toReal_mul, ← weightedFourierNorm_def,
            hnn]; exact mul_le_mul_of_nonneg_left hf3 (abs_nonneg a)
        · change weightedFourierNorm c T 5 (fun ξ t ↦ (a : ℂ) * f.1 ξ t) ≤ |a| * _
          rw [weightedFourierNorm_def, smul_eNorm, ENNReal.toReal_mul, ← weightedFourierNorm_def,
            hnn]; exact mul_le_mul_of_nonneg_left hfd (abs_nonneg a)
      mono := fun ⟨hf5, hf3, hfd⟩ hle ↦ ⟨hf5, hf3, hfd.trans hle⟩ }
  have proj_bd (j : Fin 2) (k : ℕ) (hk : weightedFourierENorm c T k gφHat < ⊤) :
      weightedFourierENorm c T k (fun ν s ↦ gφHat ν s j) < ⊤ ∧
        weightedFourierNorm c T k (fun ν s ↦ gφHat ν s j) ≤ weightedFourierNorm c T k gφHat := by
    have hm : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (fun ξ ↦ gφHat ξ t j) volume := fun t ht ↦
      ((EuclideanSpace.proj (𝕜 := ℂ) j).continuous).comp_aestronglyMeasurable
        (aestronglyMeasurable_of_weightedFourierENorm_lt_top hk ht)
    have hae : ∀ t ∈ Icc 0 T, ∀ᵐ ξ ∂volume, (1 + ‖ξ‖) ^ k * ‖gφHat ξ t j‖ ≤
        weightedFourierNorm c T k gφHat * fbDecayWeight c T ξ t := fun t ht ↦ by
      filter_upwards [ae_bound_of_weightedFourierENorm_lt_top hk ht] with ξ hξ
      exact (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (gφHat ξ t) j) (ppos ξ k).le).trans hξ
    exact ⟨(weightedFourierENorm_le_of_ae_bound hm hae).trans_lt ENNReal.ofReal_lt_top,
      weightedFourierNorm_le_of_ae_bound (weightedFourierNorm_nonneg _ _ _ _) hm hae⟩
  have hg3 := (weightedFourierENorm_le_of_le c T (by omega : 3 ≤ 5) gφHat).trans_lt hg
  have hgC (j : Fin 2) : C (fun ν s ↦ gφHat ν s j, fun ν s ↦ gφHat ν s j) Y3 Y5 :=
    ⟨(proj_bd j 5 hg).1, (proj_bd j 3 hg3).2.trans
        (le_add_of_nonneg_left (weightedFourierNorm_nonneg _ _ _ _)),
      (proj_bd j 5 hg).2.trans (le_add_of_nonneg_left (weightedFourierNorm_nonneg _ _ _ _))⟩
  rcases alg.nl_bounds hY3 hY5 ρm ρbar cPsiSq ψHat ψHat gφHat gφHat
      ⟨hψ, le_add_of_nonneg_right (weightedFourierNorm_nonneg _ _ _ _),
        le_add_of_nonneg_right (weightedFourierNorm_nonneg _ _ _ _)⟩ (hgC 0) (hgC 1) with
    ⟨⟨_, r01, _, r03⟩, ⟨_, r11, _, r13⟩, ⟨_, r21, _, r23⟩⟩
  exact ⟨r01, r11, r21, r03, r13, r23⟩

end Papers.arxiv_2310_06449
