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

public import Papers.arxiv_2310_06449.FourierPhysicalBridge

import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Physical-Space Split-Exponential Decay and Weighted Fourier Data Regularity

Pointwise norm extraction from continuous `MemLp ... ∞` Fourier profiles, automatic
$L^1(\mathbb{R}^2)$ integrability of $(1 + \|\xi\|)^3$-weighted initial/terminal Fourier transforms,
and physical-space $L^2(\mathbb{R}^2)$ / $L^\infty(\mathbb{R}^2)$ algebraic decay of
$(\psi, \nabla \varphi, \sigma \nabla^2 \varphi)$ from `fbSplitWeight` (`arXiv:2310.06449v1`,
Sections 1.2, 3.3.3, and 4.1).
-/

public section
noncomputable section
namespace Papers.arxiv_2310_06449

open Complex Filter Laplacian MeasureTheory Metric Real Set
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace NNReal Real Topology

private lemma fin2 (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
private lemma abs_c_le (ξ : Plane) (j : Fin 2) : |ξ j| ≤ ‖ξ‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j
private lemma ppos (ξ : Plane) (k : ℕ) : 0 < (1 + ‖ξ‖) ^ k :=
  pow_pos (by linarith [norm_nonneg ξ]) k

/-! ### Continuous `MemLp ... ∞` pointwise bounds and automatic $L^1$ Fourier regularity -/

/-- Pointwise everywhere norm bound `‖g ξ‖ ≤ lpInfNorm g` for continuous `MemLp g ∞ volume`
profiles on $\mathbb{R}^2$. -/
theorem norm_le_lpInfNorm_of_continuous {E : Type*} [NormedAddCommGroup E] {g : Plane → E}
    (hg : Continuous g) (hmem : MemLp g ∞ volume) (ξ : Plane) :
    ‖g ξ‖ ≤ lpInfNorm g := by
  by_contra hlt; push Not at hlt
  let U := {ν : Plane | lpInfNorm g < ‖g ν‖}
  have hU_open : IsOpen U := isOpen_lt continuous_const hg.norm
  have hU_zero : volume U = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := volume)] with ν hν
    have hto := ENNReal.toReal_mono hmem.eLpNorm_lt_top.ne
      (hν.trans (eLpNormEssSup_le_eLpNorm_top (f := g) (μ := volume)))
    rw [eNorm_eq_nnNorm, ENNReal.coe_toReal, coe_nnNorm, ← lpInfNorm_def] at hto
    exact not_lt.mpr hto
  exact (hU_open.measure_pos volume ⟨ξ, hlt⟩).ne' hU_zero

/-- Continuity of `fourierHatGrad φ` when `fderiv ℝ φ` is integrable on $\mathbb{R}^2$. -/
theorem continuous_fourierHatGrad {φ : Plane → ℝ} (hφ' : Integrable (fderiv ℝ φ) volume) :
    Continuous (fourierHatGrad φ) := by
  rw [fourierHatGrad_def]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℂ)).comp (continuous_pi fun j ↦ ?_)
  rcases fin2 j with rfl | rfl
  · have h0 : (fun x ↦ gradient φ x 0) = fun x ↦ fderiv ℝ φ x e1Plane :=
      funext fun x ↦ (gradient_coord_zero φ x).trans (partialX_apply φ x)
    rw [h0]
    exact continuous_fourierHatReal ((ContinuousLinearMap.apply ℝ ℝ e1Plane).integrable_comp hφ')
  · have h1 : (fun x ↦ gradient φ x 1) = fun x ↦ fderiv ℝ φ x e2Plane :=
      funext fun x ↦ (gradient_coord_one φ x).trans (partialY_apply φ x)
    rw [h1]
    exact continuous_fourierHatReal ((ContinuousLinearMap.apply ℝ ℝ e2Plane).integrable_comp hφ')

/-- Pointwise bound and $L^1(\mathbb{R}^2)$ integrability of `fourierHatReal ψ₀` extracted from
weighted `MemLp` control of `(1 + ‖ξ‖) ^ 3 • fourierHatReal ψ₀ ξ`. -/
theorem fourierHatReal_psi0_reg {ψ₀ : Plane → ℝ} (hψ_int : Integrable ψ₀ volume)
    (hψ_mem : MemLp (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatReal ψ₀ ξ) ∞ volume) :
    let ε₁ := lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatReal ψ₀ ξ)
    0 ≤ ε₁ ∧ Continuous (fourierHatReal ψ₀) ∧ IsConjSymm (fourierHatReal ψ₀) ∧
      Integrable (fourierHatReal ψ₀) volume ∧
      ∀ ξ : Plane, (1 + ‖ξ‖) ^ 3 * ‖fourierHatReal ψ₀ ξ‖ ≤ ε₁ := by
  intro ε₁
  have hc : Continuous (fourierHatReal ψ₀) := continuous_fourierHatReal hψ_int
  have hcw : Continuous (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatReal ψ₀ ξ) :=
    ((continuous_const.add continuous_norm).pow 3).smul hc
  have hpt : ∀ ξ : Plane, (1 + ‖ξ‖) ^ 3 * ‖fourierHatReal ψ₀ ξ‖ ≤ ε₁ := fun ξ ↦ by
    have h := norm_le_lpInfNorm_of_continuous hcw hψ_mem ξ
    rwa [norm_smul, Real.norm_of_nonneg (ppos ξ 3).le] at h
  have hint : Integrable (fourierHatReal ψ₀) volume :=
    ((integrable_inv_one_add_norm_pow (k := 3) le_rfl).const_mul ε₁).mono' hc.aestronglyMeasurable
      (Eventually.of_forall fun ξ ↦ by
        rw [mul_one_div, le_div_iff₀' (ppos ξ 3)]; exact hpt ξ)
  exact ⟨lpInfNorm_nonneg _, hc, isConjSymm_fourierHatReal ψ₀, hint, hpt⟩

/-- Pointwise bound and $L^1(\mathbb{R}^2)$ integrability of `fourierHatReal φT` and
`‖ξ‖ * ‖fourierHatReal φT ξ‖` from inviscid weighted `MemLp` control of
`(1 + ‖ξ‖) ^ 3 • fourierHatGrad φT ξ` (`\eqref{aiaiaia}`). -/
theorem fourierHatGrad_phiT_inviscid_reg {φT : Plane → ℝ}
    (hφ_int : Integrable φT volume) (hdφ : Differentiable ℝ φT)
    (hφ' : Integrable (fderiv ℝ φT) volume)
    (hφ_mem : MemLp (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatGrad φT ξ) ∞ volume) :
    let ε₂ := lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatGrad φT ξ)
    0 ≤ ε₂ ∧ Continuous (fourierHatReal φT) ∧ IsConjSymm (fourierHatReal φT) ∧
      Integrable (fourierHatReal φT) volume ∧
      Integrable (fun ξ : Plane ↦ ‖ξ‖ * ‖fourierHatReal φT ξ‖) volume ∧
      ∀ ξ : Plane, (1 + ‖ξ‖) ^ 3 * (‖ξ‖ * ‖fourierHatReal φT ξ‖) ≤ ε₂ := by
  intro ε₂
  have hc : Continuous (fourierHatReal φT) := continuous_fourierHatReal hφ_int
  have hcw : Continuous (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatGrad φT ξ) :=
    ((continuous_const.add continuous_norm).pow 3).smul (continuous_fourierHatGrad hφ')
  have hpt : ∀ ξ : Plane, (1 + ‖ξ‖) ^ 3 * (‖ξ‖ * ‖fourierHatReal φT ξ‖) ≤ ε₂ := fun ξ ↦ by
    have h := norm_le_lpInfNorm_of_continuous hcw hφ_mem ξ
    rwa [norm_smul, Real.norm_of_nonneg (ppos ξ 3).le, norm_fourierHatGrad_eq hφ_int hdφ hφ' ξ] at h
  have h1_int : Integrable (fun ξ : Plane ↦ ‖ξ‖ * ‖fourierHatReal φT ξ‖) volume := by
    refine ((integrable_inv_one_add_norm_pow (k := 3) le_rfl).const_mul ε₂).mono'
      (continuous_norm.mul hc.norm).aestronglyMeasurable (Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), mul_one_div, le_div_iff₀' (ppos ξ 3)]
    exact hpt ξ
  have hloc : IntegrableOn (fourierHatReal φT) (closedBall (0 : Plane) 1) volume :=
    hc.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Plane) 1)
  have hfar : IntegrableOn (fourierHatReal φT) (closedBall (0 : Plane) 1)ᶜ volume := by
    refine h1_int.integrableOn.mono' hc.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with ξ hξ
    have hgt : 1 ≤ ‖ξ‖ := by
      have hnot : ¬ ‖ξ‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hξ
      linarith
    exact le_mul_of_one_le_left (norm_nonneg _) hgt
  have h0_int : Integrable (fourierHatReal φT) volume := by
    refine integrableOn_univ.mp ?_
    rw [← Set.union_compl_self (closedBall (0 : Plane) 1)]
    exact integrableOn_union.mpr ⟨hloc, hfar⟩
  exact ⟨lpInfNorm_nonneg _, hc, isConjSymm_fourierHatReal φT, h0_int, h1_int, hpt⟩

/-- Pointwise bound and $L^1(\mathbb{R}^2)$ integrability of `fourierHatReal φT` from viscous
weighted `MemLp` control of `((1 + ‖ξ‖) ^ 3 * (‖ξ‖ + σ * ‖ξ‖ ^ 2)) • fourierHatReal φT ξ`
(`PaperStabGMP.tex:361` and `1110`, $\sigma \ge 0$). -/
theorem fourierHatReal_viscous_phiT_reg {φT : Plane → ℝ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hφ_int : Integrable φT volume)
    (hφ_mem : MemLp (fun ξ : Plane ↦
      ((1 + ‖ξ‖) ^ 3 * (‖ξ‖ + σ * ‖ξ‖ ^ 2)) • fourierHatReal φT ξ) ∞ volume) :
    let ε₂ := lpInfNorm (fun ξ : Plane ↦
      ((1 + ‖ξ‖) ^ 3 * (‖ξ‖ + σ * ‖ξ‖ ^ 2)) • fourierHatReal φT ξ)
    0 ≤ ε₂ ∧ Continuous (fourierHatReal φT) ∧ IsConjSymm (fourierHatReal φT) ∧
      Integrable (fourierHatReal φT) volume ∧
      Integrable (fun ξ : Plane ↦ ‖ξ‖ * ‖fourierHatReal φT ξ‖) volume ∧
      ∀ ξ : Plane, (1 + ‖ξ‖) ^ 3 * ((‖ξ‖ + σ * ‖ξ‖ ^ 2) * ‖fourierHatReal φT ξ‖) ≤ ε₂ := by
  intro ε₂
  have hc : Continuous (fourierHatReal φT) := continuous_fourierHatReal hφ_int
  have hcw : Continuous (fun ξ : Plane ↦
      ((1 + ‖ξ‖) ^ 3 * (‖ξ‖ + σ * ‖ξ‖ ^ 2)) • fourierHatReal φT ξ) :=
    (((continuous_const.add continuous_norm).pow 3).mul
      (continuous_norm.add (continuous_const.mul (continuous_norm.pow 2)))).smul hc
  have hpt : ∀ ξ : Plane,
      (1 + ‖ξ‖) ^ 3 * ((‖ξ‖ + σ * ‖ξ‖ ^ 2) * ‖fourierHatReal φT ξ‖) ≤ ε₂ := fun ξ ↦ by
    have h := norm_le_lpInfNorm_of_continuous hcw hφ_mem ξ
    have hw_nn : 0 ≤ (1 + ‖ξ‖) ^ 3 * (‖ξ‖ + σ * ‖ξ‖ ^ 2) :=
      mul_nonneg (ppos ξ 3).le (by positivity)
    rw [norm_smul, Real.norm_of_nonneg hw_nn] at h
    exact (le_of_eq (mul_assoc _ _ _).symm).trans h
  have h1_int : Integrable (fun ξ : Plane ↦ ‖ξ‖ * ‖fourierHatReal φT ξ‖) volume := by
    refine ((integrable_inv_one_add_norm_pow (k := 3) le_rfl).const_mul ε₂).mono'
      (continuous_norm.mul hc.norm).aestronglyMeasurable (Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), mul_one_div, le_div_iff₀' (ppos ξ 3)]
    have hle : ‖ξ‖ * ‖fourierHatReal φT ξ‖ ≤ (‖ξ‖ + σ * ‖ξ‖ ^ 2) * ‖fourierHatReal φT ξ‖ :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (norm_nonneg _)
    exact (mul_le_mul_of_nonneg_left hle (ppos ξ 3).le).trans (hpt ξ)
  have hloc : IntegrableOn (fourierHatReal φT) (closedBall (0 : Plane) 1) volume :=
    hc.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Plane) 1)
  have hfar : IntegrableOn (fourierHatReal φT) (closedBall (0 : Plane) 1)ᶜ volume := by
    refine h1_int.integrableOn.mono' hc.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with ξ hξ
    have hgt : 1 ≤ ‖ξ‖ := by
      have hnot : ¬ ‖ξ‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hξ
      linarith
    exact le_mul_of_one_le_left (norm_nonneg _) hgt
  have h0_int : Integrable (fourierHatReal φT) volume := by
    refine integrableOn_univ.mp ?_
    rw [← Set.union_compl_self (closedBall (0 : Plane) 1)]
    exact integrableOn_union.mpr ⟨hloc, hfar⟩
  exact ⟨lpInfNorm_nonneg _, hc, isConjSymm_fourierHatReal φT, h0_int, h1_int, hpt⟩

/-! ### Physical-space $L^2(\mathbb{R}^2)$ and $L^\infty(\mathbb{R}^2)$ decay bounds -/

private lemma fbSplitWeight_le_sum {c T ε₁ ε₂ : ℝ} (hc : 0 < c) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    {t : ℝ} (ht : t ∈ Icc 0 T) (ξ : Plane) : fbSplitWeight c T ε₁ ε₂ ξ t ≤ ε₁ + ε₂ := by
  rw [fbSplitWeight_apply]
  have he1 := Real.exp_le_one_iff.mpr
    (by nlinarith [mul_nonneg hc.le ht.1, norm_nonneg ξ] : -c * ‖ξ‖ * t ≤ 0)
  have he2 := Real.exp_le_one_iff.mpr
    (by nlinarith [mul_nonneg hc.le (sub_nonneg.mpr ht.2), norm_nonneg ξ] :
      -c * ‖ξ‖ * (T - t) ≤ 0)
  nlinarith

private lemma fourierInvHatReal_slice_decay {c T ε₁ ε₂ K : ℝ} (hc : 0 < c) (hε₁ : 0 ≤ ε₁)
    (hε₂ : 0 ≤ ε₂) (hK : 0 ≤ K) {F : Plane → ℂ} {t : ℝ} (ht : t ∈ Icc 0 T)
    (hFm : AEStronglyMeasurable F volume)
    (hF : ∀ ξ : Plane, (1 + ‖ξ‖) ^ 3 * ‖F ξ‖ ≤ K * fbSplitWeight c T ε₁ ε₂ ξ t) :
    MemLp (fourierInvHatReal F) 2 volume ∧ MemLp (fourierInvHatReal F) ∞ volume ∧
      lpTwoNorm (fourierInvHatReal F) ≤
        splitDecayTwoConst c * K * (ε₁ / (1 + t) + ε₂ / (1 + T - t)) ∧
      lpInfNorm (fourierInvHatReal F) ≤
        splitDecayInfConst c * K * (ε₁ / (1 + t) ^ 2 + ε₂ / (1 + T - t) ^ 2) := by
  let G : Plane → ℝ → ℂ := fun ξ _ ↦ F ξ
  have hG_sp (ξ : Plane) : (1 + ‖ξ‖) ^ 3 * ‖G ξ t‖ ≤
      fbSplitWeight c T (K * ε₁) (K * ε₂) ξ t :=
    (hF ξ).trans_eq (by simp only [fbSplitWeight_apply]; ring)
  have hw_ub (ξ : Plane) : fbSplitWeight c T ε₁ ε₂ ξ t ≤ ε₁ + ε₂ :=
    fbSplitWeight_le_sum hc hε₁ hε₂ ht ξ
  have hF_int : Integrable F volume :=
    ((integrable_inv_one_add_norm_pow (k := 3) le_rfl).const_mul (K * (ε₁ + ε₂))).mono' hFm
      (Eventually.of_forall fun ξ ↦ by
        rw [mul_one_div, le_div_iff₀' (ppos ξ 3)]
        exact (hF ξ).trans (mul_le_mul_of_nonneg_left (hw_ub ξ) hK))
  have hF_two : MemLp F 2 volume :=
    MemLp.mono' ((memLp_two_inv_one_add_norm_pow (k := 3) (by omega)).const_mul (K * (ε₁ + ε₂)))
      hFm (Eventually.of_forall fun ξ ↦ by
        rw [mul_one_div, le_div_iff₀' (ppos ξ 3)]
        exact (hF ξ).trans (mul_le_mul_of_nonneg_left (hw_ub ξ) hK))
  have hm_real : AEStronglyMeasurable (fourierInvHatReal F) volume := by
    rw [fourierInvHatReal_def]
    exact (Complex.reCLM.continuous.comp (continuous_fourierInvHat hF_int)).aestronglyMeasurable
  have hmem2 : MemLp (fourierInvHatReal F) 2 volume := by
    rw [memLp_iff]
    have hle : eLpNorm (fourierInvHatReal F) 2 volume ≤ eLpNorm (fourierInvHat F) 2 volume :=
      eLpNorm_mono hm_real fun x ↦ by
        rw [fourierInvHatReal_apply, Real.norm_eq_abs]; exact Complex.abs_re_le_norm _
    rw [eLpNorm_fourierInvHat_two hF_int hF_two] at hle
    exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF_two.eLpNorm_lt_top)
  have hmem_inf : MemLp (fourierInvHatReal F) ∞ volume :=
    memLp_top_of_bound hm_real (∫ ξ : Plane, ‖F ξ‖) (Eventually.of_forall fun x ↦ by
      rw [fourierInvHatReal_apply, Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans (norm_fourierInvHat_le x))
  have hb2 := (lpTwoNorm_fourierInvHatReal_le hF_int hF_two).trans
    (lpTwoNorm_fourierInvHat_le_of_fbSplitWeight hc (mul_nonneg hK hε₁) (mul_nonneg hK hε₂) ht
      hFm hG_sp)
  have hbinf := (lpInfNorm_fourierInvHatReal_le hF_int).trans
    (lpInfNorm_fourierInvHat_le_of_fbSplitWeight hc (mul_nonneg hK hε₁) (mul_nonneg hK hε₂) ht
      hFm hG_sp)
  exact ⟨hmem2, hmem_inf, hb2.trans_eq (by ring_nf), hbinf.trans_eq (by ring_nf)⟩

/-- Physical-space $L^2(\mathbb{R}^2)$ and $L^\infty(\mathbb{R}^2)$ algebraic decay of
$(\psi(\cdot, t), \nabla \varphi(\cdot, t))$ from `fbSplitWeight` ($\sigma \ge 0$). -/
theorem physical_decay_of_fbSplitWeight {c T σ ε₁ ε₂ K : ℝ} (hc : 0 < c) (hσ : 0 ≤ σ)
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hK : 0 ≤ K) {Ψ Φ : Plane → ℂ} {t : ℝ} (ht : t ∈ Icc 0 T)
    (hΨm : AEStronglyMeasurable Ψ volume) (hΦ_int : Integrable Φ volume)
    (hbd : ∀ ξ : Plane,
      (1 + ‖ξ‖) ^ 3 * (‖Ψ ξ‖ + (‖ξ‖ + σ * ‖ξ‖ ^ 2) * ‖Φ ξ‖) ≤ K * fbSplitWeight c T ε₁ ε₂ ξ t) :
    let ψ_t := fourierInvHatReal Ψ
    let φ_t := fourierInvHatReal Φ
    MemLp ψ_t 2 volume ∧ MemLp ψ_t ∞ volume ∧
      MemLp (gradient φ_t) 2 volume ∧ MemLp (gradient φ_t) ∞ volume ∧
      lpTwoNorm ψ_t + lpTwoNorm (gradient φ_t) ≤
        3 * splitDecayTwoConst c * K * (ε₁ / (1 + t) + ε₂ / (1 + T - t)) ∧
      lpInfNorm ψ_t + lpInfNorm (gradient φ_t) ≤
        3 * splitDecayInfConst c * K * (ε₁ / (1 + t) ^ 2 + ε₂ / (1 + T - t) ^ 2) := by
  intro ψ_t φ_t
  have hΨ_bd := fourierInvHatReal_slice_decay hc hε₁ hε₂ hK ht hΨm fun ξ ↦
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (ppos ξ 3).le).trans
      (hbd ξ)
  let G (j : Fin 2) : Plane → ℂ := fun ξ ↦ I * (ξ j : ℂ) * Φ ξ
  have hGm (j : Fin 2) : AEStronglyMeasurable (G j) volume :=
    ((by fun_prop : Continuous fun ξ : Plane ↦ I * (ξ j : ℂ)).aestronglyMeasurable).mul
      hΦ_int.aestronglyMeasurable
  have hG_bd (j : Fin 2) := fourierInvHatReal_slice_decay hc hε₁ hε₂ hK ht (hGm j) fun ξ ↦ by
    have h1 : ‖G j ξ‖ ≤ (‖ξ‖ + σ * ‖ξ‖ ^ 2) * ‖Φ ξ‖ := by
      dsimp [G]; rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        ((abs_c_le ξ j).trans (le_add_of_nonneg_right (by positivity))) (norm_nonneg _)
    exact (mul_le_mul_of_nonneg_left h1 (ppos ξ 3).le).trans
      ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (ppos ξ 3).le).trans
        (hbd ξ))
  have hΦ1_int : Integrable (fun ξ : Plane ↦ ‖ξ‖ * ‖Φ ξ‖) volume := by
    refine ((integrable_inv_one_add_norm_pow (k := 3) le_rfl).const_mul
        (K * (ε₁ + ε₂))).mono' (continuous_norm.aestronglyMeasurable.mul
        hΦ_int.aestronglyMeasurable.norm) (Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), mul_one_div, le_div_iff₀' (ppos ξ 3)]
    have hw := fbSplitWeight_le_sum hc hε₁ hε₂ ht ξ
    have hle : ‖ξ‖ * ‖Φ ξ‖ ≤ (‖ξ‖ + σ * ‖ξ‖ ^ 2) * ‖Φ ξ‖ :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (norm_nonneg _)
    exact ((mul_le_mul_of_nonneg_left hle (ppos ξ 3).le).trans
      ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (ppos ξ 3).le).trans
        (hbd ξ))).trans (mul_le_mul_of_nonneg_left hw hK)
  let g0 := fourierInvHatReal (G 0)
  let g1 := fourierInvHatReal (G 1)
  have hg_eq : gradient φ_t = fun x ↦ WithLp.toLp 2 ![g0 x, g1 x] := by
    ext x j; rcases fin2 j with rfl | rfl
    · exact gradient_fourierInvHatReal_coord hΦ_int hΦ1_int x 0
    · exact gradient_fourierInvHatReal_coord hΦ_int hΦ1_int x 1
  have hgm_aesm : AEStronglyMeasurable (gradient φ_t) volume := by
    rw [hg_eq]
    have hcont_lp : Continuous (fun v : ℝ × ℝ ↦ WithLp.toLp 2 ![v.1, v.2]) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun j ↦ by
        fin_cases j <;> [exact continuous_fst; exact continuous_snd])
    exact hcont_lp.comp_aestronglyMeasurable
      ((hG_bd 0).1.aestronglyMeasurable.prodMk (hG_bd 1).1.aestronglyMeasurable)
  have hg_pt (x : Plane) : ‖gradient φ_t x‖ ≤ ‖g0 x‖ + ‖g1 x‖ := by
    rw [hg_eq]
    have hsq : ‖WithLp.toLp 2 ![g0 x, g1 x]‖ ^ 2 ≤ (‖g0 x‖ + ‖g1 x‖) ^ 2 := by
      rw [plane_norm_sq]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [norm_nonneg (g0 x), norm_nonneg (g1 x), Real.norm_eq_abs (g0 x),
        Real.norm_eq_abs (g1 x), sq_abs (g0 x), sq_abs (g1 x)]
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
      ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (add_nonneg (norm_nonneg _) (norm_nonneg _))))
  have hg2_eLp : eLpNorm (gradient φ_t) 2 volume ≤ eLpNorm g0 2 volume + eLpNorm g1 2 volume := by
    refine (eLpNorm_mono_real hgm_aesm hg_pt).trans ?_
    have htri : eLpNorm (fun x ↦ ‖g0 x‖ + ‖g1 x‖) 2 volume ≤
        eLpNorm (fun x ↦ ‖g0 x‖) 2 volume + eLpNorm (fun x ↦ ‖g1 x‖) 2 volume :=
      eLpNorm_add_le (f := fun x ↦ ‖g0 x‖) (g := fun x ↦ ‖g1 x‖) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    rw [eLpNorm_norm g0 (hG_bd 0).1.aestronglyMeasurable,
      eLpNorm_norm g1 (hG_bd 1).1.aestronglyMeasurable] at htri
    exact htri
  have hginf_eLp : eLpNorm (gradient φ_t) ∞ volume ≤ eLpNorm g0 ∞ volume + eLpNorm g1 ∞ volume := by
    refine (eLpNorm_mono_real hgm_aesm hg_pt).trans ?_
    have htri : eLpNorm (fun x ↦ ‖g0 x‖ + ‖g1 x‖) ∞ volume ≤
        eLpNorm (fun x ↦ ‖g0 x‖) ∞ volume + eLpNorm (fun x ↦ ‖g1 x‖) ∞ volume :=
      eLpNorm_add_le (f := fun x ↦ ‖g0 x‖) (g := fun x ↦ ‖g1 x‖) le_top
    rw [eLpNorm_norm g0 (hG_bd 0).1.aestronglyMeasurable,
      eLpNorm_norm g1 (hG_bd 1).1.aestronglyMeasurable] at htri
    exact htri
  have hg2_mem : MemLp (gradient φ_t) 2 volume :=
    memLp_iff.mpr (hg2_eLp.trans_lt (ENNReal.add_lt_top.mpr
      ⟨(hG_bd 0).1.eLpNorm_lt_top, (hG_bd 1).1.eLpNorm_lt_top⟩))
  have hginf_mem : MemLp (gradient φ_t) ∞ volume :=
    memLp_iff.mpr (hginf_eLp.trans_lt (ENNReal.add_lt_top.mpr
      ⟨(hG_bd 0).2.1.eLpNorm_lt_top, (hG_bd 1).2.1.eLpNorm_lt_top⟩))
  have hg2_norm : lpTwoNorm (gradient φ_t) ≤ lpTwoNorm g0 + lpTwoNorm g1 := by
    rw [lpTwoNorm_def, lpTwoNorm_def, lpTwoNorm_def,
      ← ENNReal.toReal_add (hG_bd 0).1.eLpNorm_lt_top.ne (hG_bd 1).1.eLpNorm_lt_top.ne]
    exact ENNReal.toReal_mono (ENNReal.add_lt_top.mpr
      ⟨(hG_bd 0).1.eLpNorm_lt_top, (hG_bd 1).1.eLpNorm_lt_top⟩).ne hg2_eLp
  have hginf_norm : lpInfNorm (gradient φ_t) ≤ lpInfNorm g0 + lpInfNorm g1 := by
    rw [lpInfNorm_def, lpInfNorm_def, lpInfNorm_def,
      ← ENNReal.toReal_add (hG_bd 0).2.1.eLpNorm_lt_top.ne (hG_bd 1).2.1.eLpNorm_lt_top.ne]
    exact ENNReal.toReal_mono (ENNReal.add_lt_top.mpr
      ⟨(hG_bd 0).2.1.eLpNorm_lt_top, (hG_bd 1).2.1.eLpNorm_lt_top⟩).ne hginf_eLp
  refine ⟨hΨ_bd.1, hΨ_bd.2.1, hg2_mem, hginf_mem, ?_, ?_⟩
  · linarith [hΨ_bd.2.2.1, hg2_norm, (hG_bd 0).2.2.1, (hG_bd 1).2.2.1]
  · linarith [hΨ_bd.2.2.2, hginf_norm, (hG_bd 0).2.2.2, (hG_bd 1).2.2.2]

/-- Uniform-in-$(\sigma, T)$ physical-space $L^2(\mathbb{R}^2)$ and $L^\infty(\mathbb{R}^2)$
algebraic decay of the viscous Hessian `σ • iteratedFDeriv ℝ 2 φ_t` for $\sigma > 0$
(`\eqref{viscoNL2}` and `\eqref{viscoNLinf}`, `PaperStabGMP.tex:1118-1127`). -/
theorem viscous_hessian_decay_of_fbSplitWeight {c T σ ε₁ ε₂ K : ℝ} (hc : 0 < c) (hσ : 0 < σ)
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hK : 0 ≤ K) {Φ : Plane → ℂ} {t : ℝ} (ht : t ∈ Icc 0 T)
    (hΦ_int : Integrable Φ volume)
    (hbd : ∀ ξ : Plane,
      (1 + ‖ξ‖) ^ 3 * ((‖ξ‖ + σ * ‖ξ‖ ^ 2) * ‖Φ ξ‖) ≤ K * fbSplitWeight c T ε₁ ε₂ ξ t) :
    let φ_t := fourierInvHatReal Φ
    MemLp (fun x ↦ σ • iteratedFDeriv ℝ 2 φ_t x) 2 volume ∧
      MemLp (fun x ↦ σ • iteratedFDeriv ℝ 2 φ_t x) ∞ volume ∧
      lpTwoNorm (fun x ↦ σ • iteratedFDeriv ℝ 2 φ_t x) ≤
        4 * splitDecayTwoConst c * K * (ε₁ / (1 + t) + ε₂ / (1 + T - t)) ∧
      lpInfNorm (fun x ↦ σ • iteratedFDeriv ℝ 2 φ_t x) ≤
        4 * splitDecayInfConst c * K * (ε₁ / (1 + t) ^ 2 + ε₂ / (1 + T - t) ^ 2) := by
  intro φ_t
  have hw_ub (ξ : Plane) : fbSplitWeight c T ε₁ ε₂ ξ t ≤ ε₁ + ε₂ :=
    fbSplitWeight_le_sum hc hε₁ hε₂ ht ξ
  have hΦ1_int : Integrable (fun ξ : Plane ↦ ‖ξ‖ * ‖Φ ξ‖) volume := by
    refine ((integrable_inv_one_add_norm_pow (k := 3) le_rfl).const_mul
        (K * (ε₁ + ε₂))).mono' (continuous_norm.aestronglyMeasurable.mul
        hΦ_int.aestronglyMeasurable.norm) (Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), mul_one_div, le_div_iff₀' (ppos ξ 3)]
    have hle : ‖ξ‖ * ‖Φ ξ‖ ≤ (‖ξ‖ + σ * ‖ξ‖ ^ 2) * ‖Φ ξ‖ :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (norm_nonneg _)
    exact ((mul_le_mul_of_nonneg_left hle (ppos ξ 3).le).trans (hbd ξ)).trans
      (mul_le_mul_of_nonneg_left (hw_ub ξ) hK)
  have hΦ2_int : Integrable (fun ξ : Plane ↦ ‖ξ‖ ^ 2 * ‖Φ ξ‖) volume := by
    refine ((integrable_inv_one_add_norm_pow (k := 3) le_rfl).const_mul
        (σ⁻¹ * K * (ε₁ + ε₂))).mono' ((continuous_norm.pow 2).aestronglyMeasurable.mul
        hΦ_int.aestronglyMeasurable.norm) (Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), mul_one_div, le_div_iff₀' (ppos ξ 3)]
    have hle : σ * (‖ξ‖ ^ 2 * ‖Φ ξ‖) ≤ (‖ξ‖ + σ * ‖ξ‖ ^ 2) * ‖Φ ξ‖ := by
      nlinarith [norm_nonneg ξ, norm_nonneg (Φ ξ)]
    have h1 := ((mul_le_mul_of_nonneg_left hle (ppos ξ 3).le).trans (hbd ξ)).trans
      (mul_le_mul_of_nonneg_left (hw_ub ξ) hK)
    calc (1 + ‖ξ‖) ^ 3 * (‖ξ‖ ^ 2 * ‖Φ ξ‖)
        = σ⁻¹ * ((1 + ‖ξ‖) ^ 3 * (σ * (‖ξ‖ ^ 2 * ‖Φ ξ‖))) := by
          field_simp [hσ.ne']
      _ ≤ σ⁻¹ * (K * (ε₁ + ε₂)) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hσ.le)
      _ = σ⁻¹ * K * (ε₁ + ε₂) := by ring
  have hu : ContDiff ℝ 2 φ_t := contDiff_two_fourierInvHatReal hΦ_int hΦ1_int hΦ2_int
  have hm_hess : AEStronglyMeasurable (fun x ↦ σ • iteratedFDeriv ℝ 2 φ_t x) volume :=
    ((hu.continuous_iteratedFDeriv (m := 2) le_rfl).const_smul σ).aestronglyMeasurable
  let H (i j : Fin 2) : Plane → ℂ := fun ξ ↦ (σ : ℂ) * (-(((ξ i * ξ j : ℝ) : ℂ)) * Φ ξ)
  have hHm (i j : Fin 2) : AEStronglyMeasurable (H i j) volume :=
    measurable_const.aestronglyMeasurable.mul
      (((by fun_prop : Continuous fun ξ : Plane ↦
        -(((ξ i * ξ j : ℝ) : ℂ))).aestronglyMeasurable).mul hΦ_int.aestronglyMeasurable)
  have hH_bd (i j : Fin 2) := fourierInvHatReal_slice_decay hc hε₁ hε₂ hK ht (hHm i j) fun ξ ↦ by
    have h1 : ‖H i j ξ‖ ≤ (‖ξ‖ + σ * ‖ξ‖ ^ 2) * ‖Φ ξ‖ := by
      dsimp [H]; rw [norm_mul, norm_mul, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg hσ.le, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have hij : |ξ i| * |ξ j| ≤ ‖ξ‖ ^ 2 := by
        rw [sq]; exact mul_le_mul (abs_c_le ξ i) (abs_c_le ξ j) (abs_nonneg _) (norm_nonneg _)
      calc σ * (|ξ i| * |ξ j| * ‖Φ ξ‖)
          ≤ σ * (‖ξ‖ ^ 2 * ‖Φ ξ‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hij (norm_nonneg _)) hσ.le
        _ ≤ (‖ξ‖ + σ * ‖ξ‖ ^ 2) * ‖Φ ξ‖ := by nlinarith [norm_nonneg ξ, norm_nonneg (Φ ξ)]
    exact (mul_le_mul_of_nonneg_left h1 (ppos ξ 3).le).trans (hbd ξ)
  let h (i j : Fin 2) (x : Plane) : ℝ := ‖fourierInvHatReal (H i j) x‖
  have hpt (x : Plane) : ‖σ • iteratedFDeriv ℝ 2 φ_t x‖ ≤
      h 0 0 x + h 0 1 x + h 1 0 x + h 1 1 x := by
    have h00 := second_partial_fourierInvHatReal hΦ_int hΦ1_int hΦ2_int 0 0 x
    have h01 := second_partial_fourierInvHatReal hΦ_int hΦ1_int hΦ2_int 0 1 x
    have h10 := second_partial_fourierInvHatReal hΦ_int hΦ1_int hΦ2_int 1 0 x
    have h11 := second_partial_fourierInvHatReal hΦ_int hΦ1_int hΦ2_int 1 1 x
    have hb0 : EuclideanSpace.basisFun (Fin 2) ℝ 0 = e1Plane := by
      ext k; rcases fin2 k with rfl | rfl <;> simp [EuclideanSpace.basisFun_apply]
    have hb1 : EuclideanSpace.basisFun (Fin 2) ℝ 1 = e2Plane := by
      ext k; rcases fin2 k with rfl | rfl <;> simp [EuclideanSpace.basisFun_apply]
    simp only [hb0, hb1, ← partialX_apply, ← partialY_apply] at h00 h01 h10 h11
    have hsc (i j : Fin 2) : ‖σ * fourierInvHatReal
        (fun ξ ↦ -(((ξ i * ξ j : ℝ) : ℂ)) * Φ ξ) x‖ = h i j x := by
      dsimp [h, H]; rw [fourierInvHatReal_const_real_mul]
    rw [norm_smul, Real.norm_of_nonneg hσ.le]
    have hle := mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_two_le_partials hu x) hσ.le
    have hmul_abs (r : ℝ) : σ * ‖r‖ = ‖σ * r‖ := by
      rw [norm_mul, Real.norm_of_nonneg hσ.le]
    calc σ * ‖iteratedFDeriv ℝ 2 φ_t x‖
        ≤ σ * ‖partialX (partialX φ_t) x‖ + σ * ‖partialX (partialY φ_t) x‖ +
            σ * ‖partialY (partialX φ_t) x‖ + σ * ‖partialY (partialY φ_t) x‖ := by linarith
      _ = h 0 0 x + h 0 1 x + h 1 0 x + h 1 1 x := by
          rw [hmul_abs, hmul_abs, hmul_abs, hmul_abs, h00, h01, h10, h11,
            hsc 0 0, hsc 0 1, hsc 1 0, hsc 1 1]
  have heLp (p : ℝ≥0∞) (hp : 1 ≤ p) :
      eLpNorm (fun x ↦ σ • iteratedFDeriv ℝ 2 φ_t x) p volume ≤
        eLpNorm (fourierInvHatReal (H 0 0)) p volume +
          eLpNorm (fourierInvHatReal (H 0 1)) p volume +
          eLpNorm (fourierInvHatReal (H 1 0)) p volume +
          eLpNorm (fourierInvHatReal (H 1 1)) p volume := by
    refine (eLpNorm_mono_real hm_hess hpt).trans ?_
    have h1 : eLpNorm (fun x ↦ h 0 0 x + h 0 1 x) p volume ≤
        eLpNorm (h 0 0) p volume + eLpNorm (h 0 1) p volume :=
      eLpNorm_add_le (f := h 0 0) (g := h 0 1) (μ := volume) hp
    have h2 : eLpNorm (fun x ↦ h 0 0 x + h 0 1 x + h 1 0 x) p volume ≤
        eLpNorm (h 0 0) p volume + eLpNorm (h 0 1) p volume + eLpNorm (h 1 0) p volume :=
      (eLpNorm_add_le (f := fun x ↦ h 0 0 x + h 0 1 x) (g := h 1 0) (μ := volume) hp).trans
        (add_le_add h1 (le_refl _))
    have h3 : eLpNorm (fun x ↦ h 0 0 x + h 0 1 x + h 1 0 x + h 1 1 x) p volume ≤
        eLpNorm (h 0 0) p volume + eLpNorm (h 0 1) p volume +
          eLpNorm (h 1 0) p volume + eLpNorm (h 1 1) p volume :=
      (eLpNorm_add_le (f := fun x ↦ h 0 0 x + h 0 1 x + h 1 0 x) (g := h 1 1) (μ := volume)
        hp).trans (add_le_add h2 (le_refl _))
    simpa only [h, eLpNorm_norm _ (hH_bd 0 0).1.aestronglyMeasurable,
      eLpNorm_norm _ (hH_bd 0 1).1.aestronglyMeasurable,
      eLpNorm_norm _ (hH_bd 1 0).1.aestronglyMeasurable,
      eLpNorm_norm _ (hH_bd 1 1).1.aestronglyMeasurable] using h3
  have he2 := heLp 2 (by norm_num)
  have heinf := heLp ∞ le_top
  have h2_lt : eLpNorm (fourierInvHatReal (H 0 0)) 2 volume +
      eLpNorm (fourierInvHatReal (H 0 1)) 2 volume +
      eLpNorm (fourierInvHatReal (H 1 0)) 2 volume +
      eLpNorm (fourierInvHatReal (H 1 1)) 2 volume < ⊤ :=
    ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
      ⟨(hH_bd 0 0).1.eLpNorm_lt_top, (hH_bd 0 1).1.eLpNorm_lt_top⟩,
      (hH_bd 1 0).1.eLpNorm_lt_top⟩, (hH_bd 1 1).1.eLpNorm_lt_top⟩
  have hinf_lt : eLpNorm (fourierInvHatReal (H 0 0)) ∞ volume +
      eLpNorm (fourierInvHatReal (H 0 1)) ∞ volume +
      eLpNorm (fourierInvHatReal (H 1 0)) ∞ volume +
      eLpNorm (fourierInvHatReal (H 1 1)) ∞ volume < ⊤ :=
    ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
      ⟨(hH_bd 0 0).2.1.eLpNorm_lt_top, (hH_bd 0 1).2.1.eLpNorm_lt_top⟩,
      (hH_bd 1 0).2.1.eLpNorm_lt_top⟩, (hH_bd 1 1).2.1.eLpNorm_lt_top⟩
  have hnorm2 : lpTwoNorm (fun x ↦ σ • iteratedFDeriv ℝ 2 φ_t x) ≤
      lpTwoNorm (fourierInvHatReal (H 0 0)) + lpTwoNorm (fourierInvHatReal (H 0 1)) +
        lpTwoNorm (fourierInvHatReal (H 1 0)) + lpTwoNorm (fourierInvHatReal (H 1 1)) := by
    have hto := ENNReal.toReal_mono h2_lt.ne he2
    rw [ENNReal.toReal_add (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
          ⟨(hH_bd 0 0).1.eLpNorm_lt_top, (hH_bd 0 1).1.eLpNorm_lt_top⟩,
          (hH_bd 1 0).1.eLpNorm_lt_top⟩).ne (hH_bd 1 1).1.eLpNorm_lt_top.ne,
      ENNReal.toReal_add (ENNReal.add_lt_top.mpr
          ⟨(hH_bd 0 0).1.eLpNorm_lt_top, (hH_bd 0 1).1.eLpNorm_lt_top⟩).ne
        (hH_bd 1 0).1.eLpNorm_lt_top.ne,
      ENNReal.toReal_add (hH_bd 0 0).1.eLpNorm_lt_top.ne (hH_bd 0 1).1.eLpNorm_lt_top.ne] at hto
    simpa only [lpTwoNorm_def] using hto
  have hnorminf : lpInfNorm (fun x ↦ σ • iteratedFDeriv ℝ 2 φ_t x) ≤
      lpInfNorm (fourierInvHatReal (H 0 0)) + lpInfNorm (fourierInvHatReal (H 0 1)) +
        lpInfNorm (fourierInvHatReal (H 1 0)) + lpInfNorm (fourierInvHatReal (H 1 1)) := by
    have hto := ENNReal.toReal_mono hinf_lt.ne heinf
    rw [ENNReal.toReal_add (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
          ⟨(hH_bd 0 0).2.1.eLpNorm_lt_top, (hH_bd 0 1).2.1.eLpNorm_lt_top⟩,
          (hH_bd 1 0).2.1.eLpNorm_lt_top⟩).ne (hH_bd 1 1).2.1.eLpNorm_lt_top.ne,
      ENNReal.toReal_add (ENNReal.add_lt_top.mpr
          ⟨(hH_bd 0 0).2.1.eLpNorm_lt_top, (hH_bd 0 1).2.1.eLpNorm_lt_top⟩).ne
        (hH_bd 1 0).2.1.eLpNorm_lt_top.ne,
      ENNReal.toReal_add (hH_bd 0 0).2.1.eLpNorm_lt_top.ne
        (hH_bd 0 1).2.1.eLpNorm_lt_top.ne] at hto
    simpa only [lpInfNorm_def] using hto
  refine ⟨memLp_iff.mpr (he2.trans_lt h2_lt), memLp_iff.mpr (heinf.trans_lt hinf_lt), ?_, ?_⟩
  · linarith [hnorm2, (hH_bd 0 0).2.2.1, (hH_bd 0 1).2.2.1, (hH_bd 1 0).2.2.1, (hH_bd 1 1).2.2.1]
  · linarith [hnorminf, (hH_bd 0 0).2.2.2, (hH_bd 0 1).2.2.2, (hH_bd 1 0).2.2.2,
      (hH_bd 1 1).2.2.2]

end Papers.arxiv_2310_06449
