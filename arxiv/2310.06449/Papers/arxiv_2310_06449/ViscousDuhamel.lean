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

public import Papers.arxiv_2310_06449.NonlinearInviscid

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Viscous Fourier Banach Space, Inhomogeneous Estimates, and Duhamel Operator

Uniform-in-$(\sigma, T)$ Banach contraction in `ViscousFourierPair`, disproof of the unguarded
$(1 + \sigma \|\xi\|)$ boundary mismatch in Lemma 4.1 (`PaperStabGMP.tex:1109-1132`), proofs of
both the sharper bare-$\hat{\psi}_0$ and $(1 + \sigma \|\xi\|)$-weighted forms of Lemma 4.1
(including `\eqref{viscoNL2}` and `\eqref{viscoNLinf}`), and tame Moser $k = 5$ propagation for the
vanishing-viscosity limit (`arXiv:2310.06449v1`, Sections 1.3 and 4).
-/

public section
noncomputable section
namespace Papers.arxiv_2310_06449

open Complex Filter Laplacian Matrix MeasureTheory Metric Real Set
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace NNReal Real Topology

private lemma fin2 (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
private lemma abs_c_le (ξ : Plane) (j : Fin 2) : |ξ j| ≤ ‖ξ‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j
private lemma ppos (ξ : Plane) (k : ℕ) : 0 < (1 + ‖ξ‖) ^ k :=
  pow_pos (by linarith [norm_nonneg ξ]) k
private lemma pwb_le {c T M : ℝ} {k : ℕ} {E : Type*} [NormedAddCommGroup E] {F : Plane → ℝ → E}
    (h : HasPointwiseWeightedBound c T k F M) {t : ℝ} (ht : t ∈ Icc 0 T) (ξ : Plane) :
    (1 + ‖ξ‖) ^ k * ‖F ξ t‖ ≤ M * fbDecayWeight c T ξ t :=
  ((hasPointwiseWeightedBound_iff c T k F M).mp h).2 t ht ξ
private lemma pwb_nn {c T M : ℝ} {k : ℕ} {E : Type*} [NormedAddCommGroup E] {F : Plane → ℝ → E}
    (h : HasPointwiseWeightedBound c T k F M) : 0 ≤ M :=
  ((hasPointwiseWeightedBound_iff c T k F M).mp h).1
private lemma pwb_mk {c T M : ℝ} {k : ℕ} {E : Type*} [NormedAddCommGroup E] {F : Plane → ℝ → E}
    (hM : 0 ≤ M)
    (h : ∀ t ∈ Icc 0 T, ∀ ξ : Plane, (1 + ‖ξ‖) ^ k * ‖F ξ t‖ ≤ M * fbDecayWeight c T ξ t) :
    HasPointwiseWeightedBound c T k F M := (hasPointwiseWeightedBound_iff c T k F M).mpr ⟨hM, h⟩
private lemma norm_gmul (ξ : Plane) (z : ℂ) :
    ‖WithLp.toLp 2 (fun j : Fin 2 ↦ I * (ξ j : ℂ) * z)‖ = ‖ξ‖ * ‖z‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
    sq_abs, plane_norm_sq]; ring

/-! ### Decay rate comparison and Lemma 4.1 source boundary-weight disproof -/

/-- Comparison $c_{\mathrm{nl},\sigma} \le c_{\mathrm{nl}}$ between the viscous and inviscid
nonlinear decay rates. -/
theorem viscousNonlinearDecayRate_le_nonlinearDecayRate {ρm ρbar : ℝ} (hρ₀ : 0 < ρbar)
    (hρ : ρbar < ρm / 2) :
    viscousNonlinearDecayRate ρm ρbar ≤ nonlinearDecayRate ρm ρbar := by
  rw [viscousNonlinearDecayRate_def, viscousDecayRate_def, viscousThetaLower_def,
    nonlinearDecayRate_eq_thetaLowerConst]
  have hle : min (thetaLowerConst ρm ρbar / 2) 1 ≤ thetaLowerConst ρm ρbar / 2 := min_le_left _ _
  have hcθ := thetaLowerConst_pos hρ₀ hρ
  linarith

/-- Disproof of the literal boundary-weight mismatch in Lemma 4.1 (`PaperStabGMP.tex:1109-1132`):
for every $\sigma > 0$ and $\varepsilon_0 > 0$, there exists a continuous, conjugate-symmetric,
integrable Fourier profile $\hat{\psi}_0$ satisfying
$\|(1 + \|\xi\|)^3 \hat{\psi}_0\|_{L^\infty(\mathbb{R}^2)} \le \varepsilon_0$ for which
$(1 + \|\xi\|)^3 (1 + \sigma \|\xi\|) \hat{\psi}_0 \notin L^\infty(\mathbb{R}^2)$. -/
theorem not_viscous_psi0_weight_dominated {σ ε₀ : ℝ} (hσ : 0 < σ) (hε₀ : 0 < ε₀) :
    ∃ ψ0Hat : Plane → ℂ,
      Continuous ψ0Hat ∧ IsConjSymm ψ0Hat ∧ Integrable ψ0Hat volume ∧
      MemLp (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • ψ0Hat ξ) ∞ volume ∧
      lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • ψ0Hat ξ) ≤ ε₀ ∧
      ¬ MemLp (fun ξ : Plane ↦ ((1 + ‖ξ‖) ^ 3 * (1 + σ * ‖ξ‖)) • ψ0Hat ξ) ∞ volume := by
  let ψ0Hat : Plane → ℂ := fun ξ ↦ (((ε₀ / 2) / (1 + ‖ξ‖) ^ 3 : ℝ) : ℂ)
  have hc : Continuous ψ0Hat := Complex.continuous_ofReal.comp
    (continuous_const.div ((continuous_const.add continuous_norm).pow 3) fun ξ ↦ (ppos ξ 3).ne')
  have hcs : IsConjSymm ψ0Hat := by
    rw [isConjSymm_iff]; intro ξ
    simp only [ψ0Hat, RCLike.star_def, Complex.conj_ofReal, norm_neg]
  have hint : Integrable ψ0Hat volume := by
    refine ((integrable_inv_one_add_norm_pow (k := 3) le_rfl).const_mul (ε₀ / 2)).mono'
      hc.aestronglyMeasurable (Eventually.of_forall fun ξ ↦ ?_)
    dsimp [ψ0Hat]
    rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (half_pos hε₀).le (ppos ξ 3).le),
      div_eq_mul_one_div]
  have hw_eq : (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • ψ0Hat ξ) = fun _ ↦ ((ε₀ / 2 : ℝ) : ℂ) := by
    ext ξ; dsimp [ψ0Hat]
    rw [← Complex.ofReal_mul]
    exact congr_arg Complex.ofReal (mul_div_cancel₀ _ (ppos ξ 3).ne')
  have hmem3 : MemLp (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • ψ0Hat ξ) ∞ volume := by
    rw [hw_eq]
    exact memLp_top_of_bound aestronglyMeasurable_const (ε₀ / 2) (Eventually.of_forall fun _ ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (half_pos hε₀).le])
  have hlp3 : lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • ψ0Hat ξ) ≤ ε₀ := by
    rw [hw_eq, lpInfNorm_def, eLpNorm_exponent_top aestronglyMeasurable_const]
    have hle : eLpNormEssSup (fun _ : Plane ↦ ((ε₀ / 2 : ℝ) : ℂ)) volume ≤
        ENNReal.ofReal (ε₀ / 2) :=
      eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun _ ↦ by
        rw [Complex.norm_real, Real.norm_of_nonneg (half_pos hε₀).le])
    have hto := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal (half_pos hε₀).le)
    linarith
  refine ⟨ψ0Hat, hc, hcs, hint, hmem3, hlp3, fun hbad ↦ ?_⟩
  let g : Plane → ℂ := fun ξ ↦ ((1 + ‖ξ‖) ^ 3 * (1 + σ * ‖ξ‖)) • ψ0Hat ξ
  have hg_cont : Continuous g :=
    (((continuous_const.add continuous_norm).pow 3).mul
      (continuous_const.add (continuous_const.mul continuous_norm))).smul hc
  let M : ℝ := lpInfNorm g
  have hM_nn : 0 ≤ M := lpInfNorm_nonneg g
  let R : ℝ := 2 * M / (ε₀ * σ) + 1
  have hR_pos : 0 < R := by dsimp [R]; positivity
  let ξ₀ : Plane := R • e1Plane
  have hξ₀_norm : ‖ξ₀‖ = R := by
    dsimp [ξ₀]; rw [norm_smul, norm_e1Plane, mul_one, Real.norm_of_nonneg hR_pos.le]
  have hpt := norm_le_lpInfNorm_of_continuous hg_cont hbad ξ₀
  have hnorm_g : ‖g ξ₀‖ = (ε₀ / 2) * (1 + σ * R) := by
    change ‖((1 + ‖ξ₀‖) ^ 3 * (1 + σ * ‖ξ₀‖)) • (((ε₀ / 2) / (1 + ‖ξ₀‖) ^ 3 : ℝ) : ℂ)‖ = _
    have hp_pos := ppos ξ₀ 3
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg
        (mul_nonneg hp_pos.le (by positivity)),
      Real.norm_of_nonneg (div_nonneg (half_pos hε₀).le hp_pos.le), hξ₀_norm]
    have hp_ne : (1 + R) ^ 3 ≠ 0 := by positivity
    field_simp [hp_ne]
  rw [hnorm_g] at hpt
  have hprod : (ε₀ / 2) * (1 + σ * R) = M + ε₀ / 2 + ε₀ * σ / 2 := by
    dsimp [R]
    have hne : ε₀ * σ ≠ 0 := (mul_pos hε₀ hσ).ne'
    field_simp [hne]; ring
  linarith [mul_pos hε₀ hσ]

/-! ### `ViscousFourierPair` Banach space and nonexpansive inviscid embedding -/

/-- Complete Banach space of coupled
$(\hat{\psi}_\sigma, (\|\xi\| + \sigma \|\xi\|^2) \hat{\varphi}_\sigma)$ profiles in the $k = 3$
forward-backward weighted norm. -/
abbrev ViscousFourierPair (c T : ℝ) : Type :=
  WeightedFourierSpace c T 3 (WithLp 1 (ℂ × ℂ))

/-- Density Fourier component $\hat{\psi}_\sigma$ of a `ViscousFourierPair`. -/
def viscPairPsi {c T : ℝ} (p : ViscousFourierPair c T) (ξ : Plane) (t : ℝ) : ℂ :=
  (p.toFun ξ t).ofLp.1

/-- Scaled potential Fourier component $(\|\xi\| + \sigma \|\xi\|^2) \hat{\varphi}_\sigma$ of a
`ViscousFourierPair`. -/
def viscPairScaledPhi {c T : ℝ} (p : ViscousFourierPair c T) (ξ : Plane) (t : ℝ) : ℂ :=
  (p.toFun ξ t).ofLp.2

@[simp] theorem viscPairPsi_apply {c T : ℝ} (p : ViscousFourierPair c T) (ξ : Plane) (t : ℝ) :
    viscPairPsi p ξ t = (p.toFun ξ t).ofLp.1 := by rw [viscPairPsi]
@[simp] theorem viscPairScaledPhi_apply {c T : ℝ} (p : ViscousFourierPair c T) (ξ : Plane)
    (t : ℝ) : viscPairScaledPhi p ξ t = (p.toFun ξ t).ofLp.2 := by rw [viscPairScaledPhi]
@[simp] theorem viscPairPsi_zero {c T : ℝ} : viscPairPsi (0 : ViscousFourierPair c T) = 0 := by
  ext; simp
@[simp] theorem viscPairScaledPhi_zero {c T : ℝ} :
    viscPairScaledPhi (0 : ViscousFourierPair c T) = 0 := by ext; simp
@[simp] theorem viscPairPsi_sub {c T : ℝ} (p q : ViscousFourierPair c T) :
    viscPairPsi (p - q) = viscPairPsi p - viscPairPsi q := by ext; simp
@[simp] theorem viscPairScaledPhi_sub {c T : ℝ} (p q : ViscousFourierPair c T) :
    viscPairScaledPhi (p - q) = viscPairScaledPhi p - viscPairScaledPhi q := by ext; simp

/-- Reconstructed potential-gradient Fourier profile $i \xi \hat{\varphi}_\sigma$ from a
`ViscousFourierPair`. -/
def viscPairGradPhi (σ : ℝ) {c T : ℝ} (p : ViscousFourierPair c T) (ξ : Plane) (t : ℝ) :
    ComplexPlane :=
  if ξ = 0 then 0 else WithLp.toLp 2 (fun j : Fin 2 ↦
    I * (ξ j : ℂ) * (((‖ξ‖ + σ * ‖ξ‖ ^ 2 : ℝ) : ℂ)⁻¹ * viscPairScaledPhi p ξ t))

theorem viscPairGradPhi_apply (σ : ℝ) {c T : ℝ} (p : ViscousFourierPair c T) (ξ : Plane)
    (t : ℝ) : viscPairGradPhi σ p ξ t = if ξ = 0 then 0 else WithLp.toLp 2 (fun j : Fin 2 ↦
      I * (ξ j : ℂ) * (((‖ξ‖ + σ * ‖ξ‖ ^ 2 : ℝ) : ℂ)⁻¹ * viscPairScaledPhi p ξ t)) := by
  rw [viscPairGradPhi]

@[simp] theorem viscPairGradPhi_zero (σ : ℝ) {c T : ℝ} :
    viscPairGradPhi σ (0 : ViscousFourierPair c T) = 0 := by
  ext ξ t j; by_cases hξ : ξ = 0 <;> simp [viscPairGradPhi_apply, hξ]

theorem viscPairGradPhi_sub (σ : ℝ) {c T : ℝ} (p q : ViscousFourierPair c T) :
    viscPairGradPhi σ (p - q) = viscPairGradPhi σ p - viscPairGradPhi σ q := by
  ext ξ t j
  by_cases hξ : ξ = 0
  · simp [viscPairGradPhi_apply, hξ]
  · simp only [viscPairGradPhi_apply, hξ, ↓reduceIte, Pi.sub_apply, PiLp.sub_apply,
      viscPairScaledPhi_sub]
    ring

theorem norm_viscPairGradPhi_le {σ c T : ℝ} (hσ : 0 ≤ σ) (p : ViscousFourierPair c T) (ξ : Plane)
    (t : ℝ) : ‖viscPairGradPhi σ p ξ t‖ ≤ ‖viscPairScaledPhi p ξ t‖ := by
  rw [viscPairGradPhi_apply]
  split_ifs with hξ
  · rw [norm_zero]; exact norm_nonneg _
  · rw [norm_gmul, norm_mul, norm_inv, Complex.norm_real]
    have hξpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    have hrpos : 0 < ‖ξ‖ + σ * ‖ξ‖ ^ 2 := add_pos_of_pos_of_nonneg hξpos (by positivity)
    rw [Real.norm_of_nonneg hrpos.le, ← mul_assoc]
    have hle : ‖ξ‖ * (‖ξ‖ + σ * ‖ξ‖ ^ 2)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hrpos]
      linarith [mul_nonneg hσ (sq_nonneg ‖ξ‖)]
    exact mul_le_of_le_one_left (norm_nonneg _) hle

theorem viscPair_pointwise_sum_le {c T : ℝ} (p : ViscousFourierPair c T) {t : ℝ} (ht : t ∈ Icc 0 T)
    (ξ : Plane) :
    (1 + ‖ξ‖) ^ 3 * (‖viscPairPsi p ξ t‖ + ‖viscPairScaledPhi p ξ t‖) ≤
      ‖p‖ * fbDecayWeight c T ξ t := by
  have h := pwb_le p.hasPointwiseWeightedBound_norm ht ξ
  rwa [WithLp.prod_norm_eq_of_L1] at h

theorem continuousOn_viscPairPsi {c T : ℝ} (p : ViscousFourierPair c T) (ξ : Plane) :
    ContinuousOn (viscPairPsi p ξ) (Icc 0 T) :=
  (continuous_fst.comp (WithLp.prod_continuous_ofLp 1 ℂ ℂ)).comp_continuousOn
    (p.continuousOn_time ξ)

theorem continuousOn_viscPairScaledPhi {c T : ℝ} (p : ViscousFourierPair c T) (ξ : Plane) :
    ContinuousOn (viscPairScaledPhi p ξ) (Icc 0 T) :=
  (continuous_snd.comp (WithLp.prod_continuous_ofLp 1 ℂ ℂ)).comp_continuousOn
    (p.continuousOn_time ξ)

theorem continuousOn_viscPairGradPhi (σ : ℝ) {c T : ℝ} (p : ViscousFourierPair c T) (ξ : Plane) :
    ContinuousOn (viscPairGradPhi σ p ξ) (Icc 0 T) := by
  by_cases hξ : ξ = 0
  · exact (continuousOn_const (c := (0 : ComplexPlane))).congr fun t _ ↦ by
      simp only [viscPairGradPhi_apply, hξ, ↓reduceIte]
  · refine (((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℂ)).comp_continuousOn
      (continuousOn_pi.mpr fun j ↦
        (continuousOn_const (c := I * (ξ j : ℂ))).mul
          ((continuousOn_const (c := (((‖ξ‖ + σ * ‖ξ‖ ^ 2 : ℝ) : ℂ)⁻¹))).mul
            (continuousOn_viscPairScaledPhi p ξ))))).congr fun t _ ↦ by
      simp only [viscPairGradPhi_apply, hξ, ↓reduceIte]; rfl

theorem aestronglyMeasurable_viscPairPsi {c T : ℝ} (p : ViscousFourierPair c T) {t : ℝ}
    (ht : t ∈ Icc 0 T) : AEStronglyMeasurable (fun ξ ↦ viscPairPsi p ξ t) volume :=
  (continuous_fst.comp (WithLp.prod_continuous_ofLp 1 ℂ ℂ)).comp_aestronglyMeasurable
    (p.aestronglyMeasurable_freq t ht)

theorem aestronglyMeasurable_viscPairScaledPhi {c T : ℝ} (p : ViscousFourierPair c T) {t : ℝ}
    (ht : t ∈ Icc 0 T) : AEStronglyMeasurable (fun ξ ↦ viscPairScaledPhi p ξ t) volume :=
  (continuous_snd.comp (WithLp.prod_continuous_ofLp 1 ℂ ℂ)).comp_aestronglyMeasurable
    (p.aestronglyMeasurable_freq t ht)

theorem aestronglyMeasurable_viscPairGradPhi (σ : ℝ) {c T : ℝ} (p : ViscousFourierPair c T)
    {t : ℝ} (ht : t ∈ Icc 0 T) : AEStronglyMeasurable (fun ξ ↦ viscPairGradPhi σ p ξ t) volume := by
  have hξm (j : Fin 2) : Measurable (fun ξ : Plane ↦ (ξ j : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable
  have hrm : Measurable (fun ξ : Plane ↦ (((‖ξ‖ + σ * ‖ξ‖ ^ 2 : ℝ) : ℂ))⁻¹) :=
    measurable_inv.comp (Complex.continuous_ofReal.measurable.comp
      (continuous_norm.add (continuous_const.mul (continuous_norm.pow 2))).measurable)
  have hm_sc := aestronglyMeasurable_viscPairScaledPhi p ht
  have hcont_lp : Continuous (fun v : ℂ × ℂ ↦ WithLp.toLp 2 ![v.1, v.2]) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℂ)).comp (continuous_pi fun j ↦ by
      fin_cases j <;> [exact continuous_fst; exact continuous_snd])
  have hm_raw : AEStronglyMeasurable (fun ξ : Plane ↦ WithLp.toLp 2 (fun j : Fin 2 ↦
      I * (ξ j : ℂ) * (((‖ξ‖ + σ * ‖ξ‖ ^ 2 : ℝ) : ℂ)⁻¹ * viscPairScaledPhi p ξ t))) volume :=
    (hcont_lp.comp_aestronglyMeasurable
      ((((measurable_const (a := I)).mul (hξm 0)).aestronglyMeasurable.mul
          (hrm.aestronglyMeasurable.mul hm_sc)).prodMk
        (((measurable_const (a := I)).mul (hξm 1)).aestronglyMeasurable.mul
          (hrm.aestronglyMeasurable.mul hm_sc)))).congr
      (Eventually.of_forall fun ξ ↦ by ext j; fin_cases j <;> simp)
  exact hm_raw.congr (Filter.Eventually.mono (Measure.ae_ne (volume : Measure Plane) 0)
    fun ξ (hξ : ξ ≠ 0) ↦ by simp [viscPairGradPhi_apply, hξ])

/-- Smart constructor assembling a `ViscousFourierPair` on $[0, T]$. -/
def ofViscPairSliceSum {c T M : ℝ} (ψ sφ : Plane → ℝ → ℂ)
    (hψ_c : ∀ ξ, ContinuousOn (ψ ξ) (Icc 0 T)) (hsφ_c : ∀ ξ, ContinuousOn (sφ ξ) (Icc 0 T))
    (hψ_m : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (fun ξ ↦ ψ ξ t) volume)
    (hsφ_m : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (fun ξ ↦ sφ ξ t) volume) (hM : 0 ≤ M)
    (hb : ∀ t ∈ Icc 0 T, ∀ ξ, (1 + ‖ξ‖) ^ 3 * (‖ψ ξ t‖ + ‖sφ ξ t‖) ≤ M * fbDecayWeight c T ξ t) :
    ViscousFourierPair c T :=
  WeightedFourierSpace.ofSlice (fun ξ t ↦ WithLp.toLp 1 (ψ ξ t, sφ ξ t))
    (fun ξ ↦ (WithLp.prod_continuous_toLp 1 ℂ ℂ).comp_continuousOn ((hψ_c ξ).prodMk (hsφ_c ξ)))
    (fun t ht ↦ (WithLp.prod_continuous_toLp 1 ℂ ℂ).comp_aestronglyMeasurable
      ((hψ_m t ht).prodMk (hsφ_m t ht)))
    (pwb_mk hM fun t ht ξ ↦ by simpa [WithLp.prod_norm_eq_of_L1] using hb t ht ξ)

theorem viscPairPsi_ofViscPairSliceSum {c T M : ℝ} {ψ sφ hψ_c hsφ_c hψ_m hsφ_m hM hb}
    (ξ : Plane) {t : ℝ} (ht : t ∈ Icc 0 T) :
    viscPairPsi (ofViscPairSliceSum (c := c) (T := T) (M := M) ψ sφ hψ_c hsφ_c hψ_m hsφ_m hM hb)
      ξ t = ψ ξ t := by simp [ofViscPairSliceSum, ht]

theorem viscPairScaledPhi_ofViscPairSliceSum {c T M : ℝ} {ψ sφ hψ_c hsφ_c hψ_m hsφ_m hM hb}
    (ξ : Plane) {t : ℝ} (ht : t ∈ Icc 0 T) :
    viscPairScaledPhi (ofViscPairSliceSum (c := c) (T := T) (M := M) ψ sφ hψ_c hsφ_c hψ_m hsφ_m
      hM hb) ξ t = sφ ξ t := by simp [ofViscPairSliceSum, ht]

theorem norm_ofViscPairSliceSum_le {c T M : ℝ} {ψ sφ hψ_c hsφ_c hψ_m hsφ_m hM hb} :
    ‖ofViscPairSliceSum (c := c) (T := T) (M := M) ψ sφ hψ_c hsφ_c hψ_m hsφ_m hM hb‖ ≤ M :=
  WeightedFourierSpace.norm_le_of_bound _ (pwb_mk hM fun t ht ξ ↦ by
    simpa [ofViscPairSliceSum, ht, WithLp.prod_norm_eq_of_L1] using hb t ht ξ)

theorem viscPair_ext {c T : ℝ} {p q : ViscousFourierPair c T}
    (hψ : ∀ ξ : Plane, ∀ t ∈ Icc 0 T, viscPairPsi p ξ t = viscPairPsi q ξ t)
    (hφ : ∀ ξ : Plane, ∀ t ∈ Icc 0 T, viscPairScaledPhi p ξ t = viscPairScaledPhi q ξ t) :
    p = q := by
  refine sub_eq_zero.mp (norm_le_zero_iff.mp (WeightedFourierSpace.norm_le_of_bound (p - q)
    (pwb_mk le_rfl fun t ht ξ ↦ ?_)))
  rw [WithLp.prod_norm_eq_of_L1,
    show (WeightedFourierSpace.toFun (p - q) ξ t).fst = viscPairPsi (p - q) ξ t from rfl,
    show (WeightedFourierSpace.toFun (p - q) ξ t).snd = viscPairScaledPhi (p - q) ξ t from rfl]
  simp only [viscPairPsi_sub, viscPairScaledPhi_sub, Pi.sub_apply, hψ ξ t ht, hφ ξ t ht,
    sub_self, norm_zero, add_zero, mul_zero, zero_mul, le_rfl]

/-- Norm-nonexpansive projection from `ViscousFourierPair c T` to `WeightedFourierPair c T`
replacing $(\|\xi\| + \sigma \|\xi\|^2) \hat{\varphi}_\sigma$ by $i \xi \hat{\varphi}_\sigma$. -/
def viscPairToInviscid {c T σ : ℝ} (hσ : 0 ≤ σ) (p : ViscousFourierPair c T) :
    WeightedFourierPair c T :=
  ofPairSliceSum (viscPairPsi p) (viscPairGradPhi σ p)
    (continuousOn_viscPairPsi p) (continuousOn_viscPairGradPhi σ p)
    (fun _ ht ↦ aestronglyMeasurable_viscPairPsi p ht)
    (fun _ ht ↦ aestronglyMeasurable_viscPairGradPhi σ p ht) (norm_nonneg p)
    (fun _ ht ξ ↦ (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (norm_viscPairGradPhi_le hσ p ξ _)) (ppos ξ 3).le).trans
      (viscPair_pointwise_sum_le p ht ξ))

theorem pairPsi_viscPairToInviscid {c T σ : ℝ} (hσ : 0 ≤ σ) (p : ViscousFourierPair c T) :
    pairPsi (viscPairToInviscid hσ p) = viscPairPsi p := by
  ext ξ t; by_cases ht : t ∈ Icc 0 T
  · exact pairPsi_ofPairSliceSum ξ ht
  · rw [pairPsi_apply, viscPairPsi_apply, WeightedFourierSpace.toFun_eq_zero_of_not_mem _ _ ht,
      WeightedFourierSpace.toFun_eq_zero_of_not_mem _ _ ht]; rfl

theorem pairGradPhi_viscPairToInviscid {c T σ : ℝ} (hσ : 0 ≤ σ) (p : ViscousFourierPair c T) :
    pairGradPhi (viscPairToInviscid hσ p) = viscPairGradPhi σ p := by
  ext ξ t j; by_cases ht : t ∈ Icc 0 T
  · exact congr_arg (fun v : ComplexPlane ↦ v j) (pairGradPhi_ofPairSliceSum ξ ht)
  · have hz : viscPairScaledPhi p ξ t = 0 := by
      rw [viscPairScaledPhi_apply, WeightedFourierSpace.toFun_eq_zero_of_not_mem _ _ ht]; rfl
    rw [pairGradPhi_apply, WeightedFourierSpace.toFun_eq_zero_of_not_mem _ _ ht,
      viscPairGradPhi_apply, hz]
    split_ifs <;> simp

theorem norm_viscPairToInviscid_le {c T σ : ℝ} (hσ : 0 ≤ σ) (p : ViscousFourierPair c T) :
    ‖viscPairToInviscid hσ p‖ ≤ ‖p‖ := norm_ofPairSliceSum_le

theorem norm_viscPairToInviscid_sub_le {c T σ : ℝ} (hσ : 0 ≤ σ) (p q : ViscousFourierPair c T) :
    ‖viscPairToInviscid hσ p - viscPairToInviscid hσ q‖ ≤ ‖p - q‖ := by
  have heq : viscPairToInviscid hσ p - viscPairToInviscid hσ q =
      viscPairToInviscid hσ (p - q) :=
    weightedFourierPair_ext
      (fun ξ t _ ↦ by
        simp only [pairPsi_sub, pairPsi_viscPairToInviscid, viscPairPsi_sub, Pi.sub_apply])
      (fun ξ t _ ↦ by
        simp only [pairGradPhi_sub, pairGradPhi_viscPairToInviscid, viscPairGradPhi_sub,
          Pi.sub_apply])
  rw [heq]; exact norm_viscPairToInviscid_le hσ (p - q)

/-! ### Unified viscous inhomogeneous bounds, measurability, linearity, and conjugation -/

/-- Unified pointwise `fbSplitWeight` estimate for `(viscousInhomogPsi, viscousInhomogPhi)`
valid for all Japanese-bracket orders $k \in \mathbb{N}$ and $\sigma \ge 0$. -/
theorem viscous_duhamel_to_inhomog_fbSplit_le {ρm ρbar σ T ε₁ ε₂ ε₁' ε₂' L : ℝ}
    (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2) (hσ : 0 ≤ σ) (_hT : 0 < T)
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hε₁' : 0 ≤ ε₁') (hε₂' : 0 ≤ ε₂') (hL : 0 ≤ L) (k : ℕ)
    {ψ0Hat φTHat : Plane → ℂ} {F1 F2 : Plane → ℝ → ℂ}
    (hF10 : ∀ s : ℝ, F1 0 s = 0)
    (hψ0 : ∀ ξ : Plane, (1 + ‖ξ‖) ^ k * ‖ψ0Hat ξ‖ ≤ ε₁)
    (hφT : ∀ ξ : Plane, (1 + ‖ξ‖) ^ k * ((‖ξ‖ + σ * ‖ξ‖ ^ 2) * ‖φTHat ξ‖) ≤ ε₂)
    {t : ℝ} (ht : t ∈ Icc 0 T) {ξ : Plane}
    (hS1T : ξ ≠ 0 →
      (1 + ‖ξ‖) ^ k * ‖viscousDuhamelS1 ρm ρbar σ F1 F2 ξ T‖ ≤
        L * fbSplitWeight (viscousNonlinearDecayRate ρm ρbar) T ε₁' ε₂' ξ T)
    (hS20 : ξ ≠ 0 →
      (1 + ‖ξ‖) ^ k * ‖viscousDuhamelS2 ρm ρbar σ T F1 F2 ξ 0‖ ≤
        L * fbSplitWeight (viscousNonlinearDecayRate ρm ρbar) T ε₁' ε₂' ξ 0)
    (hS1t : ξ ≠ 0 → (1 + ‖ξ‖) ^ k * ‖viscousDuhamelS1 ρm ρbar σ F1 F2 ξ t‖ ≤
      L * fbSplitWeight (viscousNonlinearDecayRate ρm ρbar) T ε₁' ε₂' ξ t)
    (hS2t : ξ ≠ 0 → (1 + ‖ξ‖) ^ k * ‖viscousDuhamelS2 ρm ρbar σ T F1 F2 ξ t‖ ≤
      L * fbSplitWeight (viscousNonlinearDecayRate ρm ρbar) T ε₁' ε₂' ξ t) :
    (1 + ‖ξ‖) ^ k * (‖viscousInhomogPsi ρm ρbar σ T ψ0Hat φTHat F1 F2 ξ t‖ +
        (‖ξ‖ + σ * ‖ξ‖ ^ 2) * ‖viscousInhomogPhi ρm ρbar σ T ψ0Hat φTHat F1 F2 ξ t‖) ≤
      viscousLinearBoundConst ρm ρbar *
          fbSplitWeight (viscousNonlinearDecayRate ρm ρbar) T ε₁ ε₂ ξ t +
        (2 * (viscousLinearBoundConst ρm ρbar + 1) *
          (saturation ρm ρbar * (viscousThetaUpper ρm ρbar / 2 + ρbar + 1) + 1)) * L *
          fbSplitWeight (viscousNonlinearDecayRate ρm ρbar) T ε₁' ε₂' ξ t := by
  let c := viscousNonlinearDecayRate ρm ρbar
  let K₀ := viscousLinearBoundConst ρm ρbar
  let Q := saturation ρm ρbar * (viscousThetaUpper ρm ρbar / 2 + ρbar + 1)
  let C_S := 2 * (K₀ + 1) * (Q + 1)
  change (1 + ‖ξ‖) ^ k * (‖viscousInhomogPsi ρm ρbar σ T ψ0Hat φTHat F1 F2 ξ t‖ +
      (‖ξ‖ + σ * ‖ξ‖ ^ 2) * ‖viscousInhomogPhi ρm ρbar σ T ψ0Hat φTHat F1 F2 ξ t‖) ≤
    K₀ * fbSplitWeight c T ε₁ ε₂ ξ t + C_S * L * fbSplitWeight c T ε₁' ε₂' ξ t
  have hc : 0 < c := viscousNonlinearDecayRate_pos hρ₀ hρ
  have hK₀ : 1 ≤ K₀ := one_le_viscousLinearBoundConst ρm ρbar
  have hf : 0 < saturation ρm ρbar := by rw [saturation_def]; linarith
  have hU := viscousThetaUpper_pos hρ₀ hρ
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  rcases eq_or_ne ξ 0 with rfl | hξ
  · have hP0 : viscousInhomogPsi ρm ρbar σ T ψ0Hat φTHat F1 F2 0 t = ψ0Hat 0 := by
      rw [viscousInhomogPsi_def]; simp [hF10]
    have hw0 : fbSplitWeight c T ε₁ ε₂ 0 t = ε₁ + ε₂ := by simp [fbSplitWeight_apply]
    have hw0' : 0 ≤ fbSplitWeight c T ε₁' ε₂' 0 t := fbSplitWeight_nonneg hε₁' hε₂' c T 0 t
    simp only [hP0, norm_zero, sq, mul_zero, add_zero, zero_mul, one_pow, one_mul, hw0]
    have h0 := hψ0 0; simp only [norm_zero, add_zero, one_pow, one_mul] at h0
    have h1 : ‖ψ0Hat 0‖ ≤ K₀ * (ε₁ + ε₂) :=
      (h0.trans (le_add_of_nonneg_right hε₂)).trans
        (le_mul_of_one_le_left (add_nonneg hε₁ hε₂) hK₀)
    exact h1.trans (le_add_of_nonneg_right (by dsimp [C_S]; positivity))
  · let r : ℝ := ‖ξ‖ + σ * ‖ξ‖ ^ 2
    have hξpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    have hrpos : 0 < r := add_pos_of_pos_of_nonneg hξpos (by positivity)
    have hrc_cancel (z : ℂ) : r * ‖((r : ℝ) : ℂ)⁻¹ * z‖ = ‖z‖ := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hrpos.le,
        ← mul_assoc, mul_inv_cancel₀ hrpos.ne', one_mul]
    have hP0 (j : Fin 2) : ‖eigenMatrixSigma ρm ρbar σ ξ 0 j‖ ≤ Q * r :=
      norm_eigenMatrixSigma_row0_le hρ₀ hρ hσ ξ j
    have hc_le_dr : c * ‖ξ‖ ≤ viscousDecayRate ρm ρbar * r := by
      have hdr : viscousDecayRate ρm ρbar = 2 * c := by
        dsimp [c]; rw [viscousNonlinearDecayRate_def]; ring
      have hxr : ‖ξ‖ ≤ r := le_add_of_nonneg_right (by positivity)
      rw [hdr]; nlinarith [hc.le, hξpos.le]
    let E1 := Real.exp (-c * ‖ξ‖ * t)
    let E2 := Real.exp (-c * ‖ξ‖ * (T - t))
    have hexp1 : Real.exp (-viscousDecayRate ρm ρbar * r * t) ≤ E1 := by
      dsimp [E1]; exact Real.exp_le_exp.mpr (by nlinarith [ht.1])
    have hexp2 : Real.exp (-viscousDecayRate ρm ρbar * r * (T - t)) ≤ E2 := by
      dsimp [E2]; exact Real.exp_le_exp.mpr (by nlinarith [sub_nonneg.mpr ht.2])
    have hw_exp0 : E1 * fbSplitWeight c T ε₁' ε₂' ξ 0 ≤ 2 * fbSplitWeight c T ε₁' ε₂' ξ t := by
      dsimp [E1]; rw [fbSplitWeight_apply, fbSplitWeight_apply, sub_zero, mul_zero,
        Real.exp_zero, mul_one, mul_add]
      have h1 : Real.exp (-c * ‖ξ‖ * t) * (ε₂' * Real.exp (-c * ‖ξ‖ * T)) ≤
          ε₂' * Real.exp (-c * ‖ξ‖ * (T - t)) := by
        rw [show Real.exp (-c * ‖ξ‖ * t) * (ε₂' * Real.exp (-c * ‖ξ‖ * T)) =
          ε₂' * (Real.exp (-c * ‖ξ‖ * t) * Real.exp (-c * ‖ξ‖ * T)) by ring, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hε₂'
        nlinarith [mul_nonneg hc.le hξpos.le, ht.1, ht.2]
      linarith [mul_nonneg hε₁' (Real.exp_nonneg (-c * ‖ξ‖ * t)),
        mul_nonneg hε₂' (Real.exp_nonneg (-c * ‖ξ‖ * (T - t)))]
    have hw_expT : E2 * fbSplitWeight c T ε₁' ε₂' ξ T ≤ 2 * fbSplitWeight c T ε₁' ε₂' ξ t := by
      dsimp [E2]; rw [fbSplitWeight_apply, fbSplitWeight_apply, sub_self, mul_zero,
        Real.exp_zero, mul_one, mul_add]
      have h1 : Real.exp (-c * ‖ξ‖ * (T - t)) * (ε₁' * Real.exp (-c * ‖ξ‖ * T)) ≤
          ε₁' * Real.exp (-c * ‖ξ‖ * t) := by
        rw [show Real.exp (-c * ‖ξ‖ * (T - t)) * (ε₁' * Real.exp (-c * ‖ξ‖ * T)) =
          ε₁' * (Real.exp (-c * ‖ξ‖ * (T - t)) * Real.exp (-c * ‖ξ‖ * T)) by ring, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hε₁'
        nlinarith [mul_nonneg hc.le hξpos.le, ht.1, ht.2]
      linarith [mul_nonneg hε₁' (Real.exp_nonneg (-c * ‖ξ‖ * t)),
        mul_nonneg hε₂' (Real.exp_nonneg (-c * ‖ξ‖ * (T - t)))]
    have hEψ : (1 + ‖ξ‖) ^ k * ‖viscousEffPsi0 ρm ρbar σ T ψ0Hat F1 F2 ξ‖ ≤
        ε₁ + Q * L * fbSplitWeight c T ε₁' ε₂' ξ 0 := by
      rw [viscousEffPsi0_def]; simp only [hξ, ↓reduceIte]
      have hm := mul_le_mul_of_nonneg_right (hP0 1)
        (norm_nonneg (((r : ℝ) : ℂ)⁻¹ * viscousDuhamelS2 ρm ρbar σ T F1 F2 ξ 0))
      rw [mul_assoc, hrc_cancel] at hm
      have htri : ‖ψ0Hat ξ - eigenMatrixSigma ρm ρbar σ ξ 0 1 *
          (((r : ℝ) : ℂ)⁻¹ * viscousDuhamelS2 ρm ρbar σ T F1 F2 ξ 0)‖ ≤
          ‖ψ0Hat ξ‖ + Q * ‖viscousDuhamelS2 ρm ρbar σ T F1 F2 ξ 0‖ :=
        (norm_sub_le _ _).trans (add_le_add le_rfl (by rwa [norm_mul]))
      calc (1 + ‖ξ‖) ^ k * _
          ≤ (1 + ‖ξ‖) ^ k * (‖ψ0Hat ξ‖ + Q * ‖viscousDuhamelS2 ρm ρbar σ T F1 F2 ξ 0‖) :=
            mul_le_mul_of_nonneg_left htri (ppos ξ k).le
        _ = (1 + ‖ξ‖) ^ k * ‖ψ0Hat ξ‖ + Q *
              ((1 + ‖ξ‖) ^ k * ‖viscousDuhamelS2 ρm ρbar σ T F1 F2 ξ 0‖) := by ring
        _ ≤ ε₁ + Q * (L * fbSplitWeight c T ε₁' ε₂' ξ 0) :=
            add_le_add (hψ0 ξ) (mul_le_mul_of_nonneg_left (hS20 hξ) hQ)
        _ = ε₁ + Q * L * fbSplitWeight c T ε₁' ε₂' ξ 0 := by ring
    have hEφ : (1 + ‖ξ‖) ^ k * (r * ‖viscousEffPhiT ρm ρbar σ T φTHat F1 F2 ξ‖) ≤
        ε₂ + L * fbSplitWeight c T ε₁' ε₂' ξ T := by
      rw [viscousEffPhiT_def]; simp only [hξ, ↓reduceIte]
      have htri : r * ‖φTHat ξ - ((r : ℝ) : ℂ)⁻¹ * viscousDuhamelS1 ρm ρbar σ F1 F2 ξ T‖ ≤
          r * ‖φTHat ξ‖ + ‖viscousDuhamelS1 ρm ρbar σ F1 F2 ξ T‖ :=
        (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hrpos.le).trans_eq
          (by rw [mul_add, hrc_cancel])
      calc (1 + ‖ξ‖) ^ k * _
          ≤ (1 + ‖ξ‖) ^ k * (r * ‖φTHat ξ‖ + ‖viscousDuhamelS1 ρm ρbar σ F1 F2 ξ T‖) :=
            mul_le_mul_of_nonneg_left htri (ppos ξ k).le
        _ = (1 + ‖ξ‖) ^ k * (r * ‖φTHat ξ‖) +
              (1 + ‖ξ‖) ^ k * ‖viscousDuhamelS1 ρm ρbar σ F1 F2 ξ T‖ := by ring
        _ ≤ ε₂ + L * fbSplitWeight c T ε₁' ε₂' ξ T := add_le_add (hφT ξ) (hS1T hξ)
    let Svec := ![((r : ℝ) : ℂ)⁻¹ * viscousDuhamelS1 ρm ρbar σ F1 F2 ξ t,
      ((r : ℝ) : ℂ)⁻¹ * viscousDuhamelS2 ρm ρbar σ T F1 F2 ξ t]
    have hPS : (1 + ‖ξ‖) ^ k * (‖(eigenMatrixSigma ρm ρbar σ ξ *ᵥ Svec) 0‖ +
        r * ‖(eigenMatrixSigma ρm ρbar σ ξ *ᵥ Svec) 1‖) ≤
        2 * (Q + 1) * L * fbSplitWeight c T ε₁' ε₂' ξ t := by
      have hs0 : ‖(eigenMatrixSigma ρm ρbar σ ξ *ᵥ Svec) 0‖ ≤
          Q * (‖viscousDuhamelS1 ρm ρbar σ F1 F2 ξ t‖ +
            ‖viscousDuhamelS2 ρm ρbar σ T F1 F2 ξ t‖) := by
        simp only [Svec, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        have h0 : ‖eigenMatrixSigma ρm ρbar σ ξ 0 0 *
            (((r : ℝ) : ℂ)⁻¹ * viscousDuhamelS1 ρm ρbar σ F1 F2 ξ t)‖ ≤
            Q * ‖viscousDuhamelS1 ρm ρbar σ F1 F2 ξ t‖ := by
          rw [norm_mul]
          exact (mul_le_mul_of_nonneg_right (hP0 0) (norm_nonneg _)).trans_eq
            (by rw [mul_assoc, hrc_cancel])
        have h1 : ‖eigenMatrixSigma ρm ρbar σ ξ 0 1 *
            (((r : ℝ) : ℂ)⁻¹ * viscousDuhamelS2 ρm ρbar σ T F1 F2 ξ t)‖ ≤
            Q * ‖viscousDuhamelS2 ρm ρbar σ T F1 F2 ξ t‖ := by
          rw [norm_mul]
          exact (mul_le_mul_of_nonneg_right (hP0 1) (norm_nonneg _)).trans_eq
            (by rw [mul_assoc, hrc_cancel])
        exact (norm_add_le _ _).trans ((add_le_add h0 h1).trans_eq (by ring))
      have hs1 : r * ‖(eigenMatrixSigma ρm ρbar σ ξ *ᵥ Svec) 1‖ ≤
          ‖viscousDuhamelS1 ρm ρbar σ F1 F2 ξ t‖ +
            ‖viscousDuhamelS2 ρm ρbar σ T F1 F2 ξ t‖ := by
        simp only [Svec, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
          eigenMatrixSigma_apply, one_ne_zero, ↓reduceIte, eigenVec1Sigma_def, eigenVec2Sigma_def,
          Matrix.cons_val_one, one_mul, Matrix.cons_val_zero]
        exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) hrpos.le).trans_eq
          (by rw [mul_add, hrc_cancel, hrc_cancel])
      calc (1 + ‖ξ‖) ^ k * _
          ≤ (1 + ‖ξ‖) ^ k * ((Q + 1) * (‖viscousDuhamelS1 ρm ρbar σ F1 F2 ξ t‖ +
              ‖viscousDuhamelS2 ρm ρbar σ T F1 F2 ξ t‖)) :=
            mul_le_mul_of_nonneg_left (by linarith) (ppos ξ k).le
        _ = (Q + 1) * ((1 + ‖ξ‖) ^ k * ‖viscousDuhamelS1 ρm ρbar σ F1 F2 ξ t‖ +
              (1 + ‖ξ‖) ^ k * ‖viscousDuhamelS2 ρm ρbar σ T F1 F2 ξ t‖) := by ring
        _ ≤ (Q + 1) * (L * fbSplitWeight c T ε₁' ε₂' ξ t +
              L * fbSplitWeight c T ε₁' ε₂' ξ t) :=
            mul_le_mul_of_nonneg_left (add_le_add (hS1t hξ) (hS2t hξ)) (by positivity)
        _ = 2 * (Q + 1) * L * fbSplitWeight c T ε₁' ε₂' ξ t := by ring
    have hLpart : (1 + ‖ξ‖) ^ k * (‖viscousLinearPsi ρm ρbar σ T
          (viscousEffPsi0 ρm ρbar σ T ψ0Hat F1 F2) (viscousEffPhiT ρm ρbar σ T φTHat F1 F2) ξ t‖ +
        r * ‖viscousLinearPhi ρm ρbar σ T
          (viscousEffPsi0 ρm ρbar σ T ψ0Hat F1 F2) (viscousEffPhiT ρm ρbar σ T φTHat F1 F2) ξ t‖) ≤
        K₀ * fbSplitWeight c T ε₁ ε₂ ξ t +
          2 * K₀ * (Q + 1) * L * fbSplitWeight c T ε₁' ε₂' ξ t := by
      have hlin := viscousLinear_pointwise_decay_rate hρ₀ hρ hσ ht
        (viscousEffPsi0 ρm ρbar σ T ψ0Hat F1 F2) (viscousEffPhiT ρm ρbar σ T φTHat F1 F2) ξ
      have hexp_sum := add_le_add
        (mul_le_mul_of_nonneg_right hexp1
          (norm_nonneg (viscousEffPsi0 ρm ρbar σ T ψ0Hat F1 F2 ξ)))
        (mul_le_mul_of_nonneg_right hexp2
          (mul_nonneg hrpos.le (norm_nonneg (viscousEffPhiT ρm ρbar σ T φTHat F1 F2 ξ))))
      have h1k := mul_le_mul_of_nonneg_left
        (hlin.trans (mul_le_mul_of_nonneg_left hexp_sum (zero_le_one.trans hK₀))) (ppos ξ k).le
      have hb1 : (1 + ‖ξ‖) ^ k * (E1 * ‖viscousEffPsi0 ρm ρbar σ T ψ0Hat F1 F2 ξ‖) ≤
          ε₁ * E1 + 2 * Q * L * fbSplitWeight c T ε₁' ε₂' ξ t := by
        rw [show (1 + ‖ξ‖) ^ k * (E1 * ‖viscousEffPsi0 ρm ρbar σ T ψ0Hat F1 F2 ξ‖) =
          E1 * ((1 + ‖ξ‖) ^ k * ‖viscousEffPsi0 ρm ρbar σ T ψ0Hat F1 F2 ξ‖) by ring]
        calc E1 * _ ≤ E1 * (ε₁ + Q * L * fbSplitWeight c T ε₁' ε₂' ξ 0) :=
              mul_le_mul_of_nonneg_left hEψ (Real.exp_nonneg _)
          _ = ε₁ * E1 + Q * L * (E1 * fbSplitWeight c T ε₁' ε₂' ξ 0) := by ring
          _ ≤ ε₁ * E1 + Q * L * (2 * fbSplitWeight c T ε₁' ε₂' ξ t) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left hw_exp0 (mul_nonneg hQ hL))
          _ = ε₁ * E1 + 2 * Q * L * fbSplitWeight c T ε₁' ε₂' ξ t := by ring
      have hb2 : (1 + ‖ξ‖) ^ k * (E2 * (r * ‖viscousEffPhiT ρm ρbar σ T φTHat F1 F2 ξ‖)) ≤
          ε₂ * E2 + 2 * L * fbSplitWeight c T ε₁' ε₂' ξ t := by
        rw [show (1 + ‖ξ‖) ^ k * (E2 * (r * ‖viscousEffPhiT ρm ρbar σ T φTHat F1 F2 ξ‖)) =
          E2 * ((1 + ‖ξ‖) ^ k * (r * ‖viscousEffPhiT ρm ρbar σ T φTHat F1 F2 ξ‖)) by ring]
        calc E2 * _ ≤ E2 * (ε₂ + L * fbSplitWeight c T ε₁' ε₂' ξ T) :=
              mul_le_mul_of_nonneg_left hEφ (Real.exp_nonneg _)
          _ = ε₂ * E2 + L * (E2 * fbSplitWeight c T ε₁' ε₂' ξ T) := by ring
          _ ≤ ε₂ * E2 + L * (2 * fbSplitWeight c T ε₁' ε₂' ξ t) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left hw_expT hL)
          _ = ε₂ * E2 + 2 * L * fbSplitWeight c T ε₁' ε₂' ξ t := by ring
      calc (1 + ‖ξ‖) ^ k * _
          ≤ K₀ * ((1 + ‖ξ‖) ^ k * (E1 * ‖viscousEffPsi0 ρm ρbar σ T ψ0Hat F1 F2 ξ‖) +
              (1 + ‖ξ‖) ^ k * (E2 * (r * ‖viscousEffPhiT ρm ρbar σ T φTHat F1 F2 ξ‖))) :=
            h1k.trans_eq (by ring)
        _ ≤ K₀ * ((ε₁ * E1 + 2 * Q * L * fbSplitWeight c T ε₁' ε₂' ξ t) +
              (ε₂ * E2 + 2 * L * fbSplitWeight c T ε₁' ε₂' ξ t)) :=
            mul_le_mul_of_nonneg_left (add_le_add hb1 hb2) (zero_le_one.trans hK₀)
        _ = K₀ * fbSplitWeight c T ε₁ ε₂ ξ t +
              2 * K₀ * (Q + 1) * L * fbSplitWeight c T ε₁' ε₂' ξ t := by
            rw [fbSplitWeight_apply, fbSplitWeight_apply]; dsimp [E1, E2]; ring
    have hfull : (1 + ‖ξ‖) ^ k * (‖viscousInhomogPsi ρm ρbar σ T ψ0Hat φTHat F1 F2 ξ t‖ +
        r * ‖viscousInhomogPhi ρm ρbar σ T ψ0Hat φTHat F1 F2 ξ t‖) ≤
        (1 + ‖ξ‖) ^ k * (‖viscousLinearPsi ρm ρbar σ T
            (viscousEffPsi0 ρm ρbar σ T ψ0Hat F1 F2)
            (viscousEffPhiT ρm ρbar σ T φTHat F1 F2) ξ t‖ +
          r * ‖viscousLinearPhi ρm ρbar σ T
            (viscousEffPsi0 ρm ρbar σ T ψ0Hat F1 F2)
            (viscousEffPhiT ρm ρbar σ T φTHat F1 F2) ξ t‖) +
        (1 + ‖ξ‖) ^ k * (‖(eigenMatrixSigma ρm ρbar σ ξ *ᵥ Svec) 0‖ +
          r * ‖(eigenMatrixSigma ρm ρbar σ ξ *ᵥ Svec) 1‖) := by
      rw [viscousInhomogPsi_def, viscousInhomogPhi_def]
      simp only [hξ, ↓reduceIte]
      have h1 := norm_add_le (viscousLinearPsi ρm ρbar σ T
        (viscousEffPsi0 ρm ρbar σ T ψ0Hat F1 F2)
        (viscousEffPhiT ρm ρbar σ T φTHat F1 F2) ξ t) ((eigenMatrixSigma ρm ρbar σ ξ *ᵥ Svec) 0)
      have h2 := mul_le_mul_of_nonneg_left (norm_add_le
        (viscousLinearPhi ρm ρbar σ T (viscousEffPsi0 ρm ρbar σ T ψ0Hat F1 F2)
          (viscousEffPhiT ρm ρbar σ T φTHat F1 F2) ξ t) ((eigenMatrixSigma ρm ρbar σ ξ *ᵥ Svec) 1))
        hrpos.le
      exact (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (ppos ξ k).le).trans_eq (by ring)
    exact hfull.trans ((add_le_add hLpart hPS).trans_eq (by dsimp [C_S]; ring))

/-- Conjugate symmetry of `(viscousInhomogPsi, viscousInhomogPhi)` on $[0, T]$ proved directly
from ODE+BVP uniqueness in `viscousInhomog_solves_ode_and_bvp`. -/
theorem star_viscousInhomog_of_cont {ρm ρbar σ T : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2)
    (hσ : 0 ≤ σ) (hT : 0 < T) {ψ0Hat φTHat : Plane → ℂ} {F1 F2 : Plane → ℝ → ℂ}
    (hψ0 : ∀ ξ, star (ψ0Hat ξ) = ψ0Hat (-ξ)) (hφT : ∀ ξ, star (φTHat ξ) = φTHat (-ξ))
    (hF1c : ∀ ξ, ContinuousOn (F1 ξ) (Icc 0 T)) (hF2c : ∀ ξ, ContinuousOn (F2 ξ) (Icc 0 T))
    (hF1s : ∀ ξ, ∀ t ∈ Icc 0 T, star (F1 ξ t) = F1 (-ξ) t)
    (hF2s : ∀ ξ, ∀ t ∈ Icc 0 T, star (F2 ξ t) = F2 (-ξ) t) (ξ : Plane) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    star (viscousInhomogPsi ρm ρbar σ T ψ0Hat φTHat F1 F2 ξ t) =
        viscousInhomogPsi ρm ρbar σ T ψ0Hat φTHat F1 F2 (-ξ) t ∧
      star (viscousInhomogPhi ρm ρbar σ T ψ0Hat φTHat F1 F2 ξ t) =
        viscousInhomogPhi ρm ρbar σ T ψ0Hat φTHat F1 F2 (-ξ) t := by
  let Ψ := viscousInhomogPsi ρm ρbar σ T ψ0Hat φTHat F1 F2
  let Φ := viscousInhomogPhi ρm ρbar σ T ψ0Hat φTHat F1 F2
  have hbvp_pos := viscousInhomog_solves_ode_and_bvp hρ₀ hρ hσ hT ψ0Hat φTHat (hF1c ξ) (hF2c ξ)
  have hbvp_neg := viscousInhomog_solves_ode_and_bvp hρ₀ hρ hσ hT ψ0Hat φTHat (hF1c (-ξ))
    (hF2c (-ξ))
  let y : ℝ → Fin 2 → ℂ := fun s ↦ ![star (Ψ ξ s), star (Φ ξ s)]
  have hy_cont : ContinuousOn y (Icc 0 T) := by
    rw [continuousOn_pi]; intro i; rcases fin2 i with rfl | rfl
    · exact continuous_star.comp_continuousOn
        (((continuous_apply 0).comp_continuousOn hbvp_pos.1).congr fun _ _ ↦ rfl)
    · exact continuous_star.comp_continuousOn
        (((continuous_apply 1).comp_continuousOn hbvp_pos.1).congr fun _ _ ↦ rfl)
  have hy0 : y 0 0 = ψ0Hat (-ξ) := by
    change star (Ψ ξ 0) = _; dsimp only [Ψ]; rw [hbvp_pos.2.2.1, hψ0 ξ]
  have hyT : y T 1 = φTHat (-ξ) := by
    change star (Φ ξ T) = _; dsimp only [Φ]; rw [hbvp_pos.2.2.2.1, hφT ξ]
  have hy_ode : ∀ s ∈ Ioo 0 T,
      HasDerivAt y (linearSymbolSigma ρm ρbar σ (-ξ) *ᵥ y s + ![F1 (-ξ) s, F2 (-ξ) s]) s := by
    intro s hs
    have hs_cc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le⟩
    have hd := hasDerivAt_pi.mp (hbvp_pos.2.1 s hs)
    let conjCLM : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
    rw [hasDerivAt_pi]; intro i
    have hci := conjCLM.hasFDerivAt.comp_hasDerivAt s (hd i)
    have hfun : (conjCLM ∘ fun u ↦ ![Ψ ξ u, Φ ξ u] i) = fun u ↦ y u i := by
      ext u; rcases fin2 i with rfl | rfl <;> simp [y, conjCLM, RCLike.star_def]
    rw [hfun] at hci
    refine hci.congr_deriv ?_
    have hconj_apply (z : ℂ) : conjCLM z = (starRingEnd ℂ) z := rfl
    rw [hconj_apply]
    have hn0 : ((-ξ) 0 : ℂ) = -(ξ 0 : ℂ) := by simp
    have hF1_conj : (starRingEnd ℂ) (F1 ξ s) = F1 (-ξ) s :=
      (congr_fun RCLike.star_def (F1 ξ s)).symm.trans (hF1s ξ s hs_cc)
    have hF2_conj : (starRingEnd ℂ) (F2 ξ s) = F2 (-ξ) s :=
      (congr_fun RCLike.star_def (F2 ξ s)).symm.trans (hF2s ξ s hs_cc)
    rcases fin2 i with rfl | rfl
    · simp only [Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, linearSymbolSigma_apply, reduceIte,
        one_ne_zero, y, RCLike.star_def, map_add, map_mul, map_sub, map_neg, Complex.conj_I,
        Complex.conj_ofReal, norm_neg, hn0, hF1_conj]
      dsimp only [Ψ, Φ]; ring
    · simp only [Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, linearSymbolSigma_apply, reduceIte,
        one_ne_zero, y, RCLike.star_def, map_add, map_mul, map_neg, Complex.conj_I,
        Complex.conj_ofReal, norm_neg, hn0, hF2_conj]
      dsimp only [Ψ, Φ]; ring
  have heq := hbvp_neg.2.2.2.2 y hy_cont hy_ode hy0 hyT t ht
  exact ⟨congr_fun heq 0, congr_fun heq 1⟩

/-- Difference linearity of `(viscousInhomogPsi, viscousInhomogPhi)` with shared boundary data on
$[0, T]$ from ODE+BVP uniqueness. -/
theorem viscousInhomog_sub_eq {ρm ρbar σ T : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2)
    (hσ : 0 ≤ σ) (hT : 0 < T) (ψ0Hat φTHat : Plane → ℂ) {F1 G1 F2 G2 : Plane → ℝ → ℂ} {ξ : Plane}
    (hF1 : ContinuousOn (F1 ξ) (Icc 0 T)) (hG1 : ContinuousOn (G1 ξ) (Icc 0 T))
    (hF2 : ContinuousOn (F2 ξ) (Icc 0 T)) (hG2 : ContinuousOn (G2 ξ) (Icc 0 T)) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    viscousInhomogPsi ρm ρbar σ T ψ0Hat φTHat F1 F2 ξ t -
        viscousInhomogPsi ρm ρbar σ T ψ0Hat φTHat G1 G2 ξ t =
      viscousInhomogPsi ρm ρbar σ T 0 0 (F1 - G1) (F2 - G2) ξ t ∧
    viscousInhomogPhi ρm ρbar σ T ψ0Hat φTHat F1 F2 ξ t -
        viscousInhomogPhi ρm ρbar σ T ψ0Hat φTHat G1 G2 ξ t =
      viscousInhomogPhi ρm ρbar σ T 0 0 (F1 - G1) (F2 - G2) ξ t := by
  have hbF := viscousInhomog_solves_ode_and_bvp hρ₀ hρ hσ hT ψ0Hat φTHat hF1 hF2
  have hbG := viscousInhomog_solves_ode_and_bvp hρ₀ hρ hσ hT ψ0Hat φTHat hG1 hG2
  have hbD := viscousInhomog_solves_ode_and_bvp (F1 := F1 - G1) (F2 := F2 - G2)
    hρ₀ hρ hσ hT (0 : Plane → ℂ) 0 (hF1.sub hG1) (hF2.sub hG2)
  let y : ℝ → Fin 2 → ℂ := fun s ↦
    ![viscousInhomogPsi ρm ρbar σ T ψ0Hat φTHat F1 F2 ξ s,
      viscousInhomogPhi ρm ρbar σ T ψ0Hat φTHat F1 F2 ξ s] -
    ![viscousInhomogPsi ρm ρbar σ T ψ0Hat φTHat G1 G2 ξ s,
      viscousInhomogPhi ρm ρbar σ T ψ0Hat φTHat G1 G2 ξ s]
  have hy_ode : ∀ s ∈ Ioo 0 T, HasDerivAt y
      (linearSymbolSigma ρm ρbar σ ξ *ᵥ y s + ![(F1 - G1) ξ s, (F2 - G2) ξ s]) s := fun s hs ↦ by
    refine ((hbF.2.1 s hs).sub (hbG.2.1 s hs)).congr_deriv ?_
    ext i; rcases fin2 i with rfl | rfl <;>
      simp only [y, Pi.sub_apply, Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
  have heq := hbD.2.2.2.2 y (hbF.1.sub hbG.1) hy_ode
    (by simp [y, hbF.2.2.1, hbG.2.2.1]) (by simp [y, hbF.2.2.2.1, hbG.2.2.2.1]) t ht
  exact ⟨congr_fun heq 0, congr_fun heq 1⟩

theorem aestronglyMeasurable_viscousInhomog {ρm ρbar σ T : ℝ} (hρ₀ : 0 < ρbar)
    (hρ : ρbar < ρm / 2) (_hσ : 0 ≤ σ) (hT : 0 < T) {ψ0Hat φTHat : Plane → ℂ}
    (hψ0_m : AEStronglyMeasurable ψ0Hat volume) (hφT_m : AEStronglyMeasurable φTHat volume)
    {F1 F2 : Plane → ℝ → ℂ} (hF1c : ∀ ξ, ContinuousOn (F1 ξ) (Icc 0 T))
    (hF2c : ∀ ξ, ContinuousOn (F2 ξ) (Icc 0 T))
    (hF1m : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (fun ξ ↦ F1 ξ t) volume)
    (hF2m : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (fun ξ ↦ F2 ξ t) volume) :
    ∀ t ∈ Icc 0 T,
      AEStronglyMeasurable (fun ξ ↦ viscousInhomogPsi ρm ρbar σ T ψ0Hat φTHat F1 F2 ξ t) volume ∧
      AEStronglyMeasurable (fun ξ ↦ viscousInhomogPhi ρm ρbar σ T ψ0Hat φTHat F1 F2 ξ t) volume ∧
      AEStronglyMeasurable (fun ξ ↦ ((‖ξ‖ + σ * ‖ξ‖ ^ 2 : ℝ) : ℂ) *
        viscousInhomogPhi ρm ρbar σ T ψ0Hat φTHat F1 F2 ξ t) volume := by
  have hθm : Measurable (thetaSigma ρm ρbar σ) :=
    (continuous_thetaSigma hρ₀.le hρ.le σ).measurable
  have hlam1m : Measurable (lambda1Sigma ρm ρbar σ) :=
    (continuous_lambda1Sigma hρ₀.le hρ.le σ).measurable
  have hlam2m : Measurable (lambda2Sigma ρm ρbar σ) :=
    (continuous_lambda2Sigma hρ₀.le hρ.le σ).measurable
  have hξ0m : Measurable (fun ξ : Plane ↦ (ξ 0 : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable
  have hsm : Measurable (fun ξ : Plane ↦ ((σ * ‖ξ‖ ^ 2 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      (continuous_const.mul (continuous_norm.pow 2)).measurable
  have hrm : Measurable (fun ξ : Plane ↦ ((‖ξ‖ + σ * ‖ξ‖ ^ 2 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      (continuous_norm.add (continuous_const.mul (continuous_norm.pow 2))).measurable
  have hPm (i j : Fin 2) : Measurable (fun ξ : Plane ↦ eigenMatrixSigma ρm ρbar σ ξ i j) := by
    rcases fin2 i with rfl | rfl <;> rcases fin2 j with rfl | rfl <;>
      simp only [eigenMatrixSigma_apply, Fin.isValue, reduceIte, one_ne_zero, eigenVec1Sigma_def,
        eigenVec2Sigma_def, Matrix.cons_val_zero, Matrix.cons_val_one]
    · exact (measurable_const (a := (saturation ρm ρbar : ℂ))).mul
        (((hθm.div_const 2).add ((measurable_const (a := I * (ρbar : ℂ))).mul hξ0m)).add hsm)
    · exact (measurable_const (a := (saturation ρm ρbar : ℂ))).mul
        ((((hθm.neg).div_const 2).add ((measurable_const (a := I * (ρbar : ℂ))).mul hξ0m)).add hsm)
    · exact measurable_const
    · exact measurable_const
  have hPinv_m (i j : Fin 2) :
      Measurable (fun ξ : Plane ↦ eigenMatrixInvSigma ρm ρbar σ ξ i j) := by
    rcases fin2 i with rfl | rfl <;> rcases fin2 j with rfl | rfl <;>
      simp only [eigenMatrixInvSigma_apply, Fin.isValue, reduceIte, one_ne_zero]
    · exact (measurable_const (a := (1 : ℂ))).div
        ((measurable_const (a := (saturation ρm ρbar : ℂ))).mul hθm)
    · exact (((hθm.div_const 2).sub ((measurable_const (a := I * (ρbar : ℂ))).mul hξ0m)).sub
        hsm).div hθm
    · exact (measurable_const (a := (-1 : ℂ))).div
        ((measurable_const (a := (saturation ρm ρbar : ℂ))).mul hθm)
    · exact (((hθm.div_const 2).add ((measurable_const (a := I * (ρbar : ℂ))).mul hξ0m)).add
        hsm).div hθm
  have hdenm : Measurable (viscousDenom ρm ρbar σ T) := by
    have : viscousDenom ρm ρbar σ T = fun ξ ↦ (saturation ρm ρbar : ℂ) *
        (thetaSigma ρm ρbar σ ξ / 2 * (1 + cexp (-thetaSigma ρm ρbar σ ξ * (T : ℂ))) +
          (((σ * ‖ξ‖ ^ 2 : ℝ) : ℂ) + I * (ρbar : ℂ) * (ξ 0 : ℂ)) *
            (1 - cexp (-thetaSigma ρm ρbar σ ξ * (T : ℂ)))) := funext (viscousDenom_def ρm ρbar σ T)
    rw [this]
    have hexp : Measurable (fun ξ : Plane ↦ cexp (-thetaSigma ρm ρbar σ ξ * (T : ℂ))) :=
      Complex.continuous_exp.measurable.comp (hθm.neg.mul (measurable_const (a := (T : ℂ))))
    exact (measurable_const (a := (saturation ρm ρbar : ℂ))).mul
      (((hθm.div_const 2).mul ((measurable_const (a := (1 : ℂ))).add hexp)).add
        ((hsm.add ((measurable_const (a := I * (ρbar : ℂ))).mul hξ0m)).mul
          ((measurable_const (a := (1 : ℂ))).sub hexp)))
  have hF1u := aestronglyMeasurable_uncurry_of_continuousOn hF1c hF1m
  have hF2u := aestronglyMeasurable_uncurry_of_continuousOn hF2c hF2m
  have hGu (j : Fin 2) : AEStronglyMeasurable
      (Function.uncurry fun ξ s ↦ (eigenMatrixInvSigma ρm ρbar σ ξ *ᵥ ![F1 ξ s, F2 ξ s]) j)
      (volume.prod (volume.restrict (Icc 0 T))) := by
    simp only [Function.uncurry_def, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ((hPinv_m j 0).aestronglyMeasurable.comp_fst.mul hF1u).add
      ((hPinv_m j 1).aestronglyMeasurable.comp_fst.mul hF2u)
  have hS1m (t : ℝ) (ht : t ∈ Icc 0 T) :
      AEStronglyMeasurable (fun ξ ↦ viscousDuhamelS1 ρm ρbar σ F1 F2 ξ t) volume :=
    (aestronglyMeasurable_forwardDuhamel hlam1m.aestronglyMeasurable hrm.aestronglyMeasurable
      (hGu 0) ht).congr (Eventually.of_forall fun ξ ↦
        (viscousDuhamelS1_def ρm ρbar σ F1 F2 ξ t).symm)
  have hS2m (t : ℝ) (ht : t ∈ Icc 0 T) :
      AEStronglyMeasurable (fun ξ ↦ viscousDuhamelS2 ρm ρbar σ T F1 F2 ξ t) volume :=
    ((aestronglyMeasurable_backwardDuhamel hlam2m.aestronglyMeasurable hrm.aestronglyMeasurable
      (hGu 1) ht).neg).congr
      (Eventually.of_forall fun ξ ↦ (viscousDuhamelS2_def ρm ρbar σ T F1 F2 ξ t).symm)
  have hEψ_m : AEStronglyMeasurable (viscousEffPsi0 ρm ρbar σ T ψ0Hat F1 F2) volume :=
    (hψ0_m.sub ((hPm 0 1).aestronglyMeasurable.mul
      (hrm.inv.aestronglyMeasurable.mul (hS2m 0 ⟨le_rfl, hT.le⟩)))).congr
      (Filter.Eventually.mono (Measure.ae_ne (volume : Measure Plane) 0) fun ξ (hξ : ξ ≠ 0) ↦ by
        rw [viscousEffPsi0_def]; simp only [hξ, ↓reduceIte, Pi.sub_apply, Pi.mul_apply]; rfl)
  have hEφ_m : AEStronglyMeasurable (viscousEffPhiT ρm ρbar σ T φTHat F1 F2) volume :=
    (hφT_m.sub (hrm.inv.aestronglyMeasurable.mul (hS1m T ⟨hT.le, le_rfl⟩))).congr
      (Filter.Eventually.mono (Measure.ae_ne (volume : Measure Plane) 0) fun ξ (hξ : ξ ≠ 0) ↦ by
        rw [viscousEffPhiT_def]; simp only [hξ, ↓reduceIte, Pi.sub_apply, Pi.mul_apply]; rfl)
  have hU0_m : AEStronglyMeasurable (viscousModeU0 ρm ρbar σ T
      (viscousEffPsi0 ρm ρbar σ T ψ0Hat F1 F2)
      (viscousEffPhiT ρm ρbar σ T φTHat F1 F2)) volume := by
    have hq : Measurable (fun ξ : Plane ↦ cexp (-lambda2Sigma ρm ρbar σ ξ * (T : ℂ)) *
        (saturation ρm ρbar : ℂ) *
        (thetaSigma ρm ρbar σ ξ / 2 - I * (ρbar : ℂ) * (ξ 0 : ℂ) - ((σ * ‖ξ‖ ^ 2 : ℝ) : ℂ))) :=
      ((Complex.continuous_exp.measurable.comp
        (hlam2m.neg.mul (measurable_const (a := (T : ℂ))))).mul
        (measurable_const (a := (saturation ρm ρbar : ℂ)))).mul
        (((hθm.div_const 2).sub ((measurable_const (a := I * (ρbar : ℂ))).mul hξ0m)).sub hsm)
    exact ((hEψ_m.add (hq.aestronglyMeasurable.mul hEφ_m)).mul
      hdenm.inv.aestronglyMeasurable).congr (Eventually.of_forall fun ξ ↦ by
        simp only [Pi.add_apply, Pi.mul_apply, Pi.inv_apply, viscousModeU0_def, div_eq_mul_inv])
  have hVT_m : AEStronglyMeasurable (viscousModeVT ρm ρbar σ T
      (viscousEffPsi0 ρm ρbar σ T ψ0Hat F1 F2)
      (viscousEffPhiT ρm ρbar σ T φTHat F1 F2)) volume := by
    have hq1 : Measurable (fun ξ : Plane ↦ -cexp (lambda1Sigma ρm ρbar σ ξ * (T : ℂ))) :=
      (Complex.continuous_exp.measurable.comp
        (hlam1m.mul (measurable_const (a := (T : ℂ))))).neg
    have hq2 : Measurable (fun ξ : Plane ↦ (saturation ρm ρbar : ℂ) *
        (thetaSigma ρm ρbar σ ξ / 2 + I * (ρbar : ℂ) * (ξ 0 : ℂ) + ((σ * ‖ξ‖ ^ 2 : ℝ) : ℂ))) :=
      (measurable_const (a := (saturation ρm ρbar : ℂ))).mul
        (((hθm.div_const 2).add ((measurable_const (a := I * (ρbar : ℂ))).mul hξ0m)).add hsm)
    exact (((hq1.aestronglyMeasurable.mul hEψ_m).add
      (hq2.aestronglyMeasurable.mul hEφ_m)).mul hdenm.inv.aestronglyMeasurable).congr
      (Eventually.of_forall fun ξ ↦ by
        simp only [Pi.add_apply, Pi.mul_apply, Pi.inv_apply, viscousModeVT_def, div_eq_mul_inv])
  intro t ht
  have he1 : Measurable (fun ξ : Plane ↦ cexp (lambda1Sigma ρm ρbar σ ξ * (t : ℂ))) :=
    Complex.continuous_exp.measurable.comp (hlam1m.mul (measurable_const (a := (t : ℂ))))
  have he2 : Measurable (fun ξ : Plane ↦ cexp (-lambda2Sigma ρm ρbar σ ξ * ((T - t : ℝ) : ℂ))) :=
    Complex.continuous_exp.measurable.comp
      (hlam2m.neg.mul (measurable_const (a := ((T - t : ℝ) : ℂ))))
  have hLpsi_m : AEStronglyMeasurable (fun ξ ↦ viscousLinearPsi ρm ρbar σ T
      (viscousEffPsi0 ρm ρbar σ T ψ0Hat F1 F2)
      (viscousEffPhiT ρm ρbar σ T φTHat F1 F2) ξ t) volume :=
    ((((hPm 0 0).mul he1).aestronglyMeasurable.mul hU0_m).add
      (((hPm 0 1).mul he2).aestronglyMeasurable.mul hVT_m)).congr
      (Filter.Eventually.mono (Measure.ae_ne (volume : Measure Plane) 0) fun ξ (hξ : ξ ≠ 0) ↦ by
        dsimp only [Pi.add_apply, Pi.mul_apply]
        rw [viscousLinearPsi_def]; simp only [hξ, ↓reduceIte, mulVec, dotProduct, Fin.sum_univ_two,
          Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]; ring)
  have hLphi_m : AEStronglyMeasurable (fun ξ ↦ viscousLinearPhi ρm ρbar σ T
      (viscousEffPsi0 ρm ρbar σ T ψ0Hat F1 F2)
      (viscousEffPhiT ρm ρbar σ T φTHat F1 F2) ξ t) volume :=
    ((((hPm 1 0).mul he1).aestronglyMeasurable.mul hU0_m).add
      (((hPm 1 1).mul he2).aestronglyMeasurable.mul hVT_m)).congr
      (Filter.Eventually.mono (Measure.ae_ne (volume : Measure Plane) 0) fun ξ (hξ : ξ ≠ 0) ↦ by
        dsimp only [Pi.add_apply, Pi.mul_apply]
        rw [viscousLinearPhi_def]; simp only [hξ, ↓reduceIte, mulVec, dotProduct, Fin.sum_univ_two,
          Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]; ring)
  have hΨ_m : AEStronglyMeasurable (fun ξ ↦
      viscousInhomogPsi ρm ρbar σ T ψ0Hat φTHat F1 F2 ξ t) volume :=
    (hLpsi_m.add ((((hPm 0 0).mul hrm.inv).aestronglyMeasurable.mul (hS1m t ht)).add
      (((hPm 0 1).mul hrm.inv).aestronglyMeasurable.mul (hS2m t ht)))).congr
      (Filter.Eventually.mono (Measure.ae_ne (volume : Measure Plane) 0) fun ξ (hξ : ξ ≠ 0) ↦ by
        dsimp only [Pi.add_apply, Pi.mul_apply, Pi.inv_apply]
        rw [viscousInhomogPsi_def]; simp only [hξ, ↓reduceIte, mulVec, dotProduct, Fin.sum_univ_two,
          Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]; ring)
  have hΦ_m : AEStronglyMeasurable (fun ξ ↦
      viscousInhomogPhi ρm ρbar σ T ψ0Hat φTHat F1 F2 ξ t) volume :=
    (hLphi_m.add ((((hPm 1 0).mul hrm.inv).aestronglyMeasurable.mul (hS1m t ht)).add
      (((hPm 1 1).mul hrm.inv).aestronglyMeasurable.mul (hS2m t ht)))).congr
      (Filter.Eventually.mono (Measure.ae_ne (volume : Measure Plane) 0) fun ξ (hξ : ξ ≠ 0) ↦ by
        dsimp only [Pi.add_apply, Pi.mul_apply, Pi.inv_apply]
        rw [viscousInhomogPhi_def]; simp only [hξ, ↓reduceIte, mulVec, dotProduct, Fin.sum_univ_two,
          Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]; ring)
  exact ⟨hΨ_m, hΦ_m, hrm.aestronglyMeasurable.mul hΦ_m⟩

/-! ### Viscous contraction map, split-weight propagation, and $k = 5$ Moser bound -/

theorem isClosed_viscSplitBall {c T R K_sp ε₁ ε₂ : ℝ} (hc : 0 < c) :
    IsClosed {p : ViscousFourierPair c T | ‖p‖ ≤ R ∧
      ∀ t ∈ Icc 0 T, ∀ ξ : Plane,
        (1 + ‖ξ‖) ^ 3 * (‖viscPairPsi p ξ t‖ + ‖viscPairScaledPhi p ξ t‖) ≤
          K_sp * fbSplitWeight c T ε₁ ε₂ ξ t} := by
  change IsClosed ({p : ViscousFourierPair c T | ‖p‖ ≤ R} ∩
    {p : ViscousFourierPair c T | ∀ t ∈ Icc 0 T, ∀ ξ : Plane,
      (1 + ‖ξ‖) ^ 3 * (‖viscPairPsi p ξ t‖ + ‖viscPairScaledPhi p ξ t‖) ≤
        K_sp * fbSplitWeight c T ε₁ ε₂ ξ t})
  refine IsClosed.inter
    (isClosed_le (continuous_norm (E := ViscousFourierPair c T)) continuous_const) ?_
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun t ↦ isClosed_iInter fun ht ↦ isClosed_iInter fun ξ ↦
    isClosed_le ?_ continuous_const
  have hlip {E : Type} [NormedAddCommGroup E] (f : ViscousFourierPair c T → E)
      (hf : ∀ p q, ‖f p - f q‖ ≤ 2 * ‖p - q‖) : Continuous f := by
    rw [Metric.continuous_iff]; intro p ε hε
    refine ⟨ε / 2, half_pos hε, fun q hq ↦ ?_⟩
    rw [dist_eq_norm] at hq ⊢; exact (hf q p).trans_lt (by linarith)
  have hw := fbDecayWeight_le_two hc.le ξ ht
  have hp1 : 1 ≤ (1 + ‖ξ‖) ^ 3 := one_le_pow₀ (by linarith [norm_nonneg ξ])
  have he1 : Continuous (fun p : ViscousFourierPair c T ↦ viscPairPsi p ξ t) :=
    hlip _ fun p q ↦ by
      have hsub := viscPair_pointwise_sum_le (p - q) ht ξ
      calc ‖viscPairPsi p ξ t - viscPairPsi q ξ t‖
          = ‖viscPairPsi (p - q) ξ t‖ := by rw [viscPairPsi_sub]; rfl
        _ ≤ ‖viscPairPsi (p - q) ξ t‖ + ‖viscPairScaledPhi (p - q) ξ t‖ :=
            le_add_of_nonneg_right (norm_nonneg _)
        _ ≤ (1 + ‖ξ‖) ^ 3 * _ := le_mul_of_one_le_left (by positivity) hp1
        _ ≤ ‖p - q‖ * fbDecayWeight c T ξ t := hsub
        _ ≤ ‖p - q‖ * 2 := mul_le_mul_of_nonneg_left hw (norm_nonneg _)
        _ = 2 * ‖p - q‖ := mul_comm _ _
  have he2 : Continuous (fun p : ViscousFourierPair c T ↦ viscPairScaledPhi p ξ t) :=
    hlip _ fun p q ↦ by
      have hsub := viscPair_pointwise_sum_le (p - q) ht ξ
      calc ‖viscPairScaledPhi p ξ t - viscPairScaledPhi q ξ t‖
          = ‖viscPairScaledPhi (p - q) ξ t‖ := by rw [viscPairScaledPhi_sub]; rfl
        _ ≤ ‖viscPairPsi (p - q) ξ t‖ + ‖viscPairScaledPhi (p - q) ξ t‖ :=
            le_add_of_nonneg_left (norm_nonneg _)
        _ ≤ (1 + ‖ξ‖) ^ 3 * _ := le_mul_of_one_le_left (by positivity) hp1
        _ ≤ ‖p - q‖ * fbDecayWeight c T ξ t := hsub
        _ ≤ ‖p - q‖ * 2 := mul_le_mul_of_nonneg_left hw (norm_nonneg _)
        _ = 2 * ‖p - q‖ := mul_comm _ _
  exact continuous_const.mul (he1.norm.add he2.norm)

theorem viscousDuhamelMap_aux (ρm ρbar cPsiSq σ T : ℝ) (hρ₀ : 0 < ρbar)
    (hρ : ρbar < ρm / 2) (hσ : 0 ≤ σ) (hT : 0 < T) (ψ0Hat φTHat : Plane → ℂ)
    (hψ0_m : AEStronglyMeasurable ψ0Hat volume) (hφT_m : AEStronglyMeasurable φTHat volume)
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hψ0_b : ∀ ξ, (1 + ‖ξ‖) ^ 3 * ‖ψ0Hat ξ‖ ≤ M₀)
    (hφT_b : ∀ ξ, (1 + ‖ξ‖) ^ 3 * ((‖ξ‖ + σ * ‖ξ‖ ^ 2) * ‖φTHat ξ‖) ≤ M₀)
    (p : ViscousFourierPair (viscousNonlinearDecayRate ρm ρbar) T) :
    let c := viscousNonlinearDecayRate ρm ρbar
    let F1 := nl1Hat ρm ρbar (viscPairPsi p) (viscPairGradPhi σ p)
    let F2 := nl2HatGen ρm ρbar cPsiSq (viscPairPsi p) (viscPairGradPhi σ p)
    let Ψ := viscousInhomogPsi ρm ρbar σ T ψ0Hat φTHat F1 F2
    let sΦ : Plane → ℝ → ℂ := fun ξ t ↦ ((‖ξ‖ + σ * ‖ξ‖ ^ 2 : ℝ) : ℂ) *
      viscousInhomogPhi ρm ρbar σ T ψ0Hat φTHat F1 F2 ξ t
    let K₀ := viscousLinearBoundConst ρm ρbar
    let Q := saturation ρm ρbar * (viscousThetaUpper ρm ρbar / 2 + ρbar + 1)
    let C_S := 2 * (K₀ + 1) * (Q + 1)
    let CP := 1 / (saturation ρm ρbar * viscousThetaLower ρm ρbar) +
      (viscousThetaUpper ρm ρbar / 2 + ρbar + 1) / viscousThetaLower ρm ρbar
    let K_D := 2 * CP / c
    let M_nl := 2 * (nlQuarticConst ρm ρbar cPsiSq * ‖p‖ * (‖p‖ + ‖p‖ ^ 2 + ‖p‖ ^ 3))
    let M_out := K₀ * M₀ + C_S * (K_D * M_nl)
    (∀ ξ, ContinuousOn (Ψ ξ) (Icc 0 T)) ∧
    (∀ ξ, ContinuousOn (sΦ ξ) (Icc 0 T)) ∧
    (∀ t ∈ Icc 0 T, AEStronglyMeasurable (fun ξ ↦ Ψ ξ t) volume) ∧
    (∀ t ∈ Icc 0 T, AEStronglyMeasurable (fun ξ ↦ sΦ ξ t) volume) ∧
    0 ≤ M_out ∧
    (∀ t ∈ Icc 0 T, ∀ ξ, (1 + ‖ξ‖) ^ 3 * (‖Ψ ξ t‖ + ‖sΦ ξ t‖) ≤ M_out * fbDecayWeight c T ξ t) := by
  intro c F1 F2 Ψ sΦ K₀ Q C_S CP K_D M_nl M_out
  have hc : 0 < c := viscousNonlinearDecayRate_pos hρ₀ hρ
  have hf_sat : 0 < saturation ρm ρbar := by rw [saturation_def]; linarith
  have hQ_pos : 0 < nlQuarticConst ρm ρbar cPsiSq := nlQuarticConst_pos ρm ρbar cPsiSq
  have hnp : 0 ≤ ‖p‖ := norm_nonneg p
  have hpoly_nn : 0 ≤ ‖p‖ + ‖p‖ ^ 2 + ‖p‖ ^ 3 :=
    add_nonneg (add_nonneg hnp (sq_nonneg ‖p‖)) (pow_nonneg hnp 3)
  let B_nl := nlQuarticConst ρm ρbar cPsiSq * ‖p‖ * (‖p‖ + ‖p‖ ^ 2 + ‖p‖ ^ 3)
  have hB_nl : 0 ≤ B_nl := mul_nonneg (mul_nonneg hQ_pos.le hnp) hpoly_nn
  have hnl_reg :
      (∀ ξ, ContinuousOn (nl1Flux0 ρm ρbar (viscPairPsi p) (viscPairGradPhi σ p) ξ) (Icc 0 T)) ∧
      (∀ ξ, ContinuousOn (nl1Flux1 ρm ρbar (viscPairPsi p) (viscPairGradPhi σ p) ξ) (Icc 0 T)) ∧
      (∀ ξ, ContinuousOn (F2 ξ) (Icc 0 T)) ∧
      (∀ t ∈ Icc 0 T, AEStronglyMeasurable
        (fun ξ ↦ nl1Flux0 ρm ρbar (viscPairPsi p) (viscPairGradPhi σ p) ξ t) volume) ∧
      (∀ t ∈ Icc 0 T, AEStronglyMeasurable
        (fun ξ ↦ nl1Flux1 ρm ρbar (viscPairPsi p) (viscPairGradPhi σ p) ξ t) volume) ∧
      (∀ t ∈ Icc 0 T, AEStronglyMeasurable (fun ξ ↦ F2 ξ t) volume) ∧
      HasPointwiseWeightedBound c T 3
        (nl1Flux0 ρm ρbar (viscPairPsi p) (viscPairGradPhi σ p)) B_nl ∧
      HasPointwiseWeightedBound c T 3
        (nl1Flux1 ρm ρbar (viscPairPsi p) (viscPairGradPhi σ p)) B_nl ∧
      HasPointwiseWeightedBound c T 3 F2 B_nl := by
    obtain ⟨hc0, hc1, hc2, hm0, hm1, hm2, hd0, hd1, hd2⟩ :=
      nl_pair_lipschitz_and_reg hc.le ρm ρbar cPsiSq (viscPairToInviscid hσ p) 0
        (norm_viscPairToInviscid_le hσ p) (by rw [norm_zero]; exact hnp)
    rw [pairPsi_viscPairToInviscid, pairGradPhi_viscPairToInviscid] at hc0 hc1 hc2 hm0 hm1 hm2
    rw [pairPsi_viscPairToInviscid, pairGradPhi_viscPairToInviscid] at hd0 hd1 hd2
    simp only [pairPsi_zero, pairGradPhi_zero, nl1Flux0_zero, nl1Flux1_zero,
      nl2HatGen_zero, sub_zero] at hd0 hd1 hd2
    have hM_le : nlQuarticConst ρm ρbar cPsiSq * ‖viscPairToInviscid hσ p‖ *
        (‖p‖ + ‖p‖ ^ 2 + ‖p‖ ^ 3) ≤ B_nl :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (norm_viscPairToInviscid_le hσ p) hQ_pos.le) hpoly_nn
    exact ⟨hc0, hc1, hc2, hm0, hm1, hm2,
      pwb_mk hB_nl fun t ht ξ ↦ (pwb_le hd0 ht ξ).trans
        (mul_le_mul_of_nonneg_right hM_le (fbDecayWeight_nonneg _ _ _ _)),
      pwb_mk hB_nl fun t ht ξ ↦ (pwb_le hd1 ht ξ).trans
        (mul_le_mul_of_nonneg_right hM_le (fbDecayWeight_nonneg _ _ _ _)),
      pwb_mk hB_nl fun t ht ξ ↦ (pwb_le hd2 ht ξ).trans
        (mul_le_mul_of_nonneg_right hM_le (fbDecayWeight_nonneg _ _ _ _))⟩
  rcases hnl_reg with ⟨hc0, hc1, hc2, hm0, hm1, hm2, hd0, hd1, hd2⟩
  have hcF1 (ξ : Plane) : ContinuousOn (F1 ξ) (Icc 0 T) :=
    (((continuousOn_const (c := I * (ξ 0 : ℂ))).mul (hc0 ξ)).add
      ((continuousOn_const (c := I * (ξ 1 : ℂ))).mul (hc1 ξ))).congr
      fun _ _ ↦ by simp only [F1, nl1Hat_apply, Pi.add_apply, Pi.mul_apply]
  have hmF1 (t : ℝ) (ht : t ∈ Icc 0 T) : AEStronglyMeasurable (fun ξ ↦ F1 ξ t) volume :=
    have hξm (j : Fin 2) : Measurable (fun ξ : Plane ↦ (ξ j : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable
    ((((measurable_const (a := I)).mul (hξm 0)).aestronglyMeasurable.mul (hm0 t ht)).add
      (((measurable_const (a := I)).mul (hξm 1)).aestronglyMeasurable.mul (hm1 t ht))).congr
      (Eventually.of_forall fun ξ ↦ by simp only [F1, nl1Hat_apply, Pi.add_apply, Pi.mul_apply])
  have hmeas := aestronglyMeasurable_viscousInhomog hρ₀ hρ hσ hT hψ0_m hφT_m hcF1 hc2 hmF1 hm2
  have hbvp (ξ : Plane) := viscousInhomog_solves_ode_and_bvp hρ₀ hρ hσ hT ψ0Hat φTHat
    (hcF1 ξ) (hc2 ξ)
  have hΨc (ξ : Plane) : ContinuousOn (Ψ ξ) (Icc 0 T) :=
    ((continuous_apply 0).comp_continuousOn (hbvp ξ).1).congr fun _ _ ↦ rfl
  have hsΦc (ξ : Plane) : ContinuousOn (sΦ ξ) (Icc 0 T) :=
    continuousOn_const.mul (((continuous_apply 1).comp_continuousOn (hbvp ξ).1).congr fun _ _ ↦ rfl)
  have hM_nl : 0 ≤ M_nl := mul_nonneg zero_le_two hB_nl
  have hCP : 0 < CP := by
    have hL := viscousThetaLower_pos hρ₀ hρ; have hU := viscousThetaUpper_pos hρ₀ hρ
    dsimp only [CP]; positivity
  have hL_nn : 0 ≤ K_D * M_nl := mul_nonneg (div_nonneg (mul_nonneg zero_le_two hCP.le) hc.le) hM_nl
  have hS_bd {ξ : Plane} (hξ : ξ ≠ 0) {t : ℝ} (ht : t ∈ Icc 0 T) :
      (1 + ‖ξ‖) ^ 3 * ‖viscousDuhamelS1 ρm ρbar σ F1 F2 ξ t‖ ≤
        (K_D * M_nl) * fbSplitWeight c T 1 1 ξ t ∧
      (1 + ‖ξ‖) ^ 3 * ‖viscousDuhamelS2 ρm ρbar σ T F1 F2 ξ t‖ ≤
        (K_D * M_nl) * fbSplitWeight c T 1 1 ξ t := by
    refine viscousDuhamel_fbSplitWeight_le hρ₀ hρ hσ zero_le_one zero_le_one hM_nl hξ ht
      (Eventually.of_forall fun s hs ↦ ?_) (Eventually.of_forall fun s hs ↦ ?_)
    · rw [fbSplitWeight_one_one]
      have htri : ‖F1 ξ s‖ ≤ (‖ξ‖ + σ * ‖ξ‖ ^ 2) *
          (‖nl1Flux0 ρm ρbar (viscPairPsi p) (viscPairGradPhi σ p) ξ s‖ +
            ‖nl1Flux1 ρm ρbar (viscPairPsi p) (viscPairGradPhi σ p) ξ s‖) :=
        (norm_nl1Hat_le _ _ _ _ _ _).trans (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (by positivity)) (by positivity))
      calc (1 + ‖ξ‖) ^ 3 * ‖F1 ξ s‖
          ≤ (‖ξ‖ + σ * ‖ξ‖ ^ 2) * ((1 + ‖ξ‖) ^ 3 *
              ‖nl1Flux0 ρm ρbar (viscPairPsi p) (viscPairGradPhi σ p) ξ s‖ +
              (1 + ‖ξ‖) ^ 3 * ‖nl1Flux1 ρm ρbar (viscPairPsi p) (viscPairGradPhi σ p) ξ s‖) :=
            (mul_le_mul_of_nonneg_left htri (ppos ξ 3).le).trans_eq (by ring)
        _ ≤ (‖ξ‖ + σ * ‖ξ‖ ^ 2) * ((M_nl / 2) * fbDecayWeight c T ξ s +
              (M_nl / 2) * fbDecayWeight c T ξ s) :=
            mul_le_mul_of_nonneg_left (add_le_add
              ((pwb_le hd0 hs ξ).trans_eq (by dsimp only [M_nl, B_nl]; ring))
              ((pwb_le hd1 hs ξ).trans_eq (by dsimp only [M_nl, B_nl]; ring))) (by positivity)
        _ = M_nl * (‖ξ‖ + σ * ‖ξ‖ ^ 2) * fbDecayWeight c T ξ s := by ring
    · rw [fbSplitWeight_one_one]
      exact (pwb_le hd2 hs ξ).trans
        (mul_le_mul_of_nonneg_right (by
          dsimp only [M_nl]; exact le_mul_of_one_le_left hB_nl one_le_two)
          (fbDecayWeight_nonneg c T ξ s))
  have hM_out : 0 ≤ M_out := by
    have := one_le_viscousLinearBoundConst ρm ρbar
    have hU := viscousThetaUpper_pos hρ₀ hρ
    dsimp only [M_out, C_S, Q, K₀]; positivity
  refine ⟨hΨc, hsΦc, fun t ht ↦ (hmeas t ht).1, fun t ht ↦ (hmeas t ht).2.2, hM_out,
    fun t ht ξ ↦ ?_⟩
  have hinh := viscous_duhamel_to_inhomog_fbSplit_le (ξ := ξ) hρ₀ hρ hσ hT hM₀ hM₀
    zero_le_one zero_le_one hL_nn 3
    (nl1Hat_zero_freq ρm ρbar (viscPairPsi p) (viscPairGradPhi σ p)) hψ0_b hφT_b ht
    (fun hξ ↦ (hS_bd hξ ⟨hT.le, le_rfl⟩).1) (fun hξ ↦ (hS_bd hξ ⟨le_rfl, hT.le⟩).2)
    (fun hξ ↦ (hS_bd hξ ht).1) (fun hξ ↦ (hS_bd hξ ht).2)
  have hwM : fbSplitWeight c T M₀ M₀ ξ t = M₀ * fbDecayWeight c T ξ t := by
    rw [fbSplitWeight_apply, fbDecayWeight_def]; ring
  rw [fbSplitWeight_one_one, hwM] at hinh
  dsimp only [sΦ]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact hinh.trans_eq (by dsimp only [M_out]; ring)

/-- Viscous nonlinear Duhamel fixed-point operator on `ViscousFourierPair` ($\sigma \ge 0$). -/
def viscousDuhamelMap (ρm ρbar cPsiSq σ T : ℝ) (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2)
    (hσ : 0 ≤ σ) (hT : 0 < T) (ψ0Hat φTHat : Plane → ℂ)
    (hψ0_m : AEStronglyMeasurable ψ0Hat volume) (hφT_m : AEStronglyMeasurable φTHat volume)
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hψ0_b : ∀ ξ, (1 + ‖ξ‖) ^ 3 * ‖ψ0Hat ξ‖ ≤ M₀)
    (hφT_b : ∀ ξ, (1 + ‖ξ‖) ^ 3 * ((‖ξ‖ + σ * ‖ξ‖ ^ 2) * ‖φTHat ξ‖) ≤ M₀)
    (p : ViscousFourierPair (viscousNonlinearDecayRate ρm ρbar) T) :
    ViscousFourierPair (viscousNonlinearDecayRate ρm ρbar) T :=
  let h := viscousDuhamelMap_aux ρm ρbar cPsiSq σ T hρ₀ hρ hσ hT ψ0Hat φTHat
    hψ0_m hφT_m hM₀ hψ0_b hφT_b p
  ofViscPairSliceSum
    (viscousInhomogPsi ρm ρbar σ T ψ0Hat φTHat
      (nl1Hat ρm ρbar (viscPairPsi p) (viscPairGradPhi σ p))
      (nl2HatGen ρm ρbar cPsiSq (viscPairPsi p) (viscPairGradPhi σ p)))
    (fun ξ t ↦ ((‖ξ‖ + σ * ‖ξ‖ ^ 2 : ℝ) : ℂ) *
      viscousInhomogPhi ρm ρbar σ T ψ0Hat φTHat
        (nl1Hat ρm ρbar (viscPairPsi p) (viscPairGradPhi σ p))
        (nl2HatGen ρm ρbar cPsiSq (viscPairPsi p) (viscPairGradPhi σ p)) ξ t)
    h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2

theorem viscPsi_viscousDuhamelMap {ρm ρbar cPsiSq σ T hρ₀ hρ hσ hT ψ0Hat φTHat hψ0_m hφT_m}
    {M₀ : ℝ} {hM₀ hψ0_b hφT_b} {p : ViscousFourierPair (viscousNonlinearDecayRate ρm ρbar) T}
    {ξ : Plane} {t : ℝ} (ht : t ∈ Icc 0 T) :
    viscPairPsi (viscousDuhamelMap ρm ρbar cPsiSq σ T hρ₀ hρ hσ hT ψ0Hat φTHat hψ0_m hφT_m
      (M₀ := M₀) hM₀ hψ0_b hφT_b p) ξ t =
    viscousInhomogPsi ρm ρbar σ T ψ0Hat φTHat
      (nl1Hat ρm ρbar (viscPairPsi p) (viscPairGradPhi σ p))
      (nl2HatGen ρm ρbar cPsiSq (viscPairPsi p) (viscPairGradPhi σ p)) ξ t := by
  rw [viscousDuhamelMap]; exact viscPairPsi_ofViscPairSliceSum ξ ht

theorem viscScaledPhi_viscousDuhamelMap
    {ρm ρbar cPsiSq σ T hρ₀ hρ hσ hT ψ0Hat φTHat hψ0_m hφT_m}
    {M₀ : ℝ} {hM₀ hψ0_b hφT_b} {p : ViscousFourierPair (viscousNonlinearDecayRate ρm ρbar) T}
    {ξ : Plane} {t : ℝ} (ht : t ∈ Icc 0 T) :
    viscPairScaledPhi (viscousDuhamelMap ρm ρbar cPsiSq σ T hρ₀ hρ hσ hT ψ0Hat φTHat hψ0_m hφT_m
      (M₀ := M₀) hM₀ hψ0_b hφT_b p) ξ t =
    ((‖ξ‖ + σ * ‖ξ‖ ^ 2 : ℝ) : ℂ) * viscousInhomogPhi ρm ρbar σ T ψ0Hat φTHat
      (nl1Hat ρm ρbar (viscPairPsi p) (viscPairGradPhi σ p))
      (nl2HatGen ρm ρbar cPsiSq (viscPairPsi p) (viscPairGradPhi σ p)) ξ t := by
  rw [viscousDuhamelMap]; exact viscPairScaledPhi_ofViscPairSliceSum ξ ht

theorem viscMap_bound_and_lip {ρm ρbar : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2)
    (cPsiSq : ℝ) :
    let c := viscousNonlinearDecayRate ρm ρbar
    let K₀ := viscousLinearBoundConst ρm ρbar
    let Q := saturation ρm ρbar * (viscousThetaUpper ρm ρbar / 2 + ρbar + 1)
    let C_S := 2 * (K₀ + 1) * (Q + 1)
    let CP := 1 / (saturation ρm ρbar * viscousThetaLower ρm ρbar) +
      (viscousThetaUpper ρm ρbar / 2 + ρbar + 1) / viscousThetaLower ρm ρbar
    let K_nl := C_S * (2 * CP / c) * (2 * nlQuarticConst ρm ρbar cPsiSq)
    0 < K_nl ∧ ∀ {σ T : ℝ} (hσ : 0 ≤ σ) (hT : 0 < T) (ψ0Hat φTHat : Plane → ℂ)
      (hψ0_m : AEStronglyMeasurable ψ0Hat volume) (hφT_m : AEStronglyMeasurable φTHat volume)
      {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (hψ0_b : ∀ ξ, (1 + ‖ξ‖) ^ 3 * ‖ψ0Hat ξ‖ ≤ M₀)
      (hφT_b : ∀ ξ, (1 + ‖ξ‖) ^ 3 * ((‖ξ‖ + σ * ‖ξ‖ ^ 2) * ‖φTHat ξ‖) ≤ M₀)
      (p q : ViscousFourierPair c T) {R : ℝ}, ‖p‖ ≤ R → ‖q‖ ≤ R →
      ‖viscousDuhamelMap ρm ρbar cPsiSq σ T hρ₀ hρ hσ hT ψ0Hat φTHat hψ0_m hφT_m hM₀
          hψ0_b hφT_b p‖ ≤ K₀ * M₀ + K_nl * ‖p‖ * (‖p‖ + ‖p‖ ^ 2 + ‖p‖ ^ 3) ∧
      ‖viscousDuhamelMap ρm ρbar cPsiSq σ T hρ₀ hρ hσ hT ψ0Hat φTHat hψ0_m hφT_m hM₀
          hψ0_b hφT_b p -
        viscousDuhamelMap ρm ρbar cPsiSq σ T hρ₀ hρ hσ hT ψ0Hat φTHat hψ0_m hφT_m hM₀
          hψ0_b hφT_b q‖ ≤ K_nl * ‖p - q‖ * (R + R ^ 2 + R ^ 3) := by
  intro c K₀ Q C_S CP K_nl
  have hc : 0 < c := viscousNonlinearDecayRate_pos hρ₀ hρ
  have hf : 0 < saturation ρm ρbar := by rw [saturation_def]; linarith
  have hL := viscousThetaLower_pos hρ₀ hρ
  have hU := viscousThetaUpper_pos hρ₀ hρ
  have hK₀ : 1 ≤ K₀ := one_le_viscousLinearBoundConst ρm ρbar
  have hQn : 0 < nlQuarticConst ρm ρbar cPsiSq := nlQuarticConst_pos ρm ρbar cPsiSq
  have hCP : 0 < CP := by dsimp only [CP]; positivity
  have hCS : 0 < C_S := by dsimp only [C_S, Q]; positivity
  have hKnl : 0 < K_nl := by dsimp only [K_nl]; positivity
  refine ⟨hKnl, fun {σ T} hσ hT ψ0Hat φTHat hψ0_m hφT_m {M₀} hM₀ hψ0_b hφT_b p q {R} hp hq ↦ ?_⟩
  have hR : 0 ≤ R := (norm_nonneg p).trans hp
  let map := viscousDuhamelMap ρm ρbar cPsiSq σ T hρ₀ hρ hσ hT ψ0Hat φTHat hψ0_m hφT_m hM₀
    hψ0_b hφT_b
  refine ⟨?_, ?_⟩
  · have hraw : ‖map p‖ ≤ K₀ * M₀ + C_S * ((2 * CP / c) *
        (2 * (nlQuarticConst ρm ρbar cPsiSq * ‖p‖ *
          (‖p‖ + ‖p‖ ^ 2 + ‖p‖ ^ 3)))) := by
      dsimp only [map, viscousDuhamelMap]; exact norm_ofViscPairSliceSum_le
    exact hraw.trans_eq (by dsimp only [K_nl]; ring)
  · let p' := viscPairToInviscid hσ p
    let q' := viscPairToInviscid hσ q
    have hp' : ‖p'‖ ≤ R := (norm_viscPairToInviscid_le hσ p).trans hp
    have hq' : ‖q'‖ ≤ R := (norm_viscPairToInviscid_le hσ q).trans hq
    obtain ⟨hcp0, hcp1, hcp2, _, _, _, hd0, hd1, hd2⟩ :=
      nl_pair_lipschitz_and_reg hc.le ρm ρbar cPsiSq p' q' hp' hq'
    obtain ⟨hcq0, hcq1, hcq2, _, _, _, _, _, _⟩ :=
      nl_pair_lipschitz_and_reg hc.le ρm ρbar cPsiSq q' p' hq' hp'
    rw [pairPsi_viscPairToInviscid, pairGradPhi_viscPairToInviscid] at hcp0 hcp1 hcp2 hcq0 hcq1 hcq2
    rw [pairPsi_viscPairToInviscid, pairGradPhi_viscPairToInviscid,
      pairPsi_viscPairToInviscid, pairGradPhi_viscPairToInviscid] at hd0 hd1 hd2
    let F1p := nl1Hat ρm ρbar (viscPairPsi p) (viscPairGradPhi σ p)
    let F2p := nl2HatGen ρm ρbar cPsiSq (viscPairPsi p) (viscPairGradPhi σ p)
    let F1q := nl1Hat ρm ρbar (viscPairPsi q) (viscPairGradPhi σ q)
    let F2q := nl2HatGen ρm ρbar cPsiSq (viscPairPsi q) (viscPairGradPhi σ q)
    have hcpF1 (ξ : Plane) : ContinuousOn (F1p ξ) (Icc 0 T) :=
      (((continuousOn_const (c := I * (ξ 0 : ℂ))).mul (hcp0 ξ)).add
        ((continuousOn_const (c := I * (ξ 1 : ℂ))).mul (hcp1 ξ))).congr
        fun _ _ ↦ by simp only [F1p, nl1Hat_apply, Pi.add_apply, Pi.mul_apply]
    have hcqF1 (ξ : Plane) : ContinuousOn (F1q ξ) (Icc 0 T) :=
      (((continuousOn_const (c := I * (ξ 0 : ℂ))).mul (hcq0 ξ)).add
        ((continuousOn_const (c := I * (ξ 1 : ℂ))).mul (hcq1 ξ))).congr
        fun _ _ ↦ by simp only [F1q, nl1Hat_apply, Pi.add_apply, Pi.mul_apply]
    have hR_poly : 0 ≤ R + R ^ 2 + R ^ 3 :=
      add_nonneg (add_nonneg hR (sq_nonneg R)) (pow_nonneg hR 3)
    let M_d := 2 * (nlQuarticConst ρm ρbar cPsiSq * ‖p - q‖ * (R + R ^ 2 + R ^ 3))
    have hM_d : 0 ≤ M_d :=
      mul_nonneg zero_le_two (mul_nonneg (mul_nonneg hQn.le (norm_nonneg (p - q))) hR_poly)
    have hsub_pq' : ‖p' - q'‖ ≤ ‖p - q‖ := norm_viscPairToInviscid_sub_le hσ p q
    have hL0_le : nlQuarticConst ρm ρbar cPsiSq * ‖p' - q'‖ * (R + R ^ 2 + R ^ 3) ≤ M_d / 2 := by
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsub_pq' hQn.le) hR_poly
      exact h1.trans_eq (by dsimp only [M_d]; ring)
    have hS_diff {ξ : Plane} (hξ : ξ ≠ 0) {s : ℝ} (hs : s ∈ Icc 0 T) :
        (1 + ‖ξ‖) ^ 3 * ‖viscousDuhamelS1 ρm ρbar σ (F1p - F1q) (F2p - F2q) ξ s‖ ≤
          ((2 * CP / c) * M_d) * fbSplitWeight c T 1 1 ξ s ∧
        (1 + ‖ξ‖) ^ 3 * ‖viscousDuhamelS2 ρm ρbar σ T (F1p - F1q) (F2p - F2q) ξ s‖ ≤
          ((2 * CP / c) * M_d) * fbSplitWeight c T 1 1 ξ s := by
      refine viscousDuhamel_fbSplitWeight_le hρ₀ hρ hσ zero_le_one zero_le_one hM_d hξ hs
        (Eventually.of_forall fun u hu ↦ ?_) (Eventually.of_forall fun u hu ↦ ?_)
      · rw [fbSplitWeight_one_one]
        let d0 := (nl1Flux0 ρm ρbar (viscPairPsi p) (viscPairGradPhi σ p) -
          nl1Flux0 ρm ρbar (viscPairPsi q) (viscPairGradPhi σ q)) ξ u
        let d1 := (nl1Flux1 ρm ρbar (viscPairPsi p) (viscPairGradPhi σ p) -
          nl1Flux1 ρm ρbar (viscPairPsi q) (viscPairGradPhi σ q)) ξ u
        have hF1_sub : (F1p - F1q) ξ u = I * (ξ 0 : ℂ) * d0 + I * (ξ 1 : ℂ) * d1 := by
          simp only [F1p, F1q, d0, d1, Pi.sub_apply, nl1Hat_apply]; ring
        have htri : ‖(F1p - F1q) ξ u‖ ≤ (‖ξ‖ + σ * ‖ξ‖ ^ 2) * (‖d0‖ + ‖d1‖) := by
          rw [hF1_sub]
          refine (norm_add_le _ _).trans ?_
          simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
          have h01 : |ξ 0| * ‖d0‖ + |ξ 1| * ‖d1‖ ≤ ‖ξ‖ * (‖d0‖ + ‖d1‖) := by
            rw [mul_add]
            exact add_le_add (mul_le_mul_of_nonneg_right (abs_c_le ξ 0) (norm_nonneg _))
              (mul_le_mul_of_nonneg_right (abs_c_le ξ 1) (norm_nonneg _))
          exact h01.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
            (by positivity))
        have hb0 : (1 + ‖ξ‖) ^ 3 * ‖d0‖ ≤ (M_d / 2) * fbDecayWeight c T ξ u :=
          (pwb_le hd0 hu ξ).trans (mul_le_mul_of_nonneg_right hL0_le (fbDecayWeight_nonneg _ _ _ _))
        have hb1 : (1 + ‖ξ‖) ^ 3 * ‖d1‖ ≤ (M_d / 2) * fbDecayWeight c T ξ u :=
          (pwb_le hd1 hu ξ).trans (mul_le_mul_of_nonneg_right hL0_le (fbDecayWeight_nonneg _ _ _ _))
        calc (1 + ‖ξ‖) ^ 3 * ‖(F1p - F1q) ξ u‖
            ≤ (‖ξ‖ + σ * ‖ξ‖ ^ 2) * ((1 + ‖ξ‖) ^ 3 * ‖d0‖ + (1 + ‖ξ‖) ^ 3 * ‖d1‖) :=
              (mul_le_mul_of_nonneg_left htri (ppos ξ 3).le).trans_eq (by ring)
          _ ≤ (‖ξ‖ + σ * ‖ξ‖ ^ 2) * ((M_d / 2) * fbDecayWeight c T ξ u +
                (M_d / 2) * fbDecayWeight c T ξ u) :=
              mul_le_mul_of_nonneg_left (add_le_add hb0 hb1) (by positivity)
          _ = M_d * (‖ξ‖ + σ * ‖ξ‖ ^ 2) * fbDecayWeight c T ξ u := by ring
      · rw [fbSplitWeight_one_one]
        exact (pwb_le hd2 hu ξ).trans (mul_le_mul_of_nonneg_right
          (hL0_le.trans (half_le_self hM_d)) (fbDecayWeight_nonneg _ _ _ _))
    refine WeightedFourierSpace.norm_le_of_bound (map p - map q)
      (pwb_mk (mul_nonneg (mul_nonneg hKnl.le (norm_nonneg (p - q))) hR_poly) fun t ht ξ ↦ ?_)
    rw [WithLp.prod_norm_eq_of_L1,
      show (WeightedFourierSpace.toFun (map p - map q) ξ t).fst =
        viscPairPsi (map p - map q) ξ t from rfl,
      show (WeightedFourierSpace.toFun (map p - map q) ξ t).snd =
        viscPairScaledPhi (map p - map q) ξ t from rfl,
      viscPairPsi_sub, viscPairScaledPhi_sub,
      Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply,
      viscPsi_viscousDuhamelMap ht, viscPsi_viscousDuhamelMap ht,
      viscScaledPhi_viscousDuhamelMap ht, viscScaledPhi_viscousDuhamelMap ht]
    obtain ⟨hd_psi, hd_phi⟩ := viscousInhomog_sub_eq hρ₀ hρ hσ hT ψ0Hat φTHat
      (hcpF1 ξ) (hcqF1 ξ) (hcp2 ξ) (hcq2 ξ) ht
    have hd_sphi : ((‖ξ‖ + σ * ‖ξ‖ ^ 2 : ℝ) : ℂ) *
          viscousInhomogPhi ρm ρbar σ T ψ0Hat φTHat F1p F2p ξ t -
        ((‖ξ‖ + σ * ‖ξ‖ ^ 2 : ℝ) : ℂ) *
          viscousInhomogPhi ρm ρbar σ T ψ0Hat φTHat F1q F2q ξ t =
        ((‖ξ‖ + σ * ‖ξ‖ ^ 2 : ℝ) : ℂ) *
          viscousInhomogPhi ρm ρbar σ T 0 0 (F1p - F1q) (F2p - F2q) ξ t := by
      rw [← mul_sub, hd_phi]
    rw [hd_psi, hd_sphi, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hF10_sub (u : ℝ) : (F1p - F1q) 0 u = 0 := by
      change F1p 0 u - F1q 0 u = 0
      dsimp only [F1p, F1q]
      rw [nl1Hat_zero_freq, nl1Hat_zero_freq, sub_self]
    have hinh := viscous_duhamel_to_inhomog_fbSplit_le
      (ψ0Hat := (0 : Plane → ℂ)) (φTHat := (0 : Plane → ℂ)) (ξ := ξ) hρ₀ hρ hσ hT le_rfl le_rfl
      zero_le_one zero_le_one (mul_nonneg (div_nonneg (mul_nonneg zero_le_two hCP.le) hc.le) hM_d)
      3 hF10_sub
      (fun _ ↦ by simp only [Pi.zero_apply, norm_zero, mul_zero, le_rfl])
      (fun _ ↦ by simp only [Pi.zero_apply, norm_zero, mul_zero, le_rfl]) ht
      (fun hξ ↦ (hS_diff hξ ⟨hT.le, le_rfl⟩).1) (fun hξ ↦ (hS_diff hξ ⟨le_rfl, hT.le⟩).2)
      (fun hξ ↦ (hS_diff hξ ht).1) (fun hξ ↦ (hS_diff hξ ht).2)
    have hw0 : fbSplitWeight c T 0 0 ξ t = 0 := by simp [fbSplitWeight_apply]
    rw [hw0, mul_zero, zero_add, fbSplitWeight_one_one] at hinh
    exact hinh.trans_eq (by dsimp only [K_nl, M_d]; ring)


end Papers.arxiv_2310_06449
