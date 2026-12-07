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

public import Papers.arxiv_2310_06449.FourierCalculus

import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent

/-!
# Physical-Space $L^1 \cap L^\infty$ Algebraic Decay from Exponential Fourier Bounds

Algebraic decay $(1 + \tau)^{-1}$ in $L^2(\mathbb{R}^2)$ and $(1 + \tau)^{-2}$ in
$L^\infty(\mathbb{R}^2)$ for inverse Fourier transforms with $L^1 \cap L^\infty$ exponentially
damped spectra, together with split-exponential bounds for forward-backward profiles under
standard Lean axioms (`arXiv:2310.06449v2`, Section 2.3).
-/

public section
noncomputable section
namespace Papers.arxiv_2310_06449

open Complex Filter FourierTransform MeasureTheory Metric Real Set
open scoped ComplexConjugate ENNReal FourierTransform InnerProductSpace NNReal Real Topology

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

private lemma exp_neg_mul_le_one {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Real.exp (-a * b * c) ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr ha) hb) hc)

/-- Integrability of $(1 + \|\xi\|) \|\hat{\varphi}(\xi)\|$ from $\varphi, \nabla\varphi \in L^1$
and $\widehat{\nabla\varphi} \in L^1$. -/
theorem integrable_fourierHatReal_of_grad {φ : Plane → ℝ} (hφ : Integrable φ volume)
    (hdφ : Differentiable ℝ φ) (hφ' : Integrable (fderiv ℝ φ) volume)
    (hg1 : MemLp (fourierHatGrad φ) 1 volume) :
    Integrable (fun ξ : Plane ↦ ‖ξ‖ * ‖fourierHatReal φ ξ‖) volume ∧
      Integrable (fourierHatReal φ) volume := by
  have hnorm_eq : (fun ξ : Plane ↦ ‖ξ‖ * ‖fourierHatReal φ ξ‖) = fun ξ ↦ ‖fourierHatGrad φ ξ‖ :=
    funext fun ξ ↦ (norm_fourierHatGrad_eq hφ hdφ hφ' ξ).symm
  have h1 : Integrable (fun ξ : Plane ↦ ‖ξ‖ * ‖fourierHatReal φ ξ‖) volume := by
    rw [hnorm_eq]; exact (memLp_one_iff_integrable.mp hg1).norm
  have hcont := continuous_fourierHatReal hφ
  have hloc : IntegrableOn (fourierHatReal φ) (closedBall (0 : Plane) 1) volume :=
    hcont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Plane) 1)
  have hfar : IntegrableOn (fourierHatReal φ) (closedBall (0 : Plane) 1)ᶜ volume := by
    refine h1.integrableOn.mono' hcont.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem
      (isClosed_closedBall (x := (0 : Plane)) (ε := 1)).isOpen_compl.measurableSet] with ξ hξ
    have hgt : 1 < ‖ξ‖ := by simpa [mem_closedBall, dist_zero_right] using hξ
    exact le_mul_of_one_le_left (norm_nonneg _) hgt.le
  refine ⟨h1, integrableOn_univ.mp ?_⟩
  rw [← Set.union_compl_self (closedBall (0 : Plane) 1)]
  exact integrableOn_union.mpr ⟨hloc, hfar⟩

/-- Explicit positive $L^\infty(\mathbb{R}^2)$ decay constant for
$L^1 \cap L^\infty$ Fourier data. -/
def l1CapLinfInfConst (c : ℝ) : ℝ := max 1 (∫ η : Plane, Real.exp (-c * ‖η‖))

/-- Strict positivity of `l1CapLinfInfConst c` for $c > 0$. -/
theorem l1CapLinfInfConst_pos {c : ℝ} (_hc : 0 < c) : 0 < l1CapLinfInfConst c :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

/-- Explicit positive $L^2(\mathbb{R}^2)$ decay constant for
$L^1 \cap L^\infty$ Fourier data. -/
def l1CapLinfTwoConst (c : ℝ) : ℝ :=
  4 * Real.pi * max 1 (eLpNorm (fun η : Plane ↦ Real.exp (-c * ‖η‖)) 2 volume).toReal

/-- Strict positivity of `l1CapLinfTwoConst c` for $c > 0$. -/
theorem l1CapLinfTwoConst_pos {c : ℝ} (_hc : 0 < c) : 0 < l1CapLinfTwoConst c := by
  have : 0 < (4 * Real.pi : ℝ) := by positivity
  exact mul_pos this (lt_of_lt_of_le zero_lt_one (le_max_left _ _))

private lemma integrable_exp_neg_mul_norm {a : ℝ} (ha : 0 < a) :
    Integrable (fun η : Plane ↦ Real.exp (-a * ‖η‖)) volume := by
  have hpow : ∀ η : Plane, Real.exp (-‖η‖) ≤ 27 * (1 + ‖η‖) ^ (-(3 : ℝ)) := fun η ↦ by
    have h1 : 1 + ‖η‖ / 3 ≤ Real.exp (‖η‖ / 3) := by linarith [Real.add_one_le_exp (‖η‖ / 3)]
    have h2 : (1 + ‖η‖ / 3) ^ 3 ≤ Real.exp ‖η‖ :=
      (pow_le_pow_left₀ (by positivity) h1 3).trans_eq
        (by rw [← Real.exp_nat_mul]; congr 1; ring)
    have h3 : (1 + ‖η‖) ^ 3 ≤ 27 * Real.exp ‖η‖ :=
      ((pow_le_pow_left₀ (by positivity) (by linarith [norm_nonneg η] : 1 + ‖η‖ ≤
        3 * (1 + ‖η‖ / 3)) 3).trans_eq (by ring)).trans
          (mul_le_mul_of_nonneg_left h2 (by positivity))
    rw [Real.rpow_neg (by linarith [norm_nonneg η]), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos (by linarith [norm_nonneg η]) 3)]
    exact (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le).trans_eq
      (by rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one])
  have hfin : (Module.finrank ℝ Plane : ℝ) < (3 : ℝ) := by
    rw [finrank_euclideanSpace_fin]; norm_num
  have h1 : Integrable (fun η : Plane ↦ Real.exp (-‖η‖)) volume :=
    ((integrable_one_add_norm (E := Plane) (μ := volume) hfin).const_mul 27).mono'
      (by fun_prop) (Eventually.of_forall fun η ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hpow η)
  have hcomp := (integrable_comp_smul_iff (volume : Measure Plane)
    (fun η : Plane ↦ Real.exp (-‖η‖)) ha.ne').mpr h1
  refine hcomp.congr (Eventually.of_forall fun η ↦ ?_)
  dsimp only; rw [norm_smul, Real.norm_of_nonneg ha.le, neg_mul]

private lemma memLp_two_exp_neg_mul_norm {a : ℝ} (ha : 0 < a) :
    MemLp (fun η : Plane ↦ Real.exp (-a * ‖η‖)) 2 volume := by
  have hm : AEStronglyMeasurable (fun η : Plane ↦ Real.exp (-a * ‖η‖)) volume := by fun_prop
  have hbd : ∀ᵐ η : Plane ∂volume, ‖Real.exp (-a * ‖η‖)‖ ≤ 1 := Eventually.of_forall fun η ↦ by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (norm_nonneg η))
  have hinf : MemLp (fun η : Plane ↦ Real.exp (-a * ‖η‖)) ∞ (volume : Measure Plane) :=
    memLp_top_of_bound hm 1 hbd
  exact MemLp.of_le_of_le (memLp_one_iff_integrable.mpr (integrable_exp_neg_mul_norm ha))
    hinf one_ne_zero (by norm_num) le_top

private lemma integrable_of_exp_l1 {c τ : ℝ} (hc : 0 < c) (hτ : 0 ≤ τ) {F G : Plane → ℂ}
    (hFm : AEStronglyMeasurable F volume) (hG1 : MemLp G 1 volume)
    (hbd : ∀ ξ : Plane, ‖F ξ‖ ≤ Real.exp (-c * ‖ξ‖ * τ) * ‖G ξ‖) : Integrable F volume :=
  (memLp_one_iff_integrable.mp hG1).norm.mono' hFm (Eventually.of_forall fun ξ ↦
    (hbd ξ).trans (mul_le_of_le_one_left (norm_nonneg _)
      (exp_neg_mul_le_one hc.le (norm_nonneg ξ) hτ)))

/-- Physical-space $L^\infty(\mathbb{R}^2)$ algebraic decay $(1 + \tau)^{-2}$ from
$L^1 \cap L^\infty$ Fourier bounds with exponential damping $e^{-c\|\xi\|\tau}$. -/
theorem lpInfNorm_fourierInvHat_le_of_l1CapLinf {c τ : ℝ} (hc : 0 < c) (hτ : 0 ≤ τ)
    {F G : Plane → ℂ} (hFm : AEStronglyMeasurable F volume)
    (hG1 : MemLp G 1 volume) (hGinf : MemLp G ∞ volume)
    (hbd : ∀ ξ : Plane, ‖F ξ‖ ≤ Real.exp (-c * ‖ξ‖ * τ) * ‖G ξ‖) :
    lpInfNorm (fourierInvHat F) ≤ 4 * l1CapLinfInfConst c * l1CapLinfNorm G / (1 + τ) ^ 2 := by
  have hF_int := integrable_of_exp_l1 hc hτ hFm hG1 hbd
  have hG_int := memLp_one_iff_integrable.mp hG1
  have hCpos : 0 < l1CapLinfInfConst c := l1CapLinfInfConst_pos hc
  have hGN := l1CapLinfNorm_nonneg G
  have hpt : ∀ x : Plane, ‖fourierInvHat F x‖ ≤
      4 * l1CapLinfInfConst c * l1CapLinfNorm G / (1 + τ) ^ 2 := fun x ↦ by
    refine (norm_fourierInvHat_le x).trans ?_
    rcases le_or_gt τ 1 with hle | hgt
    · have hmono : ∫ ξ : Plane, ‖F ξ‖ ≤ ∫ ξ : Plane, ‖G ξ‖ :=
        integral_mono hF_int.norm hG_int.norm fun ξ ↦ (hbd ξ).trans (mul_le_of_le_one_left
          (norm_nonneg _) (exp_neg_mul_le_one hc.le (norm_nonneg ξ) hτ))
      have hG1_eq : ∫ ξ : Plane, ‖G ξ‖ = (eLpNorm G 1 volume).toReal := by
        rw [integral_norm_eq_lintegral_eNorm hG_int.aestronglyMeasurable,
          ← eLpNorm_one_eq_lintegral_eNorm hG_int.aestronglyMeasurable]
      have hle_G : (eLpNorm G 1 volume).toReal ≤ l1CapLinfNorm G := by
        rw [l1CapLinfNorm_def]; exact le_add_of_nonneg_right ENNReal.toReal_nonneg
      rw [le_div_iff₀ (by positivity)]
      have h1 : (1 + τ) ^ 2 ≤ 4 := by nlinarith
      have h2 : ∫ ξ : Plane, ‖F ξ‖ ≤ l1CapLinfInfConst c * l1CapLinfNorm G :=
        (hmono.trans (hG1_eq ▸ hle_G)).trans (le_mul_of_one_le_left hGN (le_max_left _ _))
      calc (∫ ξ : Plane, ‖F ξ‖) * (1 + τ) ^ 2
          ≤ (l1CapLinfInfConst c * l1CapLinfNorm G) * 4 :=
            mul_le_mul h2 h1 (sq_nonneg _) (mul_nonneg hCpos.le hGN)
        _ = 4 * l1CapLinfInfConst c * l1CapLinfNorm G := by ring
    · have hτpos : 0 < τ := zero_lt_one.trans hgt
      let Minf : ℝ := (eLpNorm G ∞ volume).toReal
      have hMinf_nn : 0 ≤ Minf := ENNReal.toReal_nonneg
      have hMinf_le : Minf ≤ l1CapLinfNorm G := by
        rw [l1CapLinfNorm_def]; exact le_add_of_nonneg_left ENNReal.toReal_nonneg
      have hae : ∀ᵐ ξ ∂volume, ‖F ξ‖ ≤ Minf * Real.exp (-c * ‖τ • ξ‖) := by
        filter_upwards [ae_le_eLpNormEssSup (f := G) (μ := volume)] with ξ hξ
        have hGξ : ‖G ξ‖ ≤ Minf := by
          have := ENNReal.toReal_mono hGinf.eLpNorm_lt_top.ne
            (hξ.trans (eLpNormEssSup_le_eLpNorm_top))
          rwa [eNorm_eq_nnNorm, ENNReal.coe_toReal, coe_nnNorm] at this
        have hexp : Real.exp (-c * ‖ξ‖ * τ) = Real.exp (-c * ‖τ • ξ‖) := by
          rw [norm_smul, Real.norm_of_nonneg hτpos.le]; congr 1; ring
        rw [← hexp]
        exact (hbd ξ).trans
          ((mul_le_mul_of_nonneg_left hGξ (Real.exp_pos _).le).trans_eq (mul_comm _ _))
      have hint_sc : Integrable (fun ξ : Plane ↦ Real.exp (-c * ‖τ • ξ‖)) volume :=
        ((integrable_comp_smul_iff (volume : Measure Plane)
          (fun η : Plane ↦ Real.exp (-c * ‖η‖)) hτpos.ne').mpr (integrable_exp_neg_mul_norm hc))
      have hscale := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure Plane))
        (fun η : Plane ↦ Real.exp (-c * ‖η‖)) τ (hR := hτpos.le)
      rw [finrank_euclideanSpace_fin, smul_eq_mul] at hscale
      have hI : ∫ ξ : Plane, ‖F ξ‖ ≤ Minf * (τ ^ 2)⁻¹ * ∫ η : Plane, Real.exp (-c * ‖η‖) := by
        refine (integral_mono_ae hF_int.norm (hint_sc.const_mul Minf) hae).trans_eq ?_
        rw [integral_const_mul, hscale]; ring
      have hI_le : ∫ η : Plane, Real.exp (-c * ‖η‖) ≤ l1CapLinfInfConst c := le_max_right _ _
      rw [le_div_iff₀ (by positivity)]
      have h1 : (1 + τ) ^ 2 ≤ 4 * τ ^ 2 := by nlinarith
      have h3 : (τ ^ 2)⁻¹ * (1 + τ) ^ 2 ≤ 4 := by
        rw [← div_eq_inv_mul, div_le_iff₀ (sq_pos_of_pos hτpos)]; linarith
      calc (∫ ξ : Plane, ‖F ξ‖) * (1 + τ) ^ 2
          ≤ (Minf * (τ ^ 2)⁻¹ * l1CapLinfInfConst c) * (1 + τ) ^ 2 := by
            gcongr; exact hI.trans (by gcongr)
        _ = Minf * l1CapLinfInfConst c * ((τ ^ 2)⁻¹ * (1 + τ) ^ 2) := by ring
        _ ≤ l1CapLinfNorm G * l1CapLinfInfConst c * 4 := by gcongr
        _ = 4 * l1CapLinfInfConst c * l1CapLinfNorm G := by ring
  rw [lpInfNorm_def, eLpNorm_exponent_top (continuous_fourierInvHat hF_int).aestronglyMeasurable]
  have hBnn : 0 ≤ 4 * l1CapLinfInfConst c * l1CapLinfNorm G / (1 + τ) ^ 2 := by positivity
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound
    (Eventually.of_forall hpt))).trans_eq (ENNReal.toReal_ofReal hBnn)

/-- Physical-space $L^2(\mathbb{R}^2)$ algebraic decay $(1 + \tau)^{-1}$ from
$L^1 \cap L^\infty$ Fourier bounds with exponential damping $e^{-c\|\xi\|\tau}$. -/
theorem lpTwoNorm_fourierInvHat_le_of_l1CapLinf {c τ : ℝ} (hc : 0 < c) (hτ : 0 ≤ τ)
    {F G : Plane → ℂ} (hFm : AEStronglyMeasurable F volume)
    (hG1 : MemLp G 1 volume) (hGinf : MemLp G ∞ volume)
    (hbd : ∀ ξ : Plane, ‖F ξ‖ ≤ Real.exp (-c * ‖ξ‖ * τ) * ‖G ξ‖) :
    lpTwoNorm (fourierInvHat F) ≤ l1CapLinfTwoConst c * l1CapLinfNorm G / (1 + τ) := by
  have hF_int := integrable_of_exp_l1 hc hτ hFm hG1 hbd
  have hG2 : MemLp G 2 volume := MemLp.of_le_of_le hG1 hGinf one_ne_zero (by norm_num) le_top
  have hF2 : MemLp F 2 volume := MemLp.mono hG2 hFm (Eventually.of_forall fun ξ ↦
    (hbd ξ).trans (mul_le_of_le_one_left (norm_nonneg _)
      (exp_neg_mul_le_one hc.le (norm_nonneg ξ) hτ)))
  rw [lpTwoNorm_def, eLpNorm_fourierInvHat_two hF_int hF2, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  have hGN := l1CapLinfNorm_nonneg G
  have hF2_le_G2 : (eLpNorm F 2 volume).toReal ≤ (eLpNorm G 2 volume).toReal :=
    ENNReal.toReal_mono hG2.eLpNorm_lt_top.ne (eLpNorm_mono hFm fun ξ ↦
      (hbd ξ).trans (mul_le_of_le_one_left (norm_nonneg _)
        (exp_neg_mul_le_one hc.le (norm_nonneg ξ) hτ)))
  rcases le_or_gt τ 1 with hle | hgt
  · have hp_eq : (2 : ℝ≥0∞)⁻¹ =
        ENNReal.ofReal (1 - 1 / 2) * (1 : ℝ≥0∞)⁻¹ + ENNReal.ofReal (1 / 2) * (∞ : ℝ≥0∞)⁻¹ := by
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ENNReal.inv_top, mul_zero, add_zero,
        inv_one, mul_one, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
        ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div]
    have hinterp := eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow (μ := (volume : Measure Plane))
      (f := G) (p₀ := 1) (p₁ := ∞) (p := 2) (θ := (1 / 2 : ℝ))
      (by constructor <;> norm_num) hp_eq
    have hprod_ne : (eLpNorm G 1 volume ^ (1 - (1 / 2 : ℝ)) *
        eLpNorm G ∞ volume ^ (1 / 2 : ℝ)) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hG1.eLpNorm_lt_top.ne)
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hGinf.eLpNorm_lt_top.ne)
    have hG2_sqrt : (eLpNorm G 2 volume).toReal ≤
        Real.sqrt ((eLpNorm G 1 volume).toReal * (eLpNorm G ∞ volume).toReal) := by
      have h1 := ENNReal.toReal_mono hprod_ne hinterp
      rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
        show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
        ← Real.sqrt_mul ENNReal.toReal_nonneg] at h1
      exact h1
    have hsq_le : Real.sqrt ((eLpNorm G 1 volume).toReal * (eLpNorm G ∞ volume).toReal) ≤
        l1CapLinfNorm G := by
      rw [Real.sqrt_le_iff]; refine ⟨hGN, ?_⟩
      rw [l1CapLinfNorm_def]
      nlinarith [sq_nonneg ((eLpNorm G 1 volume).toReal - (eLpNorm G ∞ volume).toReal)]
    have hG2_le := hF2_le_G2.trans (hG2_sqrt.trans hsq_le)
    rw [le_div_iff₀ (by linarith)]
    have h1 : 1 + τ ≤ 2 := by linarith
    have hC1 : 4 * Real.pi * 1 ≤ l1CapLinfTwoConst c := by
      rw [l1CapLinfTwoConst]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    calc 2 * Real.pi * (eLpNorm F 2 volume).toReal * (1 + τ)
        ≤ 2 * Real.pi * l1CapLinfNorm G * 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hG2_le (by positivity)) h1 (by linarith)
            (by positivity)
      _ = 4 * Real.pi * 1 * l1CapLinfNorm G := by ring
      _ ≤ l1CapLinfTwoConst c * l1CapLinfNorm G := mul_le_mul_of_nonneg_right hC1 hGN
  · have hτpos : 0 < τ := zero_lt_one.trans hgt
    let Minf : ℝ := (eLpNorm G ∞ volume).toReal
    have hMinf_nn : 0 ≤ Minf := ENNReal.toReal_nonneg
    have hMinf_le : Minf ≤ l1CapLinfNorm G := by
      rw [l1CapLinfNorm_def]; exact le_add_of_nonneg_left ENNReal.toReal_nonneg
    have hae : ∀ᵐ ξ ∂volume, ‖F ξ‖ ≤ ‖(Minf • fun ν : Plane ↦ Real.exp (-c * ‖τ • ν‖)) ξ‖ := by
      filter_upwards [ae_le_eLpNormEssSup (f := G) (μ := volume)] with ξ hξ
      have hGξ : ‖G ξ‖ ≤ Minf := by
        have := ENNReal.toReal_mono hGinf.eLpNorm_lt_top.ne
          (hξ.trans (eLpNormEssSup_le_eLpNorm_top))
        rwa [eNorm_eq_nnNorm, ENNReal.coe_toReal, coe_nnNorm] at this
      have hexp : Real.exp (-c * ‖ξ‖ * τ) = Real.exp (-c * ‖τ • ξ‖) := by
        rw [norm_smul, Real.norm_of_nonneg hτpos.le]; congr 1; ring
      change ‖F ξ‖ ≤ ‖Minf * Real.exp (-c * ‖τ • ξ‖)‖
      rw [Real.norm_of_nonneg (mul_nonneg hMinf_nn (Real.exp_pos _).le), ← hexp]
      exact (hbd ξ).trans
        ((mul_le_mul_of_nonneg_left hGξ (Real.exp_pos _).le).trans_eq (mul_comm _ _))
    have hmem_exp : MemLp (fun η : Plane ↦ Real.exp (-c * ‖η‖)) 2 volume :=
      memLp_two_exp_neg_mul_norm hc
    have hscale : eLpNorm (fun ν : Plane ↦ Real.exp (-c * ‖τ • ν‖)) 2 volume =
        ENNReal.ofReal τ⁻¹ * eLpNorm (fun η : Plane ↦ Real.exp (-c * ‖η‖)) 2 volume := by
      have hs := Measure.eLpNorm_comp_inv_smul (volume : Measure Plane)
        (fun η : Plane ↦ Real.exp (-c * ‖η‖)) (inv_ne_zero hτpos.ne') 2
      simp only [inv_inv, finrank_euclideanSpace_fin, Nat.cast_ofNat, ENNReal.toReal_ofNat,
        abs_of_pos (inv_pos.mpr hτpos)] at hs
      rw [div_self two_ne_zero, Real.rpow_one] at hs; exact hs
    have h_eLp_le : (eLpNorm F 2 volume).toReal ≤
        Minf * τ⁻¹ * (eLpNorm (fun η : Plane ↦ Real.exp (-c * ‖η‖)) 2 volume).toReal := by
      have hm_rhs : eLpNorm (Minf • fun ν : Plane ↦ Real.exp (-c * ‖τ • ν‖)) 2 volume < ⊤ := by
        rw [eLpNorm_const_smul, hscale]
        exact ENNReal.mul_lt_top (by simp)
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmem_exp.eLpNorm_lt_top)
      refine (ENNReal.toReal_mono hm_rhs.ne (eLpNorm_mono_ae hFm hae)).trans_eq ?_
      rw [eLpNorm_const_smul, hscale, ENNReal.toReal_mul, ENNReal.toReal_mul,
        Real.eNorm_eq_ofReal hMinf_nn, ENNReal.toReal_ofReal hMinf_nn,
        ENNReal.toReal_ofReal (inv_nonneg.mpr hτpos.le)]
      ring
    let E2 := (eLpNorm (fun η : Plane ↦ Real.exp (-c * ‖η‖)) 2 volume).toReal
    have hE2_le : E2 ≤ max 1 E2 := le_max_right _ _
    rw [le_div_iff₀ (by linarith)]
    have h1 : 1 + τ ≤ 2 * τ := by linarith
    calc 2 * Real.pi * (eLpNorm F 2 volume).toReal * (1 + τ)
        ≤ 2 * Real.pi * (Minf * τ⁻¹ * E2) * (2 * τ) := by gcongr
      _ = 4 * Real.pi * E2 * Minf * (τ⁻¹ * τ) := by ring
      _ = 4 * Real.pi * E2 * Minf := by rw [inv_mul_cancel₀ hτpos.ne', mul_one]
      _ ≤ 4 * Real.pi * max 1 E2 * l1CapLinfNorm G := by gcongr
      _ = l1CapLinfTwoConst c * l1CapLinfNorm G := by rfl

/-- Exact equality between `l1CapLinfNorm (fourierHatGrad φ)` and
`l1CapLinfNorm (fun ξ ↦ ‖ξ‖ * ‖fourierHatReal φ ξ‖)`. -/
theorem l1CapLinfNorm_fourierHatGrad_eq {φ : Plane → ℝ} (hφ : Integrable φ volume)
    (hdφ : Differentiable ℝ φ) (hφ' : Integrable (fderiv ℝ φ) volume) :
    l1CapLinfNorm (fourierHatGrad φ) =
      l1CapLinfNorm (fun ξ : Plane ↦ ‖ξ‖ * ‖fourierHatReal φ ξ‖) := by
  let g' : Plane → ComplexPlane := fun ξ ↦
    WithLp.toLp 2 (fun j : Fin 2 ↦ fourierHatReal (fun x ↦ gradient φ x j) ξ)
  have hg' : fourierHatGrad φ = g' := funext fun ξ ↦ PiLp.ext fun j ↦
    fourierHatGrad_apply_coord φ ξ j
  have hnorm : (fun ξ : Plane ↦ ‖g' ξ‖) =
      fun ξ : Plane ↦ ‖ξ‖ * ‖fourierHatReal φ ξ‖ := by
    ext ξ; rw [← hg']; exact norm_fourierHatGrad_eq hφ hdφ hφ' ξ
  have hm_j (j : Fin 2) : Integrable (fun x ↦ gradient φ x j) volume := by
    rcases fin2_cases j with rfl | rfl
    · have hp0 : (fun x ↦ gradient φ x 0) = partialX φ := funext (gradient_coord_zero φ)
      rw [hp0, partialX_def]; exact (ContinuousLinearMap.apply ℝ ℝ e1Plane).integrable_comp hφ'
    · have hp1 : (fun x ↦ gradient φ x 1) = partialY φ := funext (gradient_coord_one φ)
      rw [hp1, partialY_def]; exact (ContinuousLinearMap.apply ℝ ℝ e2Plane).integrable_comp hφ'
  have hm1 : AEStronglyMeasurable g' volume :=
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
      continuous_fourierHatReal (hm_j j))).aestronglyMeasurable
  have hm2 : AEStronglyMeasurable (fun ξ : Plane ↦ ‖ξ‖ * ‖fourierHatReal φ ξ‖) volume := by
    rw [← hnorm]; exact hm1.norm
  have h1 : eLpNorm g' 1 volume =
      eLpNorm (fun ξ : Plane ↦ ‖ξ‖ * ‖fourierHatReal φ ξ‖) 1 volume := by
    rw [← eLpNorm_norm _ hm1, ← eLpNorm_norm _ hm2]; congr 1; ext ξ
    rw [Real.norm_of_nonneg (by positivity), congrFun hnorm ξ]
  have hinf : eLpNorm g' ∞ volume =
      eLpNorm (fun ξ : Plane ↦ ‖ξ‖ * ‖fourierHatReal φ ξ‖) ∞ volume := by
    rw [← eLpNorm_norm _ hm1, ← eLpNorm_norm _ hm2]; congr 1; ext ξ
    rw [Real.norm_of_nonneg (by positivity), congrFun hnorm ξ]
  rw [hg', l1CapLinfNorm_def, l1CapLinfNorm_def, h1, hinf]

/-- Split forward-backward $L^1 \cap L^\infty$ algebraic decay in $L^2(\mathbb{R}^2)$ and
$L^\infty(\mathbb{R}^2)$ via dominated indicator decomposition. -/
theorem l1CapLinf_split_decay_bounds {c t₁ t₂ K : ℝ} (hc : 0 < c) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (hK : 0 ≤ K) {F G₁ G₂ : Plane → ℂ} (hFm : AEStronglyMeasurable F volume)
    (hG₁1 : MemLp G₁ 1 volume) (hG₁inf : MemLp G₁ ∞ volume)
    (hG₂1 : MemLp G₂ 1 volume) (hG₂inf : MemLp G₂ ∞ volume)
    (hbd : ∀ ξ : Plane, ‖F ξ‖ ≤ K * (Real.exp (-c * ‖ξ‖ * t₁) * ‖G₁ ξ‖ +
      Real.exp (-c * ‖ξ‖ * t₂) * ‖G₂ ξ‖)) :
    Integrable F volume ∧ MemLp (fourierInvHatReal F) 2 volume ∧
    MemLp (fourierInvHatReal F) ∞ volume ∧
    lpTwoNorm (fourierInvHatReal F) ≤ 2 * K * l1CapLinfTwoConst c *
      (l1CapLinfNorm G₁ / (1 + t₁) + l1CapLinfNorm G₂ / (1 + t₂)) ∧
    lpInfNorm (fourierInvHatReal F) ≤ 8 * K * l1CapLinfInfConst c *
      (l1CapLinfNorm G₁ / (1 + t₁) ^ 2 + l1CapLinfNorm G₂ / (1 + t₂) ^ 2) := by
  let w₁ : Plane → ℝ := fun ξ ↦ Real.exp (-c * ‖ξ‖ * t₁) * ‖G₁ ξ‖
  let w₂ : Plane → ℝ := fun ξ ↦ Real.exp (-c * ‖ξ‖ * t₂) * ‖G₂ ξ‖
  have hm₁ : AEStronglyMeasurable w₁ volume :=
    ((Real.continuous_exp.comp (by fun_prop)).aestronglyMeasurable.mul
      hG₁1.aestronglyMeasurable.norm)
  have hm₂ : AEStronglyMeasurable w₂ volume :=
    ((Real.continuous_exp.comp (by fun_prop)).aestronglyMeasurable.mul
      hG₂1.aestronglyMeasurable.norm)
  let S : Set Plane := {ξ | w₂ ξ ≤ w₁ ξ}
  have hS : NullMeasurableSet S volume := hm₂.nullMeasurableSet_le hm₁
  let F₁ : Plane → ℂ := S.indicator F
  let F₂ : Plane → ℂ := Sᶜ.indicator F
  have hF₁m : AEStronglyMeasurable F₁ volume := hFm.indicator₀ hS
  have hF₂m : AEStronglyMeasurable F₂ volume := hFm.indicator₀ hS.compl
  have hbd₁ : ∀ ξ : Plane, ‖F₁ ξ‖ ≤ Real.exp (-c * ‖ξ‖ * t₁) * (2 * K * ‖G₁ ξ‖) := fun ξ ↦ by
    by_cases hξ : ξ ∈ S
    · change ‖S.indicator F ξ‖ ≤ _
      rw [Set.indicator_of_mem hξ]
      have hw : w₂ ξ ≤ w₁ ξ := hξ
      dsimp only [w₁, w₂] at hw
      have hle : Real.exp (-c * ‖ξ‖ * t₁) * ‖G₁ ξ‖ + Real.exp (-c * ‖ξ‖ * t₂) * ‖G₂ ξ‖ ≤
          2 * (Real.exp (-c * ‖ξ‖ * t₁) * ‖G₁ ξ‖) := by linarith
      exact ((hbd ξ).trans (mul_le_mul_of_nonneg_left hle hK)).trans_eq (by ring)
    · change ‖S.indicator F ξ‖ ≤ _; rw [Set.indicator_of_notMem hξ, norm_zero]; positivity
  have hbd₂ : ∀ ξ : Plane, ‖F₂ ξ‖ ≤ Real.exp (-c * ‖ξ‖ * t₂) * (2 * K * ‖G₂ ξ‖) := fun ξ ↦ by
    by_cases hξ : ξ ∈ Sᶜ
    · change ‖Sᶜ.indicator F ξ‖ ≤ _; rw [Set.indicator_of_mem hξ]
      have hw : w₁ ξ ≤ w₂ ξ := (lt_of_not_ge (Set.mem_compl_iff S ξ |>.mp hξ)).le
      dsimp only [w₁, w₂] at hw
      have hle : Real.exp (-c * ‖ξ‖ * t₁) * ‖G₁ ξ‖ + Real.exp (-c * ‖ξ‖ * t₂) * ‖G₂ ξ‖ ≤
          2 * (Real.exp (-c * ‖ξ‖ * t₂) * ‖G₂ ξ‖) := by linarith
      exact ((hbd ξ).trans (mul_le_mul_of_nonneg_left hle hK)).trans_eq (by ring)
    · change ‖Sᶜ.indicator F ξ‖ ≤ _; rw [Set.indicator_of_notMem hξ, norm_zero]; positivity
  let cG₁ : Plane → ℂ := ((2 * K : ℝ) : ℂ) • G₁
  let cG₂ : Plane → ℂ := ((2 * K : ℝ) : ℂ) • G₂
  have hcG_norm (G : Plane → ℂ) (ξ : Plane) : ‖((2 * K : ℝ) : ℂ) • G ξ‖ = 2 * K * ‖G ξ‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hbd₁' : ∀ ξ : Plane, ‖F₁ ξ‖ ≤ Real.exp (-c * ‖ξ‖ * t₁) * ‖cG₁ ξ‖ := fun ξ ↦ by
    change ‖F₁ ξ‖ ≤ Real.exp (-c * ‖ξ‖ * t₁) * ‖((2 * K : ℝ) : ℂ) • G₁ ξ‖
    rw [hcG_norm]; exact hbd₁ ξ
  have hbd₂' : ∀ ξ : Plane, ‖F₂ ξ‖ ≤ Real.exp (-c * ‖ξ‖ * t₂) * ‖cG₂ ξ‖ := fun ξ ↦ by
    change ‖F₂ ξ‖ ≤ Real.exp (-c * ‖ξ‖ * t₂) * ‖((2 * K : ℝ) : ℂ) • G₂ ξ‖
    rw [hcG_norm]; exact hbd₂ ξ
  have hcG₁1 : MemLp cG₁ 1 volume := hG₁1.const_smul ((2 * K : ℝ) : ℂ)
  have hcG₁inf : MemLp cG₁ ∞ volume := hG₁inf.const_smul ((2 * K : ℝ) : ℂ)
  have hcG₂1 : MemLp cG₂ 1 volume := hG₂1.const_smul ((2 * K : ℝ) : ℂ)
  have hcG₂inf : MemLp cG₂ ∞ volume := hG₂inf.const_smul ((2 * K : ℝ) : ℂ)
  have hF₁_int := integrable_of_exp_l1 hc ht₁ hF₁m hcG₁1 hbd₁'
  have hF₂_int := integrable_of_exp_l1 hc ht₂ hF₂m hcG₂1 hbd₂'
  have hF_sum : F₁ + F₂ = F := Set.indicator_self_add_compl S F
  have hF_int : Integrable F volume := hF_sum ▸ hF₁_int.add hF₂_int
  have hF₁2 : MemLp F₁ 2 volume :=
    MemLp.mono (MemLp.of_le_of_le hcG₁1 hcG₁inf one_ne_zero (by norm_num) le_top) hF₁m
      (Eventually.of_forall fun ξ ↦ (hbd₁' ξ).trans (mul_le_of_le_one_left (norm_nonneg _)
        (exp_neg_mul_le_one hc.le (norm_nonneg ξ) ht₁)))
  have hF₂2 : MemLp F₂ 2 volume :=
    MemLp.mono (MemLp.of_le_of_le hcG₂1 hcG₂inf one_ne_zero (by norm_num) le_top) hF₂m
      (Eventually.of_forall fun ξ ↦ (hbd₂' ξ).trans (mul_le_of_le_one_left (norm_nonneg _)
        (exp_neg_mul_le_one hc.le (norm_nonneg ξ) ht₂)))
  have hre_meas {H : Plane → ℂ} (hH : Integrable H volume) :
      AEStronglyMeasurable (fourierInvHatReal H) volume :=
    ((Complex.reCLM.continuous.comp (continuous_fourierInvHat hH)).aestronglyMeasurable).congr
      (Eventually.of_forall fun x ↦ (fourierInvHatReal_apply H x).symm)
  have hF2 : MemLp (fourierInvHatReal F) 2 volume := by
    have h2 : MemLp F 2 volume := hF_sum ▸ hF₁2.add hF₂2
    have hInv2 : MemLp (fourierInvHat F) 2 volume := memLp_iff.mpr <| by
      rw [eLpNorm_fourierInvHat_two hF_int h2]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h2.eLpNorm_lt_top
    exact MemLp.mono hInv2 (hre_meas hF_int) (Eventually.of_forall fun x ↦ by
      rw [fourierInvHatReal_apply, Real.norm_eq_abs]; exact Complex.abs_re_le_norm _)
  have hFinf : MemLp (fourierInvHatReal F) ∞ volume :=
    memLp_top_of_bound (hre_meas hF_int) (∫ ξ : Plane, ‖F ξ‖) (Eventually.of_forall fun x ↦ by
      rw [fourierInvHatReal_apply, Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans (norm_fourierInvHat_le x))
  have hlinf_smul (G : Plane → ℂ) (_hG1 : MemLp G 1 volume) (_hGinf : MemLp G ∞ volume) :
      l1CapLinfNorm (((2 * K : ℝ) : ℂ) • G) = 2 * K * l1CapLinfNorm G := by
    have hnn : (‖((2 * K : ℝ) : ℂ)‖ₑ).toReal = 2 * K := by
      rw [eNorm_eq_nnNorm, ENNReal.coe_toReal, coe_nnNorm, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    rw [l1CapLinfNorm_def, l1CapLinfNorm_def, eLpNorm_const_smul, eLpNorm_const_smul,
      ENNReal.toReal_mul, ENNReal.toReal_mul, hnn, mul_add]
  have hadd_eq :
      fourierInvHatReal F = fourierInvHatReal F₁ + fourierInvHatReal F₂ := funext fun x ↦ by
    rw [Pi.add_apply, ← hF_sum, fourierInvHatReal_add hF₁_int hF₂_int x]
  have htwo_le : lpTwoNorm (fourierInvHatReal F) ≤
      lpTwoNorm (fourierInvHat F₁) + lpTwoNorm (fourierInvHat F₂) := by
    rw [hadd_eq, lpTwoNorm_def]
    have h1 := (eLpNorm_add_le (f := fourierInvHatReal F₁) (g := fourierInvHatReal F₂)
      (μ := (volume : Measure Plane)) (by norm_num : (1 : ℝ≥0∞) ≤ 2))
    have ht1 : eLpNorm (fourierInvHat F₁) 2 volume < ⊤ := by
      rw [eLpNorm_fourierInvHat_two hF₁_int hF₁2]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF₁2.eLpNorm_lt_top
    have ht2 : eLpNorm (fourierInvHat F₂) 2 volume < ⊤ := by
      rw [eLpNorm_fourierInvHat_two hF₂_int hF₂2]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF₂2.eLpNorm_lt_top
    have hm_r {H : Plane → ℂ} (hH : Integrable H volume) :
        eLpNorm (fourierInvHatReal H) 2 volume ≤ eLpNorm (fourierInvHat H) 2 volume :=
      eLpNorm_mono (hre_meas hH) fun x ↦ by
        rw [fourierInvHatReal_apply, Real.norm_eq_abs]; exact Complex.abs_re_le_norm _
    have hsum := h1.trans (add_le_add (hm_r hF₁_int) (hm_r hF₂_int))
    rw [lpTwoNorm_def, lpTwoNorm_def]
    exact (ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨ht1, ht2⟩).ne hsum).trans_eq
      (ENNReal.toReal_add ht1.ne ht2.ne)
  have hinf_le : lpInfNorm (fourierInvHatReal F) ≤
      lpInfNorm (fourierInvHat F₁) + lpInfNorm (fourierInvHat F₂) := by
    rw [hadd_eq, lpInfNorm_def]
    have h1 := eLpNorm_add_le (f := fourierInvHatReal F₁) (g := fourierInvHatReal F₂)
      (μ := (volume : Measure Plane)) le_top
    have ht1 : eLpNorm (fourierInvHat F₁) ∞ volume < ⊤ := by
      rw [eLpNorm_exponent_top (continuous_fourierInvHat hF₁_int).aestronglyMeasurable]
      exact eLpNormEssSup_lt_top_of_ae_bound (Eventually.of_forall fun x ↦
        (norm_fourierInvHat_le x).trans (le_abs_self _))
    have ht2 : eLpNorm (fourierInvHat F₂) ∞ volume < ⊤ := by
      rw [eLpNorm_exponent_top (continuous_fourierInvHat hF₂_int).aestronglyMeasurable]
      exact eLpNormEssSup_lt_top_of_ae_bound (Eventually.of_forall fun x ↦
        (norm_fourierInvHat_le x).trans (le_abs_self _))
    have hm_r {H : Plane → ℂ} (hH : Integrable H volume) :
        eLpNorm (fourierInvHatReal H) ∞ volume ≤ eLpNorm (fourierInvHat H) ∞ volume :=
      eLpNorm_mono (hre_meas hH) fun x ↦ by
        rw [fourierInvHatReal_apply, Real.norm_eq_abs]; exact Complex.abs_re_le_norm _
    have hsum := h1.trans (add_le_add (hm_r hF₁_int) (hm_r hF₂_int))
    rw [lpInfNorm_def, lpInfNorm_def]
    exact (ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨ht1, ht2⟩).ne hsum).trans_eq
      (ENNReal.toReal_add ht1.ne ht2.ne)
  have ht_b1 := lpTwoNorm_fourierInvHat_le_of_l1CapLinf hc ht₁ hF₁m hcG₁1 hcG₁inf hbd₁'
  have ht_b2 := lpTwoNorm_fourierInvHat_le_of_l1CapLinf hc ht₂ hF₂m hcG₂1 hcG₂inf hbd₂'
  have hi_b1 := lpInfNorm_fourierInvHat_le_of_l1CapLinf hc ht₁ hF₁m hcG₁1 hcG₁inf hbd₁'
  have hi_b2 := lpInfNorm_fourierInvHat_le_of_l1CapLinf hc ht₂ hF₂m hcG₂1 hcG₂inf hbd₂'
  rw [hlinf_smul G₁ hG₁1 hG₁inf] at ht_b1 hi_b1
  rw [hlinf_smul G₂ hG₂1 hG₂inf] at ht_b2 hi_b2
  refine ⟨hF_int, hF2, hFinf, ?_, ?_⟩
  · exact htwo_le.trans ((add_le_add ht_b1 ht_b2).trans_eq (by ring))
  · exact hinf_le.trans ((add_le_add hi_b1 hi_b2).trans_eq (by ring))

end Papers.arxiv_2310_06449
