module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter H. Baxendale, "Lyapunov exponents and
   shear-induced chaos for a Hopf bifurcation with additive noise", arXiv:2312.03962,
   https://arxiv.org/abs/2312.03962, DOI: https://doi.org/10.1007/s00440-024-01301-4. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03962.ShearSecondAdjoint

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Papers.arxiv_2312_03962.ImkellerThreshold
import Papers.arxiv_2312_03962.RadialConcentration

/-!
# Chemnitz–Engel Second-Step Adjoint Estimates

Formalizes the Imkeller–Lederer second-step adjoint estimates in the Chemnitz–Engel scaling regime
`b σ ∈ D` as `σ → 0` (`arXiv:2312.03962`, Section 8): Lemma `\ref{lem Phi zeta}`, Proposition
`\ref{prop Phi CE}`, and the uniform integral estimate of Theorem `\ref{thm CE unif}`.

## Main declarations
- `Papers.«arxiv-2312.03962».abs_integral_sub_imkellerPhiPolar_le`,
  `Papers.«arxiv-2312.03962».exists_sigma0_abs_integral_imkellerPhiPolar_sub_imkellerPsi_lt`,
  `Papers.«arxiv-2312.03962».exists_sigma0_abs_integral_hopfQ_sub_two_mul_imkellerPsi_lt`.

## Source correspondence
- `StocHopf_Bax.tex`, Section 8: Lemma `\ref{lem Phi zeta}`,
  Proposition `\ref{prop Phi CE}`, and Theorem `\ref{thm CE unif}` (proof kernel).

-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff

namespace Papers.arxiv_2312_03962

private lemma mul_div_add_one_lt {K c ε x : ℝ} (hK : 0 ≤ K) (hc : 0 < c) (hε : 0 < ε)
    (hx : x ≤ ε / (c * (K + 1))) : K * x < ε / c := by
  have h1 : K * x ≤ K * (ε / (c * (K + 1))) := mul_le_mul_of_nonneg_left hx hK
  have h2 : K * (ε / (c * (K + 1))) = (ε / c) * (K / (K + 1)) := by field_simp
  have h3 : K / (K + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have h4 : (ε / c) * (K / (K + 1)) < ε / c := by
    simpa using mul_lt_mul_of_pos_left h3 (div_pos hε hc)
  linarith

private lemma rpow_one_third_le_of_le_pow_three {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a ≤ b ^ 3) : a ^ ((1 : ℝ) / 3) ≤ b := by
  have hrp := Real.rpow_le_rpow ha hab (by positivity : (0 : ℝ) ≤ 1 / 3)
  rwa [← Real.rpow_natCast b 3, ← Real.rpow_mul hb,
    show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at hrp

/-! ### Part 5: Chemnitz–Engel estimates (`\ref{lem Phi zeta}`, `\ref{prop Phi CE}`) -/

/-- Radial-concentration reduction to `imkellerPhiPolar` : for `0 < μ` , `0 < a` , `0 < b` ,
`0 < σ` , with
`ζ = b² σ² / (2 a μ²)`, any invariant probability measure `ν` with radial marginal
`radialMeasure μ a σ` satisfies
`|(2 b σ)^{2/3} ∫ r^{2/3} Φ_polar dν - 2 a ∫ r² W_polar dν - 2 μ ∫ Φ_{ζ,polar} dν| ≤
  (2 b σ)^{2/3} (2 σ² / a)^{1/6} + 2 a √(2 σ² / a)`. -/
theorem abs_integral_sub_imkellerPhiPolar_le {μ a b σ : ℝ} (hμ : 0 < μ) (ha : 0 < a)
    (hb : 0 < b) (hσ : 0 < σ) {ν : Measure (Set.Ioi (0 : ℝ) × AddCircle Real.pi)}
    (hν : IsHopfInvariantProbMeasure μ a b σ ν)
    (hfst : Measure.map Prod.fst ν = radialMeasure μ a σ) :
    let ζ : ℝ := b ^ 2 * σ ^ 2 / (2 * a * μ ^ 2)
    |(2 * b * σ) ^ ((2 : ℝ) / 3) * (∫ p, p.1.1 ^ ((2 : ℝ) / 3) * hopfShearPhiPolar b σ p ∂ν) -
        2 * a * (∫ p, p.1.1 ^ 2 * hopfShearWeightPolar b σ p ∂ν) -
        2 * μ * (∫ p, imkellerPhiPolar ζ b σ p ∂ν)| ≤
      (2 * b * σ) ^ ((2 : ℝ) / 3) * (2 * σ ^ 2 / a) ^ ((1 : ℝ) / 6) +
        2 * a * Real.sqrt (2 * σ ^ 2 / a) := by
  dsimp only
  let _ : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  let _ : IsProbabilityMeasure (radialMeasure μ a σ) := isProbabilityMeasure_radialMeasure μ ha hσ
  set ζ : ℝ := b ^ 2 * σ ^ 2 / (2 * a * μ ^ 2)
  have hζ_pos : 0 < ζ := by positivity
  have hPhi_int :=
    integrable_rpow_two_thirds_mul_hopfShearPhiPolar_of_map_fst hb hσ (Or.inl ha) hfst
  have hW_int := integrable_sq_mul_hopfShearWeightPolar_of_map_fst hb hσ (Or.inl ha) hfst
  have himk_int : Integrable (imkellerPhiPolar ζ b σ) ν := by
    refine (integrable_const (ζ ^ ((1 : ℝ) / 3) + 1)).mono'
      (continuous_imkellerPhiPolar ζ hb hσ).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs]; exact abs_imkellerPhiPolar_le hζ_pos.le b σ p
  let F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ := fun p ↦
    (2 * b * σ) ^ ((2 : ℝ) / 3) * (p.1.1 ^ ((2 : ℝ) / 3) * hopfShearPhiPolar b σ p) -
      2 * a * (p.1.1 ^ 2 * hopfShearWeightPolar b σ p) - 2 * μ * imkellerPhiPolar ζ b σ p
  have hF_int : Integrable F ν :=
    ((hPhi_int.const_mul _).sub (hW_int.const_mul (2 * a))).sub (himk_int.const_mul (2 * μ))
  have hlhs_eq : (∫ p, F p ∂ν) =
      (2 * b * σ) ^ ((2 : ℝ) / 3) * (∫ p, p.1.1 ^ ((2 : ℝ) / 3) * hopfShearPhiPolar b σ p ∂ν) -
        2 * a * (∫ p, p.1.1 ^ 2 * hopfShearWeightPolar b σ p ∂ν) -
        2 * μ * (∫ p, imkellerPhiPolar ζ b σ p ∂ν) := by
    have h1 := integral_sub ((hPhi_int.const_mul ((2 * b * σ) ^ ((2 : ℝ) / 3))).sub
      (hW_int.const_mul (2 * a))) (himk_int.const_mul (2 * μ))
    have h2 := integral_sub (hPhi_int.const_mul ((2 * b * σ) ^ ((2 : ℝ) / 3)))
      (hW_int.const_mul (2 * a))
    simp only [Pi.sub_apply, integral_const_mul] at h1 h2
    dsimp only [F]; linarith
  have hζ_id :
      2 * μ * ζ ^ ((1 : ℝ) / 3) = (2 * b * σ) ^ ((2 : ℝ) / 3) * (μ / a) ^ ((1 : ℝ) / 3) := by
    have h1 : (ζ ^ ((1 : ℝ) / 3)) ^ 3 = ζ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hζ_pos.le]; norm_num
    have h2 : ((2 * b * σ) ^ ((2 : ℝ) / 3)) ^ 3 = (2 * b * σ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have h3 : ((μ / a) ^ ((1 : ℝ) / 3)) ^ 3 = μ / a := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have hpow : (2 * μ * ζ ^ ((1 : ℝ) / 3)) ^ 3 =
        ((2 * b * σ) ^ ((2 : ℝ) / 3) * (μ / a) ^ ((1 : ℝ) / 3)) ^ 3 := by
      rw [mul_pow, mul_pow, h1, mul_pow, h2, h3]; dsimp [ζ]; field_simp [ha.ne', hμ.ne']
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact (pow_lt_pow_left₀ h (by positivity) (by norm_num)).ne hpow
    · exact (pow_lt_pow_left₀ h (by positivity) (by norm_num)).ne hpow.symm
  have hd1_rad : Integrable (fun r : Set.Ioi (0 : ℝ) ↦
      |r.1 ^ ((2 : ℝ) / 3) - (μ / a) ^ ((1 : ℝ) / 3)|) (radialMeasure μ a σ) :=
    ((integrable_rpow_radialMeasure μ ha hσ (by norm_num)).sub (integrable_const _)).abs
  have hd2_rad : Integrable (fun r : Set.Ioi (0 : ℝ) ↦ |r.1 ^ 2 - μ / a|) (radialMeasure μ a σ) :=
    ((integrable_sq_radialMeasure μ ha hσ).sub (integrable_const _)).abs
  let dom : Set.Ioi (0 : ℝ) → ℝ := fun r ↦
    (2 * b * σ) ^ ((2 : ℝ) / 3) * |r.1 ^ ((2 : ℝ) / 3) - (μ / a) ^ ((1 : ℝ) / 3)| +
      2 * a * |r.1 ^ 2 - μ / a|
  have hdom_int : Integrable dom (radialMeasure μ a σ) :=
    (hd1_rad.const_mul ((2 * b * σ) ^ ((2 : ℝ) / 3))).add (hd2_rad.const_mul (2 * a))
  have hmono : (∫ p, |F p| ∂ν) ≤ ∫ p, dom p.1 ∂ν := by
    refine integral_mono hF_int.abs (integrable_fst_of_map_fst hfst hdom_int) fun p ↦ ?_
    have hF_rw : F p = (2 * b * σ) ^ ((2 : ℝ) / 3) *
          (p.1.1 ^ ((2 : ℝ) / 3) - (μ / a) ^ ((1 : ℝ) / 3)) * hopfShearPhiPolar b σ p -
        2 * a * (p.1.1 ^ 2 - μ / a) * hopfShearWeightPolar b σ p := by
      dsimp only [F]; rw [imkellerPhiPolar_apply]
      have h_ma : 2 * μ = 2 * a * (μ / a) := by field_simp [ha.ne']
      have h_2mu : 2 * μ * (ζ ^ ((1 : ℝ) / 3) * hopfShearPhiPolar b σ p -
          hopfShearWeightPolar b σ p) =
          (2 * b * σ) ^ ((2 : ℝ) / 3) * (μ / a) ^ ((1 : ℝ) / 3) * hopfShearPhiPolar b σ p -
            2 * a * (μ / a) * hopfShearWeightPolar b σ p := by
        linear_combination hopfShearPhiPolar b σ p * hζ_id - hopfShearWeightPolar b σ p * h_ma
      linarith
    rw [hF_rw]
    have ht1 : |(2 * b * σ) ^ ((2 : ℝ) / 3) * (p.1.1 ^ ((2 : ℝ) / 3) - (μ / a) ^ ((1 : ℝ) / 3)) *
          hopfShearPhiPolar b σ p| ≤
        (2 * b * σ) ^ ((2 : ℝ) / 3) * |p.1.1 ^ ((2 : ℝ) / 3) - (μ / a) ^ ((1 : ℝ) / 3)| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      exact mul_le_of_le_one_right (by positivity) (abs_hopfShearPhiPolar_le_one b σ p)
    have ht2 : |2 * a * (p.1.1 ^ 2 - μ / a) * hopfShearWeightPolar b σ p| ≤
        2 * a * |p.1.1 ^ 2 - μ / a| := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * a),
        abs_of_nonneg (hopfShearWeightPolar_nonneg b σ p)]
      exact mul_le_of_le_one_right (by positivity) (hopfShearWeightPolar_le_one b σ p)
    exact (abs_sub _ _).trans (add_le_add ht1 ht2)
  have hrhs_eq : (∫ p, dom p.1 ∂ν) =
      (2 * b * σ) ^ ((2 : ℝ) / 3) *
          (∫ r : Set.Ioi (0 : ℝ),
              |r.1 ^ ((2 : ℝ) / 3) - (μ / a) ^ ((1 : ℝ) / 3)| ∂(radialMeasure μ a σ)) +
        2 * a * (∫ r : Set.Ioi (0 : ℝ), |r.1 ^ 2 - μ / a| ∂(radialMeasure μ a σ)) := by
    rw [integral_fst_of_map_fst hfst hdom_int]
    have ha1 :=
      integral_add (hd1_rad.const_mul ((2 * b * σ) ^ ((2 : ℝ) / 3))) (hd2_rad.const_mul (2 * a))
    simp only [integral_const_mul] at ha1; dsimp only [dom]; exact ha1
  have hconc1 := integral_abs_rpow_two_thirds_sub_radialMeasure_le hμ.le ha hσ
  have hconc2 := integral_abs_sq_sub_radialMeasure_le hμ.le ha hσ
  rw [← hlhs_eq]
  exact (abs_integral_le_integral_abs).trans (hmono.trans (hrhs_eq ▸ by gcongr))

private lemma imkellerCE_band_bound {μ a m_D M_D K b σ : ℝ} {D₁ : Set ℝ}
    (hμ : 0 < μ) (ha : 0 < a) (hmD_pos : 0 < m_D) (hmD_le : m_D ≤ b * σ) (hMD_le : b * σ ≤ M_D)
    (hK_nn : 0 ≤ K) (hb : 0 < b) (hσ : 0 < σ) (hσ_le_one : σ ≤ 1)
    {h : ℝ → ℝ} {G G_tilde : ℝ → ℝ → ℝ}
    (hh_cd : ContDiff ℝ ∞ h) (hGt_cd : ContDiff ℝ ∞ (G_tilde (b ^ 2 * σ ^ 2 / (2 * a * μ ^ 2))))
    (hGt_per : Function.Periodic (G_tilde (b ^ 2 * σ ^ 2 / (2 * a * μ ^ 2))) Real.pi)
    (hG_link : ∀ θ, Real.cos θ ≠ 0 → G_tilde (b ^ 2 * σ ^ 2 / (2 * a * μ ^ 2)) θ =
      G (b ^ 2 * σ ^ 2 / (2 * a * μ ^ 2)) (Real.tan θ))
    (hG_ode : ∀ w, imkellerM3 (b ^ 2 * σ ^ 2 / (2 * a * μ ^ 2))
      (G (b ^ 2 * σ ^ 2 / (2 * a * μ ^ 2))) w = imkellerPhi (b ^ 2 * σ ^ 2 / (2 * a * μ ^ 2)) w -
        imkellerPsi (b ^ 2 * σ ^ 2 / (2 * a * μ ^ 2)))
    (hζ_mem : b ^ 2 * σ ^ 2 / (2 * a * μ ^ 2) ∈ D₁) (hK_bd : ∀ ζ ∈ D₁, ∀ r > 0, ∀ w,
      |ceM4 (fun r' w' ↦ h r' * G ζ w') r w| ≤ K ∧ |ceM5 (fun r' w' ↦ h r' * G ζ w') r w| ≤ K ∧
        |ceM6 (fun r' w' ↦ h r' * G ζ w') r w| ≤ K ∧ |ceM7 (fun r' w' ↦ h r' * G ζ w') r w| ≤ K)
    {ν : Measure (Set.Ioi (0 : ℝ) × AddCircle Real.pi)} (hν : IsHopfInvariantProbMeasure μ a b σ ν)
    (hfst : Measure.map Prod.fst ν = radialMeasure μ a σ)
    (hφ_smooth : IsHopfSmooth 2
      (hopfShearCutoffMul b σ h (G_tilde (b ^ 2 * σ ^ 2 / (2 * a * μ ^ 2))) hGt_per))
    (hφ_supp : HasCompactSupport
      (hopfShearCutoffMul b σ h (G_tilde (b ^ 2 * σ ^ 2 / (2 * a * μ ^ 2))) hGt_per))
    (hh_sub_int : Integrable (fun p : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦
      h p.1.1 * (imkellerPhiPolar (b ^ 2 * σ ^ 2 / (2 * a * μ ^ 2)) b σ p -
        imkellerPsi (b ^ 2 * σ ^ 2 / (2 * a * μ ^ 2)))) ν) :
    |∫ p, h p.1.1 * (imkellerPhiPolar (b ^ 2 * σ ^ 2 / (2 * a * μ ^ 2)) b σ p -
        imkellerPsi (b ^ 2 * σ ^ 2 / (2 * a * μ ^ 2))) ∂ν| ≤
      (K / (2 * μ)) * ((2 * M_D) ^ ((2 : ℝ) / 3) * (2 / a) ^ ((1 : ℝ) / 6) +
        a * Real.sqrt (2 / a) + 1 + 1 / (2 * m_D) ^ ((2 : ℝ) / 3)) * σ ^ ((1 : ℝ) / 3) := by
  let _ : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  let _ : IsProbabilityMeasure (radialMeasure μ a σ) := isProbabilityMeasure_radialMeasure μ ha hσ
  set ζ := b ^ 2 * σ ^ 2 / (2 * a * μ ^ 2)
  set r₀ := Real.sqrt (μ / a)
  have hr₀_sq : r₀ ^ 2 = μ / a := Real.sq_sqrt (by positivity)
  have hr₀_23 : r₀ ^ ((2 : ℝ) / 3) = (μ / a) ^ ((1 : ℝ) / 3) := by
    dsimp only [r₀]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; norm_num
  let φ := hopfShearCutoffMul b σ h (G_tilde ζ) hGt_per
  have hLφ_zero : ∫ p, hopfGenerator μ a b σ φ p ∂ν = 0 :=
    hν.integral_hopfGenerator_eq_zero hφ_smooth hφ_supp
  have hLφ_int : Integrable (hopfGenerator μ a b σ φ) ν :=
    (hφ_smooth.continuous_hopfGenerator μ a b σ).integrable_of_hasCompactSupport
      (HasCompactSupport.hopfGenerator μ a b σ hφ_supp)
  have hd1_rad : Integrable (fun r : Set.Ioi (0 : ℝ) ↦ |r.1 ^ ((2 : ℝ) / 3) - r₀ ^ ((2 : ℝ) / 3)|)
      (radialMeasure μ a σ) :=
    ((integrable_rpow_radialMeasure μ ha hσ (by norm_num)).sub (integrable_const _)).abs
  have hd2_rad : Integrable (fun r : Set.Ioi (0 : ℝ) ↦ |r.1 ^ 2 - r₀ ^ 2|) (radialMeasure μ a σ) :=
    ((integrable_sq_radialMeasure μ ha hσ).sub (integrable_const _)).abs
  let rem : Set.Ioi (0 : ℝ) → ℝ := fun r ↦
    K * ((2 * b * σ) ^ ((2 : ℝ) / 3) * |r.1 ^ ((2 : ℝ) / 3) - r₀ ^ ((2 : ℝ) / 3)| +
      a * |r.1 ^ 2 - r₀ ^ 2| + σ ^ 2 + σ ^ 4 / (2 * b * σ) ^ ((2 : ℝ) / 3))
  have hrem_rad_int : Integrable rem (radialMeasure μ a σ) :=
    (((hd1_rad.const_mul ((2 * b * σ) ^ ((2 : ℝ) / 3))).add (hd2_rad.const_mul a)).add
      (integrable_const (σ ^ 2 + σ ^ 4 / (2 * b * σ) ^ ((2 : ℝ) / 3)))).const_mul K
    |>.congr (ae_of_all _ fun r ↦ by simp only [Pi.add_apply]; dsimp only [rem]; ring)
  have h_pt_bd : ∀ p : Set.Ioi (0 : ℝ) × AddCircle Real.pi,
      |2 * μ * (h p.1.1 * (imkellerPhiPolar ζ b σ p - imkellerPsi ζ)) -
        hopfGenerator μ a b σ φ p| ≤ rem p.1 := by
    let f : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ := fun q ↦
      |2 * μ * (h q.1.1 * (imkellerPhiPolar ζ b σ q - imkellerPsi ζ)) -
        hopfGenerator μ a b σ φ q| - rem q.1
    have hr_cont : Continuous (fun q : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦ q.1.1) :=
      continuous_subtype_val.comp continuous_fst
    have hrem_cont : Continuous (fun q : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦ rem q.1) := by
      dsimp only [rem]
      have h1 : Continuous (fun q : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦ q.1.1 ^ ((2 : ℝ) / 3)) :=
        hr_cont.rpow_const fun _ ↦ Or.inr (by positivity)
      exact continuous_const.mul ((((continuous_const.mul (h1.sub continuous_const).abs).add
        (continuous_const.mul ((hr_cont.pow 2).sub continuous_const).abs)).add
          continuous_const).add continuous_const)
    have hf_cont : Continuous f :=
      ((((((hh_cd.continuous.comp hr_cont).mul
        ((continuous_imkellerPhiPolar ζ hb hσ).sub continuous_const)).const_mul (2 * μ)).sub
        (hφ_smooth.continuous_hopfGenerator μ a b σ)).abs).sub hrem_cont)
    refine fun p ↦ sub_nonpos.mp (hopf_le_zero_of_cos_ne_zero hf_cont (fun r θ hθ ↦ ?_) p)
    have hr : 0 < r.1 := r.2
    rw [show f (r, (θ : AddCircle Real.pi)) ≤ 0 ↔ _ from Iff.rfl, sub_nonpos,
      show r = (⟨r.1, hr⟩ : Set.Ioi (0 : ℝ)) from Subtype.ext rfl,
      hopfGenerator_hopfShearCutoffMul_mk_of_cos_ne_zero μ a hb hσ hr hθ
        (hh_cd.of_le (by simp)) (hGt_cd.of_le (by simp)) hGt_per hG_link,
      imkellerPhiPolar_mk_of_cos_ne_zero ζ hb hσ hr hθ]
    set w := Real.tan θ / hopfScaleA b σ r.1
    rw [shearM_eq_ce_decomp hμ ha hb hσ hr (fun r' w' ↦ h r' * G ζ w') w,
      imkellerM3_const_mul, hG_ode w]
    have hdiff_eq : 2 * μ * (h r.1 * (imkellerPhi ζ w - imkellerPsi ζ)) -
        (2 * μ * (h r.1 * (imkellerPhi ζ w - imkellerPsi ζ)) +
          (2 * b * σ) ^ ((2 : ℝ) / 3) * (r.1 ^ ((2 : ℝ) / 3) - r₀ ^ ((2 : ℝ) / 3)) *
            ceM4 (fun r' w' ↦ h r' * G ζ w') r.1 w +
          a * (r.1 ^ 2 - r₀ ^ 2) * ceM5 (fun r' w' ↦ h r' * G ζ w') r.1 w +
          σ ^ 2 * ceM6 (fun r' w' ↦ h r' * G ζ w') r.1 w +
          σ ^ 4 / (2 * b * σ) ^ ((2 : ℝ) / 3) * ceM7 (fun r' w' ↦ h r' * G ζ w') r.1 w) =
        -((2 * b * σ) ^ ((2 : ℝ) / 3) * (r.1 ^ ((2 : ℝ) / 3) - r₀ ^ ((2 : ℝ) / 3)) *
            ceM4 (fun r' w' ↦ h r' * G ζ w') r.1 w +
          a * (r.1 ^ 2 - r₀ ^ 2) * ceM5 (fun r' w' ↦ h r' * G ζ w') r.1 w +
          σ ^ 2 * ceM6 (fun r' w' ↦ h r' * G ζ w') r.1 w +
          σ ^ 4 / (2 * b * σ) ^ ((2 : ℝ) / 3) * ceM7 (fun r' w' ↦ h r' * G ζ w') r.1 w) := by
      ring
    obtain ⟨hc4, hc5, hc6, hc7⟩ := hK_bd ζ hζ_mem r.1 hr w
    rw [hdiff_eq, abs_neg]
    have t1 : |(2 * b * σ) ^ ((2 : ℝ) / 3) * (r.1 ^ ((2 : ℝ) / 3) - r₀ ^ ((2 : ℝ) / 3)) *
        ceM4 (fun r' w' ↦ h r' * G ζ w') r.1 w| ≤
        K * ((2 * b * σ) ^ ((2 : ℝ) / 3) * |r.1 ^ ((2 : ℝ) / 3) - r₀ ^ ((2 : ℝ) / 3)|) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      exact (mul_le_mul_of_nonneg_left hc4 (by positivity)).trans_eq (by ring)
    have t2 : |a * (r.1 ^ 2 - r₀ ^ 2) * ceM5 (fun r' w' ↦ h r' * G ζ w') r.1 w| ≤
        K * (a * |r.1 ^ 2 - r₀ ^ 2|) := by
      rw [abs_mul, abs_mul, abs_of_pos ha]
      exact (mul_le_mul_of_nonneg_left hc5 (by positivity)).trans_eq (by ring)
    have t3 : |σ ^ 2 * ceM6 (fun r' w' ↦ h r' * G ζ w') r.1 w| ≤ K * σ ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg σ)]
      exact (mul_le_mul_of_nonneg_left hc6 (by positivity)).trans_eq (by ring)
    have t4 : |σ ^ 4 / (2 * b * σ) ^ ((2 : ℝ) / 3) * ceM7 (fun r' w' ↦ h r' * G ζ w') r.1 w| ≤
        K * (σ ^ 4 / (2 * b * σ) ^ ((2 : ℝ) / 3)) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left hc7 (by positivity)).trans_eq (by ring)
    have htri := (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2)) t3)) t4)
    dsimp only [rem]; linarith
  have heq_mul : (2 * μ) * ∫ p, h p.1.1 * (imkellerPhiPolar ζ b σ p - imkellerPsi ζ) ∂ν =
      ∫ p, (2 * μ * (h p.1.1 * (imkellerPhiPolar ζ b σ p - imkellerPsi ζ)) -
        hopfGenerator μ a b σ φ p) ∂ν := by
    rw [integral_sub (hh_sub_int.const_mul (2 * μ)) hLφ_int, hLφ_zero, sub_zero, integral_const_mul]
  have h_int_mono : |∫ p, (2 * μ * (h p.1.1 * (imkellerPhiPolar ζ b σ p - imkellerPsi ζ)) -
        hopfGenerator μ a b σ φ p) ∂ν| ≤ ∫ p, rem p.1 ∂ν :=
    (abs_integral_le_integral_abs).trans (integral_mono
      ((hh_sub_int.const_mul (2 * μ)).sub hLφ_int).abs
      (integrable_fst_of_map_fst hfst hrem_rad_int) h_pt_bd)
  rw [← heq_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * μ)] at h_int_mono
  have hrem_eq : (∫ p, rem p.1 ∂ν) =
      K * ((2 * b * σ) ^ ((2 : ℝ) / 3) *
          (∫ r : Set.Ioi (0 : ℝ),
            |r.1 ^ ((2 : ℝ) / 3) - r₀ ^ ((2 : ℝ) / 3)| ∂(radialMeasure μ a σ)) +
        a * (∫ r : Set.Ioi (0 : ℝ), |r.1 ^ 2 - r₀ ^ 2| ∂(radialMeasure μ a σ)) +
        (σ ^ 2 + σ ^ 4 / (2 * b * σ) ^ ((2 : ℝ) / 3))) := by
    rw [integral_fst_of_map_fst hfst hrem_rad_int]
    have heq_r : rem = fun r ↦ K * ((2 * b * σ) ^ ((2 : ℝ) / 3) *
        |r.1 ^ ((2 : ℝ) / 3) - r₀ ^ ((2 : ℝ) / 3)| + a * |r.1 ^ 2 - r₀ ^ 2| +
        (σ ^ 2 + σ ^ 4 / (2 * b * σ) ^ ((2 : ℝ) / 3))) := by
      ext r; dsimp only [rem]; ring
    rw [heq_r, integral_const_mul]; congr 1
    have ha1 := integral_add
      ((hd1_rad.const_mul ((2 * b * σ) ^ ((2 : ℝ) / 3))).add (hd2_rad.const_mul a))
      (integrable_const (σ ^ 2 + σ ^ 4 / (2 * b * σ) ^ ((2 : ℝ) / 3)))
    have ha2 := integral_add (hd1_rad.const_mul ((2 * b * σ) ^ ((2 : ℝ) / 3)))
      (hd2_rad.const_mul a)
    simp only [Pi.add_apply, integral_const_mul, integral_const, probReal_univ, one_smul] at ha1 ha2
    linarith
  have hconc1 : (∫ r : Set.Ioi (0 : ℝ),
        |r.1 ^ ((2 : ℝ) / 3) - r₀ ^ ((2 : ℝ) / 3)| ∂(radialMeasure μ a σ)) ≤
      (2 / a) ^ ((1 : ℝ) / 6) * σ ^ ((1 : ℝ) / 3) := by
    have h0 := integral_abs_rpow_two_thirds_sub_radialMeasure_le hμ.le ha hσ
    rw [← hr₀_23] at h0; refine h0.trans_eq ?_
    rw [show 2 * σ ^ 2 / a = (2 / a) * σ ^ 2 by ring, Real.mul_rpow (by positivity) (sq_nonneg σ),
      ← Real.rpow_natCast σ 2, ← Real.rpow_mul hσ.le]; norm_num
  have hconc2 : (∫ r : Set.Ioi (0 : ℝ), |r.1 ^ 2 - r₀ ^ 2| ∂(radialMeasure μ a σ)) ≤
      Real.sqrt (2 / a) * σ ^ ((1 : ℝ) / 3) := by
    have h0 := integral_abs_sq_sub_radialMeasure_le hμ.le ha hσ
    rw [← hr₀_sq] at h0
    have hsq_eq : Real.sqrt (2 * σ ^ 2 / a) = Real.sqrt (2 / a) * σ := by
      rw [show 2 * σ ^ 2 / a = (2 / a) * σ ^ 2 by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq hσ.le]
    have hσ_le_13 : σ ≤ σ ^ ((1 : ℝ) / 3) := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hσ hσ_le_one (by norm_num : (1 : ℝ) / 3 ≤ 1)
    exact h0.trans (hsq_eq ▸ mul_le_mul_of_nonneg_left hσ_le_13 (Real.sqrt_nonneg _))
  have hσ2_le : σ ^ 2 ≤ σ ^ ((1 : ℝ) / 3) := by
    simpa [Real.rpow_natCast] using
      Real.rpow_le_rpow_of_exponent_ge hσ hσ_le_one (by norm_num : (1 : ℝ) / 3 ≤ 2)
  have hσ4_le : σ ^ 4 ≤ σ ^ ((1 : ℝ) / 3) := by
    simpa [Real.rpow_natCast] using
      Real.rpow_le_rpow_of_exponent_ge hσ hσ_le_one (by norm_num : (1 : ℝ) / 3 ≤ 4)
  have hbs_hi : (2 * b * σ) ^ ((2 : ℝ) / 3) ≤ (2 * M_D) ^ ((2 : ℝ) / 3) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
  have hbs_lo : (2 * m_D) ^ ((2 : ℝ) / 3) ≤ (2 * b * σ) ^ ((2 : ℝ) / 3) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
  have hrem_le : (∫ p, rem p.1 ∂ν) ≤
      K * ((2 * M_D) ^ ((2 : ℝ) / 3) * (2 / a) ^ ((1 : ℝ) / 6) +
        a * Real.sqrt (2 / a) + 1 + 1 / (2 * m_D) ^ ((2 : ℝ) / 3)) * σ ^ ((1 : ℝ) / 3) := by
    rw [hrem_eq]
    have t1 : (2 * b * σ) ^ ((2 : ℝ) / 3) *
        (∫ r : Set.Ioi (0 : ℝ), |r.1 ^ ((2 : ℝ) / 3) - r₀ ^ ((2 : ℝ) / 3)| ∂(radialMeasure μ a σ)) ≤
        (2 * M_D) ^ ((2 : ℝ) / 3) * ((2 / a) ^ ((1 : ℝ) / 6) * σ ^ ((1 : ℝ) / 3)) :=
      mul_le_mul hbs_hi hconc1 (integral_nonneg fun _ ↦ abs_nonneg _)
        (Real.rpow_nonneg (by linarith) _)
    have t2 : a * (∫ r : Set.Ioi (0 : ℝ), |r.1 ^ 2 - r₀ ^ 2| ∂(radialMeasure μ a σ)) ≤
        a * (Real.sqrt (2 / a) * σ ^ ((1 : ℝ) / 3)) :=
      mul_le_mul_of_nonneg_left hconc2 ha.le
    have t3 : σ ^ 4 / (2 * b * σ) ^ ((2 : ℝ) / 3) ≤
        σ ^ ((1 : ℝ) / 3) / (2 * m_D) ^ ((2 : ℝ) / 3) :=
      div_le_div₀ (by positivity) hσ4_le (by positivity) hbs_lo
    have hsum_in : (2 * b * σ) ^ ((2 : ℝ) / 3) *
          (∫ r : Set.Ioi (0 : ℝ),
            |r.1 ^ ((2 : ℝ) / 3) - r₀ ^ ((2 : ℝ) / 3)| ∂(radialMeasure μ a σ)) +
        a * (∫ r : Set.Ioi (0 : ℝ), |r.1 ^ 2 - r₀ ^ 2| ∂(radialMeasure μ a σ)) +
        (σ ^ 2 + σ ^ 4 / (2 * b * σ) ^ ((2 : ℝ) / 3)) ≤
        ((2 * M_D) ^ ((2 : ℝ) / 3) * (2 / a) ^ ((1 : ℝ) / 6) +
          a * Real.sqrt (2 / a) + 1 + 1 / (2 * m_D) ^ ((2 : ℝ) / 3)) * σ ^ ((1 : ℝ) / 3) := by
      have hrhs : ((2 * M_D) ^ ((2 : ℝ) / 3) * (2 / a) ^ ((1 : ℝ) / 6) +
          a * Real.sqrt (2 / a) + 1 + 1 / (2 * m_D) ^ ((2 : ℝ) / 3)) * σ ^ ((1 : ℝ) / 3) =
          (2 * M_D) ^ ((2 : ℝ) / 3) * ((2 / a) ^ ((1 : ℝ) / 6) * σ ^ ((1 : ℝ) / 3)) +
            a * (Real.sqrt (2 / a) * σ ^ ((1 : ℝ) / 3)) + σ ^ ((1 : ℝ) / 3) +
            σ ^ ((1 : ℝ) / 3) / (2 * m_D) ^ ((2 : ℝ) / 3) := by ring
      rw [hrhs]; linarith
    exact (mul_le_mul_of_nonneg_left hsum_in hK_nn).trans_eq (by ring)
  exact ((le_div_iff₀' (by positivity : 0 < 2 * μ)).mpr (h_int_mono.trans hrem_le)).trans_eq
    (by ring)

private lemma imkellerCE_tail_bound {μ a s₁ s₂ M_ΦΨ c₃ c₄ b σ : ℝ} (ha : 0 < a) (hσ : 0 < σ)
    (hσ_le_one : σ ≤ 1) (hM_ΦΨ_nn : 0 ≤ M_ΦΨ) (hc₃_pos : 0 < c₃) (hc₄_pos : 0 < c₄)
    {h : ℝ → ℝ} (hh_01 : ∀ r, 0 ≤ h r ∧ h r ≤ 1) (hh_one : ∀ r ∈ Set.Icc s₁ s₂, h r = 1)
    (htail_exp : ∀ σ, 0 < σ → σ ≤ 1 →
      (∫ r : Set.Ioi (0 : ℝ) in {r | r.1 ∉ Set.Icc s₁ s₂}, (1 + r.1 ^ 2) ∂(radialMeasure μ a σ)) ≤
        c₃ * Real.exp (-c₄ / σ ^ 2))
    {ν : Measure (Set.Ioi (0 : ℝ) × AddCircle Real.pi)}
    (hfst : Measure.map Prod.fst ν = radialMeasure μ a σ)
    (himk_bd : ∀ p : Set.Ioi (0 : ℝ) × AddCircle Real.pi,
      |imkellerPhiPolar (b ^ 2 * σ ^ 2 / (2 * a * μ ^ 2)) b σ p -
        imkellerPsi (b ^ 2 * σ ^ 2 / (2 * a * μ ^ 2))| ≤ M_ΦΨ)
    (himk_sub_int : Integrable (fun p : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦
      imkellerPhiPolar (b ^ 2 * σ ^ 2 / (2 * a * μ ^ 2)) b σ p -
        imkellerPsi (b ^ 2 * σ ^ 2 / (2 * a * μ ^ 2))) ν)
    (hh_sub_int : Integrable (fun p : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦
      h p.1.1 * (imkellerPhiPolar (b ^ 2 * σ ^ 2 / (2 * a * μ ^ 2)) b σ p -
        imkellerPsi (b ^ 2 * σ ^ 2 / (2 * a * μ ^ 2)))) ν) :
    |∫ p, (1 - h p.1.1) * (imkellerPhiPolar (b ^ 2 * σ ^ 2 / (2 * a * μ ^ 2)) b σ p -
        imkellerPsi (b ^ 2 * σ ^ 2 / (2 * a * μ ^ 2))) ∂ν| ≤
      (M_ΦΨ * c₃ / c₄) * σ ^ ((1 : ℝ) / 3) := by
  let _ : IsProbabilityMeasure (radialMeasure μ a σ) := isProbabilityMeasure_radialMeasure μ ha hσ
  set ζ := b ^ 2 * σ ^ 2 / (2 * a * μ ^ 2)
  let S : Set (Set.Ioi (0 : ℝ)) := {r | r.1 ∉ Set.Icc s₁ s₂}
  have hS_meas : MeasurableSet S := (measurableSet_Icc.preimage measurable_subtype_coe).compl
  have h1r2_rad : Integrable (fun r : Set.Ioi (0 : ℝ) ↦ 1 + r.1 ^ 2) (radialMeasure μ a σ) :=
    (integrable_const 1).add (integrable_sq_radialMeasure μ ha hσ)
  have hdiff_int : Integrable (fun p : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦
      (1 - h p.1.1) * (imkellerPhiPolar ζ b σ p - imkellerPsi ζ)) ν :=
    (himk_sub_int.sub hh_sub_int).congr (ae_of_all _ fun _ ↦ by simp only [Pi.sub_apply]; ring)
  have hmono : (∫ p, |(1 - h p.1.1) * (imkellerPhiPolar ζ b σ p - imkellerPsi ζ)| ∂ν) ≤
      ∫ p, M_ΦΨ * S.indicator (fun r : Set.Ioi (0 : ℝ) ↦ 1 + r.1 ^ 2) p.1 ∂ν := by
    refine integral_mono hdiff_int.abs
      (integrable_fst_of_map_fst hfst ((h1r2_rad.indicator hS_meas).const_mul M_ΦΨ)) fun p ↦ ?_
    have h_om : |1 - h p.1.1| ≤ S.indicator (fun _ ↦ (1 : ℝ)) p.1 := by
      obtain ⟨h0, h1⟩ := hh_01 p.1.1
      by_cases hm : p.1.1 ∈ Set.Icc s₁ s₂
      · rw [Set.indicator_of_notMem (s := S) (fun hs ↦ hs hm), hh_one p.1.1 hm, sub_self, abs_zero]
      · rw [Set.indicator_of_mem (s := S) hm, abs_of_nonneg (by linarith)]; linarith
    have h_ind_nn : 0 ≤ S.indicator (fun _ ↦ (1 : ℝ)) p.1 :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) p.1
    rw [abs_mul]
    calc |1 - h p.1.1| * |imkellerPhiPolar ζ b σ p - imkellerPsi ζ|
        ≤ S.indicator (fun _ ↦ (1 : ℝ)) p.1 * M_ΦΨ :=
          mul_le_mul h_om (himk_bd p) (abs_nonneg _) h_ind_nn
      _ ≤ M_ΦΨ * S.indicator (fun r : Set.Ioi (0 : ℝ) ↦ 1 + r.1 ^ 2) p.1 := by
          by_cases hp : p.1 ∈ S
          · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, one_mul]
            exact le_mul_of_one_le_right hM_ΦΨ_nn (by linarith [sq_nonneg p.1.1])
          · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, zero_mul, mul_zero]
  have hrhs_eq : (∫ p, M_ΦΨ * S.indicator (fun r : Set.Ioi (0 : ℝ) ↦ 1 + r.1 ^ 2) p.1 ∂ν) =
      M_ΦΨ * ∫ r in S, (1 + r.1 ^ 2) ∂(radialMeasure μ a σ) := by
    rw [integral_fst_of_map_fst hfst ((h1r2_rad.indicator hS_meas).const_mul M_ΦΨ),
      integral_const_mul, MeasureTheory.integral_indicator hS_meas]
  have hexp_le : Real.exp (-c₄ / σ ^ 2) ≤ σ ^ ((1 : ℝ) / 3) / c₄ := by
    have h1 : c₄ / σ ^ 2 ≤ Real.exp (c₄ / σ ^ 2) := by linarith [Real.add_one_le_exp (c₄ / σ ^ 2)]
    have h2 : Real.exp (-c₄ / σ ^ 2) ≤ σ ^ 2 / c₄ := by
      rw [show -c₄ / σ ^ 2 = -(c₄ / σ ^ 2) by ring, Real.exp_neg,
        show σ ^ 2 / c₄ = (c₄ / σ ^ 2)⁻¹ by rw [inv_div]]
      exact inv_anti₀ (by positivity) h1
    have hσ2_le : σ ^ 2 ≤ σ ^ ((1 : ℝ) / 3) := by
      simpa [Real.rpow_natCast] using
        Real.rpow_le_rpow_of_exponent_ge hσ hσ_le_one (by norm_num : (1 : ℝ) / 3 ≤ 2)
    exact h2.trans (div_le_div_of_nonneg_right hσ2_le hc₄_pos.le)
  calc |∫ p, (1 - h p.1.1) * (imkellerPhiPolar ζ b σ p - imkellerPsi ζ) ∂ν|
      ≤ ∫ p, |(1 - h p.1.1) * (imkellerPhiPolar ζ b σ p - imkellerPsi ζ)| ∂ν :=
        abs_integral_le_integral_abs
    _ ≤ M_ΦΨ * ∫ r in S, (1 + r.1 ^ 2) ∂(radialMeasure μ a σ) := hmono.trans_eq hrhs_eq
    _ ≤ M_ΦΨ * (c₃ * Real.exp (-c₄ / σ ^ 2)) :=
        mul_le_mul_of_nonneg_left (htail_exp σ hσ hσ_le_one) hM_ΦΨ_nn
    _ ≤ M_ΦΨ * (c₃ * (σ ^ ((1 : ℝ) / 3) / c₄)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le hc₃_pos.le) hM_ΦΨ_nn
    _ = (M_ΦΨ * c₃ / c₄) * σ ^ ((1 : ℝ) / 3) := by ring

/-- Uniform second-step Chemnitz–Engel limit for `imkellerPhiPolar`: fix `μ > 0`, `a > 0`, and a
compact set `D ⊆ (0, ∞)`. For any `ε > 0`, there exists `σ₀ > 0` such that whenever `b * σ ∈ D`,
`0 < σ ≤ σ₀`, and `ν` is an invariant probability measure with radial marginal
`radialMeasure μ a σ` (setting `ζ = b² σ² / (2 a μ²)`),
`|∫ imkellerPhiPolar ζ b σ dν - imkellerPsi ζ| < ε`. -/
theorem exists_sigma0_abs_integral_imkellerPhiPolar_sub_imkellerPsi_lt {μ a : ℝ}
    (hμ : 0 < μ) (ha : 0 < a) {D : Set ℝ} (hD_comp : IsCompact D) (hD_pos : D ⊆ Set.Ioi 0)
    {ε : ℝ} (hε : 0 < ε) : ∃ σ₀ > 0, ∀ (b σ : ℝ), b * σ ∈ D → 0 < σ → σ ≤ σ₀ →
      ∀ {ν : Measure (Set.Ioi (0 : ℝ) × AddCircle Real.pi)},
        IsHopfInvariantProbMeasure μ a b σ ν → Measure.map Prod.fst ν = radialMeasure μ a σ →
        |∫ p, imkellerPhiPolar (b ^ 2 * σ ^ 2 / (2 * a * μ ^ 2)) b σ p ∂ν -
          imkellerPsi (b ^ 2 * σ ^ 2 / (2 * a * μ ^ 2))| < ε := by
  by_cases hD_ne : D.Nonempty
  · obtain ⟨m_D, hmD_mem, hmD⟩ := hD_comp.exists_isMinOn hD_ne continuousOn_id
    obtain ⟨M_D, hMD_mem, hMD⟩ := hD_comp.exists_isMaxOn hD_ne continuousOn_id
    have hmD_pos : 0 < m_D := hD_pos hmD_mem
    have hMD_pos : 0 < M_D := hD_pos hMD_mem
    let D₁ : Set ℝ := (fun d : ℝ ↦ d ^ 2 / (2 * a * μ ^ 2)) '' D
    have hD₁_comp : IsCompact D₁ := hD_comp.image (by fun_prop)
    have hD₁_pos : D₁ ⊆ Set.Ioi 0 := fun _ ⟨d, hd, hdeq⟩ ↦
      hdeq ▸ div_pos (sq_pos_of_pos (hD_pos hd)) (by positivity)
    have hbd_cont : ContinuousOn (fun ζ : ℝ ↦ ζ ^ ((1 : ℝ) / 3) + 1 + |imkellerPsi ζ|) D₁ :=
      (((Real.continuous_rpow_const (by norm_num)).add continuous_const).add
        (continuous_abs.comp continuous_imkellerPsi)).continuousOn
    obtain ⟨M₀_ΦΨ, hM₀_ΦΨ⟩ := hD₁_comp.exists_bound_of_continuousOn hbd_cont
    set M_ΦΨ := max 0 M₀_ΦΨ
    have hM_ΦΨ_nn : 0 ≤ M_ΦΨ := le_max_left _ _
    set r₀ := Real.sqrt (μ / a)
    have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr (by positivity)
    set s₁ := r₀ / 2; set s₂ := 2 * r₀
    have hs₁_pos : 0 < s₁ := by positivity
    obtain ⟨h, hh_cd, hh_supp, hh_01, hh_one⟩ := exists_smooth_radial_cutoff (κ₂ := s₂) hs₁_pos
    obtain ⟨G, G_tilde, _, _, hG_prop, hG_bd⟩ :=
      exists_smooth_bounded_imkellerM3_eq hD₁_comp hD₁_pos
    obtain ⟨K, hK_nn, hK_bd⟩ := exists_bound_ceM_cutoff_mul (s₂ + 1) (hh_cd.of_le (by simp))
      hh_supp (by positivity) hD₁_comp hD₁_pos (fun ζ hζ ↦ (hG_prop ζ (hD₁_pos hζ)).2.2.2.2) hG_bd
    obtain ⟨c₃, c₄, hc₃_pos, hc₄_pos, htail_exp⟩ :=
      exists_setIntegral_one_add_sq_radialMeasure_le hμ ha hs₁_pos
        (show s₁ < r₀ by dsimp [s₁]; linarith) (show r₀ < s₂ by dsimp [s₂]; linarith) zero_lt_one
    set K_ce : ℝ := (K / (2 * μ)) * ((2 * M_D) ^ ((2 : ℝ) / 3) * (2 / a) ^ ((1 : ℝ) / 6) +
        a * Real.sqrt (2 / a) + 1 + 1 / (2 * m_D) ^ ((2 : ℝ) / 3)) + M_ΦΨ * c₃ / c₄
    have hKce_nn : 0 ≤ K_ce := by positivity
    set σ₀ := min 1 ((ε / (2 * (K_ce + 1))) ^ 3)
    refine ⟨σ₀, by positivity, fun b σ hbσ hσ hσσ₀ ν hν hfst ↦ ?_⟩
    let _ : IsProbabilityMeasure ν := hν.isProbabilityMeasure
    let _ : IsProbabilityMeasure (radialMeasure μ a σ) := isProbabilityMeasure_radialMeasure μ ha hσ
    have hσ_le_one : σ ≤ 1 := hσσ₀.trans (min_le_left _ _)
    have hmD_le : m_D ≤ b * σ := hmD hbσ
    have hMD_le : b * σ ≤ M_D := hMD hbσ
    have hb_pos : 0 < b := by nlinarith
    set ζ : ℝ := b ^ 2 * σ ^ 2 / (2 * a * μ ^ 2)
    have hζ_mem : ζ ∈ D₁ := ⟨b * σ, hbσ, by dsimp [ζ]; ring⟩
    have hζ_pos : 0 < ζ := hD₁_pos hζ_mem
    obtain ⟨_, hGt_cd, hGt_per, hG_link, hG_ode⟩ := hG_prop ζ hζ_pos
    have hφ_smooth : IsHopfSmooth 2 (hopfShearCutoffMul b σ h (G_tilde ζ) hGt_per) :=
      isHopfSmooth_hopfShearCutoffMul hb_pos hσ (hh_cd.contDiffOn.of_le (by simp))
        (hGt_cd.of_le (by simp)) hGt_per
    have hφ_supp : HasCompactSupport (hopfShearCutoffMul b σ h (G_tilde ζ) hGt_per) :=
      hasCompactSupport_hopfShearCutoffMul b σ hGt_per (by positivity) hh_supp
    have himk_bd : ∀ p : Set.Ioi (0 : ℝ) × AddCircle Real.pi,
        |imkellerPhiPolar ζ b σ p - imkellerPsi ζ| ≤ M_ΦΨ := fun p ↦ by
      have h1 : |imkellerPhiPolar ζ b σ p| ≤ ζ ^ ((1 : ℝ) / 3) + 1 :=
        abs_imkellerPhiPolar_le hζ_pos.le b σ p
      have h2 : ζ ^ ((1 : ℝ) / 3) + 1 + |imkellerPsi ζ| ≤ M_ΦΨ :=
        (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hM₀_ΦΨ ζ hζ_mem).trans (le_max_right _ _))
      exact (abs_sub _ _).trans (by linarith)
    have himk_sub_int : Integrable (fun p : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦
        imkellerPhiPolar ζ b σ p - imkellerPsi ζ) ν := (integrable_const M_ΦΨ).mono'
      ((continuous_imkellerPhiPolar ζ hb_pos hσ).sub continuous_const).aestronglyMeasurable
      (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact himk_bd p)
    have hh_sub_int : Integrable (fun p : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦
        h p.1.1 * (imkellerPhiPolar ζ b σ p - imkellerPsi ζ)) ν := by
      refine (integrable_const M_ΦΨ).mono'
        (((hh_cd.continuous.comp (continuous_subtype_val.comp continuous_fst)).mul
          ((continuous_imkellerPhiPolar ζ hb_pos hσ).sub continuous_const)).aestronglyMeasurable)
        (ae_of_all _ fun p ↦ ?_)
      obtain ⟨h0, h1⟩ := hh_01 p.1.1
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
      exact (mul_le_mul h1 (himk_bd p) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hband_bd := imkellerCE_band_bound hμ ha hmD_pos hmD_le hMD_le hK_nn hb_pos hσ hσ_le_one
      hh_cd hGt_cd hGt_per hG_link hG_ode hζ_mem hK_bd hν hfst hφ_smooth hφ_supp hh_sub_int
    have htail_bd := imkellerCE_tail_bound ha hσ hσ_le_one hM_ΦΨ_nn hc₃_pos hc₄_pos hh_01 hh_one
      htail_exp hfst himk_bd himk_sub_int hh_sub_int
    have hsplit : (∫ p, imkellerPhiPolar ζ b σ p ∂ν) - imkellerPsi ζ =
        (∫ p, h p.1.1 * (imkellerPhiPolar ζ b σ p - imkellerPsi ζ) ∂ν) +
          ∫ p, (1 - h p.1.1) * (imkellerPhiPolar ζ b σ p - imkellerPsi ζ) ∂ν := by
      have h1 : (∫ p, imkellerPhiPolar ζ b σ p ∂ν) - imkellerPsi ζ =
          ∫ p, (imkellerPhiPolar ζ b σ p - imkellerPsi ζ) ∂ν := by
        rw [integral_sub (integrable_const (ζ ^ ((1 : ℝ) / 3) + 1) |>.mono'
            (continuous_imkellerPhiPolar ζ hb_pos hσ).aestronglyMeasurable (ae_of_all _ fun p ↦ by
              rw [Real.norm_eq_abs]; exact abs_imkellerPhiPolar_le hζ_pos.le b σ p))
          (integrable_const (imkellerPsi ζ)), integral_const, probReal_univ, one_smul]
      have hrem_int : Integrable (fun p : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦
          (1 - h p.1.1) * (imkellerPhiPolar ζ b σ p - imkellerPsi ζ)) ν :=
        (himk_sub_int.sub hh_sub_int).congr (ae_of_all _ fun _ ↦ by simp only [Pi.sub_apply]; ring)
      rw [h1, ← integral_add hh_sub_int hrem_int]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
    have hσ13_lt : σ ^ ((1 : ℝ) / 3) ≤ ε / (2 * (K_ce + 1)) :=
      rpow_one_third_le_of_le_pow_three hσ.le (by positivity) (hσσ₀.trans (min_le_right _ _))
    have hKce_lt : K_ce * σ ^ ((1 : ℝ) / 3) < ε / 2 :=
      mul_div_add_one_lt hKce_nn zero_lt_two hε hσ13_lt
    have htot := (hsplit ▸ abs_add_le _ _).trans (add_le_add hband_bd htail_bd)
    have hsum_eq : (K / (2 * μ)) * ((2 * M_D) ^ ((2 : ℝ) / 3) * (2 / a) ^ ((1 : ℝ) / 6) +
        a * Real.sqrt (2 / a) + 1 + 1 / (2 * m_D) ^ ((2 : ℝ) / 3)) * σ ^ ((1 : ℝ) / 3) +
        (M_ΦΨ * c₃ / c₄) * σ ^ ((1 : ℝ) / 3) = K_ce * σ ^ ((1 : ℝ) / 3) := by dsimp [K_ce]; ring
    linarith
  · exact ⟨1, zero_lt_one, fun _ _ hbσ _ _ ↦ (hD_ne ⟨_, hbσ⟩).elim⟩

/-- Uniform Chemnitz–Engel limit estimate on `(0, ∞) × AddCircle π`:
fix `μ > 0`, `a > 0`, and a compact set `D ⊆ (0, ∞)`. For any `ε > 0`, there exists `σ₀ > 0`
such that whenever `b * σ ∈ D`, `0 < σ ≤ σ₀`, and `ν` is an invariant probability measure with
radial marginal `radialMeasure μ a σ`,
`|∫ hopfQ μ a b dν - 2 μ imkellerPsi (b² σ² / (2 a μ²))| < ε`. -/
theorem exists_sigma0_abs_integral_hopfQ_sub_two_mul_imkellerPsi_lt {μ a : ℝ}
    (hμ : 0 < μ) (ha : 0 < a) {D : Set ℝ} (hD_comp : IsCompact D) (hD_pos : D ⊆ Set.Ioi 0)
    {ε : ℝ} (hε : 0 < ε) : ∃ σ₀ > 0, ∀ (b σ : ℝ), b * σ ∈ D → 0 < σ → σ ≤ σ₀ →
      ∀ {ν : Measure (Set.Ioi (0 : ℝ) × AddCircle Real.pi)},
        IsHopfInvariantProbMeasure μ a b σ ν → Measure.map Prod.fst ν = radialMeasure μ a σ →
        |∫ p, hopfQ μ a b p ∂ν - 2 * μ * imkellerPsi (b ^ 2 * σ ^ 2 / (2 * a * μ ^ 2))| < ε := by
  by_cases hD_ne : D.Nonempty
  · obtain ⟨m_D, hmD_mem, hmD⟩ := hD_comp.exists_isMinOn hD_ne continuousOn_id
    obtain ⟨M_D, hMD_mem, hMD⟩ := hD_comp.exists_isMaxOn hD_ne continuousOn_id
    have hmD_pos : 0 < m_D := hD_pos hmD_mem
    have hMD_pos : 0 < M_D := hD_pos hMD_mem
    obtain ⟨C_neg, hCneg, hCneg_bd⟩ := exists_integral_rpow_neg_two_thirds_radialMeasure_le hμ ha
    obtain ⟨σ₁, hσ₁_pos, hσ₁_bd⟩ :=
      exists_sigma0_abs_integral_imkellerPhiPolar_sub_imkellerPsi_lt hμ ha hD_comp hD_pos
        (show 0 < ε / (6 * μ) by positivity)
    set C_sq := μ / a + Real.sqrt (2 * 1 ^ 2 / (Real.pi * a))
    set K_12 : ℝ := 59 * (2 * M_D) ^ ((1 : ℝ) / 3) * C_neg / 36 +
      a * (1 + C_sq) / (2 * m_D) ^ ((1 : ℝ) / 3) + (13 / 3) * a * Real.sqrt (2 / a) +
      (2 * M_D) ^ ((2 : ℝ) / 3) * (2 / a) ^ ((1 : ℝ) / 6)
    have hK12_nn : 0 ≤ K_12 := by positivity
    set σ₀ := min (min 1 σ₁) ((ε / (3 * (K_12 + 1))) ^ 3)
    refine ⟨σ₀, by positivity, fun b σ hbσ hσ hσσ₀ ν hν hfst ↦ ?_⟩
    let _ : IsProbabilityMeasure ν := hν.isProbabilityMeasure
    let _ : IsProbabilityMeasure (radialMeasure μ a σ) := isProbabilityMeasure_radialMeasure μ ha hσ
    have hσ_le_one : σ ≤ 1 := hσσ₀.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hσ_le_σ₁ : σ ≤ σ₁ := hσσ₀.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hmD_le : m_D ≤ b * σ := hmD hbσ
    have hMD_le : b * σ ≤ M_D := hMD hbσ
    have hb_pos : 0 < b := by nlinarith
    set ζ := b ^ 2 * σ ^ 2 / (2 * a * μ ^ 2)
    have hs1 := abs_integral_hopfQ_sub_shearPhi_add_weight_le ha.le hb_pos hσ (Or.inl ha) hν hfst
    have hs2 := abs_integral_sub_imkellerPhiPolar_le hμ ha hb_pos hσ hν hfst
    have hs3 := hσ₁_bd b σ hbσ hσ hσ_le_σ₁ hν hfst
    have hsq_le : (∫ r : Set.Ioi (0 : ℝ), r.1 ^ 2 ∂(radialMeasure μ a σ)) ≤ C_sq :=
      integral_sq_radialMeasure_le hμ.le ha hσ hσ_le_one
    have hI23_le := integral_rpow_two_thirds_le_one_add_sq hσ (Or.inl ha) hsq_le
    have hσ_le_13 : σ ≤ σ ^ ((1 : ℝ) / 3) := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hσ hσ_le_one (by norm_num : (1 : ℝ) / 3 ≤ 1)
    have hdiff_le : (∫ r : Set.Ioi (0 : ℝ), |μ - a * r.1 ^ 2| ∂(radialMeasure μ a σ)) ≤
        a * Real.sqrt (2 / a) * σ ^ ((1 : ℝ) / 3) := by
      have heq_abs : (∫ r : Set.Ioi (0 : ℝ), |μ - a * r.1 ^ 2| ∂(radialMeasure μ a σ)) =
          a * ∫ r : Set.Ioi (0 : ℝ), |r.1 ^ 2 - μ / a| ∂(radialMeasure μ a σ) := by
        rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
        dsimp only
        rw [show μ - a * r.1 ^ 2 = -(a * (r.1 ^ 2 - μ / a)) by field_simp [ha.ne']; ring,
          abs_neg, abs_mul, abs_of_pos ha]
      have hconc := integral_abs_sq_sub_radialMeasure_le hμ.le ha hσ
      rw [heq_abs]
      calc a * ∫ r : Set.Ioi (0 : ℝ), |r.1 ^ 2 - μ / a| ∂(radialMeasure μ a σ)
          ≤ a * Real.sqrt (2 * σ ^ 2 / a) := mul_le_mul_of_nonneg_left hconc ha.le
        _ = a * (Real.sqrt (2 / a) * σ) := by
            rw [show 2 * σ ^ 2 / a = (2 / a) * σ ^ 2 by ring,
              Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
        _ ≤ a * (Real.sqrt (2 / a) * σ ^ ((1 : ℝ) / 3)) := by gcongr
        _ = a * Real.sqrt (2 / a) * σ ^ ((1 : ℝ) / 3) := by ring
    have h_bs13_le : (2 * b * σ) ^ ((1 : ℝ) / 3) ≤ (2 * M_D) ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
    have h_bs13_ge : (2 * m_D) ^ ((1 : ℝ) / 3) ≤ (2 * b * σ) ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
    have h_bs23_le : (2 * b * σ) ^ ((2 : ℝ) / 3) ≤ (2 * M_D) ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
    have h_2s_16 : (2 * σ ^ 2 / a) ^ ((1 : ℝ) / 6) =
        (2 / a) ^ ((1 : ℝ) / 6) * σ ^ ((1 : ℝ) / 3) := by
      rw [show 2 * σ ^ 2 / a = (2 / a) * σ ^ 2 by ring, Real.mul_rpow (by positivity) (sq_nonneg σ),
        ← Real.rpow_natCast σ 2, ← Real.rpow_mul hσ.le]; norm_num
    have h_2s_sqrt : Real.sqrt (2 * σ ^ 2 / a) ≤ Real.sqrt (2 / a) * σ ^ ((1 : ℝ) / 3) := by
      rw [show 2 * σ ^ 2 / a = (2 / a) * σ ^ 2 by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
      exact mul_le_mul_of_nonneg_left hσ_le_13 (Real.sqrt_nonneg _)
    have h12_sum : (59 * σ * (2 * b * σ) ^ ((1 : ℝ) / 3) / 36) *
          (∫ r : Set.Ioi (0 : ℝ), r.1 ^ (-(2 : ℝ) / 3) ∂(radialMeasure μ a σ)) +
        (a * σ / (2 * b * σ) ^ ((1 : ℝ) / 3)) *
          (∫ r : Set.Ioi (0 : ℝ), r.1 ^ ((2 : ℝ) / 3) ∂(radialMeasure μ a σ)) +
        (7 / 3) * (∫ r : Set.Ioi (0 : ℝ), |μ - a * r.1 ^ 2| ∂(radialMeasure μ a σ)) +
        ((2 * b * σ) ^ ((2 : ℝ) / 3) * (2 * σ ^ 2 / a) ^ ((1 : ℝ) / 6) +
          2 * a * Real.sqrt (2 * σ ^ 2 / a)) ≤ K_12 * σ ^ ((1 : ℝ) / 3) := by
      have ha1 : (59 * σ * (2 * b * σ) ^ ((1 : ℝ) / 3) / 36) *
          (∫ r : Set.Ioi (0 : ℝ), r.1 ^ (-(2 : ℝ) / 3) ∂(radialMeasure μ a σ)) ≤
          (59 * (2 * M_D) ^ ((1 : ℝ) / 3) * C_neg / 36) * σ ^ ((1 : ℝ) / 3) := by
        have h_int_nn : 0 ≤ ∫ r : Set.Ioi (0 : ℝ), r.1 ^ (-(2 : ℝ) / 3) ∂(radialMeasure μ a σ) :=
          integral_nonneg fun r ↦ Real.rpow_nonneg r.2.le _
        calc (59 * σ * (2 * b * σ) ^ ((1 : ℝ) / 3) / 36) *
              (∫ r : Set.Ioi (0 : ℝ), r.1 ^ (-(2 : ℝ) / 3) ∂(radialMeasure μ a σ))
            ≤ (59 * σ ^ ((1 : ℝ) / 3) * (2 * M_D) ^ ((1 : ℝ) / 3) / 36) * C_neg := by
              gcongr; exact hCneg_bd σ hσ
          _ = (59 * (2 * M_D) ^ ((1 : ℝ) / 3) * C_neg / 36) * σ ^ ((1 : ℝ) / 3) := by ring
      have ha2 : (a * σ / (2 * b * σ) ^ ((1 : ℝ) / 3)) *
          (∫ r : Set.Ioi (0 : ℝ), r.1 ^ ((2 : ℝ) / 3) ∂(radialMeasure μ a σ)) ≤
          (a * (1 + C_sq) / (2 * m_D) ^ ((1 : ℝ) / 3)) * σ ^ ((1 : ℝ) / 3) := by
        have h_int_nn : 0 ≤ ∫ r : Set.Ioi (0 : ℝ), r.1 ^ ((2 : ℝ) / 3) ∂(radialMeasure μ a σ) :=
          integral_nonneg fun r ↦ Real.rpow_nonneg r.2.le _
        calc (a * σ / (2 * b * σ) ^ ((1 : ℝ) / 3)) *
              (∫ r : Set.Ioi (0 : ℝ), r.1 ^ ((2 : ℝ) / 3) ∂(radialMeasure μ a σ))
            ≤ (a * σ ^ ((1 : ℝ) / 3) / (2 * m_D) ^ ((1 : ℝ) / 3)) * (1 + C_sq) := by gcongr
          _ = (a * (1 + C_sq) / (2 * m_D) ^ ((1 : ℝ) / 3)) * σ ^ ((1 : ℝ) / 3) := by ring
      have ha3 : (2 * b * σ) ^ ((2 : ℝ) / 3) * (2 * σ ^ 2 / a) ^ ((1 : ℝ) / 6) ≤
          (2 * M_D) ^ ((2 : ℝ) / 3) * (2 / a) ^ ((1 : ℝ) / 6) * σ ^ ((1 : ℝ) / 3) :=
        h_2s_16 ▸ (mul_le_mul_of_nonneg_right h_bs23_le (by positivity)).trans_eq (by ring)
      have ha4 : 2 * a * Real.sqrt (2 * σ ^ 2 / a) ≤
          2 * a * Real.sqrt (2 / a) * σ ^ ((1 : ℝ) / 3) :=
        (mul_le_mul_of_nonneg_left h_2s_sqrt (by positivity)).trans_eq (by ring)
      dsimp only [K_12]; linarith
    have hσ13_lt : σ ^ ((1 : ℝ) / 3) ≤ ε / (3 * (K_12 + 1)) :=
      rpow_one_third_le_of_le_pow_three hσ.le (by positivity) (hσσ₀.trans (min_le_right _ _))
    have hK12_lt : K_12 * σ ^ ((1 : ℝ) / 3) < ε / 3 :=
      mul_div_add_one_lt hK12_nn (by norm_num : (0 : ℝ) < 3) hε hσ13_lt
    have h3_scaled : 2 * μ * |∫ p, imkellerPhiPolar ζ b σ p ∂ν - imkellerPsi ζ| < ε / 3 := by
      calc 2 * μ * |∫ p, imkellerPhiPolar ζ b σ p ∂ν - imkellerPsi ζ|
          < 2 * μ * (ε / (6 * μ)) := mul_lt_mul_of_pos_left hs3 (by positivity)
        _ = ε / 3 := by field_simp [hμ.ne']; ring
    have htri : |∫ p, hopfQ μ a b p ∂ν - 2 * μ * imkellerPsi ζ| ≤
        |(∫ p, hopfQ μ a b p ∂ν) - (2 * b * σ) ^ ((2 : ℝ) / 3) *
            (∫ p, p.1.1 ^ ((2 : ℝ) / 3) * hopfShearPhiPolar b σ p ∂ν) +
          2 * a * (∫ p, p.1.1 ^ 2 * hopfShearWeightPolar b σ p ∂ν)| +
        |(2 * b * σ) ^ ((2 : ℝ) / 3) * (∫ p, p.1.1 ^ ((2 : ℝ) / 3) * hopfShearPhiPolar b σ p ∂ν) -
            2 * a * (∫ p, p.1.1 ^ 2 * hopfShearWeightPolar b σ p ∂ν) -
            2 * μ * (∫ p, imkellerPhiPolar ζ b σ p ∂ν)| +
        2 * μ * |∫ p, imkellerPhiPolar ζ b σ p ∂ν - imkellerPsi ζ| := by
      have h2μ : 2 * μ * |∫ p, imkellerPhiPolar ζ b σ p ∂ν - imkellerPsi ζ| =
          |2 * μ * (∫ p, imkellerPhiPolar ζ b σ p ∂ν - imkellerPsi ζ)| := by
        rw [abs_mul, abs_of_pos (mul_pos zero_lt_two hμ)]
      rw [h2μ, show (∫ p, hopfQ μ a b p ∂ν) - 2 * μ * imkellerPsi ζ =
          ((∫ p, hopfQ μ a b p ∂ν) - (2 * b * σ) ^ ((2 : ℝ) / 3) *
              (∫ p, p.1.1 ^ ((2 : ℝ) / 3) * hopfShearPhiPolar b σ p ∂ν) +
            2 * a * (∫ p, p.1.1 ^ 2 * hopfShearWeightPolar b σ p ∂ν)) +
          ((2 * b * σ) ^ ((2 : ℝ) / 3) * (∫ p, p.1.1 ^ ((2 : ℝ) / 3) * hopfShearPhiPolar b σ p ∂ν) -
            2 * a * (∫ p, p.1.1 ^ 2 * hopfShearWeightPolar b σ p ∂ν) -
            2 * μ * (∫ p, imkellerPhiPolar ζ b σ p ∂ν)) +
          2 * μ * (∫ p, imkellerPhiPolar ζ b σ p ∂ν - imkellerPsi ζ) by ring]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    linarith
  · exact ⟨1, zero_lt_one, fun _ _ hbσ _ _ ↦ (hD_ne ⟨_, hbσ⟩).elim⟩

end Papers.arxiv_2312_03962
end
