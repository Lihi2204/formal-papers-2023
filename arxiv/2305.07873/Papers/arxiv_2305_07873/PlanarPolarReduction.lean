module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yagub N. Aliyev, "Geometric Properties of
   Planar and Spherical Interception Curves", arXiv:2305.07873 (v1),
   https://arxiv.org/abs/2305.07873, DOI: https://doi.org/10.3390/axioms12070704. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.IncompleteElliptic.FirstKind
public import PaperLib.Analysis.SpecialFunctions.IncompleteEllipticIntegral
public import Papers.arxiv_2305_07873.PlanarCurve
public import Papers.arxiv_2305_07873.PlanarPolarODE

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # Planar Interception Curve: Polar Existence and Kamke Reduction
Formalizes `polar_interception_solution_exists`, `polar_interception_solution_taylor`
(`C^∞` curve `r₁` on `(-π/2, π/2)`, `(1)`, `(2)` for `±r₁`, `O(θ^9)` Maclaurin expansion, and
non-intersection with `x = 1`), the 5-step Kamke reduction (`untitled-2.tex:97-109`), its link to
`Real.incompleteEllipticE`, and refutation of the printed `∫ sec s ds = 2 F(x/2 | 2) + const`
identity at `untitled-2.tex:109`. -/
open scoped Asymptotics ContDiff Real
open Filter MeasureTheory Set
public section
namespace Papers.arxiv_2305_07873
private lemma planarParamX_contDiff_infty : ContDiff ℝ (⊤ : ℕ∞) planarParamX := by
  rw [contDiff_infty]; intro n; induction n with
  | zero =>
    exact contDiff_zero.mpr
      (Differentiable.continuous fun p ↦ (hasDerivAt_planarParamX p).differentiableAt)
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 from by norm_cast, contDiff_succ_iff_deriv]
    refine ⟨fun p ↦ (hasDerivAt_planarParamX p).differentiableAt, fun h ↦ by simp at h, ?_⟩
    rw [show deriv planarParamX = fun p : ℝ ↦ (Real.sqrt (p ^ 2 + 1) - p * planarParamX p) /
        (2 * (p ^ 2 + 1)) from funext fun p ↦ (hasDerivAt_planarParamX p).deriv]
    exact ((((contDiff_id.pow 2).add contDiff_const).sqrt fun _ ↦ by positivity).sub
      (contDiff_id.mul ih)).div (contDiff_const.mul ((contDiff_id.pow 2).add contDiff_const))
      fun _ ↦ by positivity
private lemma planarParamX_neg_eq (p : ℝ) : planarParamX (-p) = -planarParamX p := by
  rw [planarParamX_def, planarParamX_def, neg_sq]
  have hc := intervalIntegral.integral_comp_neg planarParamIntegrand (a := 0) (b := p)
  simp only [neg_zero, show ∀ t : ℝ, planarParamIntegrand (-t) = planarParamIntegrand t from
    fun t ↦ by simp [planarParamIntegrand_def]] at hc
  rw [show ∫ t in (0 : ℝ)..(-p), planarParamIntegrand t = -∫ t in (0 : ℝ)..p,
    planarParamIntegrand t by rw [intervalIntegral.integral_symm (-p) 0]; linarith, mul_neg]
private noncomputable def polarSlopeRatio (p : ℝ) : ℝ := p - planarParamX p * Real.sqrt (p ^ 2 + 1)
private lemma polarSlopeRatio_zero : polarSlopeRatio 0 = 0 := by
  simp [polarSlopeRatio, planarParamX_def]
private lemma polarSlopeRatio_neg (p : ℝ) : polarSlopeRatio (-p) = -polarSlopeRatio p := by
  simp only [polarSlopeRatio, planarParamX_neg_eq, neg_sq]; ring
private lemma hasDerivAt_polarSlopeRatio (p : ℝ) : HasDerivAt polarSlopeRatio
    ((Real.sqrt (p ^ 2 + 1) - p * planarParamX p) / (2 * Real.sqrt (p ^ 2 + 1))) p := by
  have hb : 0 < p ^ 2 + 1 := by positivity
  have hsq : HasDerivAt (fun s : ℝ ↦ Real.sqrt (s ^ 2 + 1)) (p / Real.sqrt (p ^ 2 + 1)) p := by
    convert (by simpa using (hasDerivAt_pow 2 p).add_const (1 : ℝ) :
      HasDerivAt (fun s : ℝ ↦ s ^ 2 + 1) (2 * p) p).sqrt hb.ne' using 1; field_simp
  refine ((hasDerivAt_id p).sub ((hasDerivAt_planarParamX p).mul hsq)).congr_deriv ?_
  field_simp [hb.ne', (Real.sqrt_pos.mpr hb).ne']; rw [Real.sq_sqrt hb.le]; ring
private lemma deriv_polarSlopeRatio_pos (p : ℝ) : 0 < deriv polarSlopeRatio p := by
  rw [(hasDerivAt_polarSlopeRatio p).deriv]
  have hdx := deriv_planarParamX_pos p; rw [(hasDerivAt_planarParamX p).deriv] at hdx
  have hnum : 0 < Real.sqrt (p ^ 2 + 1) - p * planarParamX p := by
    by_contra hle; push Not at hle
    exact lt_irrefl 0 (lt_of_lt_of_le hdx (div_nonpos_of_nonpos_of_nonneg hle (by positivity)))
  positivity
private lemma polarSlopeRatio_strictMono : StrictMono polarSlopeRatio :=
  strictMono_of_deriv_pos deriv_polarSlopeRatio_pos
private lemma contDiff_polarSlopeRatio : ContDiff ℝ (⊤ : ℕ∞) polarSlopeRatio :=
  contDiff_id.sub (planarParamX_contDiff_infty.mul
    (((contDiff_id.pow 2).add contDiff_const).sqrt fun _ ↦ by positivity))
private lemma tendsto_polarSlopeRatio_atTop : Tendsto polarSlopeRatio atTop atTop := by
  have hbound : ∀ p : ℝ, 0 ≤ p →
      1 - π / 4 ≤ (1 - planarParamX p) * (p ^ 2 + 1) ^ ((1 : ℝ) / 4) := fun p hp ↦ by
    have hb : 0 < p ^ 2 + 1 := by positivity
    let f : ℝ → ℝ := fun t ↦ (Real.sqrt (t ^ 2 + 1) - t) / (2 * (t ^ 2 + 1) ^ ((3 : ℝ) / 4))
    have heq : (1 - planarParamX p) * (p ^ 2 + 1) ^ ((1 : ℝ) / 4) =
        1 - ∫ t in (0 : ℝ)..p, f t := by
      rw [← rpow_quarter_sub_integral_eq p, planarParamX_def]
      linear_combination (∫ t in (0 : ℝ)..p, planarParamIntegrand t) *
        (show (p ^ 2 + 1) ^ (-(1 : ℝ) / 4) * (p ^ 2 + 1) ^ ((1 : ℝ) / 4) = 1 by
          rw [← Real.rpow_add hb]; norm_num).symm
    have hfc : Continuous f := (((continuous_pow 2).add continuous_const).sqrt.sub
      continuous_id).div (continuous_const.mul (((continuous_pow 2).add continuous_const).rpow_const
      fun t : ℝ ↦ Or.inl (by positivity : t ^ 2 + 1 ≠ 0))) fun _ ↦ by positivity
    have hgc : Continuous (fun t : ℝ ↦ (1 : ℝ) / (2 * (t ^ 2 + 1))) := continuous_const.div
      (continuous_const.mul ((continuous_pow 2).add continuous_const)) fun _ ↦ by positivity
    have hint := intervalIntegral.integral_mono_on (μ := volume) hp
      (hfc.intervalIntegrable 0 p) (hgc.intervalIntegrable 0 p) fun t ht ↦ by
        have htp : 0 < t ^ 2 + 1 := by positivity
        have hr : Real.sqrt (t ^ 2 + 1) ≤ (t ^ 2 + 1) ^ ((3 : ℝ) / 4) :=
          (Real.sqrt_eq_rpow (t ^ 2 + 1)).symm ▸ Real.rpow_le_rpow_of_exponent_le
            (by linarith [sq_nonneg t]) (by norm_num)
        have hm : (Real.sqrt (t ^ 2 + 1) - t) * Real.sqrt (t ^ 2 + 1) ≤ 1 := by
          nlinarith [ht.1, Real.sq_sqrt htp.le, sub_nonneg.mpr
            ((Real.sqrt_sq ht.1).symm.le.trans (Real.sqrt_le_sqrt (lt_add_one _).le))]
        have hs := mul_le_mul_of_nonneg_right hm (Real.sqrt_nonneg (t ^ 2 + 1))
        rw [mul_assoc, Real.mul_self_sqrt htp.le, one_mul] at hs; rw [show f t = _ from rfl,
          div_le_div_iff₀ (mul_pos two_pos (Real.rpow_pos_of_pos htp _)) (by positivity)]; linarith
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ Real.arctan s / 2)
      (fun t _ ↦ ((Real.hasDerivAt_arctan t).div_const 2).congr_deriv (by field_simp; ring))
      (hgc.intervalIntegrable 0 p)
    simp only [Real.arctan_zero, zero_div, sub_zero] at hFTC; linarith [Real.arctan_lt_pi_div_two p]
  refine tendsto_atTop_mono' atTop ?_ (((((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
    (tendsto_atTop_add_const_right atTop 1 (tendsto_pow_atTop two_ne_zero))).const_mul_atTop
    (by linarith [Real.pi_lt_four] : (0 : ℝ) < 1 - π / 4))).atTop_add
    (tendsto_const_nhds (x := (-1 : ℝ))))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with p hp
  have hb : 0 < p ^ 2 + 1 := by positivity
  have h2 := mul_le_mul_of_nonneg_right (hbound p hp) (Real.rpow_nonneg hb.le ((1 : ℝ) / 4))
  rw [mul_assoc, ← Real.rpow_add hb, show (1 : ℝ) / 4 + 1 / 4 = 1 / 2 by norm_num,
    ← Real.sqrt_eq_rpow] at h2
  have h1 : Real.sqrt (p ^ 2 + 1) ≤ p + 1 := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  dsimp [polarSlopeRatio]; linarith
private lemma polarSlopeRatio_surjective : Function.Surjective polarSlopeRatio := fun y ↦ by
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.mp (tendsto_atTop.mp tendsto_polarSlopeRatio_atTop
    (max y (-y) + 1)); let M : ℝ := max a 0; have hM := ha M (le_max_left a 0)
  exact (intermediate_value_Icc (by linarith [le_max_right a 0] : -M ≤ M)
    contDiff_polarSlopeRatio.continuous.continuousOn
    ⟨by rw [polarSlopeRatio_neg]; linarith [le_max_right y (-y)],
     by linarith [le_max_left y (-y)]⟩).imp fun _ h ↦ h.2
private noncomputable def slopeOfRatio (s : ℝ) := Classical.choose (polarSlopeRatio_surjective s)
private lemma polarSlopeRatio_slopeOfRatio (s : ℝ) : polarSlopeRatio (slopeOfRatio s) = s :=
  Classical.choose_spec (polarSlopeRatio_surjective s)
private lemma slopeOfRatio_polarSlopeRatio (p : ℝ) : slopeOfRatio (polarSlopeRatio p) = p :=
  polarSlopeRatio_strictMono.injective (polarSlopeRatio_slopeOfRatio _)
private lemma polarSlopeRatio_strictDerivAt (p : ℝ) :
    HasStrictDerivAt polarSlopeRatio (deriv polarSlopeRatio p) p := by
  simpa using (contDiff_polarSlopeRatio.contDiffAt.hasStrictFDerivAt ((by
    rw [(hasDerivAt_polarSlopeRatio p).deriv]; exact hasDerivAt_polarSlopeRatio p :
    HasDerivAt polarSlopeRatio (deriv polarSlopeRatio p) p).hasFDerivAt_equiv
    (deriv_polarSlopeRatio_pos p).ne') (by simp)).hasStrictDerivAt
private lemma slopeOfRatio_contDiff : ContDiff ℝ (⊤ : ℕ∞) slopeOfRatio := by
  rw [contDiff_iff_contDiffAt]; intro s; set p := slopeOfRatio s
  have hcd := contDiff_polarSlopeRatio.contDiffAt (x := p)
  have hfd := (polarSlopeRatio_strictDerivAt p).hasDerivAt.hasFDerivAt_equiv
    (deriv_polarSlopeRatio_pos p).ne'; rw [← polarSlopeRatio_slopeOfRatio s]
  exact (hcd.to_localInverse hfd (by simp)).congr_of_eventuallyEq ((hcd.hasStrictFDerivAt hfd
    (by simp)).localInverse_unique (Filter.Eventually.of_forall slopeOfRatio_polarSlopeRatio))
private lemma hasDerivAt_slopeOfRatio (s : ℝ) :
    HasDerivAt slopeOfRatio (deriv polarSlopeRatio (slopeOfRatio s))⁻¹ s := by
  have hinv := (polarSlopeRatio_strictDerivAt (slopeOfRatio s)).to_local_left_inverse
    (deriv_polarSlopeRatio_pos _).ne' (Filter.Eventually.of_forall slopeOfRatio_polarSlopeRatio)
  rw [polarSlopeRatio_slopeOfRatio] at hinv; exact hinv.hasDerivAt
private noncomputable def polarCurveSlope (θ : ℝ) : ℝ := slopeOfRatio (Real.tan θ)
private noncomputable def polarCurveRadius (θ : ℝ) : ℝ :=
  planarParamX (polarCurveSlope θ) * Real.sqrt (1 + Real.tan θ ^ 2)
private lemma cos_sq_mul_one_add_tan_sq {θ : ℝ} (hc : Real.cos θ ≠ 0) :
    Real.cos θ ^ 2 * (1 + Real.tan θ ^ 2) = 1 := by
  rw [Real.tan_eq_sin_div_cos]; field_simp [hc]; exact Real.cos_sq_add_sin_sq θ
private lemma polarCurveRadius_eq_div_cos {θ : ℝ} (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) :
    polarCurveRadius θ = planarParamX (polarCurveSlope θ) / Real.cos θ := by
  have hc := Real.cos_pos_of_mem_Ioo hθ
  rw [polarCurveRadius, show 1 + Real.tan θ ^ 2 = (1 / Real.cos θ) ^ 2 by
    field_simp [hc.ne']; linarith [cos_sq_mul_one_add_tan_sq hc.ne'],
    Real.sqrt_sq (by positivity), mul_one_div]
private lemma hasDerivAt_polarCurveSlope {θ : ℝ} (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) :
    HasDerivAt polarCurveSlope
      ((deriv polarSlopeRatio (polarCurveSlope θ))⁻¹ * (1 / Real.cos θ ^ 2)) θ :=
  ((hasDerivAt_slopeOfRatio (Real.tan θ)).comp θ (Real.hasDerivAt_tan
    (Real.cos_pos_of_mem_Ioo hθ).ne')).congr_deriv (by simp only [polarCurveSlope, one_div])
private lemma hasDerivAt_polarCurveRadius {θ : ℝ} (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) :
    let p := polarCurveSlope θ
    HasDerivAt polarCurveRadius (1 / (Real.sqrt (p ^ 2 + 1) * Real.cos θ ^ 3) +
      planarParamX p * Real.tan θ / Real.cos θ) θ := by
  intro p; set x := planarParamX p; set s := Real.sqrt (p ^ 2 + 1)
  have hc := Real.cos_pos_of_mem_Ioo hθ
  have hdx' : HasDerivAt planarParamX ((s - p * x) / (2 * s ^ 2)) p := (hasDerivAt_planarParamX
    p).congr_deriv (by simp [s, x, Real.sq_sqrt (by positivity : 0 ≤ p ^ 2 + 1)])
  have hpsr : deriv polarSlopeRatio p = (s - p * x) / (2 * s) :=
    (hasDerivAt_polarSlopeRatio p).deriv
  have hne : s - p * x ≠ 0 := fun h0 ↦ lt_irrefl (0 : ℝ) (by
    have hp := deriv_planarParamX_pos p
    rwa [(hasDerivAt_planarParamX p).deriv, h0, zero_div] at hp)
  refine (((hdx'.comp θ (hasDerivAt_polarCurveSlope hθ)).div (Real.hasDerivAt_cos θ)
    hc.ne').congr_of_eventuallyEq ((isOpen_Ioo.mem_nhds hθ |> Filter.eventually_of_mem)
      fun _ ht ↦ polarCurveRadius_eq_div_cos ht)).congr_deriv ?_
  rw [hpsr, Real.tan_eq_sin_div_cos]; field_simp [hc.ne', (by positivity : 0 < s).ne', hne]
  dsimp only [Function.comp_apply]; ring
private lemma polarCurveRadius_ode_on_Ioo {θ : ℝ} (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) :
    DifferentiableAt ℝ polarCurveRadius θ ∧
      polarCurveRadius θ ^ 2 + deriv polarCurveRadius θ ^ 2 = 1 / Real.cos θ ^ 4 := by
  have hd := hasDerivAt_polarCurveRadius hθ; refine ⟨hd.differentiableAt, ?_⟩
  rw [polarCurveRadius_eq_div_cos hθ, hd.deriv]
  set p := polarCurveSlope θ; set x := planarParamX p; set s := Real.sqrt (p ^ 2 + 1)
  have hc := Real.cos_pos_of_mem_Ioo hθ
  have hp_eq : p = Real.tan θ + x * s := by
    have h : p - x * s = Real.tan θ := polarSlopeRatio_slopeOfRatio (Real.tan θ); linarith
  have hs2 : s ^ 2 = (Real.tan θ + x * s) ^ 2 + 1 := hp_eq ▸ Real.sq_sqrt (by positivity)
  field_simp [hc.ne', (by positivity : 0 < s).ne']; linear_combination
    (x ^ 2 * s ^ 2 * Real.cos θ ^ 2 - 1) * cos_sq_mul_one_add_tan_sq hc.ne' - Real.cos θ ^ 2 * hs2

/-- Existence, `C^∞` smoothness, `(1)`, `(2)` for `±r₁`, and `C^8` cutoff `rExt`. -/
theorem polar_interception_solution_exists :
    ∃ r₁ rExt : ℝ → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) r₁ (Ioo (-(Real.pi / 2)) (Real.pi / 2)) ∧
      (∀ θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), r₁ (-θ) = -r₁ θ) ∧
      (∀ θ ∈ Ioo (0 : ℝ) (Real.pi / 2), 0 < r₁ θ) ∧ r₁ 0 = 0 ∧
      (∀ θ ∈ Ico (0 : ℝ) (Real.pi / 2), SatisfiesPolarArcLength r₁ θ) ∧
      SatisfiesPolarInterceptionODE r₁ ∧ SatisfiesPolarInterceptionODE (fun θ ↦ -r₁ θ) ∧
      ContDiff ℝ 8 rExt ∧ (∀ᶠ θ in nhds (0 : ℝ), rExt θ = r₁ θ) ∧ rExt 0 = 0 ∧ deriv rExt 0 = 1 ∧
      (∀ᶠ θ in nhds (0 : ℝ), rExt θ ^ 2 + deriv rExt θ ^ 2 = 1 / Real.cos θ ^ 4) ∧
      (fun θ ↦ -rExt θ) 0 = 0 ∧ deriv (fun θ ↦ -rExt θ) 0 = -1 ∧ (∀ᶠ θ in nhds (0 : ℝ),
        (-rExt θ) ^ 2 + deriv (fun θ ↦ -rExt θ) θ ^ 2 = 1 / Real.cos θ ^ 4) := by
  have hr_cd : ContDiffOn ℝ (⊤ : ℕ∞) polarCurveRadius (Ioo (-(π / 2)) (π / 2)) :=
    isOpen_Ioo.contDiffOn_iff.mpr fun θ hθ ↦
      let htc : ContDiffAt ℝ (⊤ : ℕ∞) Real.tan θ :=
        (Real.contDiffAt_tan.mpr (Real.cos_pos_of_mem_Ioo hθ).ne').of_le (mod_cast le_top)
      (planarParamX_contDiff_infty.contDiffAt.comp θ (slopeOfRatio_contDiff.contDiffAt.comp θ
        htc)).mul ((contDiffAt_const.add (htc.pow 2)).sqrt (by positivity))
  have hcs0 : polarCurveSlope 0 = 0 := by simp [polarCurveSlope, Real.tan_zero,
    (congrArg slopeOfRatio polarSlopeRatio_zero.symm).trans (slopeOfRatio_polarSlopeRatio 0)]
  have hr0 : polarCurveRadius 0 = 0 := by simp [polarCurveRadius, hcs0]
  have hr_neg : ∀ θ ∈ Ioo (-(π / 2)) (π / 2), polarCurveRadius (-θ) = -polarCurveRadius θ := by
    have hsn (s : ℝ) : slopeOfRatio (-s) = -slopeOfRatio s := polarSlopeRatio_strictMono.injective
      (by rw [polarSlopeRatio_slopeOfRatio, polarSlopeRatio_neg, polarSlopeRatio_slopeOfRatio])
    intro θ _; simp [polarCurveRadius, polarCurveSlope, Real.tan_neg, hsn, planarParamX_neg_eq]
  have hr_pos : ∀ θ ∈ Ioo (0 : ℝ) (π / 2), 0 < polarCurveRadius θ := fun θ hθ ↦ by
    have hpp : 0 < polarCurveSlope θ := by
      rw [← polarSlopeRatio_strictMono.lt_iff_lt, polarCurveSlope, polarSlopeRatio_slopeOfRatio,
        polarSlopeRatio_zero, Real.tan_eq_sin_div_cos]
      exact div_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos]))
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)
    exact mul_pos (planarParam_bounds hpp).1 (Real.sqrt_pos.mpr (by positivity))
  have harc : ∀ θ ∈ Ico (0 : ℝ) (π / 2), SatisfiesPolarArcLength polarCurveRadius θ := fun θ hθ ↦ by
    have hsub : uIcc 0 θ ⊆ Ioo (-(π / 2)) (π / 2) := fun t ht ↦
      uIcc_of_le hθ.1 ▸ ht |> fun h ↦ ⟨by linarith [h.1, Real.pi_pos], lt_of_le_of_lt h.2 hθ.2⟩
    rw [SatisfiesPolarArcLength_def, intervalIntegral.integral_congr (g := fun t ↦
        1 / Real.cos t ^ 2) fun t ht ↦ by have _ := Real.cos_pos_of_mem_Ioo (hsub ht); rw
        [(polarCurveRadius_ode_on_Ioo (hsub ht)).2, show 1 / Real.cos t ^ 4 =
        (1 / Real.cos t ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)],
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Real.tan) (fun t ht ↦
        Real.hasDerivAt_tan_of_mem_Ioo (hsub ht)) ((continuousOn_const.div
        (Real.continuous_cos.pow 2).continuousOn fun t ht ↦ pow_ne_zero 2
        (Real.cos_pos_of_mem_Ioo (hsub ht)).ne').intervalIntegrable)]; simp
  have hode_pos : SatisfiesPolarInterceptionODE polarCurveRadius := by
    rw [SatisfiesPolarInterceptionODE_def]
    exact ⟨hr0, fun θ hθ ↦ polarCurveRadius_ode_on_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩⟩
  have hode_neg : SatisfiesPolarInterceptionODE (fun θ ↦ -polarCurveRadius θ) := by
    rw [SatisfiesPolarInterceptionODE_def]; refine ⟨by simp [hr0], fun θ hθ ↦ ?_⟩
    have h := polarCurveRadius_ode_on_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    exact ⟨h.1.hasDerivAt.neg.differentiableAt, by
      rw [show deriv (fun t ↦ -polarCurveRadius t) θ = -deriv polarCurveRadius θ from
        h.1.hasDerivAt.neg.deriv, neg_sq, neg_sq]; exact h.2⟩
  let b : ContDiffBump (0 : ℝ) := ⟨π / 4, π / 3, by positivity, by linarith [Real.pi_pos]⟩
  let rExt : ℝ → ℝ := fun θ ↦ b θ * polarCurveRadius θ
  have hrExt_8 : ContDiff ℝ 8 rExt := (contDiff_iff_contDiffAt.mpr fun θ ↦ by
    by_cases hθ : θ ∈ Ioo (-(π / 2)) (π / 2)
    · exact b.contDiff.contDiffAt.mul (hr_cd.contDiffAt (isOpen_Ioo.mem_nhds hθ))
    · have hgt : b.rOut < dist θ 0 := by
        rw [dist_zero_right, Real.norm_eq_abs]; simp only [b, mem_Ioo, not_and, not_lt] at hθ ⊢
        exact lt_of_lt_of_le (by linarith [Real.pi_pos] : π / 3 < π / 2) (if h1 : -(π / 2) < θ
          then (hθ h1).trans (le_abs_self θ) else by linarith [neg_le_abs θ])
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (Filter.Eventually.mono
        ((isOpen_lt continuous_const (Continuous.dist continuous_id continuous_const)).mem_nhds hgt)
        fun t ht ↦ mul_eq_zero.mpr (Or.inl (b.zero_of_le_dist (by simpa using ht.le))))
    ).of_le (WithTop.coe_le_coe.mpr le_top)
  have hev : ∀ᶠ θ in nhds (0 : ℝ), rExt θ = polarCurveRadius θ :=
    b.eventuallyEq_one.mono fun θ hθ ↦ by simp [rExt, hθ]
  have h0mem : (0 : ℝ) ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith [Real.pi_pos], Real.pi_div_two_pos⟩
  have hrExt_d0 : deriv rExt 0 = 1 := by
    rw [(Filter.EventuallyEq.deriv hev).self_of_nhds, (hasDerivAt_polarCurveRadius h0mem).deriv]
    simp [hcs0]
  have hrExt_ode : ∀ᶠ θ in nhds (0 : ℝ), rExt θ ^ 2 + deriv rExt θ ^ 2 = 1 / Real.cos θ ^ 4 := by
    filter_upwards [hev, Filter.EventuallyEq.deriv hev, isOpen_Ioo.mem_nhds h0mem] with θ h1 h2 hθ
    rw [h1, h2]; exact (polarCurveRadius_ode_on_Ioo hθ).2
  have hneg_d : ∀ θ : ℝ, deriv (fun t ↦ -rExt t) θ = -deriv rExt θ := fun θ ↦ ((hrExt_8.of_le
    (by decide : (1 : WithTop ℕ∞) ≤ 8)).differentiable one_ne_zero θ).hasDerivAt.neg.deriv
  exact ⟨polarCurveRadius, rExt, hr_cd, hr_neg, hr_pos, hr0, harc, hode_pos, hode_neg, hrExt_8,
    hev, by rw [hev.self_of_nhds, hr0], hrExt_d0, hrExt_ode, by simp [hev.self_of_nhds, hr0],
    by rw [hneg_d 0, hrExt_d0], hrExt_ode.mono fun θ hθ ↦ by
      rw [hneg_d θ, neg_sq, neg_sq]; exact hθ⟩

/-- Taylor expansion `r₁(θ) = θ + θ^3 / 6 + 7 θ^5 / 40 + 43 θ^7 / 720 + O(θ^9)`, opposite-branch
expansion for `-r₁`, and non-intersection `r₁(θ) cos θ < 1` with `x = 1` on `(0, π/2)`. -/
theorem polar_interception_solution_taylor :
    ∃ r₁ : ℝ → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) r₁ (Ioo (-(Real.pi / 2)) (Real.pi / 2)) ∧
      (∀ θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), r₁ (-θ) = -r₁ θ) ∧
      (∀ θ ∈ Ioo (0 : ℝ) (Real.pi / 2), 0 < r₁ θ) ∧ r₁ 0 = 0 ∧
      (∀ θ ∈ Ico (0 : ℝ) (Real.pi / 2), SatisfiesPolarArcLength r₁ θ) ∧
      SatisfiesPolarInterceptionODE r₁ ∧ SatisfiesPolarInterceptionODE (fun θ ↦ -r₁ θ) ∧
      (fun θ : ℝ ↦ r₁ θ - planarPolarSeries θ) =O[nhds 0] (fun θ ↦ θ ^ 9) ∧
      (fun θ : ℝ ↦ (-r₁ θ) - (-planarPolarSeries θ)) =O[nhds 0] (fun θ ↦ θ ^ 9) ∧
      (∀ θ ∈ Ioo (0 : ℝ) (Real.pi / 2), r₁ θ * Real.cos θ < 1) := by
  obtain ⟨r₁, rExt, hr₁_cd, hr₁_neg, hr₁_pos, hr₁_0, hr₁_arc, hr₁_ode, hr₁_neg_ode,
    hrExt_cd, hev, hrExt_0, hrExt_d0, hrExt_ode, hneg_0, hneg_d0, hneg_ode⟩ :=
    polar_interception_solution_exists
  have htay_pos := (polar_ode_taylor_expansion hrExt_0 hrExt_cd hrExt_ode).2.2.2.2.2
  have hr₁_tay : (fun θ : ℝ ↦ r₁ θ - planarPolarSeries θ) =O[nhds 0] (fun θ ↦ θ ^ 9) :=
    htay_pos.congr' (hev.mono fun θ hθ ↦ by dsimp only; rw [hθ, hrExt_d0, one_mul])
      EventuallyEq.rfl
  have htay_neg := (polar_ode_taylor_expansion hneg_0 hrExt_cd.neg hneg_ode).2.2.2.2.2
  have hr₁_neg_tay :
      (fun θ : ℝ ↦ (-r₁ θ) - (-planarPolarSeries θ)) =O[nhds 0] (fun θ ↦ θ ^ 9) :=
    htay_neg.congr' (hev.mono fun θ hθ ↦ by dsimp only; rw [hθ, hneg_d0]; ring) EventuallyEq.rfl
  have hnonint : ∀ θ ∈ Ioo (0 : ℝ) (Real.pi / 2), r₁ θ * Real.cos θ < 1 := by
    intro θ hθ
    have hsub : Icc (0 : ℝ) θ ⊆ Ioo (-(Real.pi / 2)) (Real.pi / 2) := fun t ht ↦
      ⟨by linarith [ht.1, Real.pi_pos], lt_of_le_of_lt ht.2 hθ.2⟩
    have hcd1 : ContDiffOn ℝ 1 r₁ (Icc (0 : ℝ) θ) :=
      (hr₁_cd.mono hsub).of_le (WithTop.coe_le_coe.mpr le_top)
    have hni := polar_arcLength_nonintersect hr₁_0 hθ hcd1 (hr₁_arc θ ⟨hθ.1.le, hθ.2⟩)
    rwa [abs_of_pos (hr₁_pos θ hθ)] at hni
  exact ⟨r₁, hr₁_cd, hr₁_neg, hr₁_pos, hr₁_0, hr₁_arc, hr₁_ode, hr₁_neg_ode,
    hr₁_tay, hr₁_neg_tay, hnonint⟩

/-! ### Kamke 5-Step Reduction (`untitled-2.tex:97-109`) -/
/-- **Kamke Step 1 (algebraic, Sect. 1.460)**: `(r cos^2 θ)^2 = (a sin u)^2`. -/
theorem kamke_step1_polar_alg {r u : ℝ → ℝ} {θ dr a : ℝ}
    (hcos : Real.cos θ ≠ 0) (hsin : Real.sin (u θ) ≠ 0)
    (hode : r θ ^ 2 + dr ^ 2 = a ^ 2 / Real.cos θ ^ 4) (hsub : dr = r θ * Real.cot (u θ)) :
    (r θ * Real.cos θ ^ 2) ^ 2 = (a * Real.sin (u θ)) ^ 2 := by
  rw [hsub, Real.cot_eq_cos_div_sin] at hode; field_simp [hsin, hcos] at hode ⊢
  linear_combination hode - r θ ^ 2 * Real.cos θ ^ 4 * Real.sin_sq_add_cos_sq (u θ)

/-- **Kamke Step 1 (Sect. 1.460)**: `r cos^2 θ = ±a sin u` and `u' + 2 tan u tan θ = 1`. -/
theorem kamke_step1_polar_ode {r u : ℝ → ℝ} {θ dr du a : ℝ}
    (ha : a ≠ 0) (hcos : Real.cos θ ≠ 0)
    (hsin : Real.sin (u θ) ≠ 0) (hcosu : Real.cos (u θ) ≠ 0)
    (hr : HasDerivAt r dr θ) (hu : HasDerivAt u du θ)
    (hode : ∀ᶠ t in nhds θ, r t ^ 2 + deriv r t ^ 2 = a ^ 2 / Real.cos t ^ 4)
    (hsub : ∀ᶠ t in nhds θ, deriv r t = r t * Real.cot (u t)) :
    (∃ s : ℝ, (s = a ∨ s = -a) ∧ ∀ᶠ t in nhds θ, r t * Real.cos t ^ 2 = s * Real.sin (u t)) ∧
      du + 2 * Real.tan (u θ) * Real.tan θ = 1 := by
  have hr0 : r θ ≠ 0 := fun h0 ↦ by
    have h1 := hode.self_of_nhds
    have h2 := hsub.self_of_nhds
    rw [h0, zero_mul, hr.deriv] at h2
    rw [h0, hr.deriv, h2, zero_pow two_ne_zero, add_zero] at h1
    exact ha (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp h1.symm).resolve_right (pow_ne_zero 4 hcos)))
  have hsq_ev : ∀ᶠ t in nhds θ, (r t * Real.cos t ^ 2) ^ 2 = (a * Real.sin (u t)) ^ 2 := by
    filter_upwards [hode, hsub, Real.continuous_cos.continuousAt.eventually_ne hcos,
      (Real.continuous_sin.continuousAt.comp hu.continuousAt).eventually_ne hsin] with
      t ht1 ht2 hc hs; exact kamke_step1_polar_alg hc hs ht1 ht2
  obtain ⟨s, hs_eq, hsign⟩ : ∃ s : ℝ, (s = a ∨ s = -a) ∧
      ∀ᶠ t in nhds θ, r t * Real.cos t ^ 2 = s * Real.sin (u t) := by
    have hl : ContinuousAt (fun t ↦ r t * Real.cos t ^ 2) θ :=
      hr.continuousAt.mul (Real.continuous_cos.pow 2).continuousAt
    have hr' : ContinuousAt (fun t ↦ a * Real.sin (u t)) θ :=
      continuousAt_const.mul (Real.continuous_sin.continuousAt.comp hu.continuousAt)
    have hrc2_ne : r θ * Real.cos θ ^ 2 ≠ 0 := mul_ne_zero hr0 (pow_ne_zero 2 hcos)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_ev.self_of_nhds with h0 | h0
    · exact ⟨a, Or.inl rfl, (hsq_ev.and ((hl.add hr').eventually_ne (y := 0) fun h ↦
        hrc2_ne (by dsimp at h; linarith))).mono fun t ⟨hs, h⟩ ↦
        (sq_eq_sq_iff_eq_or_eq_neg.mp hs).resolve_right fun h' ↦ h (by dsimp; linarith)⟩
    · refine ⟨-a, Or.inr rfl, (hsq_ev.and ((hl.sub hr').eventually_ne (y := 0) fun h ↦
        hrc2_ne (by dsimp at h; linarith))).mono fun t ⟨hs, h⟩ ↦ by
        linarith [(sq_eq_sq_iff_eq_or_eq_neg.mp hs).resolve_left fun h' ↦ h (by dsimp; linarith)]⟩
  have hcore : Real.cos (u θ) * Real.cos θ - 2 * Real.sin (u θ) * Real.sin θ -
      Real.cos (u θ) * du * Real.cos θ = 0 := by
    have h := (hr.mul ((Real.hasDerivAt_cos θ).pow 2)).unique
      ((((Real.hasDerivAt_sin (u θ)).comp θ hu).const_mul s).congr_of_eventuallyEq hsign)
    dsimp only [Pi.pow_apply] at h; norm_num at h
    rw [show dr = r θ * (Real.cos (u θ) / Real.sin (u θ)) by
        have h' := hsub.self_of_nhds; rwa [hr.deriv, Real.cot_eq_cos_div_sin] at h',
      show r θ = s * Real.sin (u θ) / Real.cos θ ^ 2 by
        rw [← hsign.self_of_nhds]; field_simp [hcos]] at h
    field_simp [hsin, hcos] at h; exact (mul_eq_zero.mp (by linear_combination h :
      s * _ = 0)).resolve_left (by rcases hs_eq with rfl | rfl <;> simp [ha])
  refine ⟨⟨s, hs_eq, hsign⟩, ?_⟩
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]; field_simp [hcos, hcosu]; linarith

/-- **Kamke Step 2 (Sect. 1.81)**: `(ξ^2 + 1) η' = (η^2 + 1)(1 - 2 ξ η)`. -/
theorem kamke_step2_abel {u η : ℝ → ℝ} {θ du dη : ℝ}
    (hcosθ : Real.cos θ ≠ 0) (hcosu : Real.cos (u θ) ≠ 0)
    (hu : HasDerivAt u du θ) (hη : HasDerivAt η dη (Real.tan θ))
    (hsub : ∀ᶠ t in nhds θ, η (Real.tan t) = Real.tan (u t))
    (hode1 : du + 2 * Real.tan (u θ) * Real.tan θ = 1) :
    let ξ := Real.tan θ; (ξ ^ 2 + 1) * dη = (η ξ ^ 2 + 1) * (1 - 2 * ξ * η ξ) := by
  intro ξ; have hdeq := (hη.comp θ (Real.hasDerivAt_tan hcosθ)).unique
    (((Real.hasDerivAt_tan hcosu).comp θ hu).congr_of_eventuallyEq hsub)
  have hη_eq : η ξ = Real.tan (u θ) := hsub.self_of_nhds
  rw [show 1 / Real.cos θ ^ 2 = ξ ^ 2 + 1 by
        dsimp [ξ]; field_simp [hcosθ]; linarith [cos_sq_mul_one_add_tan_sq hcosθ],
      show 1 / Real.cos (u θ) ^ 2 = η ξ ^ 2 + 1 by
        rw [hη_eq]; field_simp [hcosu]; linarith [cos_sq_mul_one_add_tan_sq hcosu],
      show du = 1 - 2 * ξ * η ξ by rw [hη_eq]; linarith [hode1]] at hdeq; linarith

/-- **Kamke Step 3 (Sect. 1.151)**: `ξ^7 z' + 2(ξ^2 + 1) z^3 + 5 ξ^3 z^2 = 0`. -/
theorem kamke_step3_abel {η z : ℝ → ℝ} {ξ dη dz : ℝ}
    (hξ : ξ ≠ 0) (hη : HasDerivAt η dη ξ) (hz : HasDerivAt z dz ξ)
    (hsub : ∀ᶠ t in nhds ξ, t ^ 4 * η t = (t ^ 2 + 1) * z t + t ^ 3)
    (hode2 : (ξ ^ 2 + 1) * dη = (η ξ ^ 2 + 1) * (1 - 2 * ξ * η ξ)) :
    ξ ^ 7 * dz + 2 * (ξ ^ 2 + 1) * z ξ ^ 3 + 5 * ξ ^ 3 * z ξ ^ 2 = 0 := by
  have hdeq := (((hasDerivAt_pow 4 ξ).mul hη).congr_deriv (by ring : _ = 4 * ξ ^ 3 * η ξ +
    ξ ^ 4 * dη)).unique ((((((hasDerivAt_pow 2 ξ).add_const 1).mul hz).add
    (hasDerivAt_pow 3 ξ)).congr_deriv (by ring : _ = 2 * ξ * z ξ + (ξ ^ 2 + 1) * dz +
    3 * ξ ^ 2)).congr_of_eventuallyEq hsub)
  set A : ℝ := ξ ^ 4 * η ξ
  have hcomb : (A ^ 2 + ξ ^ 8) * (ξ ^ 4 - 2 * ξ * A) = ξ ^ 8 * (ξ ^ 2 + 1) *
      (2 * ξ * z ξ + (ξ ^ 2 + 1) * dz + 3 * ξ ^ 2) - 4 * ξ ^ 7 * (ξ ^ 2 + 1) * A := by
    linear_combination -ξ ^ 12 * hode2 + ξ ^ 8 * (ξ ^ 2 + 1) * hdeq
  rw [show A = (ξ ^ 2 + 1) * z ξ + ξ ^ 3 from hsub.self_of_nhds] at hcomb
  exact (mul_eq_zero.mp (by linear_combination -hcomb :
    ξ * (ξ ^ 2 + 1) ^ 2 * _ = 0)).resolve_left (mul_ne_zero hξ (pow_ne_zero 2 (by positivity)))

/-- **Kamke Step 4 (Sect. 1.185)**: `ξ^7 v v' = 2(ξ^2 + 1) + 5 ξ^3 v`. -/
theorem kamke_step4_ode {z v : ℝ → ℝ} {ξ dz dv : ℝ}
    (hz0 : z ξ ≠ 0) (hz : HasDerivAt z dz ξ) (hv : HasDerivAt v dv ξ)
    (hsub : ∀ᶠ t in nhds ξ, v t = (z t)⁻¹)
    (hode3 : ξ ^ 7 * dz + 2 * (ξ ^ 2 + 1) * z ξ ^ 3 + 5 * ξ ^ 3 * z ξ ^ 2 = 0) :
    ξ ^ 7 * v ξ * dv = 2 * (ξ ^ 2 + 1) + 5 * ξ ^ 3 * v ξ := by
  have hdv : dv = -dz / z ξ ^ 2 := by
    have h1 := (hz.inv hz0).unique (hv.congr_of_eventuallyEq (hsub.mono fun _ h ↦ h.symm)); linarith
  rw [hdv, hsub.self_of_nhds]; field_simp [hz0]; linear_combination -hode3

/-- **Kamke Step 5 (Sect. 1.185)**: `dξ/dw - ξ w / (2(w^2 + 1)) + 1 / (2(w^2 + 1)) = 0`. -/
theorem kamke_step5_linear_ode {ξ v : ℝ → ℝ} {w dξ dv : ℝ}
    (hξ0 : ξ w ≠ 0) (hξ : HasDerivAt ξ dξ w) (hv : HasDerivAt v dv (ξ w))
    (hsub : ∀ᶠ t in nhds w, ξ t * t = ξ t ^ 3 * v (ξ t) + 1)
    (hode4 : ξ w ^ 7 * v (ξ w) * dv = 2 * (ξ w ^ 2 + 1) + 5 * ξ w ^ 3 * v (ξ w)) :
    dξ - ξ w * w / (2 * (w ^ 2 + 1)) + 1 / (2 * (w ^ 2 + 1)) = 0 := by
  have hdeq : dξ * w + ξ w = (3 * ξ w ^ 2 * v (ξ w) + ξ w ^ 3 * dv) * dξ := by
    have h := (hξ.mul (hasDerivAt_id w)).unique
      ((((hξ.pow 3).mul (hv.comp w hξ)).add_const 1).congr_of_eventuallyEq hsub)
    dsimp only [Function.comp, id_eq, Pi.pow_apply] at h; norm_num at h; linarith
  set P : ℝ := ξ w ^ 3 * v (ξ w); have h1 : ξ w * P * (dξ * w + ξ w) = (3 * P ^ 2 +
      (2 * (ξ w ^ 2 + 1) + 5 * P)) * dξ := by
    rw [show 2 * (ξ w ^ 2 + 1) + 5 * P = ξ w ^ 7 * v (ξ w) * dv by dsimp [P]; linarith [hode4]]
    linear_combination ξ w ^ 4 * v (ξ w) * hdeq
  rw [show P = ξ w * w - 1 by dsimp [P]; linarith [hsub.self_of_nhds]] at h1
  have hlin := (mul_eq_zero.mp (by linear_combination -h1 :
    ξ w ^ 2 * (2 * (w ^ 2 + 1) * dξ - ξ w * w + 1) = 0)).resolve_left (pow_ne_zero 2 hξ0)
  field_simp [(by positivity : 2 * (w ^ 2 + 1) ≠ 0)]; linarith

private lemma mem_Ioo_of_mem_uIcc {s₀ s₁ s : ℝ} (hs₀ : s₀ ∈ Ioo (-(π / 2)) (π / 2))
    (hs₁ : s₁ ∈ Ioo (-(π / 2)) (π / 2)) (hs : s ∈ uIcc s₀ s₁) : s ∈ Ioo (-(π / 2)) (π / 2) := by
  rcases le_total s₀ s₁ with h | h
  · rw [uIcc_of_le h] at hs; exact ⟨lt_of_lt_of_le hs₀.1 hs.1, lt_of_le_of_lt hs.2 hs₁.2⟩
  · rw [uIcc_of_ge h] at hs; exact ⟨lt_of_lt_of_le hs₁.1 hs.1, lt_of_le_of_lt hs.2 hs₀.2⟩
private lemma integral_tan_sub {s₀ s₁ : ℝ} {f : ℝ → ℝ}
    (hs₀ : s₀ ∈ Ioo (-(π / 2)) (π / 2)) (hs₁ : s₁ ∈ Ioo (-(π / 2)) (π / 2)) (hf : Continuous f) :
    ∫ s in s₀..s₁, f (Real.tan s) * (1 / Real.cos s ^ 2) =
      ∫ w in (Real.tan s₀)..(Real.tan s₁), f w :=
  intervalIntegral.integral_comp_mul_deriv
    (fun _ hs ↦ Real.hasDerivAt_tan (Real.cos_pos_of_mem_Ioo (mem_Ioo_of_mem_uIcc hs₀ hs₁ hs)).ne')
    (continuousOn_const.div (Real.continuous_cos.pow 2).continuousOn fun _ hs ↦
      pow_ne_zero 2 (Real.cos_pos_of_mem_Ioo (mem_Ioo_of_mem_uIcc hs₀ hs₁ hs)).ne') hf

/-- Step 5 quadrature via `(w^2 + 1)^(-1/4)` and `w = tan s`, yielding `(5)`. -/
theorem kamke_step5_quadrature {ξ dξ : ℝ → ℝ} {s₀ s₁ : ℝ}
    (hs₀ : s₀ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) (hs₁ : s₁ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hξ : ∀ w ∈ uIcc (Real.tan s₀) (Real.tan s₁), HasDerivAt ξ (dξ w) w)
    (hode5 : ∀ w ∈ uIcc (Real.tan s₀) (Real.tan s₁),
      dξ w - ξ w * w / (2 * (w ^ 2 + 1)) + 1 / (2 * (w ^ 2 + 1)) = 0) :
    (ξ (Real.tan s₁) * (Real.tan s₁ ^ 2 + 1) ^ (-(1 : ℝ) / 4) -
        ξ (Real.tan s₀) * (Real.tan s₀ ^ 2 + 1) ^ (-(1 : ℝ) / 4) =
      -∫ s in s₀..s₁, Real.sqrt (Real.cos s) / 2) ∧ ((ξ (Real.tan s₁) + Real.tan s₁) *
        (Real.tan s₁ ^ 2 + 1) ^ (-(1 : ℝ) / 4) - (ξ (Real.tan s₀) + Real.tan s₀) *
        (Real.tan s₀ ^ 2 + 1) ^ (-(1 : ℝ) / 4) =
      ∫ w in (Real.tan s₀)..(Real.tan s₁), 1 / (2 * (w ^ 2 + 1) ^ ((1 : ℝ) / 4))) := by
  have hifac (w : ℝ) : HasDerivAt (fun t : ℝ ↦ (t ^ 2 + 1) ^ (-(1 : ℝ) / 4))
      (-(w / (2 * (w ^ 2 + 1))) * (w ^ 2 + 1) ^ (-(1 : ℝ) / 4)) w := by
    have hb : 0 < w ^ 2 + 1 := (by positivity)
    refine (((hasDerivAt_pow 2 w).add_const 1).rpow_const (Or.inl hb.ne')).congr_deriv ?_
    rw [show -(1 : ℝ) / 4 - 1 = -(1 : ℝ) + (-(1 : ℝ) / 4) by norm_num, Real.rpow_add hb,
      Real.rpow_neg_one]; norm_num; field_simp [hb.ne']; ring
  have hlin w (hw : w ∈ uIcc (Real.tan s₀) (Real.tan s₁)) :
      dξ w = (ξ w * w - 1) / (2 * (w ^ 2 + 1)) := by
    have h := hode5 w hw; field_simp [(by positivity : 2 * (w ^ 2 + 1) ≠ 0)] at h ⊢; linarith
  have hcr (p : ℝ) : Continuous (fun w : ℝ ↦ 1 / (2 * (w ^ 2 + 1) ^ p)) := continuous_const.div
    (continuous_const.mul (((continuous_pow 2).add continuous_const).rpow_const fun t : ℝ ↦
      Or.inl (by positivity : t ^ 2 + 1 ≠ 0))) fun _ ↦ by positivity
  have hd1 w (hw : w ∈ uIcc (Real.tan s₀) (Real.tan s₁)) : HasDerivAt (fun t : ℝ ↦
      ξ t * (t ^ 2 + 1) ^ (-(1 : ℝ) / 4)) (-(1 / (2 * (w ^ 2 + 1) ^ ((5 : ℝ) / 4)))) w :=
    ((hξ w hw).mul (hifac w)).congr_deriv (by
      have hb : 0 < w ^ 2 + 1 := (by positivity); rw [hlin w hw, neg_div, Real.rpow_neg hb.le,
        show (w ^ 2 + 1) ^ ((5 : ℝ) / 4) = (w ^ 2 + 1) * (w ^ 2 + 1) ^ ((1 : ℝ) / 4) by
          rw [← Real.rpow_one_add' hb.le (by norm_num)]; norm_num]
      field_simp [hb.ne', (Real.rpow_pos_of_pos hb _).ne']; ring)
  have hcov : ∫ s in s₀..s₁, Real.sqrt (Real.cos s) / 2 =
      ∫ w in (Real.tan s₀)..(Real.tan s₁), 1 / (2 * (w ^ 2 + 1) ^ ((5 : ℝ) / 4)) := by
    rw [← integral_tan_sub hs₀ hs₁ (hcr _)]; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hc := Real.cos_pos_of_mem_Ioo (mem_Ioo_of_mem_uIcc hs₀ hs₁ hs)
    rw [show Real.tan s ^ 2 + 1 = Real.cos s ^ (-(2 : ℝ)) by
          rw [Real.rpow_neg hc.le, Real.rpow_two]; field_simp [hc.ne']
          linarith [cos_sq_mul_one_add_tan_sq hc.ne'], ← Real.rpow_mul hc.le,
      show -(2 : ℝ) * ((5 : ℝ) / 4) = -(2 : ℝ) + -((1 : ℝ) / 2) by norm_num, Real.rpow_add hc,
      Real.rpow_neg hc.le, Real.rpow_neg hc.le, Real.rpow_two, ← Real.sqrt_eq_rpow]
    field_simp [hc.ne', (Real.sqrt_pos.mpr hc).ne']
  have hd2 w (hw : w ∈ uIcc (Real.tan s₀) (Real.tan s₁)) : HasDerivAt (fun t : ℝ ↦
      (ξ t + t) * (t ^ 2 + 1) ^ (-(1 : ℝ) / 4)) (1 / (2 * (w ^ 2 + 1) ^ ((1 : ℝ) / 4))) w :=
    (((hξ w hw).add (hasDerivAt_id w)).mul (hifac w)).congr_deriv (by
      have hb : 0 < w ^ 2 + 1 := by positivity
      rw [hlin w hw, neg_div, Real.rpow_neg hb.le]
      dsimp; field_simp [hb.ne', (Real.rpow_pos_of_pos hb _).ne']; ring)
  exact ⟨by
      rw [hcov, ← intervalIntegral.integral_neg,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hd1 ((hcr _).neg.intervalIntegrable _ _)],
    (intervalIntegral.integral_eq_sub_of_hasDerivAt hd2 ((hcr _).intervalIntegrable _ _)).symm⟩

/-- Tangent substitution `w = tan s` gives `∫ dw/√(w^2+1) = log ((1 + sin s)/cos s)`. -/
theorem integral_inv_sqrt_sq_add_one_eq_sec {s₀ s₁ : ℝ}
    (hs₀ : s₀ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hs₁ : s₁ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    (∀ s ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2),
        HasDerivAt (fun t : ℝ ↦ Real.log ((1 + Real.sin t) / Real.cos t)) (Real.cos s)⁻¹ s) ∧
      ∫ w in (Real.tan s₀)..(Real.tan s₁), 1 / Real.sqrt (w ^ 2 + 1) = ∫ s in s₀..s₁,
        (Real.cos s)⁻¹ ∧ ∫ s in s₀..s₁, (Real.cos s)⁻¹ = Real.log ((1 + Real.sin s₁) /
          Real.cos s₁) - Real.log ((1 + Real.sin s₀) / Real.cos s₀) := by
  have hd_log : ∀ s ∈ Ioo (-(π / 2)) (π / 2),
      HasDerivAt (fun t : ℝ ↦ Real.log ((1 + Real.sin t) / Real.cos t)) (Real.cos s)⁻¹ s := by
    intro s hs; have hc := Real.cos_pos_of_mem_Ioo hs
    have h1s : 0 < 1 + Real.sin s := by nlinarith [Real.sin_sq_add_cos_sq s, sq_pos_of_pos hc]
    refine ((((Real.hasDerivAt_sin s).const_add 1).div (Real.hasDerivAt_cos s) hc.ne').log
      (div_ne_zero h1s.ne' hc.ne')).congr_deriv ?_
    dsimp; field_simp [hc.ne', h1s.ne']; linarith [Real.sin_sq_add_cos_sq s]
  have hc0 : Continuous (fun w : ℝ ↦ 1 / Real.sqrt (w ^ 2 + 1)) := continuous_const.div
    ((continuous_pow 2).add continuous_const).sqrt fun _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
  refine ⟨hd_log, by
    rw [← integral_tan_sub hs₀ hs₁ hc0]; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hc := Real.cos_pos_of_mem_Ioo (mem_Ioo_of_mem_uIcc hs₀ hs₁ hs)
    rw [show Real.tan s ^ 2 + 1 = (1 / Real.cos s) ^ 2 by
        field_simp [hc.ne']; linarith [cos_sq_mul_one_add_tan_sq hc.ne'],
      Real.sqrt_sq (by positivity)]; field_simp [hc.ne'],
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ hd_log s
      (mem_Ioo_of_mem_uIcc hs₀ hs₁ hs)) (((continuousOn_const.div Real.continuous_cos.continuousOn
        fun s hs ↦ (Real.cos_pos_of_mem_Ioo (mem_Ioo_of_mem_uIcc hs₀ hs₁ hs)).ne').congr
          fun _ _ ↦ (one_div _).symm).intervalIntegrable)⟩

/-- **Chained Kamke 5-step reduction (`untitled-2.tex:97-109`)** from `(2)` to `ξ(w)`. -/
theorem kamke_polar_ode_reduction {r u η z v ξ : ℝ → ℝ} {θ₀ w₀ dr du dη dz dv dξ : ℝ}
    (hcosθ : Real.cos θ₀ ≠ 0) (hsinu : Real.sin (u θ₀) ≠ 0)
    (hcosu : Real.cos (u θ₀) ≠ 0) (htanθ : Real.tan θ₀ ≠ 0) (hz0 : z (Real.tan θ₀) ≠ 0)
    (hξw : ξ w₀ = Real.tan θ₀) (hr : HasDerivAt r dr θ₀) (hu : HasDerivAt u du θ₀)
    (hη : HasDerivAt η dη (Real.tan θ₀)) (hz : HasDerivAt z dz (Real.tan θ₀))
    (hv : HasDerivAt v dv (Real.tan θ₀)) (hξ : HasDerivAt ξ dξ w₀)
    (hode : ∀ᶠ t in nhds θ₀, r t ^ 2 + deriv r t ^ 2 = 1 / Real.cos t ^ 4)
    (hsub1 : ∀ᶠ t in nhds θ₀, deriv r t = r t * Real.cot (u t))
    (hsub2 : ∀ᶠ t in nhds θ₀, η (Real.tan t) = Real.tan (u t))
    (hsub3 : ∀ᶠ s in nhds (Real.tan θ₀), s ^ 4 * η s = (s ^ 2 + 1) * z s + s ^ 3)
    (hsub4 : ∀ᶠ s in nhds (Real.tan θ₀), v s = (z s)⁻¹)
    (hsub5 : ∀ᶠ t in nhds w₀, ξ t * t = ξ t ^ 3 * v (ξ t) + 1) :
    ((r θ₀ * Real.cos θ₀ ^ 2) ^ 2 = Real.sin (u θ₀) ^ 2 ∧
      du + 2 * Real.tan (u θ₀) * Real.tan θ₀ = 1) ∧ ((Real.tan θ₀ ^ 2 + 1) * dη =
      (η (Real.tan θ₀) ^ 2 + 1) * (1 - 2 * Real.tan θ₀ * η (Real.tan θ₀))) ∧
    (Real.tan θ₀ ^ 7 * dz + 2 * (Real.tan θ₀ ^ 2 + 1) * z (Real.tan θ₀) ^ 3 +
      5 * Real.tan θ₀ ^ 3 * z (Real.tan θ₀) ^ 2 = 0) ∧ (Real.tan θ₀ ^ 7 * v (Real.tan θ₀) * dv =
      2 * (Real.tan θ₀ ^ 2 + 1) + 5 * Real.tan θ₀ ^ 3 * v (Real.tan θ₀)) ∧
    (dξ - ξ w₀ * w₀ / (2 * (w₀ ^ 2 + 1)) + 1 / (2 * (w₀ ^ 2 + 1)) = 0) := by
  have h1 := kamke_step1_polar_ode one_ne_zero hcosθ hsinu hcosu hr hu
    (by simpa using hode) hsub1
  have h2 := kamke_step2_abel hcosθ hcosu hu hη hsub2 h1.2
  have h3 := kamke_step3_abel htanθ hη hz hsub3 h2
  have h4 := kamke_step4_ode hz0 hz hv hsub4 h3
  have h1a : (r θ₀ * Real.cos θ₀ ^ 2) ^ 2 = Real.sin (u θ₀) ^ 2 := by
    rcases h1.1 with ⟨s, rfl | rfl, hs⟩ <;> simp [hs.self_of_nhds]
  exact ⟨⟨h1a, h1.2⟩, h2, h3, h4,
    kamke_step5_linear_ode (by rwa [hξw]) hξ (by rwa [hξw]) hsub5 (by rwa [hξw])⟩

/-- Non-vacuity witness for `kamke_polar_ode_reduction` on the genuine interception curve `r₁`,
exhibiting all hypotheses and all five reduced ODE equations. -/
theorem kamke_polar_ode_reduction_witness :
    ∃ (r u η z v ξ : ℝ → ℝ) (θ₀ w₀ dr du dη dz dv dξ : ℝ),
      θ₀ ∈ Ioo (0 : ℝ) (Real.pi / 2) ∧ r θ₀ ≠ 0 ∧ Real.cos θ₀ ≠ 0 ∧
      Real.sin (u θ₀) ≠ 0 ∧ Real.cos (u θ₀) ≠ 0 ∧ Real.tan θ₀ ≠ 0 ∧
      z (Real.tan θ₀) ≠ 0 ∧ ξ w₀ = Real.tan θ₀ ∧
      HasDerivAt r dr θ₀ ∧ HasDerivAt u du θ₀ ∧
      HasDerivAt η dη (Real.tan θ₀) ∧ HasDerivAt z dz (Real.tan θ₀) ∧
      HasDerivAt v dv (Real.tan θ₀) ∧ HasDerivAt ξ dξ w₀ ∧
      (∀ᶠ t in nhds θ₀, r t ^ 2 + deriv r t ^ 2 = 1 / Real.cos t ^ 4) ∧
      (∀ᶠ t in nhds θ₀, deriv r t = r t * Real.cot (u t)) ∧
      (∀ᶠ t in nhds θ₀, η (Real.tan t) = Real.tan (u t)) ∧
      (∀ᶠ s in nhds (Real.tan θ₀), s ^ 4 * η s = (s ^ 2 + 1) * z s + s ^ 3) ∧
      (∀ᶠ s in nhds (Real.tan θ₀), v s = (z s)⁻¹) ∧
      (∀ᶠ t in nhds w₀, ξ t * t = ξ t ^ 3 * v (ξ t) + 1) ∧
      ((r θ₀ * Real.cos θ₀ ^ 2) ^ 2 = Real.sin (u θ₀) ^ 2 ∧
        du + 2 * Real.tan (u θ₀) * Real.tan θ₀ = 1) ∧
      ((Real.tan θ₀ ^ 2 + 1) * dη =
        (η (Real.tan θ₀) ^ 2 + 1) * (1 - 2 * Real.tan θ₀ * η (Real.tan θ₀))) ∧
      (Real.tan θ₀ ^ 7 * dz + 2 * (Real.tan θ₀ ^ 2 + 1) * z (Real.tan θ₀) ^ 3 +
        5 * Real.tan θ₀ ^ 3 * z (Real.tan θ₀) ^ 2 = 0) ∧
      (Real.tan θ₀ ^ 7 * v (Real.tan θ₀) * dv =
        2 * (Real.tan θ₀ ^ 2 + 1) + 5 * Real.tan θ₀ ^ 3 * v (Real.tan θ₀)) ∧
      (dξ - ξ w₀ * w₀ / (2 * (w₀ ^ 2 + 1)) + 1 / (2 * (w₀ ^ 2 + 1)) = 0) := by
  let θ₀ := Real.arctan (polarSlopeRatio 1); have htan0 : Real.tan θ₀ = _ := Real.tan_arctan _
  have hξ₀ : 0 < Real.tan θ₀ :=
    htan0.symm ▸ polarSlopeRatio_zero.symm ▸ polarSlopeRatio_strictMono zero_lt_one
  have hθ₀_Ioo : θ₀ ∈ Ioo (0 : ℝ) (π / 2) :=
    ⟨Real.arctan_pos.mpr (by linarith [htan0, hξ₀]), Real.arctan_lt_pi_div_two _⟩
  have hθ₀_full : θ₀ ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith [hθ₀_Ioo.1, Real.pi_pos], hθ₀_Ioo.2⟩
  let r := polarCurveRadius; let u : ℝ → ℝ := fun t ↦ Real.arctan (polarCurveSlope t) - t
  let η : ℝ → ℝ := fun s ↦ (slopeOfRatio s - s) / (1 + slopeOfRatio s * s)
  let z : ℝ → ℝ := fun s ↦ (s ^ 4 * η s - s ^ 3) / (s ^ 2 + 1)
  let v : ℝ → ℝ := fun s ↦ (z s)⁻¹; let ξ : ℝ → ℝ := fun w ↦ polarSlopeRatio (-w)
  have hpt0 : slopeOfRatio (Real.tan θ₀) = 1 := by rw [htan0, slopeOfRatio_polarSlopeRatio]
  have hη_d := ((hasDerivAt_slopeOfRatio (Real.tan θ₀)).sub (hasDerivAt_id _)).div
    ((hasDerivAt_const _ (1 : ℝ)).add ((hasDerivAt_slopeOfRatio _).mul (hasDerivAt_id _)))
    (by dsimp; rw [hpt0]; positivity)
  have hz_d := (((hasDerivAt_pow 4 (Real.tan θ₀)).mul hη_d).sub (hasDerivAt_pow 3
    (Real.tan θ₀))).div ((hasDerivAt_pow 2 (Real.tan θ₀)).add_const 1) (by positivity)
  have hzq : ∀ w : ℝ, w < 0 → z (ξ w) = -(ξ w ^ 3) / (1 - ξ w * w) := fun w hw ↦ by
    have hξp : 0 < ξ w := polarSlopeRatio_zero.symm ▸ polarSlopeRatio_strictMono (neg_pos.mpr hw)
    dsimp [z, η]; rw [slopeOfRatio_polarSlopeRatio (-w), show 1 + -w * ξ w = 1 - ξ w * w by ring]
    field_simp [(by nlinarith : 1 - ξ w * w ≠ 0)]; ring
  have h1eq : ξ (-1) = Real.tan θ₀ := by simp [ξ, htan0]
  have hz0_ne : z (Real.tan θ₀) ≠ 0 := by
    rw [← h1eq, hzq (-1) (by norm_num), h1eq]
    exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 3 hξ₀.ne')) (by linarith [hξ₀])
  have hξ_d := (hasDerivAt_polarSlopeRatio (-(-1 : ℝ))).comp (-1 : ℝ) (hasDerivAt_id (-1)).neg
  have hu_all : ∀ t ∈ Ioo (0 : ℝ) (π / 2), 0 < Real.sin (u t) ∧ 0 < Real.cos (u t) ∧
      deriv r t = r t * Real.cot (u t) ∧ η (Real.tan t) = Real.tan (u t) := fun t ht ↦ by
    have htf : t ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
    have hc := Real.cos_pos_of_mem_Ioo htf; set p := polarCurveSlope t
    have hte : Real.tan t = polarSlopeRatio p := (polarSlopeRatio_slopeOfRatio _).symm
    have htp : 0 < Real.tan t := Real.tan_eq_sin_div_cos t ▸
      div_pos (Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos])) hc
    have hpp : 0 < p :=
      polarSlopeRatio_strictMono.lt_iff_lt.mp (hte ▸ polarSlopeRatio_zero.symm ▸ htp)
    have hde : p - Real.tan t = planarParamX p * Real.sqrt (p ^ 2 + 1) := by
      rw [hte]; dsimp [polarSlopeRatio]; ring
    have hsu : Real.sin (u t) = (p - Real.tan t) * Real.cos t / Real.sqrt (p ^ 2 + 1) := by
      dsimp [u]; rw [show polarCurveSlope t = p from rfl, Real.sin_sub, Real.sin_arctan,
        Real.cos_arctan, Real.tan_eq_sin_div_cos, add_comm 1 (p ^ 2)]; field_simp [hc.ne']
    have hcu : Real.cos (u t) = (1 + p * Real.tan t) * Real.cos t / Real.sqrt (p ^ 2 + 1) := by
      dsimp [u]; rw [show polarCurveSlope t = p from rfl, Real.cos_sub, Real.sin_arctan,
        Real.cos_arctan, Real.tan_eq_sin_div_cos, add_comm 1 (p ^ 2)]; field_simp [hc.ne']
    refine ⟨by rw [hsu, hde]; have := (planarParam_bounds hpp).1; positivity,
      by rw [hcu]; positivity, ?_, by
        rw [Real.tan_eq_sin_div_cos (u t), hsu, hcu,
          show η (Real.tan t) = (p - Real.tan t) / (1 + p * Real.tan t) from rfl]
        field_simp [hc.ne', (by positivity : 0 < p ^ 2 + 1)]⟩
    rw [show deriv r t = 1 / (Real.sqrt (p ^ 2 + 1) * Real.cos t ^ 3) + planarParamX p *
        Real.tan t / Real.cos t from (hasDerivAt_polarCurveRadius htf).deriv, show r t =
        planarParamX p / Real.cos t from polarCurveRadius_eq_div_cos htf, Real.cot_eq_cos_div_sin,
      hsu, hcu, hde]; field_simp [(planarParam_bounds hpp).1.ne',
      (Real.sqrt_pos.mpr (by positivity : 0 < p ^ 2 + 1)).ne', hc.ne']
    linear_combination -(cos_sq_mul_one_add_tan_sq hc.ne') - Real.tan t * Real.cos t ^ 2 *
      (by linarith [hde] : p = Real.tan t + planarParamX p * Real.sqrt (p ^ 2 + 1))
  obtain ⟨hsinu, hcosu, _, _⟩ := hu_all θ₀ hθ₀_Ioo
  have hsub5 : ∀ᶠ w in nhds (-1 : ℝ), ξ w * w = ξ w ^ 3 * v (ξ w) + 1 := by
    filter_upwards [isOpen_Iio.mem_nhds (by norm_num : (-1 : ℝ) < 0)] with w (hw : w < 0)
    have hξp : 0 < ξ w := polarSlopeRatio_zero.symm ▸ polarSlopeRatio_strictMono (neg_pos.mpr hw)
    dsimp [v]; rw [hzq w hw]; field_simp [hξp.ne', (by nlinarith : 1 - ξ w * w ≠ 0)]; ring
  have hr_ne : r θ₀ ≠ 0 := by
    dsimp [r, polarCurveRadius, polarCurveSlope]; rw [hpt0]
    exact mul_ne_zero (planarParam_bounds zero_lt_one).1.ne' (by positivity)
  have hcos_ne : Real.cos θ₀ ≠ 0 := (Real.cos_pos_of_mem_Ioo hθ₀_full).ne'
  have hu_d := (hasDerivAt_polarCurveSlope hθ₀_full).arctan.sub (hasDerivAt_id θ₀)
  have hr_d := hasDerivAt_polarCurveRadius hθ₀_full; have hN := isOpen_Ioo.mem_nhds hθ₀_Ioo
  have hode_w : ∀ᶠ t in nhds θ₀, r t ^ 2 + deriv r t ^ 2 = 1 / Real.cos t ^ 4 :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hθ₀_full) fun _ ht ↦
      (polarCurveRadius_ode_on_Ioo ht).2
  have hsub1_w : ∀ᶠ t in nhds θ₀, deriv r t = r t * Real.cot (u t) :=
    Filter.eventually_of_mem hN fun _ ht ↦ (hu_all _ ht).2.2.1
  have hsub2_w : ∀ᶠ t in nhds θ₀, η (Real.tan t) = Real.tan (u t) :=
    Filter.eventually_of_mem hN fun _ ht ↦ (hu_all _ ht).2.2.2
  have hsub3_w : ∀ᶠ s in nhds (Real.tan θ₀), s ^ 4 * η s = (s ^ 2 + 1) * z s + s ^ 3 :=
    Filter.Eventually.of_forall fun s ↦ by
      dsimp [z]; field_simp [show s ^ 2 + 1 ≠ 0 by positivity]; ring
  have hsub4_w : ∀ᶠ s in nhds (Real.tan θ₀), v s = (z s)⁻¹ :=
    Filter.Eventually.of_forall fun _ ↦ rfl
  have hred := kamke_polar_ode_reduction hcos_ne hsinu.ne' hcosu.ne' hξ₀.ne' hz0_ne h1eq
    hr_d hu_d hη_d hz_d (hz_d.inv hz0_ne) hξ_d hode_w hsub1_w hsub2_w hsub3_w hsub4_w hsub5
  exact ⟨r, u, η, z, v, ξ, θ₀, -1, _, _, _, _, _, _, hθ₀_Ioo, hr_ne, hcos_ne, hsinu.ne',
    hcosu.ne', hξ₀.ne', hz0_ne, h1eq, hr_d, hu_d, hη_d, hz_d, hz_d.inv hz0_ne, hξ_d,
    hode_w, hsub1_w, hsub2_w, hsub3_w, hsub4_w, hsub5, hred⟩

/-- Link of Kamke Step 5 (`untitled-2.tex:109`) to `Real.incompleteEllipticE` and
`Real.incompleteEllipticF`, together with a refutation of the printed formula
`∫ sec s ds = 2 F(s/2 | 2) + const` (`untitled-2.tex:109`). -/
theorem kamke_step5_ellipticE_and_printed_sec_false :
    (∀ s ∈ Icc (-(Real.pi / 2)) (Real.pi / 2),
      Real.incompleteEllipticE (s / 2) 2 = ∫ t in (0 : ℝ)..s, Real.sqrt (Real.cos t) / 2) ∧
    (∀ {ξ dξ : ℝ → ℝ} {s₀ s₁ : ℝ},
      s₀ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) → s₁ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) →
      (∀ w ∈ uIcc (Real.tan s₀) (Real.tan s₁), HasDerivAt ξ (dξ w) w) →
      (∀ w ∈ uIcc (Real.tan s₀) (Real.tan s₁),
        dξ w - ξ w * w / (2 * (w ^ 2 + 1)) + 1 / (2 * (w ^ 2 + 1)) = 0) →
      ξ (Real.tan s₁) * (Real.tan s₁ ^ 2 + 1) ^ (-(1 : ℝ) / 4) -
        ξ (Real.tan s₀) * (Real.tan s₀ ^ 2 + 1) ^ (-(1 : ℝ) / 4) =
        -(Real.incompleteEllipticE (s₁ / 2) 2 - Real.incompleteEllipticE (s₀ / 2) 2)) ∧
    (∀ s : ℝ, ∫ t in (0 : ℝ)..s, (Real.sqrt (Real.cos t))⁻¹ =
      2 * Real.incompleteEllipticF (s / 2) (Real.sqrt 2)) ∧
    (¬ ∃ C : ℝ, ∀ s ∈ Ioo (0 : ℝ) (Real.pi / 2),
      ∫ t in (0 : ℝ)..s, (Real.cos t)⁻¹ =
        2 * Real.incompleteEllipticF (s / 2) (Real.sqrt 2) + C) ∧
    ((∫ t in (0 : ℝ)..(Real.pi / 3), (Real.cos t)⁻¹) ≠
      2 * Real.incompleteEllipticF ((Real.pi / 3) / 2) (Real.sqrt 2)) := by
  have hellE : ∀ s ∈ Icc (-(Real.pi / 2)) (Real.pi / 2),
      Real.incompleteEllipticE (s / 2) 2 = ∫ t in (0 : ℝ)..s, Real.sqrt (Real.cos t) / 2 := by
    intro s _
    have hhalf (t : ℝ) : 1 - 2 * Real.sin (t / 2) ^ 2 = Real.cos t := by
      have h2 := Real.cos_two_mul (t / 2)
      rw [show 2 * (t / 2) = t by ring] at h2
      linarith [Real.sin_sq_add_cos_sq (t / 2)]
    have hd : ∀ t ∈ uIcc (0 : ℝ) s, HasDerivAt (fun x : ℝ ↦ Real.incompleteEllipticE (x / 2) 2)
        (Real.sqrt (Real.cos t) / 2) t := by
      intro t _
      have hcomp := (Real.hasDerivAt_incompleteEllipticE (t / 2) 2).comp t
        ((hasDerivAt_id t).div_const 2)
      refine hcomp.congr_deriv ?_
      rw [hhalf t, mul_one_div]
    have hcont : Continuous (fun t : ℝ ↦ Real.sqrt (Real.cos t) / 2) :=
      Real.continuous_cos.sqrt.div_const 2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 s)
    simp only [zero_div, Real.incompleteEllipticE_zero_left, sub_zero] at hftc
    exact hftc.symm
  have hquadE : ∀ {ξ dξ : ℝ → ℝ} {s₀ s₁ : ℝ},
      s₀ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) → s₁ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) →
      (∀ w ∈ uIcc (Real.tan s₀) (Real.tan s₁), HasDerivAt ξ (dξ w) w) →
      (∀ w ∈ uIcc (Real.tan s₀) (Real.tan s₁),
        dξ w - ξ w * w / (2 * (w ^ 2 + 1)) + 1 / (2 * (w ^ 2 + 1)) = 0) →
      ξ (Real.tan s₁) * (Real.tan s₁ ^ 2 + 1) ^ (-(1 : ℝ) / 4) -
        ξ (Real.tan s₀) * (Real.tan s₀ ^ 2 + 1) ^ (-(1 : ℝ) / 4) =
        -(Real.incompleteEllipticE (s₁ / 2) 2 - Real.incompleteEllipticE (s₀ / 2) 2) := by
    intro ξ dξ s₀ s₁ hs₀ hs₁ hξ hode5
    have hq := (kamke_step5_quadrature hs₀ hs₁ hξ hode5).1
    have hcont : Continuous (fun t : ℝ ↦ Real.sqrt (Real.cos t) / 2) :=
      Real.continuous_cos.sqrt.div_const 2
    have hsub := intervalIntegral.integral_interval_sub_left (μ := volume)
      (hcont.intervalIntegrable 0 s₁) (hcont.intervalIntegrable 0 s₀)
    rw [← hellE s₁ ⟨hs₁.1.le, hs₁.2.le⟩, ← hellE s₀ ⟨hs₀.1.le, hs₀.2.le⟩] at hsub
    linarith
  have hmono : ∀ a b : ℝ, 0 ≤ a → a < b → b < Real.pi / 2 →
      (∫ t in (0 : ℝ)..a, (Real.cos t)⁻¹) - 2 * Real.incompleteEllipticF (a / 2) (Real.sqrt 2) <
        (∫ t in (0 : ℝ)..b, (Real.cos t)⁻¹) -
          2 * Real.incompleteEllipticF (b / 2) (Real.sqrt 2) := by
    intro a b ha hab hb
    rw [← Real.integral_inv_sqrt_cos_eq_two_mul_incompleteEllipticF a,
      ← Real.integral_inv_sqrt_cos_eq_two_mul_incompleteEllipticF b]
    have hcos_pos : ∀ t ∈ Icc (0 : ℝ) b, 0 < Real.cos t := fun t ht ↦
      Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], lt_of_le_of_lt ht.2 hb⟩
    have hc1 : ContinuousOn (fun t : ℝ ↦ (Real.cos t)⁻¹) (Icc 0 b) :=
      Real.continuous_cos.continuousOn.inv₀ fun t ht ↦ (hcos_pos t ht).ne'
    have hc2 : ContinuousOn (fun t : ℝ ↦ (Real.sqrt (Real.cos t))⁻¹) (Icc 0 b) :=
      Real.continuous_cos.sqrt.continuousOn.inv₀ fun t ht ↦
        (Real.sqrt_pos.mpr (hcos_pos t ht)).ne'
    have hsub_uIcc_a : uIcc (0 : ℝ) a ⊆ Icc 0 b := by
      rw [uIcc_of_le ha]
      exact Icc_subset_Icc_right hab.le
    have hsub_uIcc_b : uIcc (0 : ℝ) b ⊆ Icc 0 b := by rw [uIcc_of_le (ha.trans hab.le)]
    have hsub_uIcc_ab : uIcc a b ⊆ Icc 0 b := by
      rw [uIcc_of_le hab.le]
      exact Icc_subset_Icc_left ha
    have h1 := intervalIntegral.integral_interval_sub_left (μ := volume)
      ((hc1.mono hsub_uIcc_b).intervalIntegrable) ((hc1.mono hsub_uIcc_a).intervalIntegrable)
    have h2 := intervalIntegral.integral_interval_sub_left (μ := volume)
      ((hc2.mono hsub_uIcc_b).intervalIntegrable) ((hc2.mono hsub_uIcc_a).intervalIntegrable)
    have hdiff_int : ((∫ t in (0 : ℝ)..b, (Real.cos t)⁻¹) -
          ∫ t in (0 : ℝ)..b, (Real.sqrt (Real.cos t))⁻¹) -
        ((∫ t in (0 : ℝ)..a, (Real.cos t)⁻¹) -
          ∫ t in (0 : ℝ)..a, (Real.sqrt (Real.cos t))⁻¹) =
        ∫ t in a..b, ((Real.cos t)⁻¹ - (Real.sqrt (Real.cos t))⁻¹) := by
      rw [intervalIntegral.integral_sub (μ := volume)
        ((hc1.mono hsub_uIcc_ab).intervalIntegrable) ((hc2.mono hsub_uIcc_ab).intervalIntegrable)]
      linarith
    have hpos_diff : ∀ t ∈ Ioc a b, 0 < (Real.cos t)⁻¹ - (Real.sqrt (Real.cos t))⁻¹ := by
      intro t ht
      have ht0 : 0 < t := lt_of_le_of_lt ha ht.1
      have htb : t ≤ b := ht.2
      have hcp : 0 < Real.cos t := hcos_pos t ⟨ht0.le, htb⟩
      have hclt : Real.cos t < 1 := by
        rw [← Real.cos_zero]
        exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
          ⟨ht0.le, by linarith [htb, hb, Real.pi_pos]⟩ ht0
      have hsq_lt : Real.cos t ^ 2 < Real.cos t := by nlinarith
      have hlt_sqrt : Real.cos t < Real.sqrt (Real.cos t) := Real.lt_sqrt_of_sq_lt hsq_lt
      have hinv : (Real.sqrt (Real.cos t))⁻¹ < (Real.cos t)⁻¹ :=
        (inv_lt_inv₀ (Real.sqrt_pos.mpr hcp) hcp).mpr hlt_sqrt
      linarith
    have hint_pos : 0 < ∫ t in a..b, ((Real.cos t)⁻¹ - (Real.sqrt (Real.cos t))⁻¹) :=
      intervalIntegral.integral_pos hab ((hc1.sub hc2).mono (Icc_subset_Icc_left ha))
        (fun t ht ↦ (hpos_diff t ht).le) ⟨b, right_mem_Icc.mpr hab.le, hpos_diff b ⟨hab, le_rfl⟩⟩
    linarith
  refine ⟨hellE, hquadE, Real.integral_inv_sqrt_cos_eq_two_mul_incompleteEllipticF, ?_, ?_⟩
  · rintro ⟨C, hC⟩
    have h6 : Real.pi / 6 ∈ Ioo (0 : ℝ) (Real.pi / 2) := ⟨by positivity, by linarith [Real.pi_pos]⟩
    have h3 : Real.pi / 3 ∈ Ioo (0 : ℝ) (Real.pi / 2) := ⟨by positivity, by linarith [Real.pi_pos]⟩
    have hlt := hmono (Real.pi / 6) (Real.pi / 3) (by positivity)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    rw [hC _ h6, hC _ h3] at hlt
    linarith
  · have hlt := hmono 0 (Real.pi / 3) le_rfl (by positivity) (by linarith [Real.pi_pos])
    simp only [intervalIntegral.integral_same, zero_div,
      Real.incompleteEllipticF_zero_left, mul_zero, sub_zero] at hlt
    exact ne_of_gt (sub_pos.mp hlt)

end Papers.arxiv_2305_07873
