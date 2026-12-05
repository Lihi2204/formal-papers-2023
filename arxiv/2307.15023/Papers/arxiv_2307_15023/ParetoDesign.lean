module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongjun Ouyang, Yuanwei Liu, Xingqi Zhang,
   "Revealing the Impact of Beamforming in ISAC", arXiv:2307.15023 (v1),
   https://arxiv.org/abs/2307.15023. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_15023/README.md.
-/

public import Papers.arxiv_2307_15023.Defs
public import Papers.arxiv_2307_15023.ParetoEquation

/-!
# Pareto-Optimal Beamforming Design (Theorem 7)

Formalizes the closed-form optimal rate-profile beamforming design (Theorem 7) from Ouyang, Liu,
and Zhang, *Revealing the Impact of Beamforming in ISAC* (`arXiv:2307.15023v1`), including
interior uniqueness, KKT optimality conditions, boundary regimes, and global optimality under
standard Lean axioms.

## Source correspondence

- `Manuscript.tex`, Section III-C (`Pareto Optimal Design`,
  Theorem 7) and Appendix D (`Proof of Theorem 7`).
-/

namespace Papers.arxiv_2307_15023

open MeasureTheory Real
open scoped InnerProductSpace

public section

private lemma inner_real_smul_right {M : ℕ} (r : ℝ) (x y : EuclideanSpace ℂ (Fin M)) :
    inner ℂ x (r • y) = (r : ℂ) * inner ℂ x y := by
  rw [← Complex.coe_smul, inner_smul_right]

private lemma exp_beta_sub_one_pos {β R : ℝ} (hβ : 0 < β) (hR : 0 < R) :
    0 < Real.exp (β * R) - 1 := by
  linarith [Real.one_lt_exp_iff.mpr (mul_pos hβ hR)]

/-! ### Theorem 7: Interior Optimality, KKT Conditions, and Global Optimality -/

private lemma paretoChi_pos_of_rho_pos {M : ℕ} {N L : ℕ} (hL : 1 ≤ L)
    {p αs α R : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {hc hs : EuclideanSpace ℂ (Fin M)}
    (hρ1 : 0 < paretoRho1 N L p αs α R hc hs) (hρ2 : 0 < paretoRho2 N L p αs α R hc hs) :
    0 < paretoChi N L p αs α R hc hs := by
  rw [paretoChi_def]
  have h1 : 0 < paretoRho1 N L p αs α R hc hs * paretoBeta1 α * Real.exp (paretoBeta1 α * R) :=
    mul_pos (mul_pos hρ1 (paretoBeta1_pos hα1)) (Real.exp_pos _)
  have h2 : 0 < paretoRho2 N L p αs α R hc hs * paretoBeta2 L α * Real.exp (paretoBeta2 L α * R) :=
    mul_pos (mul_pos hρ2 (paretoBeta2_pos hL hα0)) (Real.exp_pos _)
  linarith

private lemma interior_vector_algebra {M : ℕ} {N L : ℕ} (hL : 1 ≤ L)
    {p αs α R : ℝ} (hp : 0 < p) (hαs : 0 < αs) (hα0 : 0 < α) (hα1 : α < 1) (hR : 0 < R)
    {hc hs : EuclideanSpace ℂ (Fin M)}
    (hD : 0 < paretoAlpha11 p hc * paretoAlpha22 N L p αs hs - ‖paretoAlpha12 N L p αs hc hs‖ ^ 2)
    (hρ1 : 0 < paretoRho1 N L p αs α R hc hs) (hρ2 : 0 < paretoRho2 N L p αs α R hc hs)
    (heq : paretoEqLHS N L p αs α hc hs R =
      paretoAlpha11 p hc * paretoAlpha22 N L p αs hs - ‖paretoAlpha12 N L p αs hc hs‖ ^ 2) :
    let h1 := paretoH1 p hc
    let u2 := phaseAlign N L p αs hc hs • paretoH2 N L p αs hs
    let μ1 := paretoMu1 N L p αs α R hc hs
    let μ2 := paretoMu2 N L p αs α R hc hs
    let y1 := Real.sqrt (Real.exp (paretoBeta1 α * R) - 1)
    let y2 := Real.sqrt (Real.exp (paretoBeta2 L α * R) - 1)
    let v := ((μ1 * y1 : ℝ) : ℂ) • h1 + ((μ2 * y2 : ℝ) : ℂ) • u2
    let D := paretoAlpha11 p hc * paretoAlpha22 N L p αs hs - ‖paretoAlpha12 N L p αs hc hs‖ ^ 2
    let χ := paretoChi N L p αs α R hc hs
    inner ℂ h1 v = ((D / χ * y1 : ℝ) : ℂ) ∧ inner ℂ u2 v = ((D / χ * y2 : ℝ) : ℂ) ∧
      ‖v‖ = D / χ := by
  intro h1 u2 μ1 μ2 y1 y2 v D χ
  have ht1 : 0 < Real.exp (paretoBeta1 α * R) - 1 :=
    exp_beta_sub_one_pos (paretoBeta1_pos hα1) hR
  have ht2 : 0 < Real.exp (paretoBeta2 L α * R) - 1 :=
    exp_beta_sub_one_pos (paretoBeta2_pos hL hα0) hR
  have hy1 : 0 < y1 := Real.sqrt_pos.mpr ht1
  have hy2 : 0 < y2 := Real.sqrt_pos.mpr ht2
  have hχ : 0 < χ := paretoChi_pos_of_rho_pos hL hα0 hα1 hρ1 hρ2
  have hδ : paretoDelta L α R = y2 / y1 := by rw [paretoDelta_def, Real.sqrt_div ht2.le]
  have hh11 : inner ℂ h1 h1 = (paretoAlpha11 p hc : ℂ) := inner_paretoH1_self hp hc
  have hu22 : inner ℂ u2 u2 = (paretoAlpha22 N L p αs hs : ℂ) := inner_u2_self hp hαs hc hs
  have hh12 : inner ℂ h1 u2 = (‖paretoAlpha12 N L p αs hc hs‖ : ℂ) := inner_paretoH1_u2 hp hc hs
  have hu21 : inner ℂ u2 h1 = (‖paretoAlpha12 N L p αs hc hs‖ : ℂ) := by
    rw [← inner_conj_symm, hh12, Complex.conj_ofReal]
  have h_r1 : paretoRho1 N L p αs α R hc hs * y1 * paretoAlpha11 p hc +
      paretoRho2 N L p αs α R hc hs * y2 * ‖paretoAlpha12 N L p αs hc hs‖ = D * y1 := by
    rw [paretoRho1_def, paretoRho2_def, hδ, inv_div]; field_simp [hy1.ne', hy2.ne']; ring
  have h_r2 : paretoRho1 N L p αs α R hc hs * y1 * ‖paretoAlpha12 N L p αs hc hs‖ +
      paretoRho2 N L p αs α R hc hs * y2 * paretoAlpha22 N L p αs hs = D * y2 := by
    rw [paretoRho1_def, paretoRho2_def, hδ, inv_div]; field_simp [hy1.ne', hy2.ne']; ring
  have hχne : paretoChi N L p αs α R hc hs ≠ 0 := hχ.ne'
  have hiv1 : inner ℂ h1 v = ((D / χ * y1 : ℝ) : ℂ) := by
    simp only [v, inner_add_right, inner_smul_right, hh11, hh12, μ1, μ2, paretoMu1_def,
      paretoMu2_def]
    norm_cast; dsimp only [χ]
    calc paretoRho1 N L p αs α R hc hs / paretoChi N L p αs α R hc hs * y1 * paretoAlpha11 p hc +
          paretoRho2 N L p αs α R hc hs / paretoChi N L p αs α R hc hs * y2 *
            ‖paretoAlpha12 N L p αs hc hs‖
        = (paretoRho1 N L p αs α R hc hs * y1 * paretoAlpha11 p hc +
            paretoRho2 N L p αs α R hc hs * y2 * ‖paretoAlpha12 N L p αs hc hs‖) /
            paretoChi N L p αs α R hc hs := by ring
      _ = D * y1 / paretoChi N L p αs α R hc hs := by rw [h_r1]
      _ = D / paretoChi N L p αs α R hc hs * y1 := by ring
  have hiv2 : inner ℂ u2 v = ((D / χ * y2 : ℝ) : ℂ) := by
    simp only [v, inner_add_right, inner_smul_right, hu21, hu22, μ1, μ2, paretoMu1_def,
      paretoMu2_def]
    norm_cast; dsimp only [χ]
    calc paretoRho1 N L p αs α R hc hs / paretoChi N L p αs α R hc hs * y1 *
            ‖paretoAlpha12 N L p αs hc hs‖ +
          paretoRho2 N L p αs α R hc hs / paretoChi N L p αs α R hc hs * y2 *
            paretoAlpha22 N L p αs hs
        = (paretoRho1 N L p αs α R hc hs * y1 * ‖paretoAlpha12 N L p αs hc hs‖ +
            paretoRho2 N L p αs α R hc hs * y2 * paretoAlpha22 N L p αs hs) /
            paretoChi N L p αs α R hc hs := by ring
      _ = D * y2 / paretoChi N L p αs α R hc hs := by rw [h_r2]
      _ = D / paretoChi N L p αs α R hc hs * y2 := by ring
  have hnorm_sq : ‖v‖ ^ 2 = (D / χ) ^ 2 := by
    have hvv : inner ℂ v v = (((D / χ) ^ 2 : ℝ) : ℂ) := by
      change inner ℂ (((μ1 * y1 : ℝ) : ℂ) • h1 + ((μ2 * y2 : ℝ) : ℂ) • u2) v = _
      rw [inner_add_left, inner_smul_left, inner_smul_left, hiv1, hiv2]
      simp only [Complex.conj_ofReal, μ1, μ2, paretoMu1_def, paretoMu2_def]
      norm_cast
      have hsq1 : y1 ^ 2 = Real.exp (paretoBeta1 α * R) - 1 := Real.sq_sqrt ht1.le
      have hsq2 : y2 ^ 2 = Real.exp (paretoBeta2 L α * R) - 1 := Real.sq_sqrt ht2.le
      rw [paretoEqLHS_def] at heq
      dsimp only [χ]
      calc paretoRho1 N L p αs α R hc hs / paretoChi N L p αs α R hc hs * y1 *
            (D / paretoChi N L p αs α R hc hs * y1) +
          paretoRho2 N L p αs α R hc hs / paretoChi N L p αs α R hc hs * y2 *
            (D / paretoChi N L p αs α R hc hs * y2)
          = D * (paretoRho2 N L p αs α R hc hs * y2 ^ 2 +
              paretoRho1 N L p αs α R hc hs * y1 ^ 2) / paretoChi N L p αs α R hc hs ^ 2 := by ring
        _ = D * D / paretoChi N L p αs α R hc hs ^ 2 := by rw [hsq1, hsq2, heq]
        _ = (D / paretoChi N L p αs α R hc hs) ^ 2 := by ring
    rw [inner_self_eq_norm_sq_to_K] at hvv
    exact Complex.ofReal_injective (by simpa [Complex.ofReal_pow] using hvv)
  have hnorm : ‖v‖ = D / χ := by
    have hnn : 0 ≤ D / χ := (div_pos hD hχ).le
    nlinarith [norm_nonneg v]
  exact ⟨hiv1, hiv2, hnorm⟩

private lemma paretoOptRate_eq_of_interior_root {M : ℕ} {N L : ℕ} (hL : 1 ≤ L)
    {p αs α Rstar : ℝ} (hp : 0 < p) (hαs : 0 < αs) (hα0 : 0 < α) (hα1 : α < 1)
    {hc hs : EuclideanSpace ℂ (Fin M)}
    (hD : 0 < paretoAlpha11 p hc * paretoAlpha22 N L p αs hs - ‖paretoAlpha12 N L p αs hc hs‖ ^ 2)
    (hRstar : 0 < Rstar) (hρ1 : 0 < paretoRho1 N L p αs α Rstar hc hs)
    (hρ2 : 0 < paretoRho2 N L p αs α Rstar hc hs)
    (heq : paretoEqLHS N L p αs α hc hs Rstar =
      paretoAlpha11 p hc * paretoAlpha22 N L p αs hs - ‖paretoAlpha12 N L p αs hc hs‖ ^ 2) :
    paretoOptRate N L p αs α hc hs = Rstar ∧
      (∀ w R, IsParetoFeasible N L p αs α hc hs w R → R ≤ Rstar) := by
  have halg := interior_vector_algebra hL hp hαs hα0 hα1 hRstar hD hρ1 hρ2 heq
  set h1 := paretoH1 p hc
  set u2 := phaseAlign N L p αs hc hs • paretoH2 N L p αs hs
  set μ1 := paretoMu1 N L p αs α Rstar hc hs
  set μ2 := paretoMu2 N L p αs α Rstar hc hs
  set y1 := Real.sqrt (Real.exp (paretoBeta1 α * Rstar) - 1)
  set y2 := Real.sqrt (Real.exp (paretoBeta2 L α * Rstar) - 1)
  set v := ((μ1 * y1 : ℝ) : ℂ) • h1 + ((μ2 * y2 : ℝ) : ℂ) • u2
  set wstar := (‖v‖⁻¹ : ℝ) • v
  have hχ : 0 < paretoChi N L p αs α Rstar hc hs := paretoChi_pos_of_rho_pos hL hα0 hα1 hρ1 hρ2
  have hv_pos : 0 < ‖v‖ := by rw [halg.2.2]; exact div_pos hD hχ
  have hw_norm : ‖wstar‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  have ht1 : 0 < Real.exp (paretoBeta1 α * Rstar) - 1 :=
    exp_beta_sub_one_pos (paretoBeta1_pos hα1) hRstar
  have ht2 : 0 < Real.exp (paretoBeta2 L α * Rstar) - 1 :=
    exp_beta_sub_one_pos (paretoBeta2_pos hL hα0) hRstar
  have hw1 : ‖inner ℂ h1 wstar‖ ^ 2 = Real.exp (paretoBeta1 α * Rstar) - 1 := by
    rw [inner_real_smul_right, halg.1, halg.2.2, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have : (paretoAlpha11 p hc * paretoAlpha22 N L p αs hs - ‖paretoAlpha12 N L p αs hc hs‖ ^ 2) /
        paretoChi N L p αs α Rstar hc hs ≠ 0 := (div_pos hD hχ).ne'
    rw [← mul_assoc, inv_mul_cancel₀ this, one_mul, Real.sq_sqrt ht1.le]
  have hw2 : ‖inner ℂ (paretoH2 N L p αs hs) wstar‖ ^ 2 =
      Real.exp (paretoBeta2 L α * Rstar) - 1 := by
    rw [← norm_inner_u2 N L p αs hc hs wstar, inner_real_smul_right, halg.2.1, halg.2.2,
      ← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have : (paretoAlpha11 p hc * paretoAlpha22 N L p αs hs - ‖paretoAlpha12 N L p αs hc hs‖ ^ 2) /
        paretoChi N L p αs α Rstar hc hs ≠ 0 := (div_pos hD hχ).ne'
    rw [← mul_assoc, inv_mul_cancel₀ this, one_mul, Real.sq_sqrt ht2.le]
  have hfeas : IsParetoFeasible N L p αs α hc hs wstar Rstar :=
    (isParetoFeasible_iff ..).mpr
      ⟨hw_norm, (le_sensingRate_iff_exp_sub_one_le hL hp hαs hs wstar).mpr hw2.ge,
        (le_commRate_iff_exp_sub_one_le hp hc wstar).mpr hw1.ge⟩
  have hle_all : ∀ w R, IsParetoFeasible N L p αs α hc hs w R → R ≤ Rstar := by
    intro w R hfw
    rw [isParetoFeasible_iff] at hfw
    by_contra hgt; push Not at hgt
    have hz1_sq : Real.exp (paretoBeta1 α * R) - 1 ≤ ‖inner ℂ h1 w‖ ^ 2 :=
      (le_commRate_iff_exp_sub_one_le hp hc w).mp hfw.2.2
    have hz2_sq : Real.exp (paretoBeta2 L α * R) - 1 ≤ ‖inner ℂ (paretoH2 N L p αs hs) w‖ ^ 2 :=
      (le_sensingRate_iff_exp_sub_one_le hL hp hαs hs w).mp hfw.2.1
    have hgt1 : y1 < ‖inner ℂ h1 w‖ := by
      have h1lt : y1 ^ 2 < ‖inner ℂ h1 w‖ ^ 2 := by
        rw [Real.sq_sqrt ht1.le]
        have := Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hgt (paretoBeta1_pos hα1))
        linarith only [hz1_sq, this]
      nlinarith only [h1lt, norm_nonneg (inner ℂ h1 w),
        Real.sqrt_nonneg (Real.exp (paretoBeta1 α * Rstar) - 1)]
    have hgt2 : y2 < ‖inner ℂ (paretoH2 N L p αs hs) w‖ := by
      have h2lt : y2 ^ 2 < ‖inner ℂ (paretoH2 N L p αs hs) w‖ ^ 2 := by
        rw [Real.sq_sqrt ht2.le]
        have := Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hgt (paretoBeta2_pos hL hα0))
        linarith only [hz2_sq, this]
      nlinarith only [h2lt, norm_nonneg (inner ℂ (paretoH2 N L p αs hs) w),
        Real.sqrt_nonneg (Real.exp (paretoBeta2 L α * Rstar) - 1)]
    have hgram := gram_quad_le hp hαs hc hs w hD
    rw [hfw.1, one_pow, mul_one] at hgram
    set z1 := ‖inner ℂ h1 w‖
    set z2 := ‖inner ℂ (paretoH2 N L p αs hs) w‖
    set a11 := paretoAlpha11 p hc
    set a22 := paretoAlpha22 N L p αs hs
    set a12 := ‖paretoAlpha12 N L p αs hc hs‖
    have ha11_pos : 0 < a11 := by
      have ha12_sq : 0 ≤ a12 ^ 2 := sq_nonneg _
      have ha22_nn : 0 ≤ a22 := by dsimp only [a22]; rw [paretoAlpha22_def]; positivity
      nlinarith only [hD, ha12_sq, ha22_nn]
    have hquad_pos : 0 ≤ a22 * (z1 - y1) ^ 2 + a11 * (z2 - y2) ^ 2 -
        2 * a12 * (z1 - y1) * (z2 - y2) := by
      have h1 : a11 * (a22 * (z1 - y1) ^ 2 + a11 * (z2 - y2) ^ 2 -
          2 * a12 * (z1 - y1) * (z2 - y2)) =
          (a11 * (z2 - y2) - a12 * (z1 - y1)) ^ 2 +
            (a11 * a22 - a12 ^ 2) * (z1 - y1) ^ 2 := by ring
      have h2 : 0 ≤ (a11 * (z2 - y2) - a12 * (z1 - y1)) ^ 2 +
          (a11 * a22 - a12 ^ 2) * (z1 - y1) ^ 2 :=
        add_nonneg (sq_nonneg _) (mul_nonneg hD.le (sq_nonneg _))
      exact nonneg_of_mul_nonneg_right (h1 ▸ h2) ha11_pos
    have hgrad1 : 0 < a22 * y1 - a12 * y2 := by
      have hδ : paretoDelta L α Rstar = y2 / y1 := by rw [paretoDelta_def, Real.sqrt_div ht2.le]
      rw [paretoRho1_def, hδ] at hρ1
      have hy1 : 0 < y1 := Real.sqrt_pos.mpr ht1
      have hmul := mul_pos hρ1 hy1
      have hsub : (a22 - y2 / y1 * a12) * y1 = a22 * y1 - a12 * y2 := by
        field_simp [hy1.ne']
      linarith only [hmul, hsub]
    have hgrad2 : 0 < a11 * y2 - a12 * y1 := by
      have hδ : paretoDelta L α Rstar = y2 / y1 := by rw [paretoDelta_def, Real.sqrt_div ht2.le]
      rw [paretoRho2_def, hδ, inv_div] at hρ2
      have hy2 : 0 < y2 := Real.sqrt_pos.mpr ht2
      have hmul := mul_pos hρ2 hy2
      have hsub : (a11 - y1 / y2 * a12) * y2 = a11 * y2 - a12 * y1 := by
        field_simp [hy2.ne']
      linarith only [hmul, hsub]
    have hq_star : a22 * y1 ^ 2 + a11 * y2 ^ 2 - 2 * a12 * y1 * y2 = a11 * a22 - a12 ^ 2 := by
      rw [paretoEqLHS_eq_quad hL hα0 hα1 hRstar hc hs] at heq
      rw [Real.sq_sqrt ht1.le, Real.sq_sqrt ht2.le, mul_assoc (2 * a12)]
      have hmul_rt : y1 * y2 = Real.sqrt ((Real.exp (paretoBeta1 α * Rstar) - 1) *
          (Real.exp (paretoBeta2 L α * Rstar) - 1)) := (Real.sqrt_mul ht1.le _).symm
      rw [hmul_rt]
      exact heq
    have hident : a22 * z1 ^ 2 + a11 * z2 ^ 2 - 2 * a12 * z1 * z2 =
        (a22 * y1 ^ 2 + a11 * y2 ^ 2 - 2 * a12 * y1 * y2) +
        (a22 * (z1 - y1) ^ 2 + a11 * (z2 - y2) ^ 2 - 2 * a12 * (z1 - y1) * (z2 - y2)) +
        2 * (a22 * y1 - a12 * y2) * (z1 - y1) + 2 * (a11 * y2 - a12 * y1) * (z2 - y2) := by ring
    have hpos1 : 0 < (a22 * y1 - a12 * y2) * (z1 - y1) := mul_pos hgrad1 (sub_pos.mpr hgt1)
    have hpos2 : 0 < (a11 * y2 - a12 * y1) * (z2 - y2) := mul_pos hgrad2 (sub_pos.mpr hgt2)
    linarith only [hgram, hq_star, hquad_pos, hident, hpos1, hpos2]
  have hopt : paretoOptRate N L p αs α hc hs = Rstar := by
    rw [paretoOptRate_def]
    exact le_antisymm
      (csSup_le ⟨Rstar, wstar, hfeas⟩ (fun R ⟨w, hw⟩ ↦ hle_all w R hw))
      (le_csSup ⟨Rstar, fun R ⟨w, hw⟩ ↦ hle_all w R hw⟩ ⟨wstar, hfeas⟩)
  exact ⟨hopt, hle_all⟩

/-- In the interior regime of Theorem 7, `R^⋆ = paretoOptRate` is the unique `R > 0` satisfying
`ϱ_1(R) > 0`, `ϱ_2(R) > 0`, and `paretoEqLHS(R) = α_{11} α_{22} - |α_{12}|^2`. -/
theorem paretoOptRate_unique_eq_interior {M : ℕ} {N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L)
    {p αs α : ℝ} (hp : 0 < p) (hαs : 0 < αs) (hα0 : 0 < α) (hα1 : α < 1)
    {hc hs : EuclideanSpace ℂ (Fin M)} (hc0 : hc ≠ 0) (hs0 : hs ≠ 0)
    (hcc : ccInstSensingRate N L p αs hs hc <
      α * (Real.logb 2 (1 + paretoAlpha11 p hc) / (1 - α)))
    (hsc : scInstCommRate p hs hc <
      (1 - α) * (Real.logb 2 (1 + paretoAlpha22 N L p αs hs) / ((L : ℝ) * α))) :
    (0 < paretoOptRate N L p αs α hc hs ∧
      0 < paretoRho1 N L p αs α (paretoOptRate N L p αs α hc hs) hc hs ∧
      0 < paretoRho2 N L p αs α (paretoOptRate N L p αs α hc hs) hc hs ∧
      paretoEqLHS N L p αs α hc hs (paretoOptRate N L p αs α hc hs) =
        paretoAlpha11 p hc * paretoAlpha22 N L p αs hs - ‖paretoAlpha12 N L p αs hc hs‖ ^ 2) ∧
    ∀ R : ℝ, 0 < R → 0 < paretoRho1 N L p αs α R hc hs →
      0 < paretoRho2 N L p αs α R hc hs →
      paretoEqLHS N L p αs α hc hs R =
        paretoAlpha11 p hc * paretoAlpha22 N L p αs hs - ‖paretoAlpha12 N L p αs hc hs‖ ^ 2 →
      R = paretoOptRate N L p αs α hc hs := by
  have hD := paretoDet_pos_of_interior hN hL hp hαs hα0 hα1 hc0 hs0 hcc hsc
  obtain ⟨Rstar, hRpos, hρ1, hρ2, heq⟩ :=
    exists_interior_root hN hL hp hαs hα0 hα1 hc0 hs0 hcc hsc
  have hopt := (paretoOptRate_eq_of_interior_root hL hp hαs hα0 hα1 hD hRpos hρ1 hρ2 heq).1
  refine ⟨⟨hopt.symm ▸ hRpos, hopt.symm ▸ hρ1, hopt.symm ▸ hρ2, hopt.symm ▸ heq⟩, ?_⟩
  intro R hRp hR1 hR2 hReq
  have hmono := paretoEqLHS_strictMonoOn_interior (N := N) hL (p := p) (αs := αs) hα0 hα1 hc hs
  exact hmono.injOn ⟨hRp, hR1, hR2⟩ ⟨hopt.symm ▸ hRpos, hopt.symm ▸ hρ1, hopt.symm ▸ hρ2⟩
    (hReq.trans (hopt.symm ▸ heq).symm)

/-- In the interior regime of Theorem 7, both KKT multipliers `μ_1(R^⋆)` and `μ_2(R^⋆)` are
strictly positive. -/
theorem paretoMu_pos_of_interior {M : ℕ} {N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L)
    {p αs α : ℝ} (hp : 0 < p) (hαs : 0 < αs) (hα0 : 0 < α) (hα1 : α < 1)
    {hc hs : EuclideanSpace ℂ (Fin M)} (hc0 : hc ≠ 0) (hs0 : hs ≠ 0)
    (hcc : ccInstSensingRate N L p αs hs hc <
      α * (Real.logb 2 (1 + paretoAlpha11 p hc) / (1 - α)))
    (hsc : scInstCommRate p hs hc <
      (1 - α) * (Real.logb 2 (1 + paretoAlpha22 N L p αs hs) / ((L : ℝ) * α))) :
    0 < paretoMu1 N L p αs α (paretoOptRate N L p αs α hc hs) hc hs ∧
      0 < paretoMu2 N L p αs α (paretoOptRate N L p αs α hc hs) hc hs := by
  have hu := (paretoOptRate_unique_eq_interior hN hL hp hαs hα0 hα1 hc0 hs0 hcc hsc).1
  have hχ := paretoChi_pos_of_rho_pos hL hα0 hα1 hu.2.1 hu.2.2.1
  rw [paretoMu1_def, paretoMu2_def]
  exact ⟨div_pos hu.2.1 hχ, div_pos hu.2.2.1 hχ⟩

/-- In the interior regime of Theorem 7, both rate constraints are tight at `paretoBeamformer`:
`R_s(w_α^⋆) = α R^⋆` and `R_c(w_α^⋆) = (1 - α) R^⋆`. -/
theorem paretoBeamformer_interior_rates_eq {M : ℕ} {N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L)
    {p αs α : ℝ} (hp : 0 < p) (hαs : 0 < αs) (hα0 : 0 < α) (hα1 : α < 1)
    {hc hs : EuclideanSpace ℂ (Fin M)} (hc0 : hc ≠ 0) (hs0 : hs ≠ 0)
    (hcc : ccInstSensingRate N L p αs hs hc <
      α * (Real.logb 2 (1 + paretoAlpha11 p hc) / (1 - α)))
    (hsc : scInstCommRate p hs hc <
      (1 - α) * (Real.logb 2 (1 + paretoAlpha22 N L p αs hs) / ((L : ℝ) * α))) :
    sensingRate N L p αs hs (paretoBeamformer N L p αs α hc hs) =
        α * paretoOptRate N L p αs α hc hs ∧
      commRate p hc (paretoBeamformer N L p αs α hc hs) =
        (1 - α) * paretoOptRate N L p αs α hc hs := by
  have hD := paretoDet_pos_of_interior hN hL hp hαs hα0 hα1 hc0 hs0 hcc hsc
  have hu := (paretoOptRate_unique_eq_interior hN hL hp hαs hα0 hα1 hc0 hs0 hcc hsc).1
  set Rstar := paretoOptRate N L p αs α hc hs
  have halg := interior_vector_algebra hL hp hαs hα0 hα1 hu.1 hD hu.2.1 hu.2.2.1 hu.2.2.2
  have hχ := paretoChi_pos_of_rho_pos hL hα0 hα1 hu.2.1 hu.2.2.1
  have hbw : paretoBeamformer N L p αs α hc hs =
      (‖((paretoMu1 N L p αs α Rstar hc hs * Real.sqrt (Real.exp (paretoBeta1 α * Rstar) - 1) :
          ℝ) : ℂ) • paretoH1 p hc +
        ((paretoMu2 N L p αs α Rstar hc hs * Real.sqrt (Real.exp (paretoBeta2 L α * Rstar) - 1) :
          ℝ) : ℂ) • (phaseAlign N L p αs hc hs • paretoH2 N L p αs hs)‖⁻¹ : ℝ) •
        (((paretoMu1 N L p αs α Rstar hc hs * Real.sqrt (Real.exp (paretoBeta1 α * Rstar) - 1) :
          ℝ) : ℂ) • paretoH1 p hc +
        ((paretoMu2 N L p αs α Rstar hc hs * Real.sqrt (Real.exp (paretoBeta2 L α * Rstar) - 1) :
          ℝ) : ℂ) • (phaseAlign N L p αs hc hs • paretoH2 N L p αs hs)) := by
    rw [paretoBeamformer_def]
    simp only [not_le.mpr hα0, not_le.mpr hα1, not_le.mpr hcc, not_le.mpr hsc, ↓reduceIte,
      ← Complex.ofReal_mul]
    rfl
  set v := ((paretoMu1 N L p αs α Rstar hc hs * Real.sqrt (Real.exp (paretoBeta1 α * Rstar) - 1) :
      ℝ) : ℂ) • paretoH1 p hc +
    ((paretoMu2 N L p αs α Rstar hc hs * Real.sqrt (Real.exp (paretoBeta2 L α * Rstar) - 1) :
      ℝ) : ℂ) • (phaseAlign N L p αs hc hs • paretoH2 N L p αs hs)
  have ht1 := exp_beta_sub_one_pos (paretoBeta1_pos hα1) hu.1
  have ht2 := exp_beta_sub_one_pos (paretoBeta2_pos hL hα0) hu.1
  have hDχ : (paretoAlpha11 p hc * paretoAlpha22 N L p αs hs - ‖paretoAlpha12 N L p αs hc hs‖ ^ 2) /
      paretoChi N L p αs α Rstar hc hs ≠ 0 := (div_pos hD hχ).ne'
  have h1sq : ‖inner ℂ (paretoH1 p hc) (paretoBeamformer N L p αs α hc hs)‖ ^ 2 =
      Real.exp (paretoBeta1 α * Rstar) - 1 := by
    rw [hbw, inner_real_smul_right, halg.1, halg.2.2, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), ← mul_assoc, inv_mul_cancel₀ hDχ, one_mul,
      Real.sq_sqrt ht1.le]
  have h2sq : ‖inner ℂ (paretoH2 N L p αs hs) (paretoBeamformer N L p αs α hc hs)‖ ^ 2 =
      Real.exp (paretoBeta2 L α * Rstar) - 1 := by
    rw [← norm_inner_u2 N L p αs hc hs, hbw, inner_real_smul_right, halg.2.1, halg.2.2,
      ← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      ← mul_assoc, inv_mul_cancel₀ hDχ, one_mul, Real.sq_sqrt ht2.le]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hL0 : (L : ℝ) ≠ 0 := by positivity
  refine ⟨?_, ?_⟩
  · rw [sensingRate_def, ← norm_inner_paretoH2_sq hp hαs hs, h2sq, add_sub_cancel, Real.logb,
      Real.log_exp, paretoBeta2_def]
    field_simp [hL0, hlog2]
  · rw [commRate_def, ← norm_inner_paretoH1_sq hp hc, h1sq, add_sub_cancel, Real.logb,
      Real.log_exp, paretoBeta1_def]
    field_simp [hlog2]

/-- Exact Appendix D KKT equations (17)–(19) at `paretoBeamformer` in the interior regime. -/
theorem paretoBeamformer_kkt_conditions {M : ℕ} {N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L)
    {p αs α : ℝ} (hp : 0 < p) (hαs : 0 < αs) (hα0 : 0 < α) (hα1 : α < 1)
    {hc hs : EuclideanSpace ℂ (Fin M)} (hc0 : hc ≠ 0) (hs0 : hs ≠ 0)
    (hcc : ccInstSensingRate N L p αs hs hc <
      α * (Real.logb 2 (1 + paretoAlpha11 p hc) / (1 - α)))
    (hsc : scInstCommRate p hs hc <
      (1 - α) * (Real.logb 2 (1 + paretoAlpha22 N L p αs hs) / ((L : ℝ) * α))) :
    let Rstar := paretoOptRate N L p αs α hc hs
    let μ1 := paretoMu1 N L p αs α Rstar hc hs
    let μ2 := paretoMu2 N L p αs α Rstar hc hs
    let wstar := paretoBeamformer N L p αs α hc hs
    let h1 := paretoH1 p hc
    let h2 := paretoH2 N L p αs hs
    let D := paretoAlpha11 p hc * paretoAlpha22 N L p αs hs - ‖paretoAlpha12 N L p αs hc hs‖ ^ 2
    let χ := paretoChi N L p αs α Rstar hc hs
    μ1 * paretoBeta1 α * Real.exp (paretoBeta1 α * Rstar) +
        μ2 * paretoBeta2 L α * Real.exp (paretoBeta2 L α * Rstar) = 1 ∧
      (μ1 : ℂ) • (inner ℂ h1 wstar • h1) + (μ2 : ℂ) • (inner ℂ h2 wstar • h2) =
        ((D / χ : ℝ) : ℂ) • wstar := by
  intro Rstar μ1 μ2 wstar h1 h2 D χ
  have hD := paretoDet_pos_of_interior hN hL hp hαs hα0 hα1 hc0 hs0 hcc hsc
  have hu := (paretoOptRate_unique_eq_interior hN hL hp hαs hα0 hα1 hc0 hs0 hcc hsc).1
  have hχ := paretoChi_pos_of_rho_pos hL hα0 hα1 hu.2.1 hu.2.2.1
  have halg := interior_vector_algebra hL hp hαs hα0 hα1 hu.1 hD hu.2.1 hu.2.2.1 hu.2.2.2
  refine ⟨?_, ?_⟩
  · dsimp only [μ1, μ2, χ]
    rw [paretoMu1_def, paretoMu2_def]
    have hχne : paretoChi N L p αs α Rstar hc hs ≠ 0 := hχ.ne'
    calc paretoRho1 N L p αs α Rstar hc hs / paretoChi N L p αs α Rstar hc hs *
          paretoBeta1 α * Real.exp (paretoBeta1 α * Rstar) +
          paretoRho2 N L p αs α Rstar hc hs / paretoChi N L p αs α Rstar hc hs *
          paretoBeta2 L α * Real.exp (paretoBeta2 L α * Rstar)
        = paretoChi N L p αs α Rstar hc hs / paretoChi N L p αs α Rstar hc hs := by
            rw [paretoChi_def]; ring
      _ = 1 := div_self hχne
  · set u2 := phaseAlign N L p αs hc hs • h2
    set y1 := Real.sqrt (Real.exp (paretoBeta1 α * Rstar) - 1)
    set y2 := Real.sqrt (Real.exp (paretoBeta2 L α * Rstar) - 1)
    set v := ((μ1 * y1 : ℝ) : ℂ) • h1 + ((μ2 * y2 : ℝ) : ℂ) • u2
    have hbw : wstar = (‖v‖⁻¹ : ℝ) • v := by
      dsimp only [wstar]
      rw [paretoBeamformer_def]
      simp only [not_le.mpr hα0, not_le.mpr hα1, not_le.mpr hcc, not_le.mpr hsc, ↓reduceIte,
        ← Complex.ofReal_mul]
      rfl
    have hDχ : D / χ ≠ 0 := (div_pos hD hχ).ne'
    have hw1 : inner ℂ h1 wstar = (y1 : ℂ) := by
      rw [hbw, inner_real_smul_right, halg.1, halg.2.2, ← Complex.ofReal_mul, ← mul_assoc,
        inv_mul_cancel₀ hDχ, one_mul]
    have hwu2 : inner ℂ u2 wstar = (y2 : ℂ) := by
      rw [hbw, inner_real_smul_right, halg.2.1, halg.2.2, ← Complex.ofReal_mul, ← mul_assoc,
        inv_mul_cancel₀ hDχ, one_mul]
    have hw2_h2 : inner ℂ h2 wstar • h2 = (y2 : ℂ) • u2 := by
      have hphase : phaseAlign N L p αs hc hs * star (phaseAlign N L p αs hc hs) = 1 := by
        rw [mul_comm, Complex.star_def, Complex.conj_mul', norm_phaseAlign]; simp
      have hinner : star (phaseAlign N L p αs hc hs) * inner ℂ h2 wstar = (y2 : ℂ) := by
        simpa [u2, inner_smul_left, Complex.star_def] using hwu2
      calc inner ℂ h2 wstar • h2
          = ((phaseAlign N L p αs hc hs * star (phaseAlign N L p αs hc hs)) *
              inner ℂ h2 wstar) • h2 := by rw [hphase, one_mul]
        _ = (star (phaseAlign N L p αs hc hs) * inner ℂ h2 wstar) •
              (phaseAlign N L p αs hc hs • h2) := by rw [smul_smul]; congr 1; ring
        _ = (y2 : ℂ) • u2 := by rw [hinner]
    rw [hw1, hw2_h2, smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    calc ((μ1 * y1 : ℝ) : ℂ) • h1 + ((μ2 * y2 : ℝ) : ℂ) • u2
        = v := rfl
      _ = ((D / χ : ℝ) : ℂ) • ((‖v‖⁻¹ : ℝ) • v) := by
          rw [halg.2.2, ← Complex.coe_smul, smul_smul, ← Complex.ofReal_mul,
            mul_inv_cancel₀ hDχ, Complex.ofReal_one, one_smul]
      _ = ((D / χ : ℝ) : ℂ) • wstar := by rw [← hbw]

/-! ### Boundary Regimes and Global Optimality (Theorem 7) -/

/-- Boundary regime (C-C active): when `α = 0` or `α * R_{1,max} ≤ ccInstSensingRate`,
`paretoBeamformer` reduces to `ccBeamformer hc`. -/
theorem paretoBeamformer_eq_ccBeamformer_of_le {M : ℕ} {N L : ℕ} {p αs α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) {hc hs : EuclideanSpace ℂ (Fin M)}
    (hcond : α = 0 ∨
      (α < 1 ∧ α * (Real.logb 2 (1 + paretoAlpha11 p hc) / (1 - α)) ≤
        ccInstSensingRate N L p αs hs hc)) :
    paretoBeamformer N L p αs α hc hs = ccBeamformer hc := by
  rw [paretoBeamformer_def]
  rcases hcond with rfl | ⟨hα1, hle⟩
  · simp
  · by_cases h0 : α ≤ 0
    · simp [h0]
    · simp [h0, not_le.mpr hα1, hle]

/-- Optimal rate in the C-C active boundary regime. -/
theorem paretoOptRate_eq_cc_of_le {M : ℕ} {N L : ℕ} {p αs α : ℝ} (hp : 0 < p)
    (hα1 : α < 1) {hc hs : EuclideanSpace ℂ (Fin M)} (hc0 : hc ≠ 0)
    (hle : α * (Real.logb 2 (1 + paretoAlpha11 p hc) / (1 - α)) ≤
      ccInstSensingRate N L p αs hs hc) :
    paretoOptRate N L p αs α hc hs = Real.logb 2 (1 + paretoAlpha11 p hc) / (1 - α) := by
  set R1 := Real.logb 2 (1 + paretoAlpha11 p hc) / (1 - α)
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hfeas : IsParetoFeasible N L p αs α hc hs (ccBeamformer hc) R1 := by
    rw [isParetoFeasible_iff]
    refine ⟨norm_ccBeamformer hc0, by rwa [← ccInstSensingRate_def], ?_⟩
    rw [pareto_commRate_ccBeamformer hc0, ccInstCommRate_def, ← paretoAlpha11_def]
    exact le_of_eq (mul_div_cancel₀ _ h1α.ne')
  have hub : ∀ R ∈ {R | ∃ w, IsParetoFeasible N L p αs α hc hs w R}, R ≤ R1 := by
    intro R ⟨w, hw⟩
    rw [isParetoFeasible_iff] at hw
    have h1 : (1 - α) * R ≤ Real.logb 2 (1 + paretoAlpha11 p hc) :=
      hw.2.2.trans (by simpa [ccInstCommRate_def, paretoAlpha11_def] using
        pareto_commRate_le_ccInstCommRate hp hw.1)
    rwa [le_div_iff₀ h1α, mul_comm]
  rw [paretoOptRate_def]
  exact le_antisymm (csSup_le ⟨R1, ccBeamformer hc, hfeas⟩ hub)
    (le_csSup ⟨R1, hub⟩ ⟨ccBeamformer hc, hfeas⟩)

/-- Boundary regime (S-C active): when `α = 1` or `(1 - α) * R_{2,max} ≤ scInstCommRate`
(and the C-C branch does not trigger), `paretoBeamformer` reduces to `scBeamformer hs`. -/
theorem paretoBeamformer_eq_scBeamformer_of_le {M : ℕ} {N L : ℕ} {p αs α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) {hc hs : EuclideanSpace ℂ (Fin M)}
    (hcond : α = 1 ∨
      (0 < α ∧ ccInstSensingRate N L p αs hs hc <
          α * (Real.logb 2 (1 + paretoAlpha11 p hc) / (1 - α)) ∧
        (1 - α) * (Real.logb 2 (1 + paretoAlpha22 N L p αs hs) / ((L : ℝ) * α)) ≤
          scInstCommRate p hs hc)) :
    paretoBeamformer N L p αs α hc hs = scBeamformer hs := by
  rw [paretoBeamformer_def]
  rcases hcond with rfl | ⟨hα0, hcc, hle⟩
  · simp
  · by_cases h1 : 1 ≤ α
    · simp [not_le.mpr hα0, h1]
    · simp [not_le.mpr hα0, h1, not_le.mpr hcc, hle]

/-- Optimal rate in the S-C active boundary regime. -/
theorem paretoOptRate_eq_sc_of_le {M : ℕ} {N L : ℕ} (hL : 1 ≤ L) {p αs α : ℝ}
    (hp : 0 < p) (hαs : 0 < αs) (hα0 : 0 < α)
    {hc hs : EuclideanSpace ℂ (Fin M)} (hs0 : hs ≠ 0)
    (hle : (1 - α) * (Real.logb 2 (1 + paretoAlpha22 N L p αs hs) / ((L : ℝ) * α)) ≤
      scInstCommRate p hs hc) :
    paretoOptRate N L p αs α hc hs =
      Real.logb 2 (1 + paretoAlpha22 N L p αs hs) / ((L : ℝ) * α) := by
  set R2 := Real.logb 2 (1 + paretoAlpha22 N L p αs hs) / ((L : ℝ) * α)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  have hfeas : IsParetoFeasible N L p αs α hc hs (scBeamformer hs) R2 := by
    rw [isParetoFeasible_iff]
    refine ⟨norm_scBeamformer hs0, ?_, by rwa [← scInstCommRate_def]⟩
    rw [← scSensingRate_def, scSensingRate_eq_logb hs0]
    exact le_of_eq (by dsimp only [R2]; field_simp [hL_pos.ne', hα0.ne'])
  have hub : ∀ R ∈ {R | ∃ w, IsParetoFeasible N L p αs α hc hs w R}, R ≤ R2 := by
    intro R ⟨w, hw⟩
    rw [isParetoFeasible_iff] at hw
    have h1 : α * R ≤ ((L : ℝ)⁻¹) * Real.logb 2 (1 + paretoAlpha22 N L p αs hs) :=
      hw.2.1.trans (by rw [← scSensingRate_eq_logb hs0]; exact
        pareto_sensingRate_le_scSensingRate hL hp hαs hs0 hw.1)
    rw [le_div_iff₀ (mul_pos hL_pos hα0)]
    have := mul_le_mul_of_nonneg_left h1 hL_pos.le
    have hl : (L : ℝ) * ((L : ℝ)⁻¹ * Real.logb 2 (1 + paretoAlpha22 N L p αs hs)) =
        Real.logb 2 (1 + paretoAlpha22 N L p αs hs) := by field_simp [hL_pos.ne']
    linarith
  rw [paretoOptRate_def]
  exact le_antisymm (csSup_le ⟨R2, scBeamformer hs, hfeas⟩ hub)
    (le_csSup ⟨R2, hub⟩ ⟨scBeamformer hs, hfeas⟩)

/-- `paretoBeamformer` has unit norm for every `α ∈ [0, 1]` and nonzero channels `h_c, h_s`. -/
theorem paretoBeamformer_norm_eq_one {M : ℕ} {N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L)
    {p αs α : ℝ} (hp : 0 < p) (hαs : 0 < αs) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {hc hs : EuclideanSpace ℂ (Fin M)} (hc0 : hc ≠ 0) (hs0 : hs ≠ 0) :
    ‖paretoBeamformer N L p αs α hc hs‖ = 1 := by
  rcases eq_or_lt_of_le hα.1 with rfl | hα0
  · rw [paretoBeamformer_eq_ccBeamformer_of_le hα (Or.inl rfl)]; exact norm_ccBeamformer hc0
  rcases eq_or_lt_of_le hα.2 with rfl | hα1
  · rw [paretoBeamformer_eq_scBeamformer_of_le hα (Or.inl rfl)]; exact norm_scBeamformer hs0
  by_cases hcc : α * (Real.logb 2 (1 + paretoAlpha11 p hc) / (1 - α)) ≤
      ccInstSensingRate N L p αs hs hc
  · rw [paretoBeamformer_eq_ccBeamformer_of_le hα (Or.inr ⟨hα1, hcc⟩)]; exact norm_ccBeamformer hc0
  push Not at hcc
  by_cases hsc : (1 - α) * (Real.logb 2 (1 + paretoAlpha22 N L p αs hs) / ((L : ℝ) * α)) ≤
      scInstCommRate p hs hc
  · rw [paretoBeamformer_eq_scBeamformer_of_le hα (Or.inr ⟨hα0, hcc, hsc⟩)]
    exact norm_scBeamformer hs0
  push Not at hsc
  have hD := paretoDet_pos_of_interior hN hL hp hαs hα0 hα1 hc0 hs0 hcc hsc
  have hu := (paretoOptRate_unique_eq_interior hN hL hp hαs hα0 hα1 hc0 hs0 hcc hsc).1
  have halg := interior_vector_algebra hL hp hαs hα0 hα1 hu.1 hD hu.2.1 hu.2.2.1 hu.2.2.2
  have hχ := paretoChi_pos_of_rho_pos hL hα0 hα1 hu.2.1 hu.2.2.1
  have hv_pos : 0 < (paretoAlpha11 p hc * paretoAlpha22 N L p αs hs -
      ‖paretoAlpha12 N L p αs hc hs‖ ^ 2) /
      paretoChi N L p αs α (paretoOptRate N L p αs α hc hs) hc hs := div_pos hD hχ
  rw [paretoBeamformer_def]
  simp only [not_le.mpr hα0, not_le.mpr hα1, not_le.mpr hcc, not_le.mpr hsc, ↓reduceIte,
    ← Complex.ofReal_mul]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), halg.2.2,
    inv_mul_cancel₀ hv_pos.ne']

/-- Global feasibility of `(paretoBeamformer, paretoOptRate)` in problem (12) for all
`α ∈ [0, 1]`. -/
theorem isParetoFeasible_paretoBeamformer {M : ℕ} {N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L)
    {p αs α : ℝ} (hp : 0 < p) (hαs : 0 < αs) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {hc hs : EuclideanSpace ℂ (Fin M)} (hc0 : hc ≠ 0) (hs0 : hs ≠ 0) :
    IsParetoFeasible N L p αs α hc hs (paretoBeamformer N L p αs α hc hs)
      (paretoOptRate N L p αs α hc hs) := by
  rw [isParetoFeasible_iff]
  refine ⟨paretoBeamformer_norm_eq_one hN hL hp hαs hα hc0 hs0, ?_⟩
  rcases eq_or_lt_of_le hα.1 with rfl | hα0
  · rw [paretoBeamformer_eq_ccBeamformer_of_le hα (Or.inl rfl),
      paretoOptRate_eq_cc_of_le hp zero_lt_one hc0 (by
        rw [zero_mul, ccInstSensingRate_def, sensingRate_def]
        exact mul_nonneg (by positivity) (Real.logb_nonneg (by norm_num) (by
          have : 0 ≤ p * (N : ℝ) * (L : ℝ) * αs * ‖inner ℂ (ccBeamformer hc) hs‖ ^ 2 := by
            positivity
          linarith)))]
    rw [zero_mul, sub_zero, div_one, one_mul, pareto_commRate_ccBeamformer hc0, ccInstCommRate_def,
      paretoAlpha11_def]
    refine ⟨?_, le_rfl⟩
    rw [sensingRate_def]
    exact mul_nonneg (by positivity) (Real.logb_nonneg (by norm_num) (by
      have : 0 ≤ p * (N : ℝ) * (L : ℝ) * αs * ‖inner ℂ (ccBeamformer hc) hs‖ ^ 2 := by positivity
      linarith))
  rcases eq_or_lt_of_le hα.2 with rfl | hα1
  · rw [paretoBeamformer_eq_scBeamformer_of_le hα (Or.inl rfl),
      paretoOptRate_eq_sc_of_le hL hp hαs zero_lt_one hs0 (by
        rw [sub_self, zero_mul, scInstCommRate_def, commRate_def]
        exact Real.logb_nonneg (by norm_num) (by
          have : 0 ≤ p * ‖inner ℂ (scBeamformer hs) hc‖ ^ 2 := by positivity
          linarith))]
    rw [one_mul, sub_self, zero_mul, mul_one, ← scSensingRate_def, scSensingRate_eq_logb hs0,
      div_eq_inv_mul]
    refine ⟨le_rfl, ?_⟩
    rw [commRate_def]
    exact Real.logb_nonneg (by norm_num) (by
      have : 0 ≤ p * ‖inner ℂ (scBeamformer hs) hc‖ ^ 2 := by positivity
      linarith)
  by_cases hcc : α * (Real.logb 2 (1 + paretoAlpha11 p hc) / (1 - α)) ≤
      ccInstSensingRate N L p αs hs hc
  · rw [paretoBeamformer_eq_ccBeamformer_of_le hα (Or.inr ⟨hα1, hcc⟩),
      paretoOptRate_eq_cc_of_le hp hα1 hc0 hcc]
    refine ⟨by rwa [← ccInstSensingRate_def], ?_⟩
    rw [pareto_commRate_ccBeamformer hc0, ccInstCommRate_def, ← paretoAlpha11_def]
    exact le_of_eq (mul_div_cancel₀ _ (sub_pos.mpr hα1).ne')
  push Not at hcc
  by_cases hsc : (1 - α) * (Real.logb 2 (1 + paretoAlpha22 N L p αs hs) / ((L : ℝ) * α)) ≤
      scInstCommRate p hs hc
  · rw [paretoBeamformer_eq_scBeamformer_of_le hα (Or.inr ⟨hα0, hcc, hsc⟩),
      paretoOptRate_eq_sc_of_le hL hp hαs hα0 hs0 hsc]
    refine ⟨?_, by rwa [← scInstCommRate_def]⟩
    rw [← scSensingRate_def, scSensingRate_eq_logb hs0]
    have hL0 : (L : ℝ) ≠ 0 := by positivity
    exact le_of_eq (by field_simp [hL0, hα0.ne'])
  push Not at hsc
  have hr := paretoBeamformer_interior_rates_eq hN hL hp hαs hα0 hα1 hc0 hs0 hcc hsc
  exact ⟨hr.1.ge, hr.2.ge⟩

/-- Global optimality (Theorem 7): every feasible pair `(w, R)` for problem (12) satisfies
`R ≤ paretoOptRate`. -/
theorem paretoOptRate_isGreatest {M : ℕ} {N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L)
    {p αs α : ℝ} (hp : 0 < p) (hαs : 0 < αs) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {hc hs : EuclideanSpace ℂ (Fin M)} (hc0 : hc ≠ 0) (hs0 : hs ≠ 0)
    {w : EuclideanSpace ℂ (Fin M)} {R : ℝ}
    (hfeas : IsParetoFeasible N L p αs α hc hs w R) :
    R ≤ paretoOptRate N L p αs α hc hs := by
  have hfeas' := (isParetoFeasible_iff ..).mp hfeas
  rcases eq_or_lt_of_le hα.1 with rfl | hα0
  · rw [paretoOptRate_eq_cc_of_le hp zero_lt_one hc0 (by
      rw [zero_mul, ccInstSensingRate_def, sensingRate_def]
      exact mul_nonneg (by positivity) (Real.logb_nonneg (by norm_num) (by
        have : 0 ≤ p * (N : ℝ) * (L : ℝ) * αs * ‖inner ℂ (ccBeamformer hc) hs‖ ^ 2 := by positivity
        linarith)))]
    rw [sub_zero, div_one]
    have := hfeas'.2.2.trans (pareto_commRate_le_ccInstCommRate hp hfeas'.1)
    simpa [ccInstCommRate_def, paretoAlpha11_def] using this
  rcases eq_or_lt_of_le hα.2 with rfl | hα1
  · rw [paretoOptRate_eq_sc_of_le hL hp hαs zero_lt_one hs0 (by
      rw [sub_self, zero_mul, scInstCommRate_def, commRate_def]
      exact Real.logb_nonneg (by norm_num) (by
        have : 0 ≤ p * ‖inner ℂ (scBeamformer hs) hc‖ ^ 2 := by positivity
        linarith))]
    rw [mul_one, div_eq_inv_mul, ← scSensingRate_eq_logb hs0]
    simpa using hfeas'.2.1.trans (pareto_sensingRate_le_scSensingRate hL hp hαs hs0 hfeas'.1)
  by_cases hcc : α * (Real.logb 2 (1 + paretoAlpha11 p hc) / (1 - α)) ≤
      ccInstSensingRate N L p αs hs hc
  · rw [paretoOptRate_eq_cc_of_le hp hα1 hc0 hcc, le_div_iff₀ (sub_pos.mpr hα1), mul_comm]
    exact hfeas'.2.2.trans (by simpa [ccInstCommRate_def, paretoAlpha11_def] using
      pareto_commRate_le_ccInstCommRate hp hfeas'.1)
  push Not at hcc
  by_cases hsc : (1 - α) * (Real.logb 2 (1 + paretoAlpha22 N L p αs hs) / ((L : ℝ) * α)) ≤
      scInstCommRate p hs hc
  · rw [paretoOptRate_eq_sc_of_le hL hp hαs hα0 hs0 hsc]
    have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
    rw [le_div_iff₀ (mul_pos hL_pos hα0)]
    have h1 := hfeas'.2.1.trans (pareto_sensingRate_le_scSensingRate hL hp hαs hs0 hfeas'.1)
    rw [scSensingRate_eq_logb hs0] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hL_pos.le
    have hl : (L : ℝ) * ((L : ℝ)⁻¹ * Real.logb 2 (1 + paretoAlpha22 N L p αs hs)) =
        Real.logb 2 (1 + paretoAlpha22 N L p αs hs) := by field_simp [hL_pos.ne']
    linarith
  push Not at hsc
  have hD := paretoDet_pos_of_interior hN hL hp hαs hα0 hα1 hc0 hs0 hcc hsc
  have hu := (paretoOptRate_unique_eq_interior hN hL hp hαs hα0 hα1 hc0 hs0 hcc hsc).1
  exact (paretoOptRate_eq_of_interior_root hL hp hαs hα0 hα1 hD hu.1 hu.2.1 hu.2.2.1 hu.2.2.2).2
    w R hfeas

/-- Concrete non-degenerate witness (`M = 2`, `N = 1`, `L = 1`, `p = 1`, `α_s = 1`, `α = 1 / 2`,
orthogonal unit channels `h_c = e_0` and `h_s = e_1`) jointly inhabiting the strict interior
regime of Theorem 7, with strictly positive optimal rate `R^⋆ > 0`, strictly positive KKT
multipliers `μ_1, μ_2 > 0`, and unit-norm feasible beamformer `paretoBeamformer`. -/
theorem paretoInterior_nonvacuous_witness :
    let hc : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
    let hs : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℂ)
    hc ≠ 0 ∧ hs ≠ 0 ∧
      ccInstSensingRate 1 1 1 1 hs hc <
        (1 / 2 : ℝ) * (Real.logb 2 (1 + paretoAlpha11 1 hc) / (1 - (1 / 2 : ℝ))) ∧
      scInstCommRate 1 hs hc <
        (1 - (1 / 2 : ℝ)) *
          (Real.logb 2 (1 + paretoAlpha22 1 1 1 1 hs) / ((1 : ℝ) * (1 / 2 : ℝ))) ∧
      IsParetoFeasible 1 1 1 1 (1 / 2) hc hs
        (paretoBeamformer 1 1 1 1 (1 / 2) hc hs) (paretoOptRate 1 1 1 1 (1 / 2) hc hs) ∧
      0 < paretoOptRate 1 1 1 1 (1 / 2) hc hs ∧
      0 < paretoMu1 1 1 1 1 (1 / 2) (paretoOptRate 1 1 1 1 (1 / 2) hc hs) hc hs ∧
      0 < paretoMu2 1 1 1 1 (1 / 2) (paretoOptRate 1 1 1 1 (1 / 2) hc hs) hc hs := by
  intro hc hs
  have hhc_norm : ‖hc‖ = 1 := by simp [hc]
  have hhs_norm : ‖hs‖ = 1 := by simp [hs]
  have hc0 : hc ≠ 0 := by intro h; simp [h] at hhc_norm
  have hs0 : hs ≠ 0 := by intro h; simp [h] at hhs_norm
  have horth : inner ℂ hc hs = 0 := by
    simp [hc, hs, EuclideanSpace.inner_single_left]
  have horth' : inner ℂ hs hc = 0 := by
    simp [hc, hs, EuclideanSpace.inner_single_left]
  have hcc_val : ccInstSensingRate 1 1 1 1 hs hc = 0 := by
    rw [ccInstSensingRate_def, sensingRate_def, ccBeamformer_def, hhc_norm]
    simp [horth]
  have hsc_val : scInstCommRate 1 hs hc = 0 := by
    rw [scInstCommRate_def, commRate_def, scBeamformer_def, hhs_norm]
    simp [horth']
  have ha11 : paretoAlpha11 1 hc = 1 := by rw [paretoAlpha11_def, hhc_norm]; norm_num
  have ha22 : paretoAlpha22 1 1 1 1 hs = 1 := by rw [paretoAlpha22_def, hhs_norm]; norm_num
  have hcc : ccInstSensingRate 1 1 1 1 hs hc <
      (1 / 2 : ℝ) * (Real.logb 2 (1 + paretoAlpha11 1 hc) / (1 - (1 / 2 : ℝ))) := by
    rw [hcc_val, ha11]
    norm_num [Real.logb_self_eq_one one_lt_two]
  have hsc : scInstCommRate 1 hs hc <
      (1 - (1 / 2 : ℝ)) *
        (Real.logb 2 (1 + paretoAlpha22 1 1 1 1 hs) / ((1 : ℝ) * (1 / 2 : ℝ))) := by
    rw [hsc_val, ha22]
    norm_num [Real.logb_self_eq_one one_lt_two]
  have hα : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hfeas := isParetoFeasible_paretoBeamformer (N := 1) (L := 1) le_rfl le_rfl
    zero_lt_one zero_lt_one hα hc0 hs0
  have hu := (paretoOptRate_unique_eq_interior (N := 1) (L := 1) le_rfl le_rfl
    zero_lt_one zero_lt_one (by norm_num) (by norm_num) hc0 hs0 hcc (by simpa using hsc)).1
  have hmu := paretoMu_pos_of_interior (N := 1) (L := 1) le_rfl le_rfl
    zero_lt_one zero_lt_one (by norm_num) (by norm_num) hc0 hs0 hcc (by simpa using hsc)
  exact ⟨hc0, hs0, hcc, hsc, hfeas, hu.1, hmu.1, hmu.2⟩

end

end Papers.arxiv_2307_15023
