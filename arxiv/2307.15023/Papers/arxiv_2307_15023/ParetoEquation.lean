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

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Pareto Rate-Profile Equation and Interior Analysis

Formalizes the scalar rate-profile equation, Gram projection inequalities, strict monotonicity of
the interior equation, and existence of the interior root used in Theorem 7
(`Optimal_Solution_Problem_CR_SR_Tradeoff`) of Ouyang, Liu, and Zhang, *Revealing the Impact of
Beamforming in ISAC* (`arXiv:2307.15023v1`), under standard Lean axioms.

## Main declarations

- `paretoEqLHS`: left-hand side of the scalar rate equation in Theorem 7.
- `norm_phaseAlign`, `inner_paretoH1_self`, `inner_paretoH1_u2`, `inner_u2_self`,
  `norm_inner_paretoH1_sq`, `norm_inner_paretoH2_sq`, `norm_inner_u2`, `gram_quad_le`:
  phase-alignment and Gram-matrix algebraic identities and bounds.
- `pareto_commRate_le_ccInstCommRate`, `pareto_sensingRate_le_scSensingRate`,
  `pareto_commRate_ccBeamformer`, `norm_ccBeamformer`, `norm_scBeamformer`, `scSensingRate_eq_logb`,
  `le_commRate_iff_exp_sub_one_le`, `le_sensingRate_iff_exp_sub_one_le`:
  rate-constraint reformulations and extreme-beamformer bounds.
- `paretoBeta1_pos`, `paretoBeta2_pos`, `paretoEqLHS_eq_quad`,
  `paretoEqLHS_strictMonoOn_interior`, `paretoDet_pos_of_interior`, `exists_interior_root`:
  monotonicity and interior-root existence for the Theorem 7 rate-profile equation.

## Source correspondence

- `Manuscript.tex`, Section III-C (`Pareto Optimal Design`,
  Theorem 7) and Appendix D (`Proof of Theorem 7`).
-/

namespace Papers.arxiv_2307_15023

open MeasureTheory Real
open scoped InnerProductSpace

public section

/-! ### Left-Hand Side of the Theorem 7 Rate Equation -/

/-- Left-hand side of the scalar rate equation in Theorem 7:
`ϱ_2(R) (e^{β_2 R} - 1) + ϱ_1(R) (e^{β_1 R} - 1)`. -/
noncomputable def paretoEqLHS {M : ℕ} (N L : ℕ) (p αs α : ℝ)
    (hc hs : EuclideanSpace ℂ (Fin M)) (R : ℝ) : ℝ :=
  paretoRho2 N L p αs α R hc hs * (Real.exp (paretoBeta2 L α * R) - 1) +
    paretoRho1 N L p αs α R hc hs * (Real.exp (paretoBeta1 α * R) - 1)

lemma paretoEqLHS_def {M : ℕ} (N L : ℕ) (p αs α : ℝ)
    (hc hs : EuclideanSpace ℂ (Fin M)) (R : ℝ) :
    paretoEqLHS N L p αs α hc hs R =
      paretoRho2 N L p αs α R hc hs * (Real.exp (paretoBeta2 L α * R) - 1) +
        paretoRho1 N L p αs α R hc hs * (Real.exp (paretoBeta1 α * R) - 1) := by
  rfl

@[simp]
lemma paretoEqLHS_apply {M : ℕ} (N L : ℕ) (p αs α : ℝ)
    (hc hs : EuclideanSpace ℂ (Fin M)) (R : ℝ) :
    paretoEqLHS N L p αs α hc hs R =
      paretoRho2 N L p αs α R hc hs * (Real.exp (paretoBeta2 L α * R) - 1) +
        paretoRho1 N L p αs α R hc hs * (Real.exp (paretoBeta1 α * R) - 1) := by
  rfl

/-! ### Algebraic, Phase-Alignment, and Gram Projection Lemmas -/

lemma norm_phaseAlign {M : ℕ} (N L : ℕ) (p αs : ℝ)
    (hc hs : EuclideanSpace ℂ (Fin M)) :
    ‖phaseAlign N L p αs hc hs‖ = 1 := by
  rw [phaseAlign_def]
  have h : -(Complex.I * (Complex.arg (paretoAlpha12 N L p αs hc hs) : ℂ)) =
      ((-Complex.arg (paretoAlpha12 N L p αs hc hs) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma phaseAlign_mul_alpha12 {M : ℕ} (N L : ℕ) (p αs : ℝ)
    (hc hs : EuclideanSpace ℂ (Fin M)) :
    phaseAlign N L p αs hc hs * paretoAlpha12 N L p αs hc hs =
      (‖paretoAlpha12 N L p αs hc hs‖ : ℂ) := by
  set z := paretoAlpha12 N L p αs hc hs
  rw [phaseAlign_def]
  have hz : z = (‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I z).symm
  conv_lhs => rhs; rw [hz]
  rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
  have h0 : -(Complex.I * (Complex.arg z : ℂ)) + (Complex.arg z : ℂ) * Complex.I = 0 := by ring
  rw [h0, Complex.exp_zero, mul_one]

private lemma inner_real_smul_left {M : ℕ} (r : ℝ) (x y : EuclideanSpace ℂ (Fin M)) :
    inner ℂ (r • x) y = (r : ℂ) * inner ℂ x y := by
  rw [← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal]

private lemma inner_real_smul_right {M : ℕ} (r : ℝ) (x y : EuclideanSpace ℂ (Fin M)) :
    inner ℂ x (r • y) = (r : ℂ) * inner ℂ x y := by
  rw [← Complex.coe_smul, inner_smul_right]

private lemma inner_hc_phaseAlign_hs {M : ℕ} {N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L)
    {p αs : ℝ} (hp : 0 < p) (hαs : 0 < αs) (hc hs : EuclideanSpace ℂ (Fin M)) :
    inner ℂ hc (phaseAlign N L p αs hc hs • hs) = (‖inner ℂ hc hs‖ : ℂ) := by
  have hNL : 0 < (N : ℝ) * (L : ℝ) * αs := by positivity
  have hc_pos : 0 < p * Real.sqrt ((N : ℝ) * (L : ℝ) * αs) := mul_pos hp (Real.sqrt_pos.mpr hNL)
  have hmul := phaseAlign_mul_alpha12 N L p αs hc hs
  rw [paretoAlpha12_def, ← Complex.ofReal_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hc_pos.le] at hmul
  rw [inner_smul_right]
  have hc_ne : ((p * Real.sqrt ((N : ℝ) * (L : ℝ) * αs) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hc_pos.ne'
  apply mul_left_cancel₀ hc_ne
  calc
    ((p * Real.sqrt ((N : ℝ) * (L : ℝ) * αs) : ℝ) : ℂ) *
        (phaseAlign N L p αs hc hs * inner ℂ hc hs)
      = phaseAlign N L p αs hc hs *
          (((p * Real.sqrt ((N : ℝ) * (L : ℝ) * αs) : ℝ) : ℂ) * inner ℂ hc hs) := by ring
    _ = ((p * Real.sqrt ((N : ℝ) * (L : ℝ) * αs) * ‖inner ℂ hc hs‖ : ℝ) : ℂ) := by
          simpa using hmul
    _ = ((p * Real.sqrt ((N : ℝ) * (L : ℝ) * αs) : ℝ) : ℂ) * (‖inner ℂ hc hs‖ : ℂ) := by
          push_cast; rfl

lemma inner_paretoH1_self {M : ℕ} {p : ℝ} (hp : 0 < p)
    (hc : EuclideanSpace ℂ (Fin M)) :
    inner ℂ (paretoH1 p hc) (paretoH1 p hc) = (paretoAlpha11 p hc : ℂ) := by
  rw [paretoH1_def, paretoAlpha11_def, inner_real_smul_left, inner_real_smul_right,
    inner_self_eq_norm_sq_to_K]
  have hsq : (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hp.le
  simp only [Complex.coe_algebraMap]
  calc
    (Real.sqrt p : ℂ) * ((Real.sqrt p : ℂ) * (‖hc‖ : ℂ) ^ 2)
      = ((Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)) * (‖hc‖ : ℂ) ^ 2 := by ring
    _ = (p : ℂ) * (‖hc‖ : ℂ) ^ 2 := by rw [hsq]
    _ = ((p * ‖hc‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl

private lemma norm_sq_paretoH1 {M : ℕ} {p : ℝ} (hp : 0 < p) (hc : EuclideanSpace ℂ (Fin M)) :
    ‖paretoH1 p hc‖ ^ 2 = paretoAlpha11 p hc := by
  rw [paretoH1_def, paretoAlpha11_def, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg p),
    mul_pow, Real.sq_sqrt hp.le]

private lemma inner_paretoH2_self {M : ℕ} {N L : ℕ} {p αs : ℝ}
    (hp : 0 < p) (hαs : 0 < αs) (hs : EuclideanSpace ℂ (Fin M)) :
    inner ℂ (paretoH2 N L p αs hs) (paretoH2 N L p αs hs) =
      (paretoAlpha22 N L p αs hs : ℂ) := by
  have hnn : 0 ≤ p * (N : ℝ) * (L : ℝ) * αs := by positivity
  rw [paretoH2_def, paretoAlpha22_def, inner_real_smul_left, inner_real_smul_right,
    inner_self_eq_norm_sq_to_K]
  have hsq : (Real.sqrt (p * (N : ℝ) * (L : ℝ) * αs) : ℂ) *
      (Real.sqrt (p * (N : ℝ) * (L : ℝ) * αs) : ℂ) =
      ((p * (N : ℝ) * (L : ℝ) * αs : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hnn
  simp only [Complex.coe_algebraMap]
  calc
    (Real.sqrt (p * (N : ℝ) * (L : ℝ) * αs) : ℂ) *
        ((Real.sqrt (p * (N : ℝ) * (L : ℝ) * αs) : ℂ) * (‖hs‖ : ℂ) ^ 2)
      = ((Real.sqrt (p * (N : ℝ) * (L : ℝ) * αs) : ℂ) *
          (Real.sqrt (p * (N : ℝ) * (L : ℝ) * αs) : ℂ)) * (‖hs‖ : ℂ) ^ 2 := by ring
    _ = ((p * (N : ℝ) * (L : ℝ) * αs : ℝ) : ℂ) * (‖hs‖ : ℂ) ^ 2 := by rw [hsq]
    _ = ((p * (N : ℝ) * (L : ℝ) * αs * ‖hs‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl

private lemma norm_sq_paretoH2 {M : ℕ} {N L : ℕ} {p αs : ℝ}
    (hp : 0 < p) (hαs : 0 < αs) (hs : EuclideanSpace ℂ (Fin M)) :
    ‖paretoH2 N L p αs hs‖ ^ 2 = paretoAlpha22 N L p αs hs := by
  have hnn : 0 ≤ p * (N : ℝ) * (L : ℝ) * αs := by positivity
  rw [paretoH2_def, paretoAlpha22_def, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt hnn]

private lemma inner_paretoH1_paretoH2 {M : ℕ} {N L : ℕ} {p αs : ℝ}
    (hp : 0 < p) (hc hs : EuclideanSpace ℂ (Fin M)) :
    inner ℂ (paretoH1 p hc) (paretoH2 N L p αs hs) = paretoAlpha12 N L p αs hc hs := by
  rw [paretoH1_def, paretoH2_def, paretoAlpha12_def, inner_real_smul_left, inner_real_smul_right]
  have hmul : Real.sqrt p * Real.sqrt (p * (N : ℝ) * (L : ℝ) * αs) =
      p * Real.sqrt ((N : ℝ) * (L : ℝ) * αs) := by
    have h1 : p * (N : ℝ) * (L : ℝ) * αs = p * ((N : ℝ) * (L : ℝ) * αs) := by ring
    rw [h1, Real.sqrt_mul hp.le, ← mul_assoc, Real.mul_self_sqrt hp.le]
  rw [← mul_assoc, ← Complex.ofReal_mul, hmul]
  push_cast; rfl

lemma inner_paretoH1_u2 {M : ℕ} {N L : ℕ} {p αs : ℝ}
    (hp : 0 < p) (hc hs : EuclideanSpace ℂ (Fin M)) :
    inner ℂ (paretoH1 p hc) (phaseAlign N L p αs hc hs • paretoH2 N L p αs hs) =
      (‖paretoAlpha12 N L p αs hc hs‖ : ℂ) := by
  rw [inner_smul_right, inner_paretoH1_paretoH2 hp hc hs, phaseAlign_mul_alpha12]

lemma inner_u2_self {M : ℕ} {N L : ℕ} {p αs : ℝ}
    (hp : 0 < p) (hαs : 0 < αs) (hc hs : EuclideanSpace ℂ (Fin M)) :
    inner ℂ (phaseAlign N L p αs hc hs • paretoH2 N L p αs hs)
        (phaseAlign N L p αs hc hs • paretoH2 N L p αs hs) =
      (paretoAlpha22 N L p αs hs : ℂ) := by
  rw [inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul',
    norm_phaseAlign, Complex.ofReal_one, one_pow, one_mul, inner_paretoH2_self hp hαs hs]

private lemma paretoDet_nonneg {M : ℕ} {N L : ℕ} {p αs : ℝ}
    (hp : 0 < p) (hαs : 0 < αs) (hc hs : EuclideanSpace ℂ (Fin M)) :
    0 ≤ paretoAlpha11 p hc * paretoAlpha22 N L p αs hs -
      ‖paretoAlpha12 N L p αs hc hs‖ ^ 2 := by
  rw [← norm_sq_paretoH1 hp hc, ← norm_sq_paretoH2 hp hαs hs,
    ← inner_paretoH1_paretoH2 hp hc hs]
  have hcs := norm_inner_le_norm (𝕜 := ℂ) (paretoH1 p hc) (paretoH2 N L p αs hs)
  nlinarith [norm_nonneg (inner ℂ (paretoH1 p hc) (paretoH2 N L p αs hs)),
    norm_nonneg (paretoH1 p hc), norm_nonneg (paretoH2 N L p αs hs)]

lemma norm_inner_paretoH1_sq {M : ℕ} {p : ℝ} (hp : 0 < p)
    (hc w : EuclideanSpace ℂ (Fin M)) :
    ‖inner ℂ (paretoH1 p hc) w‖ ^ 2 = p * ‖inner ℂ w hc‖ ^ 2 := by
  rw [paretoH1_def, inner_real_smul_left, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg p), mul_pow, Real.sq_sqrt hp.le, norm_inner_symm]

lemma norm_inner_paretoH2_sq {M : ℕ} {N L : ℕ} {p αs : ℝ}
    (hp : 0 < p) (hαs : 0 < αs) (hs w : EuclideanSpace ℂ (Fin M)) :
    ‖inner ℂ (paretoH2 N L p αs hs) w‖ ^ 2 =
      p * (N : ℝ) * (L : ℝ) * αs * ‖inner ℂ w hs‖ ^ 2 := by
  have hnn : 0 ≤ p * (N : ℝ) * (L : ℝ) * αs := by positivity
  rw [paretoH2_def, inner_real_smul_left, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hnn, norm_inner_symm]

lemma norm_inner_u2 {M : ℕ} (N L : ℕ) (p αs : ℝ)
    (hc hs w : EuclideanSpace ℂ (Fin M)) :
    ‖inner ℂ (phaseAlign N L p αs hc hs • paretoH2 N L p αs hs) w‖ =
      ‖inner ℂ (paretoH2 N L p αs hs) w‖ := by
  rw [inner_smul_left, norm_mul, Complex.norm_conj, norm_phaseAlign, one_mul]

/-- The 2D Gram projection inequality: for any vector `w`,
`α_22 ‖⟨h_1, w⟩‖^2 + α_11 ‖⟨h_2, w⟩‖^2 - 2 |α_12| ‖⟨h_1, w⟩‖ ‖⟨h_2, w⟩‖ ≤ D ‖w‖^2`. -/
lemma gram_quad_le {M : ℕ} {N L : ℕ} {p αs : ℝ} (hp : 0 < p) (hαs : 0 < αs)
    (hc hs w : EuclideanSpace ℂ (Fin M))
    (hD : 0 < paretoAlpha11 p hc * paretoAlpha22 N L p αs hs -
      ‖paretoAlpha12 N L p αs hc hs‖ ^ 2) :
    paretoAlpha22 N L p αs hs * ‖inner ℂ (paretoH1 p hc) w‖ ^ 2 +
      paretoAlpha11 p hc * ‖inner ℂ (paretoH2 N L p αs hs) w‖ ^ 2 -
      2 * ‖paretoAlpha12 N L p αs hc hs‖ *
        ‖inner ℂ (paretoH1 p hc) w‖ * ‖inner ℂ (paretoH2 N L p αs hs) w‖ ≤
      (paretoAlpha11 p hc * paretoAlpha22 N L p αs hs -
        ‖paretoAlpha12 N L p αs hc hs‖ ^ 2) * ‖w‖ ^ 2 := by
  set h1 := paretoH1 p hc
  set u2 := phaseAlign N L p αs hc hs • paretoH2 N L p αs hs
  set a11 := paretoAlpha11 p hc
  set a22 := paretoAlpha22 N L p αs hs
  set a12 := ‖paretoAlpha12 N L p αs hc hs‖
  set D := a11 * a22 - a12 ^ 2
  set z1 : ℂ := inner ℂ h1 w
  set z2 : ℂ := inner ℂ u2 w
  set c1 : ℂ := ((a22 : ℂ) * z1 - (a12 : ℂ) * z2) / (D : ℂ)
  set c2 : ℂ := ((a11 : ℂ) * z2 - (a12 : ℂ) * z1) / (D : ℂ)
  set vp := c1 • h1 + c2 • u2
  have hD_ne : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD.ne'
  have hh11 : inner ℂ h1 h1 = (a11 : ℂ) := inner_paretoH1_self hp hc
  have hu22 : inner ℂ u2 u2 = (a22 : ℂ) := inner_u2_self hp hαs hc hs
  have hh12 : inner ℂ h1 u2 = (a12 : ℂ) := inner_paretoH1_u2 hp hc hs
  have hu21 : inner ℂ u2 h1 = (a12 : ℂ) := by
    rw [← inner_conj_symm, hh12, Complex.conj_ofReal]
  have hv1 : inner ℂ h1 vp = z1 := by
    simp only [vp, inner_add_right, inner_smul_right, hh11, hh12, c1, c2]
    field_simp [hD_ne]
    simp only [D]
    push_cast
    ring
  have hv2 : inner ℂ u2 vp = z2 := by
    simp only [vp, inner_add_right, inner_smul_right, hu21, hu22, c1, c2]
    field_simp [hD_ne]
    simp only [D]
    push_cast
    ring
  have horth : inner ℂ vp (w - vp) = 0 := by
    simp only [vp, inner_add_left, inner_smul_left, inner_sub_right, hv1, hv2]
    change starRingEnd ℂ c1 * z1 + starRingEnd ℂ c2 * z2 -
      (starRingEnd ℂ c1 * z1 + starRingEnd ℂ c2 * z2) = 0
    ring
  have hnorm_vp_le : ‖vp‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    have hsplit : w = vp + (w - vp) := by abel
    have hpyth : ‖w‖ ^ 2 = ‖vp‖ ^ 2 + ‖w - vp‖ ^ 2 := by
      conv_lhs => rw [hsplit]
      simpa [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero vp (w - vp) horth
    nlinarith [sq_nonneg ‖w - vp‖]
  have hvp_sq : (‖vp‖ ^ 2 : ℂ) = star c1 * z1 + star c2 * z2 := by
    have hvp_inner : inner ℂ vp vp = (‖vp‖ ^ 2 : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; simp
    rw [← hvp_inner]
    have h2 : inner ℂ (c1 • h1 + c2 • u2) vp = star c1 * z1 + star c2 * z2 := by
      rw [inner_add_left, inner_smul_left, inner_smul_left, hv1, hv2]
      simp
    exact h2
  have hvp_re : D * ‖vp‖ ^ 2 =
      a22 * ‖z1‖ ^ 2 + a11 * ‖z2‖ ^ 2 - 2 * a12 * (star z1 * z2).re := by
    have hmul : ((D * ‖vp‖ ^ 2 : ℝ) : ℂ) =
        (a22 : ℂ) * (star z1 * z1) + (a11 : ℂ) * (star z2 * z2) -
          (a12 : ℂ) * (star z1 * z2 + star z2 * z1) := by
      push_cast
      rw [hvp_sq]
      simp only [c1, c2, map_div₀, map_sub, map_mul, Complex.star_def, Complex.conj_ofReal]
      field_simp [hD_ne]
      ring
    have hre := congrArg Complex.re hmul
    simp only [Complex.ofReal_re, Complex.add_re, Complex.sub_re,
      Complex.re_ofReal_mul] at hre
    have hz1 : (star z1 * z1).re = ‖z1‖ ^ 2 := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hz2 : (star z2 * z2).re = ‖z2‖ ^ 2 := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hcross : (star z2 * z1).re = (star z1 * z2).re := by
      have hconj : star (star z1 * z2) = star z2 * z1 := by simp [mul_comm]
      rw [← hconj, Complex.star_def, Complex.conj_re]
    rw [hz1, hz2, hcross] at hre
    linarith
  have hre_le : (star z1 * z2).re ≤ ‖z1‖ * ‖z2‖ := by
    calc
      (star z1 * z2).re ≤ ‖star z1 * z2‖ := Complex.re_le_norm _
      _ = ‖z1‖ * ‖z2‖ := by rw [norm_mul, norm_star]
  have hz2_eq : ‖z2‖ = ‖inner ℂ (paretoH2 N L p αs hs) w‖ := norm_inner_u2 N L p αs hc hs w
  have ha12_nn : 0 ≤ a12 := norm_nonneg _
  rw [← hz2_eq]
  nlinarith [mul_le_mul_of_nonneg_left hnorm_vp_le hD.le]

lemma pareto_commRate_le_ccInstCommRate {M : ℕ} {p : ℝ} (hp : 0 < p)
    {hc w : EuclideanSpace ℂ (Fin M)} (hw : ‖w‖ = 1) :
    commRate p hc w ≤ ccInstCommRate p hc := by
  rw [commRate_def, ccInstCommRate_def]
  apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
  have hcs : ‖inner ℂ w hc‖ ≤ ‖hc‖ := by
    calc ‖inner ℂ w hc‖ ≤ ‖w‖ * ‖hc‖ := norm_inner_le_norm w hc
      _ = ‖hc‖ := by rw [hw, one_mul]
  have hsq : ‖inner ℂ w hc‖ ^ 2 ≤ ‖hc‖ ^ 2 := by
    nlinarith [norm_nonneg (inner ℂ w hc), norm_nonneg hc]
  nlinarith

lemma pareto_sensingRate_le_scSensingRate {M : ℕ} {N L : ℕ} (hL : 1 ≤ L)
    {p αs : ℝ} (hp : 0 < p) (hαs : 0 < αs) {hs w : EuclideanSpace ℂ (Fin M)}
    (hs0 : hs ≠ 0) (hw : ‖w‖ = 1) :
    sensingRate N L p αs hs w ≤ scSensingRate N L p αs hs := by
  rw [scSensingRate_def, sensingRate_def, sensingRate_def]
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hL_pos.le)
  apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
  have hinner_sc : ‖inner ℂ (scBeamformer hs) hs‖ = ‖hs‖ := by
    rw [scBeamformer_def, inner_real_smul_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), inner_self_eq_norm_sq_to_K]
    simp only [Complex.coe_algebraMap, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg hs)]
    have hhs_pos : 0 < ‖hs‖ := norm_pos_iff.mpr hs0
    field_simp [hhs_pos.ne']
  rw [hinner_sc]
  have hcs : ‖inner ℂ w hs‖ ≤ ‖hs‖ := by
    calc ‖inner ℂ w hs‖ ≤ ‖w‖ * ‖hs‖ := norm_inner_le_norm w hs
      _ = ‖hs‖ := by rw [hw, one_mul]
  have hsq : ‖inner ℂ w hs‖ ^ 2 ≤ ‖hs‖ ^ 2 := by
    nlinarith [norm_nonneg (inner ℂ w hs), norm_nonneg hs]
  have hc_nn : 0 ≤ p * (N : ℝ) * (L : ℝ) * αs := by positivity
  nlinarith

lemma pareto_commRate_ccBeamformer {M : ℕ} {p : ℝ} {hc : EuclideanSpace ℂ (Fin M)}
    (hc0 : hc ≠ 0) :
    commRate p hc (ccBeamformer hc) = ccInstCommRate p hc := by
  rw [commRate_def, ccInstCommRate_def, ccBeamformer_def, inner_real_smul_left, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (by positivity), inner_self_eq_norm_sq_to_K]
  simp only [Complex.coe_algebraMap, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg hc)]
  have hpos : 0 < ‖hc‖ := norm_pos_iff.mpr hc0
  have h1 : ‖hc‖⁻¹ * ‖hc‖ ^ 2 = ‖hc‖ := by field_simp [hpos.ne']
  rw [h1]

lemma norm_ccBeamformer {M : ℕ} {hc : EuclideanSpace ℂ (Fin M)} (hc0 : hc ≠ 0) :
    ‖ccBeamformer hc‖ = 1 := by
  rw [ccBeamformer_def, norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc0)]

lemma norm_scBeamformer {M : ℕ} {hs : EuclideanSpace ℂ (Fin M)} (hs0 : hs ≠ 0) :
    ‖scBeamformer hs‖ = 1 := by
  rw [scBeamformer_def, norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hs0)]

lemma scSensingRate_eq_logb {M : ℕ} {N L : ℕ} {p αs : ℝ}
    {hs : EuclideanSpace ℂ (Fin M)} (hs0 : hs ≠ 0) :
    scSensingRate N L p αs hs =
      ((L : ℝ)⁻¹) * Real.logb 2 (1 + paretoAlpha22 N L p αs hs) := by
  rw [scSensingRate_def, sensingRate_def, paretoAlpha22_def, scBeamformer_def,
    inner_real_smul_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    inner_self_eq_norm_sq_to_K]
  simp only [Complex.coe_algebraMap, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg hs)]
  have hpos : 0 < ‖hs‖ := norm_pos_iff.mpr hs0
  have h1 : ‖hs‖⁻¹ * ‖hs‖ ^ 2 = ‖hs‖ := by field_simp [hpos.ne']
  rw [h1]

private lemma ccInstSensingRate_eq_logb {M : ℕ} {N L : ℕ} {p αs : ℝ}
    (hp : 0 < p) (hαs : 0 < αs) {hs hc : EuclideanSpace ℂ (Fin M)} (hc0 : hc ≠ 0) :
    ccInstSensingRate N L p αs hs hc =
      ((L : ℝ)⁻¹) * Real.logb 2 (1 + ‖paretoAlpha12 N L p αs hc hs‖ ^ 2 / paretoAlpha11 p hc) := by
  rw [ccInstSensingRate_def, sensingRate_def, ccBeamformer_def, paretoAlpha12_def,
    paretoAlpha11_def, inner_real_smul_left, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), ← Complex.ofReal_mul, norm_mul, Complex.norm_real]
  have hnn : 0 ≤ (N : ℝ) * (L : ℝ) * αs := by positivity
  rw [Real.norm_of_nonneg (mul_nonneg hp.le (Real.sqrt_nonneg _)), mul_pow, mul_pow, mul_pow,
    Real.sq_sqrt hnn]
  have hhc : ‖hc‖ ≠ 0 := norm_ne_zero_iff.mpr hc0
  congr 2
  field_simp [hp.ne', hhc]

private lemma scInstCommRate_eq_logb {M : ℕ} {N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L)
    {p αs : ℝ} (hp : 0 < p) (hαs : 0 < αs) {hs hc : EuclideanSpace ℂ (Fin M)} (hs0 : hs ≠ 0) :
    scInstCommRate p hs hc =
      Real.logb 2 (1 + ‖paretoAlpha12 N L p αs hc hs‖ ^ 2 / paretoAlpha22 N L p αs hs) := by
  rw [scInstCommRate_def, commRate_def, scBeamformer_def, paretoAlpha12_def, paretoAlpha22_def,
    inner_real_smul_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    ← Complex.ofReal_mul, norm_mul, Complex.norm_real]
  have hNL_pos : 0 < (N : ℝ) * (L : ℝ) * αs := by positivity
  rw [Real.norm_of_nonneg (mul_nonneg hp.le (Real.sqrt_nonneg _)), mul_pow, mul_pow, mul_pow,
    Real.sq_sqrt hNL_pos.le, norm_inner_symm hc hs]
  have hhs : ‖hs‖ ≠ 0 := norm_ne_zero_iff.mpr hs0
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have hL0 : (L : ℝ) ≠ 0 := by positivity
  congr 1
  field_simp [hp.ne', hαs.ne', hN0, hL0, hhs]

lemma le_commRate_iff_exp_sub_one_le {M : ℕ} {p α R : ℝ} (hp : 0 < p)
    (hc w : EuclideanSpace ℂ (Fin M)) :
    (1 - α) * R ≤ commRate p hc w ↔
      Real.exp (paretoBeta1 α * R) - 1 ≤ ‖inner ℂ (paretoH1 p hc) w‖ ^ 2 := by
  rw [commRate_def, paretoBeta1_def, norm_inner_paretoH1_sq hp hc w, Real.logb]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : 0 < 1 + p * ‖inner ℂ w hc‖ ^ 2 := by positivity
  rw [le_div_iff₀ hlog2, ← Real.exp_le_exp, Real.exp_log hpos]
  have hmul : (1 - α) * R * Real.log 2 = (1 - α) * Real.log 2 * R := by ring
  rw [hmul]
  constructor <;> intro h <;> linarith

lemma le_sensingRate_iff_exp_sub_one_le {M : ℕ} {N L : ℕ} (hL : 1 ≤ L)
    {p αs α R : ℝ} (hp : 0 < p) (hαs : 0 < αs) (hs w : EuclideanSpace ℂ (Fin M)) :
    α * R ≤ sensingRate N L p αs hs w ↔
      Real.exp (paretoBeta2 L α * R) - 1 ≤ ‖inner ℂ (paretoH2 N L p αs hs) w‖ ^ 2 := by
  rw [sensingRate_def, paretoBeta2_def, norm_inner_paretoH2_sq hp hαs hs w, Real.logb]
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : 0 < 1 + p * (N : ℝ) * (L : ℝ) * αs * ‖inner ℂ w hs‖ ^ 2 := by positivity
  rw [← div_eq_inv_mul, le_div_iff₀ hL_pos, le_div_iff₀ hlog2, ← Real.exp_le_exp, Real.exp_log hpos]
  have hmul : α * R * (L : ℝ) * Real.log 2 = (L : ℝ) * α * Real.log 2 * R := by ring
  rw [hmul]
  constructor <;> intro h <;> linarith

/-! ### Interior Equation Analysis (Theorem 7) -/

lemma paretoBeta1_pos {α : ℝ} (hα1 : α < 1) : 0 < paretoBeta1 α := by
  rw [paretoBeta1_def]
  exact mul_pos (sub_pos.mpr hα1) (Real.log_pos (by norm_num))

lemma paretoBeta2_pos {L : ℕ} (hL : 1 ≤ L) {α : ℝ} (hα0 : 0 < α) :
    0 < paretoBeta2 L α := by
  rw [paretoBeta2_def]
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  exact mul_pos (mul_pos hL_pos hα0) (Real.log_pos (by norm_num))

private lemma exp_beta_sub_one_pos {β R : ℝ} (hβ : 0 < β) (hR : 0 < R) :
    0 < Real.exp (β * R) - 1 := by
  linarith [Real.one_lt_exp_iff.mpr (mul_pos hβ hR)]

lemma paretoEqLHS_eq_quad {M : ℕ} {N L : ℕ} (hL : 1 ≤ L)
    {p αs α R : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hR : 0 < R)
    (hc hs : EuclideanSpace ℂ (Fin M)) :
    paretoEqLHS N L p αs α hc hs R =
      paretoAlpha22 N L p αs hs * (Real.exp (paretoBeta1 α * R) - 1) +
        paretoAlpha11 p hc * (Real.exp (paretoBeta2 L α * R) - 1) -
        2 * ‖paretoAlpha12 N L p αs hc hs‖ *
          Real.sqrt ((Real.exp (paretoBeta1 α * R) - 1) *
            (Real.exp (paretoBeta2 L α * R) - 1)) := by
  set t1 := Real.exp (paretoBeta1 α * R) - 1
  set t2 := Real.exp (paretoBeta2 L α * R) - 1
  have ht1 : 0 < t1 := exp_beta_sub_one_pos (paretoBeta1_pos hα1) hR
  have ht2 : 0 < t2 := exp_beta_sub_one_pos (paretoBeta2_pos hL hα0) hR
  rw [paretoEqLHS_def, paretoRho1_def, paretoRho2_def, paretoDelta_def]
  have h1 : Real.sqrt (t2 / t1) * t1 = Real.sqrt (t1 * t2) := by
    rw [Real.sqrt_div ht2.le, Real.sqrt_mul ht1.le]
    field_simp [(Real.sqrt_pos.mpr ht1).ne']
    rw [Real.sq_sqrt ht1.le]
  have h2 : (Real.sqrt (t2 / t1))⁻¹ * t2 = Real.sqrt (t1 * t2) := by
    rw [Real.sqrt_div ht2.le, inv_div, Real.sqrt_mul ht1.le]
    field_simp [(Real.sqrt_pos.mpr ht2).ne']
    rw [Real.sq_sqrt ht2.le]
  change (paretoAlpha11 p hc - (Real.sqrt (t2 / t1))⁻¹ * ‖paretoAlpha12 N L p αs hc hs‖) * t2 +
      (paretoAlpha22 N L p αs hs - Real.sqrt (t2 / t1) * ‖paretoAlpha12 N L p αs hc hs‖) * t1 =
    paretoAlpha22 N L p αs hs * t1 + paretoAlpha11 p hc * t2 -
      2 * ‖paretoAlpha12 N L p αs hc hs‖ * Real.sqrt (t1 * t2)
  have h1' : Real.sqrt (t2 / t1) * ‖paretoAlpha12 N L p αs hc hs‖ * t1 =
      ‖paretoAlpha12 N L p αs hc hs‖ * Real.sqrt (t1 * t2) := by rw [← h1]; ring
  have h2' : (Real.sqrt (t2 / t1))⁻¹ * ‖paretoAlpha12 N L p αs hc hs‖ * t2 =
      ‖paretoAlpha12 N L p αs hc hs‖ * Real.sqrt (t1 * t2) := by rw [← h2]; ring
  linarith [h1', h2']

private lemma hasDerivAt_paretoEqLHS {M : ℕ} {N L : ℕ} (hL : 1 ≤ L)
    {p αs α R : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hR : 0 < R)
    (hc hs : EuclideanSpace ℂ (Fin M)) :
    HasDerivAt (paretoEqLHS N L p αs α hc hs) (paretoChi N L p αs α R hc hs) R := by
  set β1 := paretoBeta1 α
  set β2 := paretoBeta2 L α
  set a11 := paretoAlpha11 p hc
  set a22 := paretoAlpha22 N L p αs hs
  set a12 := ‖paretoAlpha12 N L p αs hc hs‖
  set f : ℝ → ℝ := fun r ↦
    a22 * (Real.exp (β1 * r) - 1) + a11 * (Real.exp (β2 * r) - 1) -
      2 * a12 * Real.sqrt ((Real.exp (β1 * r) - 1) * (Real.exp (β2 * r) - 1))
  have ht1 : 0 < Real.exp (β1 * R) - 1 := exp_beta_sub_one_pos (paretoBeta1_pos hα1) hR
  have ht2 : 0 < Real.exp (β2 * R) - 1 := exp_beta_sub_one_pos (paretoBeta2_pos hL hα0) hR
  have hprod : 0 < (Real.exp (β1 * R) - 1) * (Real.exp (β2 * R) - 1) := mul_pos ht1 ht2
  have hd1 : HasDerivAt (fun r ↦ Real.exp (β1 * r) - 1) (β1 * Real.exp (β1 * R)) R := by
    simpa [mul_comm] using ((hasDerivAt_id R).const_mul β1).exp.sub_const 1
  have hd2 : HasDerivAt (fun r ↦ Real.exp (β2 * r) - 1) (β2 * Real.exp (β2 * R)) R := by
    simpa [mul_comm] using ((hasDerivAt_id R).const_mul β2).exp.sub_const 1
  have hdprod : HasDerivAt (fun r ↦ (Real.exp (β1 * r) - 1) * (Real.exp (β2 * r) - 1))
      ((β1 * Real.exp (β1 * R)) * (Real.exp (β2 * R) - 1) +
        (Real.exp (β1 * R) - 1) * (β2 * Real.exp (β2 * R))) R := hd1.mul hd2
  have hdsqrt : HasDerivAt
      (fun r ↦ Real.sqrt ((Real.exp (β1 * r) - 1) * (Real.exp (β2 * r) - 1)))
      (((β1 * Real.exp (β1 * R)) * (Real.exp (β2 * R) - 1) +
          (Real.exp (β1 * R) - 1) * (β2 * Real.exp (β2 * R))) /
        (2 * Real.sqrt ((Real.exp (β1 * R) - 1) * (Real.exp (β2 * R) - 1)))) R := by
    have hcomp : HasDerivAt
        (fun r ↦ Real.sqrt ((Real.exp (β1 * r) - 1) * (Real.exp (β2 * r) - 1)))
        (1 / (2 * Real.sqrt ((Real.exp (β1 * R) - 1) * (Real.exp (β2 * R) - 1))) *
          ((β1 * Real.exp (β1 * R)) * (Real.exp (β2 * R) - 1) +
            (Real.exp (β1 * R) - 1) * (β2 * Real.exp (β2 * R)))) R :=
      (Real.hasDerivAt_sqrt hprod.ne').comp R hdprod
    exact hcomp.congr_deriv (by ring)
  have hdf : HasDerivAt f
      (a22 * (β1 * Real.exp (β1 * R)) + a11 * (β2 * Real.exp (β2 * R)) -
        2 * a12 * (((β1 * Real.exp (β1 * R)) * (Real.exp (β2 * R) - 1) +
            (Real.exp (β1 * R) - 1) * (β2 * Real.exp (β2 * R))) /
          (2 * Real.sqrt ((Real.exp (β1 * R) - 1) * (Real.exp (β2 * R) - 1))))) R :=
    ((hd1.const_mul a22).add (hd2.const_mul a11)).sub (hdsqrt.const_mul (2 * a12))
  have hval : a22 * (β1 * Real.exp (β1 * R)) + a11 * (β2 * Real.exp (β2 * R)) -
      2 * a12 * (((β1 * Real.exp (β1 * R)) * (Real.exp (β2 * R) - 1) +
          (Real.exp (β1 * R) - 1) * (β2 * Real.exp (β2 * R))) /
        (2 * Real.sqrt ((Real.exp (β1 * R) - 1) * (Real.exp (β2 * R) - 1)))) =
      paretoChi N L p αs α R hc hs := by
    rw [paretoChi_def, paretoRho1_def, paretoRho2_def, paretoDelta_def]
    set t1 := Real.exp (β1 * R) - 1
    set t2 := Real.exp (β2 * R) - 1
    have hs1 : 0 < Real.sqrt t1 := Real.sqrt_pos.mpr ht1
    have hs2 : 0 < Real.sqrt t2 := Real.sqrt_pos.mpr ht2
    rw [Real.sqrt_mul ht1.le, Real.sqrt_div ht2.le, inv_div]
    field_simp [hs1.ne', hs2.ne']
    have hsq1 : Real.sqrt t1 ^ 2 = t1 := Real.sq_sqrt ht1.le
    have hsq2 : Real.sqrt t2 ^ 2 = t2 := Real.sq_sqrt ht2.le
    rw [← hsq1, ← hsq2, Real.sqrt_sq hs1.le, Real.sqrt_sq hs2.le]
    dsimp only [a11, a22, a12, β1, β2]
    ring_nf
  rw [hval] at hdf
  refine hdf.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hR] with r hr
  exact paretoEqLHS_eq_quad hL hα0 hα1 hr hc hs

private lemma exp_beta_sub_one_div_strictMono_aux {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxy : x < y) :
    (1 - Real.exp (-y)) / y < (1 - Real.exp (-x)) / x := by
  set φ : ℝ → ℝ := fun t ↦ (1 - Real.exp (-t)) / t
  have hanti : StrictAntiOn φ (Set.Ioi 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
    · refine ContinuousOn.div (continuousOn_const.sub ?_) continuousOn_id
        (fun t ht ↦ ne_of_gt ht)
      exact (Real.continuous_exp.comp continuous_neg).continuousOn
    · intro t ht
      rw [interior_Ioi] at ht
      have hpos : 0 < t := ht
      have hd : HasDerivAt φ ((t * Real.exp (-t) - (1 - Real.exp (-t))) / t ^ 2) t := by
        have h1 : HasDerivAt (fun u ↦ 1 - Real.exp (-u)) (Real.exp (-t)) t := by
          simpa using ((hasDerivAt_id t).neg.exp).const_sub 1
        have hdiv := h1.div (hasDerivAt_id t) hpos.ne'
        have hval : (Real.exp (-t) * id t - (1 - Real.exp (-t)) * 1) / id t ^ 2 =
            (t * Real.exp (-t) - (1 - Real.exp (-t))) / t ^ 2 := by simp [id]; ring
        rw [hval] at hdiv
        exact hdiv
      rw [hd.deriv]
      apply div_neg_of_neg_of_pos _ (sq_pos_of_pos hpos)
      have hexp : t + 1 < Real.exp t := by linarith [Real.add_one_lt_exp hpos.ne']
      have hmul : (t + 1) * Real.exp (-t) < Real.exp t * Real.exp (-t) :=
        mul_lt_mul_of_pos_right hexp (Real.exp_pos (-t))
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
      linarith
  exact hanti hx hy hxy

private lemma exp_ratio_deriv_sign {b1 b2 t : ℝ} (hb1 : 0 < b1) (hb2 : 0 < b2)
    (ht : 0 < t) (hle : b1 ≤ b2) :
    (Real.exp (b2 * t) - 1) * (b1 * Real.exp (b1 * t)) ≤
      b2 * Real.exp (b2 * t) * (Real.exp (b1 * t) - 1) := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · linarith
  · have h1 := exp_beta_sub_one_div_strictMono_aux (mul_pos hb1 ht) (mul_pos hb2 ht)
      (mul_lt_mul_of_pos_right hlt ht)
    have h2 : (1 - Real.exp (-(b2 * t))) * (b1 * t) < (1 - Real.exp (-(b1 * t))) * (b2 * t) := by
      rwa [div_lt_div_iff₀ (mul_pos hb2 ht) (mul_pos hb1 ht)] at h1
    have h3 : (1 - Real.exp (-(b2 * t))) * b1 < (1 - Real.exp (-(b1 * t))) * b2 := by nlinarith
    have he : 0 < Real.exp (b1 * t) * Real.exp (b2 * t) := mul_pos (Real.exp_pos _) (Real.exp_pos _)
    have h4 : Real.exp (b1 * t) * Real.exp (-(b1 * t)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h5 : Real.exp (b2 * t) * Real.exp (-(b2 * t)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hmul := mul_lt_mul_of_pos_left h3 he
    have hlhs : Real.exp (b1 * t) * Real.exp (b2 * t) * ((1 - Real.exp (-(b2 * t))) * b1) =
        (Real.exp (b2 * t) - 1) * (b1 * Real.exp (b1 * t)) := by
      calc Real.exp (b1 * t) * Real.exp (b2 * t) * ((1 - Real.exp (-(b2 * t))) * b1)
          = (Real.exp (b2 * t) - Real.exp (b2 * t) * Real.exp (-(b2 * t))) *
              (b1 * Real.exp (b1 * t)) := by ring
        _ = (Real.exp (b2 * t) - 1) * (b1 * Real.exp (b1 * t)) := by rw [h5]
    have hrhs : Real.exp (b1 * t) * Real.exp (b2 * t) * ((1 - Real.exp (-(b1 * t))) * b2) =
        b2 * Real.exp (b2 * t) * (Real.exp (b1 * t) - 1) := by
      calc Real.exp (b1 * t) * Real.exp (b2 * t) * ((1 - Real.exp (-(b1 * t))) * b2)
          = b2 * Real.exp (b2 * t) *
              (Real.exp (b1 * t) - Real.exp (b1 * t) * Real.exp (-(b1 * t))) := by ring
        _ = b2 * Real.exp (b2 * t) * (Real.exp (b1 * t) - 1) := by rw [h4]
    linarith

private lemma paretoDelta_mono_or_anti {L : ℕ} (hL : 1 ≤ L) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    MonotoneOn (paretoDelta L α) (Set.Ioi 0) ∨ AntitoneOn (paretoDelta L α) (Set.Ioi 0) := by
  set β1 := paretoBeta1 α
  set β2 := paretoBeta2 L α
  have hβ1 : 0 < β1 := paretoBeta1_pos hα1
  have hβ2 : 0 < β2 := paretoBeta2_pos hL hα0
  have hderiv : ∀ r > 0, HasDerivAt
      (fun t ↦ (Real.exp (β2 * t) - 1) / (Real.exp (β1 * t) - 1))
      ((β2 * Real.exp (β2 * r) * (Real.exp (β1 * r) - 1) -
        (Real.exp (β2 * r) - 1) * (β1 * Real.exp (β1 * r))) /
        (Real.exp (β1 * r) - 1) ^ 2) r := by
    intro r hr
    have h1 : HasDerivAt (fun t ↦ Real.exp (β1 * t) - 1) (β1 * Real.exp (β1 * r)) r := by
      simpa [mul_comm] using ((hasDerivAt_id r).const_mul β1).exp.sub_const 1
    have h2 : HasDerivAt (fun t ↦ Real.exp (β2 * t) - 1) (β2 * Real.exp (β2 * r)) r := by
      simpa [mul_comm] using ((hasDerivAt_id r).const_mul β2).exp.sub_const 1
    exact h2.div h1 (exp_beta_sub_one_pos hβ1 hr).ne'
  have hcont : ContinuousOn (fun t ↦ (Real.exp (β2 * t) - 1) / (Real.exp (β1 * t) - 1))
      (Set.Ioi 0) := by
    refine ContinuousOn.div ?_ ?_ (fun t ht ↦ (exp_beta_sub_one_pos hβ1 ht).ne')
    · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
        continuous_const).continuousOn
    · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
        continuous_const).continuousOn
  rcases le_total β1 β2 with hle | hle
  · left
    have hq : MonotoneOn (fun t ↦ (Real.exp (β2 * t) - 1) / (Real.exp (β1 * t) - 1))
        (Set.Ioi 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ioi 0) hcont
      · intro t ht
        rw [interior_Ioi] at ht
        exact (hderiv t ht).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ioi] at ht
        rw [(hderiv t ht).deriv]
        exact div_nonneg (sub_nonneg.mpr (exp_ratio_deriv_sign hβ1 hβ2 ht hle)) (sq_nonneg _)
    intro x hx y hy hxy
    rw [paretoDelta_def, paretoDelta_def]
    exact Real.sqrt_le_sqrt (hq hx hy hxy)
  · right
    have hq : AntitoneOn (fun t ↦ (Real.exp (β2 * t) - 1) / (Real.exp (β1 * t) - 1))
        (Set.Ioi 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ioi 0) hcont
      · intro t ht
        rw [interior_Ioi] at ht
        exact (hderiv t ht).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ioi] at ht
        rw [(hderiv t ht).deriv]
        have hs := exp_ratio_deriv_sign hβ2 hβ1 ht hle
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    intro x hx y hy hxy
    rw [paretoDelta_def, paretoDelta_def]
    exact Real.sqrt_le_sqrt (hq hx hy hxy)

private lemma convex_interior_region {M : ℕ} {N L : ℕ} (hL : 1 ≤ L)
    {p αs α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hc hs : EuclideanSpace ℂ (Fin M)) :
    Convex ℝ {R : ℝ | 0 < R ∧ 0 < paretoRho1 N L p αs α R hc hs ∧
      0 < paretoRho2 N L p αs α R hc hs} := by
  rw [convex_iff_ordConnected]
  refine ⟨fun x hx y hy z hz ↦ ?_⟩
  have hxz : x ≤ z := hz.1
  have hzy : z ≤ y := hz.2
  have hz0 : 0 < z := lt_of_lt_of_le hx.1 hxz
  have hδx : 0 < paretoDelta L α x := by
    rw [paretoDelta_def]
    exact Real.sqrt_pos.mpr (div_pos (exp_beta_sub_one_pos (paretoBeta2_pos hL hα0) hx.1)
      (exp_beta_sub_one_pos (paretoBeta1_pos hα1) hx.1))
  have hδy : 0 < paretoDelta L α y := by
    rw [paretoDelta_def]
    exact Real.sqrt_pos.mpr (div_pos (exp_beta_sub_one_pos (paretoBeta2_pos hL hα0) hy.1)
      (exp_beta_sub_one_pos (paretoBeta1_pos hα1) hy.1))
  have ha12 : 0 ≤ ‖paretoAlpha12 N L p αs hc hs‖ := norm_nonneg _
  rcases paretoDelta_mono_or_anti hL hα0 hα1 with hmono | hanti
  · refine ⟨hz0, ?_, ?_⟩
    · have := hy.2.1; have := hmono hz0 hy.1 hzy; rw [paretoRho1_def] at *; nlinarith
    · have := hx.2.2; have := inv_anti₀ hδx (hmono hx.1 hz0 hxz)
      rw [paretoRho2_def] at *; nlinarith
  · refine ⟨hz0, ?_, ?_⟩
    · have := hx.2.1; have := hanti hx.1 hz0 hxz; rw [paretoRho1_def] at *; nlinarith
    · have := hy.2.2; have := inv_anti₀ hδy (hanti hz0 hy.1 hzy)
      rw [paretoRho2_def] at *; nlinarith

/-- On the interior domain `{R > 0 | ϱ_1(R) > 0 ∧ ϱ_2(R) > 0}`, `paretoEqLHS` has strictly positive
derivative `paretoChi` and is strictly increasing. -/
theorem paretoEqLHS_strictMonoOn_interior {M : ℕ} {N L : ℕ} (hL : 1 ≤ L)
    {p αs α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hc hs : EuclideanSpace ℂ (Fin M)) :
    StrictMonoOn (paretoEqLHS N L p αs α hc hs)
      {R : ℝ | 0 < R ∧ 0 < paretoRho1 N L p αs α R hc hs ∧
        0 < paretoRho2 N L p αs α R hc hs} := by
  set S := {R : ℝ | 0 < R ∧ 0 < paretoRho1 N L p αs α R hc hs ∧
    0 < paretoRho2 N L p αs α R hc hs}
  apply strictMonoOn_of_deriv_pos (convex_interior_region hL hα0 hα1 hc hs)
    (fun r hr ↦ (hasDerivAt_paretoEqLHS hL hα0 hα1 hr.1 hc hs).continuousAt.continuousWithinAt)
  intro r hr
  have hrS : r ∈ S := interior_subset hr
  rw [(hasDerivAt_paretoEqLHS hL hα0 hα1 hrS.1 hc hs).deriv, paretoChi_def]
  have h1 : 0 < paretoRho1 N L p αs α r hc hs * paretoBeta1 α * Real.exp (paretoBeta1 α * r) :=
    mul_pos (mul_pos hrS.2.1 (paretoBeta1_pos hα1)) (Real.exp_pos _)
  have h2 : 0 < paretoRho2 N L p αs α r hc hs * paretoBeta2 L α * Real.exp (paretoBeta2 L α * r) :=
    mul_pos (mul_pos hrS.2.2 (paretoBeta2_pos hL hα0)) (Real.exp_pos _)
  linarith

/-- In the interior regime of Theorem 7, the Gram determinant `α_{11} α_{22} - |α_{12}|^2` is
strictly positive. -/
theorem paretoDet_pos_of_interior {M : ℕ} {N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L)
    {p αs α : ℝ} (hp : 0 < p) (hαs : 0 < αs) (hα0 : 0 < α) (hα1 : α < 1)
    {hc hs : EuclideanSpace ℂ (Fin M)} (hc0 : hc ≠ 0) (hs0 : hs ≠ 0)
    (hcc : ccInstSensingRate N L p αs hs hc <
      α * (Real.logb 2 (1 + paretoAlpha11 p hc) / (1 - α)))
    (hsc : scInstCommRate p hs hc <
      (1 - α) * (Real.logb 2 (1 + paretoAlpha22 N L p αs hs) / ((L : ℝ) * α))) :
    0 < paretoAlpha11 p hc * paretoAlpha22 N L p αs hs -
      ‖paretoAlpha12 N L p αs hc hs‖ ^ 2 := by
  by_contra hle
  push Not at hle
  have heq : ‖paretoAlpha12 N L p αs hc hs‖ ^ 2 =
      paretoAlpha11 p hc * paretoAlpha22 N L p αs hs :=
    le_antisymm (by linarith [paretoDet_nonneg (N := N) (L := L) hp hαs hc hs]) (by linarith)
  have ha11 : 0 < paretoAlpha11 p hc := by
    rw [paretoAlpha11_def]; exact mul_pos hp (sq_pos_of_pos (norm_pos_iff.mpr hc0))
  have ha22 : 0 < paretoAlpha22 N L p αs hs := by
    rw [paretoAlpha22_def]; have : 0 < ‖hs‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hs0); positivity
  rw [ccInstSensingRate_eq_logb hp hαs hc0, heq, mul_div_cancel_left₀ _ ha11.ne'] at hcc
  rw [scInstCommRate_eq_logb hN hL hp hαs hs0, heq, mul_div_cancel_right₀ _ ha22.ne'] at hsc
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  set A := Real.logb 2 (1 + paretoAlpha11 p hc)
  set B := Real.logb 2 (1 + paretoAlpha22 N L p αs hs)
  have h1 : B / ((L : ℝ) * α) < A / (1 - α) := by
    rw [div_lt_iff₀ (mul_pos hL_pos hα0)]
    have := mul_lt_mul_of_pos_right hcc hL_pos
    have hl : ((L : ℝ)⁻¹) * B * (L : ℝ) = B := by field_simp [hL_pos.ne']
    linarith
  have h2 : A / (1 - α) < B / ((L : ℝ) * α) := by rwa [div_lt_iff₀ h1α, mul_comm]
  linarith

private lemma continuousAt_paretoDelta {L : ℕ} {α r : ℝ} (hα1 : α < 1) (hr : 0 < r) :
    ContinuousAt (paretoDelta L α) r := by
  have heq : paretoDelta L α = fun t ↦ Real.sqrt
      ((Real.exp (paretoBeta2 L α * t) - 1) / (Real.exp (paretoBeta1 α * t) - 1)) := by
    ext t; exact paretoDelta_def L α t
  rw [heq]
  have h1 : ContinuousAt (fun t ↦ Real.exp (paretoBeta1 α * t) - 1) r :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
      continuous_const).continuousAt
  have h2 : ContinuousAt (fun t ↦ Real.exp (paretoBeta2 L α * t) - 1) r :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
      continuous_const).continuousAt
  exact (Real.continuous_sqrt.continuousAt).comp
    (h2.div h1 (exp_beta_sub_one_pos (paretoBeta1_pos hα1) hr).ne')

private lemma continuousAt_paretoRho1 {M : ℕ} {N L : ℕ} {p αs α r : ℝ}
    (hα1 : α < 1) (hr : 0 < r) (hc hs : EuclideanSpace ℂ (Fin M)) :
    ContinuousAt (fun t ↦ paretoRho1 N L p αs α t hc hs) r := by
  have heq : (fun t ↦ paretoRho1 N L p αs α t hc hs) =
      fun t ↦ paretoAlpha22 N L p αs hs - paretoDelta L α t * ‖paretoAlpha12 N L p αs hc hs‖ := by
    ext t; exact paretoRho1_def N L p αs α t hc hs
  rw [heq]
  exact continuousAt_const.sub ((continuousAt_paretoDelta hα1 hr).mul continuousAt_const)

private lemma continuousAt_paretoRho2 {M : ℕ} {N L : ℕ} (hL : 1 ≤ L) {p αs α r : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hr : 0 < r) (hc hs : EuclideanSpace ℂ (Fin M)) :
    ContinuousAt (fun t ↦ paretoRho2 N L p αs α t hc hs) r := by
  have heq : (fun t ↦ paretoRho2 N L p αs α t hc hs) =
      fun t ↦ paretoAlpha11 p hc - (paretoDelta L α t)⁻¹ * ‖paretoAlpha12 N L p αs hc hs‖ := by
    ext t; exact paretoRho2_def N L p αs α t hc hs
  rw [heq]
  have hδ : paretoDelta L α r ≠ 0 := by
    rw [paretoDelta_def]
    exact (Real.sqrt_pos.mpr (div_pos (exp_beta_sub_one_pos (paretoBeta2_pos hL hα0) hr)
      (exp_beta_sub_one_pos (paretoBeta1_pos hα1) hr))).ne'
  exact continuousAt_const.sub
    (((continuousAt_paretoDelta hα1 hr).inv₀ hδ).mul continuousAt_const)

private lemma exp_beta1_R1max {M : ℕ} {p α : ℝ} (hp : 0 < p) (hα1 : α < 1)
    {hc : EuclideanSpace ℂ (Fin M)} :
    Real.exp (paretoBeta1 α * (Real.logb 2 (1 + paretoAlpha11 p hc) / (1 - α))) - 1 =
      paretoAlpha11 p hc := by
  rw [paretoBeta1_def, Real.logb]
  have h1α : 1 - α ≠ 0 := (sub_pos.mpr hα1).ne'
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hpos : 0 < 1 + paretoAlpha11 p hc := by rw [paretoAlpha11_def]; positivity
  have heq : (1 - α) * Real.log 2 * (Real.log (1 + paretoAlpha11 p hc) / Real.log 2 / (1 - α)) =
      Real.log (1 + paretoAlpha11 p hc) := by field_simp [h1α, hlog2]
  rw [heq, Real.exp_log hpos]; ring

private lemma exp_beta2_R2max {M : ℕ} {N L : ℕ} (hL : 1 ≤ L) {p αs α : ℝ}
    (hp : 0 < p) (hαs : 0 < αs) (hα0 : 0 < α) {hs : EuclideanSpace ℂ (Fin M)} :
    Real.exp (paretoBeta2 L α *
        (Real.logb 2 (1 + paretoAlpha22 N L p αs hs) / ((L : ℝ) * α))) - 1 =
      paretoAlpha22 N L p αs hs := by
  rw [paretoBeta2_def, Real.logb]
  have hL0 : (L : ℝ) ≠ 0 := by positivity
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hpos : 0 < 1 + paretoAlpha22 N L p αs hs := by rw [paretoAlpha22_def]; positivity
  have heq : (L : ℝ) * α * Real.log 2 *
      (Real.log (1 + paretoAlpha22 N L p αs hs) / Real.log 2 / ((L : ℝ) * α)) =
      Real.log (1 + paretoAlpha22 N L p αs hs) := by field_simp [hL0, hα0.ne', hlog2]
  rw [heq, Real.exp_log hpos]; ring

private lemma interior_at_Rmin {M : ℕ} {N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L)
    {p αs α : ℝ} (hp : 0 < p) (hαs : 0 < αs) (hα0 : 0 < α) (hα1 : α < 1)
    {hc hs : EuclideanSpace ℂ (Fin M)} (hc0 : hc ≠ 0) (hs0 : hs ≠ 0)
    (hcc : ccInstSensingRate N L p αs hs hc <
      α * (Real.logb 2 (1 + paretoAlpha11 p hc) / (1 - α)))
    (hsc : scInstCommRate p hs hc <
      (1 - α) * (Real.logb 2 (1 + paretoAlpha22 N L p αs hs) / ((L : ℝ) * α))) :
    let Rmin := min (Real.logb 2 (1 + paretoAlpha11 p hc) / (1 - α))
      (Real.logb 2 (1 + paretoAlpha22 N L p αs hs) / ((L : ℝ) * α))
    0 < Rmin ∧ 0 < paretoRho1 N L p αs α Rmin hc hs ∧
      0 < paretoRho2 N L p αs α Rmin hc hs ∧
      paretoAlpha11 p hc * paretoAlpha22 N L p αs hs - ‖paretoAlpha12 N L p αs hc hs‖ ^ 2 <
        paretoEqLHS N L p αs α hc hs Rmin := by
  intro Rmin
  have hD : 0 < paretoAlpha11 p hc * paretoAlpha22 N L p αs hs -
      ‖paretoAlpha12 N L p αs hc hs‖ ^ 2 :=
    paretoDet_pos_of_interior hN hL hp hαs hα0 hα1 hc0 hs0 hcc hsc
  have ha11 : 0 < paretoAlpha11 p hc := by
    rw [paretoAlpha11_def]; exact mul_pos hp (sq_pos_of_pos (norm_pos_iff.mpr hc0))
  have ha22 : 0 < paretoAlpha22 N L p αs hs := by
    rw [paretoAlpha22_def]; have : 0 < ‖hs‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hs0); positivity
  have hβ1 : 0 < paretoBeta1 α := paretoBeta1_pos hα1
  have hβ2 : 0 < paretoBeta2 L α := paretoBeta2_pos hL hα0
  set R1 := Real.logb 2 (1 + paretoAlpha11 p hc) / (1 - α)
  set R2 := Real.logb 2 (1 + paretoAlpha22 N L p αs hs) / ((L : ℝ) * α)
  have hR1 : 0 < R1 :=
    div_pos (Real.logb_pos (by norm_num) (by linarith)) (sub_pos.mpr hα1)
  have hR2 : 0 < R2 :=
    div_pos (Real.logb_pos (by norm_num) (by linarith)) (mul_pos (by positivity) hα0)
  have hRmin : 0 < Rmin := lt_min hR1 hR2
  have ht1_R1 : Real.exp (paretoBeta1 α * R1) - 1 = paretoAlpha11 p hc := exp_beta1_R1max hp hα1
  have ht2_R2 : Real.exp (paretoBeta2 L α * R2) - 1 = paretoAlpha22 N L p αs hs :=
    exp_beta2_R2max hL hp hαs hα0
  have ht1_pos : 0 < Real.exp (paretoBeta1 α * Rmin) - 1 := exp_beta_sub_one_pos hβ1 hRmin
  have ht2_pos : 0 < Real.exp (paretoBeta2 L α * Rmin) - 1 := exp_beta_sub_one_pos hβ2 hRmin
  have ht1_le : Real.exp (paretoBeta1 α * Rmin) - 1 ≤ paretoAlpha11 p hc := by
    rw [← ht1_R1]
    linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_left R1 R2) hβ1.le)]
  have ht2_le : Real.exp (paretoBeta2 L α * Rmin) - 1 ≤ paretoAlpha22 N L p αs hs := by
    rw [← ht2_R2]
    linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_right R1 R2) hβ2.le)]
  have hcc_sq : ‖paretoAlpha12 N L p αs hc hs‖ ^ 2 <
      paretoAlpha11 p hc * (Real.exp (paretoBeta2 L α * R1) - 1) := by
    rw [ccInstSensingRate_eq_logb hp hαs hc0, Real.logb] at hcc
    have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hpos : 0 < 1 + ‖paretoAlpha12 N L p αs hc hs‖ ^ 2 / paretoAlpha11 p hc := by positivity
    have h1 : Real.log (1 + ‖paretoAlpha12 N L p αs hc hs‖ ^ 2 / paretoAlpha11 p hc) <
        paretoBeta2 L α * R1 := by
      have hm := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hcc hL_pos) hlog2
      have hl : (L : ℝ) * ((L : ℝ)⁻¹ * (Real.log (1 + ‖paretoAlpha12 N L p αs hc hs‖ ^ 2 /
          paretoAlpha11 p hc) / Real.log 2)) * Real.log 2 =
          Real.log (1 + ‖paretoAlpha12 N L p αs hc hs‖ ^ 2 / paretoAlpha11 p hc) := by
        field_simp [hL_pos.ne', hlog2.ne']
      have hr : (L : ℝ) * (α * R1) * Real.log 2 = paretoBeta2 L α * R1 := by
        rw [paretoBeta2_def]; ring
      linarith
    have hex := Real.exp_lt_exp.mpr h1
    rw [Real.exp_log hpos] at hex
    have : ‖paretoAlpha12 N L p αs hc hs‖ ^ 2 / paretoAlpha11 p hc <
        Real.exp (paretoBeta2 L α * R1) - 1 := by linarith
    rwa [div_lt_iff₀ ha11, mul_comm] at this
  have hsc_sq : ‖paretoAlpha12 N L p αs hc hs‖ ^ 2 <
      (Real.exp (paretoBeta1 α * R2) - 1) * paretoAlpha22 N L p αs hs := by
    rw [scInstCommRate_eq_logb hN hL hp hαs hs0, Real.logb] at hsc
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hpos : 0 < 1 + ‖paretoAlpha12 N L p αs hc hs‖ ^ 2 / paretoAlpha22 N L p αs hs := by
      positivity
    have h1 : Real.log (1 + ‖paretoAlpha12 N L p αs hc hs‖ ^ 2 / paretoAlpha22 N L p αs hs) <
        paretoBeta1 α * R2 := by
      have hm := mul_lt_mul_of_pos_right hsc hlog2
      have hl : Real.log (1 + ‖paretoAlpha12 N L p αs hc hs‖ ^ 2 / paretoAlpha22 N L p αs hs) /
          Real.log 2 * Real.log 2 =
          Real.log (1 + ‖paretoAlpha12 N L p αs hc hs‖ ^ 2 / paretoAlpha22 N L p αs hs) := by
        field_simp [hlog2.ne']
      have hr : (1 - α) * R2 * Real.log 2 = paretoBeta1 α * R2 := by rw [paretoBeta1_def]; ring
      linarith
    have hex := Real.exp_lt_exp.mpr h1
    rw [Real.exp_log hpos] at hex
    have : ‖paretoAlpha12 N L p αs hc hs‖ ^ 2 / paretoAlpha22 N L p αs hs <
        Real.exp (paretoBeta1 α * R2) - 1 := by linarith
    rwa [div_lt_iff₀ ha22] at this
  have hboth : ‖paretoAlpha12 N L p αs hc hs‖ ^ 2 <
        paretoAlpha11 p hc * (Real.exp (paretoBeta2 L α * Rmin) - 1) ∧
      ‖paretoAlpha12 N L p αs hc hs‖ ^ 2 <
        (Real.exp (paretoBeta1 α * Rmin) - 1) * paretoAlpha22 N L p αs hs ∧
      (Real.exp (paretoBeta1 α * Rmin) - 1 = paretoAlpha11 p hc ∨
        Real.exp (paretoBeta2 L α * Rmin) - 1 = paretoAlpha22 N L p αs hs) := by
    rcases le_total R1 R2 with hle | hle
    · have hRm : Rmin = R1 := min_eq_left hle
      rw [hRm, ht1_R1]; exact ⟨hcc_sq, by linarith, Or.inl rfl⟩
    · have hRm : Rmin = R2 := min_eq_right hle
      rw [hRm, ht2_R2]; exact ⟨by linarith, hsc_sq, Or.inr rfl⟩
  have hρ1 : 0 < paretoRho1 N L p αs α Rmin hc hs := by
    rw [paretoRho1_def, paretoDelta_def, Real.sqrt_div ht2_pos.le, sub_pos, div_mul_eq_mul_div,
      div_lt_iff₀ (Real.sqrt_pos.mpr ht1_pos)]
    have hsq : (Real.sqrt (Real.exp (paretoBeta2 L α * Rmin) - 1) *
        ‖paretoAlpha12 N L p αs hc hs‖) ^ 2 <
        (paretoAlpha22 N L p αs hs * Real.sqrt (Real.exp (paretoBeta1 α * Rmin) - 1)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt ht2_pos.le, Real.sq_sqrt ht1_pos.le]
      nlinarith [sq_nonneg ‖paretoAlpha12 N L p αs hc hs‖, hboth.2.1]
    nlinarith [mul_nonneg (Real.sqrt_nonneg (Real.exp (paretoBeta2 L α * Rmin) - 1))
      (norm_nonneg (paretoAlpha12 N L p αs hc hs)),
      mul_nonneg ha22.le (Real.sqrt_nonneg (Real.exp (paretoBeta1 α * Rmin) - 1))]
  have hρ2 : 0 < paretoRho2 N L p αs α Rmin hc hs := by
    rw [paretoRho2_def, paretoDelta_def, Real.sqrt_div ht2_pos.le, inv_div, sub_pos,
      div_mul_eq_mul_div, div_lt_iff₀ (Real.sqrt_pos.mpr ht2_pos)]
    have hsq : (Real.sqrt (Real.exp (paretoBeta1 α * Rmin) - 1) *
        ‖paretoAlpha12 N L p αs hc hs‖) ^ 2 <
        (paretoAlpha11 p hc * Real.sqrt (Real.exp (paretoBeta2 L α * Rmin) - 1)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt ht1_pos.le, Real.sq_sqrt ht2_pos.le]
      nlinarith [sq_nonneg ‖paretoAlpha12 N L p αs hc hs‖, hboth.1]
    nlinarith [mul_nonneg (Real.sqrt_nonneg (Real.exp (paretoBeta1 α * Rmin) - 1))
      (norm_nonneg (paretoAlpha12 N L p αs hc hs)),
      mul_nonneg ha11.le (Real.sqrt_nonneg (Real.exp (paretoBeta2 L α * Rmin) - 1))]
  have hlhs : paretoAlpha11 p hc * paretoAlpha22 N L p αs hs - ‖paretoAlpha12 N L p αs hc hs‖ ^ 2 <
      paretoEqLHS N L p αs α hc hs Rmin := by
    rw [paretoEqLHS_eq_quad hL hα0 hα1 hRmin hc hs]
    rcases hboth.2.2 with heq | heq
    · rw [heq]
      have hsq := Real.sq_sqrt (mul_pos ha11 ht2_pos).le
      have hgt : ‖paretoAlpha12 N L p αs hc hs‖ <
          Real.sqrt (paretoAlpha11 p hc * (Real.exp (paretoBeta2 L α * Rmin) - 1)) := by
        rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hboth.1
      nlinarith [sq_pos_of_pos (sub_pos.mpr hgt)]
    · rw [heq]
      have hsq := Real.sq_sqrt (mul_pos ht1_pos ha22).le
      have hgt : ‖paretoAlpha12 N L p αs hc hs‖ <
          Real.sqrt ((Real.exp (paretoBeta1 α * Rmin) - 1) * paretoAlpha22 N L p αs hs) := by
        rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hboth.2.1
      nlinarith [sq_pos_of_pos (sub_pos.mpr hgt)]
  exact ⟨hRmin, hρ1, hρ2, hlhs⟩

private lemma paretoEqLHS_lt_det_of_rho_zero {M : ℕ} {N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L)
    {p αs α r : ℝ} (hp : 0 < p) (hαs : 0 < αs) (hα0 : 0 < α) (hα1 : α < 1)
    {hc hs : EuclideanSpace ℂ (Fin M)} (hc0 : hc ≠ 0) (hs0 : hs ≠ 0)
    (hr0 : 0 < r)
    (hD : 0 < paretoAlpha11 p hc * paretoAlpha22 N L p αs hs - ‖paretoAlpha12 N L p αs hc hs‖ ^ 2)
    (hr1 : r < Real.logb 2 (1 + paretoAlpha11 p hc) / (1 - α))
    (hr2 : r < Real.logb 2 (1 + paretoAlpha22 N L p αs hs) / ((L : ℝ) * α))
    (hzero : paretoRho1 N L p αs α r hc hs = 0 ∨ paretoRho2 N L p αs α r hc hs = 0) :
    paretoEqLHS N L p αs α hc hs r <
      paretoAlpha11 p hc * paretoAlpha22 N L p αs hs - ‖paretoAlpha12 N L p αs hc hs‖ ^ 2 := by
  have ha11 : 0 < paretoAlpha11 p hc := by
    rw [paretoAlpha11_def]; exact mul_pos hp (sq_pos_of_pos (norm_pos_iff.mpr hc0))
  have ha22 : 0 < paretoAlpha22 N L p αs hs := by
    rw [paretoAlpha22_def]; have : 0 < ‖hs‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hs0); positivity
  have hβ1 : 0 < paretoBeta1 α := paretoBeta1_pos hα1
  have hβ2 : 0 < paretoBeta2 L α := paretoBeta2_pos hL hα0
  have hδ_pos : 0 < paretoDelta L α r := by
    rw [paretoDelta_def]
    exact Real.sqrt_pos.mpr (div_pos (exp_beta_sub_one_pos hβ2 hr0) (exp_beta_sub_one_pos hβ1 hr0))
  rw [paretoEqLHS_def]
  rcases hzero with h1 | h2
  · rw [h1, zero_mul, add_zero]
    have h1' : paretoAlpha22 N L p αs hs = paretoDelta L α r * ‖paretoAlpha12 N L p αs hc hs‖ := by
      rw [paretoRho1_def] at h1; linarith
    have ha12_pos : 0 < ‖paretoAlpha12 N L p αs hc hs‖ := by
      by_contra hle; push Not at hle
      have h0 : ‖paretoAlpha12 N L p αs hc hs‖ = 0 := le_antisymm hle (norm_nonneg _)
      rw [h0, mul_zero] at h1'; linarith
    have hδ_eq : paretoDelta L α r =
        paretoAlpha22 N L p αs hs / ‖paretoAlpha12 N L p αs hc hs‖ := by
      rw [eq_div_iff ha12_pos.ne']; linarith
    have hρ2 : paretoRho2 N L p αs α r hc hs =
        (paretoAlpha11 p hc * paretoAlpha22 N L p αs hs - ‖paretoAlpha12 N L p αs hc hs‖ ^ 2) /
          paretoAlpha22 N L p αs hs := by
      rw [paretoRho2_def, hδ_eq, inv_div]; field_simp [ha22.ne']
    have ht2 : Real.exp (paretoBeta2 L α * r) - 1 < paretoAlpha22 N L p αs hs := by
      rw [← exp_beta2_R2max hL hp hαs hα0 (hs := hs)]
      linarith [Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hr2 hβ2)]
    rw [hρ2, div_mul_eq_mul_div, div_lt_iff₀ ha22]; nlinarith
  · rw [h2, zero_mul, zero_add]
    have h2' : paretoAlpha11 p hc = (paretoDelta L α r)⁻¹ * ‖paretoAlpha12 N L p αs hc hs‖ := by
      rw [paretoRho2_def] at h2; linarith
    have hδ_eq : paretoDelta L α r = ‖paretoAlpha12 N L p αs hc hs‖ / paretoAlpha11 p hc := by
      have : paretoAlpha11 p hc * paretoDelta L α r = ‖paretoAlpha12 N L p αs hc hs‖ := by
        rw [h2']; field_simp [hδ_pos.ne']
      rw [eq_div_iff ha11.ne']; linarith
    have hρ1 : paretoRho1 N L p αs α r hc hs =
        (paretoAlpha11 p hc * paretoAlpha22 N L p αs hs - ‖paretoAlpha12 N L p αs hc hs‖ ^ 2) /
          paretoAlpha11 p hc := by
      rw [paretoRho1_def, hδ_eq]; field_simp [ha11.ne']
    have ht1 : Real.exp (paretoBeta1 α * r) - 1 < paretoAlpha11 p hc := by
      rw [← exp_beta1_R1max hp hα1 (hc := hc)]
      linarith [Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hr1 hβ1)]
    rw [hρ1, div_mul_eq_mul_div, div_lt_iff₀ ha11]; nlinarith

lemma exists_interior_root {M : ℕ} {N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L)
    {p αs α : ℝ} (hp : 0 < p) (hαs : 0 < αs) (hα0 : 0 < α) (hα1 : α < 1)
    {hc hs : EuclideanSpace ℂ (Fin M)} (hc0 : hc ≠ 0) (hs0 : hs ≠ 0)
    (hcc : ccInstSensingRate N L p αs hs hc <
      α * (Real.logb 2 (1 + paretoAlpha11 p hc) / (1 - α)))
    (hsc : scInstCommRate p hs hc <
      (1 - α) * (Real.logb 2 (1 + paretoAlpha22 N L p αs hs) / ((L : ℝ) * α))) :
    ∃ R : ℝ, 0 < R ∧ 0 < paretoRho1 N L p αs α R hc hs ∧
      0 < paretoRho2 N L p αs α R hc hs ∧
      paretoEqLHS N L p αs α hc hs R =
        paretoAlpha11 p hc * paretoAlpha22 N L p αs hs -
          ‖paretoAlpha12 N L p αs hc hs‖ ^ 2 := by
  have hD : 0 < paretoAlpha11 p hc * paretoAlpha22 N L p αs hs -
      ‖paretoAlpha12 N L p αs hc hs‖ ^ 2 :=
    paretoDet_pos_of_interior hN hL hp hαs hα0 hα1 hc0 hs0 hcc hsc
  have hRm := interior_at_Rmin hN hL hp hαs hα0 hα1 hc0 hs0 hcc hsc
  set Rmin := min (Real.logb 2 (1 + paretoAlpha11 p hc) / (1 - α))
    (Real.logb 2 (1 + paretoAlpha22 N L p αs hs) / ((L : ℝ) * α))
  set D := paretoAlpha11 p hc * paretoAlpha22 N L p αs hs - ‖paretoAlpha12 N L p αs hc hs‖ ^ 2
  set f : ℝ → ℝ := fun r ↦
    paretoAlpha22 N L p αs hs * (Real.exp (paretoBeta1 α * r) - 1) +
      paretoAlpha11 p hc * (Real.exp (paretoBeta2 L α * r) - 1) -
      2 * ‖paretoAlpha12 N L p αs hc hs‖ *
        Real.sqrt ((Real.exp (paretoBeta1 α * r) - 1) * (Real.exp (paretoBeta2 L α * r) - 1))
  have hf_cont : Continuous f := by
    have h1 : Continuous (fun r ↦ Real.exp (paretoBeta1 α * r) - 1) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub continuous_const
    have h2 : Continuous (fun r ↦ Real.exp (paretoBeta2 L α * r) - 1) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub continuous_const
    exact ((continuous_const.mul h1).add (continuous_const.mul h2)).sub
      (continuous_const.mul (Real.continuous_sqrt.comp (h1.mul h2)))
  have hf_eq : ∀ r > 0, f r = paretoEqLHS N L p αs α hc hs r := fun r hr ↦
    (paretoEqLHS_eq_quad hL hα0 hα1 hr hc hs).symm
  set A : Set ℝ := {r ∈ Set.Icc 0 Rmin | f r ≤ D}
  have hA_ne : A.Nonempty := ⟨0, ⟨le_rfl, hRm.1.le⟩, by simp [f]; linarith⟩
  have hA_bdd : BddAbove A := ⟨Rmin, fun r hr ↦ hr.1.2⟩
  have hA_closed : IsClosed A := isClosed_Icc.inter (isClosed_le hf_cont continuous_const)
  set Rstar := sSup A
  have hRstar_mem : Rstar ∈ A := hA_closed.csSup_mem hA_ne hA_bdd
  have hRstar_lt : Rstar < Rmin := by
    rcases eq_or_lt_of_le hRstar_mem.1.2 with heq | hlt
    · have : f Rmin ≤ D := heq ▸ hRstar_mem.2
      rw [hf_eq Rmin hRm.1] at this; linarith [hRm.2.2.2]
    · exact hlt
  have hf_gt : ∀ r ∈ Set.Ioc Rstar Rmin, D < f r := fun r hr ↦ by
    by_contra hle; push Not at hle
    have hmem : r ∈ A := ⟨⟨le_trans hRstar_mem.1.1 hr.1.le, hr.2⟩, hle⟩
    linarith [le_csSup hA_bdd hmem, hr.1]
  have hf_Rstar : f Rstar = D := by
    apply le_antisymm hRstar_mem.2
    by_contra hlt; push Not at hlt
    have hev := hf_cont.continuousAt.eventually (eventually_lt_nhds hlt)
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨ε, hε, hball⟩ := hev
    set r := min (Rstar + ε / 2) Rmin
    have hr_Ioc : r ∈ Set.Ioc Rstar Rmin := ⟨lt_min (by linarith) hRstar_lt, min_le_right _ _⟩
    have hd : dist r Rstar < ε := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hr_Ioc.1)]
      linarith [min_le_left (Rstar + ε / 2) Rmin]
    linarith [hf_gt r hr_Ioc, hball hd]
  have hRstar_pos : 0 < Rstar := by
    rcases eq_or_lt_of_le hRstar_mem.1.1 with heq | hlt
    · have : f 0 = D := heq ▸ hf_Rstar; simp [f] at this; linarith
    · exact hlt
  have hno_zero : ∀ r0 ∈ Set.Icc Rstar Rmin, r0 < Rmin →
      paretoRho1 N L p αs α r0 hc hs = 0 ∨ paretoRho2 N L p αs α r0 hc hs = 0 → False := by
    intro r0 hr0_Icc hr0_lt hz
    have hr0_pos : 0 < r0 := lt_of_lt_of_le hRstar_pos hr0_Icc.1
    have hlt := paretoEqLHS_lt_det_of_rho_zero hN hL hp hαs hα0 hα1 hc0 hs0 hr0_pos hD
      (lt_of_lt_of_le hr0_lt (min_le_left _ _)) (lt_of_lt_of_le hr0_lt (min_le_right _ _)) hz
    rw [← hf_eq r0 hr0_pos] at hlt
    rcases eq_or_lt_of_le hr0_Icc.1 with rfl | hgt
    · linarith
    · linarith [hf_gt r0 ⟨hgt, hr0_Icc.2⟩]
  have hρ1 : 0 < paretoRho1 N L p αs α Rstar hc hs := by
    by_contra hle; push Not at hle
    have hcont : ContinuousOn (fun r ↦ paretoRho1 N L p αs α r hc hs) (Set.Icc Rstar Rmin) :=
      fun r hr ↦
        (continuousAt_paretoRho1 hα1 (lt_of_lt_of_le hRstar_pos hr.1) hc hs).continuousWithinAt
    obtain ⟨r0, hr0_Icc, hr0_eq⟩ := intermediate_value_Icc hRstar_lt.le hcont ⟨hle, hRm.2.1.le⟩
    exact hno_zero r0 hr0_Icc (lt_of_le_of_ne hr0_Icc.2 (fun h ↦ by linarith [h ▸ hr0_eq, hRm.2.1]))
      (Or.inl hr0_eq)
  have hρ2 : 0 < paretoRho2 N L p αs α Rstar hc hs := by
    by_contra hle; push Not at hle
    have hcont : ContinuousOn (fun r ↦ paretoRho2 N L p αs α r hc hs) (Set.Icc Rstar Rmin) :=
      fun r hr ↦
        (continuousAt_paretoRho2 hL hα0 hα1
          (lt_of_lt_of_le hRstar_pos hr.1) hc hs).continuousWithinAt
    obtain ⟨r0, hr0_Icc, hr0_eq⟩ := intermediate_value_Icc hRstar_lt.le hcont ⟨hle, hRm.2.2.1.le⟩
    exact hno_zero r0 hr0_Icc
      (lt_of_le_of_ne hr0_Icc.2 (fun h ↦ by linarith [h ▸ hr0_eq, hRm.2.2.1])) (Or.inr hr0_eq)
  exact ⟨Rstar, hRstar_pos, hρ1, hρ2, (hf_eq Rstar hRstar_pos).symm.trans hf_Rstar⟩


end

end Papers.arxiv_2307_15023
