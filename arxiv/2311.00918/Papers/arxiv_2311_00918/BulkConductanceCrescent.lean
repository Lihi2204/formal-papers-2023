module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis Drouot, Xiaowen Zhu, "Topological
   Edge Spectrum Along Curved Interfaces", arXiv:2311.00918, https://arxiv.org/abs/2311.00918,
   DOI: https://doi.org/10.1093/imrn/rnae212. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_00918.Defs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# The Crescent Identity on $\mathbb{R}^2$

This module develops the geometric Laughlin-phase and crescent-factor estimates and proves the
Crescent Identity $\int_{\mathbb{R}^2} c_\xi(\mathbf{x}, \mathbf{y}, \mathbf{z})\, d\xi =
2\pi i \det(\mathbf{x}-\mathbf{z}, \mathbf{z}-\mathbf{y})$ under standard Lean axioms.

## Main declarations

- `laughlinPhase`, `norm_laughlinPhase`, `laughlinPhase_mul_star_self`, `crescentFactor`:
  the Laughlin phase factor $u_\xi(\mathbf{x})$ and the three-point crescent factor.
- `norm_laughlinPhase_mul_star_sub_one_le`, `norm_laughlinPhase_sub_zero_le`,
  `norm_crescentFactor_le`: uniform $\ell^1$-decay estimates in $|\mathbf{x} - \xi|_1$.
- `invCubeWeight`, `integrable_invCubeWeight`, `integral_invCubeWeight_compl_Icc_le`,
  `integrable_crescentFactor`: integrability and square-complement decay of
  $(1 + |\xi_1| + |\xi_2|)^{-3}$ and `crescentFactor`.
- `summable_inv_one_add_l1Norm_cube`, `tsum_inv_one_add_l1Norm_cube_le`,
  `tsum_inv_one_add_l1Norm_cube_tail_le`, `volume_real_Icc_prod_Icc`,
  `tsum_setIntegral_Icc_invCubeWeight_compl_le`: discrete inverse-cube lattice tail bounds.
- `tendsto_setIntegral_Icc_crescentFactor`, `integral_crescentFactor`,
  `norm_setIntegral_Icc_crescentFactor_sub_le`, `norm_setIntegral_crescentFactor_le`:
  the Crescent Identity and box-approximation tail bounds.

## Source correspondence

Corresponds to `main2.tex` (`arXiv:2311.00918`):
- Remark 1 (citing `[EGS05, Proposition 3]`): geometric
  identities for integer quantization of the bulk Hall conductance.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_00918

open Filter MeasureTheory Set Topology

/-! ### 1. Laughlin Phase and Crescent Factor -/

private def phaseOfVec (p : ℝ × ℝ) : ℂ :=
  if p.1 = 0 ∧ p.2 = 0 then 1
  else ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) / ((Real.sqrt (p.1 ^ 2 + p.2 ^ 2) : ℝ) : ℂ)

private lemma phaseOfVec_denom_pos {a b : ℝ} (h : ¬ (a = 0 ∧ b = 0)) :
    0 < Real.sqrt (a ^ 2 + b ^ 2) :=
  Real.sqrt_pos.2 <| by
    rcases not_and_or.1 h with ha | hb
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg b)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_of_ne_zero hb)

private lemma norm_pair_complex (a b : ℝ) :
    ‖(a : ℂ) + Complex.I * (b : ℂ)‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  have hsq : ‖(a : ℂ) + Complex.I * (b : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im]; ring
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

private lemma norm_phaseOfVec (p : ℝ × ℝ) : ‖phaseOfVec p‖ = 1 := by
  rw [phaseOfVec]; split_ifs with h
  · exact norm_one
  · have hr := phaseOfVec_denom_pos h
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, norm_pair_complex,
      div_self hr.ne']

/-- The Laughlin unit-modulus phase $u_\xi(\mathbf{x}) =
\frac{(x_1 - \xi_1) + i(x_2 - \xi_2)}{\sqrt{(x_1 - \xi_1)^2 + (x_2 - \xi_2)^2}}$ (taken equal to
$1$ at $\xi = \mathbf{x}$) centered at $\xi \in \mathbb{R}^2$. -/
def laughlinPhase (ξ : ℝ × ℝ) (x : ℤ × ℤ) : ℂ :=
  if (x.1 : ℝ) - ξ.1 = 0 ∧ (x.2 : ℝ) - ξ.2 = 0 then 1
  else ((((x.1 : ℝ) - ξ.1 : ℝ) : ℂ) + Complex.I * (((x.2 : ℝ) - ξ.2 : ℝ) : ℂ)) /
    ((Real.sqrt (((x.1 : ℝ) - ξ.1) ^ 2 + ((x.2 : ℝ) - ξ.2) ^ 2) : ℝ) : ℂ)

theorem laughlinPhase_def (ξ : ℝ × ℝ) (x : ℤ × ℤ) :
    laughlinPhase ξ x =
      if (x.1 : ℝ) - ξ.1 = 0 ∧ (x.2 : ℝ) - ξ.2 = 0 then 1
      else ((((x.1 : ℝ) - ξ.1 : ℝ) : ℂ) + Complex.I * (((x.2 : ℝ) - ξ.2 : ℝ) : ℂ)) /
        ((Real.sqrt (((x.1 : ℝ) - ξ.1) ^ 2 + ((x.2 : ℝ) - ξ.2) ^ 2) : ℝ) : ℂ) := by rfl

private lemma laughlinPhase_eq_phaseOfVec (ξ : ℝ × ℝ) (x : ℤ × ℤ) :
    laughlinPhase ξ x = phaseOfVec ((x.1 : ℝ) - ξ.1, (x.2 : ℝ) - ξ.2) := rfl

private lemma laughlinPhase_eq_of_ne (ξ : ℝ × ℝ) (x : ℤ × ℤ)
    (hx : ¬ ((x.1 : ℝ) - ξ.1 = 0 ∧ (x.2 : ℝ) - ξ.2 = 0)) :
    laughlinPhase ξ x =
      ((((x.1 : ℝ) - ξ.1 : ℝ) : ℂ) + Complex.I * (((x.2 : ℝ) - ξ.2 : ℝ) : ℂ)) /
        ((Real.sqrt (((x.1 : ℝ) - ξ.1) ^ 2 + ((x.2 : ℝ) - ξ.2) ^ 2) : ℝ) : ℂ) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hx

@[simp]
theorem norm_laughlinPhase (ξ : ℝ × ℝ) (x : ℤ × ℤ) : ‖laughlinPhase ξ x‖ = 1 := by
  rw [laughlinPhase_eq_phaseOfVec]; exact norm_phaseOfVec _

theorem laughlinPhase_mul_star_self (ξ : ℝ × ℝ) (x : ℤ × ℤ) :
    laughlinPhase ξ x * star (laughlinPhase ξ x) = 1 := by
  change laughlinPhase ξ x * starRingEnd ℂ (laughlinPhase ξ x) = 1
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_laughlinPhase, one_pow,
    Complex.ofReal_one]

theorem star_laughlinPhase_mul_self (ξ : ℝ × ℝ) (x : ℤ × ℤ) :
    star (laughlinPhase ξ x) * laughlinPhase ξ x = 1 := by
  rw [mul_comm, laughlinPhase_mul_star_self]

theorem measurable_laughlinPhase (x : ℤ × ℤ) :
    Measurable fun ξ : ℝ × ℝ ↦ laughlinPhase ξ x := by
  have hS : MeasurableSet {ξ : ℝ × ℝ | (x.1 : ℝ) - ξ.1 = 0 ∧ (x.2 : ℝ) - ξ.2 = 0} :=
    ((measurable_const.sub measurable_fst) (measurableSet_singleton 0)).inter
      ((measurable_const.sub measurable_snd) (measurableSet_singleton 0))
  refine Measurable.ite hS measurable_const ?_
  exact ((Complex.continuous_ofReal.measurable.comp (measurable_const.sub measurable_fst)).add
    (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
      (measurable_const.sub measurable_snd)))).div
    (Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp
      (((measurable_const.sub measurable_fst).pow_const 2).add
        ((measurable_const.sub measurable_snd).pow_const 2))))

/-- The three-point crescent factor $(u_\xi(\mathbf{x})\overline{u_\xi(\mathbf{y})} - 1)
(u_\xi(\mathbf{y})\overline{u_\xi(\mathbf{z})} - 1)
(u_\xi(\mathbf{z})\overline{u_\xi(\mathbf{x})} - 1)$. -/
def crescentFactor (ξ : ℝ × ℝ) (x y z : ℤ × ℤ) : ℂ :=
  (laughlinPhase ξ x * star (laughlinPhase ξ y) - 1) *
    (laughlinPhase ξ y * star (laughlinPhase ξ z) - 1) *
    (laughlinPhase ξ z * star (laughlinPhase ξ x) - 1)

theorem crescentFactor_def (ξ : ℝ × ℝ) (x y z : ℤ × ℤ) :
    crescentFactor ξ x y z =
      (laughlinPhase ξ x * star (laughlinPhase ξ y) - 1) *
        (laughlinPhase ξ y * star (laughlinPhase ξ z) - 1) *
        (laughlinPhase ξ z * star (laughlinPhase ξ x) - 1) := by rfl

theorem crescentFactor_eq_two_mul_I_mul_im (ξ : ℝ × ℝ) (x y z : ℤ × ℤ) :
    crescentFactor ξ x y z =
      2 * Complex.I *
        (((laughlinPhase ξ x * star (laughlinPhase ξ y)).im +
          (laughlinPhase ξ y * star (laughlinPhase ξ z)).im +
          (laughlinPhase ξ z * star (laughlinPhase ξ x)).im : ℝ) : ℂ) := by
  set a := laughlinPhase ξ x; set b := laughlinPhase ξ y; set c := laughlinPhase ξ z
  have h1 : crescentFactor ξ x y z =
      a * (star b * b) * (star c * c) * star a - a * (star b * b) * star c -
        b * (star c * c) * star a - c * (star a * a) * star b +
        (a * star b + b * star c + c * star a) - 1 := by dsimp [crescentFactor, a, b, c]; ring
  rw [h1]; dsimp only [a, b, c]
  simp_rw [star_laughlinPhase_mul_self, mul_one]; rw [laughlinPhase_mul_star_self]
  have him (u v : ℂ) : u * star v - v * star u = 2 * Complex.I * ((u * star v).im : ℂ) := by
    have hs : star (u * star v) = v * star u := by simp [mul_comm]
    rw [← hs]; apply Complex.ext <;> simp; ring
  have hsum : 1 - a * star c - b * star a - c * star b +
      (a * star b + b * star c + c * star a) - 1 =
      (a * star b - b * star a) + (b * star c - c * star b) + (c * star a - a * star c) := by ring
  rw [hsum, him a b, him b c, him c a]; push_cast; ring

theorem norm_crescentFactor_le_six (ξ : ℝ × ℝ) (x y z : ℤ × ℤ) :
    ‖crescentFactor ξ x y z‖ ≤ 6 := by
  rw [crescentFactor_eq_two_mul_I_mul_im, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I,
    mul_one, Complex.norm_real, Real.norm_eq_abs]
  have him (a b : ℤ × ℤ) : |(laughlinPhase ξ a * star (laughlinPhase ξ b)).im| ≤ 1 :=
    (Complex.abs_im_le_norm _).trans (by simp)
  linarith [abs_add_three (laughlinPhase ξ x * star (laughlinPhase ξ y)).im
    (laughlinPhase ξ y * star (laughlinPhase ξ z)).im
    (laughlinPhase ξ z * star (laughlinPhase ξ x)).im, him x y, him y z, him z x]

theorem measurable_crescentFactor (x y z : ℤ × ℤ) :
    Measurable fun ξ : ℝ × ℝ ↦ crescentFactor ξ x y z :=
  ((((measurable_laughlinPhase x).mul (continuous_star.measurable.comp
    (measurable_laughlinPhase y))).sub measurable_const).mul
    (((measurable_laughlinPhase y).mul (continuous_star.measurable.comp
      (measurable_laughlinPhase z))).sub measurable_const)).mul
    (((measurable_laughlinPhase z).mul (continuous_star.measurable.comp
      (measurable_laughlinPhase x))).sub measurable_const)

/-! ### 2. Uniform $\ell^1$-Decay Bounds -/

private lemma norm_phaseOfVec_sub_le (p q : ℝ × ℝ) :
    ‖phaseOfVec p - phaseOfVec q‖ ≤
      6 * (1 + (|p.1 - q.1| + |p.2 - q.2|)) / (1 + (|q.1| + |q.2|)) := by
  set dq := |q.1| + |q.2|; set diff := |p.1 - q.1| + |p.2 - q.2|
  have hdq : 0 ≤ dq := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hdiff : 0 ≤ diff := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hden : 0 < 1 + dq := by linarith
  by_cases hcase : dq ≤ 2 * (1 + diff)
  · exact ((norm_sub_le _ _).trans (by rw [norm_phaseOfVec, norm_phaseOfVec])).trans
      ((le_div_iff₀ hden).2 (by nlinarith))
  · push Not at hcase
    have hp_d : dq - diff ≤ |p.1| + |p.2| := by
      have h1 : |q.1| ≤ |p.1 - q.1| + |p.1| := by
        simpa [sub_sub_cancel] using abs_sub (p.1 - q.1) p.1
      have h2 : |q.2| ≤ |p.2 - q.2| + |p.2| := by
        simpa [sub_sub_cancel] using abs_sub (p.2 - q.2) p.2
      dsimp only [dq, diff]; linarith
    have hp_ne : ¬ (p.1 = 0 ∧ p.2 = 0) := by
      rintro ⟨h1, h2⟩; simp only [h1, h2, abs_zero, add_zero] at hp_d; linarith
    have hq_ne : ¬ (q.1 = 0 ∧ q.2 = 0) := by
      rintro ⟨h1, h2⟩; simp only [dq, h1, h2, abs_zero, add_zero] at hcase; linarith
    set zp : ℂ := (p.1 : ℂ) + Complex.I * (p.2 : ℂ)
    set zq : ℂ := (q.1 : ℂ) + Complex.I * (q.2 : ℂ)
    set rp := Real.sqrt (p.1 ^ 2 + p.2 ^ 2); set rq := Real.sqrt (q.1 ^ 2 + q.2 ^ 2)
    have hrp := phaseOfVec_denom_pos hp_ne; have hrq := phaseOfVec_denom_pos hq_ne
    have hzp : ‖zp‖ = rp := norm_pair_complex p.1 p.2
    have hzq : ‖zq‖ = rq := norm_pair_complex q.1 q.2
    have hrpC : (rp : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hrp.ne'
    have hrqC : (rq : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hrq.ne'
    have hdiff_norm : ‖zp - zq‖ ≤ diff := by
      have hdz : zp - zq =
          (((p.1 - q.1 : ℝ) : ℂ) + Complex.I * ((p.2 - q.2 : ℝ) : ℂ)) := by
        dsimp only [zp, zq]; push_cast; ring
      rw [hdz]; refine (norm_add_le _ _).trans_eq ?_
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
    have hsub_eq : phaseOfVec p - phaseOfVec q =
        (zp - zq) / (rq : ℂ) + zp * ((1 / (rp : ℂ)) - (1 / (rq : ℂ))) := by
      rw [phaseOfVec, ite_eq_right_iff.mpr fun h ↦ absurd h hp_ne,
        phaseOfVec, ite_eq_right_iff.mpr fun h ↦ absurd h hq_ne]
      change zp / (rp : ℂ) - zq / (rq : ℂ) = _; field_simp [hrpC, hrqC]; ring
    have hsecond : ‖zp * ((1 / (rp : ℂ)) - (1 / (rq : ℂ)))‖ ≤ ‖zp - zq‖ / rq := by
      have hsub_r : (1 / (rp : ℂ)) - (1 / (rq : ℂ)) =
          (((rq - rp) / (rp * rq) : ℝ) : ℂ) := by push_cast; field_simp [hrpC, hrqC]
      rw [norm_mul, hsub_r, Complex.norm_real, Real.norm_eq_abs, hzp, abs_div,
        abs_of_pos (mul_pos hrp hrq), ← mul_div_assoc, mul_div_mul_left _ _ hrp.ne']
      refine div_le_div_of_nonneg_right ?_ hrq.le
      rw [← hzp, ← hzq, ← norm_sub_rev zq zp]; exact abs_norm_sub_norm_le zq zp
    have hrq_ge : dq ≤ 2 * rq := by
      have hsq : dq ^ 2 ≤ 2 * rq ^ 2 := by
        rw [show rq ^ 2 = q.1 ^ 2 + q.2 ^ 2 from Real.sq_sqrt (by positivity)]
        dsimp only [dq]; nlinarith [sq_nonneg (|q.1| - |q.2|), sq_abs q.1, sq_abs q.2]
      nlinarith [sq_nonneg (dq - 2 * rq), Real.sqrt_nonneg (q.1 ^ 2 + q.2 ^ 2)]
    calc ‖phaseOfVec p - phaseOfVec q‖
        ≤ ‖(zp - zq) / (rq : ℂ)‖ + ‖zp * ((1 / (rp : ℂ)) - (1 / (rq : ℂ)))‖ :=
          hsub_eq ▸ norm_add_le _ _
      _ ≤ ‖zp - zq‖ / rq + ‖zp - zq‖ / rq := by
          gcongr; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hrq.le]
      _ ≤ 2 * diff / rq :=
          (add_le_add (div_le_div_of_nonneg_right hdiff_norm hrq.le)
            (div_le_div_of_nonneg_right hdiff_norm hrq.le)).trans_eq (by ring)
      _ ≤ 4 * diff / dq := by rw [div_le_div_iff₀ hrq (by linarith)]; nlinarith
      _ ≤ 6 * (1 + diff) / (1 + dq) := by rw [div_le_div_iff₀ (by linarith) hden]; nlinarith

theorem norm_laughlinPhase_mul_star_sub_one_le (ξ : ℝ × ℝ) (x y : ℤ × ℤ) :
    ‖laughlinPhase ξ x * star (laughlinPhase ξ y) - 1‖ ≤
      6 * (1 + l1Dist x y) / (1 + |(x.1 : ℝ) - ξ.1| + |(x.2 : ℝ) - ξ.2|) := by
  have hsub_norm : ‖laughlinPhase ξ x * star (laughlinPhase ξ y) - 1‖ =
      ‖laughlinPhase ξ y - laughlinPhase ξ x‖ := by
    calc ‖laughlinPhase ξ x * star (laughlinPhase ξ y) - 1‖
        = ‖(laughlinPhase ξ x - laughlinPhase ξ y) * star (laughlinPhase ξ y)‖ := by
          congr 1; rw [sub_mul, laughlinPhase_mul_star_self]
      _ = ‖laughlinPhase ξ y - laughlinPhase ξ x‖ := by
          rw [norm_mul, norm_star, norm_laughlinPhase, mul_one, norm_sub_rev]
  have hdiff : |(y.1 : ℝ) - ξ.1 - ((x.1 : ℝ) - ξ.1)| +
      |(y.2 : ℝ) - ξ.2 - ((x.2 : ℝ) - ξ.2)| = l1Dist x y := by
    rw [l1Dist_comm, l1Dist_eq_abs_add_abs]; simp only [sub_sub_sub_cancel_right]
  rw [hsub_norm, laughlinPhase_eq_phaseOfVec, laughlinPhase_eq_phaseOfVec]
  simpa only [← add_assoc, hdiff] using
    norm_phaseOfVec_sub_le ((y.1 : ℝ) - ξ.1, (y.2 : ℝ) - ξ.2) ((x.1 : ℝ) - ξ.1, (x.2 : ℝ) - ξ.2)

theorem norm_laughlinPhase_sub_zero_le (ξ : ℝ × ℝ) (x : ℤ × ℤ) :
    ‖laughlinPhase ξ x - laughlinPhase 0 x‖ ≤
      6 * (1 + |ξ.1| + |ξ.2|) / (1 + (l1Norm x : ℝ)) := by
  have hdiff : |(x.1 : ℝ) - ξ.1 - (x.1 : ℝ)| + |(x.2 : ℝ) - ξ.2 - (x.2 : ℝ)| = |ξ.1| + |ξ.2| := by
    simp [abs_neg]
  rw [laughlinPhase_eq_phaseOfVec, laughlinPhase_eq_phaseOfVec, l1Norm_cast_real]
  simpa only [Prod.fst_zero, Prod.snd_zero, sub_zero, ← add_assoc, hdiff] using
    norm_phaseOfVec_sub_le ((x.1 : ℝ) - ξ.1, (x.2 : ℝ) - ξ.2) ((x.1 : ℝ), (x.2 : ℝ))

theorem norm_crescentFactor_le (ξ : ℝ × ℝ) (x y z : ℤ × ℤ) :
    ‖crescentFactor ξ x y z‖ ≤
      216 * (1 + l1Dist x y) ^ 2 * (1 + l1Dist y z) * (1 + l1Dist z x) /
        (1 + |(x.1 : ℝ) - ξ.1| + |(x.2 : ℝ) - ξ.2|) ^ 3 := by
  set dx := 1 + |(x.1 : ℝ) - ξ.1| + |(x.2 : ℝ) - ξ.2|
  set dy := 1 + |(y.1 : ℝ) - ξ.1| + |(y.2 : ℝ) - ξ.2|
  have hdx : 0 < dx := by positivity
  have hdy : 0 < dy := by positivity
  have hdy_inv : dy⁻¹ ≤ (1 + l1Dist x y) / dx := by
    have h1 : |(x.1 : ℝ) - ξ.1| ≤ |(x.1 : ℝ) - y.1| + |(y.1 : ℝ) - ξ.1| := by
      simpa [sub_add_sub_cancel] using abs_add_le ((x.1 : ℝ) - y.1) ((y.1 : ℝ) - ξ.1)
    have h2 : |(x.2 : ℝ) - ξ.2| ≤ |(x.2 : ℝ) - y.2| + |(y.2 : ℝ) - ξ.2| := by
      simpa [sub_add_sub_cancel] using abs_add_le ((x.2 : ℝ) - y.2) ((y.2 : ℝ) - ξ.2)
    have htri : dx ≤ dy + l1Dist x y := by
      rw [l1Dist_eq_abs_add_abs]; dsimp only [dx, dy]; linarith
    have hdy1 : 1 ≤ dy := by
      have := abs_nonneg ((y.1 : ℝ) - ξ.1); have := abs_nonneg ((y.2 : ℝ) - ξ.2); linarith
    rw [inv_eq_one_div, div_le_div_iff₀ hdy hdx]; nlinarith [l1Dist_nonneg x y]
  have h1 := norm_laughlinPhase_mul_star_sub_one_le ξ x y
  have h2' : ‖laughlinPhase ξ y * star (laughlinPhase ξ z) - 1‖ ≤
      6 * (1 + l1Dist x y) * (1 + l1Dist y z) / dx :=
    ((norm_laughlinPhase_mul_star_sub_one_le ξ y z).trans_eq (div_eq_mul_inv _ _)).trans
      ((mul_le_mul_of_nonneg_left hdy_inv (by positivity [l1Dist_nonneg y z])).trans_eq (by ring))
  have h3 : ‖laughlinPhase ξ z * star (laughlinPhase ξ x) - 1‖ ≤ 6 * (1 + l1Dist z x) / dx := by
    have hs : star (laughlinPhase ξ z * star (laughlinPhase ξ x) - 1) =
        laughlinPhase ξ x * star (laughlinPhase ξ z) - 1 := by simp [mul_comm]
    rw [← norm_star, hs]
    simpa only [l1Dist_comm x z] using norm_laughlinPhase_mul_star_sub_one_le ξ x z
  rw [crescentFactor_def, norm_mul, norm_mul]
  have h1_nn : 0 ≤ 6 * (1 + l1Dist x y) / dx := by positivity [l1Dist_nonneg x y]
  have h2_nn : 0 ≤ 6 * (1 + l1Dist x y) * (1 + l1Dist y z) / dx := by
    positivity [l1Dist_nonneg x y, l1Dist_nonneg y z]
  refine (mul_le_mul (mul_le_mul h1 h2' (norm_nonneg _) h1_nn) h3 (norm_nonneg _)
    (mul_nonneg h1_nn h2_nn)).trans_eq ?_
  dsimp only [dx]; field_simp [hdx.ne']; ring

/-! ### 3. Integrability and Tail Bounds for `invCubeWeight` -/

/-- The radially decaying $\ell^1$ weight $(1 + |\xi_1| + |\xi_2|)^{-3}$ on $\mathbb{R}^2$. -/
def invCubeWeight (ξ : ℝ × ℝ) : ℝ := ((1 + |ξ.1| + |ξ.2|) ^ 3)⁻¹

theorem invCubeWeight_def (ξ : ℝ × ℝ) :
    invCubeWeight ξ = ((1 + |ξ.1| + |ξ.2|) ^ 3)⁻¹ := by rfl

theorem invCubeWeight_nonneg (ξ : ℝ × ℝ) : 0 ≤ invCubeWeight ξ := by
  rw [invCubeWeight_def]; have := abs_nonneg ξ.1; have := abs_nonneg ξ.2; positivity

theorem measurable_invCubeWeight : Measurable invCubeWeight := by
  change Measurable fun ξ : ℝ × ℝ ↦ ((1 + |ξ.1| + |ξ.2|) ^ 3)⁻¹
  exact (((measurable_const.add (continuous_abs.measurable.comp measurable_fst)).add
    (continuous_abs.measurable.comp measurable_snd)).pow_const 3).inv

private lemma integrableOn_Ioi_inv_pow_add (m : ℕ) {a r : ℝ} (ha : 1 ≤ a) (hr : 0 ≤ r) :
    IntegrableOn (fun t : ℝ ↦ ((a + t) ^ (m + 2))⁻¹) (Set.Ioi r) ∧
      (∫ t in Set.Ioi r, ((a + t) ^ (m + 2))⁻¹) = ((m : ℝ) + 1)⁻¹ * ((a + r) ^ (m + 1))⁻¹ := by
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  let g : ℝ → ℝ := fun t ↦ -((m : ℝ) + 1)⁻¹ * ((a + t) ^ (m + 1))⁻¹
  have hderiv : ∀ t ∈ Set.Ici r, HasDerivAt g (((a + t) ^ (m + 2))⁻¹) t := fun t ht ↦ by
    have hat : a + t ≠ 0 := by linarith [Set.mem_Ici.1 ht]
    refine (((((hasDerivAt_id' t).const_add a).fun_pow (m + 1)).inv
      (pow_ne_zero (m + 1) hat)).const_mul (-((m : ℝ) + 1)⁻¹)).congr_deriv ?_
    rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ (a + t) (m + 1),
      pow_succ (a + t) m]
    field_simp [hat, hm1.ne', pow_ne_zero m hat]
  have hcont (b : ℝ) : ContinuousOn (fun t : ℝ ↦ ((a + t) ^ (m + 2))⁻¹) (Set.Icc r b) :=
    ContinuousOn.inv₀ (ContinuousOn.pow (continuous_const.add continuous_id).continuousOn _)
      fun t ht ↦ pow_ne_zero _ (by linarith [ht.1])
  have hint_loc (b : ℝ) : IntegrableOn (fun t : ℝ ↦ ((a + t) ^ (m + 2))⁻¹) (Set.Ioc r b) :=
    if hb : r ≤ b then (hcont b).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    else by rw [Set.Ioc_eq_empty (by linarith)]; exact integrableOn_empty
  have hbd : ∀ᶠ b : ℝ in atTop,
      ∫ t in r..b, ‖((a + t) ^ (m + 2))⁻¹‖ ≤ ((m : ℝ) + 1)⁻¹ * ((a + r) ^ (m + 1))⁻¹ := by
    refine eventually_atTop.2 ⟨r, fun b hb ↦ ?_⟩
    have hcongr : ∫ t in r..b, ‖((a + t) ^ (m + 2))⁻¹‖ = ∫ t in r..b, ((a + t) ^ (m + 2))⁻¹ :=
      intervalIntegral.integral_congr fun t ht ↦ Real.norm_of_nonneg <| by
        rw [Set.uIcc_of_le hb] at ht; positivity [show 0 ≤ a + t by linarith [ht.1]]
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hderiv t (by rw [Set.uIcc_of_le hb] at ht; exact ht.1))
      ((hcont b).mono (by rw [Set.uIcc_of_le hb])).intervalIntegrable]
    have hgb : g b ≤ 0 := by
      dsimp only [g]; rw [neg_mul, neg_nonpos]; positivity [show 0 ≤ a + b by linarith]
    simp only [g] at hgb ⊢; linarith
  have htend : Tendsto g atTop (𝓝 (0 : ℝ)) := by
    have hpow := (tendsto_pow_atTop (Nat.succ_ne_zero m)).comp
      ((tendsto_const_nhds (x := a)).add_atTop tendsto_id)
    simpa [g] using (tendsto_inv_atTop_zero.comp hpow).const_mul (-((m : ℝ) + 1)⁻¹)
  have hval := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
    (fun t ht ↦ by positivity [show 0 ≤ a + t by linarith [Set.mem_Ioi.1 ht]]) htend
  simp only [g, zero_sub, neg_mul, neg_neg] at hval
  exact ⟨integrableOn_Ioi_of_intervalIntegral_norm_bounded _ r hint_loc tendsto_id hbd, hval⟩

private lemma integrable_and_integral_inv_pow_abs (m : ℕ) {a : ℝ} (ha : 1 ≤ a) :
    Integrable (fun t : ℝ ↦ ((a + |t|) ^ (m + 2))⁻¹) ∧
      (∫ t : ℝ, ((a + |t|) ^ (m + 2))⁻¹) = 2 * ((m : ℝ) + 1)⁻¹ * (a ^ (m + 1))⁻¹ := by
  obtain ⟨hint_pos, hval_pos⟩ := integrableOn_Ioi_inv_pow_add m ha (r := 0) le_rfl
  have hIoi : IntegrableOn (fun t : ℝ ↦ ((a + |t|) ^ (m + 2))⁻¹) (Set.Ioi 0) :=
    hint_pos.congr_fun (fun t ht ↦ by rw [abs_of_pos (Set.mem_Ioi.1 ht)]) measurableSet_Ioi
  have hIic : IntegrableOn (fun t : ℝ ↦ ((a + |t|) ^ (m + 2))⁻¹) (Set.Iic 0) := by
    have h := ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (f := fun t : ℝ ↦ ((a + |t|) ^ (m + 2))⁻¹)
      (s := Set.Ici 0)).2 ((integrableOn_Ici_iff_integrableOn_Ioi eNorm_ne_top).2 hIoi)
    rwa [show (fun t : ℝ ↦ -t) ⁻¹' Set.Ici (0 : ℝ) = Set.Iic 0 by ext t; simp,
      show (fun t : ℝ ↦ ((a + |t|) ^ (m + 2))⁻¹) ∘ (fun t : ℝ ↦ -t) =
        fun t : ℝ ↦ ((a + |t|) ^ (m + 2))⁻¹ by ext t; simp [abs_neg]] at h
  refine ⟨by rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]; exact hIic.union hIoi,
    ?_⟩
  rw [integral_comp_abs (f := fun s ↦ ((a + s) ^ (m + 2))⁻¹), hval_pos, add_zero]; ring

private lemma inner_integral_invCubeWeight (x : ℝ) :
    (∫ y : ℝ, invCubeWeight (x, y)) = ((1 + |x|) ^ 2)⁻¹ := by
  simp_rw [invCubeWeight_def]
  have h3 := (integrable_and_integral_inv_pow_abs 1 (a := 1 + |x|) (by linarith [abs_nonneg x])).2
  norm_num at h3; exact h3

theorem integrable_invCubeWeight : Integrable invCubeWeight := by
  rw [Measure.volume_eq_prod, integrable_prod_iff measurable_invCubeWeight.aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun x ↦ ?_, ?_⟩
  · simpa [invCubeWeight_def, add_assoc] using
      (integrable_and_integral_inv_pow_abs 1 (a := 1 + |x|) (by linarith [abs_nonneg x])).1
  · have heq : (fun x : ℝ ↦ ∫ y : ℝ, ‖invCubeWeight (x, y)‖) = fun x : ℝ ↦ ((1 + |x|) ^ 2)⁻¹ := by
      ext x; simp_rw [Real.norm_of_nonneg (invCubeWeight_nonneg _), inner_integral_invCubeWeight]
    rw [heq]; exact (integrable_and_integral_inv_pow_abs 0 le_rfl).1

theorem integral_invCubeWeight_eq_two : (∫ ξ : ℝ × ℝ, invCubeWeight ξ) = 2 := by
  rw [Measure.volume_eq_prod,
    integral_prod _ (by simpa [Measure.volume_eq_prod] using integrable_invCubeWeight)]
  simp_rw [inner_integral_invCubeWeight]
  have h2 := (integrable_and_integral_inv_pow_abs 0 le_rfl).2; norm_num at h2; exact h2

theorem integral_invCubeWeight_compl_Icc_le {R : ℝ} (hR : 1 ≤ R) :
    ∫ ξ in (Set.Icc (-R) R ×ˢ Set.Icc (-R) R)ᶜ, invCubeWeight ξ ≤ 4 / R := by
  let S₁ : Set (ℝ × ℝ) := {ξ : ℝ × ℝ | R < |ξ.1|}
  let S₂ : Set (ℝ × ℝ) := {ξ : ℝ × ℝ | R < |ξ.2|}
  have hsub : (Set.Icc (-R) R ×ˢ Set.Icc (-R) R)ᶜ ⊆ S₁ ∪ S₂ := fun ⟨a, b⟩ hab ↦ by
    simp only [Set.mem_compl_iff, Set.mem_prod, Set.mem_Icc, not_and_or, not_le] at hab
    rcases hab with (ha | ha) | (hb | hb)
    · exact Or.inl (by change R < |a|; linarith [neg_le_abs a])
    · exact Or.inl (lt_of_lt_of_le ha (le_abs_self a))
    · exact Or.inr (by change R < |b|; linarith [neg_le_abs b])
    · exact Or.inr (lt_of_lt_of_le hb (le_abs_self b))
  have hint_all := integrable_invCubeWeight
  have hS1_eq : S₁ = {x : ℝ | R < |x|} ×ˢ Set.univ := by ext ⟨a, b⟩; simp [S₁]
  have hS1_val : ∫ ξ in S₁, invCubeWeight ξ ≤ 2 / R := by
    rw [hS1_eq, Measure.volume_eq_prod,
      setIntegral_prod _ (by simpa [Measure.volume_eq_prod] using hint_all.integrableOn)]
    simp_rw [setIntegral_univ, inner_integral_invCubeWeight]
    have hset : {x : ℝ | R < |x|} = Set.Iio (-R) ∪ Set.Ioi R := by
      ext x; simpa [lt_abs, lt_neg] using or_comm
    have hdisj : Disjoint (Set.Iio (-R)) (Set.Ioi R) :=
      Set.disjoint_iff.2 fun x ⟨h1, h2⟩ ↦ by linarith [Set.mem_Iio.1 h1, Set.mem_Ioi.1 h2]
    have hint_sq := (integrable_and_integral_inv_pow_abs 0 le_rfl).1
    rw [hset, setIntegral_union hdisj measurableSet_Ioi hint_sq.integrableOn hint_sq.integrableOn]
    have hneg : ∫ x in Set.Iio (-R), ((1 + |x|) ^ 2)⁻¹ = ∫ x in Set.Ioi R, ((1 + |x|) ^ 2)⁻¹ := by
      conv_lhs =>
        rw [← integral_Iic_eq_integral_Iio, show (fun x : ℝ ↦ ((1 + |x|) ^ 2)⁻¹) =
            fun x : ℝ ↦ ((1 + |-x|) ^ 2)⁻¹ from funext fun x ↦ by rw [abs_neg],
          integral_comp_neg_Iic (-R) (fun x ↦ ((1 + |x|) ^ 2)⁻¹), neg_neg]
    have hpos : ∫ x in Set.Ioi R, ((1 + |x|) ^ 2)⁻¹ = (1 + R)⁻¹ := by
      have hcongr : ∫ x in Set.Ioi R, ((1 + |x|) ^ 2)⁻¹ = ∫ x in Set.Ioi R, ((1 + x) ^ 2)⁻¹ :=
        setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
          rw [abs_of_pos (lt_of_lt_of_le (by linarith) (Set.mem_Ioi.1 hx).le)]
      have h2 := (integrableOn_Ioi_inv_pow_add 0 le_rfl (r := R) (by linarith)).2
      norm_num at h2; rwa [hcongr]
    have hle : (1 + R)⁻¹ ≤ 1 / R :=
      (one_div (1 + R)).symm ▸ (one_div_le_one_div (by linarith) (by linarith)).2 (by linarith)
    rw [hneg, hpos]; exact (add_le_add hle hle).trans_eq (by ring)
  have hS2_val : ∫ ξ in S₂, invCubeWeight ξ = ∫ ξ in S₁, invCubeWeight ξ := by
    rw [show S₂ = Set.univ ×ˢ {x : ℝ | R < |x|} by ext ⟨a, b⟩; simp [S₂], Measure.volume_eq_prod,
      ← setIntegral_prod_swap Set.univ {x : ℝ | R < |x|} invCubeWeight]
    simp_rw [show (fun z : ℝ × ℝ ↦ invCubeWeight z.swap) = invCubeWeight from
      funext fun ⟨a, b⟩ ↦ by simp [invCubeWeight_def]; ring_nf]
    rw [← hS1_eq, ← Measure.volume_eq_prod]
  have hS1_m : MeasurableSet S₁ :=
    (continuous_abs.measurable.comp measurable_fst) measurableSet_Ioi
  have hS2_m : MeasurableSet S₂ :=
    (continuous_abs.measurable.comp measurable_snd) measurableSet_Ioi
  calc ∫ ξ in (Set.Icc (-R) R ×ˢ Set.Icc (-R) R)ᶜ, invCubeWeight ξ
      ≤ ∫ ξ in S₁ ∪ S₂, invCubeWeight ξ := setIntegral_mono_set hint_all.integrableOn
          (Eventually.of_forall invCubeWeight_nonneg) (Eventually.of_forall hsub)
    _ ≤ (∫ ξ in S₁, invCubeWeight ξ) + ∫ ξ in S₂, invCubeWeight ξ := by
        rw [← Set.union_sdiff_self, setIntegral_union disjoint_sdiff_self_right
          (hS2_m.diff hS1_m) hint_all.integrableOn hint_all.integrableOn]
        exact add_le_add le_rfl (setIntegral_mono_set hint_all.integrableOn
          (Eventually.of_forall invCubeWeight_nonneg) (Eventually.of_forall Set.sdiff_subset))
    _ ≤ 4 / R := (add_le_add hS1_val (hS2_val.trans_le hS1_val)).trans_eq (by ring)

/-! ### 4. Shifted Integrability, Discrete Cube Sums, and Box Tail Bounds -/

private def shiftRealEquiv (x : ℤ × ℤ) : ℝ × ℝ ≃ᵐ ℝ × ℝ where
  toFun := Prod.map (fun t : ℝ ↦ (x.1 : ℝ) - t) (fun t : ℝ ↦ (x.2 : ℝ) - t)
  invFun := Prod.map (fun t : ℝ ↦ (x.1 : ℝ) - t) (fun t : ℝ ↦ (x.2 : ℝ) - t)
  left_inv _ := by ext <;> dsimp <;> ring
  right_inv _ := by ext <;> dsimp <;> ring
  measurable_toFun :=
    (measurable_const.sub measurable_fst).prodMk (measurable_const.sub measurable_snd)
  measurable_invFun :=
    (measurable_const.sub measurable_fst).prodMk (measurable_const.sub measurable_snd)

private lemma measurePreserving_shiftReal (x : ℤ × ℤ) :
    MeasurePreserving (shiftRealEquiv x) volume volume := by
  rw [Measure.volume_eq_prod]
  exact (Measure.measurePreserving_sub_left volume (x.1 : ℝ)).prod
    (Measure.measurePreserving_sub_left volume (x.2 : ℝ))

private lemma integrable_shift_invCubeWeight (x : ℤ × ℤ) :
    Integrable fun ξ : ℝ × ℝ ↦ invCubeWeight (shiftRealEquiv x ξ) :=
  ((measurePreserving_shiftReal x).integrable_comp
    measurable_invCubeWeight.aestronglyMeasurable).2 integrable_invCubeWeight

private lemma norm_crescentFactor_le_invCubeWeight (ξ : ℝ × ℝ) (x y z : ℤ × ℤ) :
    ‖crescentFactor ξ x y z‖ ≤
      216 * (1 + l1Dist x y) ^ 2 * (1 + l1Dist y z) * (1 + l1Dist z x) *
        invCubeWeight (shiftRealEquiv x ξ) := by
  rw [invCubeWeight_def, shiftRealEquiv]
  exact (norm_crescentFactor_le ξ x y z).trans_eq (div_eq_mul_inv _ _)

theorem integrable_crescentFactor (x y z : ℤ × ℤ) :
    Integrable fun ξ : ℝ × ℝ ↦ crescentFactor ξ x y z := by
  set C := 216 * (1 + l1Dist x y) ^ 2 * (1 + l1Dist y z) * (1 + l1Dist z x)
  have hC : 0 ≤ C := by
    have := l1Dist_nonneg x y; have := l1Dist_nonneg y z; have := l1Dist_nonneg z x; positivity
  refine ((integrable_shift_invCubeWeight x).const_mul C).mono
    (measurable_crescentFactor x y z).aestronglyMeasurable (Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg hC (invCubeWeight_nonneg _))]
  exact norm_crescentFactor_le_invCubeWeight ξ x y z

private lemma norm_setIntegral_crescentFactor_le_mul (x y z : ℤ × ℤ) (s t : Set (ℝ × ℝ))
    (hst : s ⊆ (shiftRealEquiv x) ⁻¹' t) :
    ‖∫ ξ in s, crescentFactor ξ x y z‖ ≤
      216 * (1 + l1Dist x y) ^ 2 * (1 + l1Dist y z) * (1 + l1Dist z x) *
        ∫ η in t, invCubeWeight η := by
  set C := 216 * (1 + l1Dist x y) ^ 2 * (1 + l1Dist y z) * (1 + l1Dist z x)
  have hC : 0 ≤ C := by
    have := l1Dist_nonneg x y; have := l1Dist_nonneg y z; have := l1Dist_nonneg z x; positivity
  have hint_shift := (integrable_shift_invCubeWeight x).const_mul C
  calc ‖∫ ξ in s, crescentFactor ξ x y z‖
      ≤ ∫ ξ in s, ‖crescentFactor ξ x y z‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ ξ in s, C * invCubeWeight (shiftRealEquiv x ξ) :=
        setIntegral_mono (integrable_crescentFactor x y z).norm.integrableOn
          hint_shift.integrableOn (fun ξ ↦ norm_crescentFactor_le_invCubeWeight ξ x y z)
    _ ≤ ∫ ξ in (shiftRealEquiv x) ⁻¹' t, C * invCubeWeight (shiftRealEquiv x ξ) :=
        setIntegral_mono_set hint_shift.integrableOn
          (Eventually.of_forall fun ξ ↦ mul_nonneg hC (invCubeWeight_nonneg _))
          (Eventually.of_forall hst)
    _ = C * ∫ η in t, invCubeWeight η := by
        rw [integral_const_mul, (measurePreserving_shiftReal x).setIntegral_preimage_emb
          (shiftRealEquiv x).measurableEmbedding invCubeWeight t]

theorem norm_setIntegral_crescentFactor_le (x y z : ℤ × ℤ) (s : Set (ℝ × ℝ)) :
    ‖∫ ξ in s, crescentFactor ξ x y z‖ ≤
      432 * (1 + l1Dist x y) ^ 2 * (1 + l1Dist y z) * (1 + l1Dist z x) := by
  refine (norm_setIntegral_crescentFactor_le_mul x y z s Set.univ fun _ _ ↦ trivial).trans_eq ?_
  rw [setIntegral_univ, integral_invCubeWeight_eq_two]; ring

theorem norm_setIntegral_Icc_crescentFactor_sub_le (x y z : ℤ × ℤ) (R : ℝ)
    (hR : max |(x.1 : ℝ)| |(x.2 : ℝ)| + 1 ≤ R) :
    ‖(∫ ξ : ℝ × ℝ, crescentFactor ξ x y z) -
        ∫ ξ in Set.Icc (-R) R ×ˢ Set.Icc (-R) R, crescentFactor ξ x y z‖ ≤
      864 * (1 + l1Dist x y) ^ 2 * (1 + l1Dist y z) * (1 + l1Dist z x) /
        (R - max |(x.1 : ℝ)| |(x.2 : ℝ)|) := by
  let r : ℝ := max |(x.1 : ℝ)| |(x.2 : ℝ)|
  let S : Set (ℝ × ℝ) := Set.Icc (-R) R ×ˢ Set.Icc (-R) R
  let T : Set (ℝ × ℝ) := Set.Icc (-(R - r)) (R - r) ×ˢ Set.Icc (-(R - r)) (R - r)
  have hsub : (∫ ξ : ℝ × ℝ, crescentFactor ξ x y z) - ∫ ξ in S, crescentFactor ξ x y z =
      ∫ ξ in Sᶜ, crescentFactor ξ x y z :=
    sub_eq_iff_eq_add'.2 (integral_add_compl (measurableSet_Icc.prod measurableSet_Icc)
      (integrable_crescentFactor x y z)).symm
  have hpre : Sᶜ ⊆ (shiftRealEquiv x) ⁻¹' Tᶜ := fun ξ hξ ↦ by
    have hξ' : (ξ.1 < -R ∨ R < ξ.1) ∨ (ξ.2 < -R ∨ R < ξ.2) := by
      simpa only [S, Set.mem_compl_iff, Set.mem_prod, Set.mem_Icc, not_and_or, not_le] using hξ
    have hx1' := abs_le.1 (le_max_left |(x.1 : ℝ)| |(x.2 : ℝ)|)
    have hx2' := abs_le.1 (le_max_right |(x.1 : ℝ)| |(x.2 : ℝ)|)
    change ((x.1 : ℝ) - ξ.1, (x.2 : ℝ) - ξ.2) ∉ T
    simp only [T, Set.mem_prod, Set.mem_Icc, not_and_or, not_le]
    rcases hξ' with (h1 | h1) | (h2 | h2)
    · exact Or.inl (Or.inr (by linarith))
    · exact Or.inl (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))
    · exact Or.inr (Or.inl (by linarith))
  have hC : 0 ≤ 216 * (1 + l1Dist x y) ^ 2 * (1 + l1Dist y z) * (1 + l1Dist z x) := by
    have := l1Dist_nonneg x y; have := l1Dist_nonneg y z; have := l1Dist_nonneg z x; positivity
  rw [hsub]
  calc ‖∫ ξ in Sᶜ, crescentFactor ξ x y z‖
      ≤ 216 * (1 + l1Dist x y) ^ 2 * (1 + l1Dist y z) * (1 + l1Dist z x) *
          ∫ η in Tᶜ, invCubeWeight η := norm_setIntegral_crescentFactor_le_mul x y z Sᶜ Tᶜ hpre
    _ ≤ 216 * (1 + l1Dist x y) ^ 2 * (1 + l1Dist y z) * (1 + l1Dist z x) * (4 / (R - r)) :=
        mul_le_mul_of_nonneg_left (integral_invCubeWeight_compl_Icc_le (by linarith)) hC
    _ = _ := by ring

private def l1Shell (k : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(k : ℤ)) k) ×ˢ (Finset.Icc (-(k : ℤ)) k)).filter fun w ↦ l1Norm w = k

private lemma mem_l1Shell_iff (k : ℕ) (w : ℤ × ℤ) : w ∈ l1Shell k ↔ l1Norm w = k := by
  simp only [l1Shell, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  exact ⟨fun h ↦ h.2, fun hk ↦ ⟨by rw [l1Norm_def] at hk; omega, hk⟩⟩

private lemma l1Shell_pairwiseDisjoint : PairwiseDisjoint (Set.univ : Set ℕ) l1Shell :=
  fun i _ j _ hij ↦ Finset.disjoint_left.2 fun w hi hj ↦
    hij ((mem_l1Shell_iff i w).1 hi ▸ (mem_l1Shell_iff j w).1 hj)

private lemma sum_shell_invCube_le (k : ℕ) :
    ∑ w ∈ l1Shell k, ((1 + (l1Norm w : ℝ)) ^ 3)⁻¹ ≤ 4 / ((k : ℝ) + 1) ^ 2 := by
  let f : ℤ × ℤ → Fin (k + 1) × Bool × Bool := fun w ↦
    (⟨min w.1.natAbs k, Nat.lt_succ_of_le (min_le_right _ _)⟩, decide (0 ≤ w.1), decide (0 ≤ w.2))
  have hinj : Set.InjOn f (l1Shell k) := fun a ha b hb hab ↦ by
    have hka := (mem_l1Shell_iff k a).1 ha; have hkb := (mem_l1Shell_iff k b).1 hb
    rw [l1Norm_def] at hka hkb
    have hfst : a.1.natAbs = b.1.natAbs := by
      simpa [f, min_eq_left (by omega : a.1.natAbs ≤ k), min_eq_left (by omega : b.1.natAbs ≤ k)]
        using congrArg (fun p : Fin (k + 1) × Bool × Bool ↦ p.1.1) hab
    have hs1 : (0 ≤ a.1) ↔ (0 ≤ b.1) := by
      simpa [f] using congrArg (fun p : Fin (k + 1) × Bool × Bool ↦ p.2.1) hab
    have hs2 : (0 ≤ a.2) ↔ (0 ≤ b.2) := by
      simpa [f] using congrArg (fun p : Fin (k + 1) × Bool × Bool ↦ p.2.2) hab
    ext <;> omega
  have hcard : ((l1Shell k).card : ℝ) ≤ 4 * ((k : ℝ) + 1) := by
    have hle : ((l1Shell k).card : ℝ) ≤
        ((Finset.univ : Finset (Fin (k + 1) × Bool × Bool)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card_of_injOn f (fun _ _ ↦ Finset.mem_univ _) hinj
    simpa [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm, mul_assoc] using hle
  rw [Finset.sum_congr rfl (fun w hw ↦ by rw [(mem_l1Shell_iff k w).1 hw]), Finset.sum_const,
    nsmul_eq_mul]
  have hk0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  calc ((l1Shell k).card : ℝ) * ((1 + (k : ℝ)) ^ 3)⁻¹
      ≤ (4 * ((k : ℝ) + 1)) * (((k : ℝ) + 1) ^ 3)⁻¹ := by rw [add_comm (1 : ℝ) (k : ℝ)]; gcongr
    _ = 4 / ((k : ℝ) + 1) ^ 2 := by field_simp [hk0.ne']

private lemma sum_Ico_four_div_sq_le (M n : ℕ) (hM : 1 ≤ M) :
    ∑ k ∈ Finset.Ico M (M + n), (4 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ 4 / (M : ℝ) := by
  have hterm (k : ℕ) (hk : M ≤ k) :
      (4 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ 4 / (k : ℝ) - 4 / ((k : ℝ) + 1) := by
    have hk0 : (0 : ℝ) < k := by exact_mod_cast Nat.lt_of_lt_of_le (by omega) hk
    rw [show 4 / (k : ℝ) - 4 / ((k : ℝ) + 1) = 4 / ((k : ℝ) * ((k : ℝ) + 1)) by
      field_simp [hk0.ne', (show (0 : ℝ) < k + 1 by positivity).ne']; ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have htele : ∑ k ∈ Finset.Ico M (M + n), (4 / (k : ℝ) - 4 / ((k : ℝ) + 1)) =
      4 / (M : ℝ) - 4 / ((M : ℝ) + (n : ℝ)) := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    simpa [Nat.cast_add, add_assoc, Finset.sum_sub_distrib] using
      Finset.sum_range_sub' (fun i : ℕ ↦ (4 : ℝ) / ((M : ℝ) + (i : ℝ))) n
  exact ((Finset.sum_le_sum fun k hk ↦ hterm k (Finset.mem_Ico.1 hk).1).trans_eq htele).trans
    (sub_le_self _ (by positivity))

private lemma sum_finset_invCube_le (s : Finset (ℤ × ℤ)) :
    ∑ w ∈ s, ((1 + (l1Norm w : ℝ)) ^ 3)⁻¹ ≤ 8 := by
  set N := s.sup l1Norm + 1
  have hsub : s ⊆ (Finset.range N).biUnion l1Shell := fun w hw ↦
    Finset.mem_biUnion.2 ⟨l1Norm w, Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup hw)),
      (mem_l1Shell_iff _ w).2 rfl⟩
  calc ∑ w ∈ s, ((1 + (l1Norm w : ℝ)) ^ 3)⁻¹
      ≤ ∑ k ∈ Finset.range N, ∑ w ∈ l1Shell k, ((1 + (l1Norm w : ℝ)) ^ 3)⁻¹ := by
        rw [← Finset.sum_biUnion (l1Shell_pairwiseDisjoint.subset (Set.subset_univ _))]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ ≤ ∑ k ∈ Finset.range N, (4 : ℝ) / ((k : ℝ) + 1) ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ sum_shell_invCube_le k
    _ ≤ 8 := by
        rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_pos _), Finset.sum_range_one]
        have htail := sum_Ico_four_div_sq_le 1 (N - 1) le_rfl
        rw [Nat.add_sub_cancel' (Nat.succ_pos _)] at htail; norm_num at *; linarith

theorem summable_inv_one_add_l1Norm_cube :
    Summable fun w : ℤ × ℤ ↦ ((1 + (l1Norm w : ℝ)) ^ 3)⁻¹ :=
  summable_of_sum_le (fun _ ↦ by positivity) sum_finset_invCube_le

theorem tsum_inv_one_add_l1Norm_cube_le :
    (∑' w : ℤ × ℤ, ((1 + (l1Norm w : ℝ)) ^ 3)⁻¹) ≤ 8 :=
  Real.tsum_le_of_sum_le (fun _ ↦ by positivity) sum_finset_invCube_le

theorem tsum_inv_one_add_l1Norm_cube_tail_le {M : ℕ} (hM : 1 ≤ M) :
    (∑' w : {w : ℤ × ℤ // M ≤ l1Norm w}, ((1 + (l1Norm w.1 : ℝ)) ^ 3)⁻¹) ≤ 4 / (M : ℝ) := by
  refine Real.tsum_le_of_sum_le (fun _ ↦ by positivity) fun s ↦ ?_
  let n := max M (s.sup (fun w ↦ l1Norm w.1) + 1) - M
  have hsub : s.image Subtype.val ⊆ (Finset.Ico M (M + n)).biUnion l1Shell := fun w hw ↦ by
    obtain ⟨u, hmem, rfl⟩ := Finset.mem_image.1 hw
    have hlt := Nat.lt_succ_of_le
      (Finset.le_sup (f := fun v : {w // M ≤ l1Norm w} ↦ l1Norm v.1) hmem)
    exact Finset.mem_biUnion.2 ⟨l1Norm u.1, Finset.mem_Ico.2 ⟨u.2, by dsimp [n]; omega⟩,
      (mem_l1Shell_iff _ u.1).2 rfl⟩
  rw [← Finset.sum_image (f := fun w ↦ ((1 + (l1Norm w : ℝ)) ^ 3)⁻¹)
    fun a _ b _ h ↦ Subtype.ext h]
  calc ∑ w ∈ s.image Subtype.val, ((1 + (l1Norm w : ℝ)) ^ 3)⁻¹
      ≤ ∑ w ∈ (Finset.Ico M (M + n)).biUnion l1Shell, ((1 + (l1Norm w : ℝ)) ^ 3)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = ∑ k ∈ Finset.Ico M (M + n), ∑ w ∈ l1Shell k, ((1 + (l1Norm w : ℝ)) ^ 3)⁻¹ :=
        Finset.sum_biUnion (l1Shell_pairwiseDisjoint.subset (Set.subset_univ _))
    _ ≤ ∑ k ∈ Finset.Ico M (M + n), (4 : ℝ) / ((k : ℝ) + 1) ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ sum_shell_invCube_le k
    _ ≤ 4 / (M : ℝ) := sum_Ico_four_div_sq_le M n hM

theorem volume_real_Icc_prod_Icc (R : ℝ) (hR : 0 ≤ R) :
    volume.real (Set.Icc (-R) R ×ˢ Set.Icc (-R) R) = 4 * R ^ 2 := by
  rw [Measure.real_def, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul,
    ← Measure.real_def, Real.volume_real_Icc, max_eq_left (by linarith)]
  ring

theorem tsum_setIntegral_Icc_invCubeWeight_compl_le {N R₀ : ℕ} (hR₀ : 1 ≤ R₀) :
    Summable (fun x : {x : ℤ × ℤ // N + R₀ ≤ max x.1.natAbs x.2.natAbs} ↦
      ∫ ξ in Set.Icc (-(N : ℝ)) N ×ˢ Set.Icc (-(N : ℝ)) N,
        invCubeWeight ((x.1.1 : ℝ) - ξ.1, (x.1.2 : ℝ) - ξ.2)) ∧
      (∑' x : {x : ℤ × ℤ // N + R₀ ≤ max x.1.natAbs x.2.natAbs},
        ∫ ξ in Set.Icc (-(N : ℝ)) N ×ˢ Set.Icc (-(N : ℝ)) N,
          invCubeWeight ((x.1.1 : ℝ) - ξ.1, (x.1.2 : ℝ) - ξ.2)) ≤
        4 * (N : ℝ) ^ 2 * (108 / (R₀ : ℝ)) := by
  let S := {x : ℤ × ℤ // N + R₀ ≤ max x.1.natAbs x.2.natAbs}
  let B : Set (ℝ × ℝ) := Set.Icc (-(N : ℝ)) N ×ˢ Set.Icc (-(N : ℝ)) N
  let f : S → ℝ × ℝ → ℝ := fun x ξ ↦ invCubeWeight (shiftRealEquiv x.1 ξ)
  have hf_int (x : S) : IntegrableOn (f x) B := (integrable_shift_invCubeWeight x.1).integrableOn
  have hpt (ξ : ℝ × ℝ) (hξ : ξ ∈ B) (F : Finset S) : ∑ x ∈ F, f x ξ ≤ 108 / (R₀ : ℝ) := by
    let k : ℤ × ℤ := (⌊ξ.1⌋, ⌊ξ.2⌋)
    have hfl_le {t : ℝ} (ht : t ∈ Set.Icc (-(N : ℝ)) N) : ⌊t⌋.natAbs ≤ N := by
      have ha' : ⌊t⌋ ≤ N := Int.cast_le.1 ((Int.floor_le t).trans ht.2)
      have hb' : -(N : ℤ) < ⌊t⌋ + 1 :=
        Int.cast_lt.1 (by simpa using ht.1.trans_lt (Int.lt_floor_add_one t))
      omega
    have hk1_le := hfl_le hξ.1; have hk2_le := hfl_le hξ.2
    have hinv_le (x : S) : f x ξ ≤ 27 * ((1 + (l1Norm (x.1 - k) : ℝ)) ^ 3)⁻¹ := by
      have hd (a : ℤ) (t : ℝ) : |(a : ℝ) - (⌊t⌋ : ℝ)| ≤ |(a : ℝ) - t| + 1 := by
        have hfl : |t - (⌊t⌋ : ℝ)| ≤ 1 := by
          rw [abs_of_nonneg (sub_nonneg.2 (Int.floor_le t))]; linarith [Int.lt_floor_add_one t]
        linarith [show |(a : ℝ) - (⌊t⌋ : ℝ)| ≤ |(a : ℝ) - t| + |t - (⌊t⌋ : ℝ)| from
          by rw [← sub_add_sub_cancel (a : ℝ) t (⌊t⌋ : ℝ)]; exact abs_add_le _ _]
      have hl : (l1Norm (x.1 - k) : ℝ) ≤ |(x.1.1 : ℝ) - ξ.1| + |(x.1.2 : ℝ) - ξ.2| + 2 := by
        rw [l1Norm_cast_real, Prod.fst_sub, Prod.snd_sub, Int.cast_sub, Int.cast_sub]
        linarith [hd x.1.1 ξ.1, hd x.1.2 ξ.2]
      have hden0 : 0 < 1 + |(x.1.1 : ℝ) - ξ.1| + |(x.1.2 : ℝ) - ξ.2| := by positivity
      have hpow : (1 + (l1Norm (x.1 - k) : ℝ)) ^ 3 ≤
          27 * (1 + |(x.1.1 : ℝ) - ξ.1| + |(x.1.2 : ℝ) - ξ.2|) ^ 3 := calc
        (1 + (l1Norm (x.1 - k) : ℝ)) ^ 3
            ≤ (3 * (1 + |(x.1.1 : ℝ) - ξ.1| + |(x.1.2 : ℝ) - ξ.2|)) ^ 3 :=
              pow_le_pow_left₀ (by positivity) (by
                have := abs_nonneg ((x.1.1 : ℝ) - ξ.1); have := abs_nonneg ((x.1.2 : ℝ) - ξ.2)
                linarith) 3
        _ = 27 * (1 + |(x.1.1 : ℝ) - ξ.1| + |(x.1.2 : ℝ) - ξ.2|) ^ 3 := by ring
      calc f x ξ = 27 * (27 * (1 + |(x.1.1 : ℝ) - ξ.1| + |(x.1.2 : ℝ) - ξ.2|) ^ 3)⁻¹ := by
            change ((1 + |(x.1.1 : ℝ) - ξ.1| + |(x.1.2 : ℝ) - ξ.2|) ^ 3)⁻¹ = _
            field_simp [hden0.ne']
        _ ≤ 27 * ((1 + (l1Norm (x.1 - k) : ℝ)) ^ 3)⁻¹ := by gcongr
    let g : S → {w : ℤ × ℤ // R₀ ≤ l1Norm w} := fun x ↦ ⟨x.1 - k, by
      have h1 := Int.natAbs_add_le (x.1.1 - k.1) k.1
      have h2 := Int.natAbs_add_le (x.1.2 - k.2) k.2
      have hk1 : k.1.natAbs ≤ N := hk1_le; have hk2 : k.2.natAbs ≤ N := hk2_le
      simp only [sub_add_cancel] at h1 h2
      have hx := x.2; rw [l1Norm_def, Prod.fst_sub, Prod.snd_sub]; omega⟩
    have htail_sum := summable_inv_one_add_l1Norm_cube.subtype (fun w : ℤ × ℤ ↦ R₀ ≤ l1Norm w)
    calc ∑ x ∈ F, f x ξ ≤ 27 * ∑ x ∈ F, ((1 + (l1Norm (g x).1 : ℝ)) ^ 3)⁻¹ := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun x _ ↦ hinv_le x
      _ = 27 * ∑ w ∈ F.image g, ((1 + (l1Norm w.1 : ℝ)) ^ 3)⁻¹ := by
          congr 1; exact (Finset.sum_image (f := fun w : {w : ℤ × ℤ // R₀ ≤ l1Norm w} ↦
            ((1 + (l1Norm w.1 : ℝ)) ^ 3)⁻¹) fun a _ b _ h ↦
              Subtype.ext (sub_left_inj.1 (congrArg Subtype.val h))).symm
      _ ≤ 27 * ∑' w : {w : ℤ × ℤ // R₀ ≤ l1Norm w}, ((1 + (l1Norm w.1 : ℝ)) ^ 3)⁻¹ := by
          gcongr; exact htail_sum.sum_le_tsum (F.image g) fun _ _ ↦ by positivity
      _ ≤ 27 * (4 / (R₀ : ℝ)) := by gcongr; exact tsum_inv_one_add_l1Norm_cube_tail_le hR₀
      _ = 108 / (R₀ : ℝ) := by ring
  have hsum_le (F : Finset S) :
      ∑ x ∈ F, ∫ ξ in B, f x ξ ≤ 4 * (N : ℝ) ^ 2 * (108 / (R₀ : ℝ)) := by
    rw [← integral_finsetSum F fun x _ ↦ hf_int x]
    calc ∫ ξ in B, ∑ x ∈ F, f x ξ ≤ ∫ _ξ in B, (108 / (R₀ : ℝ)) :=
          setIntegral_mono_on (integrable_finsetSum F fun x _ ↦ hf_int x)
            (integrableOn_const (hs := (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne))
            (measurableSet_Icc.prod measurableSet_Icc) fun ξ hξ ↦ hpt ξ hξ F
      _ = 4 * (N : ℝ) ^ 2 * (108 / (R₀ : ℝ)) := by
          rw [setIntegral_const, smul_eq_mul,
            volume_real_Icc_prod_Icc (N : ℝ) (Nat.cast_nonneg N)]
  have hnn : ∀ x : S, 0 ≤ ∫ ξ in B, f x ξ :=
    fun _ ↦ integral_nonneg fun _ ↦ invCubeWeight_nonneg _
  exact ⟨summable_of_sum_le hnn hsum_le, Real.tsum_le_of_sum_le hnn hsum_le⟩

/-! ### 5. The Crescent Identity (`\label{rmk: interger_conductance}`) -/

private def prodSwap (a : ℤ × ℤ) : ℤ × ℤ := (a.2, a.1)

private def det3 (x y z : ℤ × ℤ) : ℤ :=
  (x.1 - z.1) * (z.2 - y.2) - (x.2 - z.2) * (z.1 - y.1)

private def max3 (x y z : ℤ × ℤ) : ℕ :=
  max (max x.1.natAbs x.2.natAbs) (max (max y.1.natAbs y.2.natAbs) (max z.1.natAbs z.2.natAbs))

private lemma le_max3 (x y z : ℤ × ℤ) :
    (|(x.1 : ℝ)| ≤ max3 x y z ∧ |(x.2 : ℝ)| ≤ max3 x y z) ∧
    (|(y.1 : ℝ)| ≤ max3 x y z ∧ |(y.2 : ℝ)| ≤ max3 x y z) ∧
    (|(z.1 : ℝ)| ≤ max3 x y z ∧ |(z.2 : ℝ)| ≤ max3 x y z) := by
  have h (k : ℤ) (hk : k.natAbs ≤ max3 x y z) : |(k : ℝ)| ≤ max3 x y z := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]; exact_mod_cast hk
  refine ⟨⟨h _ ?_, h _ ?_⟩, ⟨h _ ?_, h _ ?_⟩, ⟨h _ ?_, h _ ?_⟩⟩ <;> dsimp [max3] <;> omega

private def regDist (δ : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + δ ^ 2)

private lemma regDist_pos {δ : ℝ} (hδ : 0 < δ) (p : ℝ × ℝ) : 0 < regDist δ p :=
  Real.sqrt_pos.2 (by positivity)

private def imPartReg (δ : ℝ) (a b : ℤ × ℤ) (ξ : ℝ × ℝ) : ℝ :=
  (((a.2 : ℝ) - ξ.2) * ((b.1 : ℝ) - ξ.1) - ((a.1 : ℝ) - ξ.1) * ((b.2 : ℝ) - ξ.2)) /
    (regDist δ ((a.1 : ℝ) - ξ.1, (a.2 : ℝ) - ξ.2) *
      regDist δ ((b.1 : ℝ) - ξ.1, (b.2 : ℝ) - ξ.2))

private lemma abs_imPartReg_le_one (δ : ℝ) (a b : ℤ × ℤ) (ξ : ℝ × ℝ) :
    |imPartReg δ a b ξ| ≤ 1 := by
  set p₁ := (a.1 : ℝ) - ξ.1; set p₂ := (a.2 : ℝ) - ξ.2
  set q₁ := (b.1 : ℝ) - ξ.1; set q₂ := (b.2 : ℝ) - ξ.2
  set ra := regDist δ (p₁, p₂); set rb := regDist δ (q₁, q₂)
  change |(p₂ * q₁ - p₁ * q₂) / (ra * rb)| ≤ 1
  by_cases hden : ra * rb = 0
  · simp [hden]
  · have hpos : 0 < ra * rb :=
      lt_of_le_of_ne (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Ne.symm hden)
    have hsq_a : p₁ ^ 2 + p₂ ^ 2 ≤ ra ^ 2 := by
      have : ra ^ 2 = p₁ ^ 2 + p₂ ^ 2 + δ ^ 2 := Real.sq_sqrt (by positivity)
      linarith [sq_nonneg δ]
    have hsq_b : q₁ ^ 2 + q₂ ^ 2 ≤ rb ^ 2 := by
      have : rb ^ 2 = q₁ ^ 2 + q₂ ^ 2 + δ ^ 2 := Real.sq_sqrt (by positivity)
      linarith [sq_nonneg δ]
    have hcs : (p₂ * q₁ - p₁ * q₂) ^ 2 ≤ (p₁ ^ 2 + p₂ ^ 2) * (q₁ ^ 2 + q₂ ^ 2) := by
      nlinarith [sq_nonneg (p₁ * q₁ + p₂ * q₂)]
    have hsq : (p₂ * q₁ - p₁ * q₂) ^ 2 ≤ (ra * rb) ^ 2 :=
      hcs.trans ((mul_le_mul hsq_a hsq_b (by positivity) (by positivity)).trans_eq
        (mul_pow ra rb 2).symm)
    rw [abs_div, abs_of_pos hpos, div_le_one hpos]
    nlinarith [sq_abs (p₂ * q₁ - p₁ * q₂), abs_nonneg (p₂ * q₁ - p₁ * q₂)]

private lemma imPart_laughlinPhase_eq {a b : ℤ × ℤ} {ξ : ℝ × ℝ}
    (ha : ¬ ((a.1 : ℝ) - ξ.1 = 0 ∧ (a.2 : ℝ) - ξ.2 = 0))
    (hb : ¬ ((b.1 : ℝ) - ξ.1 = 0 ∧ (b.2 : ℝ) - ξ.2 = 0)) :
    (laughlinPhase ξ a * star (laughlinPhase ξ b)).im = imPartReg 0 a b ξ := by
  rw [laughlinPhase_eq_of_ne ξ a ha, laughlinPhase_eq_of_ne ξ b hb]
  simp only [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.star_def]
  simp [Complex.mul_im, imPartReg, regDist]; ring

private def cVec₁Pair (δ : ℝ) (a b : ℤ × ℤ) (u v : ℝ) : ℝ :=
  regDist δ ((b.1 : ℝ) - u, (b.2 : ℝ) - v) *
    ((v - (a.2 : ℝ)) / regDist δ ((a.1 : ℝ) - u, (a.2 : ℝ) - v))

private def cVec₁ (δ : ℝ) (a b : ℤ × ℤ) (u v : ℝ) : ℝ :=
  (1 / 2) * (cVec₁Pair δ a b u v - cVec₁Pair δ b a u v)

private def dcVec₁Pair (δ : ℝ) (a b : ℤ × ℤ) (u v : ℝ) : ℝ :=
  let ra := regDist δ ((a.1 : ℝ) - u, (a.2 : ℝ) - v)
  let rb := regDist δ ((b.1 : ℝ) - u, (b.2 : ℝ) - v)
  ((u - (b.1 : ℝ)) / rb) * ((v - (a.2 : ℝ)) / ra) +
    rb * (-(v - (a.2 : ℝ)) * (u - (a.1 : ℝ)) / ra ^ 3)

private def dcVec₁ (δ : ℝ) (a b : ℤ × ℤ) (u v : ℝ) : ℝ :=
  (1 / 2) * (dcVec₁Pair δ a b u v - dcVec₁Pair δ b a u v)

private lemma hasDerivAt_regDist_fst {δ : ℝ} (hδ : 0 < δ) (a : ℤ × ℤ) (u v : ℝ) :
    HasDerivAt (fun t ↦ regDist δ ((a.1 : ℝ) - t, (a.2 : ℝ) - v))
      ((u - (a.1 : ℝ)) / regDist δ ((a.1 : ℝ) - u, (a.2 : ℝ) - v)) u := by
  have hsub : HasDerivAt (fun t : ℝ ↦ (a.1 : ℝ) - t) (-1) u := by
    simpa using (hasDerivAt_id' u).const_sub (a.1 : ℝ)
  have hsq : HasDerivAt (fun t : ℝ ↦ ((a.1 : ℝ) - t) ^ 2 + ((a.2 : ℝ) - v) ^ 2 + δ ^ 2)
      (-2 * ((a.1 : ℝ) - u)) u :=
    (((hsub.fun_pow 2).add_const (((a.2 : ℝ) - v) ^ 2)).add_const (δ ^ 2)).congr_deriv (by ring)
  have hr := (regDist_pos hδ ((a.1 : ℝ) - u, (a.2 : ℝ) - v)).ne'
  refine (hsq.sqrt (by positivity)).congr_deriv ?_
  change -2 * ((a.1 : ℝ) - u) / (2 * regDist δ ((a.1 : ℝ) - u, (a.2 : ℝ) - v)) = _
  field_simp [hr]; ring

private lemma hasDerivAt_cVec₁ {δ : ℝ} (hδ : 0 < δ) (a b : ℤ × ℤ) (u v : ℝ) :
    HasDerivAt (fun t ↦ cVec₁ δ a b t v) (dcVec₁ δ a b u v) u := by
  have hpair (c₁ c₂ : ℤ × ℤ) :
      HasDerivAt (fun t ↦ cVec₁Pair δ c₁ c₂ t v) (dcVec₁Pair δ c₁ c₂ u v) u := by
    set ra := regDist δ ((c₁.1 : ℝ) - u, (c₁.2 : ℝ) - v)
    have hra : ra ≠ 0 := (regDist_pos hδ _).ne'
    have h_inv : HasDerivAt
        (fun t ↦ (v - (c₁.2 : ℝ)) / regDist δ ((c₁.1 : ℝ) - t, (c₁.2 : ℝ) - v))
        (-(v - (c₁.2 : ℝ)) * (u - (c₁.1 : ℝ)) / ra ^ 3) u := by
      refine ((((hasDerivAt_regDist_fst hδ c₁ u v).inv hra).const_mul
        (v - (c₁.2 : ℝ))).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ by simp [div_eq_mul_inv])).congr_deriv ?_
      change (v - (c₁.2 : ℝ)) * (-((u - (c₁.1 : ℝ)) / ra) / ra ^ 2) = _; field_simp [hra]
    exact (hasDerivAt_regDist_fst hδ c₂ u v).mul h_inv
  exact ((hpair a b).sub (hpair b a)).const_mul (1 / 2)

private lemma dcVec_sub_eq_imPartReg {δ : ℝ} (hδ : 0 < δ) (a b : ℤ × ℤ) (u v : ℝ) :
    dcVec₁ δ a b u v - dcVec₁ δ (prodSwap a) (prodSwap b) v u = imPartReg δ a b (u, v) := by
  have hra := (regDist_pos hδ ((a.1 : ℝ) - u, (a.2 : ℝ) - v)).ne'
  have hrb := (regDist_pos hδ ((b.1 : ℝ) - u, (b.2 : ℝ) - v)).ne'
  have hsw (c : ℤ × ℤ) : regDist δ ((c.2 : ℝ) - v, (c.1 : ℝ) - u) =
      regDist δ ((c.1 : ℝ) - u, (c.2 : ℝ) - v) := by simp only [regDist]; ring_nf
  dsimp only [dcVec₁, dcVec₁Pair, prodSwap, imPartReg]
  rw [hsw a, hsw b]; field_simp [hra, hrb]; ring

private lemma continuous_dcVec₁ {δ : ℝ} (hδ : 0 < δ) (a b : ℤ × ℤ) :
    Continuous fun p : ℝ × ℝ ↦ dcVec₁ δ a b p.1 p.2 := by
  have hreg (c : ℤ × ℤ) : Continuous fun p : ℝ × ℝ ↦
      regDist δ ((c.1 : ℝ) - p.1, (c.2 : ℝ) - p.2) := Real.continuous_sqrt.comp (by fun_prop)
  have hdp (c₁ c₂ : ℤ × ℤ) : Continuous fun p : ℝ × ℝ ↦ dcVec₁Pair δ c₁ c₂ p.1 p.2 :=
    (((continuous_fst.sub continuous_const).div (hreg c₂) fun _ ↦
        (regDist_pos hδ _).ne').mul ((continuous_snd.sub continuous_const).div (hreg c₁) fun _ ↦
        (regDist_pos hδ _).ne')).add
      ((hreg c₂).mul (((continuous_snd.sub continuous_const).neg.mul
        (continuous_fst.sub continuous_const)).div ((hreg c₁).pow 3) fun _ ↦
        pow_ne_zero 3 (regDist_pos hδ _).ne'))
  exact continuous_const.mul ((hdp a b).sub (hdp b a))

private lemma setIntegral_dcVec₁ {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) (a b : ℤ × ℤ) :
    ∫ ξ in Set.Icc (-R) R ×ˢ Set.Icc (-R) R, dcVec₁ δ a b ξ.1 ξ.2 =
      ∫ v in (-R)..R, (cVec₁ δ a b R v - cVec₁ δ a b (-R) v) := by
  have hc := continuous_dcVec₁ hδ a b
  have hi : IntegrableOn (fun p : ℝ × ℝ ↦ dcVec₁ δ a b p.2 p.1)
      (Set.Icc (-R) R ×ˢ Set.Icc (-R) R) :=
    (hc.comp continuous_swap).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [Measure.volume_eq_prod,
    ← setIntegral_prod_swap (Set.Icc (-R) R) (Set.Icc (-R) R) (fun ξ ↦ dcVec₁ δ a b ξ.1 ξ.2),
    setIntegral_prod _ (by simpa [Measure.volume_eq_prod] using hi)]
  dsimp only [Prod.swap]
  have hrow (v : ℝ) :
      ∫ u in Set.Icc (-R) R, dcVec₁ δ a b u v = cVec₁ δ a b R v - cVec₁ δ a b (-R) v := by
    rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le (by linarith)]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hasDerivAt_cVec₁ hδ a b u v)
      ((hc.comp (continuous_id.prodMk continuous_const)).intervalIntegrable (-R) R)
  simp_rw [hrow]
  rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le (by linarith)]

private lemma box_integral_imPartReg {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) (a b : ℤ × ℤ) :
    ∫ ξ in Set.Icc (-R) R ×ˢ Set.Icc (-R) R, imPartReg δ a b ξ =
      (∫ v in (-R)..R, (cVec₁ δ a b R v - cVec₁ δ a b (-R) v)) -
        (∫ u in (-R)..R, (cVec₁ δ (prodSwap a) (prodSwap b) R u -
          cVec₁ δ (prodSwap a) (prodSwap b) (-R) u)) := by
  have hSc : IsCompact (Set.Icc (-R) R ×ˢ Set.Icc (-R) R) := isCompact_Icc.prod isCompact_Icc
  have hi₁ : IntegrableOn (fun p : ℝ × ℝ ↦ dcVec₁ δ a b p.1 p.2)
      (Set.Icc (-R) R ×ˢ Set.Icc (-R) R) :=
    (continuous_dcVec₁ hδ a b).continuousOn.integrableOn_compact hSc
  have hi₂ : IntegrableOn (fun p : ℝ × ℝ ↦ dcVec₁ δ (prodSwap a) (prodSwap b) p.2 p.1)
      (Set.Icc (-R) R ×ˢ Set.Icc (-R) R) :=
    ((continuous_dcVec₁ hδ (prodSwap a) (prodSwap b)).comp
      continuous_swap).continuousOn.integrableOn_compact hSc
  have him : (fun ξ : ℝ × ℝ ↦ imPartReg δ a b ξ) =
      fun ξ ↦ dcVec₁ δ a b ξ.1 ξ.2 - dcVec₁ δ (prodSwap a) (prodSwap b) ξ.2 ξ.1 :=
    funext fun ⟨u, v⟩ ↦ (dcVec_sub_eq_imPartReg hδ a b u v).symm
  have h2 : ∫ ξ in Set.Icc (-R) R ×ˢ Set.Icc (-R) R,
        dcVec₁ δ (prodSwap a) (prodSwap b) ξ.2 ξ.1 =
      ∫ u in (-R)..R,
        (cVec₁ δ (prodSwap a) (prodSwap b) R u - cVec₁ δ (prodSwap a) (prodSwap b) (-R) u) := by
    have hsw : ∫ ξ in Set.Icc (-R) R ×ˢ Set.Icc (-R) R,
          dcVec₁ δ (prodSwap a) (prodSwap b) ξ.2 ξ.1 =
        ∫ ξ in Set.Icc (-R) R ×ˢ Set.Icc (-R) R,
          dcVec₁ δ (prodSwap a) (prodSwap b) ξ.1 ξ.2 := by
      rw [Measure.volume_eq_prod]
      exact setIntegral_prod_swap (Set.Icc (-R) R) (Set.Icc (-R) R)
        (fun ξ ↦ dcVec₁ δ (prodSwap a) (prodSwap b) ξ.1 ξ.2)
    exact hsw.trans (setIntegral_dcVec₁ hδ hR (prodSwap a) (prodSwap b))
  rw [him, integral_sub hi₁ hi₂, setIntegral_dcVec₁ hδ hR a b, h2]

private lemma regDist_boundary_bounds {c : ℤ × ℤ} {M : ℕ}
    (hc : |(c.1 : ℝ)| ≤ M ∧ |(c.2 : ℝ)| ≤ M) {R u v d : ℝ} (hR : (M : ℝ) + 2 ≤ R)
    (hu : u = R ∨ u = -R) (hv : |v| ≤ R) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    2 ≤ regDist d ((c.1 : ℝ) - u, (c.2 : ℝ) - v) ∧
      regDist d ((c.1 : ℝ) - u, (c.2 : ℝ) - v) ≤ 3 * R + 1 := by
  have hRpos : 0 < R := by linarith [Nat.cast_nonneg (α := ℝ) M]
  have hfar : 2 ≤ |(c.1 : ℝ) - u| := by
    rcases hu with rfl | rfl <;> have := abs_le.1 hc.1
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  have hlow : (2 : ℝ) ^ 2 ≤ ((c.1 : ℝ) - u) ^ 2 + ((c.2 : ℝ) - v) ^ 2 + d ^ 2 := by
    have : 4 ≤ ((c.1 : ℝ) - u) ^ 2 := by nlinarith [sq_abs ((c.1 : ℝ) - u)]
    linarith [sq_nonneg ((c.2 : ℝ) - v), sq_nonneg d]
  have huR : |u| ≤ R := by rcases hu with rfl | rfl <;> simp [abs_of_pos hRpos]
  have h1 : |(c.1 : ℝ) - u| ≤ 2 * R := by linarith [abs_sub (c.1 : ℝ) u, hc.1]
  have h2 : |(c.2 : ℝ) - v| ≤ 2 * R := by linarith [abs_sub (c.2 : ℝ) v, hc.2]
  have hs1 : ((c.1 : ℝ) - u) ^ 2 ≤ (2 * R) ^ 2 := by
    rw [← sq_abs ((c.1 : ℝ) - u)]; nlinarith [abs_nonneg ((c.1 : ℝ) - u)]
  have hs2 : ((c.2 : ℝ) - v) ^ 2 ≤ (2 * R) ^ 2 := by
    rw [← sq_abs ((c.2 : ℝ) - v)]; nlinarith [abs_nonneg ((c.2 : ℝ) - v)]
  have hds : d ^ 2 ≤ 1 := by nlinarith
  exact ⟨Real.le_sqrt_of_sq_le hlow,
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_nonneg R]⟩⟩

private lemma intervalIntegrable_cVec₁_zero {a b : ℤ × ℤ} {M : ℕ}
    (ha : |(a.1 : ℝ)| ≤ M ∧ |(a.2 : ℝ)| ≤ M) (hb : |(b.1 : ℝ)| ≤ M ∧ |(b.2 : ℝ)| ≤ M)
    {R : ℝ} (hR : (M : ℝ) + 2 ≤ R) :
    IntervalIntegrable (fun v : ℝ ↦ cVec₁ 0 a b R v - cVec₁ 0 a b (-R) v) volume (-R) R := by
  have hside (s : ℝ) (hs : s = R ∨ s = -R) :
      IntervalIntegrable (fun v : ℝ ↦ cVec₁ 0 a b s v) volume (-R) R := by
    have hc_reg (c : ℤ × ℤ) : Continuous fun v : ℝ ↦
        regDist 0 ((c.1 : ℝ) - s, (c.2 : ℝ) - v) := Real.continuous_sqrt.comp (by fun_prop)
    have hp (c₁ c₂ : ℤ × ℤ) (hc₁ : |(c₁.1 : ℝ)| ≤ M ∧ |(c₁.2 : ℝ)| ≤ M) :
        ContinuousOn (fun v : ℝ ↦ cVec₁Pair 0 c₁ c₂ s v) (Set.Icc (-R) R) :=
      (hc_reg c₂).continuousOn.mul ((continuous_id.sub continuous_const).continuousOn.div
        (hc_reg c₁).continuousOn fun v hv ↦ by
          linarith [(regDist_boundary_bounds hc₁ hR hs (abs_le.2 hv) le_rfl zero_le_one).1])
    exact (continuousOn_const.mul ((hp a b ha).sub (hp b a hb))).intervalIntegrable_of_Icc
      (by linarith [Nat.cast_nonneg (α := ℝ) M])
  exact (hside R (Or.inl rfl)).sub (hside (-R) (Or.inr rfl))

private lemma tendsto_boundary_cVec₁ {a b : ℤ × ℤ} {M : ℕ}
    (ha : |(a.1 : ℝ)| ≤ M ∧ |(a.2 : ℝ)| ≤ M) (hb : |(b.1 : ℝ)| ≤ M ∧ |(b.2 : ℝ)| ≤ M)
    {R : ℝ} (hR : (M : ℝ) + 2 ≤ R) :
    Tendsto (fun n : ℕ ↦
        ∫ v in (-R)..R, (cVec₁ ((n : ℝ) + 1)⁻¹ a b R v - cVec₁ ((n : ℝ) + 1)⁻¹ a b (-R) v))
      atTop (𝓝 (∫ v in (-R)..R, (cVec₁ 0 a b R v - cVec₁ 0 a b (-R) v))) := by
  have hRpos : 0 < R := by linarith [Nat.cast_nonneg (α := ℝ) M]
  let δ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hδ_pos (n : ℕ) : 0 < δ n := by positivity
  have hδ_le1 (n : ℕ) : δ n ≤ 1 := (inv_le_one₀ (by positivity)).2 (by linarith)
  have hδ_tend : Tendsto δ atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.congr fun _ ↦ one_div _
  simp_rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
  have hc_bd (s : ℝ) (hs : s = R ∨ s = -R) (v : ℝ) (hv : v ∈ Set.Icc (-R) R) (d : ℝ)
      (hd0 : 0 ≤ d) (hd1 : d ≤ 1) : |cVec₁ d a b s v| ≤ 2 * R * (3 * R + 1) := by
    have hvR : |v| ≤ R := abs_le.2 hv
    have hpa := regDist_boundary_bounds ha hR hs hvR hd0 hd1
    have hpb := regDist_boundary_bounds hb hR hs hvR hd0 hd1
    have hpair (c₁ c₂ : ℤ × ℤ) (hc₁ : |(c₁.1 : ℝ)| ≤ M ∧ |(c₁.2 : ℝ)| ≤ M)
        (hp₁ : 2 ≤ regDist d ((c₁.1 : ℝ) - s, (c₁.2 : ℝ) - v))
        (hp₂ : regDist d ((c₂.1 : ℝ) - s, (c₂.2 : ℝ) - v) ≤ 3 * R + 1) :
        |cVec₁Pair d c₁ c₂ s v| ≤ 2 * R * (3 * R + 1) := by
      have hv1 : |v - (c₁.2 : ℝ)| ≤ 2 * R := by
        have : |(c₁.2 : ℝ)| ≤ R := hc₁.2.trans (by linarith); linarith [abs_sub v (c₁.2 : ℝ)]
      have hden1 : 1 ≤ regDist d ((c₁.1 : ℝ) - s, (c₁.2 : ℝ) - v) := by linarith
      dsimp only [cVec₁Pair, regDist] at hp₂ hden1 ⊢
      rw [abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _),
        abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (mul_le_mul hp₂ ((div_le_self (abs_nonneg _) hden1).trans hv1)
        (by positivity) (by positivity)).trans_eq (by ring)
    rw [cVec₁, abs_mul, abs_of_nonneg (by norm_num)]
    linarith [abs_sub (cVec₁Pair d a b s v) (cVec₁Pair d b a s v),
      hpair a b ha hpa.1 hpb.2, hpair b a hb hpb.1 hpa.2]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ 4 * R * (3 * R + 1)) (fun n ↦ ?_)
    (integrableOn_const (hs := (Real.volume_Ioc ▸ ENNReal.ofReal_lt_top).ne))
    (fun n ↦ (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun v hv ↦ ?_)) ?_
  · refine Continuous.aestronglyMeasurable ?_
    have hreg (c : ℤ × ℤ) (s : ℝ) : Continuous fun v : ℝ ↦
        regDist (δ n) ((c.1 : ℝ) - s, (c.2 : ℝ) - v) := Real.continuous_sqrt.comp (by fun_prop)
    have hcp (c₁ c₂ : ℤ × ℤ) (s : ℝ) : Continuous fun v : ℝ ↦ cVec₁Pair (δ n) c₁ c₂ s v :=
      (hreg c₂ s).mul ((continuous_id.sub continuous_const).div (hreg c₁ s) fun _ ↦
        (regDist_pos (hδ_pos n) _).ne')
    exact (continuous_const.mul ((hcp a b R).sub (hcp b a R))).sub
      (continuous_const.mul ((hcp a b (-R)).sub (hcp b a (-R))))
  · rw [Real.norm_eq_abs]
    linarith [abs_sub (cVec₁ (δ n) a b R v) (cVec₁ (δ n) a b (-R) v),
      hc_bd R (Or.inl rfl) v (Set.Ioc_subset_Icc_self hv) (δ n) (hδ_pos n).le (hδ_le1 n),
      hc_bd (-R) (Or.inr rfl) v (Set.Ioc_subset_Icc_self hv) (δ n) (hδ_pos n).le (hδ_le1 n)]
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun v hv ↦ ?_)
    have hvR : |v| ≤ R := abs_le.2 (Set.Ioc_subset_Icc_self hv)
    have hreg_tend (c : ℤ × ℤ) (s : ℝ) :
        Tendsto (fun n ↦ regDist (δ n) ((c.1 : ℝ) - s, (c.2 : ℝ) - v))
          atTop (𝓝 (regDist 0 ((c.1 : ℝ) - s, (c.2 : ℝ) - v))) :=
      (Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.add (hδ_tend.pow 2))
    have hpair_tend (c₁ c₂ : ℤ × ℤ) (hc₁ : |(c₁.1 : ℝ)| ≤ M ∧ |(c₁.2 : ℝ)| ≤ M)
        (s : ℝ) (hs : s = R ∨ s = -R) :
        Tendsto (fun n ↦ cVec₁Pair (δ n) c₁ c₂ s v) atTop (𝓝 (cVec₁Pair 0 c₁ c₂ s v)) :=
      (hreg_tend c₂ s).mul (tendsto_const_nhds.div (hreg_tend c₁ s)
        (by linarith [(regDist_boundary_bounds hc₁ hR hs hvR le_rfl zero_le_one).1]))
    have hside (s : ℝ) (hs : s = R ∨ s = -R) :
        Tendsto (fun n ↦ cVec₁ (δ n) a b s v) atTop (𝓝 (cVec₁ 0 a b s v)) :=
      tendsto_const_nhds.mul ((hpair_tend a b ha s hs).sub (hpair_tend b a hb s hs))
    exact (hside R (Or.inl rfl)).sub (hside (-R) (Or.inr rfl))

private lemma box_integral_imPart {a b : ℤ × ℤ} {M : ℕ}
    (ha : |(a.1 : ℝ)| ≤ M ∧ |(a.2 : ℝ)| ≤ M) (hb : |(b.1 : ℝ)| ≤ M ∧ |(b.2 : ℝ)| ≤ M)
    {R : ℝ} (hR : (M : ℝ) + 2 ≤ R) :
    ∫ ξ in Set.Icc (-R) R ×ˢ Set.Icc (-R) R, (laughlinPhase ξ a * star (laughlinPhase ξ b)).im =
      (∫ v in (-R)..R, (cVec₁ 0 a b R v - cVec₁ 0 a b (-R) v)) -
        (∫ u in (-R)..R, (cVec₁ 0 (prodSwap a) (prodSwap b) R u -
          cVec₁ 0 (prodSwap a) (prodSwap b) (-R) u)) := by
  have hRpos : 0 < R := by linarith [Nat.cast_nonneg (α := ℝ) M]
  let S : Set (ℝ × ℝ) := Set.Icc (-R) R ×ˢ Set.Icc (-R) R
  let δ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hδ_tend : Tendsto δ atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.congr fun _ ↦ one_div _
  have hne (c : ℤ × ℤ) : ∀ᵐ ξ : ℝ × ℝ, ¬ ((c.1 : ℝ) - ξ.1 = 0 ∧ (c.2 : ℝ) - ξ.2 = 0) := by
    have hsing : volume ({((c.1 : ℝ), (c.2 : ℝ))} : Set (ℝ × ℝ)) = 0 := by
      rw [Measure.volume_eq_prod, ← Set.singleton_prod_singleton, Measure.prod_prod,
        Real.volume_singleton, zero_mul]
    exact Filter.Eventually.mono (compl_mem_ae_iff.2 hsing) fun ξ hξ ⟨h1, h2⟩ ↦
      hξ (Prod.ext (by linarith) (by linarith))
  have hLHS : Tendsto (fun n : ℕ ↦ ∫ ξ in S, imPartReg (δ n) a b ξ) atTop
      (𝓝 (∫ ξ in S, (laughlinPhase ξ a * star (laughlinPhase ξ b)).im)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1) (fun n ↦ ?_)
      (integrableOn_const (hs := (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne))
      (fun n ↦ Eventually.of_forall fun ξ ↦ ?_) ?_
    · refine Continuous.aestronglyMeasurable ?_
      have hreg (c : ℤ × ℤ) : Continuous fun ξ : ℝ × ℝ ↦
          regDist (δ n) ((c.1 : ℝ) - ξ.1, (c.2 : ℝ) - ξ.2) :=
        Real.continuous_sqrt.comp (by fun_prop)
      exact (((continuous_const.sub continuous_snd).mul (continuous_const.sub continuous_fst)).sub
        ((continuous_const.sub continuous_fst).mul (continuous_const.sub continuous_snd))).div
        ((hreg a).mul (hreg b)) fun ξ ↦ mul_ne_zero (regDist_pos (by positivity) _).ne'
          (regDist_pos (by positivity) _).ne'
    · simpa only [Real.norm_eq_abs] using abs_imPartReg_le_one (δ n) a b ξ
    · refine (ae_restrict_of_ae ((hne a).and (hne b))).mono fun ξ ⟨hxa, hxb⟩ ↦ ?_
      rw [imPart_laughlinPhase_eq hxa hxb]
      have hreg_tend (c : ℤ × ℤ) :
          Tendsto (fun n ↦ regDist (δ n) ((c.1 : ℝ) - ξ.1, (c.2 : ℝ) - ξ.2))
            atTop (𝓝 (regDist 0 ((c.1 : ℝ) - ξ.1, (c.2 : ℝ) - ξ.2))) :=
        (Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.add (hδ_tend.pow 2))
      have hpos_r (p : ℝ × ℝ) (hp : ¬ (p.1 = 0 ∧ p.2 = 0)) : 0 < regDist 0 p := by
        simpa [regDist] using phaseOfVec_denom_pos hp
      exact tendsto_const_nhds.div ((hreg_tend a).mul (hreg_tend b))
        (mul_ne_zero (hpos_r _ hxa).ne' (hpos_r _ hxb).ne')
  exact tendsto_nhds_unique (hLHS.congr fun n ↦ box_integral_imPartReg (by positivity) hRpos a b)
    ((tendsto_boundary_cVec₁ ha hb hR).sub (tendsto_boundary_cVec₁
      (a := prodSwap a) (b := prodSwap b) ⟨ha.2, ha.1⟩ ⟨hb.2, hb.1⟩ hR))

private lemma abs_inv_sqrt_one_add_sub_linear_le {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |(Real.sqrt (1 + t))⁻¹ - (1 - t / 2)| ≤ 2 * t ^ 2 := by
  have h1t : (1 / 2 : ℝ) ≤ 1 + t := by linarith [(abs_le.1 ht).1]
  have hrt : (1 / 2 : ℝ) ≤ Real.sqrt (1 + t) := Real.le_sqrt_of_sq_le (by linarith)
  have hq : (3 / 4 : ℝ) ≤ 1 - t / 2 := by linarith [(abs_le.1 ht).2]
  have hden : (1 / 2 : ℝ) ≤ Real.sqrt (1 + t) * (1 + (1 - t / 2) * Real.sqrt (1 + t)) :=
    (mul_le_mul hrt (by nlinarith [Real.sqrt_nonneg (1 + t)]) zero_le_one (by linarith)).trans_eq'
      (by ring)
  have hfac : (Real.sqrt (1 + t))⁻¹ - (1 - t / 2) =
      (t ^ 2 * (3 - t) / 4) / (Real.sqrt (1 + t) * (1 + (1 - t / 2) * Real.sqrt (1 + t))) := by
    have h1 : Real.sqrt (1 + t) ≠ 0 := by linarith
    have h2 : 1 + (1 - t / 2) * Real.sqrt (1 + t) ≠ 0 := by nlinarith [Real.sqrt_nonneg (1 + t)]
    rw [eq_div_iff (mul_ne_zero h1 h2)]
    calc ((Real.sqrt (1 + t))⁻¹ - (1 - t / 2)) *
          (Real.sqrt (1 + t) * (1 + (1 - t / 2) * Real.sqrt (1 + t)))
        = 1 - (1 - t / 2) ^ 2 * Real.sqrt (1 + t) ^ 2 := by
          linear_combination (1 + (1 - t / 2) * Real.sqrt (1 + t)) * inv_mul_cancel₀ h1
      _ = t ^ 2 * (3 - t) / 4 := by rw [Real.sq_sqrt (by linarith)]; ring
  have h3t : |3 - t| ≤ 4 := by rw [abs_of_pos (by linarith)]; linarith [(abs_le.1 ht).1]
  have hnum : |t ^ 2 * (3 - t) / 4| ≤ t ^ 2 := by
    rw [abs_div, abs_mul, abs_sq, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3t (sq_nonneg t))
      (by norm_num)).trans_eq (by ring)
  rw [hfac, abs_div,
    abs_of_pos (show 0 < Real.sqrt (1 + t) * (1 + (1 - t / 2) * Real.sqrt (1 + t)) by linarith)]
  exact (div_le_div₀ (sq_nonneg t) hnum (by norm_num) hden).trans_eq (by ring)

private def ptShift (a : ℤ × ℤ) (u v : ℝ) : ℝ :=
  -2 * ((a.1 : ℝ) * u + (a.2 : ℝ) * v) + ((a.1 : ℝ) ^ 2 + (a.2 : ℝ) ^ 2)

private lemma abs_ptShift_le {a : ℤ × ℤ} {M : ℕ} (ha : |(a.1 : ℝ)| ≤ M ∧ |(a.2 : ℝ)| ≤ M)
    {u v : ℝ} (hr : 32 * ((M : ℝ) + 1) ≤ Real.sqrt (u ^ 2 + v ^ 2)) :
    |ptShift a u v| ≤ 6 * ((M : ℝ) + 1) * Real.sqrt (u ^ 2 + v ^ 2) := by
  set r := Real.sqrt (u ^ 2 + v ^ 2)
  have hu : |u| ≤ r := Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith [sq_nonneg v])
  have hv : |v| ≤ r := Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith [sq_nonneg u])
  have h1 : |(a.1 : ℝ) * u + (a.2 : ℝ) * v| ≤ 2 * ((M : ℝ) + 1) * r := by
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul]
    nlinarith [abs_nonneg (a.1 : ℝ), abs_nonneg (a.2 : ℝ), ha.1, ha.2, hu, hv]
  have h2 : |(a.1 : ℝ) ^ 2 + (a.2 : ℝ) ^ 2| ≤ 2 * ((M : ℝ) + 1) * r := by
    have s1 : (a.1 : ℝ) ^ 2 ≤ ((M : ℝ) + 1) ^ 2 := by
      rw [← sq_abs (a.1 : ℝ)]; gcongr; linarith [ha.1]
    have s2 : (a.2 : ℝ) ^ 2 ≤ ((M : ℝ) + 1) ^ 2 := by
      rw [← sq_abs (a.2 : ℝ)]; gcongr; linarith [ha.2]
    rw [abs_of_nonneg (by positivity)]; nlinarith
  exact (abs_add_le _ _).trans
    (by rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)

private def cVec₁LinApprox (a b : ℤ × ℤ) (u v : ℝ) : ℝ :=
  let r2 := u ^ 2 + v ^ 2; let A := ptShift a u v; let B := ptShift b u v
  (1 / 2) * (((r2 + B) * (v - (a.2 : ℝ)) - (r2 + A) * (v - (b.2 : ℝ))) / r2) *
    (1 - (A + B) / (2 * r2))

private def cVec₁Rem (a b : ℤ × ℤ) (u v : ℝ) : ℝ :=
  let r2 := u ^ 2 + v ^ 2; let A := ptShift a u v; let B := ptShift b u v
  let A₀ := (a.1 : ℝ) ^ 2 + (a.2 : ℝ) ^ 2; let B₀ := (b.1 : ℝ) ^ 2 + (b.2 : ℝ) ^ 2
  ((A₀ * (b.2 : ℝ) - B₀ * (a.2 : ℝ)) / 2 - ((b.2 : ℝ) - (a.2 : ℝ)) * (A₀ + B₀) / 4) / r2 -
    ((A * (b.2 : ℝ) - B * (a.2 : ℝ)) * (A + B) / 4) / r2 ^ 2

private lemma abs_cVec₁_sub_linApprox_le {a b : ℤ × ℤ} {M : ℕ}
    (ha : |(a.1 : ℝ)| ≤ M ∧ |(a.2 : ℝ)| ≤ M) (hb : |(b.1 : ℝ)| ≤ M ∧ |(b.2 : ℝ)| ≤ M)
    {R u v : ℝ} (hR : 32 * ((M : ℝ) + 1) ≤ R) (hu : u = R ∨ u = -R) (hv : |v| ≤ R) :
    |cVec₁ 0 a b u v - cVec₁LinApprox a b u v| ≤ 4000 * ((M : ℝ) + 1) ^ 3 / (R ^ 2 + v ^ 2) := by
  set r := Real.sqrt (u ^ 2 + v ^ 2); set K := (M : ℝ) + 1
  have hu2 : u ^ 2 = R ^ 2 := by rcases hu with rfl | rfl <;> ring
  have hr2 : r ^ 2 = R ^ 2 + v ^ 2 := by rw [← hu2]; exact Real.sq_sqrt (by positivity)
  have hR0 : 0 ≤ R := by linarith [Nat.cast_nonneg (α := ℝ) M]
  have hRr : R ≤ r := Real.le_sqrt_of_sq_le (by rw [hu2]; linarith [sq_nonneg v])
  have hr_bd : 32 * K ≤ r := hR.trans hRr
  have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr_bd
  have hr2_eq : u ^ 2 + v ^ 2 = r ^ 2 := by rw [hr2, hu2]
  have hM1 : (1 : ℝ) ≤ K := by linarith [Nat.cast_nonneg (α := ℝ) M]
  set A := ptShift a u v; set B := ptShift b u v; set T := (A + B) / r ^ 2 + A * B / r ^ 4
  have hA_bd := abs_ptShift_le ha hr_bd; have hB_bd := abs_ptShift_le hb hr_bd
  have hAB_prod : |A| * |B| ≤ 36 * K ^ 2 * r ^ 2 :=
    (mul_le_mul hA_bd hB_bd (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hT_le : |T| ≤ 14 * K / r := by
    have h1 : |A + B| / r ^ 2 ≤ 12 * K / r := by
      rw [div_le_div_iff₀ (by positivity) hr_pos]
      exact (mul_le_mul_of_nonneg_right (abs_add_le A B) hr_pos.le).trans (by nlinarith)
    have h2 : |A * B| / r ^ 4 ≤ 2 * K / r := by
      rw [div_le_div_iff₀ (by positivity) hr_pos, abs_mul]
      calc |A| * |B| * r ≤ 36 * K * K * r ^ 3 := by nlinarith [pow_nonneg hr_pos.le 3]
        _ ≤ 36 * K * (r / 32) * r ^ 3 := by gcongr; linarith
        _ ≤ 2 * K * r ^ 4 := by nlinarith [pow_nonneg hr_pos.le 4]
    calc |T| ≤ |(A + B) / r ^ 2| + |A * B / r ^ 4| := abs_add_le _ _
      _ = |A + B| / r ^ 2 + |A * B| / r ^ 4 := by
          rw [abs_div, abs_div, abs_of_pos (pow_pos hr_pos 2), abs_of_pos (pow_pos hr_pos 4)]
      _ ≤ 14 * K / r := (add_le_add h1 h2).trans_eq (by ring)
  have hT_half : |T| ≤ 1 / 2 := hT_le.trans ((div_le_iff₀ hr_pos).2 (by linarith))
  have hreg_sq (c : ℤ × ℤ) :
      regDist 0 ((c.1 : ℝ) - u, (c.2 : ℝ) - v) ^ 2 = r ^ 2 + ptShift c u v := by
    dsimp only [regDist, ptShift]
    rw [zero_pow two_ne_zero, add_zero, Real.sq_sqrt (by positivity), ← hr2_eq]; ring
  have hreg_pos {c : ℤ × ℤ} (hc : |ptShift c u v| ≤ 6 * K * r) :
      0 < regDist 0 ((c.1 : ℝ) - u, (c.2 : ℝ) - v) := by
    have h1 : |ptShift c u v| ≤ (3 / 16) * r ^ 2 := by nlinarith [abs_le.1 hc]
    dsimp only [regDist]; rw [zero_pow two_ne_zero, add_zero]; refine Real.sqrt_pos.2 ?_
    have h2 : ((c.1 : ℝ) - u) ^ 2 + ((c.2 : ℝ) - v) ^ 2 = r ^ 2 + ptShift c u v := by
      rw [← hr2_eq]; dsimp [ptShift]; ring
    linarith [abs_le.1 h1, sq_pos_of_pos hr_pos]
  have hra_pos := hreg_pos hA_bd; have hrb_pos := hreg_pos hB_bd
  have h1T : 0 < 1 + T := by linarith [(abs_le.1 hT_half).1]
  have hprod_rt : regDist 0 ((a.1 : ℝ) - u, (a.2 : ℝ) - v) *
      regDist 0 ((b.1 : ℝ) - u, (b.2 : ℝ) - v) = r ^ 2 * Real.sqrt (1 + T) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
    rw [mul_pow, hreg_sq a, hreg_sq b, mul_pow, Real.sq_sqrt h1T.le]
    change (r ^ 2 + A) * (r ^ 2 + B) = (r ^ 2) ^ 2 * (1 + ((A + B) / r ^ 2 + A * B / r ^ 4))
    field_simp [hr_pos.ne']; ring
  set num := (r ^ 2 + B) * (v - (a.2 : ℝ)) - (r ^ 2 + A) * (v - (b.2 : ℝ))
  have hc_eq : cVec₁ 0 a b u v = (1 / 2) * (num / r ^ 2) * (Real.sqrt (1 + T))⁻¹ := by
    have hnum_alg : regDist 0 ((b.1 : ℝ) - u, (b.2 : ℝ) - v) ^ 2 * (v - (a.2 : ℝ)) -
        regDist 0 ((a.1 : ℝ) - u, (a.2 : ℝ) - v) ^ 2 * (v - (b.2 : ℝ)) = num := by
      rw [hreg_sq a, hreg_sq b]
    calc cVec₁ 0 a b u v
        = (1 / 2) * (num / (regDist 0 ((a.1 : ℝ) - u, (a.2 : ℝ) - v) *
            regDist 0 ((b.1 : ℝ) - u, (b.2 : ℝ) - v))) := by
          dsimp only [cVec₁, cVec₁Pair]; rw [← hnum_alg]; field_simp [hra_pos.ne', hrb_pos.ne']
      _ = (1 / 2) * (num / r ^ 2) * (Real.sqrt (1 + T))⁻¹ := by rw [hprod_rt]; ring
  have hnum_bd : |num / r ^ 2| ≤ 15 * K := by
    have hnum_eq : num = r ^ 2 * ((b.2 : ℝ) - (a.2 : ℝ)) + (B - A) * v +
        (A * (b.2 : ℝ) - B * (a.2 : ℝ)) := by dsimp [num]; ring
    have h1 : |r ^ 2 * ((b.2 : ℝ) - (a.2 : ℝ))| ≤ 2 * K * r ^ 2 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < r ^ 2), mul_comm (r ^ 2)]
      gcongr; linarith [abs_sub (b.2 : ℝ) (a.2 : ℝ), ha.2, hb.2]
    have h2 : |(B - A) * v| ≤ 12 * K * r ^ 2 := by
      rw [abs_mul]
      calc |B - A| * |v| ≤ (|B| + |A|) * R := by gcongr; exact abs_sub B A
        _ ≤ (6 * K * r + 6 * K * r) * r := by gcongr
        _ = 12 * K * r ^ 2 := by ring
    have h3 : |A * (b.2 : ℝ) - B * (a.2 : ℝ)| ≤ K * r ^ 2 := by
      have hr12 : 12 * K ≤ r := by linarith
      calc |A * (b.2 : ℝ) - B * (a.2 : ℝ)| ≤ |A| * |(b.2 : ℝ)| + |B| * |(a.2 : ℝ)| := by
            simpa [abs_mul] using abs_sub (A * (b.2 : ℝ)) (B * (a.2 : ℝ))
        _ ≤ (6 * K * r) * K + (6 * K * r) * K := by gcongr <;> linarith [ha.2, hb.2]
        _ = K * (12 * K) * r := by ring
        _ ≤ K * r * r := by gcongr
        _ = K * r ^ 2 := by ring
    rw [abs_div, abs_of_pos (by positivity : 0 < r ^ 2), div_le_iff₀ (by positivity), hnum_eq]
    exact (abs_add_three _ _ _).trans (by linarith)
  have hdiff_eq : cVec₁ 0 a b u v - cVec₁LinApprox a b u v = (1 / 2) * (num / r ^ 2) *
      (((Real.sqrt (1 + T))⁻¹ - (1 - T / 2)) - (A * B) / (2 * r ^ 4)) := by
    rw [hc_eq]; dsimp only [cVec₁LinApprox, num, A, B, T]; rw [hr2_eq]; ring
  have herr_bd : |((Real.sqrt (1 + T))⁻¹ - (1 - T / 2)) - (A * B) / (2 * r ^ 4)| ≤
      410 * K ^ 2 / r ^ 2 := by
    have hT2 : 2 * T ^ 2 ≤ 392 * K ^ 2 / r ^ 2 := by
      calc 2 * T ^ 2 = 2 * |T| ^ 2 := by rw [sq_abs]
        _ ≤ 2 * (14 * K / r) ^ 2 := by gcongr
        _ = 392 * K ^ 2 / r ^ 2 := by ring
    have hAB4 : |(A * B) / (2 * r ^ 4)| ≤ 18 * K ^ 2 / r ^ 2 := by
      rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * r ^ 4)]
      calc |A| * |B| / (2 * r ^ 4) ≤ (36 * K ^ 2 * r ^ 2) / (2 * r ^ 4) := by gcongr
        _ = 18 * K ^ 2 / r ^ 2 := by field_simp [hr_pos.ne']; ring
    exact (abs_sub _ _).trans
      ((add_le_add ((abs_inv_sqrt_one_add_sub_linear_le hT_half).trans hT2) hAB4).trans_eq
        (by ring))
  rw [hdiff_eq, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
  calc (1 / 2) * |num / r ^ 2| *
        |((Real.sqrt (1 + T))⁻¹ - (1 - T / 2)) - (A * B) / (2 * r ^ 4)|
      ≤ (1 / 2) * (15 * K) * (410 * K ^ 2 / r ^ 2) := by gcongr
    _ = 3075 * K ^ 3 / (R ^ 2 + v ^ 2) := by rw [← hr2]; ring
    _ ≤ 4000 * K ^ 3 / (R ^ 2 + v ^ 2) := by gcongr; norm_num

private lemma abs_cVec₁Rem_le {a b : ℤ × ℤ} {M : ℕ}
    (ha : |(a.1 : ℝ)| ≤ M ∧ |(a.2 : ℝ)| ≤ M) (hb : |(b.1 : ℝ)| ≤ M ∧ |(b.2 : ℝ)| ≤ M)
    {R u v : ℝ} (hR : 32 * ((M : ℝ) + 1) ≤ R) (hu : u = R ∨ u = -R) :
    |cVec₁Rem a b u v| ≤ 100 * ((M : ℝ) + 1) ^ 3 / (R ^ 2 + v ^ 2) := by
  set r := Real.sqrt (u ^ 2 + v ^ 2); set K := (M : ℝ) + 1
  have hu2 : u ^ 2 = R ^ 2 := by rcases hu with rfl | rfl <;> ring
  have hr2 : r ^ 2 = R ^ 2 + v ^ 2 := by rw [← hu2]; exact Real.sq_sqrt (by positivity)
  have hR0 : 0 ≤ R := by linarith [Nat.cast_nonneg (α := ℝ) M]
  have hr_bd : 32 * K ≤ r :=
    hR.trans (Real.le_sqrt_of_sq_le (by rw [hu2]; linarith [sq_nonneg v]))
  have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr_bd
  have hA_bd := abs_ptShift_le ha hr_bd; have hB_bd := abs_ptShift_le hb hr_bd
  have hsq_bd (c : ℤ × ℤ) (hc : |(c.1 : ℝ)| ≤ M ∧ |(c.2 : ℝ)| ≤ M) :
      |(c.1 : ℝ) ^ 2 + (c.2 : ℝ) ^ 2| ≤ 2 * K ^ 2 := by
    have s1 : (c.1 : ℝ) ^ 2 ≤ K ^ 2 :=
      (sq_abs (c.1 : ℝ)).symm ▸ pow_le_pow_left₀ (abs_nonneg _) (by linarith [hc.1]) 2
    have s2 : (c.2 : ℝ) ^ 2 ≤ K ^ 2 :=
      (sq_abs (c.2 : ℝ)).symm ▸ pow_le_pow_left₀ (abs_nonneg _) (by linarith [hc.2]) 2
    rw [abs_of_nonneg (by positivity)]; linarith
  set A₀ := (a.1 : ℝ) ^ 2 + (a.2 : ℝ) ^ 2; set B₀ := (b.1 : ℝ) ^ 2 + (b.2 : ℝ) ^ 2
  have hA0 := hsq_bd a ha; have hB0 := hsq_bd b hb
  have h1 : |((A₀ * (b.2 : ℝ) - B₀ * (a.2 : ℝ)) / 2 -
      ((b.2 : ℝ) - (a.2 : ℝ)) * (A₀ + B₀) / 4) / r ^ 2| ≤ 4 * K ^ 3 / (R ^ 2 + v ^ 2) := by
    have hnum_eq : (A₀ * (b.2 : ℝ) - B₀ * (a.2 : ℝ)) / 2 -
        ((b.2 : ℝ) - (a.2 : ℝ)) * (A₀ + B₀) / 4 = (A₀ - B₀) * ((a.2 : ℝ) + (b.2 : ℝ)) / 4 := by
      ring
    rw [hnum_eq, abs_div, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4),
      abs_of_pos (by positivity : 0 < r ^ 2), hr2]
    have hAB : |A₀ - B₀| ≤ 4 * K ^ 2 := (abs_sub _ _).trans (by linarith)
    have hab : |(a.2 : ℝ) + (b.2 : ℝ)| ≤ 2 * K := (abs_add_le _ _).trans (by linarith [ha.2, hb.2])
    calc |A₀ - B₀| * |(a.2 : ℝ) + (b.2 : ℝ)| / 4 / (R ^ 2 + v ^ 2)
        ≤ (4 * K ^ 2) * (2 * K) / 4 / (R ^ 2 + v ^ 2) := by gcongr
      _ = 2 * K ^ 3 / (R ^ 2 + v ^ 2) := by ring
      _ ≤ 4 * K ^ 3 / (R ^ 2 + v ^ 2) := by gcongr; norm_num
  have h2 : |((ptShift a u v * (b.2 : ℝ) - ptShift b u v * (a.2 : ℝ)) *
      (ptShift a u v + ptShift b u v) / 4) / r ^ 4| ≤ 36 * K ^ 3 / (R ^ 2 + v ^ 2) := by
    have p1 : |ptShift a u v * (b.2 : ℝ) - ptShift b u v * (a.2 : ℝ)| ≤ 12 * K ^ 2 * r := by
      refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_mul]
      calc |ptShift a u v| * |(b.2 : ℝ)| + |ptShift b u v| * |(a.2 : ℝ)|
          ≤ (6 * K * r) * K + (6 * K * r) * K := by gcongr <;> linarith [ha.2, hb.2]
        _ = 12 * K ^ 2 * r := by ring
    have p2 : |ptShift a u v + ptShift b u v| ≤ 12 * K * r := (abs_add_le _ _).trans (by linarith)
    rw [abs_div, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4),
      abs_of_pos (by positivity : 0 < r ^ 4)]
    calc |ptShift a u v * (b.2 : ℝ) - ptShift b u v * (a.2 : ℝ)| *
          |ptShift a u v + ptShift b u v| / 4 / r ^ 4
        ≤ (12 * K ^ 2 * r) * (12 * K * r) / 4 / r ^ 4 := by gcongr
      _ = 36 * K ^ 3 / (R ^ 2 + v ^ 2) := by rw [← hr2]; field_simp [hr_pos.ne']; ring
  dsimp only [cVec₁Rem]
  rw [show u ^ 2 + v ^ 2 = r ^ 2 by rw [hr2, hu2], show (r ^ 2) ^ 2 = r ^ 4 by ring]
  exact (abs_sub _ _).trans ((add_le_add h1 h2).trans (by
    rw [show 4 * K ^ 3 / (R ^ 2 + v ^ 2) + 36 * K ^ 3 / (R ^ 2 + v ^ 2) =
      40 * K ^ 3 / (R ^ 2 + v ^ 2) by ring]; gcongr; norm_num))

private lemma abs_cVec₁_cyc_sub_lead_le {x y z : ℤ × ℤ} {M : ℕ}
    (hx : |(x.1 : ℝ)| ≤ M ∧ |(x.2 : ℝ)| ≤ M) (hy : |(y.1 : ℝ)| ≤ M ∧ |(y.2 : ℝ)| ≤ M)
    (hz : |(z.1 : ℝ)| ≤ M ∧ |(z.2 : ℝ)| ≤ M) {R u v : ℝ}
    (hR : 32 * ((M : ℝ) + 1) ≤ R) (hu : u = R ∨ u = -R) (hv : |v| ≤ R) :
    |(cVec₁ 0 x y u v + cVec₁ 0 y z u v + cVec₁ 0 z x u v) -
        (((det3 x y z : ℤ) : ℝ) / 2) * (u / (u ^ 2 + v ^ 2))| ≤
      20000 * ((M : ℝ) + 1) ^ 3 / (R ^ 2 + v ^ 2) := by
  have huv_ne : u ^ 2 + v ^ 2 ≠ 0 := by
    have hRpos : 0 < R := by linarith [Nat.cast_nonneg (α := ℝ) M]
    rw [show u ^ 2 = R ^ 2 by rcases hu with rfl | rfl <;> ring]; positivity
  have hcyc : (cVec₁LinApprox x y u v + cVec₁LinApprox y z u v + cVec₁LinApprox z x u v) -
        (((det3 x y z : ℤ) : ℝ) / 2) * (u / (u ^ 2 + v ^ 2)) =
      cVec₁Rem x y u v + cVec₁Rem y z u v + cVec₁Rem z x u v := by
    dsimp only [cVec₁LinApprox, cVec₁Rem, ptShift, det3]; push_cast; field_simp [huv_ne]; ring
  rw [show (cVec₁ 0 x y u v + cVec₁ 0 y z u v + cVec₁ 0 z x u v) -
      (((det3 x y z : ℤ) : ℝ) / 2) * (u / (u ^ 2 + v ^ 2)) =
      (cVec₁ 0 x y u v - cVec₁LinApprox x y u v) + (cVec₁ 0 y z u v - cVec₁LinApprox y z u v) +
        (cVec₁ 0 z x u v - cVec₁LinApprox z x u v) +
        (cVec₁Rem x y u v + cVec₁Rem y z u v + cVec₁Rem z x u v) by linarith [hcyc]]
  have hsum := add_le_add
    (add_le_add (add_le_add (abs_cVec₁_sub_linApprox_le hx hy hR hu hv)
      (abs_cVec₁_sub_linApprox_le hy hz hR hu hv)) (abs_cVec₁_sub_linApprox_le hz hx hR hu hv))
    (add_le_add (add_le_add (abs_cVec₁Rem_le (v := v) hx hy hR hu)
      (abs_cVec₁Rem_le (v := v) hy hz hR hu)) (abs_cVec₁Rem_le (v := v) hz hx hR hu))
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_three _ _ _)
    (abs_add_three _ _ _)).trans (hsum.trans ?_))
  calc _ = 12300 * ((M : ℝ) + 1) ^ 3 / (R ^ 2 + v ^ 2) := by ring
    _ ≤ _ := by gcongr; norm_num

private lemma intervalIntegral_div_sq_add_sq {R : ℝ} (hR : 0 < R) :
    ∫ v in (-R)..R, R / (R ^ 2 + v ^ 2) = Real.pi / 2 := by
  have hderiv (v : ℝ) : HasDerivAt (fun t ↦ Real.arctan (t / R)) (R / (R ^ 2 + v ^ 2)) v := by
    refine (((hasDerivAt_id' v).div_const R).arctan).congr_deriv ?_
    change 1 / (1 + (v / R) ^ 2) * (1 / R) = R / (R ^ 2 + v ^ 2)
    have hden : R ^ 2 + v ^ 2 ≠ 0 := by positivity
    field_simp [hR.ne', hden]
  have hcont : Continuous fun v : ℝ ↦ R / (R ^ 2 + v ^ 2) :=
    continuous_const.div (continuous_const.add (continuous_pow 2)) fun _ ↦ by positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ ↦ hderiv v)
    (hcont.intervalIntegrable _ _), div_self hR.ne', neg_div, div_self hR.ne',
    Real.arctan_neg, Real.arctan_one]; ring

private lemma tendsto_cVec₁_boundary (x y z : ℤ × ℤ) :
    Tendsto (fun R : ℝ ↦ ∫ v in (-R)..R,
        ((cVec₁ 0 x y R v - cVec₁ 0 x y (-R) v) + (cVec₁ 0 y z R v - cVec₁ 0 y z (-R) v) +
          (cVec₁ 0 z x R v - cVec₁ 0 z x (-R) v)))
      atTop (𝓝 (Real.pi / 2 * ((det3 x y z : ℤ) : ℝ))) := by
  let M := max3 x y z; obtain ⟨hx, hy, hz⟩ := le_max3 x y z
  let C : ℝ := 40000 * ((M : ℝ) + 1) ^ 3 * (Real.pi / 2)
  have htend_zero : Tendsto (fun R : ℝ ↦ C / R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  rw [Metric.tendsto_atTop] at htend_zero ⊢
  intro ε hε; obtain ⟨R₁, hR₁⟩ := htend_zero ε hε
  refine ⟨max R₁ (32 * ((M : ℝ) + 1)), fun R hR ↦ ?_⟩
  have hRM : 32 * ((M : ℝ) + 1) ≤ R := le_trans (le_max_right _ _) hR
  have hRpos : 0 < R := by linarith [Nat.cast_nonneg (α := ℝ) M]
  have hR_m2 : (M : ℝ) + 2 ≤ R := by linarith
  have hint_F := ((intervalIntegrable_cVec₁_zero hx hy hR_m2).add
    (intervalIntegrable_cVec₁_zero hy hz hR_m2)).add (intervalIntegrable_cVec₁_zero hz hx hR_m2)
  have hcont_kern : Continuous fun v : ℝ ↦ R / (R ^ 2 + v ^ 2) :=
    continuous_const.div (continuous_const.add (continuous_pow 2)) fun v ↦ by positivity
  have hint_lead : IntervalIntegrable
      (fun v : ℝ ↦ (((det3 x y z : ℤ) : ℝ) * (R / (R ^ 2 + v ^ 2)))) volume (-R) R :=
    (continuous_const.mul hcont_kern).intervalIntegrable _ _
  have hlead_val : ∫ v in (-R)..R, (((det3 x y z : ℤ) : ℝ) * (R / (R ^ 2 + v ^ 2))) =
      Real.pi / 2 * ((det3 x y z : ℤ) : ℝ) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral_div_sq_add_sq hRpos, mul_comm]
  have hpt_err (v : ℝ) (hv : v ∈ Set.Icc (-R) R) :
      ‖((cVec₁ 0 x y R v - cVec₁ 0 x y (-R) v) + (cVec₁ 0 y z R v - cVec₁ 0 y z (-R) v) +
          (cVec₁ 0 z x R v - cVec₁ 0 z x (-R) v)) -
        ((det3 x y z : ℤ) : ℝ) * (R / (R ^ 2 + v ^ 2))‖ ≤
        (40000 * ((M : ℝ) + 1) ^ 3 / R) * (R / (R ^ 2 + v ^ 2)) := by
    have h1 := abs_cVec₁_cyc_sub_lead_le hx hy hz hRM (Or.inl rfl) (abs_le.2 hv)
    have h2 := abs_cVec₁_cyc_sub_lead_le hx hy hz hRM (Or.inr rfl) (abs_le.2 hv)
    rw [show (-R) ^ 2 + v ^ 2 = R ^ 2 + v ^ 2 by ring] at h2
    rw [Real.norm_eq_abs, show ((cVec₁ 0 x y R v - cVec₁ 0 x y (-R) v) +
          (cVec₁ 0 y z R v - cVec₁ 0 y z (-R) v) + (cVec₁ 0 z x R v - cVec₁ 0 z x (-R) v)) -
          ((det3 x y z : ℤ) : ℝ) * (R / (R ^ 2 + v ^ 2)) =
        ((cVec₁ 0 x y R v + cVec₁ 0 y z R v + cVec₁ 0 z x R v) -
          (((det3 x y z : ℤ) : ℝ) / 2) * (R / (R ^ 2 + v ^ 2))) -
        ((cVec₁ 0 x y (-R) v + cVec₁ 0 y z (-R) v + cVec₁ 0 z x (-R) v) -
          (((det3 x y z : ℤ) : ℝ) / 2) * ((-R) / (R ^ 2 + v ^ 2))) by ring]
    refine ((abs_sub _ _).trans (add_le_add h1 h2)).trans_eq ?_; field_simp [hRpos.ne']; ring
  have hdist_le : dist (∫ v in (-R)..R,
      ((cVec₁ 0 x y R v - cVec₁ 0 x y (-R) v) + (cVec₁ 0 y z R v - cVec₁ 0 y z (-R) v) +
        (cVec₁ 0 z x R v - cVec₁ 0 z x (-R) v))) (Real.pi / 2 * ((det3 x y z : ℤ) : ℝ)) ≤
      C / R := by
    rw [Real.dist_eq, ← hlead_val, ← intervalIntegral.integral_sub hint_F hint_lead]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (a := -R) (b := R)
      (by linarith) (Eventually.of_forall fun v hv ↦ hpt_err v ⟨hv.1.le, hv.2⟩)
      ((continuous_const.mul hcont_kern).intervalIntegrable (-R) R)
    have hbd_val : ∫ v in (-R)..R, (40000 * ((M : ℝ) + 1) ^ 3 / R) * (R / (R ^ 2 + v ^ 2)) =
        C / R := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral_div_sq_add_sq hRpos]
      dsimp [C]; ring
    simpa only [Real.norm_eq_abs, hbd_val] using hnorm
  have hCR := hR₁ R (le_trans (le_max_left _ _) hR)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by dsimp [C]; positivity)] at hCR
  exact hdist_le.trans_lt hCR

theorem tendsto_setIntegral_Icc_crescentFactor (x y z : ℤ × ℤ) :
    Tendsto (fun R : ℝ ↦ ∫ ξ in Set.Icc (-R) R ×ˢ Set.Icc (-R) R, crescentFactor ξ x y z)
      atTop (𝓝 (2 * (Real.pi : ℂ) * Complex.I *
        (((x.1 - z.1) * (z.2 - y.2) - (x.2 - z.2) * (z.1 - y.1) : ℤ) : ℂ))) := by
  let M := max3 x y z; obtain ⟨hx, hy, hz⟩ := le_max3 x y z
  have h1 := tendsto_cVec₁_boundary x y z
  have h2 := tendsto_cVec₁_boundary (prodSwap x) (prodSwap y) (prodSwap z)
  have hswap_det : det3 (prodSwap x) (prodSwap y) (prodSwap z) = -det3 x y z := by
    dsimp [det3, prodSwap]; ring
  rw [hswap_det, Int.cast_neg, mul_neg] at h2
  have him_tend : Tendsto (fun R : ℝ ↦
      (∫ ξ in Set.Icc (-R) R ×ˢ Set.Icc (-R) R,
          (laughlinPhase ξ x * star (laughlinPhase ξ y)).im) +
        (∫ ξ in Set.Icc (-R) R ×ˢ Set.Icc (-R) R,
          (laughlinPhase ξ y * star (laughlinPhase ξ z)).im) +
        (∫ ξ in Set.Icc (-R) R ×ˢ Set.Icc (-R) R,
          (laughlinPhase ξ z * star (laughlinPhase ξ x)).im))
      atTop (𝓝 (Real.pi * ((det3 x y z : ℤ) : ℝ))) := by
    have hsub := h1.sub h2
    rw [show Real.pi / 2 * ((det3 x y z : ℤ) : ℝ) - -(Real.pi / 2 * ((det3 x y z : ℤ) : ℝ)) =
      Real.pi * ((det3 x y z : ℤ) : ℝ) by ring] at hsub
    refine hsub.congr' (eventually_atTop.2 ⟨(M : ℝ) + 2, fun R hR ↦ ?_⟩)
    dsimp only
    rw [box_integral_imPart hx hy hR, box_integral_imPart hy hz hR, box_integral_imPart hz hx hR]
    have hI (a b : ℤ × ℤ) (ha : |(a.1 : ℝ)| ≤ M ∧ |(a.2 : ℝ)| ≤ M)
        (hb : |(b.1 : ℝ)| ≤ M ∧ |(b.2 : ℝ)| ≤ M) := intervalIntegrable_cVec₁_zero ha hb hR
    have hL1 := hI x y hx hy; have hL2 := hI y z hy hz; have hL3 := hI z x hz hx
    have hR1 := hI (prodSwap x) (prodSwap y) ⟨hx.2, hx.1⟩ ⟨hy.2, hy.1⟩
    have hR2 := hI (prodSwap y) (prodSwap z) ⟨hy.2, hy.1⟩ ⟨hz.2, hz.1⟩
    have hR3 := hI (prodSwap z) (prodSwap x) ⟨hz.2, hz.1⟩ ⟨hx.2, hx.1⟩
    rw [show ∀ a1 a2 a3 b1 b2 b3 : ℝ,
          (a1 - b1) + (a2 - b2) + (a3 - b3) = (a1 + a2 + a3) - (b1 + b2 + b3) from
        fun _ _ _ _ _ _ ↦ by ring,
      ← intervalIntegral.integral_add hL1 hL2, ← intervalIntegral.integral_add (hL1.add hL2) hL3,
      ← intervalIntegral.integral_add hR1 hR2, ← intervalIntegral.integral_add (hR1.add hR2) hR3]
  have him_complex :=
    ((Complex.continuous_ofReal.tendsto _).comp him_tend).const_mul (2 * Complex.I)
  refine (him_complex.congr' (Eventually.of_forall fun R ↦ ?_)).trans_eq ?_
  · let S : Set (ℝ × ℝ) := Set.Icc (-R) R ×ˢ Set.Icc (-R) R
    have hint_im (a b : ℤ × ℤ) :
        IntegrableOn (fun ξ : ℝ × ℝ ↦ (laughlinPhase ξ a * star (laughlinPhase ξ b)).im) S := by
      have hm := Complex.continuous_im.measurable.comp ((measurable_laughlinPhase a).mul
        (continuous_star.measurable.comp (measurable_laughlinPhase b)))
      exact ((integrableOn_const (hs := (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne)
        (C := (1 : ℝ))).mono' hm.aestronglyMeasurable (Eventually.of_forall fun ξ ↦ by
          rw [Real.norm_eq_abs]; exact (Complex.abs_im_le_norm _).trans (by
            rw [norm_mul, norm_star, norm_laughlinPhase, norm_laughlinPhase, mul_one])))
    have h12 : IntegrableOn (fun ξ : ℝ × ℝ ↦
        (laughlinPhase ξ x * star (laughlinPhase ξ y)).im +
          (laughlinPhase ξ y * star (laughlinPhase ξ z)).im) S := (hint_im x y).add (hint_im y z)
    have hof : ((∫ ξ in S, (laughlinPhase ξ x * star (laughlinPhase ξ y)).im +
        (laughlinPhase ξ y * star (laughlinPhase ξ z)).im +
        (laughlinPhase ξ z * star (laughlinPhase ξ x)).im : ℝ) : ℂ) = _ :=
      (integral_ofReal (𝕜 := ℂ)).symm
    dsimp only [Function.comp_def]
    rw [(integral_add (hint_im x y) (hint_im y z)).symm, (integral_add h12 (hint_im z x)).symm,
      hof, ← integral_const_mul]
    simp_rw [crescentFactor_eq_two_mul_I_mul_im]; rfl
  · dsimp only [det3]; simp only [Complex.ofReal_mul, Complex.ofReal_intCast]
    push_cast; congr 1; ring

theorem integral_crescentFactor (x y z : ℤ × ℤ) :
    (∫ ξ : ℝ × ℝ, crescentFactor ξ x y z) =
      2 * (Real.pi : ℂ) * Complex.I *
        (((x.1 - z.1) * (z.2 - y.2) - (x.2 - z.2) * (z.1 - y.1) : ℤ) : ℂ) := by
  let r₀ := max |(x.1 : ℝ)| |(x.2 : ℝ)|
  set C := 864 * (1 + l1Dist x y) ^ 2 * (1 + l1Dist y z) * (1 + l1Dist z x)
  have htend_full : Tendsto (fun R : ℝ ↦ ∫ ξ in Set.Icc (-R) R ×ˢ Set.Icc (-R) R,
      crescentFactor ξ x y z) atTop (𝓝 (∫ ξ : ℝ × ℝ, crescentFactor ξ x y z)) := by
    have hsub_tend : Tendsto (fun R : ℝ ↦ C / (R - r₀)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop.2 fun b ↦ eventually_atTop.2 ⟨b + r₀, fun R hR ↦ by linarith⟩)
    rw [Metric.tendsto_atTop] at hsub_tend ⊢
    intro ε hε; obtain ⟨R₁, hR₁⟩ := hsub_tend ε hε
    refine ⟨max R₁ (r₀ + 1), fun R hR ↦ ?_⟩
    have hbd := norm_setIntegral_Icc_crescentFactor_sub_le x y z R (le_trans (le_max_right _ _) hR)
    have hCR := hR₁ R (le_trans (le_max_left _ _) hR)
    have hC0 : 0 ≤ C := by
      have := l1Dist_nonneg x y; have := l1Dist_nonneg y z; have := l1Dist_nonneg z x; positivity
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (div_nonneg hC0 (by linarith [le_trans (le_max_right _ _) hR]))] at hCR
    rw [dist_comm, Complex.dist_eq]; exact hbd.trans_lt hCR
  exact tendsto_nhds_unique htend_full (tendsto_setIntegral_Icc_crescentFactor x y z)

end Papers.arxiv_2311_00918
