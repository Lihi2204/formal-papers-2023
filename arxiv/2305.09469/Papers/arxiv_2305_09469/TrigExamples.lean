module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Acus, A. Dargys, "Logarithm of
   multivector in real 3D Clifford algebras", arXiv:2305.09469,
   https://arxiv.org/abs/2305.09469. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_09469.TrigExamplesHyp
public import Papers.arxiv_2305_09469.TrigExamplesHypBranches
import PaperLib.Geometry.Euclidean.AnnularSector
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Worked Example 20 (`arcsin`, `arccos`, `arctan`, `arccot`) in `Cl(3, 0)`

Formalizes the worked `Cl(3, 0)` inverse trigonometric evaluations, 4-branch `mvArcsin` and
`mvArccos` symmetries and distinctness, and `mvArctan`/`mvArccot` plus `arctan A + arccot A = π / 2`
for Example 20 (`logarithm3D.tex:1673-1718`) of `arXiv:2305.09469`, while re-exporting Example 19
from `TrigExamplesHyp` and `TrigExamplesHypBranches`.

## Main declarations

* `example20_arcsin_arccos_arctan_arccot`: all 4 branches of `mvArcsin`/`mvArccos` plus
  `mvArctan`/`mvArccot` and `arctan A + arccot A = π / 2`.

## Source correspondence

Corresponds to Section 7 Example 20 (`logarithm3D.tex:1673-1718`) of A. Acus and A. Dargys,
`arXiv:2305.09469`.
-/

public section

namespace Papers.arxiv_2305_09469

open CliffordAlgebra TauCeti

attribute [local instance] TauCeti.normedAlgebraRatOfReal instCompleteSpaceRealClifford

/-! ### Example 20: Inverse Trigonometric Evaluations in `Cl(3, 0)` -/

section Example20

private lemma ex20_one_sub_sq_bounds :
    ((1 - zP19 ^ 2).re < -55 ∧ -57 < (1 - zP19 ^ 2).re ∧
        (1 - zP19 ^ 2).im < -6.5 ∧ -7.5 < (1 - zP19 ^ 2).im) ∧
      (215 < (1 - zM19 ^ 2).re ∧ (1 - zM19 ^ 2).re < 220 ∧
        330 < (1 - zM19 ^ 2).im ∧ (1 - zM19 ^ 2).im < 340) := by
  obtain ⟨hs_lo, hs_hi⟩ := sqrt73_bounds
  obtain ⟨hzPr, hzPi, hzMr, hzMi⟩ := zP19_re_im
  refine ⟨?_, ?_⟩
  · have hre : (1 - zP19 ^ 2).re = 1 - (zP19.re ^ 2 - zP19.im ^ 2) := by
      simp [pow_two, Complex.mul_re]
    have him : (1 - zP19 ^ 2).im = -(2 * zP19.re * zP19.im) := by
      simp [pow_two, Complex.mul_im]; ring
    rw [hre, him]
    exact ⟨by nlinarith only [hzPr, hzPi, hs_lo, hs_hi],
      by nlinarith only [hzPr, hzPi, hs_lo, hs_hi],
      by nlinarith only [hzPr, hzPi, hs_lo, hs_hi],
      by nlinarith only [hzPr, hzPi, hs_lo, hs_hi]⟩
  · have hre : (1 - zM19 ^ 2).re = 1 - (zM19.re ^ 2 - zM19.im ^ 2) := by
      simp [pow_two, Complex.mul_re]
    have him : (1 - zM19 ^ 2).im = -(2 * zM19.re * zM19.im) := by
      simp [pow_two, Complex.mul_im]; ring
    rw [hre, him]
    exact ⟨by nlinarith only [hzMr, hzMi, hs_lo, hs_hi],
      by nlinarith only [hzMr, hzMi, hs_lo, hs_hi],
      by nlinarith only [hzMr, hzMi, hs_lo, hs_hi],
      by nlinarith only [hzMr, hzMi, hs_lo, hs_hi]⟩

private lemma ex20_sin_exp :
    let log30 := fun X ↦ log30Generic (p := 3) (q := 0) rfl X 0 0
    let rPt := cSqrt (1 - zP19 ^ 2); let rMt := cSqrt (1 - zM19 ^ 2)
    ∀ sP sM : ℝ, (sP = 1 ∨ sP = -1) → (sM = 1 ∨ sM = -1) →
      let w₁ := zP19 * Complex.I + (sP : ℂ) * rPt
      let w₂ := zM19 * Complex.I + (sM : ℂ) * rMt
      NormedSpace.exp (log30 (split19 w₁ w₂)) = split19 w₁ w₂ := by
  intro log30 rPt rMt sP sM hsP hsM w₁ w₂
  obtain ⟨hs_lo, hs_hi⟩ := sqrt73_bounds
  obtain ⟨hzPr, hzPi, hzMr, hzMi⟩ := zP19_re_im
  obtain ⟨h1mzP_bounds, h1mzM_bounds⟩ := ex20_one_sub_sq_bounds
  have hrPt_sq : rPt ^ 2 = 1 - zP19 ^ 2 := cSqrt_sq _
  have hrMt_sq : rMt ^ 2 = 1 - zM19 ^ 2 := cSqrt_sq _
  have hrPt_sec := cSqrt_neg_neg (by linarith only [h1mzP_bounds.1])
    (by linarith only [h1mzP_bounds.2.2.1])
  have hrPt_bounds : rPt.re < 0.51 ∧ 7.4 < -rPt.im := by
    have hre2 : (-rPt.im) ^ 2 - rPt.re ^ 2 = -(1 - zP19 ^ 2).re := by
      rw [← hrPt_sq]; simp [pow_two, Complex.mul_re]
    have him2 : 2 * rPt.re * (-rPt.im) = -(1 - zP19 ^ 2).im := by
      rw [← hrPt_sq]; simp [pow_two, Complex.mul_im]; ring
    have hb : 7.4 < -rPt.im := by
      nlinarith only [hre2, h1mzP_bounds.1, hrPt_sec.1, hrPt_sec.2]
    exact ⟨by nlinarith only [him2, h1mzP_bounds.2.2.2, hb, hrPt_sec.1], hb⟩
  have hvPt_neg_sec : -1 < (zP19 * Complex.I - rPt).re ∧ (zP19 * Complex.I - rPt).re < 0 ∧
      14.9 < (zP19 * Complex.I - rPt).im := by
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, hzPr, hzPi]
    exact ⟨by linarith only [hrPt_bounds.1, hs_lo], by linarith only [hrPt_sec.1, hs_hi],
      by linarith only [hrPt_bounds.2, hs_lo]⟩
  have hrMt_sec := cSqrt_pos_pos (w := 1 - zM19 ^ 2) (by linarith only [h1mzM_bounds.1])
    (by linarith only [h1mzM_bounds.2.2.1])
  have hrMt_bounds : 14 < rMt.re ∧ rMt.re < 21 := by
    have hre2 : rMt.re ^ 2 - rMt.im ^ 2 = (1 - zM19 ^ 2).re := by
      rw [← hrMt_sq]; simp [pow_two, Complex.mul_re]
    have him2 : 2 * rMt.re * rMt.im = (1 - zM19 ^ 2).im := by
      rw [← hrMt_sq]; simp [pow_two, Complex.mul_im]; ring
    have hsq_lt : (rMt.re ^ 2 + rMt.im ^ 2) ^ 2 < 405 ^ 2 := by
      have h : (rMt.re ^ 2 + rMt.im ^ 2) ^ 2 = (rMt.re ^ 2 - rMt.im ^ 2) ^ 2 +
          (2 * rMt.re * rMt.im) ^ 2 := by ring
      rw [h, hre2, him2]
      nlinarith only [h1mzM_bounds.1, h1mzM_bounds.2.1, h1mzM_bounds.2.2.1, h1mzM_bounds.2.2.2]
    have hsum : rMt.re ^ 2 + rMt.im ^ 2 < 405 := by
      nlinarith only [hsq_lt, sq_nonneg rMt.re, sq_nonneg rMt.im]
    exact ⟨by nlinarith only [hre2, h1mzM_bounds.1, sq_nonneg rMt.im, hrMt_sec.1, hrMt_sec.2],
      by nlinarith only [hsum, sq_nonneg rMt.im, hrMt_sec.1, hrMt_sec.2]⟩
  have hvMt_neg_sec : -39 < (zM19 * Complex.I - rMt).re ∧ (zM19 * Complex.I - rMt).re < -31 ∧
      (zM19 * Complex.I - rMt).im < 0 ∧
      -(zM19 * Complex.I - rMt).im < -(zM19 * Complex.I - rMt).re := by
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, hzMr, hzMi]
    exact ⟨by linarith only [hrMt_bounds.2, hs_hi], by linarith only [hrMt_bounds.1, hs_lo],
      by linarith only [hrMt_sec.1, hs_lo], by linarith only [hrMt_sec.2]⟩
  have hw1_prod : (zP19 * Complex.I - rPt) * (zP19 * Complex.I + rPt) = -1 := by
    calc (zP19 * Complex.I - rPt) * (zP19 * Complex.I + rPt)
        = -(zP19 ^ 2) - rPt ^ 2 := by ring_nf; rw [Complex.I_sq]; ring
      _ = -1 := by rw [hrPt_sq]; ring
  have hw2_prod : (zM19 * Complex.I - rMt) * (zM19 * Complex.I + rMt) = -1 := by
    calc (zM19 * Complex.I - rMt) * (zM19 * Complex.I + rMt)
        = -(zM19 ^ 2) - rMt ^ 2 := by ring_nf; rw [Complex.I_sq]; ring
      _ = -1 := by rw [hrMt_sq]; ring
  have hw1_inv : zP19 * Complex.I + rPt = -((zP19 * Complex.I - rPt)⁻¹) :=
    neg_inv_eq_of_prod hw1_prod
  have hw2_inv : zM19 * Complex.I + rMt = -((zM19 * Complex.I - rMt)⁻¹) :=
    neg_inv_eq_of_prod hw2_prod
  have hvP_abs : |((zP19 * Complex.I - rPt).re)| < |((zP19 * Complex.I - rPt).im)| := by
    rw [abs_of_neg hvPt_neg_sec.2.1, abs_of_pos (by linarith only [hvPt_neg_sec.2.2])]
    linarith only [hvPt_neg_sec.1, hvPt_neg_sec.2.2]
  have hvM_abs : |((zM19 * Complex.I - rMt).im)| < |((zM19 * Complex.I - rMt).re)| := by
    rw [abs_of_neg hvMt_neg_sec.2.2.1, abs_of_neg (by linarith only [hvMt_neg_sec.2.1])]
    exact hvMt_neg_sec.2.2.2
  have hvP_ns : 220 < Complex.normSq (zP19 * Complex.I - rPt) := by
    rw [Complex.normSq_apply]
    nlinarith only [hvPt_neg_sec.2.2, sq_nonneg (zP19 * Complex.I - rPt).re]
  have hvM_ns_lt : Complex.normSq (zM19 * Complex.I - rMt) <
      2 * (zM19 * Complex.I - rMt).re ^ 2 := by
    rw [Complex.normSq_apply]
    have ha_im := abs_of_neg hvMt_neg_sec.2.2.1
    have ha_re := abs_of_neg (by linarith only [hvMt_neg_sec.2.1] :
      (zM19 * Complex.I - rMt).re < 0)
    have hsq : (zM19 * Complex.I - rMt).im ^ 2 < (zM19 * Complex.I - rMt).re ^ 2 :=
      sq_lt_sq.mpr (by rw [ha_im, ha_re]; exact hvMt_neg_sec.2.2.2)
    linarith only [hsq]
  have hvM_ns_pos : 0 < Complex.normSq (zM19 * Complex.I - rMt) := by
    rw [Complex.normSq_apply]
    nlinarith only [hvMt_neg_sec.2.1, sq_nonneg (zM19 * Complex.I - rMt).im]
  have h1_bounds : (sP = 1 → 0 < w₁.re ∧ w₁.re < 0.005 ∧ |w₁.re| < |w₁.im|) ∧
      (sP = -1 → -1 < w₁.re ∧ w₁.re < 0 ∧ |w₁.re| < |w₁.im|) := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · subst h
      have hw1_eq : w₁ = -((zP19 * Complex.I - rPt)⁻¹) := by
        dsimp [w₁]; rw [← hw1_inv]; simp only [one_mul]
      rw [hw1_eq]
      have hpos_re : 0 < -(zP19 * Complex.I - rPt).re := by linarith only [hvPt_neg_sec.2.1]
      have hpos_ns : 0 < Complex.normSq (zP19 * Complex.I - rPt) := lt_trans (by norm_num) hvP_ns
      have hre_pos : 0 < (-((zP19 * Complex.I - rPt)⁻¹)).re := by
        rw [Complex.neg_re, Complex.inv_re, ← neg_div]
        exact div_pos hpos_re hpos_ns
      have hre_lt : (-((zP19 * Complex.I - rPt)⁻¹)).re < 0.005 := by
        rw [Complex.neg_re, Complex.inv_re, ← neg_div, div_lt_iff₀ hpos_ns]
        linarith only [hvPt_neg_sec.1, hvP_ns]
      exact ⟨hre_pos, hre_lt, (inv_preserves_re_lt_im hvP_abs).2⟩
    · subst h
      have hw1_eq : w₁ = zP19 * Complex.I - rPt := by
        dsimp [w₁]; simp only [Complex.ofReal_neg, Complex.ofReal_one]; ring
      rw [hw1_eq]; exact ⟨hvPt_neg_sec.1, hvPt_neg_sec.2.1, hvP_abs⟩
  have h2_bounds : (sM = 1 → 0.01 < w₂.re ∧ |w₂.im| < |w₂.re|) ∧
      (sM = -1 → w₂.re < -31 ∧ |w₂.im| < |w₂.re|) := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · subst h
      have hw2_eq : w₂ = -((zM19 * Complex.I - rMt)⁻¹) := by
        dsimp [w₂]; rw [← hw2_inv]; simp only [one_mul]
      rw [hw2_eq]
      have hre_gt : 0.01 < (-((zM19 * Complex.I - rMt)⁻¹)).re := by
        rw [Complex.neg_re, Complex.inv_re, ← neg_div, lt_div_iff₀ hvM_ns_pos]
        nlinarith only [hvM_ns_lt, hvMt_neg_sec.1, hvMt_neg_sec.2.1]
      exact ⟨hre_gt, (inv_preserves_im_lt_re hvM_abs).2⟩
    · subst h
      have hw2_eq : w₂ = zM19 * Complex.I - rMt := by
        dsimp [w₂]; simp only [Complex.ofReal_neg, Complex.ofReal_one]; ring
      rw [hw2_eq]; exact ⟨hvMt_neg_sec.2.1, hvM_abs⟩
  have hne_abs : w₁.re ≠ w₂.re ∧ |w₁.re| < |w₁.im| ∧ |w₂.im| < |w₂.re| := by
    rcases hsP with rfl | rfl <;> rcases hsM with rfl | rfl
    · have a1 := h1_bounds.1 rfl; have a2 := h2_bounds.1 rfl
      exact ⟨fun h ↦ by linarith only [a1.2.1, a2.1, h], a1.2.2, a2.2⟩
    · have a1 := h1_bounds.1 rfl; have a2 := h2_bounds.2 rfl
      exact ⟨fun h ↦ by linarith only [a1.1, a2.1, h], a1.2.2, a2.2⟩
    · have a1 := h1_bounds.2 rfl; have a2 := h2_bounds.1 rfl
      exact ⟨fun h ↦ by linarith only [a1.2.1, a2.1, h], a1.2.2, a2.2⟩
    · have a1 := h1_bounds.2 rfl; have a2 := h2_bounds.2 rfl
      exact ⟨fun h ↦ by linarith only [a1.1, a2.1, h], a1.2.2, a2.2⟩
  obtain ⟨hne2, hne1, hcol⟩ := hcol_of_abs_lt hne_abs.2.2 hne_abs.2.1
  exact log30Generic_split19_exp hne1 hne2 hne_abs.1 (fun heq ↦ hcol heq.symm)

private lemma ex20_tan_sum_block {z : ℂ} {θ1 θ2 θ3 θ4 : ℝ}
    (hz : z ≠ 0) (h1m : 1 - Complex.I * z ≠ 0) (h1p : 1 + Complex.I * z ≠ 0)
    (he1 : Complex.exp ((Real.log ‖1 - Complex.I * z‖ : ℂ) + (θ1 : ℂ) * Complex.I) =
      1 - Complex.I * z)
    (he2 : Complex.exp ((Real.log ‖1 + Complex.I * z‖ : ℂ) + (θ2 : ℂ) * Complex.I) =
      1 + Complex.I * z)
    (he3 : Complex.exp ((Real.log ‖1 - Complex.I * z⁻¹‖ : ℂ) + (θ3 : ℂ) * Complex.I) =
      1 - Complex.I * z⁻¹)
    (he4 : Complex.exp ((Real.log ‖1 + Complex.I * z⁻¹‖ : ℂ) + (θ4 : ℂ) * Complex.I) =
      1 + Complex.I * z⁻¹)
    (hlo : -(2 * Real.pi) < (θ1 - θ2) + (θ3 - θ4)) (hhi : (θ1 - θ2) + (θ3 - θ4) < Real.pi) :
    (Complex.I / 2) * (((Real.log ‖1 - Complex.I * z‖ : ℂ) + (θ1 : ℂ) * Complex.I) -
        ((Real.log ‖1 + Complex.I * z‖ : ℂ) + (θ2 : ℂ) * Complex.I)) +
      (Complex.I / 2) * (((Real.log ‖1 - Complex.I * z⁻¹‖ : ℂ) + (θ3 : ℂ) * Complex.I) -
        ((Real.log ‖1 + Complex.I * z⁻¹‖ : ℂ) + (θ4 : ℂ) * Complex.I)) =
      ((Real.pi / 2 : ℝ) : ℂ) := by
  set d := (((Real.log ‖1 - Complex.I * z‖ : ℂ) + (θ1 : ℂ) * Complex.I) -
      ((Real.log ‖1 + Complex.I * z‖ : ℂ) + (θ2 : ℂ) * Complex.I)) +
    (((Real.log ‖1 - Complex.I * z⁻¹‖ : ℂ) + (θ3 : ℂ) * Complex.I) -
      ((Real.log ‖1 + Complex.I * z⁻¹‖ : ℂ) + (θ4 : ℂ) * Complex.I))
  have hsum_ne : Complex.I * (z + z⁻¹) ≠ 0 := by
    have hz2 : z ^ 2 + 1 ≠ 0 := by
      intro h
      have h1 : 1 - Complex.I * z = -(Complex.I * (z + Complex.I)) := by
        ring_nf; rw [Complex.I_sq]; ring
      have h2 : (z + Complex.I) * (z - Complex.I) = z ^ 2 + 1 := by
        ring_nf; rw [Complex.I_sq]; ring
      rw [h] at h2
      rcases mul_eq_zero.mp h2 with hzI | hzI
      · exact h1m (by rw [h1, hzI, mul_zero, neg_zero])
      · exact h1p (by
          have : 1 + Complex.I * z = Complex.I * (z - Complex.I) := by
            ring_nf; rw [Complex.I_sq]; ring
          rw [this, hzI, mul_zero])
    intro h0
    rcases mul_eq_zero.mp h0 with hI | hzz
    · exact Complex.I_ne_zero hI
    · apply hz2; field_simp [hz] at hzz; linear_combination hzz
  have hexp_d : Complex.exp d = -1 := by
    dsimp [d]
    rw [Complex.exp_add, Complex.exp_sub, Complex.exp_sub, he1, he2, he3, he4]
    have hnum : (1 - Complex.I * z) * (1 - Complex.I * z⁻¹) = -(Complex.I * (z + z⁻¹)) := by
      field_simp [hz]; ring_nf; rw [Complex.I_sq]; ring
    have hden : (1 + Complex.I * z) * (1 + Complex.I * z⁻¹) = Complex.I * (z + z⁻¹) := by
      field_simp [hz]; ring_nf; rw [Complex.I_sq]; ring
    rw [div_mul_div_comm, hnum, hden, neg_div, div_self hsum_ne]
  have hexp1 : Complex.exp (d + (Real.pi : ℂ) * Complex.I) = 1 := by
    rw [Complex.exp_add, hexp_d, Complex.exp_pi_mul_I]; norm_num
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp1
  have him_eq : (θ1 - θ2) + (θ3 - θ4) + Real.pi = (n : ℝ) * (2 * Real.pi) := by
    have hi := congrArg Complex.im hn; simp [d] at hi; linarith
  have hn_lo : (-1 / 2 : ℝ) < (n : ℝ) := by nlinarith [Real.pi_pos]
  have hn_hi : (n : ℝ) < (1 : ℝ) := by nlinarith [Real.pi_pos]
  have hn0 : n = 0 := by
    have : (-1 : ℤ) < n := by exact_mod_cast (by linarith : (-1 : ℝ) < (n : ℝ))
    have : n < 1 := by exact_mod_cast (by linarith : (n : ℝ) < 1)
    omega
  have him0 : (θ1 - θ2) + (θ3 - θ4) = -Real.pi := by rw [hn0] at him_eq; simp at him_eq; linarith
  have hre0 : d.re = 0 := by
    have hnorm : Real.exp d.re = 1 := by rw [← Complex.norm_exp, hexp_d]; simp
    exact Real.exp_injective (hnorm.trans Real.exp_zero.symm)
  have hd_eq : d = -(Real.pi : ℂ) * Complex.I :=
    Complex.ext (by simp [hre0]) (by simp [d, him0])
  calc (Complex.I / 2) * _ + (Complex.I / 2) * _ = (Complex.I / 2) * d := by dsimp [d]; ring
    _ = ((Real.pi / 2 : ℝ) : ℂ) := by
        rw [hd_eq]; ring_nf; rw [Complex.I_sq]; push_cast; ring

/-- **Example 20 (`arcsin`, `arccos`, `arctan`, `arccot`, and `arctan + arccot = π / 2`)**
(`logarithm3D.tex:1673-1718`): verifies all 4 distinct `mvArcsin`/`mvArccos` branches (with
`±π - X` and `-X` symmetries), `tan (arctan A) = A`, `cot (arccot A) = A`, and
`arctan A + arccot A = π / 2`. -/
theorem example20_arcsin_arccos_arctan_arccot :
    let log30 := fun X ↦ log30Generic (p := 3) (q := 0) rfl X 0 0
    let rPt := cSqrt (1 - zP19 ^ 2); let rMt := cSqrt (1 - zM19 ^ 2)
    (∀ sP sM : ℝ, (sP = 1 ∨ sP = -1) → (sM = 1 ∨ sM = -1) →
      let Rt := split19 ((sP : ℂ) * rPt) ((sM : ℂ) * rMt)
      Rt ^ 2 = 1 - ex19A ^ 2 ∧
        gaSin rfl (mvArcsin rfl log30 Rt ex19A) = ex19A ∧
        (∀ s : ℝ, (s = Real.pi ∨ s = -Real.pi) →
          gaSin rfl (s • 1 - mvArcsin rfl log30 Rt ex19A) = ex19A) ∧
        gaCos rfl (mvArccos rfl log30 Rt ex19A) = ex19A ∧
        gaCos rfl (-(mvArccos rfl log30 Rt ex19A)) = ex19A) ∧
    (∀ sP₁ sM₁ sP₂ sM₂ : ℝ,
        (sP₁ = 1 ∨ sP₁ = -1) → (sM₁ = 1 ∨ sM₁ = -1) →
        (sP₂ = 1 ∨ sP₂ = -1) → (sM₂ = 1 ∨ sM₂ = -1) →
      (mvArcsin rfl log30 (split19 ((sP₁ : ℂ) * rPt) ((sM₁ : ℂ) * rMt)) ex19A =
          mvArcsin rfl log30 (split19 ((sP₂ : ℂ) * rPt) ((sM₂ : ℂ) * rMt)) ex19A ∨
        mvArccos rfl log30 (split19 ((sP₁ : ℂ) * rPt) ((sM₁ : ℂ) * rMt)) ex19A =
          mvArccos rfl log30 (split19 ((sP₂ : ℂ) * rPt) ((sM₂ : ℂ) * rMt)) ex19A) →
      sP₁ = sP₂ ∧ sM₁ = sM₂) ∧
    gaTan rfl (mvArctan rfl log30 ex19A) = ex19A ∧
    gaCot rfl (mvArccot rfl log30 ex19A) = ex19A ∧
    mvArctan rfl log30 ex19A + mvArccot rfl log30 ex19A =
      (Real.pi / 2) • (1 : CliffordAlgebra (realCliffordForm 3 0)) := by
  intro log30 rPt rMt
  obtain ⟨hs_lo, hs_hi⟩ := sqrt73_bounds
  obtain ⟨hzPr, hzPi, hzMr, hzMi⟩ := zP19_re_im
  obtain ⟨h1mzP_bounds, h1mzM_bounds⟩ := ex20_one_sub_sq_bounds
  have hzP_ne : zP19 ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp [hzPr] at this; linarith
  have hzM_ne : zM19 ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp [hzMr] at this; linarith
  have hrPt_sq : rPt ^ 2 = 1 - zP19 ^ 2 := cSqrt_sq _
  have hrMt_sq : rMt ^ 2 = 1 - zM19 ^ 2 := cSqrt_sq _
  have h1mIzP_ne : 1 - Complex.I * zP19 ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp [hzPi] at this; linarith
  have h1mIzM_ne : 1 - Complex.I * zM19 ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp [hzMi] at this; linarith
  have h1pIzP_ne : 1 + Complex.I * zP19 ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp [hzPi] at this; linarith
  have h1pIzM_ne : 1 + Complex.I * zM19 ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp [hzMi] at this; linarith
  have h1mIzP_re : (1 - Complex.I * zP19).re = 1 + zP19.im := by simp
  have h1mIzP_im : (1 - Complex.I * zP19).im = -zP19.re := by simp
  have h1mIzM_re : (1 - Complex.I * zM19).re = 1 + zM19.im := by simp
  have h1mIzM_im : (1 - Complex.I * zM19).im = -zM19.re := by simp
  have h1pIzP_re : (1 + Complex.I * zP19).re = 1 - zP19.im := by simp [sub_eq_add_neg]
  have h1pIzP_im : (1 + Complex.I * zP19).im = zP19.re := by simp
  have h1pIzM_re : (1 + Complex.I * zM19).re = 1 - zM19.im := by simp [sub_eq_add_neg]
  have h1pIzM_im : (1 + Complex.I * zM19).im = zM19.re := by simp
  have harg_1mP := arg_mem_Ioo_pos_neg (w := 1 - Complex.I * zP19)
    (by linarith [hzPi]) (by linarith [hzPr])
  have harg_1mM := arg_mem_Ioo_pos_pos (w := 1 - Complex.I * zM19)
    (by linarith [hzMi]) (by linarith [hzMr])
  have harg_1pP := arg_mem_Ioo_pos_pos (w := 1 + Complex.I * zP19)
    (by linarith [hzPi]) (by linarith [hzPr])
  have harg_1pP_gt : Real.pi / 4 < (1 + Complex.I * zP19).arg := by
    have hre_pos : 0 < (1 + Complex.I * zP19).re := by linarith [hzPi]
    have hlt : 1 < (1 + Complex.I * zP19).im / (1 + Complex.I * zP19).re := by
      rw [one_lt_div hre_pos]; linarith [hzPr, hzPi]
    have harc := Real.arctan2_of_pos (y := (1 + Complex.I * zP19).im) hre_pos
    rw [Real.arctan2_def] at harc
    rw [Complex.re_add_im _] at harc; rw [harc, ← Real.arctan_one]
    exact Real.arctan_lt_arctan_iff.mpr hlt
  have harg_1pM_lt : (1 + Complex.I * zM19).arg < -(3 * Real.pi / 4) := by
    have hre_neg : (1 + Complex.I * zM19).re < 0 := by linarith [hzMi]
    have him_neg : (1 + Complex.I * zM19).im < 0 := by linarith [hzMr]
    have hm := arg_mem_Ioo_neg_neg hre_neg him_neg
    by_contra hle
    set u := -(1 + Complex.I * zM19).arg - Real.pi / 2
    have hsc := sin_le_cos_of_mem_Icc (t := u)
      (by dsimp [u]; linarith only [hm.2]) (by dsimp [u]; linarith only [not_lt.mp hle])
    have hs : Real.sin (1 + Complex.I * zM19).arg = -Real.cos u := by
      rw [← neg_neg (Real.sin _), ← Real.sin_neg,
        show -(1 + Complex.I * zM19).arg = u + Real.pi / 2 by dsimp [u]; ring,
        Real.sin_add_pi_div_two]
    have hc : Real.cos (1 + Complex.I * zM19).arg = -Real.sin u := by
      rw [← Real.cos_neg (1 + Complex.I * zM19).arg,
        show -(1 + Complex.I * zM19).arg = u + Real.pi / 2 by dsimp [u]; ring,
        Real.cos_add_pi_div_two]
    have hsu : Real.sin u = -Real.cos (1 + Complex.I * zM19).arg := by linarith only [hc]
    have hcu : Real.cos u = -Real.sin (1 + Complex.I * zM19).arg := by linarith only [hs]
    rw [hsu, hcu, Complex.cos_arg h1pIzM_ne, Complex.sin_arg, ← neg_div, ← neg_div,
      div_le_div_iff_of_pos_right (norm_pos_iff.mpr h1pIzM_ne)] at hsc
    linarith only [hsc, hzMr, hzMi, h1pIzM_re, h1pIzM_im]
  have harg_1pM_lo : -Real.pi < (1 + Complex.I * zM19).arg := (Complex.arg_mem_Ioc _).1
  have hlog_1mIA : log30 (1 - volI (p := 3) (q := 0) rfl * ex19A) =
      split19 ((Real.log ‖1 - Complex.I * zP19‖ : ℂ) + ((1 - Complex.I * zP19).arg : ℂ) * Complex.I)
        ((Real.log ‖1 - Complex.I * zM19‖ : ℂ) +
          ((1 - Complex.I * zM19).arg : ℂ) * Complex.I) := by
    rw [ex19A_eq_split19, ← split19_volI, ← split19_one, split19_mul, split19_sub]
    exact log30Generic_split19_of_arg_sub_lt_pi h1mIzP_ne h1mIzM_ne
      (by linarith [hzPi, hzMi]) (abs_lt.mpr ⟨by linarith [harg_1mP.1, harg_1mM.2, Real.pi_pos],
        by linarith [harg_1mP.2, harg_1mM.1, Real.pi_pos]⟩)
  have hlog_1pIA : log30 (1 + volI (p := 3) (q := 0) rfl * ex19A) =
      split19 ((Real.log ‖1 + Complex.I * zP19‖ : ℂ) + ((1 + Complex.I * zP19).arg : ℂ) * Complex.I)
        ((Real.log ‖1 + Complex.I * zM19‖ : ℂ) +
          (((1 + Complex.I * zM19).arg + 2 * Real.pi : ℝ) : ℂ) * Complex.I) := by
    rw [ex19A_eq_split19, ← split19_volI, ← split19_one, split19_mul, split19_add]
    exact log30Generic_split19_of_arg_sub_gt_pi h1pIzP_ne h1pIzM_ne
      (by linarith [hzPi, hzMi]) (by linarith [harg_1pP_gt, harg_1pM_lt])
      (by linarith [harg_1pP.2, harg_1pM_lt])
  have hnsP : 50 < Complex.normSq zP19 := zP19_normSq_gt
  have hnsM_lo : 370 < Complex.normSq zM19 := zM19_normSq_bounds.1
  have hnsM_hi : Complex.normSq zM19 < 405 := zM19_normSq_bounds.2
  have h1mIziP_re : 0.99 < (1 - Complex.I * zP19⁻¹).re ∧
      (1 - Complex.I * zP19⁻¹).re < 1 := by
    have hre : (1 - Complex.I * zP19⁻¹).re = 1 - zP19.im / Complex.normSq zP19 := by
      simp [Complex.inv_im]; ring
    rw [hre]
    have hlt1 : zP19.im / Complex.normSq zP19 < 0.01 := by
      rw [div_lt_iff₀ (by linarith)]; linarith [hzPi]
    have hpos : 0 < zP19.im / Complex.normSq zP19 := div_pos (by linarith [hzPi]) (by linarith)
    exact ⟨by linarith, by linarith⟩
  have h1mIziM_re : 0 < (1 - Complex.I * zM19⁻¹).re ∧
      (1 - Complex.I * zM19⁻¹).re < 0.96 := by
    have hre : (1 - Complex.I * zM19⁻¹).re = 1 - zM19.im / Complex.normSq zM19 := by
      simp [Complex.inv_im]; ring
    rw [hre]
    have hgt : 0.04 < zM19.im / Complex.normSq zM19 := by
      rw [lt_div_iff₀ (by linarith)]; linarith [hzMi]
    have hlt : zM19.im / Complex.normSq zM19 < 1 := by
      rw [div_lt_one (by linarith)]; linarith [hzMi]
    exact ⟨by linarith, by linarith⟩
  have h1pIziP_re : 1 < (1 + Complex.I * zP19⁻¹).re ∧
      (1 + Complex.I * zP19⁻¹).re < 1.01 := by
    have hre : (1 + Complex.I * zP19⁻¹).re = 1 + zP19.im / Complex.normSq zP19 := by
      simp [Complex.inv_im]; ring
    rw [hre]
    have hlt1 : zP19.im / Complex.normSq zP19 < 0.01 := by
      rw [div_lt_iff₀ (by linarith)]; linarith [hzPi]
    have hpos : 0 < zP19.im / Complex.normSq zP19 := div_pos (by linarith [hzPi]) (by linarith)
    exact ⟨by linarith, by linarith⟩
  have h1pIziM_re : 1.04 < (1 + Complex.I * zM19⁻¹).re := by
    have hre : (1 + Complex.I * zM19⁻¹).re = 1 + zM19.im / Complex.normSq zM19 := by
      simp [Complex.inv_im]; ring
    rw [hre]
    have hgt : 0.04 < zM19.im / Complex.normSq zM19 := by
      rw [lt_div_iff₀ (by linarith)]; linarith [hzMi]
    linarith
  have h1mIziP_im : (1 - Complex.I * zP19⁻¹).im < 0 := by
    have him : (1 - Complex.I * zP19⁻¹).im = -zP19.re / Complex.normSq zP19 := by
      simp [Complex.inv_re]; ring
    rw [him]; exact div_neg_of_neg_of_pos (by linarith [hzPr]) (by linarith)
  have h1mIziM_im : 0 < (1 - Complex.I * zM19⁻¹).im := by
    have him : (1 - Complex.I * zM19⁻¹).im = -zM19.re / Complex.normSq zM19 := by
      simp [Complex.inv_re]; ring
    rw [him]; exact div_pos (by linarith [hzMr]) (by linarith)
  have h1pIziP_im : 0 < (1 + Complex.I * zP19⁻¹).im := by
    have him : (1 + Complex.I * zP19⁻¹).im = zP19.re / Complex.normSq zP19 := by
      simp [Complex.inv_re]
    rw [him]; exact div_pos (by linarith [hzPr]) (by linarith)
  have h1pIziM_im : (1 + Complex.I * zM19⁻¹).im < 0 := by
    have him : (1 + Complex.I * zM19⁻¹).im = zM19.re / Complex.normSq zM19 := by
      simp [Complex.inv_re]
    rw [him]; exact div_neg_of_neg_of_pos (by linarith [hzMr]) (by linarith)
  have h1miP_ne : 1 - Complex.I * zP19⁻¹ ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; rw [Complex.zero_re] at this; linarith [h1mIziP_re.1]
  have h1miM_ne : 1 - Complex.I * zM19⁻¹ ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; rw [Complex.zero_re] at this; linarith [h1mIziM_re.1]
  have h1piP_ne : 1 + Complex.I * zP19⁻¹ ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; rw [Complex.zero_re] at this; linarith [h1pIziP_re.1]
  have h1piM_ne : 1 + Complex.I * zM19⁻¹ ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; rw [Complex.zero_re] at this; linarith [h1pIziM_re]
  have harg_1miP := arg_mem_Ioo_pos_neg (by linarith [h1mIziP_re.1]) h1mIziP_im
  have harg_1miM := arg_mem_Ioo_pos_pos h1mIziM_re.1 h1mIziM_im
  have harg_1piP := arg_mem_Ioo_pos_pos (by linarith [h1pIziP_re.1]) h1pIziP_im
  have harg_1piM := arg_mem_Ioo_pos_neg (by linarith [h1pIziM_re]) h1pIziM_im
  have hlog_1miIA : log30 (1 - volI (p := 3) (q := 0) rfl * Ring.inverse ex19A) =
      split19 ((Real.log ‖1 - Complex.I * zP19⁻¹‖ : ℂ) +
          ((1 - Complex.I * zP19⁻¹).arg : ℂ) * Complex.I)
        ((Real.log ‖1 - Complex.I * zM19⁻¹‖ : ℂ) +
          ((1 - Complex.I * zM19⁻¹).arg : ℂ) * Complex.I) := by
    rw [ex19A_inv, ← split19_volI, ← split19_one, split19_mul, split19_sub]
    exact log30Generic_split19_of_arg_sub_lt_pi h1miP_ne h1miM_ne
      (by linarith [h1mIziP_re.1, h1mIziM_re.2])
      (abs_lt.mpr ⟨by linarith [harg_1miP.1, harg_1miM.2, Real.pi_pos],
        by linarith [harg_1miP.2, harg_1miM.1, Real.pi_pos]⟩)
  have hlog_1piIA : log30 (1 + volI (p := 3) (q := 0) rfl * Ring.inverse ex19A) =
      split19 ((Real.log ‖1 + Complex.I * zP19⁻¹‖ : ℂ) +
          ((1 + Complex.I * zP19⁻¹).arg : ℂ) * Complex.I)
        ((Real.log ‖1 + Complex.I * zM19⁻¹‖ : ℂ) +
          ((1 + Complex.I * zM19⁻¹).arg : ℂ) * Complex.I) := by
    rw [ex19A_inv, ← split19_volI, ← split19_one, split19_mul, split19_add]
    exact log30Generic_split19_of_arg_sub_lt_pi h1piP_ne h1piM_ne
      (by linarith [h1pIziP_re.2, h1pIziM_re])
      (abs_lt.mpr ⟨by linarith [harg_1piP.1, harg_1piM.2, Real.pi_pos],
        by linarith [harg_1piP.2, harg_1piM.1, Real.pi_pos]⟩)
  have hexp_1m : NormedSpace.exp (log30 (1 - volI rfl * ex19A)) = 1 - volI rfl * ex19A := by
    rw [hlog_1mIA, split19_exp, cExp_log_eq h1mIzP_ne, cExp_log_eq h1mIzM_ne,
      ex19A_eq_split19, ← split19_volI, ← split19_one, split19_mul, split19_sub]
  have hexp_1p : NormedSpace.exp (log30 (1 + volI rfl * ex19A)) = 1 + volI rfl * ex19A := by
    rw [hlog_1pIA, split19_exp, cExp_log_eq h1pIzP_ne]
    have hM_exp : Complex.exp ((Real.log ‖1 + Complex.I * zM19‖ : ℂ) +
        (((1 + Complex.I * zM19).arg + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        1 + Complex.I * zM19 := by
      rw [show (((1 + Complex.I * zM19).arg + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
        ((1 + Complex.I * zM19).arg : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
        ← add_assoc, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, cExp_log_eq h1pIzM_ne]
    rw [hM_exp, ex19A_eq_split19, ← split19_volI, ← split19_one, split19_mul, split19_add]
  have hexp_1mi : NormedSpace.exp (log30 (1 - volI rfl * Ring.inverse ex19A)) =
      1 - volI rfl * Ring.inverse ex19A := by
    rw [hlog_1miIA, split19_exp, cExp_log_eq h1miP_ne, cExp_log_eq h1miM_ne,
      ex19A_inv, ← split19_volI, ← split19_one, split19_mul, split19_sub]
  have hexp_1pi : NormedSpace.exp (log30 (1 + volI rfl * Ring.inverse ex19A)) =
      1 + volI rfl * Ring.inverse ex19A := by
    rw [hlog_1piIA, split19_exp, cExp_log_eq h1piP_ne, cExp_log_eq h1piM_ne,
      ex19A_inv, ← split19_volI, ← split19_one, split19_mul, split19_add]
  have hAne : ex19A ≠ 0 := fun h ↦ by
    have := congrArg (coeff0 rfl) h; rw [ex19A_def, coeff0_ofCoeffs] at this; simp at this
  refine ⟨?_, ?_, gaTan_mvArctan rfl hI_30 hexp_1m hexp_1p
      (by rw [hlog_1mIA, hlog_1pIA]; exact split19_commute _ _ _ _),
    gaCot_mvArccot rfl hI_30 (ex19A_eq_split19 ▸ split19_isUnit hzP_ne hzM_ne)
      hexp_1mi hexp_1pi (by rw [hlog_1miIA, hlog_1piIA]; exact split19_commute _ _ _ _), ?_⟩
  · intro sP sM hsP hsM Rt
    have hsP_sq : (sP : ℂ) ^ 2 = 1 := by rcases hsP with rfl | rfl <;> norm_num
    have hsM_sq : (sM : ℂ) ^ 2 = 1 := by rcases hsM with rfl | rfl <;> norm_num
    have hRt_sq : Rt ^ 2 = 1 - ex19A ^ 2 := by
      dsimp [Rt]; rw [split19_pow, ex19A_eq_split19, split19_pow, ← split19_one, split19_sub,
        mul_pow, hsP_sq, one_mul, hrPt_sq, mul_pow, hsM_sq, one_mul, hrMt_sq]
    have hAI_R : ex19A * volI (p := 3) (q := 0) rfl + Rt =
        split19 (zP19 * Complex.I + (sP : ℂ) * cSqrt (1 - zP19 ^ 2))
          (zM19 * Complex.I + (sM : ℂ) * cSqrt (1 - zM19 ^ 2)) := by
      dsimp [Rt, rPt, rMt]; rw [ex19A_eq_split19, ← split19_volI, split19_mul, split19_add]
    have hexp : NormedSpace.exp (log30 (ex19A * volI rfl + Rt)) = ex19A * volI rfl + Rt := by
      rw [hAI_R]
      exact ex20_sin_exp sP sM hsP hsM
    have hsn := gaSin_mvArcsin rfl hI_30 (pow_two Rt ▸ hRt_sq)
      (ex19A_eq_split19 ▸ split19_commute _ _ _ _) hexp
    have hcs := gaCos_mvArccos rfl hI_30 (pow_two Rt ▸ hRt_sq)
      (ex19A_eq_split19 ▸ split19_commute _ _ _ _) hexp
    refine ⟨hRt_sq, hsn, fun s hs ↦ ?_, hcs, (gaCos_neg rfl _).trans hcs⟩
    rw [gaSin_pi_sub rfl hI_30 s hs, hsn]
  · intro sP₁ sM₁ sP₂ sM₂ hsP1 hsM1 hsP2 hsM2 hdisj
    have hI_inj : ∀ a b : CliffordAlgebra (realCliffordForm 3 0),
        -(volI (p := 3) (q := 0) rfl) * a =
          -(volI (p := 3) (q := 0) rfl) * b → a = b := fun a b h ↦ by
      have hm := congrArg (fun X ↦ volI (p := 3) (q := 0) rfl * X) h
      simpa only [← mul_assoc, mul_neg, volI_sq_neg_one rfl hI_30, neg_neg, one_mul] using hm
    have hI_inj' : ∀ a b : CliffordAlgebra (realCliffordForm 3 0),
        (Real.pi / 2) • 1 + volI (p := 3) (q := 0) rfl * a =
          (Real.pi / 2) • 1 + volI (p := 3) (q := 0) rfl * b → a = b := fun a b h ↦ by
      have hm := congrArg (fun X ↦ volI (p := 3) (q := 0) rfl * (X - (Real.pi / 2) • 1)) h
      simp only [add_sub_cancel_left, ← mul_assoc, volI_sq_neg_one rfl hI_30, neg_one_mul] at hm
      exact neg_inj.mp hm
    have hlog_eq : log30 (ex19A * volI rfl + split19 ((sP₁ : ℂ) * rPt) ((sM₁ : ℂ) * rMt)) =
        log30 (ex19A * volI rfl + split19 ((sP₂ : ℂ) * rPt) ((sM₂ : ℂ) * rMt)) := by
      rcases hdisj with h1 | h2
      · rw [mvArcsin_def, mvArcsin_def] at h1; exact hI_inj _ _ h1
      · rw [mvArccos_def, mvArccos_def] at h2; exact hI_inj' _ _ h2
    have he := congrArg NormedSpace.exp hlog_eq
    have hexp1 := ex20_sin_exp sP₁ sM₁ hsP1 hsM1
    have hexp2 := ex20_sin_exp sP₂ sM₂ hsP2 hsM2
    dsimp only at hexp1 hexp2
    have hAI_R : ∀ a b : ℝ,
        ex19A * volI (p := 3) (q := 0) rfl + split19 ((a : ℂ) * rPt) ((b : ℂ) * rMt) =
          split19 (zP19 * Complex.I + (a : ℂ) * cSqrt (1 - zP19 ^ 2))
            (zM19 * Complex.I + (b : ℂ) * cSqrt (1 - zM19 ^ 2)) := fun a b ↦ by
      dsimp [rPt, rMt]; rw [ex19A_eq_split19, ← split19_volI, split19_mul, split19_add]
    rw [hAI_R sP₁ sM₁, hexp1, hAI_R sP₂ sM₂, hexp2, split19_inj] at he
    have hrPt_ne : rPt ≠ 0 := fun h ↦ by
      have := congrArg (fun z : ℂ ↦ z ^ 2) h; rw [hrPt_sq, zero_pow (by norm_num)] at this
      have := congrArg Complex.re this; rw [Complex.zero_re] at this; linarith [h1mzP_bounds.1]
    have hrMt_ne : rMt ≠ 0 := fun h ↦ by
      have := congrArg (fun z : ℂ ↦ z ^ 2) h; rw [hrMt_sq, zero_pow (by norm_num)] at this
      have := congrArg Complex.re this; rw [Complex.zero_re] at this; linarith [h1mzM_bounds.1]
    have hP_eq : ((sP₁ - sP₂ : ℝ) : ℂ) * rPt = 0 := by
      push_cast; dsimp only [rPt]; linear_combination he.1
    have hM_eq : ((sM₁ - sM₂ : ℝ) : ℂ) * rMt = 0 := by
      push_cast; dsimp only [rMt]; linear_combination he.2
    exact ⟨sub_eq_zero.mp (Complex.ofReal_eq_zero.mp
        ((mul_eq_zero.mp hP_eq).resolve_right hrPt_ne)),
      sub_eq_zero.mp (Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hM_eq).resolve_right hrMt_ne))⟩
  · rw [mvArctan_def, mvArccot_def]; simp only [hAne, ↓reduceIte]
    rw [hlog_1mIA, hlog_1pIA, hlog_1miIA, hlog_1piIA, ← split19_volI,
      show (1 / 2 : ℝ) • split19 Complex.I Complex.I = split19 (Complex.I / 2) (Complex.I / 2) by
        rw [split19_smul]; congr 1 <;> push_cast <;> ring]
    simp only [split19_sub, split19_mul, split19_add]
    have hexp_1pM' : Complex.exp ((Real.log ‖1 + Complex.I * zM19‖ : ℂ) +
        (((1 + Complex.I * zM19).arg + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        1 + Complex.I * zM19 := by
      rw [show (((1 + Complex.I * zM19).arg + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
        ((1 + Complex.I * zM19).arg : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
        ← add_assoc, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, cExp_log_eq h1pIzM_ne]
    rw [ex20_tan_sum_block hzP_ne h1mIzP_ne h1pIzP_ne
        (cExp_log_eq h1mIzP_ne) (cExp_log_eq h1pIzP_ne) (cExp_log_eq h1miP_ne)
        (cExp_log_eq h1piP_ne)
        (by linarith [harg_1mP.1, harg_1pP.2, harg_1miP.1, harg_1piP.2, Real.pi_pos])
        (by linarith [harg_1mP.2, harg_1pP.1, harg_1miP.2, harg_1piP.1, Real.pi_pos]),
      ex20_tan_sum_block hzM_ne h1mIzM_ne h1pIzM_ne
        (cExp_log_eq h1mIzM_ne) hexp_1pM' (cExp_log_eq h1miM_ne) (cExp_log_eq h1piM_ne)
        (by linarith [harg_1mM.1, harg_1pM_lt, harg_1miM.1, harg_1piM.2, Real.pi_pos])
        (by linarith [harg_1mM.2, harg_1pM_lo, harg_1miM.2, harg_1piM.1, Real.pi_pos]),
      ← split19_one, split19_smul]; simp

end Example20

end Papers.arxiv_2305_09469

end
