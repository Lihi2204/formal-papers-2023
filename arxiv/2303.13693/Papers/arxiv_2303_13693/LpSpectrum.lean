module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Costabel, "Convergence of a simple
   discretization of the finite Hilbert transformation", arXiv:2303.13693,
   https://arxiv.org/abs/2303.13693v2, DOI: https://doi.org/10.1016/j.camwa.2023.09.004. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13693.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Spectral Geometry of the Finite Hilbert Transform in $L^p(\Omega)$ (Section 2.2)

This module formalizes Section 2.2 of Martin Costabel's
*Convergence of a simple discretization of the finite Hilbert transformation*
(`arXiv:2303.13693v2`):

1. **Koppelman–Pincus generalized eigenfunctions (`genEigenfun`)**:
   $g_\xi(x) = \frac{1}{\pi}\sqrt{\frac{b - a}{2(x - a)(b - x)}}
   \exp\left(\frac{i}{2\pi}\log\frac{\xi + 1}{1 - \xi}\log\frac{x - a}{b - x}\right)$
   for $\xi \in (-1, 1)$ and $x \in (a, b)$.
2. **Spectral circle arcs (`circleArc`)**:
   $C_{\alpha_0} = \{\lambda \in \mathbb{C} \mid
   \frac{\lambda + 1}{\lambda - 1} = e^{2\pi i\alpha}, \mathrm{Re}\,\alpha = \alpha_0\}$,
   connecting $-1$ and $1$, lying inside the open unit disk for $\frac{1}{4} < \alpha_0 <
   \frac{3}{4}$, outside the closed unit disk for $\alpha_0 \in (0, \frac{1}{4}) \cup
   (\frac{3}{4}, 1)$, and degenerating to $(-1, 1)$ at $\alpha_0 = \frac{1}{2}$.
3. **Endpoint-singular $L^p(\Omega)$ eigenfunctions (`lpEigenfun`)**:
   $u(x) = (x - a)^{-\alpha} (b - x)^{\alpha - 1}$ and the sharp $L^p(a, b)$ integrability
   criterion $1 - \frac{1}{p} < \mathrm{Re}\,\alpha < \frac{1}{p}$ ($1 \le p < \infty$), together
   with its invariance under Hölder conjugation $p \mapsto \frac{p}{p - 1}$ and degeneracy at
   $p = 2$.

## Main declarations

- `Papers.arxiv_2303_13693.genEigenfun`, `Papers.arxiv_2303_13693.circleArc`,
  `Papers.arxiv_2303_13693.lpEigenfun`.
- `Papers.arxiv_2303_13693.mem_circleArc_of_eq_neg_I_mul_cot`,
  `Papers.arxiv_2303_13693.norm_lt_one_of_mem_circleArc`,
  `Papers.arxiv_2303_13693.one_lt_norm_of_mem_circleArc`,
  `Papers.arxiv_2303_13693.mem_Ioo_neg_one_one_of_mem_circleArc_half`.
- `Papers.arxiv_2303_13693.norm_lpEigenfun_of_mem_Ioo`,
  `Papers.arxiv_2303_13693.memLp_lpEigenfun_iff`,
  `Papers.arxiv_2303_13693.memLp_lpEigenfun_conjExponent_iff`,
  `Papers.arxiv_2303_13693.not_memLp_lpEigenfun_two`.

## Source correspondence

- `Conv1D-v2.tex` (`arXiv:2303.13693v2`), Section 2.2: `genEigenfun`, `circleArc`, `lpEigenfun`,
  `mem_circleArc_of_eq_neg_I_mul_cot`, `norm_lt_one_of_mem_circleArc`,
  `one_lt_norm_of_mem_circleArc`, `mem_Ioo_neg_one_one_of_mem_circleArc_half`,
  `memLp_lpEigenfun_iff`, `memLp_lpEigenfun_conjExponent_iff`, `not_memLp_lpEigenfun_two`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Real Interval
open Complex MeasureTheory Set Filter Topology

namespace Papers.arxiv_2303_13693

/-! ### 1. Generalized Eigenfunctions and Spectral Circle Arcs -/

/-- Koppelman–Pincus generalized eigenfunctions $g_\xi(x)$ for $\xi \in (-1, 1)$ on $(a, b)$
from Section 2.2. -/
def genEigenfun (a b ξ x : ℝ) : ℂ :=
  ((1 / Real.pi * Real.sqrt ((b - a) / (2 * (x - a) * (b - x))) : ℝ) : ℂ) *
    Complex.exp ((Complex.I / (2 * Real.pi)) *
      (Real.log ((ξ + 1) / (1 - ξ)) : ℂ) * (Real.log ((x - a) / (b - x)) : ℂ))

/-- Unfolding lemma for `genEigenfun`. -/
theorem genEigenfun_def (a b ξ x : ℝ) :
    genEigenfun a b ξ x =
      ((1 / Real.pi * Real.sqrt ((b - a) / (2 * (x - a) * (b - x))) : ℝ) : ℂ) *
        Complex.exp ((Complex.I / (2 * Real.pi)) *
          (Real.log ((ξ + 1) / (1 - ξ)) : ℂ) * (Real.log ((x - a) / (b - x)) : ℂ)) :=
  rfl

/-- Spectral circle arc $C_{\alpha_0} = \{\lambda \in \mathbb{C} \mid
\frac{\lambda + 1}{\lambda - 1} = e^{2\pi i\alpha}, \mathrm{Re}\,\alpha = \alpha_0\}$
connecting $-1$ and $1$ from Section 2.2. -/
def circleArc (α₀ : ℝ) : Set ℂ :=
  {lam : ℂ | lam ≠ 1 ∧ ∃ α : ℂ, α.re = α₀ ∧
    (lam + 1) / (lam - 1) = Complex.exp (2 * Real.pi * Complex.I * α)}

/-- Unfolding lemma for `circleArc`. -/
theorem mem_circleArc_iff (α₀ : ℝ) (lam : ℂ) :
    lam ∈ circleArc α₀ ↔
      lam ≠ 1 ∧ ∃ α : ℂ, α.re = α₀ ∧
        (lam + 1) / (lam - 1) = Complex.exp (2 * Real.pi * Complex.I * α) :=
  Iff.rfl

/-- Exponent–eigenvalue parametrization $\lambda = -i \cot(\pi\alpha)$ gives
$\frac{\lambda + 1}{\lambda - 1} = e^{2\pi i\alpha}$ and $\lambda \in C_{\mathrm{Re}\,\alpha}$. -/
theorem mem_circleArc_of_eq_neg_I_mul_cot {α : ℂ} (hsin : Complex.sin (Real.pi * α) ≠ 0) :
    -Complex.I * Complex.cot (Real.pi * α) ∈ circleArc α.re := by
  set z : ℂ := Real.pi * α
  have hcos_sub_sin : Complex.cos z - Complex.I * Complex.sin z = Complex.exp (-z * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
  have hcos_add_sin : Complex.cos z + Complex.I * Complex.sin z = Complex.exp (z * Complex.I) := by
    rw [Complex.exp_mul_I]; ring
  have hexp2 : Complex.exp (2 * Real.pi * Complex.I * α) =
      Complex.exp (z * Complex.I) / Complex.exp (-z * Complex.I) := by
    rw [← Complex.exp_sub]; congr 1; simp only [z]; ring
  have hdiff : Complex.cos z + Complex.I * Complex.sin z -
      (Complex.cos z - Complex.I * Complex.sin z) = 2 * Complex.I * Complex.sin z := by ring
  have hne_sub : Complex.cos z - Complex.I * Complex.sin z ≠ 0 := by
    rw [hcos_sub_sin]; exact Complex.exp_ne_zero _
  have hne_diff : Complex.cos z + Complex.I * Complex.sin z -
      (Complex.cos z - Complex.I * Complex.sin z) ≠ 0 := by
    rw [hdiff]; exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hsin
  have hcot : -Complex.I * Complex.cot z =
      (Complex.exp (2 * Real.pi * Complex.I * α) + 1) /
        (Complex.exp (2 * Real.pi * Complex.I * α) - 1) := by
    rw [Complex.cot_eq_cos_div_sin, hexp2, ← hcos_add_sin, ← hcos_sub_sin]
    field_simp [hsin, hne_sub, hne_diff]
    linear_combination (-2 * Complex.cos z * Complex.sin z) * Complex.I_sq
  have hexp_ne : Complex.exp (2 * Real.pi * Complex.I * α) ≠ 1 := by
    intro h1
    rw [h1, sub_self, div_zero] at hcot
    have h0 : Complex.cos z = 0 := by
      rw [Complex.cot_eq_cos_div_sin] at hcot
      have hmul := mul_eq_zero.mp hcot
      rcases hmul with hI | hdiv
      · exact absurd hI (neg_ne_zero.mpr Complex.I_ne_zero)
      · exact (div_eq_zero_iff.mp hdiv).resolve_right hsin
    have h1' := Complex.sin_sq_add_cos_sq z
    rw [h0] at h1'
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h1'
    have hsin1 : Complex.sin z = 1 ∨ Complex.sin z = -1 := sq_eq_one_iff.mp h1'
    rw [hexp2, ← hcos_add_sin, ← hcos_sub_sin, h0] at h1
    rcases hsin1 with hs | hs
    · simp only [hs, zero_add, mul_one, zero_sub, div_neg, div_self Complex.I_ne_zero] at h1
      norm_num at h1
    · simp only [hs, zero_add, mul_neg, mul_one, zero_sub, neg_neg, neg_div] at h1
      rw [div_self Complex.I_ne_zero] at h1
      norm_num at h1
  refine ⟨?_, α, rfl, ?_⟩
  · rw [hcot]
    intro hlam1
    have hmul := (div_eq_one_iff_eq (sub_ne_zero.mpr hexp_ne)).mp hlam1
    have h2 : (2 : ℂ) = 0 := by linear_combination hmul
    norm_num at h2
  · rw [hcot]
    have hsub1 : (Complex.exp (2 * Real.pi * Complex.I * α) + 1) /
        (Complex.exp (2 * Real.pi * Complex.I * α) - 1) - 1 =
        2 / (Complex.exp (2 * Real.pi * Complex.I * α) - 1) := by
      field_simp [sub_ne_zero.mpr hexp_ne]; ring
    have hadd1 : (Complex.exp (2 * Real.pi * Complex.I * α) + 1) /
        (Complex.exp (2 * Real.pi * Complex.I * α) - 1) + 1 =
        2 * Complex.exp (2 * Real.pi * Complex.I * α) /
          (Complex.exp (2 * Real.pi * Complex.I * α) - 1) := by
      field_simp [sub_ne_zero.mpr hexp_ne]; ring
    rw [hadd1, hsub1]
    field_simp [sub_ne_zero.mpr hexp_ne]

/-- Algebraic identity $\frac{-i\cot(\pi\alpha) + 1}{-i\cot(\pi\alpha) - 1} = e^{2\pi i\alpha}$
for $\sin(\pi\alpha) \ne 0$. -/
theorem neg_I_mul_cot_cayley {α : ℂ} (hsin : Complex.sin (Real.pi * α) ≠ 0) :
    (-Complex.I * Complex.cot (Real.pi * α) + 1) /
        (-Complex.I * Complex.cot (Real.pi * α) - 1) =
      Complex.exp (2 * Real.pi * Complex.I * α) := by
  set z : ℂ := Real.pi * α
  have hcos_sub_sin : Complex.cos z - Complex.I * Complex.sin z = Complex.exp (-z * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
  have hcos_add_sin : Complex.cos z + Complex.I * Complex.sin z = Complex.exp (z * Complex.I) := by
    rw [Complex.exp_mul_I]; ring
  have hexp2 : Complex.exp (2 * Real.pi * Complex.I * α) =
      Complex.exp (z * Complex.I) / Complex.exp (-z * Complex.I) := by
    rw [← Complex.exp_sub]; congr 1; simp only [z]; ring
  have hdiff : Complex.cos z + Complex.I * Complex.sin z -
      (Complex.cos z - Complex.I * Complex.sin z) = 2 * Complex.I * Complex.sin z := by ring
  have hne_sub : Complex.cos z - Complex.I * Complex.sin z ≠ 0 := by
    rw [hcos_sub_sin]; exact Complex.exp_ne_zero _
  have hne_diff : Complex.cos z + Complex.I * Complex.sin z -
      (Complex.cos z - Complex.I * Complex.sin z) ≠ 0 := by
    rw [hdiff]; exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hsin
  have hcot : -Complex.I * Complex.cot z =
      (Complex.exp (2 * Real.pi * Complex.I * α) + 1) /
        (Complex.exp (2 * Real.pi * Complex.I * α) - 1) := by
    rw [Complex.cot_eq_cos_div_sin, hexp2, ← hcos_add_sin, ← hcos_sub_sin]
    field_simp [hsin, hne_sub, hne_diff]
    linear_combination (-2 * Complex.cos z * Complex.sin z) * Complex.I_sq
  have hexp_ne : Complex.exp (2 * Real.pi * Complex.I * α) ≠ 1 := by
    intro h1
    rw [h1, sub_self, div_zero] at hcot
    have h0 : Complex.cos z = 0 := by
      rw [Complex.cot_eq_cos_div_sin] at hcot
      have hmul := mul_eq_zero.mp hcot
      rcases hmul with hI | hdiv
      · exact absurd hI (neg_ne_zero.mpr Complex.I_ne_zero)
      · exact (div_eq_zero_iff.mp hdiv).resolve_right hsin
    have h1' := Complex.sin_sq_add_cos_sq z
    rw [h0] at h1'
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h1'
    have hsin1 : Complex.sin z = 1 ∨ Complex.sin z = -1 := sq_eq_one_iff.mp h1'
    rw [hexp2, ← hcos_add_sin, ← hcos_sub_sin, h0] at h1
    rcases hsin1 with hs | hs
    · simp only [hs, zero_add, mul_one, zero_sub, div_neg, div_self Complex.I_ne_zero] at h1
      norm_num at h1
    · simp only [hs, zero_add, mul_neg, mul_one, zero_sub, neg_neg, neg_div] at h1
      rw [div_self Complex.I_ne_zero] at h1
      norm_num at h1
  rw [hcot]
  have hsub1 : (Complex.exp (2 * Real.pi * Complex.I * α) + 1) /
      (Complex.exp (2 * Real.pi * Complex.I * α) - 1) - 1 =
      2 / (Complex.exp (2 * Real.pi * Complex.I * α) - 1) := by
    field_simp [sub_ne_zero.mpr hexp_ne]; ring
  have hadd1 : (Complex.exp (2 * Real.pi * Complex.I * α) + 1) /
      (Complex.exp (2 * Real.pi * Complex.I * α) - 1) + 1 =
      2 * Complex.exp (2 * Real.pi * Complex.I * α) /
        (Complex.exp (2 * Real.pi * Complex.I * α) - 1) := by
    field_simp [sub_ne_zero.mpr hexp_ne]; ring
  rw [hadd1, hsub1]
  field_simp [sub_ne_zero.mpr hexp_ne]

/-- Equivalence $\frac{\lambda + 1}{\lambda - 1} = e^{2\pi i\alpha} \iff
\lambda = -i \cot(\pi\alpha)$ for $\lambda \ne 1$ and $\sin(\pi\alpha) \ne 0$ (Section 2.2). -/
theorem eq_neg_I_mul_cot_iff {lam α : ℂ} (hlam : lam ≠ 1)
    (hsin : Complex.sin (Real.pi * α) ≠ 0) :
    (lam + 1) / (lam - 1) = Complex.exp (2 * Real.pi * Complex.I * α) ↔
      lam = -Complex.I * Complex.cot (Real.pi * α) := by
  have hcot_exp : (-Complex.I * Complex.cot (Real.pi * α) + 1) /
      (-Complex.I * Complex.cot (Real.pi * α) - 1) =
      Complex.exp (2 * Real.pi * Complex.I * α) := neg_I_mul_cot_cayley hsin
  constructor
  · intro hw
    have h1 : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam
    set μ : ℂ := -Complex.I * Complex.cot (Real.pi * α)
    have hμ1 : μ ≠ 1 := (mem_circleArc_of_eq_neg_I_mul_cot hsin).1
    have h2 : μ - 1 ≠ 0 := sub_ne_zero.mpr hμ1
    have heq : (lam + 1) / (lam - 1) = (μ + 1) / (μ - 1) := hw.trans hcot_exp.symm
    rw [div_eq_div_iff h1 h2] at heq
    have hdiff : 2 * (lam - μ) = 0 := by linear_combination -heq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left two_ne_zero)
  · rintro rfl
    exact hcot_exp

private lemma normSq_lam_sub_one_mul_re_exp {lam w : ℂ} (hlam : lam ≠ 1)
    (hw : (lam + 1) / (lam - 1) = w) :
    Complex.normSq lam - 1 = 4 * w.re / Complex.normSq (w - 1) := by
  have h1 : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam
  have hlam_eq : lam + 1 = w * (lam - 1) := (div_eq_iff h1).mp hw
  have hw1 : w - 1 ≠ 0 := by
    intro h0
    have hw_eq : w = 1 := sub_eq_zero.mp h0
    rw [hw_eq, one_mul] at hlam_eq
    have h2 : (2 : ℂ) = 0 := by linear_combination hlam_eq
    norm_num at h2
  have hlam_sol : lam = (w + 1) / (w - 1) := by
    rw [eq_div_iff hw1]
    linear_combination -hlam_eq
  rw [hlam_sol, Complex.normSq_div]
  have hnum : Complex.normSq (w + 1) - Complex.normSq (w - 1) = 4 * w.re := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.add_im,
      Complex.one_im, add_zero, Complex.sub_re, Complex.sub_im, sub_zero]
    ring
  have hden : Complex.normSq (w - 1) ≠ 0 := (Complex.normSq_pos.mpr hw1).ne'
  field_simp [hden]
  linarith

/-- For $\frac{1}{4} < \alpha_0 < \frac{3}{4}$, the circle arc $C_{\alpha_0}$ lies strictly
inside the open unit disk ($\|\lambda\| < 1$). -/
theorem norm_lt_one_of_mem_circleArc {α₀ : ℝ} (hlo : 1 / 4 < α₀) (hhi : α₀ < 3 / 4)
    {lam : ℂ} (hlam : lam ∈ circleArc α₀) :
    ‖lam‖ < 1 := by
  rcases hlam with ⟨hlam1, α, rfl, hw⟩
  set w : ℂ := Complex.exp (2 * Real.pi * Complex.I * α)
  have harg : (2 * Real.pi * Complex.I * α).im = 2 * Real.pi * α.re := by
    simp [Complex.mul_im, mul_comm]
  have hre_w : w.re = Real.exp (-2 * Real.pi * α.im) * Real.cos (2 * Real.pi * α.re) := by
    simp only [w, Complex.exp_re, harg]
    congr 2
    simp [Complex.mul_re]
  have hcos_neg : Real.cos (2 * Real.pi * α.re) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hw1 : w - 1 ≠ 0 := by
    intro h0
    have hw_eq : w = 1 := sub_eq_zero.mp h0
    have hmul := (div_eq_one_iff_eq (sub_ne_zero.mpr hlam1)).mp (hw.trans hw_eq)
    have h2 : (2 : ℂ) = 0 := by linear_combination hmul
    norm_num at h2
  have hnsq := normSq_lam_sub_one_mul_re_exp hlam1 hw
  have hlt0 : Complex.normSq lam - 1 < 0 := by
    rw [hnsq, hre_w]
    have hnum_neg : 4 * (Real.exp (-2 * Real.pi * α.im) * Real.cos (2 * Real.pi * α.re)) < 0 := by
      nlinarith [Real.exp_pos (-2 * Real.pi * α.im)]
    exact div_neg_of_neg_of_pos hnum_neg (Complex.normSq_pos.mpr hw1)
  have hnsq_lt : ‖lam‖ ^ 2 < 1 := by
    rw [← Complex.normSq_eq_norm_sq]; linarith
  nlinarith [norm_nonneg lam]

/-- For $\alpha_0 \in (0, \frac{1}{4}) \cup (\frac{3}{4}, 1)$, the circle arc $C_{\alpha_0}$ lies
strictly outside the closed unit disk ($1 < \|\lambda\|$). -/
theorem one_lt_norm_of_mem_circleArc {α₀ : ℝ}
    (hα₀ : (0 < α₀ ∧ α₀ < 1 / 4) ∨ (3 / 4 < α₀ ∧ α₀ < 1))
    {lam : ℂ} (hlam : lam ∈ circleArc α₀) :
    1 < ‖lam‖ := by
  rcases hlam with ⟨hlam1, α, rfl, hw⟩
  set w : ℂ := Complex.exp (2 * Real.pi * Complex.I * α)
  have harg : (2 * Real.pi * Complex.I * α).im = 2 * Real.pi * α.re := by
    simp [Complex.mul_im, mul_comm]
  have hre_w : w.re = Real.exp (-2 * Real.pi * α.im) * Real.cos (2 * Real.pi * α.re) := by
    simp only [w, Complex.exp_re, harg]
    congr 2
    simp [Complex.mul_re]
  have hcos_pos : 0 < Real.cos (2 * Real.pi * α.re) := by
    rcases hα₀ with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    · have hper : Real.cos (2 * Real.pi * α.re) = Real.cos (2 * Real.pi * α.re - 2 * Real.pi) :=
        (Real.cos_sub_two_pi _).symm
      rw [hper]
      exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hw1 : w - 1 ≠ 0 := by
    intro h0
    have hw_eq : w = 1 := sub_eq_zero.mp h0
    have hmul := (div_eq_one_iff_eq (sub_ne_zero.mpr hlam1)).mp (hw.trans hw_eq)
    have h2 : (2 : ℂ) = 0 := by linear_combination hmul
    norm_num at h2
  have hnsq := normSq_lam_sub_one_mul_re_exp hlam1 hw
  have hgt0 : 0 < Complex.normSq lam - 1 := by
    rw [hnsq, hre_w]
    have hnum_pos : 0 < 4 * (Real.exp (-2 * Real.pi * α.im) * Real.cos (2 * Real.pi * α.re)) := by
      nlinarith [Real.exp_pos (-2 * Real.pi * α.im)]
    exact div_pos hnum_pos (Complex.normSq_pos.mpr hw1)
  have hnsq_gt : 1 < ‖lam‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]; linarith
  nlinarith [norm_nonneg lam]

/-- At $\alpha_0 = \frac{1}{2}$, the circle arc $C_{1/2}$ degenerates to the open interval
$(-1, 1) \subset \mathbb{C}$. -/
theorem mem_Ioo_neg_one_one_of_mem_circleArc_half {lam : ℂ} (hlam : lam ∈ circleArc (1 / 2)) :
    lam.im = 0 ∧ -1 < lam.re ∧ lam.re < 1 := by
  rcases hlam with ⟨hlam1, α, hre, hw⟩
  have h1 : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam1
  have hlam_eq : lam + 1 = Complex.exp (2 * Real.pi * Complex.I * α) * (lam - 1) :=
    (div_eq_iff h1).mp hw
  have hexp_eq : Complex.exp (2 * Real.pi * Complex.I * α) =
      ((-Real.exp (-2 * Real.pi * α.im) : ℝ) : ℂ) := by
    have hsplit : 2 * Real.pi * Complex.I * α =
        ((-2 * Real.pi * α.im : ℝ) : ℂ) + (Real.pi : ℂ) * Complex.I := by
      apply Complex.ext
      · simp [Complex.mul_re, hre]
      · simp [Complex.mul_im, hre]; ring
    rw [hsplit, Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp, Complex.ofReal_neg]
    ring
  set r : ℝ := Real.exp (-2 * Real.pi * α.im)
  have hr_pos : 0 < r := Real.exp_pos _
  rw [hexp_eq] at hlam_eq
  have hre_eq : lam.re + 1 = -r * (lam.re - 1) := by
    have h := congrArg Complex.re hlam_eq
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re] at h
    exact h
  have him_eq : lam.im = -r * lam.im := by
    have h := congrArg Complex.im hlam_eq
    simp only [Complex.add_im, Complex.one_im, add_zero, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_im, sub_zero, zero_mul] at h
    exact h
  have him0 : lam.im = 0 := by nlinarith
  have hre_sol : lam.re = (r - 1) / (r + 1) := by
    rw [eq_div_iff (by linarith)]
    linarith
  refine ⟨him0, ?_, ?_⟩
  · rw [hre_sol, lt_div_iff₀ (by linarith)]; linarith
  · rw [hre_sol, div_lt_iff₀ (by linarith)]; linarith

/-! ### 2. Endpoint-Singular $L^p(\Omega)$ Eigenfunctions -/

/-- The endpoint-singular candidate eigenfunction $u(x) = (x - a)^{-\alpha} (b - x)^{\alpha - 1}$
on $(a, b)$ from Section 2.2. -/
def lpEigenfun (a b : ℝ) (α : ℂ) (x : ℝ) : ℂ :=
  ((x - a : ℝ) : ℂ) ^ (-α) * ((b - x : ℝ) : ℂ) ^ (α - 1)

/-- Unfolding lemma for `lpEigenfun`. -/
theorem lpEigenfun_def (a b : ℝ) (α : ℂ) (x : ℝ) :
    lpEigenfun a b α x = ((x - a : ℝ) : ℂ) ^ (-α) * ((b - x : ℝ) : ℂ) ^ (α - 1) :=
  rfl

/-- Pointwise norm of `lpEigenfun` on $(a, b)$. -/
theorem norm_lpEigenfun_of_mem_Ioo {a b : ℝ} {x : ℝ} (hx : x ∈ Ioo a b) (α : ℂ) :
    ‖lpEigenfun a b α x‖ = (x - a) ^ (-α.re) * (b - x) ^ (α.re - 1) := by
  rw [lpEigenfun_def, norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr hx.1),
    Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr hx.2)]
  simp

private lemma integrableOn_Ioo_rpow_sub_left_iff {a m s : ℝ} (ham : a < m) :
    IntegrableOn (fun x : ℝ ↦ (x - a) ^ s) (Ioo a m) ↔ -1 < s := by
  have hm0 : 0 < m - a := sub_pos.mpr ham
  have hmp : MeasurePreserving (fun u : ℝ ↦ u + a) volume volume :=
    measurePreserving_add_right volume a
  have hpre : (fun u : ℝ ↦ u + a) ⁻¹' Ioo a m = Ioo (0 : ℝ) (m - a) := by
    ext u; simp only [mem_preimage, mem_Ioo]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hcomp : IntegrableOn (fun x : ℝ ↦ (x - a) ^ s) (Ioo a m) ↔
      IntegrableOn (fun u : ℝ ↦ u ^ s) (Ioo (0 : ℝ) (m - a)) := by
    rw [← hpre, ← hmp.integrableOn_comp_preimage (Homeomorph.addRight a).measurableEmbedding]
    refine integrableOn_congr_fun (fun u _ ↦ ?_) (hpre ▸ measurableSet_Ioo)
    simp
  rw [hcomp, intervalIntegral.integrableOn_Ioo_rpow_iff hm0]

private lemma integrableOn_Ioo_sub_right_rpow_iff {m b s : ℝ} (hmb : m < b) :
    IntegrableOn (fun x : ℝ ↦ (b - x) ^ s) (Ioo m b) ↔ -1 < s := by
  have hbm : 0 < b - m := sub_pos.mpr hmb
  have hmp : MeasurePreserving (fun u : ℝ ↦ b - u) volume volume :=
    Measure.measurePreserving_sub_left volume b
  have hpre : (fun u : ℝ ↦ b - u) ⁻¹' Ioo m b = Ioo (0 : ℝ) (b - m) := by
    ext u; simp only [mem_preimage, mem_Ioo]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hcomp : IntegrableOn (fun x : ℝ ↦ (b - x) ^ s) (Ioo m b) ↔
      IntegrableOn (fun u : ℝ ↦ u ^ s) (Ioo (0 : ℝ) (b - m)) := by
    rw [← hpre, ← hmp.integrableOn_comp_preimage (Homeomorph.subLeft b).measurableEmbedding]
    refine integrableOn_congr_fun (fun u _ ↦ ?_) (hpre ▸ measurableSet_Ioo)
    simp
  rw [hcomp, intervalIntegral.integrableOn_Ioo_rpow_iff hbm]

/-- For $1 \le p < \infty$, the function $u(x) = (x - a)^{-\alpha} (b - x)^{\alpha - 1}$ belongs
to $L^p(a, b)$ if and only if $1 - \frac{1}{p} < \mathrm{Re}\,\alpha < \frac{1}{p}$
(Section 2.2). -/
theorem memLp_lpEigenfun_iff {a b : ℝ} (hab : a < b) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞)
    (α : ℂ) :
    MemLp (lpEigenfun a b α) p (volume.restrict (Ioo a b)) ↔
      1 - 1 / p.toReal < α.re ∧ α.re < 1 / p.toReal := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (by positivity) hp_top
  have hp_ne0 : p ≠ 0 := by positivity
  set m : ℝ := (a + b) / 2
  have ham : a < m := by simp only [m]; linarith
  have hmb : m < b := by simp only [m]; linarith
  have hmeas : AEStronglyMeasurable (lpEigenfun a b α) (volume.restrict (Ioo a b)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    intro x hx
    have h1 : ContinuousAt (fun t : ℝ ↦ ((t - a : ℝ) : ℂ) ^ (-α)) x :=
      ContinuousAt.comp
        (g := fun r : ℝ ↦ (r : ℂ) ^ (-α)) (f := fun t : ℝ ↦ t - a)
        (Complex.continuousAt_ofReal_cpow_const (x - a) (-α)
          (Or.inr (sub_ne_zero.mpr hx.1.ne')))
        (continuous_id.sub continuous_const).continuousAt
    have h2 : ContinuousAt (fun t : ℝ ↦ ((b - t : ℝ) : ℂ) ^ (α - 1)) x :=
      ContinuousAt.comp
        (g := fun r : ℝ ↦ (r : ℂ) ^ (α - 1)) (f := fun t : ℝ ↦ b - t)
        (Complex.continuousAt_ofReal_cpow_const (b - x) (α - 1)
          (Or.inr (sub_ne_zero.mpr hx.2.ne')))
        (continuous_const.sub continuous_id).continuousAt
    exact (h1.mul h2).continuousWithinAt
  rw [← integrable_norm_rpow_iff hmeas hp_ne0 hp_top]
  change IntegrableOn (fun x : ℝ ↦ ‖lpEigenfun a b α x‖ ^ p.toReal) (Ioo a b) ↔ _
  have hcongr_main : IntegrableOn (fun x : ℝ ↦ ‖lpEigenfun a b α x‖ ^ p.toReal) (Ioo a b) ↔
      IntegrableOn (fun x : ℝ ↦ ((x - a) ^ (-α.re) * (b - x) ^ (α.re - 1)) ^ p.toReal)
        (Ioo a b) := by
    refine integrableOn_congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
    rw [norm_lpEigenfun_of_mem_Ioo hx]
  rw [hcongr_main]
  have hunion : Ioo a b = Ioo a m ∪ Ico m b := (Ioo_union_Ico_eq_Ioo ham hmb.le).symm
  rw [hunion, integrableOn_union]
  constructor
  · rintro ⟨hL_int, hR_int⟩
    have hL_low : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Ioo a m,
        c * (x - a) ^ (-α.re * p.toReal) ≤
          ((x - a) ^ (-α.re) * (b - x) ^ (α.re - 1)) ^ p.toReal := by
      refine ⟨min ((b - a) ^ ((α.re - 1) * p.toReal)) ((b - m) ^ ((α.re - 1) * p.toReal)),
        lt_min (Real.rpow_pos_of_pos (sub_pos.mpr hab) _)
          (Real.rpow_pos_of_pos (sub_pos.mpr hmb) _),
        fun x hx ↦ ?_⟩
      rw [Real.mul_rpow (Real.rpow_nonneg (sub_nonneg.mpr hx.1.le) _)
        (Real.rpow_nonneg (sub_nonneg.mpr (hx.2.trans hmb).le) _),
        ← Real.rpow_mul (sub_nonneg.mpr hx.1.le),
        ← Real.rpow_mul (sub_nonneg.mpr (hx.2.trans hmb).le), mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (sub_nonneg.mpr hx.1.le) _)
      rcases le_total 0 ((α.re - 1) * p.toReal) with hpow | hpow
      · exact (min_le_right _ _).trans
          (Real.rpow_le_rpow (sub_pos.mpr hmb).le (by linarith [hx.2]) hpow)
      · exact (min_le_left _ _).trans
          (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr (hx.2.trans hmb))
            (by linarith [hx.1]) hpow)
    obtain ⟨cL, hcL, hL_bound⟩ := hL_low
    have hpowL : IntegrableOn (fun x : ℝ ↦ (x - a) ^ (-α.re * p.toReal)) (Ioo a m) := by
      have h1 : IntegrableOn (fun x : ℝ ↦ (x - a) ^ (-α.re * p.toReal)) (Ioo a m) := by
        refine (hL_int.const_mul cL⁻¹).mono' ?_ ?_
        · exact ((continuousOn_id.sub continuousOn_const).rpow_const
            (fun (x : ℝ) (hx : x ∈ Ioo a m) ↦
              Or.inl (sub_ne_zero.mpr hx.1.ne'))).aestronglyMeasurable measurableSet_Ioo
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hx.1.le) _),
            le_inv_mul_iff₀ hcL]
          exact hL_bound x hx
      exact h1.congr_fun (fun x _ ↦ by field_simp [hcL.ne']) measurableSet_Ioo
    rw [integrableOn_Ioo_rpow_sub_left_iff ham] at hpowL
    have hR_low : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Ioo m b,
        c * (b - x) ^ ((α.re - 1) * p.toReal) ≤
          ((x - a) ^ (-α.re) * (b - x) ^ (α.re - 1)) ^ p.toReal := by
      refine ⟨min ((b - a) ^ (-α.re * p.toReal)) ((m - a) ^ (-α.re * p.toReal)),
        lt_min (Real.rpow_pos_of_pos (sub_pos.mpr hab) _)
          (Real.rpow_pos_of_pos (sub_pos.mpr ham) _),
        fun x hx ↦ ?_⟩
      rw [Real.mul_rpow (Real.rpow_nonneg (sub_nonneg.mpr (ham.trans hx.1).le) _)
        (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _),
        ← Real.rpow_mul (sub_nonneg.mpr (ham.trans hx.1).le),
        ← Real.rpow_mul (sub_nonneg.mpr hx.2.le)]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _)
      rcases le_total 0 (-α.re * p.toReal) with hpow | hpow
      · exact (min_le_right _ _).trans
          (Real.rpow_le_rpow (sub_pos.mpr ham).le (by linarith [hx.1]) hpow)
      · exact (min_le_left _ _).trans
          (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr (ham.trans hx.1))
            (by linarith [hx.2]) hpow)
    obtain ⟨cR, hcR, hR_bound⟩ := hR_low
    have hpowR : IntegrableOn (fun x : ℝ ↦ (b - x) ^ ((α.re - 1) * p.toReal)) (Ioo m b) := by
      have h1 : IntegrableOn (fun x : ℝ ↦ (b - x) ^ ((α.re - 1) * p.toReal)) (Ioo m b) := by
        refine ((hR_int.mono_set Ioo_subset_Ico_self).const_mul cR⁻¹).mono' ?_ ?_
        · exact ((continuousOn_const.sub continuousOn_id).rpow_const
            (fun (x : ℝ) (hx : x ∈ Ioo m b) ↦
              Or.inl (sub_ne_zero.mpr hx.2.ne'))).aestronglyMeasurable measurableSet_Ioo
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _),
            le_inv_mul_iff₀ hcR]
          exact hR_bound x hx
      exact h1.congr_fun (fun x _ ↦ by field_simp [hcR.ne']) measurableSet_Ioo
    rw [integrableOn_Ioo_sub_right_rpow_iff hmb] at hpowR
    refine ⟨?_, ?_⟩
    · have hdiv : -1 / p.toReal < α.re - 1 := (div_lt_iff₀ hp_pos).mpr (by linarith)
      linarith [show -1 / p.toReal = -(1 / p.toReal) by ring]
    · have hdiv : α.re * p.toReal < 1 := by linarith
      exact (lt_div_iff₀ hp_pos).mpr hdiv
  · rintro ⟨hlo, hhi⟩
    have hpowL : IntegrableOn (fun x : ℝ ↦ (x - a) ^ (-α.re * p.toReal)) (Ioo a m) := by
      rw [integrableOn_Ioo_rpow_sub_left_iff ham]
      have h1 : α.re * p.toReal < 1 := (lt_div_iff₀ hp_pos).mp hhi
      linarith
    have hpowR : IntegrableOn (fun x : ℝ ↦ (b - x) ^ ((α.re - 1) * p.toReal)) (Ioo m b) := by
      rw [integrableOn_Ioo_sub_right_rpow_iff hmb]
      have hlo' : -1 / p.toReal < α.re - 1 := by
        linarith [show -1 / p.toReal = -(1 / p.toReal) by ring]
      have h2 := (div_lt_iff₀ hp_pos).mp hlo'
      linarith
    constructor
    · set CR : ℝ := max ((b - a) ^ ((α.re - 1) * p.toReal)) ((b - m) ^ ((α.re - 1) * p.toReal))
      have h1 : IntegrableOn
          (fun x : ℝ ↦ ((x - a) ^ (-α.re) * (b - x) ^ (α.re - 1)) ^ p.toReal) (Ioo a m) := by
        refine (hpowL.const_mul CR).mono' ?_ ?_
        · exact (((continuousOn_id.sub continuousOn_const).rpow_const
            (fun (x : ℝ) (hx : x ∈ Ioo a m) ↦ Or.inl (sub_ne_zero.mpr hx.1.ne'))).mul
            ((continuousOn_const.sub continuousOn_id).rpow_const
              (fun (x : ℝ) (hx : x ∈ Ioo a m) ↦
                Or.inl (sub_ne_zero.mpr (hx.2.trans hmb).ne')))).rpow_const
            (fun (x : ℝ) (hx : x ∈ Ioo a m) ↦
              Or.inl (mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hx.1) _)
                (Real.rpow_pos_of_pos (sub_pos.mpr (hx.2.trans hmb)) _)).ne')
            |>.aestronglyMeasurable measurableSet_Ioo
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
          have hnonneg : 0 ≤ (x - a) ^ (-α.re) * (b - x) ^ (α.re - 1) :=
            mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hx.1.le) _)
              (Real.rpow_nonneg (sub_nonneg.mpr (hx.2.trans hmb).le) _)
          rw [Real.norm_of_nonneg (Real.rpow_nonneg hnonneg _),
            Real.mul_rpow (Real.rpow_nonneg (sub_nonneg.mpr hx.1.le) _)
              (Real.rpow_nonneg (sub_nonneg.mpr (hx.2.trans hmb).le) _),
            ← Real.rpow_mul (sub_nonneg.mpr hx.1.le),
            ← Real.rpow_mul (sub_nonneg.mpr (hx.2.trans hmb).le), mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (sub_nonneg.mpr hx.1.le) _)
          rcases le_total 0 ((α.re - 1) * p.toReal) with hpow | hpow
          · exact (Real.rpow_le_rpow (sub_pos.mpr (hx.2.trans hmb)).le
              (by linarith [hx.1]) hpow).trans (le_max_left _ _)
          · exact (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hmb) (by linarith [hx.2]) hpow).trans
              (le_max_right _ _)
      exact h1.congr_fun (fun x _ ↦ by ring) measurableSet_Ioo
    · rw [integrableOn_Ico_iff_integrableOn_Ioo]
      set CL : ℝ := max ((b - a) ^ (-α.re * p.toReal)) ((m - a) ^ (-α.re * p.toReal))
      have h1 : IntegrableOn
          (fun x : ℝ ↦ ((x - a) ^ (-α.re) * (b - x) ^ (α.re - 1)) ^ p.toReal) (Ioo m b) := by
        refine (hpowR.const_mul CL).mono' ?_ ?_
        · exact (((continuousOn_id.sub continuousOn_const).rpow_const
            (fun (x : ℝ) (hx : x ∈ Ioo m b) ↦
              Or.inl (sub_ne_zero.mpr (ham.trans hx.1).ne'))).mul
            ((continuousOn_const.sub continuousOn_id).rpow_const
              (fun (x : ℝ) (hx : x ∈ Ioo m b) ↦
                Or.inl (sub_ne_zero.mpr hx.2.ne')))).rpow_const
            (fun (x : ℝ) (hx : x ∈ Ioo m b) ↦
              Or.inl (mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr (ham.trans hx.1)) _)
                (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _)).ne')
            |>.aestronglyMeasurable measurableSet_Ioo
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
          have hnonneg : 0 ≤ (x - a) ^ (-α.re) * (b - x) ^ (α.re - 1) :=
            mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr (ham.trans hx.1).le) _)
              (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _)
          rw [Real.norm_of_nonneg (Real.rpow_nonneg hnonneg _),
            Real.mul_rpow (Real.rpow_nonneg (sub_nonneg.mpr (ham.trans hx.1).le) _)
              (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _),
            ← Real.rpow_mul (sub_nonneg.mpr (ham.trans hx.1).le),
            ← Real.rpow_mul (sub_nonneg.mpr hx.2.le)]
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _)
          rcases le_total 0 (-α.re * p.toReal) with hpow | hpow
          · exact (Real.rpow_le_rpow (sub_pos.mpr (ham.trans hx.1)).le
              (by linarith [hx.2]) hpow).trans (le_max_left _ _)
          · exact (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr ham) (by linarith [hx.1]) hpow).trans
              (le_max_right _ _)
      exact h1.congr_fun (fun x _ ↦ by ring) measurableSet_Ioo

/-- Dual-space spectral strip symmetry (Section 2.2): for $1 < p < \infty$ and its conjugate
exponent $q = \frac{p}{p - 1}$, the conjugate strip bounds $1 - \frac{1}{q}$ and $\frac{1}{q}$
equal $\frac{1}{p}$ and $1 - \frac{1}{p}$, so the closed spectral region bounded by $C_{1 - 1/q}$
and $C_{1/q}$ coincides with that bounded by $C_{1 - 1/p}$ and $C_{1/p}$. -/
theorem memLp_lpEigenfun_conjExponent_iff {a b : ℝ} (hab : a < b) {p : ℝ≥0∞}
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (α : ℂ) :
    MemLp (lpEigenfun a b α) (ENNReal.ofReal (p.toReal / (p.toReal - 1)))
        (volume.restrict (Ioo a b)) ↔
      1 / p.toReal < α.re ∧ α.re < 1 - 1 / p.toReal := by
  have hp1_real : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp1
  have hsub_pos : 0 < p.toReal - 1 := sub_pos.mpr hp1_real
  have hq_pos : 0 < p.toReal / (p.toReal - 1) := div_pos (by linarith) hsub_pos
  have hq_ge1 : 1 ≤ ENNReal.ofReal (p.toReal / (p.toReal - 1)) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hsub_pos).mpr (by linarith))
  rw [memLp_lpEigenfun_iff hab hq_ge1 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq_pos.le]
  have hinv : 1 / (p.toReal / (p.toReal - 1)) = 1 - 1 / p.toReal := by
    have hp_ne : p.toReal ≠ 0 := by linarith
    field_simp [hp_ne, hsub_pos.ne']
  rw [hinv]
  ring_nf

/-- At $p = 2$, the open integrability strip $(1 - 1/2, 1/2)$ is empty, so no `lpEigenfun`
belongs to $L^2(a, b)$ (Section 2.2). -/
theorem not_memLp_lpEigenfun_two {a b : ℝ} (hab : a < b) (α : ℂ) :
    ¬ MemLp (lpEigenfun a b α) 2 (volume.restrict (Ioo a b)) := by
  rw [memLp_lpEigenfun_iff hab (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat]
  intro ⟨h1, h2⟩
  linarith

end Papers.arxiv_2303_13693
