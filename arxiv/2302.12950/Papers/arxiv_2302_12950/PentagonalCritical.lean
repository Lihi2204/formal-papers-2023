module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert A. Hearn, William Kretschmer, Tomas
   Rokicki, Benjamin Streeter, Eric Vergo, "Two-Disk Compound Symmetry Groups",
   arXiv:2302.12950, https://arxiv.org/abs/2302.12950. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_12950.AlgebraicRadii
public import Papers.arxiv_2302_12950.BasicProperties

/-!
# Infiniteness of $GG_5$ at the Critical Radius $\sqrt{3 + \varphi}$

Formalizes the geometric interval-exchange proof that the pentagonal two-disk compound symmetry
group $GG_5(r)$ is infinite at $r = \sqrt{3 + \varphi}$ (`algRadiusFive`), establishing the upper
bound $r_c(GG_5) \le \sqrt{3 + \varphi}$:

* **Pentagonal vertices on the critical segment**: primitive fifth root of unity `zetaFive`
  ($\zeta_5 = e^{2\pi i / 5}$), chord endpoint `pentPtE` ($E = \zeta_5 - \zeta_5^2$), internal
  division points `pentPtF` ($F = 1 - \zeta_5 + \zeta_5^2 - \zeta_5^3 = (\varphi - 1) E$) and
  `pentPtG` ($G = 2F - E = (2\varphi - 3) E$), and their opposites along the segment $[-E, E]$.
* **Three piecewise translations on $[-E, E]$**: verification that the generator words
  $w_1 = a^{-2} b^{-1} a^{-1} b^{-1}$ on $[E', F']$, $w_2 = a b a b^2$ on $[F', G']$, and
  $w_3 = a b a b^{-1} a^{-1} b^{-1}$ on $[G', E]$ keep every intermediate iterate inside the disk
  intersection `Metric.closedBall (-1) algRadiusFive ∩ Metric.closedBall 1 algRadiusFive` and
  translate $[E', F'] \mapsto [G, F]$, $[F', G'] \mapsto [F, E]$, and $[G', E] \mapsto [E', G]$.
* **Irrational rotation and infinite orbit of the origin**: irrationality of the translation ratio
  $|E - E'| / |F - F'| = \varphi$, yielding infinitely many distinct iterates of `0 : ℂ` in
  `twoDiskOrbitComplex 5 5 algRadiusFive algRadiusFive 0`,
  `infinite_twoDiskGroup_five_algRadiusFive`, and `criticalRadius_five_le`.

## Main declarations

* `Papers.arxiv_2302_12950.zetaFive`, `Papers.arxiv_2302_12950.pentPtE`,
  `Papers.arxiv_2302_12950.pentPtF`, `Papers.arxiv_2302_12950.pentPtG`.
* `Papers.arxiv_2302_12950.pentWord1`, `Papers.arxiv_2302_12950.pentWord2`,
  `Papers.arxiv_2302_12950.pentWord3`.
* `Papers.arxiv_2302_12950.infinite_twoDiskOrbitComplex_five_zero`,
  `Papers.arxiv_2302_12950.infinite_twoDiskGroup_five_algRadiusFive`,
  `Papers.arxiv_2302_12950.criticalRadius_five_le`.

## Source correspondence

* Section "Geometric Constructions" (Theorem 2): `zetaFive`, `pentPtE`, `pentPtF`, `pentPtG`,
  `pentWord1`, `pentWord2`, `pentWord3`, `infinite_twoDiskOrbitComplex_five_zero`,
  `infinite_twoDiskGroup_five_algRadiusFive`, `criticalRadius_five_le`.

## Formalization Notes

None.
-/

public section

open scoped Real

namespace Papers.arxiv_2302_12950

section PentagonalCritical

/-- Primitive fifth root of unity $\zeta_5 = e^{2\pi i / 5}$ in `ℂ`. -/
noncomputable def zetaFive : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / 5)

/-- Definitional unfolding of `zetaFive`. -/
theorem zetaFive_def : zetaFive = Complex.exp (2 * Real.pi * Complex.I / 5) := by
  rfl

/-- Fifth power of `zetaFive` equals `1`. -/
@[simp, grind =]
theorem zetaFive_pow_five : zetaFive ^ 5 = 1 := by
  rw [zetaFive_def, ← Complex.exp_nat_mul]
  have h : ((5 : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I / 5) = 2 * ↑Real.pi * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_two_pi_mul_I]

private lemma zetaFive_ne_one : zetaFive ≠ 1 := by
  intro h
  have hre := congrArg Complex.re h
  rw [zetaFive_def, show 2 * ↑Real.pi * Complex.I / 5 = ↑(2 * Real.pi / 5) * Complex.I by
    push_cast; ring, Complex.exp_ofReal_mul_I] at hre
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.one_re] at hre
  have hcos : Real.cos (2 * Real.pi / 5) < 1 := by
    have hpi : 0 < Real.pi := Real.pi_pos
    simpa using Real.strictAntiOn_cos ⟨le_rfl, hpi.le⟩
      ⟨by positivity, by linarith⟩ (by positivity : 0 < 2 * Real.pi / 5)
  linarith

private lemma zetaFive_cyclotomic :
    1 + zetaFive + zetaFive ^ 2 + zetaFive ^ 3 + zetaFive ^ 4 = 0 := by
  have hfac : (zetaFive - 1) * (1 + zetaFive + zetaFive ^ 2 + zetaFive ^ 3 + zetaFive ^ 4) =
      zetaFive ^ 5 - 1 := by ring
  rw [zetaFive_pow_five, sub_self, mul_eq_zero] at hfac
  exact hfac.resolve_left (sub_ne_zero.mpr zetaFive_ne_one)

private lemma zetaFive_pow_four_eq :
    zetaFive ^ 4 = -1 - zetaFive - zetaFive ^ 2 - zetaFive ^ 3 := by
  linear_combination zetaFive_cyclotomic

private lemma zetaFive_add_pow_four :
    zetaFive + zetaFive ^ 4 = ↑(Real.goldenRatio - 1) := by
  have h1 :
      zetaFive = ↑(Real.cos (2 * Real.pi / 5)) + ↑(Real.sin (2 * Real.pi / 5)) * Complex.I := by
    rw [zetaFive_def, show 2 * ↑Real.pi * Complex.I / 5 = ↑(2 * Real.pi / 5) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I]
  have h4 : zetaFive ^ 4 =
      ↑(Real.cos (8 * Real.pi / 5)) + ↑(Real.sin (8 * Real.pi / 5)) * Complex.I := by
    rw [zetaFive_def, ← Complex.exp_nat_mul]
    have h : ((4 : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I / 5) = ↑(8 * Real.pi / 5) * Complex.I := by
      push_cast; ring
    rw [h, Complex.exp_ofReal_mul_I]
  have hcos8 : Real.cos (8 * Real.pi / 5) = Real.cos (2 * Real.pi / 5) := by
    rw [show 8 * Real.pi / 5 = 2 * Real.pi - 2 * Real.pi / 5 by ring, Real.cos_two_pi_sub]
  have hsin8 : Real.sin (8 * Real.pi / 5) = -Real.sin (2 * Real.pi / 5) := by
    rw [show 8 * Real.pi / 5 = 2 * Real.pi - 2 * Real.pi / 5 by ring, Real.sin_two_pi_sub]
  have hcos2 : Real.cos (2 * Real.pi / 5) = (Real.goldenRatio - 1) / 2 := by
    rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul,
      Real.cos_pi_div_five, Real.goldenRatio]
    ring_nf
    rw [Real.sq_sqrt (by norm_num)]
    ring
  rw [h4, h1, hcos8, hsin8, hcos2]
  push_cast
  ring

/-- Endpoint $E = \zeta_5 - \zeta_5^2$ on the boundary of the left disk in the pentagonal
critical-radius construction. -/
noncomputable def pentPtE : ℂ :=
  zetaFive - zetaFive ^ 2

/-- Definitional unfolding of `pentPtE`. -/
theorem pentPtE_def : pentPtE = zetaFive - zetaFive ^ 2 := by
  rfl

/-- Division point $F = 1 - \zeta_5 + \zeta_5^2 - \zeta_5^3$ on the segment $[-E, E]$. -/
noncomputable def pentPtF : ℂ :=
  1 - zetaFive + zetaFive ^ 2 - zetaFive ^ 3

/-- Definitional unfolding of `pentPtF`. -/
theorem pentPtF_def : pentPtF = 1 - zetaFive + zetaFive ^ 2 - zetaFive ^ 3 := by
  rfl

/-- Division point $G = 2F - E$ on the segment $[-E, E]$. -/
noncomputable def pentPtG : ℂ :=
  2 * pentPtF - pentPtE

/-- Definitional unfolding of `pentPtG`. -/
theorem pentPtG_def : pentPtG = 2 * pentPtF - pentPtE := by
  rfl

/-- `pentPtF` equals `(φ - 1) * pentPtE`. -/
theorem pentPtF_eq_mul_pentPtE : pentPtF = ↑(Real.goldenRatio - 1) * pentPtE := by
  rw [← zetaFive_add_pow_four, pentPtF_def, pentPtE_def]
  have h5 : zetaFive ^ 5 = 1 := zetaFive_pow_five
  calc 1 - zetaFive + zetaFive ^ 2 - zetaFive ^ 3
      = zetaFive ^ 2 - zetaFive ^ 3 + zetaFive ^ 5 - zetaFive * zetaFive ^ 5 := by
          rw [h5]; ring
    _ = (zetaFive + zetaFive ^ 4) * (zetaFive - zetaFive ^ 2) := by ring

/-- `pentPtG` equals `(2φ - 3) * pentPtE`. -/
theorem pentPtG_eq_mul_pentPtE : pentPtG = ↑(2 * Real.goldenRatio - 3) * pentPtE := by
  rw [pentPtG_def, pentPtF_eq_mul_pentPtE]
  push_cast
  ring

private noncomputable def cyc5 (c₀ c₁ c₂ c₃ : ℤ) : ℂ :=
  (c₀ : ℂ) + (c₁ : ℂ) * zetaFive + (c₂ : ℂ) * zetaFive ^ 2 + (c₃ : ℂ) * zetaFive ^ 3

private lemma cyc5_one : (1 : ℂ) = cyc5 1 0 0 0 := by
  simp [cyc5]

private lemma cyc5_neg_one : (-1 : ℂ) = cyc5 (-1) 0 0 0 := by
  simp [cyc5]

private lemma cyc5_add (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℤ) :
    cyc5 a₀ a₁ a₂ a₃ + cyc5 b₀ b₁ b₂ b₃ =
      cyc5 (a₀ + b₀) (a₁ + b₁) (a₂ + b₂) (a₃ + b₃) := by
  simp only [cyc5]
  push_cast
  ring

private lemma cyc5_sub (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℤ) :
    cyc5 a₀ a₁ a₂ a₃ - cyc5 b₀ b₁ b₂ b₃ =
      cyc5 (a₀ - b₀) (a₁ - b₁) (a₂ - b₂) (a₃ - b₃) := by
  simp only [cyc5]
  push_cast
  ring

private lemma cyc5_mul_zetaFive (a₀ a₁ a₂ a₃ : ℤ) :
    cyc5 a₀ a₁ a₂ a₃ * zetaFive = cyc5 (-a₃) (a₀ - a₃) (a₁ - a₃) (a₂ - a₃) := by
  have h4 := zetaFive_pow_four_eq
  dsimp [cyc5]
  push_cast
  calc ((a₀ : ℂ) + a₁ * zetaFive + a₂ * zetaFive ^ 2 + a₃ * zetaFive ^ 3) * zetaFive
      = (a₀ : ℂ) * zetaFive + a₁ * zetaFive ^ 2 + a₂ * zetaFive ^ 3 + a₃ * zetaFive ^ 4 := by ring
    _ = (a₀ : ℂ) * zetaFive + a₁ * zetaFive ^ 2 + a₂ * zetaFive ^ 3 +
          a₃ * (-1 - zetaFive - zetaFive ^ 2 - zetaFive ^ 3) := by rw [h4]
    _ = -(a₃ : ℂ) + ((a₀ : ℂ) - a₃) * zetaFive + ((a₁ : ℂ) - a₃) * zetaFive ^ 2 +
          ((a₂ : ℂ) - a₃) * zetaFive ^ 3 := by ring

private lemma cyc5_mul_zetaFive_sq (a₀ a₁ a₂ a₃ : ℤ) :
    cyc5 a₀ a₁ a₂ a₃ * zetaFive ^ 2 =
      cyc5 (a₃ - a₂) (-a₂) (a₀ - a₂) (a₁ - a₂) := by
  rw [sq, ← mul_assoc, cyc5_mul_zetaFive, cyc5_mul_zetaFive]
  congr 1 <;> ring

private lemma cyc5_mul_zetaFive_cube (a₀ a₁ a₂ a₃ : ℤ) :
    cyc5 a₀ a₁ a₂ a₃ * zetaFive ^ 3 =
      cyc5 (a₂ - a₁) (a₃ - a₁) (-a₁) (a₀ - a₁) := by
  rw [show zetaFive ^ 3 = zetaFive ^ 2 * zetaFive by ring, ← mul_assoc,
    cyc5_mul_zetaFive_sq, cyc5_mul_zetaFive]
  congr 1 <;> ring

private lemma cyc5_mul_zetaFive_pow_four (a₀ a₁ a₂ a₃ : ℤ) :
    cyc5 a₀ a₁ a₂ a₃ * zetaFive ^ 4 =
      cyc5 (a₁ - a₀) (a₂ - a₀) (a₃ - a₀) (-a₀) := by
  rw [show zetaFive ^ 4 = zetaFive ^ 3 * zetaFive by ring, ← mul_assoc,
    cyc5_mul_zetaFive_cube, cyc5_mul_zetaFive]
  congr 1 <;> ring

private lemma pentPtE_cyc5 : pentPtE = cyc5 0 1 (-1) 0 := by
  simp [pentPtE_def, cyc5]; ring

private lemma neg_pentPtE_cyc5 : -pentPtE = cyc5 0 (-1) 1 0 := by
  simp [pentPtE_def, cyc5]; ring

private lemma pentPtF_cyc5 : pentPtF = cyc5 1 (-1) 1 (-1) := by
  simp [pentPtF_def, cyc5]; ring

private lemma neg_pentPtF_cyc5 : -pentPtF = cyc5 (-1) 1 (-1) 1 := by
  simp [pentPtF_def, cyc5]; ring

private lemma pentPtG_cyc5 : pentPtG = cyc5 2 (-3) 3 (-2) := by
  simp [pentPtG_def, pentPtF_def, pentPtE_def, cyc5]; ring

private lemma neg_pentPtG_cyc5 : -pentPtG = cyc5 (-2) 3 (-3) 2 := by
  simp [pentPtG_def, pentPtF_def, pentPtE_def, cyc5]; ring

private lemma normSq_cyc5 (c₀ c₁ c₂ c₃ : ℤ) :
    Complex.normSq (cyc5 c₀ c₁ c₂ c₃) =
      ((c₀ : ℝ) ^ 2 + (c₁ : ℝ) ^ 2 + (c₂ : ℝ) ^ 2 + (c₃ : ℝ) ^ 2) +
        (Real.goldenRatio - 1) * ((c₀ : ℝ) * c₁ + (c₁ : ℝ) * c₂ + (c₂ : ℝ) * c₃) -
        Real.goldenRatio * ((c₀ : ℝ) * c₂ + (c₁ : ℝ) * c₃ + (c₀ : ℝ) * c₃) := by
  have hz1 :
      zetaFive = ↑(Real.cos (2 * Real.pi / 5)) + ↑(Real.sin (2 * Real.pi / 5)) * Complex.I := by
    rw [zetaFive_def, show 2 * ↑Real.pi * Complex.I / 5 = ↑(2 * Real.pi / 5) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I]
  have hz2 : zetaFive ^ 2 =
      ↑(Real.cos (4 * Real.pi / 5)) + ↑(Real.sin (4 * Real.pi / 5)) * Complex.I := by
    rw [zetaFive_def, ← Complex.exp_nat_mul]
    have h : ((2 : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I / 5) = ↑(4 * Real.pi / 5) * Complex.I := by
      push_cast; ring
    rw [h, Complex.exp_ofReal_mul_I]
  have hz3 : zetaFive ^ 3 =
      ↑(Real.cos (6 * Real.pi / 5)) + ↑(Real.sin (6 * Real.pi / 5)) * Complex.I := by
    rw [zetaFive_def, ← Complex.exp_nat_mul]
    have h : ((3 : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I / 5) = ↑(6 * Real.pi / 5) * Complex.I := by
      push_cast; ring
    rw [h, Complex.exp_ofReal_mul_I]
  have hcos1 : Real.cos (2 * Real.pi / 5) = (Real.goldenRatio - 1) / 2 := by
    rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul,
      Real.cos_pi_div_five, Real.goldenRatio]
    ring_nf
    rw [Real.sq_sqrt (by norm_num)]
    ring
  have hcos2 : Real.cos (4 * Real.pi / 5) = -Real.goldenRatio / 2 := by
    rw [show 4 * Real.pi / 5 = Real.pi - Real.pi / 5 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_five, Real.goldenRatio]
    ring
  have hcos3 : Real.cos (6 * Real.pi / 5) = -Real.goldenRatio / 2 := by
    rw [show 6 * Real.pi / 5 = 2 * Real.pi - 4 * Real.pi / 5 by ring, Real.cos_two_pi_sub, hcos2]
  have hsin3 : Real.sin (6 * Real.pi / 5) = -Real.sin (4 * Real.pi / 5) := by
    rw [show 6 * Real.pi / 5 = 2 * Real.pi - 4 * Real.pi / 5 by ring, Real.sin_two_pi_sub]
  have hphi := Real.goldenRatio_sq
  have hcs1 := Real.sin_sq_add_cos_sq (2 * Real.pi / 5)
  have hcs2 := Real.sin_sq_add_cos_sq (4 * Real.pi / 5)
  have hsin_prod : Real.sin (2 * Real.pi / 5) * Real.sin (4 * Real.pi / 5) =
      (2 * Real.goldenRatio - 1) / 4 := by
    have hadd : Real.cos (2 * Real.pi / 5) * Real.cos (4 * Real.pi / 5) -
        Real.sin (2 * Real.pi / 5) * Real.sin (4 * Real.pi / 5) =
        Real.cos (6 * Real.pi / 5) := by
      rw [show 6 * Real.pi / 5 = 2 * Real.pi / 5 + 4 * Real.pi / 5 by ring, Real.cos_add]
    rw [hcos1, hcos2, hcos3] at hadd
    rw [show (Real.goldenRatio - 1) / 2 * (-Real.goldenRatio / 2) =
      -(Real.goldenRatio ^ 2 - Real.goldenRatio) / 4 by ring, hphi] at hadd
    linarith
  have hsin1_sq : Real.sin (2 * Real.pi / 5) ^ 2 = (2 + Real.goldenRatio) / 4 := by
    rw [hcos1] at hcs1
    rw [show ((Real.goldenRatio - 1) / 2) ^ 2 =
      (Real.goldenRatio ^ 2 - 2 * Real.goldenRatio + 1) / 4 by ring, hphi] at hcs1
    linarith
  have hsin2_sq : Real.sin (4 * Real.pi / 5) ^ 2 = (3 - Real.goldenRatio) / 4 := by
    rw [hcos2] at hcs2
    rw [show (-Real.goldenRatio / 2) ^ 2 = Real.goldenRatio ^ 2 / 4 by ring, hphi] at hcs2
    linarith
  have hcyc : cyc5 c₀ c₁ c₂ c₃ =
      ↑((c₀ : ℝ) + c₁ * Real.cos (2 * Real.pi / 5) + c₂ * Real.cos (4 * Real.pi / 5) +
          c₃ * Real.cos (6 * Real.pi / 5)) +
        ↑((c₁ : ℝ) * Real.sin (2 * Real.pi / 5) + c₂ * Real.sin (4 * Real.pi / 5) +
          c₃ * Real.sin (6 * Real.pi / 5)) * Complex.I := by
    dsimp [cyc5]
    rw [hz3, hz2, hz1]
    push_cast
    ring
  rw [hcyc, Complex.normSq_add_mul_I, hcos1, hcos2, hcos3, hsin3]
  have hre_sq : ((c₀ : ℝ) + c₁ * ((Real.goldenRatio - 1) / 2) +
      c₂ * (-Real.goldenRatio / 2) + c₃ * (-Real.goldenRatio / 2)) ^ 2 =
      ((c₀ : ℝ) ^ 2 + (c₁ : ℝ) ^ 2 * (2 - Real.goldenRatio) / 4 +
        ((c₂ : ℝ) + c₃) ^ 2 * (Real.goldenRatio + 1) / 4 +
        (c₀ : ℝ) * c₁ * (Real.goldenRatio - 1) -
        (c₀ : ℝ) * (c₂ + c₃) * Real.goldenRatio -
        (c₁ : ℝ) * (c₂ + c₃) / 2) := by
    rw [show ((c₀ : ℝ) + c₁ * ((Real.goldenRatio - 1) / 2) +
        c₂ * (-Real.goldenRatio / 2) + c₃ * (-Real.goldenRatio / 2)) ^ 2 =
        ((c₀ : ℝ) ^ 2 + (c₁ : ℝ) ^ 2 * (Real.goldenRatio ^ 2 - 2 * Real.goldenRatio + 1) / 4 +
          ((c₂ : ℝ) + c₃) ^ 2 * Real.goldenRatio ^ 2 / 4 +
          (c₀ : ℝ) * c₁ * (Real.goldenRatio - 1) -
          (c₀ : ℝ) * (c₂ + c₃) * Real.goldenRatio -
          (c₁ : ℝ) * (c₂ + c₃) * (Real.goldenRatio ^ 2 - Real.goldenRatio) / 2) by ring, hphi]
    ring
  have him_sq : ((c₁ : ℝ) * Real.sin (2 * Real.pi / 5) + c₂ * Real.sin (4 * Real.pi / 5) +
      c₃ * -Real.sin (4 * Real.pi / 5)) ^ 2 =
      ((c₁ : ℝ) ^ 2 * ((2 + Real.goldenRatio) / 4) +
        ((c₂ : ℝ) - c₃) ^ 2 * ((3 - Real.goldenRatio) / 4) +
        2 * (c₁ : ℝ) * (c₂ - c₃) * ((2 * Real.goldenRatio - 1) / 4)) := by
    rw [show ((c₁ : ℝ) * Real.sin (2 * Real.pi / 5) + c₂ * Real.sin (4 * Real.pi / 5) +
        c₃ * -Real.sin (4 * Real.pi / 5)) ^ 2 =
        (c₁ : ℝ) ^ 2 * Real.sin (2 * Real.pi / 5) ^ 2 +
          ((c₂ : ℝ) - c₃) ^ 2 * Real.sin (4 * Real.pi / 5) ^ 2 +
          2 * (c₁ : ℝ) * (c₂ - c₃) * (Real.sin (2 * Real.pi / 5) * Real.sin (4 * Real.pi / 5)) by
        ring, hsin1_sq, hsin2_sq, hsin_prod]
  rw [hre_sq, him_sq]
  ring

private lemma algRadiusFive_sq_eq : algRadiusFive ^ 2 = 3 + Real.goldenRatio := by
  rw [algRadiusFive_def, Real.sq_sqrt (by positivity)]

private lemma normSq_cyc5_le_r5 {c₀ c₁ c₂ c₃ : ℤ}
    (hlo : 5 * ((c₀ ^ 2 + c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2) - (c₀ * c₁ + c₁ * c₂ + c₂ * c₃)) +
      8 * (((c₀ * c₁ + c₁ * c₂ + c₂ * c₃) - (c₀ * c₂ + c₁ * c₃ + c₀ * c₃)) - 1) ≤ 15)
    (hhi : ((c₀ ^ 2 + c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2) - (c₀ * c₁ + c₁ * c₂ + c₂ * c₃)) +
      2 * (((c₀ * c₁ + c₁ * c₂ + c₂ * c₃) - (c₀ * c₂ + c₁ * c₃ + c₀ * c₃)) - 1) ≤ 3) :
    Complex.normSq (cyc5 c₀ c₁ c₂ c₃) ≤ algRadiusFive ^ 2 := by
  rw [normSq_cyc5, algRadiusFive_sq_eq]
  have hphi_gt : (8 / 5 : ℝ) < Real.goldenRatio := by
    have := Real.goldenRatio_sq; have := Real.one_lt_goldenRatio; nlinarith
  have hphi_lt : Real.goldenRatio < 2 := Real.goldenRatio_lt_two
  set A : ℤ := (c₀ ^ 2 + c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2) - (c₀ * c₁ + c₁ * c₂ + c₂ * c₃)
  set B : ℤ := (c₀ * c₁ + c₁ * c₂ + c₂ * c₃) - (c₀ * c₂ + c₁ * c₃ + c₀ * c₃)
  have hlo_r : 5 * (A : ℝ) + 8 * ((B : ℝ) - 1) ≤ 15 := by exact_mod_cast hlo
  have hhi_r : (A : ℝ) + 2 * ((B : ℝ) - 1) ≤ 3 := by exact_mod_cast hhi
  have h_eq : ((c₀ : ℝ) ^ 2 + (c₁ : ℝ) ^ 2 + (c₂ : ℝ) ^ 2 + (c₃ : ℝ) ^ 2) +
      (Real.goldenRatio - 1) * ((c₀ : ℝ) * c₁ + (c₁ : ℝ) * c₂ + (c₂ : ℝ) * c₃) -
      Real.goldenRatio * ((c₀ : ℝ) * c₂ + (c₁ : ℝ) * c₃ + (c₀ : ℝ) * c₃) =
      (A : ℝ) + (B : ℝ) * Real.goldenRatio := by
    simp only [A, B, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow]
    ring
  rw [h_eq]
  by_cases hB1 : (1 : ℝ) ≤ (B : ℝ) <;> nlinarith

private lemma normSq_affine_le_max (u v : ℂ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Complex.normSq (((1 - s : ℝ) : ℂ) * u + (s : ℂ) * v) ≤
      max (Complex.normSq u) (Complex.normSq v) := by
  have hid : Complex.normSq (((1 - s : ℝ) : ℂ) * u + (s : ℂ) * v) +
      s * (1 - s) * Complex.normSq (u - v) =
      (1 - s) * Complex.normSq u + s * Complex.normSq v := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero]
    ring
  have hnn : 0 ≤ s * (1 - s) * Complex.normSq (u - v) :=
    mul_nonneg (mul_nonneg hs0 (sub_nonneg.mpr hs1)) (Complex.normSq_nonneg _)
  have hconv : (1 - s) * Complex.normSq u + s * Complex.normSq v ≤
      max (Complex.normSq u) (Complex.normSq v) := by
    nlinarith [le_max_left (Complex.normSq u) (Complex.normSq v),
      le_max_right (Complex.normSq u) (Complex.normSq v)]
  linarith

private lemma mem_closedBall_on_segment {c u v : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hu : Complex.normSq (u - c) ≤ r ^ 2) (hv : Complex.normSq (v - c) ≤ r ^ 2)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ((1 - s : ℝ) : ℂ) * u + (s : ℂ) * v ∈ Metric.closedBall c r := by
  rw [Metric.mem_closedBall, dist_eq_norm, Complex.norm_def, Real.sqrt_le_iff]
  refine ⟨hr, ?_⟩
  have hsub : (((1 - s : ℝ) : ℂ) * u + (s : ℂ) * v) - c =
      ((1 - s : ℝ) : ℂ) * (u - c) + (s : ℂ) * (v - c) := by
    push_cast
    ring
  rw [hsub]
  exact (normSq_affine_le_max (u - c) (v - c) hs0 hs1).trans (max_le hu hv)

private lemma seg_point_eq_convex {k_u k_v t : ℝ} (hlt : k_u < k_v)
    (ht0 : k_u ≤ t) (ht1 : t ≤ k_v) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
      ((t : ℝ) : ℂ) * pentPtE =
        ((1 - s : ℝ) : ℂ) * (((k_u : ℝ) : ℂ) * pentPtE) +
          (s : ℂ) * (((k_v : ℝ) : ℂ) * pentPtE) := by
  have hden : 0 < k_v - k_u := sub_pos.mpr hlt
  refine ⟨(t - k_u) / (k_v - k_u), div_nonneg (sub_nonneg.mpr ht0) hden.le,
    (div_le_one hden).mpr (sub_le_sub_right ht1 k_u), ?_⟩
  have hreal : t = (1 - (t - k_u) / (k_v - k_u)) * k_u + ((t - k_u) / (k_v - k_u)) * k_v := by
    field_simp [hden.ne']
    ring
  have hcomplex : ((t : ℝ) : ℂ) =
      ((1 - (t - k_u) / (k_v - k_u) : ℝ) : ℂ) * (k_u : ℂ) +
        (((t - k_u) / (k_v - k_u) : ℝ) : ℂ) * (k_v : ℂ) := by
    exact_mod_cast hreal
  rw [hcomplex]
  ring

private lemma complexLeftGen5_apply_of_mem {z : ℂ}
    (hz : z ∈ Metric.closedBall (-1 : ℂ) algRadiusFive) :
    leftOpApply (complexLeftGen algRadiusFive 5) z = -1 + zetaFive ^ 4 * (z + 1) := by
  rw [leftOpApply_complexLeftGen_of_mem hz]
  congr 1
  have hexp : Complex.exp ((-2 * Real.pi / (5 : ℕ) : ℝ) * Complex.I) = zetaFive ^ 4 := by
    rw [zetaFive_def, ← Complex.exp_nat_mul]
    have hdiff : ((4 : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I / 5) =
        ((-2 * Real.pi / (5 : ℕ) : ℝ) * Complex.I) + 2 * ↑Real.pi * Complex.I := by
      push_cast; ring
    rw [hdiff, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [hexp]
  ring

private lemma complexLeftGen5_inv_apply_of_mem {z : ℂ}
    (hz : z ∈ Metric.closedBall (-1 : ℂ) algRadiusFive) :
    leftOpApply ((complexLeftGen algRadiusFive 5)⁻¹) z = -1 + zetaFive * (z + 1) := by
  have hinv : (complexLeftGen algRadiusFive 5)⁻¹ = complexLeftGen algRadiusFive 5 ^ (-1 : ℤ) :=
    (zpow_neg_one _).symm
  rw [hinv, leftOpApply_complexLeftGen_zpow_of_mem (-1) hz]
  congr 1
  have hexp : Complex.exp (((-1 : ℤ) * (-2 * Real.pi / (5 : ℕ)) : ℝ) * Complex.I) = zetaFive := by
    rw [zetaFive_def]
    congr 1
    push_cast
    ring
  rw [hexp]
  ring

private lemma complexLeftGen5_zpow_neg_two_apply_of_mem {z : ℂ}
    (hz : z ∈ Metric.closedBall (-1 : ℂ) algRadiusFive) :
    leftOpApply (complexLeftGen algRadiusFive 5 ^ (-2 : ℤ)) z = -1 + zetaFive ^ 2 * (z + 1) := by
  rw [leftOpApply_complexLeftGen_zpow_of_mem (-2) hz]
  congr 1
  have hexp : Complex.exp (((-2 : ℤ) * (-2 * Real.pi / (5 : ℕ)) : ℝ) * Complex.I) =
      zetaFive ^ 2 := by
    rw [zetaFive_def, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hexp]
  ring

private lemma complexRightGen5_apply_of_mem {z : ℂ}
    (hz : z ∈ Metric.closedBall (1 : ℂ) algRadiusFive) :
    leftOpApply (complexRightGen algRadiusFive 5) z = 1 + zetaFive ^ 4 * (z - 1) := by
  rw [leftOpApply_complexRightGen_of_mem hz]
  congr 1
  have hexp : Complex.exp ((-2 * Real.pi / (5 : ℕ) : ℝ) * Complex.I) = zetaFive ^ 4 := by
    rw [zetaFive_def, ← Complex.exp_nat_mul]
    have hdiff : ((4 : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I / 5) =
        ((-2 * Real.pi / (5 : ℕ) : ℝ) * Complex.I) + 2 * ↑Real.pi * Complex.I := by
      push_cast; ring
    rw [hdiff, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [hexp]

private lemma complexRightGen5_sq_apply_of_mem {z : ℂ}
    (hz : z ∈ Metric.closedBall (1 : ℂ) algRadiusFive) :
    leftOpApply (complexRightGen algRadiusFive 5 ^ (2 : ℤ)) z = 1 + zetaFive ^ 3 * (z - 1) := by
  rw [leftOpApply_complexRightGen_zpow_of_mem (2 : ℤ) hz]
  congr 1
  have hexp : Complex.exp (((2 : ℤ) * (-2 * Real.pi / (5 : ℕ)) : ℝ) * Complex.I) =
      zetaFive ^ 3 := by
    rw [zetaFive_def, ← Complex.exp_nat_mul]
    have hdiff : ((3 : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I / 5) =
        (((2 : ℤ) * (-2 * Real.pi / (5 : ℕ)) : ℝ) * Complex.I) + 2 * ↑Real.pi * Complex.I := by
      push_cast; ring
    rw [hdiff, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [hexp]

private lemma complexRightGen5_inv_apply_of_mem {z : ℂ}
    (hz : z ∈ Metric.closedBall (1 : ℂ) algRadiusFive) :
    leftOpApply ((complexRightGen algRadiusFive 5)⁻¹) z = 1 + zetaFive * (z - 1) := by
  have hinv : (complexRightGen algRadiusFive 5)⁻¹ = complexRightGen algRadiusFive 5 ^ (-1 : ℤ) :=
    (zpow_neg_one _).symm
  rw [hinv, leftOpApply_complexRightGen_zpow_of_mem (-1) hz]
  congr 1
  have hexp : Complex.exp (((-1 : ℤ) * (-2 * Real.pi / (5 : ℕ)) : ℝ) * Complex.I) = zetaFive := by
    rw [zetaFive_def]
    congr 1
    push_cast
    ring
  rw [hexp]

/-- First piecewise translation word $w_1 = a^{-2} b^{-1} a^{-1} b^{-1}$ in
$GG_5(\sqrt{3+\varphi})$. -/
noncomputable def pentWord1 : (Equiv.Perm ℂ)ᵐᵒᵖ :=
  let a := complexLeftGen algRadiusFive 5
  let b := complexRightGen algRadiusFive 5
  a ^ (-2 : ℤ) * b⁻¹ * a⁻¹ * b⁻¹

/-- Second piecewise translation word $w_2 = a b a b^2$ in $GG_5(\sqrt{3+\varphi})$. -/
noncomputable def pentWord2 : (Equiv.Perm ℂ)ᵐᵒᵖ :=
  let a := complexLeftGen algRadiusFive 5
  let b := complexRightGen algRadiusFive 5
  a * b * a * b ^ (2 : ℤ)

/-- Third piecewise translation word $w_3 = a b a b^{-1} a^{-1} b^{-1}$ in
$GG_5(\sqrt{3+\varphi})$. -/
noncomputable def pentWord3 : (Equiv.Perm ℂ)ᵐᵒᵖ :=
  let a := complexLeftGen algRadiusFive 5
  let b := complexRightGen algRadiusFive 5
  a * b * a * b⁻¹ * a⁻¹ * b⁻¹

private lemma pentWords_mem :
    pentWord1 ∈ twoDiskGroupComplex 5 5 algRadiusFive algRadiusFive ∧
      pentWord2 ∈ twoDiskGroupComplex 5 5 algRadiusFive algRadiusFive ∧
      pentWord3 ∈ twoDiskGroupComplex 5 5 algRadiusFive algRadiusFive := by
  have ha : complexLeftGen algRadiusFive 5 ∈
      twoDiskGroupComplex 5 5 algRadiusFive algRadiusFive :=
    complexLeftGen_mem 5 5 algRadiusFive algRadiusFive
  have hb : complexRightGen algRadiusFive 5 ∈
      twoDiskGroupComplex 5 5 algRadiusFive algRadiusFive :=
    complexRightGen_mem 5 5 algRadiusFive algRadiusFive
  refine ⟨?_, ?_, ?_⟩
  · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
      (Subgroup.zpow_mem _ ha _) (Subgroup.inv_mem _ hb)) (Subgroup.inv_mem _ ha))
      (Subgroup.inv_mem _ hb)
  · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ ha hb) ha)
      (Subgroup.zpow_mem _ hb _)
  · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
      (Subgroup.mul_mem _ ha hb) ha) (Subgroup.inv_mem _ hb)) (Subgroup.inv_mem _ ha))
      (Subgroup.inv_mem _ hb)

private lemma mem_rightBall_of_seg {z u v : ℂ} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hz : z = ((1 - s : ℝ) : ℂ) * u + (s : ℂ) * v)
    (hu : Complex.normSq (u - 1) ≤ algRadiusFive ^ 2)
    (hv : Complex.normSq (v - 1) ≤ algRadiusFive ^ 2) :
    z ∈ Metric.closedBall (1 : ℂ) algRadiusFive := by
  have hr : 0 ≤ algRadiusFive := by rw [algRadiusFive_def]; positivity
  rw [hz]
  exact mem_closedBall_on_segment hr hu hv hs0 hs1

private lemma mem_leftBall_of_seg {z u v : ℂ} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hz : z = ((1 - s : ℝ) : ℂ) * u + (s : ℂ) * v)
    (hu : Complex.normSq (u + 1) ≤ algRadiusFive ^ 2)
    (hv : Complex.normSq (v + 1) ≤ algRadiusFive ^ 2) :
    z ∈ Metric.closedBall (-1 : ℂ) algRadiusFive := by
  have hr : 0 ≤ algRadiusFive := by rw [algRadiusFive_def]; positivity
  rw [hz]
  refine mem_closedBall_on_segment hr ?_ ?_ hs0 hs1
  · rwa [sub_neg_eq_add]
  · rwa [sub_neg_eq_add]

private lemma affine_left_step {z u v u' v' ω : ℂ} {s : ℝ}
    (hz : z = ((1 - s : ℝ) : ℂ) * u + (s : ℂ) * v)
    (hu : (-1 : ℂ) + ω * (u + 1) = u')
    (hv : (-1 : ℂ) + ω * (v + 1) = v') :
    (-1 : ℂ) + ω * (z + 1) = ((1 - s : ℝ) : ℂ) * u' + (s : ℂ) * v' := by
  rw [hz, ← hu, ← hv]
  push_cast
  ring

private lemma affine_right_step {z u v u' v' ω : ℂ} {s : ℝ}
    (hz : z = ((1 - s : ℝ) : ℂ) * u + (s : ℂ) * v)
    (hu : (1 : ℂ) + ω * (u - 1) = u')
    (hv : (1 : ℂ) + ω * (v - 1) = v') :
    (1 : ℂ) + ω * (z - 1) = ((1 - s : ℝ) : ℂ) * u' + (s : ℂ) * v' := by
  rw [hz, ← hu, ← hv]
  push_cast
  ring

private lemma pentWord1_apply_of_mem_seg {t : ℝ} (ht0 : -1 ≤ t) (ht1 : t ≤ 1 - Real.goldenRatio) :
    leftOpApply pentWord1 (((t : ℝ) : ℂ) * pentPtE) =
      (((t + 2 * (Real.goldenRatio - 1) : ℝ) : ℂ) * pentPtE) := by
  have hphi1 := Real.one_lt_goldenRatio
  have hphi2 := Real.goldenRatio_lt_two
  obtain ⟨s, hs0, hs1, hseg⟩ :=
    seg_point_eq_convex (by linarith : (-1 : ℝ) < 1 - Real.goldenRatio) ht0 ht1
  have hz_eq : ((t : ℝ) : ℂ) * pentPtE =
      ((1 - s : ℝ) : ℂ) * (-pentPtE) + (s : ℂ) * (-pentPtF) := by
    rw [hseg, pentPtF_eq_mul_pentPtE]; push_cast; ring
  have hp0 : ((t : ℝ) : ℂ) * pentPtE ∈ Metric.closedBall (-1 : ℂ) algRadiusFive :=
    mem_leftBall_of_seg hs0 hs1 hz_eq
      (by
        rw [neg_pentPtE_cyc5, cyc5_one, cyc5_add]
        exact normSq_cyc5_le_r5 (by decide) (by decide))
      (by
        rw [neg_pentPtF_cyc5, cyc5_one, cyc5_add]
        exact normSq_cyc5_le_r5 (by decide) (by decide))
  set z₁ := leftOpApply (complexLeftGen algRadiusFive 5 ^ (-2 : ℤ)) (((t : ℝ) : ℂ) * pentPtE)
  have hz₁_eq : z₁ = ((1 - s : ℝ) : ℂ) * cyc5 (-2) (-1) 0 (-2) + (s : ℂ) * cyc5 1 1 1 2 := by
    dsimp [z₁]; rw [complexLeftGen5_zpow_neg_two_apply_of_mem hp0]
    refine affine_left_step hz_eq ?_ ?_
    · rw [neg_pentPtE_cyc5, cyc5_neg_one, cyc5_one, cyc5_add,
        mul_comm (zetaFive ^ 2), cyc5_mul_zetaFive_sq, cyc5_add]; norm_num
    · rw [neg_pentPtF_cyc5, cyc5_neg_one, cyc5_one, cyc5_add,
        mul_comm (zetaFive ^ 2), cyc5_mul_zetaFive_sq, cyc5_add]; norm_num
  have hp1 : z₁ ∈ Metric.closedBall (1 : ℂ) algRadiusFive :=
    mem_rightBall_of_seg hs0 hs1 hz₁_eq
      (by
        rw [cyc5_one, cyc5_sub]; exact normSq_cyc5_le_r5 (by decide) (by decide))
      (by
        rw [cyc5_one, cyc5_sub]; exact normSq_cyc5_le_r5 (by decide) (by decide))
  set z₂ := leftOpApply ((complexRightGen algRadiusFive 5)⁻¹) z₁
  have hz₂_eq : z₂ = ((1 - s : ℝ) : ℂ) * cyc5 3 (-1) 1 2 +
      (s : ℂ) * cyc5 (-1) (-2) (-1) (-1) := by
    dsimp [z₂]; rw [complexRightGen5_inv_apply_of_mem hp1]
    refine affine_right_step hz₁_eq ?_ ?_
    · rw [cyc5_one, cyc5_sub, mul_comm zetaFive, cyc5_mul_zetaFive, cyc5_add]; norm_num
    · rw [cyc5_one, cyc5_sub, mul_comm zetaFive, cyc5_mul_zetaFive, cyc5_add]; norm_num
  have hp2 : z₂ ∈ Metric.closedBall (-1 : ℂ) algRadiusFive :=
    mem_leftBall_of_seg hs0 hs1 hz₂_eq
      (by
        rw [cyc5_one, cyc5_add]
        exact normSq_cyc5_le_r5 (by decide) (by decide))
      (by
        rw [cyc5_one, cyc5_add]
        exact normSq_cyc5_le_r5 (by decide) (by decide))
  set z₃ := leftOpApply ((complexLeftGen algRadiusFive 5)⁻¹) z₂
  have hz₃_eq : z₃ = ((1 - s : ℝ) : ℂ) * cyc5 (-3) 2 (-3) (-1) +
      (s : ℂ) * cyc5 0 1 (-1) 0 := by
    dsimp [z₃]; rw [complexLeftGen5_inv_apply_of_mem hp2]
    refine affine_left_step hz₂_eq ?_ ?_
    · rw [cyc5_neg_one, cyc5_one, cyc5_add,
        mul_comm zetaFive, cyc5_mul_zetaFive, cyc5_add]; norm_num
    · rw [cyc5_neg_one, cyc5_one, cyc5_add,
        mul_comm zetaFive, cyc5_mul_zetaFive, cyc5_add]; norm_num
  have hp3 : z₃ ∈ Metric.closedBall (1 : ℂ) algRadiusFive :=
    mem_rightBall_of_seg hs0 hs1 hz₃_eq
      (by
        rw [cyc5_one, cyc5_sub]; exact normSq_cyc5_le_r5 (by decide) (by decide))
      (by
        rw [cyc5_one, cyc5_sub]; exact normSq_cyc5_le_r5 (by decide) (by decide))
  have hfinal : leftOpApply pentWord1 (((t : ℝ) : ℂ) * pentPtE) =
      ((1 - s : ℝ) : ℂ) * pentPtG + (s : ℂ) * pentPtF := by
    dsimp [pentWord1]; simp only [leftOpApply_mul]
    change leftOpApply ((complexRightGen algRadiusFive 5)⁻¹) z₃ = _
    rw [complexRightGen5_inv_apply_of_mem hp3]
    refine affine_right_step hz₃_eq ?_ ?_
    · rw [pentPtG_cyc5, cyc5_one, cyc5_sub, mul_comm zetaFive, cyc5_mul_zetaFive, cyc5_add]
      norm_num
    · rw [pentPtF_cyc5, cyc5_one, cyc5_sub, mul_comm zetaFive, cyc5_mul_zetaFive, cyc5_add]
      norm_num
  rw [hfinal, pentPtG_eq_mul_pentPtE, pentPtF_eq_mul_pentPtE,
    show ((t + 2 * (Real.goldenRatio - 1) : ℝ) : ℂ) * pentPtE =
      ((t : ℝ) : ℂ) * pentPtE + 2 * (↑(Real.goldenRatio - 1) * pentPtE) by push_cast; ring,
    hz_eq, pentPtF_eq_mul_pentPtE]
  push_cast
  ring

private lemma pentWord2_apply_of_mem_seg {t : ℝ}
    (ht0 : 1 - Real.goldenRatio ≤ t) (ht1 : t ≤ 3 - 2 * Real.goldenRatio) :
    leftOpApply pentWord2 (((t : ℝ) : ℂ) * pentPtE) =
      (((t + 2 * (Real.goldenRatio - 1) : ℝ) : ℂ) * pentPtE) := by
  have hphi1 := Real.one_lt_goldenRatio
  have hphi2 := Real.goldenRatio_lt_two
  obtain ⟨s, hs0, hs1, hseg⟩ :=
    seg_point_eq_convex (by linarith : 1 - Real.goldenRatio < 3 - 2 * Real.goldenRatio) ht0 ht1
  have hz_eq : ((t : ℝ) : ℂ) * pentPtE =
      ((1 - s : ℝ) : ℂ) * (-pentPtF) + (s : ℂ) * (-pentPtG) := by
    rw [hseg, pentPtF_eq_mul_pentPtE, pentPtG_eq_mul_pentPtE]; push_cast; ring
  have hp0 : ((t : ℝ) : ℂ) * pentPtE ∈ Metric.closedBall (-1 : ℂ) algRadiusFive :=
    mem_leftBall_of_seg hs0 hs1 hz_eq
      (by
        rw [neg_pentPtF_cyc5, cyc5_one, cyc5_add]
        exact normSq_cyc5_le_r5 (by decide) (by decide))
      (by
        rw [neg_pentPtG_cyc5, cyc5_one, cyc5_add]
        exact normSq_cyc5_le_r5 (by decide) (by decide))
  set z₁ := leftOpApply (complexLeftGen algRadiusFive 5) (((t : ℝ) : ℂ) * pentPtE)
  have hz₁_eq : z₁ = ((1 - s : ℝ) : ℂ) * cyc5 0 (-1) 1 0 + (s : ℂ) * cyc5 3 (-2) 3 1 := by
    dsimp [z₁]; rw [complexLeftGen5_apply_of_mem hp0]
    refine affine_left_step hz_eq ?_ ?_
    · rw [neg_pentPtF_cyc5, cyc5_neg_one, cyc5_one, cyc5_add,
        mul_comm (zetaFive ^ 4), cyc5_mul_zetaFive_pow_four, cyc5_add]; norm_num
    · rw [neg_pentPtG_cyc5, cyc5_neg_one, cyc5_one, cyc5_add,
        mul_comm (zetaFive ^ 4), cyc5_mul_zetaFive_pow_four, cyc5_add]; norm_num
  have hp1 : z₁ ∈ Metric.closedBall (1 : ℂ) algRadiusFive :=
    mem_rightBall_of_seg hs0 hs1 hz₁_eq
      (by
        rw [cyc5_one, cyc5_sub]; exact normSq_cyc5_le_r5 (by decide) (by decide))
      (by
        rw [cyc5_one, cyc5_sub]; exact normSq_cyc5_le_r5 (by decide) (by decide))
  set z₂ := leftOpApply (complexRightGen algRadiusFive 5) z₁
  have hz₂_eq : z₂ = ((1 - s : ℝ) : ℂ) * cyc5 1 2 1 1 + (s : ℂ) * cyc5 (-3) 1 (-1) (-2) := by
    dsimp [z₂]; rw [complexRightGen5_apply_of_mem hp1]
    refine affine_right_step hz₁_eq ?_ ?_
    · rw [cyc5_one, cyc5_sub, mul_comm (zetaFive ^ 4), cyc5_mul_zetaFive_pow_four, cyc5_add]
      norm_num
    · rw [cyc5_one, cyc5_sub, mul_comm (zetaFive ^ 4), cyc5_mul_zetaFive_pow_four, cyc5_add]
      norm_num
  have hp2 : z₂ ∈ Metric.closedBall (-1 : ℂ) algRadiusFive :=
    mem_leftBall_of_seg hs0 hs1 hz₂_eq
      (by
        rw [cyc5_one, cyc5_add]
        exact normSq_cyc5_le_r5 (by decide) (by decide))
      (by
        rw [cyc5_one, cyc5_add]
        exact normSq_cyc5_le_r5 (by decide) (by decide))
  set z₃ := leftOpApply (complexLeftGen algRadiusFive 5) z₂
  have hz₃_eq : z₃ = ((1 - s : ℝ) : ℂ) * cyc5 (-1) (-1) (-1) (-2) +
      (s : ℂ) * cyc5 2 1 0 2 := by
    dsimp [z₃]; rw [complexLeftGen5_apply_of_mem hp2]
    refine affine_left_step hz₂_eq ?_ ?_
    · rw [cyc5_neg_one, cyc5_one, cyc5_add,
        mul_comm (zetaFive ^ 4), cyc5_mul_zetaFive_pow_four, cyc5_add]; norm_num
    · rw [cyc5_neg_one, cyc5_one, cyc5_add,
        mul_comm (zetaFive ^ 4), cyc5_mul_zetaFive_pow_four, cyc5_add]; norm_num
  have hp3 : z₃ ∈ Metric.closedBall (1 : ℂ) algRadiusFive :=
    mem_rightBall_of_seg hs0 hs1 hz₃_eq
      (by
        rw [cyc5_one, cyc5_sub]; exact normSq_cyc5_le_r5 (by decide) (by decide))
      (by
        rw [cyc5_one, cyc5_sub]; exact normSq_cyc5_le_r5 (by decide) (by decide))
  have hfinal : leftOpApply pentWord2 (((t : ℝ) : ℂ) * pentPtE) =
      ((1 - s : ℝ) : ℂ) * pentPtF + (s : ℂ) * pentPtE := by
    dsimp [pentWord2]; simp only [leftOpApply_mul]
    change leftOpApply (complexRightGen algRadiusFive 5 ^ (2 : ℤ)) z₃ = _
    rw [complexRightGen5_sq_apply_of_mem hp3]
    refine affine_right_step hz₃_eq ?_ ?_
    · rw [pentPtF_cyc5, cyc5_one, cyc5_sub, mul_comm (zetaFive ^ 3), cyc5_mul_zetaFive_cube,
        cyc5_add]; norm_num
    · rw [pentPtE_cyc5, cyc5_one, cyc5_sub, mul_comm (zetaFive ^ 3), cyc5_mul_zetaFive_cube,
        cyc5_add]; norm_num
  rw [hfinal, pentPtF_eq_mul_pentPtE,
    show ((t + 2 * (Real.goldenRatio - 1) : ℝ) : ℂ) * pentPtE =
      ((t : ℝ) : ℂ) * pentPtE + 2 * (↑(Real.goldenRatio - 1) * pentPtE) by push_cast; ring,
    hz_eq, pentPtF_eq_mul_pentPtE, pentPtG_eq_mul_pentPtE]
  push_cast
  ring

private lemma pentWord3_apply_of_mem_seg {t : ℝ}
    (ht0 : 3 - 2 * Real.goldenRatio ≤ t) (ht1 : t ≤ 1) :
    leftOpApply pentWord3 (((t : ℝ) : ℂ) * pentPtE) =
      (((t + (2 * Real.goldenRatio - 4) : ℝ) : ℂ) * pentPtE) := by
  have hphi1 := Real.one_lt_goldenRatio
  have hphi2 := Real.goldenRatio_lt_two
  obtain ⟨s, hs0, hs1, hseg⟩ :=
    seg_point_eq_convex (by linarith : 3 - 2 * Real.goldenRatio < 1) ht0 ht1
  have hz_eq : ((t : ℝ) : ℂ) * pentPtE =
      ((1 - s : ℝ) : ℂ) * (-pentPtG) + (s : ℂ) * pentPtE := by
    rw [hseg, pentPtG_eq_mul_pentPtE]; push_cast; ring
  have hp0 : ((t : ℝ) : ℂ) * pentPtE ∈ Metric.closedBall (-1 : ℂ) algRadiusFive :=
    mem_leftBall_of_seg hs0 hs1 hz_eq
      (by
        rw [neg_pentPtG_cyc5, cyc5_one, cyc5_add]
        exact normSq_cyc5_le_r5 (by decide) (by decide))
      (by
        rw [pentPtE_cyc5, cyc5_one, cyc5_add]
        exact normSq_cyc5_le_r5 (by decide) (by decide))
  set z₁ := leftOpApply (complexLeftGen algRadiusFive 5) (((t : ℝ) : ℂ) * pentPtE)
  have hz₁_eq : z₁ = ((1 - s : ℝ) : ℂ) * cyc5 3 (-2) 3 1 +
      (s : ℂ) * cyc5 (-1) (-2) (-1) (-1) := by
    dsimp [z₁]; rw [complexLeftGen5_apply_of_mem hp0]
    refine affine_left_step hz_eq ?_ ?_
    · rw [neg_pentPtG_cyc5, cyc5_neg_one, cyc5_one, cyc5_add,
        mul_comm (zetaFive ^ 4), cyc5_mul_zetaFive_pow_four, cyc5_add]; norm_num
    · rw [pentPtE_cyc5, cyc5_neg_one, cyc5_one, cyc5_add,
        mul_comm (zetaFive ^ 4), cyc5_mul_zetaFive_pow_four, cyc5_add]; norm_num
  have hp1 : z₁ ∈ Metric.closedBall (1 : ℂ) algRadiusFive :=
    mem_rightBall_of_seg hs0 hs1 hz₁_eq
      (by rw [cyc5_one, cyc5_sub]; exact normSq_cyc5_le_r5 (by decide) (by decide))
      (by rw [cyc5_one, cyc5_sub]; exact normSq_cyc5_le_r5 (by decide) (by decide))
  set z₂ := leftOpApply (complexRightGen algRadiusFive 5) z₁
  have hz₂_eq : z₂ = ((1 - s : ℝ) : ℂ) * cyc5 (-3) 1 (-1) (-2) + (s : ℂ) * cyc5 1 1 1 2 := by
    dsimp [z₂]; rw [complexRightGen5_apply_of_mem hp1]
    refine affine_right_step hz₁_eq ?_ ?_
    · rw [cyc5_one, cyc5_sub, mul_comm (zetaFive ^ 4), cyc5_mul_zetaFive_pow_four, cyc5_add]
      norm_num
    · rw [cyc5_one, cyc5_sub, mul_comm (zetaFive ^ 4), cyc5_mul_zetaFive_pow_four, cyc5_add]
      norm_num
  have hp2 : z₂ ∈ Metric.closedBall (-1 : ℂ) algRadiusFive :=
    mem_leftBall_of_seg hs0 hs1 hz₂_eq
      (by rw [cyc5_one, cyc5_add]; exact normSq_cyc5_le_r5 (by decide) (by decide))
      (by rw [cyc5_one, cyc5_add]; exact normSq_cyc5_le_r5 (by decide) (by decide))
  set z₃ := leftOpApply (complexLeftGen algRadiusFive 5) z₂
  have hz₃_eq : z₃ = ((1 - s : ℝ) : ℂ) * cyc5 2 1 0 2 + (s : ℂ) * cyc5 (-2) (-1) 0 (-2) := by
    dsimp [z₃]; rw [complexLeftGen5_apply_of_mem hp2]
    refine affine_left_step hz₂_eq ?_ ?_
    · rw [cyc5_neg_one, cyc5_one, cyc5_add,
        mul_comm (zetaFive ^ 4), cyc5_mul_zetaFive_pow_four, cyc5_add]; norm_num
    · rw [cyc5_neg_one, cyc5_one, cyc5_add,
        mul_comm (zetaFive ^ 4), cyc5_mul_zetaFive_pow_four, cyc5_add]; norm_num
  have hp3 : z₃ ∈ Metric.closedBall (1 : ℂ) algRadiusFive :=
    mem_rightBall_of_seg hs0 hs1 hz₃_eq
      (by rw [cyc5_one, cyc5_sub]; exact normSq_cyc5_le_r5 (by decide) (by decide))
      (by rw [cyc5_one, cyc5_sub]; exact normSq_cyc5_le_r5 (by decide) (by decide))
  set z₄ := leftOpApply ((complexRightGen algRadiusFive 5)⁻¹) z₃
  have hz₄_eq : z₄ = ((1 - s : ℝ) : ℂ) * cyc5 (-1) (-1) (-1) (-2) +
      (s : ℂ) * cyc5 3 (-1) 1 2 := by
    dsimp [z₄]; rw [complexRightGen5_inv_apply_of_mem hp3]
    refine affine_right_step hz₃_eq ?_ ?_
    · rw [cyc5_one, cyc5_sub, mul_comm zetaFive, cyc5_mul_zetaFive, cyc5_add]; norm_num
    · rw [cyc5_one, cyc5_sub, mul_comm zetaFive, cyc5_mul_zetaFive, cyc5_add]; norm_num
  have hp4 : z₄ ∈ Metric.closedBall (-1 : ℂ) algRadiusFive :=
    mem_leftBall_of_seg hs0 hs1 hz₄_eq
      (by rw [cyc5_one, cyc5_add]; exact normSq_cyc5_le_r5 (by decide) (by decide))
      (by rw [cyc5_one, cyc5_add]; exact normSq_cyc5_le_r5 (by decide) (by decide))
  set z₅ := leftOpApply ((complexLeftGen algRadiusFive 5)⁻¹) z₄
  have hz₅_eq : z₅ = ((1 - s : ℝ) : ℂ) * cyc5 1 2 1 1 + (s : ℂ) * cyc5 (-3) 2 (-3) (-1) := by
    dsimp [z₅]; rw [complexLeftGen5_inv_apply_of_mem hp4]
    refine affine_left_step hz₄_eq ?_ ?_
    · rw [cyc5_neg_one, cyc5_one, cyc5_add,
        mul_comm zetaFive, cyc5_mul_zetaFive, cyc5_add]; norm_num
    · rw [cyc5_neg_one, cyc5_one, cyc5_add,
        mul_comm zetaFive, cyc5_mul_zetaFive, cyc5_add]; norm_num
  have hp5 : z₅ ∈ Metric.closedBall (1 : ℂ) algRadiusFive :=
    mem_rightBall_of_seg hs0 hs1 hz₅_eq
      (by rw [cyc5_one, cyc5_sub]; exact normSq_cyc5_le_r5 (by decide) (by decide))
      (by rw [cyc5_one, cyc5_sub]; exact normSq_cyc5_le_r5 (by decide) (by decide))
  have hfinal : leftOpApply pentWord3 (((t : ℝ) : ℂ) * pentPtE) =
      ((1 - s : ℝ) : ℂ) * (-pentPtE) + (s : ℂ) * pentPtG := by
    dsimp [pentWord3]; simp only [leftOpApply_mul]
    change leftOpApply ((complexRightGen algRadiusFive 5)⁻¹) z₅ = _
    rw [complexRightGen5_inv_apply_of_mem hp5]
    refine affine_right_step hz₅_eq ?_ ?_
    · rw [neg_pentPtE_cyc5, cyc5_one, cyc5_sub, mul_comm zetaFive, cyc5_mul_zetaFive, cyc5_add]
      norm_num
    · rw [pentPtG_cyc5, cyc5_one, cyc5_sub, mul_comm zetaFive, cyc5_mul_zetaFive, cyc5_add]
      norm_num
  rw [hfinal, pentPtG_eq_mul_pentPtE,
    show ((t + (2 * Real.goldenRatio - 4) : ℝ) : ℂ) * pentPtE =
      ((t : ℝ) : ℂ) * pentPtE + ↑(2 * Real.goldenRatio - 4) * pentPtE by push_cast; ring,
    hz_eq, pentPtG_eq_mul_pentPtE]
  push_cast
  ring

private noncomputable def pentStepParam (t : ℝ) : ℝ :=
  if t < 3 - 2 * Real.goldenRatio then t + 2 * (Real.goldenRatio - 1)
  else t + (2 * Real.goldenRatio - 4)

private lemma pentStepParam_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    pentStepParam t ∈ Set.Icc (-1 : ℝ) 1 := by
  rcases ht with ⟨ht0, ht1⟩
  have hphi1 := Real.one_lt_goldenRatio
  have hphi2 := Real.goldenRatio_lt_two
  dsimp [pentStepParam]
  split_ifs with hlt <;> constructor <;> linarith

private lemma pentStepParam_mem_orbit {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    ((pentStepParam t : ℝ) : ℂ) * pentPtE ∈
      twoDiskOrbitComplex 5 5 algRadiusFive algRadiusFive (((t : ℝ) : ℂ) * pentPtE) := by
  rcases ht with ⟨ht0, ht1⟩
  obtain ⟨hw1, hw2, hw3⟩ := pentWords_mem
  rw [mem_twoDiskOrbitComplex_iff]
  dsimp [pentStepParam]
  split_ifs with hlt
  · by_cases hlt1 : t ≤ 1 - Real.goldenRatio
    · exact ⟨pentWord1, hw1, pentWord1_apply_of_mem_seg ht0 hlt1⟩
    · push Not at hlt1
      exact ⟨pentWord2, hw2, pentWord2_apply_of_mem_seg hlt1.le hlt.le⟩
  · push Not at hlt
    exact ⟨pentWord3, hw3, pentWord3_apply_of_mem_seg hlt ht1⟩

private lemma iterate_pentStepParam_mem_and_form :
    ∀ k : ℕ, (pentStepParam^[k] 0) ∈ Set.Icc (-1 : ℝ) 1 ∧
      ∃ a b : ℤ, a + b = k ∧ 0 ≤ a ∧ 0 ≤ b ∧
        pentStepParam^[k] 0 = a * (2 * Real.goldenRatio - 2) + b * (2 * Real.goldenRatio - 4)
  | 0 => ⟨⟨by norm_num, by norm_num⟩, 0, 0, by simp, le_rfl, le_rfl, by simp⟩
  | k + 1 => by
    obtain ⟨hmem, a, b, hab, ha, hb, hform⟩ := iterate_pentStepParam_mem_and_form k
    rw [Function.iterate_succ_apply']
    refine ⟨pentStepParam_mem_Icc hmem, ?_⟩
    change ∃ a' b' : ℤ, a' + b' = (k + 1 : ℕ) ∧ 0 ≤ a' ∧ 0 ≤ b' ∧
      (if pentStepParam^[k] 0 < 3 - 2 * Real.goldenRatio then
        pentStepParam^[k] 0 + 2 * (Real.goldenRatio - 1)
      else pentStepParam^[k] 0 + (2 * Real.goldenRatio - 4)) =
        a' * (2 * Real.goldenRatio - 2) + b' * (2 * Real.goldenRatio - 4)
    split_ifs with hlt
    · refine ⟨a + 1, b, by omega, by omega, hb, ?_⟩
      rw [hform]; push_cast; ring
    · refine ⟨a, b + 1, by omega, ha, by omega, ?_⟩
      rw [hform]; push_cast; ring

private lemma iterate_pentStepParam_mem_orbit :
    ∀ k : ℕ, ((pentStepParam^[k] 0 : ℝ) : ℂ) * pentPtE ∈
      twoDiskOrbitComplex 5 5 algRadiusFive algRadiusFive 0
  | 0 => by
    rw [mem_twoDiskOrbitComplex_iff]
    exact ⟨1, Subgroup.one_mem _, by simp⟩
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    have ih := iterate_pentStepParam_mem_orbit k
    have hmem := (iterate_pentStepParam_mem_and_form k).1
    have hstep := pentStepParam_mem_orbit hmem
    rw [mem_twoDiskOrbitComplex_iff] at ih hstep ⊢
    rcases ih with ⟨g₁, hg₁, hg₁_eq⟩
    rcases hstep with ⟨g₂, hg₂, hg₂_eq⟩
    exact ⟨g₁ * g₂, Subgroup.mul_mem _ hg₁ hg₂, by rw [leftOpApply_mul, hg₁_eq, hg₂_eq]⟩

private lemma pentPtE_ne_zero : pentPtE ≠ 0 := by
  intro h
  have hns : Complex.normSq pentPtE = 0 := by rw [h, map_zero]
  rw [pentPtE_cyc5, normSq_cyc5] at hns
  norm_num at hns
  have hphi2 := Real.goldenRatio_lt_two
  linarith

private lemma injective_iterate_pentStepParam :
    Function.Injective (fun k : ℕ ↦ ((pentStepParam^[k] 0 : ℝ) : ℂ) * pentPtE) := by
  intro j k hjk
  have hreal_c : ((pentStepParam^[j] 0 : ℝ) : ℂ) = ((pentStepParam^[k] 0 : ℝ) : ℂ) :=
    mul_right_cancel₀ pentPtE_ne_zero hjk
  have heq : pentStepParam^[j] 0 = pentStepParam^[k] 0 := Complex.ofReal_injective hreal_c
  obtain ⟨_, aj, bj, habj, _, _, hfj⟩ := iterate_pentStepParam_mem_and_form j
  obtain ⟨_, ak, bk, habk, _, _, hfk⟩ := iterate_pentStepParam_mem_and_form k
  rw [hfj, hfk] at heq
  set da : ℤ := aj - ak
  set db : ℤ := bj - bk
  have hrel : (2 * (da : ℝ) + 2 * (db : ℝ)) * Real.goldenRatio = 2 * (da : ℝ) + 4 * (db : ℝ) := by
    have h1 : (da : ℝ) = (aj : ℝ) - ak := by simp [da]
    have h2 : (db : ℝ) = (bj : ℝ) - bk := by simp [db]
    rw [h1, h2]
    linarith
  have hcoeff_zero : 2 * da + 2 * db = 0 := by
    by_contra hne
    have hrat : Real.goldenRatio = ((2 * da + 4 * db : ℚ) / (2 * da + 2 * db : ℚ) : ℚ) := by
      have hne_r : 2 * (da : ℝ) + 2 * (db : ℝ) ≠ 0 := by exact_mod_cast hne
      push_cast
      rw [eq_div_iff hne_r]
      linarith [hrel]
    exact Real.goldenRatio_irrational ⟨(2 * da + 4 * db) / (2 * da + 2 * db), hrat.symm⟩
  have hdb : db = 0 := by
    have h0 : (2 * da + 4 * db : ℝ) = 0 := by
      have hc : (2 * da + 2 * db : ℝ) = 0 := by exact_mod_cast hcoeff_zero
      rw [hc, zero_mul] at hrel
      exact hrel.symm
    have h0_int : 2 * da + 4 * db = 0 := by exact_mod_cast h0
    omega
  have hda : da = 0 := by omega
  omega

/-- The origin `0 : ℂ` has an infinite orbit in $GG_5(\sqrt{3 + \varphi})$. -/
theorem infinite_twoDiskOrbitComplex_five_zero :
    (twoDiskOrbitComplex 5 5 algRadiusFive algRadiusFive 0).Infinite := by
  refine (Set.infinite_range_of_injective injective_iterate_pentStepParam).mono ?_
  rintro _ ⟨k, rfl⟩
  exact iterate_pentStepParam_mem_orbit k

/-- The pentagonal two-disk group $GG_5(r)$ is infinite at $r = \sqrt{3 + \varphi}$
(`algRadiusFive`). -/
theorem infinite_twoDiskGroup_five_algRadiusFive :
    Infinite (twoDiskGroup 5 5 algRadiusFive algRadiusFive) := by
  rw [infinite_twoDiskGroup_iff_complex]
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  refine infinite_twoDiskOrbitComplex_five_zero
    ((Set.finite_range fun g : twoDiskGroupComplex 5 5 algRadiusFive algRadiusFive ↦
      leftOpApply g.1 0).subset ?_)
  rintro z hz
  rcases mem_twoDiskOrbitComplex_iff.mp hz with ⟨g, hgG, rfl⟩
  exact ⟨⟨g, hgG⟩, rfl⟩

/-- Upper bound `criticalRadius 5 5 ≤ algRadiusFive` ($r_c(GG_5) \le \sqrt{3 + \varphi}$). -/
theorem criticalRadius_five_le : criticalRadius 5 5 ≤ algRadiusFive := by
  rw [criticalRadius_def]
  exact csInf_le (bddBelow_infiniteRadii 5 5) infinite_twoDiskGroup_five_algRadiusFive

end PentagonalCritical

end Papers.arxiv_2302_12950
