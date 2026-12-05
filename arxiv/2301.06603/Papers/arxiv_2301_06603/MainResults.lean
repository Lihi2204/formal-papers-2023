module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mojtaba Bakherad, Monire Hajmohamadi,
   Rahmatollah Lashkaripour, Satyajit Sahoo, "Some extensions of Berezin number inequalities on
   operators", arXiv:2301.06603, https://arxiv.org/abs/2301.06603. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_06603.Defs

import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Main Results: Berezin Number Inequalities for Operator Matrices (`arXiv:2301.06603`)

This module formalizes Section 2 ("Main results") of Bakherad, Hajmohamadi, Lashkaripour, and
Sahoo, *Some extensions of Berezin number inequalities on operators* (`arXiv:2301.06603v1`), using
standard Lean axioms only:

* **Lemma 2.1**: Upper bounds for the Berezin number of diagonal (`blockBerezinNumber_diag_le`) and
  off-diagonal (`blockBerezinNumber_offDiag_le`, Eq. (2.1) `blockBerezinNumber_offDiag_self_le`)
  $2 \times 2$ operator matrices, together with the Cartesian rotation formula for the Berezin
  number (`berezinNumber_eq_iSup_realPart` and `blockBerezinNumber_eq_iSup_realPart`).
* **Lemma 2.2**: Convex and concave Hölder–McCarthy inequalities for contractions $\|x\| \le 1$
  (`lemma2_2_a`, `lemma2_2_b`).
* **Lemma 2.3**: Kato's generalized mixed Cauchy–Schwarz inequality (`lemma2_3`).
* **Theorem 2.4**: Berezin number power bounds for off-diagonal operator matrices
  $\begin{bmatrix} 0 & X \\ Y & 0 \end{bmatrix}$ (`theorem2_4_first`, `theorem2_4_second`, together
  with the sharper $2^{r-2}$-constant versions `theorem2_4_first_sharp`,
  `theorem2_4_second_sharp`).
* **Corollary 2.5**, **Remark 2.6**, **Corollary 2.7**, **Corollary 2.8**: Specializations to
  power functions $f(t) = t^p$, $g(t) = t^{1-p}$, $r = 1$, and $Y = X$.
* **Theorem 2.9** and **Corollary 2.10**: Refined off-diagonal Berezin number inequalities with
  the nonnegative remainder term `theorem2_9_eta` (`theorem2_9`, `corollary2_10`).
* **Joint non-vacuity**: `section2_nonvacuity` on `EuclideanSpace ℂ (Fin 2)` with a non-zero
  non-normal Jordan shift operator.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_06603

open scoped ComplexConjugate ENNReal InnerProductSpace Real
open ContinuousLinearMap

/-! ### 1. Lemma 2.1: Diagonal, Off-Diagonal, and Cartesian Bounds -/

section Lemma2_1

variable {H H₁ H₂ Ω Ω₁ Ω₂ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H Ω ℂ]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [RKHS ℂ H₁ Ω₁ ℂ]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [RKHS ℂ H₂ Ω₂ ℂ]

/-- **Lemma 2.1(a)**: The Berezin number of a diagonal $2 \times 2$ operator matrix satisfies
$\mathbf{ber}(\mathrm{diag}(S, R)) \le \max\{\mathbf{ber}(S), \mathbf{ber}(R)\}$. -/
theorem blockBerezinNumber_diag_le (S : H₁ →L[ℂ] H₁) (R : H₂ →L[ℂ] H₂) :
    blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) (blockOp S 0 0 R) ≤
      max (berezinNumber S) (berezinNumber R) := by
  have hmax : 0 ≤ max (berezinNumber S) (berezinNumber R) :=
    le_max_of_le_left (berezinNumber_nonneg S)
  refine (blockBerezinNumber_le_iff hmax).mpr fun p ↦ ?_
  rw [blockBerezinSymbol_blockOp]
  simp only [zero_apply, inner_zero_right, add_zero]
  set k₁ := (prodNormalizedKernel H₁ H₂ p).fst
  set k₂ := (prodNormalizedKernel H₁ H₂ p).snd
  have hk₁ : k₁ = (‖k₁‖ : ℂ) • normalizedKernel H₁ p.1 := by
    rw [Complex.coe_smul]
    exact fst_prodNormalizedKernel_eq_smul_normalizedKernel (H₁ := H₁) (H₂ := H₂) p
  have hk₂ : k₂ = (‖k₂‖ : ℂ) • normalizedKernel H₂ p.2 := by
    rw [Complex.coe_smul]
    exact snd_prodNormalizedKernel_eq_smul_normalizedKernel (H₁ := H₁) (H₂ := H₂) p
  have hS : ‖⟪k₁, S k₁⟫_ℂ‖ ≤ ‖k₁‖ ^ 2 * berezinNumber S := by
    conv_lhs => rw [hk₁]
    rw [map_smul, inner_smul_left, inner_smul_right, norm_mul, norm_mul,
      RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_norm, ← mul_assoc, ← sq,
      ← berezinSymbol_apply]
    exact mul_le_mul_of_nonneg_left (norm_berezinSymbol_le_berezinNumber S p.1) (sq_nonneg _)
  have hR : ‖⟪k₂, R k₂⟫_ℂ‖ ≤ ‖k₂‖ ^ 2 * berezinNumber R := by
    conv_lhs => rw [hk₂]
    rw [map_smul, inner_smul_left, inner_smul_right, norm_mul, norm_mul,
      RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_norm, ← mul_assoc, ← sq,
      ← berezinSymbol_apply]
    exact mul_le_mul_of_nonneg_left (norm_berezinSymbol_le_berezinNumber R p.2) (sq_nonneg _)
  have hsum : ‖k₁‖ ^ 2 + ‖k₂‖ ^ 2 ≤ 1 :=
    norm_fst_sq_add_norm_snd_sq_prodNormalizedKernel_le_one (H₁ := H₁) (H₂ := H₂) p
  calc ‖⟪k₁, S k₁⟫_ℂ + ⟪k₂, R k₂⟫_ℂ‖
      ≤ ‖⟪k₁, S k₁⟫_ℂ‖ + ‖⟪k₂, R k₂⟫_ℂ‖ := norm_add_le _ _
    _ ≤ ‖k₁‖ ^ 2 * berezinNumber S + ‖k₂‖ ^ 2 * berezinNumber R := add_le_add hS hR
    _ ≤ ‖k₁‖ ^ 2 * max (berezinNumber S) (berezinNumber R) +
          ‖k₂‖ ^ 2 * max (berezinNumber S) (berezinNumber R) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg _))
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _))
    _ = (‖k₁‖ ^ 2 + ‖k₂‖ ^ 2) * max (berezinNumber S) (berezinNumber R) := by ring
    _ ≤ 1 * max (berezinNumber S) (berezinNumber R) :=
        mul_le_mul_of_nonneg_right hsum hmax
    _ = max (berezinNumber S) (berezinNumber R) := one_mul _

/-- **Lemma 2.1(b)**: The Berezin number of an off-diagonal $2 \times 2$ operator matrix satisfies
$\mathbf{ber}(\begin{bmatrix} 0 & X \\ Y & 0 \end{bmatrix}) \le \frac{1}{2}(\|X\| + \|Y\|)$. -/
theorem blockBerezinNumber_offDiag_le (X : H₂ →L[ℂ] H₁) (Y : H₁ →L[ℂ] H₂) :
    blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) (blockOp 0 X Y 0) ≤
      (1 / 2 : ℝ) * (‖X‖ + ‖Y‖) := by
  have hrhs : 0 ≤ (1 / 2 : ℝ) * (‖X‖ + ‖Y‖) := by positivity
  refine (blockBerezinNumber_le_iff hrhs).mpr fun p ↦ ?_
  rw [blockBerezinSymbol_blockOp]
  simp only [zero_apply, inner_zero_right, zero_add, add_zero]
  set k₁ := (prodNormalizedKernel H₁ H₂ p).fst
  set k₂ := (prodNormalizedKernel H₁ H₂ p).snd
  have hX : ‖⟪k₁, X k₂⟫_ℂ‖ ≤ ‖k₁‖ * ‖k₂‖ * ‖X‖ := by
    calc ‖⟪k₁, X k₂⟫_ℂ‖
        ≤ ‖k₁‖ * ‖X k₂‖ := norm_inner_le_norm _ _
      _ ≤ ‖k₁‖ * (‖X‖ * ‖k₂‖) :=
          mul_le_mul_of_nonneg_left (X.le_opNorm k₂) (norm_nonneg _)
      _ = ‖k₁‖ * ‖k₂‖ * ‖X‖ := by ring
  have hY : ‖⟪k₂, Y k₁⟫_ℂ‖ ≤ ‖k₁‖ * ‖k₂‖ * ‖Y‖ := by
    calc ‖⟪k₂, Y k₁⟫_ℂ‖
        ≤ ‖k₂‖ * ‖Y k₁‖ := norm_inner_le_norm _ _
      _ ≤ ‖k₂‖ * (‖Y‖ * ‖k₁‖) :=
          mul_le_mul_of_nonneg_left (Y.le_opNorm k₁) (norm_nonneg _)
      _ = ‖k₁‖ * ‖k₂‖ * ‖Y‖ := by ring
  have hprod : ‖k₁‖ * ‖k₂‖ ≤ 1 / 2 :=
    norm_fst_mul_norm_snd_prodNormalizedKernel_le_half (H₁ := H₁) (H₂ := H₂) p
  calc ‖⟪k₁, X k₂⟫_ℂ + ⟪k₂, Y k₁⟫_ℂ‖
      ≤ ‖⟪k₁, X k₂⟫_ℂ‖ + ‖⟪k₂, Y k₁⟫_ℂ‖ := norm_add_le _ _
    _ ≤ ‖k₁‖ * ‖k₂‖ * ‖X‖ + ‖k₁‖ * ‖k₂‖ * ‖Y‖ := add_le_add hX hY
    _ = ‖k₁‖ * ‖k₂‖ * (‖X‖ + ‖Y‖) := by ring
    _ ≤ (1 / 2 : ℝ) * (‖X‖ + ‖Y‖) :=
        mul_le_mul_of_nonneg_right hprod (add_nonneg (norm_nonneg X) (norm_nonneg Y))

/-- **Equation (2.1)** (special case of Lemma 2.1(b)): for $X \in \mathcal{B}(\mathcal{H})$,
$\mathbf{ber}(\begin{bmatrix} 0 & X \\ X & 0 \end{bmatrix}) \le \|X\|$. -/
theorem blockBerezinNumber_offDiag_self_le (X : H →L[ℂ] H) :
    blockBerezinNumber (Ω₁ := Ω) (Ω₂ := Ω) (blockOp 0 X X 0) ≤ ‖X‖ := by
  calc blockBerezinNumber (Ω₁ := Ω) (Ω₂ := Ω) (blockOp 0 X X 0)
      ≤ (1 / 2 : ℝ) * (‖X‖ + ‖X‖) := blockBerezinNumber_offDiag_le X X
    _ = ‖X‖ := by ring

private theorem norm_exp_I_mul_real (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private theorem re_exp_neg_arg_mul (z : ℂ) :
    (Complex.exp (Complex.I * ((-z.arg : ℝ) : ℂ)) * z).re = ‖z‖ := by
  have hpolar : (‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I) = z :=
    Complex.norm_mul_exp_arg_mul_I z
  have hprod : Complex.exp (Complex.I * ((-z.arg : ℝ) : ℂ)) * z = (‖z‖ : ℂ) := by
    conv_lhs => arg 2; rw [← hpolar]
    rw [mul_left_comm, ← Complex.exp_add]
    have hzero : Complex.I * ((-z.arg : ℝ) : ℂ) + (z.arg : ℂ) * Complex.I = 0 := by
      push_cast
      ring
    rw [hzero, Complex.exp_zero, mul_one]
  rw [hprod, Complex.ofReal_re]

/-- **Lemma 2.1(c)**: The Berezin number equals the supremum of the Berezin numbers of rotated
real parts: $\mathbf{ber}(S) = \sup_{\theta \in \mathbb{R}} \mathbf{ber}(\mathrm{Re}(e^{i\theta}
S))$. -/
theorem berezinNumber_eq_iSup_realPart (S : H →L[ℂ] H) :
    berezinNumber S =
      ⨆ θ : ℝ, berezinNumber (realPart (Complex.exp (Complex.I * (θ : ℂ)) • S)) := by
  have hle : ∀ θ : ℝ,
      berezinNumber (realPart (Complex.exp (Complex.I * (θ : ℂ)) • S)) ≤ berezinNumber S := by
    intro θ
    refine (berezinNumber_le_iff (berezinNumber_nonneg S)).mpr fun x ↦ ?_
    rw [berezinSymbol_apply, inner_realPart_self, Complex.norm_real, Real.norm_eq_abs]
    have hre : |RCLike.re ⟪normalizedKernel H x,
        (Complex.exp (Complex.I * (θ : ℂ)) • S) (normalizedKernel H x)⟫_ℂ| ≤
        ‖⟪normalizedKernel H x,
          (Complex.exp (Complex.I * (θ : ℂ)) • S) (normalizedKernel H x)⟫_ℂ‖ := by
      rw [RCLike.re_to_complex]
      exact Complex.abs_re_le_norm _
    refine hre.trans ?_
    rw [smul_apply, inner_smul_right, norm_mul, norm_exp_I_mul_real, one_mul,
      ← berezinSymbol_apply]
    exact norm_berezinSymbol_le_berezinNumber S x
  have hbdd : BddAbove (Set.range fun θ : ℝ ↦
      berezinNumber (realPart (Complex.exp (Complex.I * (θ : ℂ)) • S))) :=
    ⟨berezinNumber S, by rintro _ ⟨θ, rfl⟩; exact hle θ⟩
  apply le_antisymm
  · refine (berezinNumber_le_iff
      (Real.iSup_nonneg fun θ ↦ berezinNumber_nonneg _)).mpr fun x ↦ ?_
    set θ : ℝ := -(berezinSymbol S x).arg
    have hval : ‖berezinSymbol S x‖ =
        ‖berezinSymbol (realPart (Complex.exp (Complex.I * (θ : ℂ)) • S)) x‖ := by
      rw [berezinSymbol_apply (realPart _), inner_realPart_self, Complex.norm_real,
        Real.norm_eq_abs, smul_apply, inner_smul_right, ← berezinSymbol_apply,
        RCLike.re_to_complex, re_exp_neg_arg_mul, abs_norm]
    rw [hval]
    exact (norm_berezinSymbol_le_berezinNumber _ x).trans (le_ciSup hbdd θ)
  · exact Real.iSup_le hle (berezinNumber_nonneg S)

/-- Block-operator version of **Lemma 2.1(c)**:
$\mathbf{ber}(T) = \sup_{\theta \in \mathbb{R}} \mathbf{ber}(\mathrm{Re}(e^{i\theta} T))$ on
$\mathcal{H}_1(\Omega_1) \oplus \mathcal{H}_2(\Omega_2)$. -/
theorem blockBerezinNumber_eq_iSup_realPart
    (T : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂)) :
    blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) T =
      ⨆ θ : ℝ, blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂)
        (realPart (Complex.exp (Complex.I * (θ : ℂ)) • T)) := by
  have hle : ∀ θ : ℝ,
      blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂)
        (realPart (Complex.exp (Complex.I * (θ : ℂ)) • T)) ≤
      blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) T := by
    intro θ
    refine (blockBerezinNumber_le_iff (blockBerezinNumber_nonneg T)).mpr fun p ↦ ?_
    rw [blockBerezinSymbol_apply, inner_realPart_self, Complex.norm_real, Real.norm_eq_abs]
    have hre : |RCLike.re ⟪prodNormalizedKernel H₁ H₂ p,
        (Complex.exp (Complex.I * (θ : ℂ)) • T) (prodNormalizedKernel H₁ H₂ p)⟫_ℂ| ≤
        ‖⟪prodNormalizedKernel H₁ H₂ p,
          (Complex.exp (Complex.I * (θ : ℂ)) • T) (prodNormalizedKernel H₁ H₂ p)⟫_ℂ‖ := by
      rw [RCLike.re_to_complex]
      exact Complex.abs_re_le_norm _
    refine hre.trans ?_
    rw [smul_apply, inner_smul_right, norm_mul, norm_exp_I_mul_real, one_mul,
      ← blockBerezinSymbol_apply]
    exact norm_blockBerezinSymbol_le_blockBerezinNumber T p
  have hbdd : BddAbove (Set.range fun θ : ℝ ↦
      blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂)
        (realPart (Complex.exp (Complex.I * (θ : ℂ)) • T))) :=
    ⟨blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) T, by rintro _ ⟨θ, rfl⟩; exact hle θ⟩
  apply le_antisymm
  · refine (blockBerezinNumber_le_iff
      (Real.iSup_nonneg fun θ ↦ blockBerezinNumber_nonneg _)).mpr fun p ↦ ?_
    set θ : ℝ := -(blockBerezinSymbol (Ω₁ := Ω₁) (Ω₂ := Ω₂) T p).arg
    have hval : ‖blockBerezinSymbol (Ω₁ := Ω₁) (Ω₂ := Ω₂) T p‖ =
        ‖blockBerezinSymbol (Ω₁ := Ω₁) (Ω₂ := Ω₂)
          (realPart (Complex.exp (Complex.I * (θ : ℂ)) • T)) p‖ := by
      conv_rhs => rw [blockBerezinSymbol_apply]
      rw [inner_realPart_self, Complex.norm_real, Real.norm_eq_abs, smul_apply, inner_smul_right,
        ← blockBerezinSymbol_apply, RCLike.re_to_complex, re_exp_neg_arg_mul, abs_norm]
    rw [hval]
    exact (norm_blockBerezinSymbol_le_blockBerezinNumber _ p).trans (le_ciSup hbdd θ)
  · exact Real.iSup_le hle (blockBerezinNumber_nonneg T)

end Lemma2_1

/-! ### 2. Lemma 2.2 (Hölder–McCarthy) and Lemma 2.3 (Kato's Generalized Schwarz Inequality) -/

section Lemma2_2_And_2_3

variable {H H₁ H₂ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- **Lemma 2.2(a)** (convex Hölder–McCarthy inequality for $\|x\| \le 1$): if $T \ge 0$,
$\|x\| \le 1$, and $r \ge 1$, then $(\mathrm{Re}\langle x, T x \rangle)^r \le
\mathrm{Re}\langle x, T^r x \rangle$. -/
theorem lemma2_2_a {T : H →L[ℂ] H} (hT : 0 ≤ T) {x : H} (hx : ‖x‖ ≤ 1) {r : ℝ} (hr : 1 ≤ r) :
    (RCLike.re ⟪x, T x⟫_ℂ) ^ r ≤ RCLike.re ⟪x, (T ^ r) x⟫_ℂ := by
  have h1 := ContinuousLinearMap.re_inner_rpow_mul_norm_le hT hr x
  have hnorm : ‖x‖ ^ (2 * (r - 1)) ≤ 1 :=
    Real.rpow_le_one (norm_nonneg x) hx (by linarith)
  have hpos : 0 ≤ RCLike.re ⟪x, (T ^ r) x⟫_ℂ :=
    (nonneg_iff_isPositive.mp (CFC.rpow_nonneg (a := T) (y := r))).re_inner_nonneg_right x
  calc (RCLike.re ⟪x, T x⟫_ℂ) ^ r
      ≤ RCLike.re ⟪x, (T ^ r) x⟫_ℂ * ‖x‖ ^ (2 * (r - 1)) := h1
    _ ≤ RCLike.re ⟪x, (T ^ r) x⟫_ℂ * 1 := mul_le_mul_of_nonneg_left hnorm hpos
    _ = RCLike.re ⟪x, (T ^ r) x⟫_ℂ := mul_one _

/-- **Lemma 2.2(b)** (concave Hölder–McCarthy inequality for $\|x\| \le 1$): if $T \ge 0$,
$\|x\| \le 1$, and $0 < r \le 1$, then $\mathrm{Re}\langle x, T^r x \rangle \le
(\mathrm{Re}\langle x, T x \rangle)^r$. -/
theorem lemma2_2_b {T : H →L[ℂ] H} (hT : 0 ≤ T) {x : H} (hx : ‖x‖ ≤ 1)
    {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1) :
    RCLike.re ⟪x, (T ^ r) x⟫_ℂ ≤ (RCLike.re ⟪x, T x⟫_ℂ) ^ r := by
  have h1 := ContinuousLinearMap.re_inner_le_rpow_mul_norm hT hr₀ hr₁ x
  have hnorm : ‖x‖ ^ (2 * (1 - r)) ≤ 1 :=
    Real.rpow_le_one (norm_nonneg x) hx (by linarith)
  have hpos : 0 ≤ (RCLike.re ⟪x, T x⟫_ℂ) ^ r :=
    Real.rpow_nonneg ((nonneg_iff_isPositive.mp hT).re_inner_nonneg_right x) r
  calc RCLike.re ⟪x, (T ^ r) x⟫_ℂ
      ≤ (RCLike.re ⟪x, T x⟫_ℂ) ^ r * ‖x‖ ^ (2 * (1 - r)) := h1
    _ ≤ (RCLike.re ⟪x, T x⟫_ℂ) ^ r * 1 := mul_le_mul_of_nonneg_left hnorm hpos
    _ = (RCLike.re ⟪x, T x⟫_ℂ) ^ r := mul_one _

/-- **Lemma 2.3** (Kato's generalized mixed Cauchy–Schwarz inequality): for any bounded operator
$T \in \mathcal{B}(\mathcal{H}_1, \mathcal{H}_2)$ and continuous functions $f, g$ on
$[0, \infty)$ satisfying $f(t) g(t) = t$ for all $t \ge 0$,
$|\langle y, T x \rangle|^2 \le \mathrm{Re}\langle x, f^2(|T|) x \rangle \,
\mathrm{Re}\langle y, g^2(|T^*|) y \rangle$. -/
theorem lemma2_3 (T : H₁ →L[ℂ] H₂) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici 0)) (hg : ContinuousOn g (Set.Ici 0))
    (hfg : ∀ t ≥ 0, f t * g t = t) (x : H₁) (y : H₂) :
    ‖⟪y, T x⟫_ℂ‖ ^ 2 ≤
      RCLike.re ⟪x, cfc (fun t ↦ f t ^ 2) T.modulus x⟫_ℂ *
        RCLike.re ⟪y, cfc (fun t ↦ g t ^ 2) T.adjoint.modulus y⟫_ℂ := by
  have h1 := ContinuousLinearMap.norm_inner_le_sqrt_re_inner_cfc_modulus T hf hg hfg x y
  have hf2_nonneg : 0 ≤ cfc (fun t ↦ f t ^ 2) T.modulus :=
    cfc_nonneg fun t _ ↦ sq_nonneg (f t)
  have hg2_nonneg : 0 ≤ cfc (fun t ↦ g t ^ 2) T.adjoint.modulus :=
    cfc_nonneg fun t _ ↦ sq_nonneg (g t)
  have ha : 0 ≤ RCLike.re ⟪x, cfc (fun t ↦ f t ^ 2) T.modulus x⟫_ℂ :=
    (nonneg_iff_isPositive.mp hf2_nonneg).re_inner_nonneg_right x
  have hb : 0 ≤ RCLike.re ⟪y, cfc (fun t ↦ g t ^ 2) T.adjoint.modulus y⟫_ℂ :=
    (nonneg_iff_isPositive.mp hg2_nonneg).re_inner_nonneg_right y
  have hsym1 : RCLike.re ⟪cfc (fun t ↦ f t ^ 2) T.modulus x, x⟫_ℂ =
      RCLike.re ⟪x, cfc (fun t ↦ f t ^ 2) T.modulus x⟫_ℂ := by
    rw [← inner_conj_symm, RCLike.conj_re]
  have hsym2 : RCLike.re ⟪cfc (fun t ↦ g t ^ 2) T.adjoint.modulus y, y⟫_ℂ =
      RCLike.re ⟪y, cfc (fun t ↦ g t ^ 2) T.adjoint.modulus y⟫_ℂ := by
    rw [← inner_conj_symm, RCLike.conj_re]
  rw [hsym1, hsym2] at h1
  rw [norm_inner_symm]
  calc ‖⟪T x, y⟫_ℂ‖ ^ 2
      ≤ (√(RCLike.re ⟪x, cfc (fun t ↦ f t ^ 2) T.modulus x⟫_ℂ *
          RCLike.re ⟪y, cfc (fun t ↦ g t ^ 2) T.adjoint.modulus y⟫_ℂ)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = RCLike.re ⟪x, cfc (fun t ↦ f t ^ 2) T.modulus x⟫_ℂ *
          RCLike.re ⟪y, cfc (fun t ↦ g t ^ 2) T.adjoint.modulus y⟫_ℂ :=
        Real.sq_sqrt (mul_nonneg ha hb)

/-- Nonnegativity of `cfc (fun t ↦ f t ^ s) P` for `0 ≤ P` and `f ≥ 0` on `[0, ∞)`. -/
theorem cfc_rpow_nonneg {P : H →L[ℂ] H} (hP : 0 ≤ P) {f : ℝ → ℝ}
    (hf_nonneg : ∀ t ≥ 0, 0 ≤ f t) (s : ℝ) :
    0 ≤ cfc (fun t ↦ f t ^ s) P := by
  refine cfc_nonneg fun t ht ↦ ?_
  have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hP ht
  exact Real.rpow_nonneg (hf_nonneg t ht0) s

/-- Power identity `(cfc (fun t ↦ f t ^ 2) P) ^ r = cfc (fun t ↦ f t ^ (2 * r)) P` for `0 ≤ P`,
nonnegative continuous `f` on `[0, ∞)`, and `0 ≤ r`. -/
theorem cfc_sq_rpow_eq_cfc_rpow {P : H →L[ℂ] H} (hP : 0 ≤ P) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici 0)) (hf_nonneg : ∀ t ≥ 0, 0 ≤ f t) {r : ℝ} (hr : 0 ≤ r) :
    (cfc (fun t ↦ f t ^ 2) P) ^ r = cfc (fun t ↦ f t ^ (2 * r)) P := by
  have hspecP : spectrum ℝ P ⊆ Set.Ici 0 := fun _ ht ↦ spectrum_nonneg_of_nonneg hP ht
  have hf2_nonneg : 0 ≤ cfc (fun t ↦ f t ^ 2) P := cfc_nonneg fun t _ ↦ sq_nonneg (f t)
  have hf2_cont : ContinuousOn (fun t ↦ f t ^ 2) (spectrum ℝ P) :=
    (hf.pow 2).mono hspecP
  rw [CFC.rpow_eq_cfc_real hf2_nonneg,
    ← cfc_comp (R := ℝ) (fun x : ℝ ↦ x ^ r) (fun t ↦ f t ^ 2) P
      (hg := (Real.continuous_rpow_const hr).continuousOn) (hf := hf2_cont)]
  refine cfc_congr fun t ht ↦ ?_
  have hft : 0 ≤ f t := hf_nonneg t (hspecP ht)
  change (f t ^ 2) ^ r = f t ^ (2 * r)
  rw [← Real.rpow_natCast (f t) 2, ← Real.rpow_mul hft]
  norm_num

/-- Power-function specialization: `cfc (fun t ↦ (t ^ p) ^ (2 * r)) P = P ^ (2 * r * p)` for
`0 ≤ P`. -/
theorem cfc_rpow_mul_eq_rpow {P : H →L[ℂ] H} (hP : 0 ≤ P) (p r : ℝ) :
    cfc (fun t : ℝ ↦ (t ^ p) ^ (2 * r)) P = P ^ (2 * r * p) := by
  rw [CFC.rpow_eq_cfc_real hP]
  refine cfc_congr fun t ht ↦ ?_
  have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hP ht
  rw [← Real.rpow_mul ht0]
  congr 1
  ring

end Lemma2_2_And_2_3

/-! ### 3. Theorem 2.4, Corollary 2.5, Remark 2.6, Corollary 2.7, and Corollary 2.8 -/

section Theorem2_4_To_Corollary2_8

variable {H H₁ H₂ Ω Ω₁ Ω₂ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H Ω ℂ]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [RKHS ℂ H₁ Ω₁ ℂ]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [RKHS ℂ H₂ Ω₂ ℂ]

/-- Elementary convexity bound `(a + b) ^ r ≤ 2 ^ (r - 1) * (a ^ r + b ^ r)` for `a, b ≥ 0` and
`r ≥ 1`. -/
private theorem add_rpow_le_two_rpow_sub_one_mul {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : 1 ≤ r) :
    (a + b) ^ r ≤ (2 : ℝ) ^ (r - 1) * (a ^ r + b ^ r) := by
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ r) := convexOn_rpow hr
  have hj := hconv.2 ha hb (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hmid : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b = (a + b) / 2 := by
    simp only [smul_eq_mul]; ring
  rw [hmid] at hj
  have hmul : (a + b) ^ r = (2 : ℝ) ^ r * ((a + b) / 2) ^ r := by
    rw [Real.div_rpow (add_nonneg ha hb) (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : (2 : ℝ) ^ r ≠ 0 := (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) r).ne'
    field_simp
  have h2r : (2 : ℝ) ^ r * (1 / 2 : ℝ) = (2 : ℝ) ^ (r - 1) := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), sub_eq_add_neg]
  calc (a + b) ^ r
      = (2 : ℝ) ^ r * ((a + b) / 2) ^ r := hmul
    _ ≤ (2 : ℝ) ^ r * ((1 / 2 : ℝ) * a ^ r + (1 / 2 : ℝ) * b ^ r) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        simpa [smul_eq_mul] using hj
    _ = ((2 : ℝ) ^ r * (1 / 2 : ℝ)) * (a ^ r + b ^ r) := by ring
    _ = (2 : ℝ) ^ (r - 1) * (a ^ r + b ^ r) := by rw [h2r]

/-- Real two-term Cauchy–Schwarz inequality:
`√a₁ * √b₁ + √a₂ * √b₂ ≤ √(a₁ + a₂) * √(b₁ + b₂)` for nonnegative reals. -/
private theorem sqrt_mul_sqrt_add_sqrt_mul_sqrt_le {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) :
    √a₁ * √b₁ + √a₂ * √b₂ ≤ √(a₁ + a₂) * √(b₁ + b₂) := by
  have hlhs : 0 ≤ √a₁ * √b₁ + √a₂ * √b₂ := by positivity
  have hrhs : 0 ≤ √(a₁ + a₂) * √(b₁ + b₂) := by positivity
  nlinarith [sq_nonneg (√a₁ * √b₂ - √a₂ * √b₁),
    Real.sq_sqrt ha₁, Real.sq_sqrt ha₂, Real.sq_sqrt hb₁, Real.sq_sqrt hb₂,
    Real.sq_sqrt (add_nonneg ha₁ ha₂), Real.sq_sqrt (add_nonneg hb₁ hb₂)]

/-- Pointwise off-diagonal Berezin symbol power bound (shared core of Theorem 2.4 and Theorem 2.9):
for every $p = (\lambda_1, \lambda_2) \in \Omega_1 \times \Omega_2$,
$|\widetilde{T}(p)|^r \le 2^{r-1}
\sqrt{\mathrm{Re}\langle k_2, (f^{2r}(|X|) + g^{2r}(|Y^*|)) k_2 \rangle}
\sqrt{\mathrm{Re}\langle k_1, (f^{2r}(|Y|) + g^{2r}(|X^*|)) k_1 \rangle}$. -/
private theorem norm_blockBerezinSymbol_offDiag_rpow_le
    (X : H₂ →L[ℂ] H₁) (Y : H₁ →L[ℂ] H₂) {r : ℝ} (hr : 1 ≤ r)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0)) (hg : ContinuousOn g (Set.Ici 0))
    (hf_nonneg : ∀ t ≥ 0, 0 ≤ f t) (hg_nonneg : ∀ t ≥ 0, 0 ≤ g t)
    (hfg : ∀ t ≥ 0, f t * g t = t) (p : Ω₁ × Ω₂) :
    ‖blockBerezinSymbol (Ω₁ := Ω₁) (Ω₂ := Ω₂) (blockOp 0 X Y 0) p‖ ^ r ≤
      (2 : ℝ) ^ (r - 1) *
        √(RCLike.re ⟪(prodNormalizedKernel H₁ H₂ p).snd,
            (cfc (fun t ↦ f t ^ (2 * r)) X.modulus +
              cfc (fun t ↦ g t ^ (2 * r)) Y.adjoint.modulus)
              (prodNormalizedKernel H₁ H₂ p).snd⟫_ℂ) *
        √(RCLike.re ⟪(prodNormalizedKernel H₁ H₂ p).fst,
            (cfc (fun t ↦ f t ^ (2 * r)) Y.modulus +
              cfc (fun t ↦ g t ^ (2 * r)) X.adjoint.modulus)
              (prodNormalizedKernel H₁ H₂ p).fst⟫_ℂ) := by
  have hr0 : 0 ≤ r := by linarith
  have hr2 : 0 ≤ r / 2 := by linarith
  set k₁ := (prodNormalizedKernel H₁ H₂ p).fst
  set k₂ := (prodNormalizedKernel H₁ H₂ p).snd
  have hk₁ : ‖k₁‖ ≤ 1 := norm_fst_prodNormalizedKernel_le_one (H₁ := H₁) (H₂ := H₂) p
  have hk₂ : ‖k₂‖ ≤ 1 := norm_snd_prodNormalizedKernel_le_one (H₁ := H₁) (H₂ := H₂) p
  rw [blockBerezinSymbol_blockOp]
  simp only [zero_apply, inner_zero_right, zero_add, add_zero]
  set A₁ := cfc (fun t ↦ f t ^ 2) X.modulus
  set B₁ := cfc (fun t ↦ g t ^ 2) X.adjoint.modulus
  set A₂ := cfc (fun t ↦ f t ^ 2) Y.modulus
  set B₂ := cfc (fun t ↦ g t ^ 2) Y.adjoint.modulus
  have hA₁ : 0 ≤ A₁ := cfc_nonneg fun t _ ↦ sq_nonneg (f t)
  have hB₁ : 0 ≤ B₁ := cfc_nonneg fun t _ ↦ sq_nonneg (g t)
  have hA₂ : 0 ≤ A₂ := cfc_nonneg fun t _ ↦ sq_nonneg (f t)
  have hB₂ : 0 ≤ B₂ := cfc_nonneg fun t _ ↦ sq_nonneg (g t)
  have ha₁ : 0 ≤ RCLike.re ⟪k₂, A₁ k₂⟫_ℂ :=
    (nonneg_iff_isPositive.mp hA₁).re_inner_nonneg_right k₂
  have hb₁ : 0 ≤ RCLike.re ⟪k₁, B₁ k₁⟫_ℂ :=
    (nonneg_iff_isPositive.mp hB₁).re_inner_nonneg_right k₁
  have ha₂ : 0 ≤ RCLike.re ⟪k₁, A₂ k₁⟫_ℂ :=
    (nonneg_iff_isPositive.mp hA₂).re_inner_nonneg_right k₁
  have hb₂ : 0 ≤ RCLike.re ⟪k₂, B₂ k₂⟫_ℂ :=
    (nonneg_iff_isPositive.mp hB₂).re_inner_nonneg_right k₂
  have hkatoX : ‖⟪k₁, X k₂⟫_ℂ‖ ^ r ≤
      √(RCLike.re ⟪k₂, cfc (fun t ↦ f t ^ (2 * r)) X.modulus k₂⟫_ℂ) *
      √(RCLike.re ⟪k₁, cfc (fun t ↦ g t ^ (2 * r)) X.adjoint.modulus k₁⟫_ℂ) := by
    have hk := lemma2_3 X hf hg hfg k₂ k₁
    have hrpow : ‖⟪k₁, X k₂⟫_ℂ‖ ^ r ≤
        (RCLike.re ⟪k₂, A₁ k₂⟫_ℂ) ^ (r / 2) * (RCLike.re ⟪k₁, B₁ k₁⟫_ℂ) ^ (r / 2) := by
      have hsq : ‖⟪k₁, X k₂⟫_ℂ‖ ^ r = (‖⟪k₁, X k₂⟫_ℂ‖ ^ 2) ^ (r / 2) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]
        congr 1; ring
      rw [hsq, ← Real.mul_rpow ha₁ hb₁]
      exact Real.rpow_le_rpow (sq_nonneg _) hk hr2
    have hhm1 : (RCLike.re ⟪k₂, A₁ k₂⟫_ℂ) ^ (r / 2) ≤
        √(RCLike.re ⟪k₂, cfc (fun t ↦ f t ^ (2 * r)) X.modulus k₂⟫_ℂ) := by
      rw [Real.sqrt_eq_rpow,
        show r / 2 = r * (1 / 2) by ring, Real.rpow_mul ha₁]
      refine Real.rpow_le_rpow (Real.rpow_nonneg ha₁ r) ?_ (by norm_num)
      have h := lemma2_2_a hA₁ hk₂ hr
      rwa [cfc_sq_rpow_eq_cfc_rpow X.modulus_nonneg hf hf_nonneg hr0] at h
    have hhm2 : (RCLike.re ⟪k₁, B₁ k₁⟫_ℂ) ^ (r / 2) ≤
        √(RCLike.re ⟪k₁, cfc (fun t ↦ g t ^ (2 * r)) X.adjoint.modulus k₁⟫_ℂ) := by
      rw [Real.sqrt_eq_rpow,
        show r / 2 = r * (1 / 2) by ring, Real.rpow_mul hb₁]
      refine Real.rpow_le_rpow (Real.rpow_nonneg hb₁ r) ?_ (by norm_num)
      have h := lemma2_2_a hB₁ hk₁ hr
      rwa [cfc_sq_rpow_eq_cfc_rpow X.adjoint.modulus_nonneg hg hg_nonneg hr0] at h
    exact hrpow.trans (mul_le_mul hhm1 hhm2 (Real.rpow_nonneg hb₁ _) (Real.sqrt_nonneg _))
  have hkatoY : ‖⟪k₂, Y k₁⟫_ℂ‖ ^ r ≤
      √(RCLike.re ⟪k₂, cfc (fun t ↦ g t ^ (2 * r)) Y.adjoint.modulus k₂⟫_ℂ) *
      √(RCLike.re ⟪k₁, cfc (fun t ↦ f t ^ (2 * r)) Y.modulus k₁⟫_ℂ) := by
    have hk := lemma2_3 Y hf hg hfg k₁ k₂
    have hrpow : ‖⟪k₂, Y k₁⟫_ℂ‖ ^ r ≤
        (RCLike.re ⟪k₁, A₂ k₁⟫_ℂ) ^ (r / 2) * (RCLike.re ⟪k₂, B₂ k₂⟫_ℂ) ^ (r / 2) := by
      have hsq : ‖⟪k₂, Y k₁⟫_ℂ‖ ^ r = (‖⟪k₂, Y k₁⟫_ℂ‖ ^ 2) ^ (r / 2) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]
        congr 1; ring
      rw [hsq, ← Real.mul_rpow ha₂ hb₂]
      exact Real.rpow_le_rpow (sq_nonneg _) hk hr2
    have hhm1 : (RCLike.re ⟪k₁, A₂ k₁⟫_ℂ) ^ (r / 2) ≤
        √(RCLike.re ⟪k₁, cfc (fun t ↦ f t ^ (2 * r)) Y.modulus k₁⟫_ℂ) := by
      rw [Real.sqrt_eq_rpow,
        show r / 2 = r * (1 / 2) by ring, Real.rpow_mul ha₂]
      refine Real.rpow_le_rpow (Real.rpow_nonneg ha₂ r) ?_ (by norm_num)
      have h := lemma2_2_a hA₂ hk₁ hr
      rwa [cfc_sq_rpow_eq_cfc_rpow Y.modulus_nonneg hf hf_nonneg hr0] at h
    have hhm2 : (RCLike.re ⟪k₂, B₂ k₂⟫_ℂ) ^ (r / 2) ≤
        √(RCLike.re ⟪k₂, cfc (fun t ↦ g t ^ (2 * r)) Y.adjoint.modulus k₂⟫_ℂ) := by
      rw [Real.sqrt_eq_rpow,
        show r / 2 = r * (1 / 2) by ring, Real.rpow_mul hb₂]
      refine Real.rpow_le_rpow (Real.rpow_nonneg hb₂ r) ?_ (by norm_num)
      have h := lemma2_2_a hB₂ hk₂ hr
      rwa [cfc_sq_rpow_eq_cfc_rpow Y.adjoint.modulus_nonneg hg hg_nonneg hr0] at h
    rw [mul_comm]
    exact hrpow.trans (mul_le_mul hhm1 hhm2 (Real.rpow_nonneg hb₂ _) (Real.sqrt_nonneg _))
  have hx_nonneg : 0 ≤ RCLike.re ⟪k₂, cfc (fun t ↦ f t ^ (2 * r)) X.modulus k₂⟫_ℂ :=
    (nonneg_iff_isPositive.mp
      (cfc_rpow_nonneg X.modulus_nonneg hf_nonneg (2 * r))).re_inner_nonneg_right k₂
  have hy_adj_nonneg : 0 ≤ RCLike.re ⟪k₂, cfc (fun t ↦ g t ^ (2 * r)) Y.adjoint.modulus k₂⟫_ℂ :=
    (nonneg_iff_isPositive.mp
      (cfc_rpow_nonneg Y.adjoint.modulus_nonneg hg_nonneg (2 * r))).re_inner_nonneg_right k₂
  have hx_adj_nonneg : 0 ≤ RCLike.re ⟪k₁, cfc (fun t ↦ g t ^ (2 * r)) X.adjoint.modulus k₁⟫_ℂ :=
    (nonneg_iff_isPositive.mp
      (cfc_rpow_nonneg X.adjoint.modulus_nonneg hg_nonneg (2 * r))).re_inner_nonneg_right k₁
  have hy_nonneg : 0 ≤ RCLike.re ⟪k₁, cfc (fun t ↦ f t ^ (2 * r)) Y.modulus k₁⟫_ℂ :=
    (nonneg_iff_isPositive.mp
      (cfc_rpow_nonneg Y.modulus_nonneg hf_nonneg (2 * r))).re_inner_nonneg_right k₁
  have hcs := sqrt_mul_sqrt_add_sqrt_mul_sqrt_le
    hx_nonneg hy_adj_nonneg hx_adj_nonneg hy_nonneg
  have hadd1 : RCLike.re ⟪k₂, cfc (fun t ↦ f t ^ (2 * r)) X.modulus k₂⟫_ℂ +
      RCLike.re ⟪k₂, cfc (fun t ↦ g t ^ (2 * r)) Y.adjoint.modulus k₂⟫_ℂ =
      RCLike.re ⟪k₂, (cfc (fun t ↦ f t ^ (2 * r)) X.modulus +
        cfc (fun t ↦ g t ^ (2 * r)) Y.adjoint.modulus) k₂⟫_ℂ := by
    simp only [add_apply, inner_add_right, map_add]
  have hadd2 : RCLike.re ⟪k₁, cfc (fun t ↦ g t ^ (2 * r)) X.adjoint.modulus k₁⟫_ℂ +
      RCLike.re ⟪k₁, cfc (fun t ↦ f t ^ (2 * r)) Y.modulus k₁⟫_ℂ =
      RCLike.re ⟪k₁, (cfc (fun t ↦ f t ^ (2 * r)) Y.modulus +
        cfc (fun t ↦ g t ^ (2 * r)) X.adjoint.modulus) k₁⟫_ℂ := by
    simp only [add_apply, inner_add_right, map_add]
    ring
  rw [hadd1, hadd2] at hcs
  calc ‖⟪k₁, X k₂⟫_ℂ + ⟪k₂, Y k₁⟫_ℂ‖ ^ r
      ≤ (‖⟪k₁, X k₂⟫_ℂ‖ + ‖⟪k₂, Y k₁⟫_ℂ‖) ^ r :=
        Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hr0
    _ ≤ (2 : ℝ) ^ (r - 1) * (‖⟪k₁, X k₂⟫_ℂ‖ ^ r + ‖⟪k₂, Y k₁⟫_ℂ‖ ^ r) :=
        add_rpow_le_two_rpow_sub_one_mul (norm_nonneg _) (norm_nonneg _) hr
    _ ≤ (2 : ℝ) ^ (r - 1) *
          (√(RCLike.re ⟪k₂, cfc (fun t ↦ f t ^ (2 * r)) X.modulus k₂⟫_ℂ) *
            √(RCLike.re ⟪k₁, cfc (fun t ↦ g t ^ (2 * r)) X.adjoint.modulus k₁⟫_ℂ) +
          √(RCLike.re ⟪k₂, cfc (fun t ↦ g t ^ (2 * r)) Y.adjoint.modulus k₂⟫_ℂ) *
            √(RCLike.re ⟪k₁, cfc (fun t ↦ f t ^ (2 * r)) Y.modulus k₁⟫_ℂ)) :=
        mul_le_mul_of_nonneg_left (add_le_add hkatoX hkatoY) (by positivity)
    _ ≤ (2 : ℝ) ^ (r - 1) *
          (√(RCLike.re ⟪k₂, (cfc (fun t ↦ f t ^ (2 * r)) X.modulus +
              cfc (fun t ↦ g t ^ (2 * r)) Y.adjoint.modulus) k₂⟫_ℂ) *
          √(RCLike.re ⟪k₁, (cfc (fun t ↦ f t ^ (2 * r)) Y.modulus +
              cfc (fun t ↦ g t ^ (2 * r)) X.adjoint.modulus) k₁⟫_ℂ)) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = (2 : ℝ) ^ (r - 1) *
          √(RCLike.re ⟪k₂, (cfc (fun t ↦ f t ^ (2 * r)) X.modulus +
              cfc (fun t ↦ g t ^ (2 * r)) Y.adjoint.modulus) k₂⟫_ℂ) *
          √(RCLike.re ⟪k₁, (cfc (fun t ↦ f t ^ (2 * r)) Y.modulus +
              cfc (fun t ↦ g t ^ (2 * r)) X.adjoint.modulus) k₁⟫_ℂ) := by ring

/-- Pointwise off-diagonal Berezin symbol power bound with $f$ and $g$ swapped on $Y$. -/
private theorem norm_blockBerezinSymbol_offDiag_rpow_le_swap
    (X : H₂ →L[ℂ] H₁) (Y : H₁ →L[ℂ] H₂) {r : ℝ} (hr : 1 ≤ r)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0)) (hg : ContinuousOn g (Set.Ici 0))
    (hf_nonneg : ∀ t ≥ 0, 0 ≤ f t) (hg_nonneg : ∀ t ≥ 0, 0 ≤ g t)
    (hfg : ∀ t ≥ 0, f t * g t = t) (p : Ω₁ × Ω₂) :
    ‖blockBerezinSymbol (Ω₁ := Ω₁) (Ω₂ := Ω₂) (blockOp 0 X Y 0) p‖ ^ r ≤
      (2 : ℝ) ^ (r - 1) *
        √(RCLike.re ⟪(prodNormalizedKernel H₁ H₂ p).snd,
            (cfc (fun t ↦ f t ^ (2 * r)) X.modulus +
              cfc (fun t ↦ f t ^ (2 * r)) Y.adjoint.modulus)
              (prodNormalizedKernel H₁ H₂ p).snd⟫_ℂ) *
        √(RCLike.re ⟪(prodNormalizedKernel H₁ H₂ p).fst,
            (cfc (fun t ↦ g t ^ (2 * r)) Y.modulus +
              cfc (fun t ↦ g t ^ (2 * r)) X.adjoint.modulus)
              (prodNormalizedKernel H₁ H₂ p).fst⟫_ℂ) := by
  have hr0 : 0 ≤ r := by linarith
  have hr2 : 0 ≤ r / 2 := by linarith
  have hgf : ∀ t ≥ 0, g t * f t = t := fun t ht ↦ by rw [mul_comm]; exact hfg t ht
  set k₁ := (prodNormalizedKernel H₁ H₂ p).fst
  set k₂ := (prodNormalizedKernel H₁ H₂ p).snd
  have hk₁ : ‖k₁‖ ≤ 1 := norm_fst_prodNormalizedKernel_le_one (H₁ := H₁) (H₂ := H₂) p
  have hk₂ : ‖k₂‖ ≤ 1 := norm_snd_prodNormalizedKernel_le_one (H₁ := H₁) (H₂ := H₂) p
  rw [blockBerezinSymbol_blockOp]
  simp only [zero_apply, inner_zero_right, zero_add, add_zero]
  set A₁ := cfc (fun t ↦ f t ^ 2) X.modulus
  set B₁ := cfc (fun t ↦ g t ^ 2) X.adjoint.modulus
  set A₂ := cfc (fun t ↦ g t ^ 2) Y.modulus
  set B₂ := cfc (fun t ↦ f t ^ 2) Y.adjoint.modulus
  have hA₁ : 0 ≤ A₁ := cfc_nonneg fun t _ ↦ sq_nonneg (f t)
  have hB₁ : 0 ≤ B₁ := cfc_nonneg fun t _ ↦ sq_nonneg (g t)
  have hA₂ : 0 ≤ A₂ := cfc_nonneg fun t _ ↦ sq_nonneg (g t)
  have hB₂ : 0 ≤ B₂ := cfc_nonneg fun t _ ↦ sq_nonneg (f t)
  have ha₁ : 0 ≤ RCLike.re ⟪k₂, A₁ k₂⟫_ℂ :=
    (nonneg_iff_isPositive.mp hA₁).re_inner_nonneg_right k₂
  have hb₁ : 0 ≤ RCLike.re ⟪k₁, B₁ k₁⟫_ℂ :=
    (nonneg_iff_isPositive.mp hB₁).re_inner_nonneg_right k₁
  have ha₂ : 0 ≤ RCLike.re ⟪k₁, A₂ k₁⟫_ℂ :=
    (nonneg_iff_isPositive.mp hA₂).re_inner_nonneg_right k₁
  have hb₂ : 0 ≤ RCLike.re ⟪k₂, B₂ k₂⟫_ℂ :=
    (nonneg_iff_isPositive.mp hB₂).re_inner_nonneg_right k₂
  have hkatoX : ‖⟪k₁, X k₂⟫_ℂ‖ ^ r ≤
      √(RCLike.re ⟪k₂, cfc (fun t ↦ f t ^ (2 * r)) X.modulus k₂⟫_ℂ) *
      √(RCLike.re ⟪k₁, cfc (fun t ↦ g t ^ (2 * r)) X.adjoint.modulus k₁⟫_ℂ) := by
    have hk := lemma2_3 X hf hg hfg k₂ k₁
    have hrpow : ‖⟪k₁, X k₂⟫_ℂ‖ ^ r ≤
        (RCLike.re ⟪k₂, A₁ k₂⟫_ℂ) ^ (r / 2) * (RCLike.re ⟪k₁, B₁ k₁⟫_ℂ) ^ (r / 2) := by
      have hsq : ‖⟪k₁, X k₂⟫_ℂ‖ ^ r = (‖⟪k₁, X k₂⟫_ℂ‖ ^ 2) ^ (r / 2) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]
        congr 1; ring
      rw [hsq, ← Real.mul_rpow ha₁ hb₁]
      exact Real.rpow_le_rpow (sq_nonneg _) hk hr2
    have hhm1 : (RCLike.re ⟪k₂, A₁ k₂⟫_ℂ) ^ (r / 2) ≤
        √(RCLike.re ⟪k₂, cfc (fun t ↦ f t ^ (2 * r)) X.modulus k₂⟫_ℂ) := by
      rw [Real.sqrt_eq_rpow,
        show r / 2 = r * (1 / 2) by ring, Real.rpow_mul ha₁]
      refine Real.rpow_le_rpow (Real.rpow_nonneg ha₁ r) ?_ (by norm_num)
      have h := lemma2_2_a hA₁ hk₂ hr
      rwa [cfc_sq_rpow_eq_cfc_rpow X.modulus_nonneg hf hf_nonneg hr0] at h
    have hhm2 : (RCLike.re ⟪k₁, B₁ k₁⟫_ℂ) ^ (r / 2) ≤
        √(RCLike.re ⟪k₁, cfc (fun t ↦ g t ^ (2 * r)) X.adjoint.modulus k₁⟫_ℂ) := by
      rw [Real.sqrt_eq_rpow,
        show r / 2 = r * (1 / 2) by ring, Real.rpow_mul hb₁]
      refine Real.rpow_le_rpow (Real.rpow_nonneg hb₁ r) ?_ (by norm_num)
      have h := lemma2_2_a hB₁ hk₁ hr
      rwa [cfc_sq_rpow_eq_cfc_rpow X.adjoint.modulus_nonneg hg hg_nonneg hr0] at h
    exact hrpow.trans (mul_le_mul hhm1 hhm2 (Real.rpow_nonneg hb₁ _) (Real.sqrt_nonneg _))
  have hkatoY : ‖⟪k₂, Y k₁⟫_ℂ‖ ^ r ≤
      √(RCLike.re ⟪k₂, cfc (fun t ↦ f t ^ (2 * r)) Y.adjoint.modulus k₂⟫_ℂ) *
      √(RCLike.re ⟪k₁, cfc (fun t ↦ g t ^ (2 * r)) Y.modulus k₁⟫_ℂ) := by
    have hk := lemma2_3 Y hg hf hgf k₁ k₂
    have hrpow : ‖⟪k₂, Y k₁⟫_ℂ‖ ^ r ≤
        (RCLike.re ⟪k₁, A₂ k₁⟫_ℂ) ^ (r / 2) * (RCLike.re ⟪k₂, B₂ k₂⟫_ℂ) ^ (r / 2) := by
      have hsq : ‖⟪k₂, Y k₁⟫_ℂ‖ ^ r = (‖⟪k₂, Y k₁⟫_ℂ‖ ^ 2) ^ (r / 2) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]
        congr 1; ring
      rw [hsq, ← Real.mul_rpow ha₂ hb₂]
      exact Real.rpow_le_rpow (sq_nonneg _) hk hr2
    have hhm1 : (RCLike.re ⟪k₁, A₂ k₁⟫_ℂ) ^ (r / 2) ≤
        √(RCLike.re ⟪k₁, cfc (fun t ↦ g t ^ (2 * r)) Y.modulus k₁⟫_ℂ) := by
      rw [Real.sqrt_eq_rpow,
        show r / 2 = r * (1 / 2) by ring, Real.rpow_mul ha₂]
      refine Real.rpow_le_rpow (Real.rpow_nonneg ha₂ r) ?_ (by norm_num)
      have h := lemma2_2_a hA₂ hk₁ hr
      rwa [cfc_sq_rpow_eq_cfc_rpow Y.modulus_nonneg hg hg_nonneg hr0] at h
    have hhm2 : (RCLike.re ⟪k₂, B₂ k₂⟫_ℂ) ^ (r / 2) ≤
        √(RCLike.re ⟪k₂, cfc (fun t ↦ f t ^ (2 * r)) Y.adjoint.modulus k₂⟫_ℂ) := by
      rw [Real.sqrt_eq_rpow,
        show r / 2 = r * (1 / 2) by ring, Real.rpow_mul hb₂]
      refine Real.rpow_le_rpow (Real.rpow_nonneg hb₂ r) ?_ (by norm_num)
      have h := lemma2_2_a hB₂ hk₂ hr
      rwa [cfc_sq_rpow_eq_cfc_rpow Y.adjoint.modulus_nonneg hf hf_nonneg hr0] at h
    rw [mul_comm]
    exact hrpow.trans (mul_le_mul hhm1 hhm2 (Real.rpow_nonneg hb₂ _) (Real.sqrt_nonneg _))
  have hx_nonneg : 0 ≤ RCLike.re ⟪k₂, cfc (fun t ↦ f t ^ (2 * r)) X.modulus k₂⟫_ℂ :=
    (nonneg_iff_isPositive.mp
      (cfc_rpow_nonneg X.modulus_nonneg hf_nonneg (2 * r))).re_inner_nonneg_right k₂
  have hy_adj_nonneg : 0 ≤ RCLike.re ⟪k₂, cfc (fun t ↦ f t ^ (2 * r)) Y.adjoint.modulus k₂⟫_ℂ :=
    (nonneg_iff_isPositive.mp
      (cfc_rpow_nonneg Y.adjoint.modulus_nonneg hf_nonneg (2 * r))).re_inner_nonneg_right k₂
  have hx_adj_nonneg : 0 ≤ RCLike.re ⟪k₁, cfc (fun t ↦ g t ^ (2 * r)) X.adjoint.modulus k₁⟫_ℂ :=
    (nonneg_iff_isPositive.mp
      (cfc_rpow_nonneg X.adjoint.modulus_nonneg hg_nonneg (2 * r))).re_inner_nonneg_right k₁
  have hy_nonneg : 0 ≤ RCLike.re ⟪k₁, cfc (fun t ↦ g t ^ (2 * r)) Y.modulus k₁⟫_ℂ :=
    (nonneg_iff_isPositive.mp
      (cfc_rpow_nonneg Y.modulus_nonneg hg_nonneg (2 * r))).re_inner_nonneg_right k₁
  have hcs := sqrt_mul_sqrt_add_sqrt_mul_sqrt_le
    hx_nonneg hy_adj_nonneg hx_adj_nonneg hy_nonneg
  have hadd1 : RCLike.re ⟪k₂, cfc (fun t ↦ f t ^ (2 * r)) X.modulus k₂⟫_ℂ +
      RCLike.re ⟪k₂, cfc (fun t ↦ f t ^ (2 * r)) Y.adjoint.modulus k₂⟫_ℂ =
      RCLike.re ⟪k₂, (cfc (fun t ↦ f t ^ (2 * r)) X.modulus +
        cfc (fun t ↦ f t ^ (2 * r)) Y.adjoint.modulus) k₂⟫_ℂ := by
    simp only [add_apply, inner_add_right, map_add]
  have hadd2 : RCLike.re ⟪k₁, cfc (fun t ↦ g t ^ (2 * r)) X.adjoint.modulus k₁⟫_ℂ +
      RCLike.re ⟪k₁, cfc (fun t ↦ g t ^ (2 * r)) Y.modulus k₁⟫_ℂ =
      RCLike.re ⟪k₁, (cfc (fun t ↦ g t ^ (2 * r)) Y.modulus +
        cfc (fun t ↦ g t ^ (2 * r)) X.adjoint.modulus) k₁⟫_ℂ := by
    simp only [add_apply, inner_add_right, map_add]
    ring
  rw [hadd1, hadd2] at hcs
  calc ‖⟪k₁, X k₂⟫_ℂ + ⟪k₂, Y k₁⟫_ℂ‖ ^ r
      ≤ (‖⟪k₁, X k₂⟫_ℂ‖ + ‖⟪k₂, Y k₁⟫_ℂ‖) ^ r :=
        Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hr0
    _ ≤ (2 : ℝ) ^ (r - 1) * (‖⟪k₁, X k₂⟫_ℂ‖ ^ r + ‖⟪k₂, Y k₁⟫_ℂ‖ ^ r) :=
        add_rpow_le_two_rpow_sub_one_mul (norm_nonneg _) (norm_nonneg _) hr
    _ ≤ (2 : ℝ) ^ (r - 1) *
          (√(RCLike.re ⟪k₂, cfc (fun t ↦ f t ^ (2 * r)) X.modulus k₂⟫_ℂ) *
            √(RCLike.re ⟪k₁, cfc (fun t ↦ g t ^ (2 * r)) X.adjoint.modulus k₁⟫_ℂ) +
          √(RCLike.re ⟪k₂, cfc (fun t ↦ f t ^ (2 * r)) Y.adjoint.modulus k₂⟫_ℂ) *
            √(RCLike.re ⟪k₁, cfc (fun t ↦ g t ^ (2 * r)) Y.modulus k₁⟫_ℂ)) :=
        mul_le_mul_of_nonneg_left (add_le_add hkatoX hkatoY) (by positivity)
    _ ≤ (2 : ℝ) ^ (r - 1) *
          (√(RCLike.re ⟪k₂, (cfc (fun t ↦ f t ^ (2 * r)) X.modulus +
              cfc (fun t ↦ f t ^ (2 * r)) Y.adjoint.modulus) k₂⟫_ℂ) *
          √(RCLike.re ⟪k₁, (cfc (fun t ↦ g t ^ (2 * r)) Y.modulus +
              cfc (fun t ↦ g t ^ (2 * r)) X.adjoint.modulus) k₁⟫_ℂ)) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = (2 : ℝ) ^ (r - 1) *
          √(RCLike.re ⟪k₂, (cfc (fun t ↦ f t ^ (2 * r)) X.modulus +
              cfc (fun t ↦ f t ^ (2 * r)) Y.adjoint.modulus) k₂⟫_ℂ) *
          √(RCLike.re ⟪k₁, (cfc (fun t ↦ g t ^ (2 * r)) Y.modulus +
              cfc (fun t ↦ g t ^ (2 * r)) X.adjoint.modulus) k₁⟫_ℂ) := by ring

/-- Passing from a pointwise bound `∀ p, ‖blockBerezinSymbol T p‖ ^ r ≤ C` (`0 ≤ C`, `0 < r`)
to `blockBerezinNumber T ^ r ≤ C`. -/
private theorem blockBerezinNumber_rpow_le_of_forall
    {T : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂)} {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (h : ∀ p : Ω₁ × Ω₂,
      ‖blockBerezinSymbol (Ω₁ := Ω₁) (Ω₂ := Ω₂) T p‖ ^ r ≤ C) :
    (blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) T) ^ r ≤ C := by
  have h1 : blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) T ≤ C ^ (1 / r) := by
    refine (blockBerezinNumber_le_iff (Real.rpow_nonneg hC (1 / r))).mpr fun p ↦ ?_
    calc ‖blockBerezinSymbol (Ω₁ := Ω₁) (Ω₂ := Ω₂) T p‖
        = (‖blockBerezinSymbol (Ω₁ := Ω₁) (Ω₂ := Ω₂) T p‖ ^ r) ^ (1 / r) := by
          rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hr.ne', Real.rpow_one]
      _ ≤ C ^ (1 / r) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) r) (h p) (by positivity)
  calc (blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) T) ^ r
      ≤ (C ^ (1 / r)) ^ r :=
        Real.rpow_le_rpow (blockBerezinNumber_nonneg T) h1 hr.le
    _ = C := by
        rw [← Real.rpow_mul hC, one_div_mul_cancel hr.ne', Real.rpow_one]

/-- Helper bounding `√(Re ⟨k₂, A k₂⟩) * √(Re ⟨k₁, B k₁⟩) ≤ (1 / 2) * ber(A)^(1/2) * ber(B)^(1/2)`
by factoring out the component norms `‖k₁‖ * ‖k₂‖ ≤ 1 / 2`. -/
private theorem sqrt_re_inner_snd_mul_fst_le_half_berezinNumber
    (A : H₂ →L[ℂ] H₂) (B : H₁ →L[ℂ] H₁) (p : Ω₁ × Ω₂) :
    √(RCLike.re ⟪(prodNormalizedKernel H₁ H₂ p).snd, A (prodNormalizedKernel H₁ H₂ p).snd⟫_ℂ) *
      √(RCLike.re ⟪(prodNormalizedKernel H₁ H₂ p).fst, B (prodNormalizedKernel H₁ H₂ p).fst⟫_ℂ) ≤
      (1 / 2 : ℝ) * (berezinNumber A) ^ (1 / 2 : ℝ) * (berezinNumber B) ^ (1 / 2 : ℝ) := by
  set k₁ := (prodNormalizedKernel H₁ H₂ p).fst
  set k₂ := (prodNormalizedKernel H₁ H₂ p).snd
  have hA : √(RCLike.re ⟪k₂, A k₂⟫_ℂ) ≤ ‖k₂‖ * (berezinNumber A) ^ (1 / 2 : ℝ) := by
    calc √(RCLike.re ⟪k₂, A k₂⟫_ℂ)
        ≤ √(‖k₂‖ ^ 2 * berezinNumber A) :=
          Real.sqrt_le_sqrt (re_inner_snd_prodNormalizedKernel_le_mul_berezinNumber A p)
      _ = √(‖k₂‖ ^ 2) * √(berezinNumber A) := Real.sqrt_mul (sq_nonneg _) _
      _ = ‖k₂‖ * (berezinNumber A) ^ (1 / 2 : ℝ) := by
          rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_eq_rpow]
  have hB : √(RCLike.re ⟪k₁, B k₁⟫_ℂ) ≤ ‖k₁‖ * (berezinNumber B) ^ (1 / 2 : ℝ) := by
    calc √(RCLike.re ⟪k₁, B k₁⟫_ℂ)
        ≤ √(‖k₁‖ ^ 2 * berezinNumber B) :=
          Real.sqrt_le_sqrt (re_inner_fst_prodNormalizedKernel_le_mul_berezinNumber B p)
      _ = √(‖k₁‖ ^ 2) * √(berezinNumber B) := Real.sqrt_mul (sq_nonneg _) _
      _ = ‖k₁‖ * (berezinNumber B) ^ (1 / 2 : ℝ) := by
          rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_eq_rpow]
  have hprod : ‖k₁‖ * ‖k₂‖ ≤ 1 / 2 :=
    norm_fst_mul_norm_snd_prodNormalizedKernel_le_half (H₁ := H₁) (H₂ := H₂) p
  calc √(RCLike.re ⟪k₂, A k₂⟫_ℂ) * √(RCLike.re ⟪k₁, B k₁⟫_ℂ)
      ≤ (‖k₂‖ * (berezinNumber A) ^ (1 / 2 : ℝ)) *
          (‖k₁‖ * (berezinNumber B) ^ (1 / 2 : ℝ)) :=
        mul_le_mul hA hB (Real.sqrt_nonneg _)
          (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (berezinNumber_nonneg A) _))
    _ = (‖k₁‖ * ‖k₂‖) * ((berezinNumber A) ^ (1 / 2 : ℝ) * (berezinNumber B) ^ (1 / 2 : ℝ)) := by
        ring
    _ ≤ (1 / 2 : ℝ) * ((berezinNumber A) ^ (1 / 2 : ℝ) * (berezinNumber B) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hprod
          (mul_nonneg (Real.rpow_nonneg (berezinNumber_nonneg A) _)
            (Real.rpow_nonneg (berezinNumber_nonneg B) _))
    _ = (1 / 2 : ℝ) * (berezinNumber A) ^ (1 / 2 : ℝ) * (berezinNumber B) ^ (1 / 2 : ℝ) := by
        ring

/-- **Sharp Theorem 2.4 (first inequality)** with constant $2^{r-2}$:
$\mathbf{ber}(T)^r \le 2^{r-2} \mathbf{ber}(f^{2r}(|X|) + g^{2r}(|Y^*|))^{1/2}
\mathbf{ber}(f^{2r}(|Y|) + g^{2r}(|X^*|))^{1/2}$. -/
theorem theorem2_4_first_sharp (X : H₂ →L[ℂ] H₁) (Y : H₁ →L[ℂ] H₂) {r : ℝ} (hr : 1 ≤ r)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0)) (hg : ContinuousOn g (Set.Ici 0))
    (hf_nonneg : ∀ t ≥ 0, 0 ≤ f t) (hg_nonneg : ∀ t ≥ 0, 0 ≤ g t)
    (hfg : ∀ t ≥ 0, f t * g t = t) :
    (blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) (blockOp 0 X Y 0)) ^ r ≤
      (2 : ℝ) ^ (r - 2) *
        (berezinNumber (cfc (fun t ↦ f t ^ (2 * r)) X.modulus +
          cfc (fun t ↦ g t ^ (2 * r)) Y.adjoint.modulus)) ^ (1 / 2 : ℝ) *
        (berezinNumber (cfc (fun t ↦ f t ^ (2 * r)) Y.modulus +
          cfc (fun t ↦ g t ^ (2 * r)) X.adjoint.modulus)) ^ (1 / 2 : ℝ) := by
  set A := cfc (fun t ↦ f t ^ (2 * r)) X.modulus + cfc (fun t ↦ g t ^ (2 * r)) Y.adjoint.modulus
  set B := cfc (fun t ↦ f t ^ (2 * r)) Y.modulus + cfc (fun t ↦ g t ^ (2 * r)) X.adjoint.modulus
  have hC : 0 ≤ (2 : ℝ) ^ (r - 2) * (berezinNumber A) ^ (1 / 2 : ℝ) *
      (berezinNumber B) ^ (1 / 2 : ℝ) :=
    mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (berezinNumber_nonneg A) _))
      (Real.rpow_nonneg (berezinNumber_nonneg B) _)
  refine blockBerezinNumber_rpow_le_of_forall (by linarith : 0 < r) hC fun p ↦ ?_
  have hpt := norm_blockBerezinSymbol_offDiag_rpow_le (Ω₁ := Ω₁) (Ω₂ := Ω₂)
    X Y hr hf hg hf_nonneg hg_nonneg hfg p
  have hfac := sqrt_re_inner_snd_mul_fst_le_half_berezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) A B p
  have h2pow : (2 : ℝ) ^ (r - 1) * (1 / 2 : ℝ) = (2 : ℝ) ^ (r - 2) := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  calc ‖blockBerezinSymbol (Ω₁ := Ω₁) (Ω₂ := Ω₂) (blockOp 0 X Y 0) p‖ ^ r
      ≤ (2 : ℝ) ^ (r - 1) *
          (√(RCLike.re ⟪(prodNormalizedKernel H₁ H₂ p).snd,
              A (prodNormalizedKernel H₁ H₂ p).snd⟫_ℂ) *
            √(RCLike.re ⟪(prodNormalizedKernel H₁ H₂ p).fst,
              B (prodNormalizedKernel H₁ H₂ p).fst⟫_ℂ)) := by
        simpa only [mul_assoc] using hpt
    _ ≤ (2 : ℝ) ^ (r - 1) *
          ((1 / 2 : ℝ) * (berezinNumber A) ^ (1 / 2 : ℝ) * (berezinNumber B) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hfac (by positivity)
    _ = ((2 : ℝ) ^ (r - 1) * (1 / 2 : ℝ)) *
          (berezinNumber A) ^ (1 / 2 : ℝ) * (berezinNumber B) ^ (1 / 2 : ℝ) := by ring
    _ = (2 : ℝ) ^ (r - 2) * (berezinNumber A) ^ (1 / 2 : ℝ) *
          (berezinNumber B) ^ (1 / 2 : ℝ) := by rw [h2pow]

/-- **Sharp Theorem 2.4 (second inequality)** with constant $2^{r-2}$:
$\mathbf{ber}(T)^r \le 2^{r-2} \mathbf{ber}(f^{2r}(|X|) + f^{2r}(|Y^*|))^{1/2}
\mathbf{ber}(g^{2r}(|Y|) + g^{2r}(|X^*|))^{1/2}$. -/
theorem theorem2_4_second_sharp (X : H₂ →L[ℂ] H₁) (Y : H₁ →L[ℂ] H₂) {r : ℝ} (hr : 1 ≤ r)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0)) (hg : ContinuousOn g (Set.Ici 0))
    (hf_nonneg : ∀ t ≥ 0, 0 ≤ f t) (hg_nonneg : ∀ t ≥ 0, 0 ≤ g t)
    (hfg : ∀ t ≥ 0, f t * g t = t) :
    (blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) (blockOp 0 X Y 0)) ^ r ≤
      (2 : ℝ) ^ (r - 2) *
        (berezinNumber (cfc (fun t ↦ f t ^ (2 * r)) X.modulus +
          cfc (fun t ↦ f t ^ (2 * r)) Y.adjoint.modulus)) ^ (1 / 2 : ℝ) *
        (berezinNumber (cfc (fun t ↦ g t ^ (2 * r)) Y.modulus +
          cfc (fun t ↦ g t ^ (2 * r)) X.adjoint.modulus)) ^ (1 / 2 : ℝ) := by
  set A := cfc (fun t ↦ f t ^ (2 * r)) X.modulus + cfc (fun t ↦ f t ^ (2 * r)) Y.adjoint.modulus
  set B := cfc (fun t ↦ g t ^ (2 * r)) Y.modulus + cfc (fun t ↦ g t ^ (2 * r)) X.adjoint.modulus
  have hC : 0 ≤ (2 : ℝ) ^ (r - 2) * (berezinNumber A) ^ (1 / 2 : ℝ) *
      (berezinNumber B) ^ (1 / 2 : ℝ) :=
    mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (berezinNumber_nonneg A) _))
      (Real.rpow_nonneg (berezinNumber_nonneg B) _)
  refine blockBerezinNumber_rpow_le_of_forall (by linarith : 0 < r) hC fun p ↦ ?_
  have hpt := norm_blockBerezinSymbol_offDiag_rpow_le_swap (Ω₁ := Ω₁) (Ω₂ := Ω₂)
    X Y hr hf hg hf_nonneg hg_nonneg hfg p
  have hfac := sqrt_re_inner_snd_mul_fst_le_half_berezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) A B p
  have h2pow : (2 : ℝ) ^ (r - 1) * (1 / 2 : ℝ) = (2 : ℝ) ^ (r - 2) := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  calc ‖blockBerezinSymbol (Ω₁ := Ω₁) (Ω₂ := Ω₂) (blockOp 0 X Y 0) p‖ ^ r
      ≤ (2 : ℝ) ^ (r - 1) *
          (√(RCLike.re ⟪(prodNormalizedKernel H₁ H₂ p).snd,
              A (prodNormalizedKernel H₁ H₂ p).snd⟫_ℂ) *
            √(RCLike.re ⟪(prodNormalizedKernel H₁ H₂ p).fst,
              B (prodNormalizedKernel H₁ H₂ p).fst⟫_ℂ)) := by
        simpa only [mul_assoc] using hpt
    _ ≤ (2 : ℝ) ^ (r - 1) *
          ((1 / 2 : ℝ) * (berezinNumber A) ^ (1 / 2 : ℝ) * (berezinNumber B) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hfac (by positivity)
    _ = ((2 : ℝ) ^ (r - 1) * (1 / 2 : ℝ)) *
          (berezinNumber A) ^ (1 / 2 : ℝ) * (berezinNumber B) ^ (1 / 2 : ℝ) := by ring
    _ = (2 : ℝ) ^ (r - 2) * (berezinNumber A) ^ (1 / 2 : ℝ) *
          (berezinNumber B) ^ (1 / 2 : ℝ) := by rw [h2pow]

/-- **Theorem 2.4 (first inequality)** with the paper's constant $2^r / 2$:
$\mathbf{ber}(T)^r \le \frac{2^r}{2} \mathbf{ber}(f^{2r}(|X|) + g^{2r}(|Y^*|))^{1/2}
\mathbf{ber}(f^{2r}(|Y|) + g^{2r}(|X^*|))^{1/2}$. -/
theorem theorem2_4_first (X : H₂ →L[ℂ] H₁) (Y : H₁ →L[ℂ] H₂) {r : ℝ} (hr : 1 ≤ r)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0)) (hg : ContinuousOn g (Set.Ici 0))
    (hf_nonneg : ∀ t ≥ 0, 0 ≤ f t) (hg_nonneg : ∀ t ≥ 0, 0 ≤ g t)
    (hfg : ∀ t ≥ 0, f t * g t = t) :
    (blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) (blockOp 0 X Y 0)) ^ r ≤
      (2 : ℝ) ^ r / 2 *
        (berezinNumber (cfc (fun t ↦ f t ^ (2 * r)) X.modulus +
          cfc (fun t ↦ g t ^ (2 * r)) Y.adjoint.modulus)) ^ (1 / 2 : ℝ) *
        (berezinNumber (cfc (fun t ↦ f t ^ (2 * r)) Y.modulus +
          cfc (fun t ↦ g t ^ (2 * r)) X.adjoint.modulus)) ^ (1 / 2 : ℝ) := by
  have h2le : (2 : ℝ) ^ (r - 2) ≤ (2 : ℝ) ^ r / 2 := by
    have h1 : (2 : ℝ) ^ (r - 2) ≤ (2 : ℝ) ^ (r - 1) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2 : (2 : ℝ) ^ (r - 1) = (2 : ℝ) ^ r / 2 := by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    linarith
  refine (theorem2_4_first_sharp X Y hr hf hg hf_nonneg hg_nonneg hfg).trans ?_
  have hA := Real.rpow_nonneg (berezinNumber_nonneg
    (cfc (fun t ↦ f t ^ (2 * r)) X.modulus + cfc (fun t ↦ g t ^ (2 * r)) Y.adjoint.modulus))
    (1 / 2 : ℝ)
  have hB := Real.rpow_nonneg (berezinNumber_nonneg
    (cfc (fun t ↦ f t ^ (2 * r)) Y.modulus + cfc (fun t ↦ g t ^ (2 * r)) X.adjoint.modulus))
    (1 / 2 : ℝ)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2le hA) hB

/-- **Theorem 2.4 (second inequality)** with the paper's constant $2^r / 2$:
$\mathbf{ber}(T)^r \le \frac{2^r}{2} \mathbf{ber}(f^{2r}(|X|) + f^{2r}(|Y^*|))^{1/2}
\mathbf{ber}(g^{2r}(|Y|) + g^{2r}(|X^*|))^{1/2}$. -/
theorem theorem2_4_second (X : H₂ →L[ℂ] H₁) (Y : H₁ →L[ℂ] H₂) {r : ℝ} (hr : 1 ≤ r)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0)) (hg : ContinuousOn g (Set.Ici 0))
    (hf_nonneg : ∀ t ≥ 0, 0 ≤ f t) (hg_nonneg : ∀ t ≥ 0, 0 ≤ g t)
    (hfg : ∀ t ≥ 0, f t * g t = t) :
    (blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) (blockOp 0 X Y 0)) ^ r ≤
      (2 : ℝ) ^ r / 2 *
        (berezinNumber (cfc (fun t ↦ f t ^ (2 * r)) X.modulus +
          cfc (fun t ↦ f t ^ (2 * r)) Y.adjoint.modulus)) ^ (1 / 2 : ℝ) *
        (berezinNumber (cfc (fun t ↦ g t ^ (2 * r)) Y.modulus +
          cfc (fun t ↦ g t ^ (2 * r)) X.adjoint.modulus)) ^ (1 / 2 : ℝ) := by
  have h2le : (2 : ℝ) ^ (r - 2) ≤ (2 : ℝ) ^ r / 2 := by
    have h1 : (2 : ℝ) ^ (r - 2) ≤ (2 : ℝ) ^ (r - 1) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2 : (2 : ℝ) ^ (r - 1) = (2 : ℝ) ^ r / 2 := by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    linarith
  refine (theorem2_4_second_sharp X Y hr hf hg hf_nonneg hg_nonneg hfg).trans ?_
  have hA := Real.rpow_nonneg (berezinNumber_nonneg
    (cfc (fun t ↦ f t ^ (2 * r)) X.modulus + cfc (fun t ↦ f t ^ (2 * r)) Y.adjoint.modulus))
    (1 / 2 : ℝ)
  have hB := Real.rpow_nonneg (berezinNumber_nonneg
    (cfc (fun t ↦ g t ^ (2 * r)) Y.modulus + cfc (fun t ↦ g t ^ (2 * r)) X.adjoint.modulus))
    (1 / 2 : ℝ)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2le hA) hB

private theorem rpow_mul_rpow_one_sub {p : ℝ} :
    ∀ t ≥ (0 : ℝ), t ^ p * t ^ (1 - p) = t := by
  intro t ht
  rcases eq_or_lt_of_le ht with rfl | hpos
  · by_cases hp : p = 0
    · simp [hp]
    · rw [Real.zero_rpow hp, zero_mul]
  · rw [← Real.rpow_add hpos, add_sub_cancel, Real.rpow_one]

/-- **Corollary 2.5 (first inequality)**: for $0 \le p \le 1$ and $r \ge 1$,
$\mathbf{ber}(T)^r \le 2^{r-2} \mathbf{ber}(|X|^{2rp} + |Y^*|^{2r(1-p)})^{1/2}
\mathbf{ber}(|Y|^{2rp} + |X^*|^{2r(1-p)})^{1/2}$. -/
theorem corollary2_5_first (X : H₂ →L[ℂ] H₁) (Y : H₁ →L[ℂ] H₂)
    {p r : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hr : 1 ≤ r) :
    (blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) (blockOp 0 X Y 0)) ^ r ≤
      (2 : ℝ) ^ (r - 2) *
        (berezinNumber (X.modulus ^ (2 * r * p) + Y.adjoint.modulus ^ (2 * r * (1 - p)))) ^
          (1 / 2 : ℝ) *
        (berezinNumber (Y.modulus ^ (2 * r * p) + X.adjoint.modulus ^ (2 * r * (1 - p)))) ^
          (1 / 2 : ℝ) := by
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp₁
  have h := theorem2_4_first_sharp (Ω₁ := Ω₁) (Ω₂ := Ω₂) X Y hr
    (f := fun t ↦ t ^ p) (g := fun t ↦ t ^ (1 - p))
    (Real.continuous_rpow_const hp₀).continuousOn
    (Real.continuous_rpow_const h1p).continuousOn
    (fun t ht ↦ Real.rpow_nonneg ht p)
    (fun t ht ↦ Real.rpow_nonneg ht (1 - p))
    rpow_mul_rpow_one_sub
  rwa [cfc_rpow_mul_eq_rpow X.modulus_nonneg p r,
    cfc_rpow_mul_eq_rpow Y.adjoint.modulus_nonneg (1 - p) r,
    cfc_rpow_mul_eq_rpow Y.modulus_nonneg p r,
    cfc_rpow_mul_eq_rpow X.adjoint.modulus_nonneg (1 - p) r] at h

/-- **Corollary 2.5 (second inequality)**: for $0 \le p \le 1$ and $r \ge 1$,
$\mathbf{ber}(T)^r \le 2^{r-2} \mathbf{ber}(|X|^{2rp} + |Y^*|^{2rp})^{1/2}
\mathbf{ber}(|Y|^{2r(1-p)} + |X^*|^{2r(1-p)})^{1/2}$. -/
theorem corollary2_5_second (X : H₂ →L[ℂ] H₁) (Y : H₁ →L[ℂ] H₂)
    {p r : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hr : 1 ≤ r) :
    (blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) (blockOp 0 X Y 0)) ^ r ≤
      (2 : ℝ) ^ (r - 2) *
        (berezinNumber (X.modulus ^ (2 * r * p) + Y.adjoint.modulus ^ (2 * r * p))) ^
          (1 / 2 : ℝ) *
        (berezinNumber (Y.modulus ^ (2 * r * (1 - p)) + X.adjoint.modulus ^ (2 * r * (1 - p)))) ^
          (1 / 2 : ℝ) := by
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp₁
  have h := theorem2_4_second_sharp (Ω₁ := Ω₁) (Ω₂ := Ω₂) X Y hr
    (f := fun t ↦ t ^ p) (g := fun t ↦ t ^ (1 - p))
    (Real.continuous_rpow_const hp₀).continuousOn
    (Real.continuous_rpow_const h1p).continuousOn
    (fun t ht ↦ Real.rpow_nonneg ht p)
    (fun t ht ↦ Real.rpow_nonneg ht (1 - p))
    rpow_mul_rpow_one_sub
  rwa [cfc_rpow_mul_eq_rpow X.modulus_nonneg p r,
    cfc_rpow_mul_eq_rpow Y.adjoint.modulus_nonneg p r,
    cfc_rpow_mul_eq_rpow Y.modulus_nonneg (1 - p) r,
    cfc_rpow_mul_eq_rpow X.adjoint.modulus_nonneg (1 - p) r] at h

/-- **Remark 2.6**: Taking $f(t) = g(t) = t^{1/2}$ and $r = 1$ gives
$\mathbf{ber}(\begin{bmatrix} 0 & X \\ Y & 0 \end{bmatrix}) \le
\frac{1}{2} \mathbf{ber}(|X| + |Y^*|)^{1/2} \mathbf{ber}(|Y| + |X^*|)^{1/2}$. -/
theorem remark2_6 (X : H₂ →L[ℂ] H₁) (Y : H₁ →L[ℂ] H₂) :
    blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) (blockOp 0 X Y 0) ≤
      (1 / 2 : ℝ) *
        (berezinNumber (X.modulus + Y.adjoint.modulus)) ^ (1 / 2 : ℝ) *
        (berezinNumber (Y.modulus + X.adjoint.modulus)) ^ (1 / 2 : ℝ) := by
  have h := corollary2_5_first (Ω₁ := Ω₁) (Ω₂ := Ω₂) X Y
    (p := 1 / 2) (r := 1) (by norm_num) (by norm_num) le_rfl
  have hexp1 : (2 : ℝ) * 1 * (1 / 2 : ℝ) = 1 := by norm_num
  have hexp2 : (2 : ℝ) * 1 * (1 - (1 / 2 : ℝ)) = 1 := by norm_num
  have h2 : (2 : ℝ) ^ ((1 : ℝ) - 2) = 1 / 2 := by
    rw [show (1 : ℝ) - 2 = -1 by norm_num]
    norm_num
  rw [Real.rpow_one, h2, hexp1, hexp2,
    CFC.rpow_one X.modulus X.modulus_nonneg,
    CFC.rpow_one Y.adjoint.modulus Y.adjoint.modulus_nonneg,
    CFC.rpow_one Y.modulus Y.modulus_nonneg,
    CFC.rpow_one X.adjoint.modulus X.adjoint.modulus_nonneg] at h
  exact h

/-- **Corollary 2.7**: Refinement of Eq. (2.1) for $X \in \mathcal{B}(\mathcal{H})$:
$\mathbf{ber}(\begin{bmatrix} 0 & X \\ X & 0 \end{bmatrix}) \le
\frac{1}{2} \mathbf{ber}(|X| + |X^*|) \le \|X\|$. -/
theorem corollary2_7 (X : H →L[ℂ] H) :
    blockBerezinNumber (Ω₁ := Ω) (Ω₂ := Ω) (blockOp 0 X X 0) ≤
      (1 / 2 : ℝ) * berezinNumber (X.modulus + X.adjoint.modulus) ∧
    (1 / 2 : ℝ) * berezinNumber (X.modulus + X.adjoint.modulus) ≤ ‖X‖ := by
  constructor
  · have h := remark2_6 (Ω₁ := Ω) (Ω₂ := Ω) X X
    have hsq : (berezinNumber (X.modulus + X.adjoint.modulus)) ^ (1 / 2 : ℝ) *
        (berezinNumber (X.modulus + X.adjoint.modulus)) ^ (1 / 2 : ℝ) =
        berezinNumber (X.modulus + X.adjoint.modulus) := by
      rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt (berezinNumber_nonneg _)]
    calc blockBerezinNumber (Ω₁ := Ω) (Ω₂ := Ω) (blockOp 0 X X 0)
        ≤ (1 / 2 : ℝ) *
            ((berezinNumber (X.modulus + X.adjoint.modulus)) ^ (1 / 2 : ℝ) *
              (berezinNumber (X.modulus + X.adjoint.modulus)) ^ (1 / 2 : ℝ)) := by
          simpa only [mul_assoc] using h
      _ = (1 / 2 : ℝ) * berezinNumber (X.modulus + X.adjoint.modulus) := by rw [hsq]
  · have hadd := berezinNumber_add_le X.modulus X.adjoint.modulus
    have h1 : berezinNumber X.modulus ≤ ‖X‖ :=
      (berezinNumber_le_opNorm X.modulus).trans_eq X.norm_modulus
    have h2 : berezinNumber X.adjoint.modulus ≤ ‖X‖ := by
      calc berezinNumber X.adjoint.modulus
          ≤ ‖X.adjoint.modulus‖ := berezinNumber_le_opNorm _
        _ = ‖X.adjoint‖ := X.adjoint.norm_modulus
        _ = ‖X‖ := LinearIsometryEquiv.norm_map _ X
    linarith

/-- **Corollary 2.8**: Refinement of the off-diagonal bound:
$\mathbf{ber}(T) \le \frac{1}{2} \mathbf{ber}(|X| + |Y^*|)^{1/2}
\mathbf{ber}(|Y| + |X^*|)^{1/2} \le
\frac{1}{2} \max\{\mathbf{ber}(|X| + |Y^*|), \mathbf{ber}(|Y| + |X^*|)\}$. -/
theorem corollary2_8 (X : H₂ →L[ℂ] H₁) (Y : H₁ →L[ℂ] H₂) :
    blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) (blockOp 0 X Y 0) ≤
      (1 / 2 : ℝ) *
        (berezinNumber (X.modulus + Y.adjoint.modulus)) ^ (1 / 2 : ℝ) *
        (berezinNumber (Y.modulus + X.adjoint.modulus)) ^ (1 / 2 : ℝ) ∧
    (1 / 2 : ℝ) *
        (berezinNumber (X.modulus + Y.adjoint.modulus)) ^ (1 / 2 : ℝ) *
        (berezinNumber (Y.modulus + X.adjoint.modulus)) ^ (1 / 2 : ℝ) ≤
      (1 / 2 : ℝ) *
        max (berezinNumber (X.modulus + Y.adjoint.modulus))
            (berezinNumber (Y.modulus + X.adjoint.modulus)) := by
  refine ⟨remark2_6 X Y, ?_⟩
  set a := berezinNumber (X.modulus + Y.adjoint.modulus)
  set b := berezinNumber (Y.modulus + X.adjoint.modulus)
  have ha : 0 ≤ a := berezinNumber_nonneg _
  have hb : 0 ≤ b := berezinNumber_nonneg _
  have hgm : a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ) ≤ (a + b) / 2 := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    nlinarith [sq_nonneg (√a - √b), Real.sq_sqrt ha, Real.sq_sqrt hb]
  have ham : (a + b) / 2 ≤ max a b := by
    linarith [le_max_left a b, le_max_right a b]
  have hle : a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ) ≤ max a b := hgm.trans ham
  calc (1 / 2 : ℝ) * a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ)
      = (1 / 2 : ℝ) * (a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ)) := by ring
    _ ≤ (1 / 2 : ℝ) * max a b := mul_le_mul_of_nonneg_left hle (by norm_num)

end Theorem2_4_To_Corollary2_8

/-! ### 4. Theorem 2.9 and Corollary 2.10: Refined Off-Diagonal Berezin Number Inequalities -/

section Theorem2_9_And_Corollary2_10

variable {H H₁ H₂ Ω Ω₁ Ω₂ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H Ω ℂ]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [RKHS ℂ H₁ Ω₁ ℂ]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [RKHS ℂ H₂ Ω₂ ℂ]

/-- The nonnegative remainder functional $\eta(k_{\lambda_1}, k_{\lambda_2})$ in Theorem 2.9:
$(\langle (f^{2r}(|X|) + g^{2r}(|Y^*|)) k_2, k_2 \rangle^{1/2} -
\langle (f^{2r}(|Y|) + g^{2r}(|X^*|)) k_1, k_1 \rangle^{1/2})^2$
evaluated on the components $(k_1, k_2)$ of the normalized product kernel
`prodNormalizedKernel H₁ H₂ p`. -/
def theorem2_9_eta (X : H₂ →L[ℂ] H₁) (Y : H₁ →L[ℂ] H₂) (f g : ℝ → ℝ) (r : ℝ)
    (p : Ω₁ × Ω₂) : ℝ :=
  (√(RCLike.re ⟪(prodNormalizedKernel H₁ H₂ p).snd,
      (cfc (fun t ↦ f t ^ (2 * r)) X.modulus + cfc (fun t ↦ g t ^ (2 * r)) Y.adjoint.modulus)
        (prodNormalizedKernel H₁ H₂ p).snd⟫_ℂ) -
    √(RCLike.re ⟪(prodNormalizedKernel H₁ H₂ p).fst,
      (cfc (fun t ↦ f t ^ (2 * r)) Y.modulus + cfc (fun t ↦ g t ^ (2 * r)) X.adjoint.modulus)
        (prodNormalizedKernel H₁ H₂ p).fst⟫_ℂ)) ^ 2

/-- Unfolding lemma for `theorem2_9_eta`. -/
theorem theorem2_9_eta_def (X : H₂ →L[ℂ] H₁) (Y : H₁ →L[ℂ] H₂) (f g : ℝ → ℝ) (r : ℝ)
    (p : Ω₁ × Ω₂) :
    theorem2_9_eta (Ω₁ := Ω₁) (Ω₂ := Ω₂) X Y f g r p =
      (√(RCLike.re ⟪(prodNormalizedKernel H₁ H₂ p).snd,
          (cfc (fun t ↦ f t ^ (2 * r)) X.modulus + cfc (fun t ↦ g t ^ (2 * r)) Y.adjoint.modulus)
            (prodNormalizedKernel H₁ H₂ p).snd⟫_ℂ) -
        √(RCLike.re ⟪(prodNormalizedKernel H₁ H₂ p).fst,
          (cfc (fun t ↦ f t ^ (2 * r)) Y.modulus + cfc (fun t ↦ g t ^ (2 * r)) X.adjoint.modulus)
            (prodNormalizedKernel H₁ H₂ p).fst⟫_ℂ)) ^ 2 := by
  rfl

/-- `theorem2_9_eta` is always nonnegative. -/
theorem theorem2_9_eta_nonneg (X : H₂ →L[ℂ] H₁) (Y : H₁ →L[ℂ] H₂) (f g : ℝ → ℝ) (r : ℝ)
    (p : Ω₁ × Ω₂) :
    0 ≤ theorem2_9_eta (Ω₁ := Ω₁) (Ω₂ := Ω₂) X Y f g r p :=
  sq_nonneg _

/-- **Theorem 2.9**: Refined off-diagonal Berezin number inequality:
$\mathbf{ber}(T)^r \le 2^{r-2}(\mathbf{ber}(f^{2r}(|X|) + g^{2r}(|Y^*|)) +
\mathbf{ber}(f^{2r}(|Y|) + g^{2r}(|X^*|))) -
2^{r-2} \inf_{\|(k_{\lambda_1}, k_{\lambda_2})\| = 1} \eta(k_{\lambda_1}, k_{\lambda_2})$. -/
theorem theorem2_9 (X : H₂ →L[ℂ] H₁) (Y : H₁ →L[ℂ] H₂) {r : ℝ} (hr : 1 ≤ r)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0)) (hg : ContinuousOn g (Set.Ici 0))
    (hf_nonneg : ∀ t ≥ 0, 0 ≤ f t) (hg_nonneg : ∀ t ≥ 0, 0 ≤ g t)
    (hfg : ∀ t ≥ 0, f t * g t = t) :
    (blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) (blockOp 0 X Y 0)) ^ r ≤
      (2 : ℝ) ^ (r - 2) *
        (berezinNumber (cfc (fun t ↦ f t ^ (2 * r)) X.modulus +
            cfc (fun t ↦ g t ^ (2 * r)) Y.adjoint.modulus) +
         berezinNumber (cfc (fun t ↦ f t ^ (2 * r)) Y.modulus +
            cfc (fun t ↦ g t ^ (2 * r)) X.adjoint.modulus)) -
      (2 : ℝ) ^ (r - 2) *
        ⨅ p : {p : Ω₁ × Ω₂ // ‖prodNormalizedKernel H₁ H₂ p‖ = 1},
          theorem2_9_eta (H₁ := H₁) (H₂ := H₂) (Ω₁ := Ω₁) (Ω₂ := Ω₂) X Y f g r p.1 := by
  set A := cfc (fun t ↦ f t ^ (2 * r)) X.modulus + cfc (fun t ↦ g t ^ (2 * r)) Y.adjoint.modulus
  set B := cfc (fun t ↦ f t ^ (2 * r)) Y.modulus + cfc (fun t ↦ g t ^ (2 * r)) X.adjoint.modulus
  set S := {p : Ω₁ × Ω₂ // ‖prodNormalizedKernel H₁ H₂ p‖ = 1}
  set infEta := ⨅ p : S,
    theorem2_9_eta (H₁ := H₁) (H₂ := H₂) (Ω₁ := Ω₁) (Ω₂ := Ω₂) X Y f g r p.1
  have hA_nonneg : 0 ≤ A :=
    add_nonneg (cfc_rpow_nonneg X.modulus_nonneg hf_nonneg (2 * r))
      (cfc_rpow_nonneg Y.adjoint.modulus_nonneg hg_nonneg (2 * r))
  have hB_nonneg : 0 ≤ B :=
    add_nonneg (cfc_rpow_nonneg Y.modulus_nonneg hf_nonneg (2 * r))
      (cfc_rpow_nonneg X.adjoint.modulus_nonneg hg_nonneg (2 * r))
  have hbdd_below : BddBelow (Set.range fun p : S ↦
      theorem2_9_eta (H₁ := H₁) (H₂ := H₂) (Ω₁ := Ω₁) (Ω₂ := Ω₂) X Y f g r p.1) :=
    ⟨0, by rintro _ ⟨p, rfl⟩; exact theorem2_9_eta_nonneg X Y f g r p.1⟩
  have hC_nonneg : 0 ≤ (2 : ℝ) ^ (r - 2) * (berezinNumber A + berezinNumber B) -
      (2 : ℝ) ^ (r - 2) * infEta := by
    by_cases hS : Nonempty S
    · obtain ⟨p₀⟩ := hS
      have ha₀ : 0 ≤ RCLike.re ⟪(prodNormalizedKernel H₁ H₂ p₀.1).snd,
          A (prodNormalizedKernel H₁ H₂ p₀.1).snd⟫_ℂ :=
        (nonneg_iff_isPositive.mp hA_nonneg).re_inner_nonneg_right _
      have hb₀ : 0 ≤ RCLike.re ⟪(prodNormalizedKernel H₁ H₂ p₀.1).fst,
          B (prodNormalizedKernel H₁ H₂ p₀.1).fst⟫_ℂ :=
        (nonneg_iff_isPositive.mp hB_nonneg).re_inner_nonneg_right _
      have hη₀ : theorem2_9_eta (H₁ := H₁) (H₂ := H₂) (Ω₁ := Ω₁) (Ω₂ := Ω₂) X Y f g r p₀.1 ≤
          berezinNumber A + berezinNumber B := by
        rw [theorem2_9_eta_def]
        have h1 := sqrt_mul_sqrt_add_half_sq_sub ha₀ hb₀
        have h2 : 0 ≤ √(RCLike.re ⟪(prodNormalizedKernel H₁ H₂ p₀.1).snd,
            A (prodNormalizedKernel H₁ H₂ p₀.1).snd⟫_ℂ) *
            √(RCLike.re ⟪(prodNormalizedKernel H₁ H₂ p₀.1).fst,
            B (prodNormalizedKernel H₁ H₂ p₀.1).fst⟫_ℂ) := by positivity
        have hleA := re_inner_snd_prodNormalizedKernel_le_berezinNumber
          (H₁ := H₁) (H₂ := H₂) (Ω₁ := Ω₁) (Ω₂ := Ω₂) A p₀.1
        have hleB := re_inner_fst_prodNormalizedKernel_le_berezinNumber
          (H₁ := H₁) (H₂ := H₂) (Ω₁ := Ω₁) (Ω₂ := Ω₂) B p₀.1
        linarith
      have hinf_le : infEta ≤ berezinNumber A + berezinNumber B :=
        (ciInf_le hbdd_below p₀).trans hη₀
      have h2pos : 0 ≤ (2 : ℝ) ^ (r - 2) := by positivity
      nlinarith
    · have hEmpty : IsEmpty S := not_nonempty_iff.mp hS
      have hinf0 : infEta = 0 := Real.iInf_of_isEmpty _
      rw [hinf0, mul_zero, sub_zero]
      exact mul_nonneg (by positivity)
        (add_nonneg (berezinNumber_nonneg A) (berezinNumber_nonneg B))
  refine blockBerezinNumber_rpow_le_of_forall (by linarith : 0 < r) hC_nonneg fun p ↦ ?_
  rcases norm_prodNormalizedKernel_eq_zero_or_one (H₁ := H₁) (H₂ := H₂) p with h0 | h1
  · have hkp : prodNormalizedKernel H₁ H₂ p = 0 := norm_eq_zero.mp h0
    rw [blockBerezinSymbol_apply, hkp, map_zero, inner_zero_right, norm_zero,
      Real.zero_rpow (by linarith)]
    exact hC_nonneg
  · have hpt := norm_blockBerezinSymbol_offDiag_rpow_le (Ω₁ := Ω₁) (Ω₂ := Ω₂)
      X Y hr hf hg hf_nonneg hg_nonneg hfg p
    set a := RCLike.re ⟪(prodNormalizedKernel H₁ H₂ p).snd,
      A (prodNormalizedKernel H₁ H₂ p).snd⟫_ℂ
    set b := RCLike.re ⟪(prodNormalizedKernel H₁ H₂ p).fst,
      B (prodNormalizedKernel H₁ H₂ p).fst⟫_ℂ
    have ha : 0 ≤ a := (nonneg_iff_isPositive.mp hA_nonneg).re_inner_nonneg_right _
    have hb : 0 ≤ b := (nonneg_iff_isPositive.mp hB_nonneg).re_inner_nonneg_right _
    have hyoung : √a * √b = (1 / 2 : ℝ) * (a + b) - (1 / 2 : ℝ) * (√a - √b) ^ 2 := by
      linarith [sqrt_mul_sqrt_add_half_sq_sub ha hb]
    have h2pow : (2 : ℝ) ^ (r - 1) * (1 / 2 : ℝ) = (2 : ℝ) ^ (r - 2) := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    have hleA : a ≤ berezinNumber A :=
      re_inner_snd_prodNormalizedKernel_le_berezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) A p
    have hleB : b ≤ berezinNumber B :=
      re_inner_fst_prodNormalizedKernel_le_berezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) B p
    have hinf_le : infEta ≤ (√a - √b) ^ 2 := by
      have hmem : infEta ≤ theorem2_9_eta (H₁ := H₁) (H₂ := H₂) (Ω₁ := Ω₁) (Ω₂ := Ω₂)
          X Y f g r p := ciInf_le hbdd_below ⟨p, h1⟩
      simpa only [theorem2_9_eta_def] using hmem
    have h2pos : 0 ≤ (2 : ℝ) ^ (r - 2) := by positivity
    calc ‖blockBerezinSymbol (Ω₁ := Ω₁) (Ω₂ := Ω₂) (blockOp 0 X Y 0) p‖ ^ r
        ≤ (2 : ℝ) ^ (r - 1) * (√a * √b) := by simpa only [mul_assoc] using hpt
      _ = (2 : ℝ) ^ (r - 1) * ((1 / 2 : ℝ) * (a + b) - (1 / 2 : ℝ) * (√a - √b) ^ 2) := by
          rw [hyoung]
      _ = ((2 : ℝ) ^ (r - 1) * (1 / 2 : ℝ)) * (a + b) -
            ((2 : ℝ) ^ (r - 1) * (1 / 2 : ℝ)) * (√a - √b) ^ 2 := by ring
      _ = (2 : ℝ) ^ (r - 2) * (a + b) - (2 : ℝ) ^ (r - 2) * (√a - √b) ^ 2 := by rw [h2pow]
      _ ≤ (2 : ℝ) ^ (r - 2) * (berezinNumber A + berezinNumber B) -
            (2 : ℝ) ^ (r - 2) * infEta := by
          nlinarith

/-- **Corollary 2.10**: Specialization of Theorem 2.9 to $Y = X \in \mathcal{B}(\mathcal{H})$:
$\mathbf{ber}(\begin{bmatrix} 0 & X \\ X & 0 \end{bmatrix})^r \le
2^{r-1} \|f^{2r}(|X|) + g^{2r}(|X^*|)\| -
2^{r-2} \inf_{\|(k_{\lambda_1}, k_{\lambda_2})\| = 1} \eta(k_{\lambda_1}, k_{\lambda_2})$. -/
theorem corollary2_10 (X : H →L[ℂ] H) {r : ℝ} (hr : 1 ≤ r)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0)) (hg : ContinuousOn g (Set.Ici 0))
    (hf_nonneg : ∀ t ≥ 0, 0 ≤ f t) (hg_nonneg : ∀ t ≥ 0, 0 ≤ g t)
    (hfg : ∀ t ≥ 0, f t * g t = t) :
    (blockBerezinNumber (Ω₁ := Ω) (Ω₂ := Ω) (blockOp 0 X X 0)) ^ r ≤
      (2 : ℝ) ^ (r - 1) *
        ‖cfc (fun t ↦ f t ^ (2 * r)) X.modulus + cfc (fun t ↦ g t ^ (2 * r)) X.adjoint.modulus‖ -
      (2 : ℝ) ^ (r - 2) *
        ⨅ p : {p : Ω × Ω // ‖prodNormalizedKernel H H p‖ = 1},
          theorem2_9_eta (H₁ := H) (H₂ := H) (Ω₁ := Ω) (Ω₂ := Ω) X X f g r p.1 := by
  have h := theorem2_9 (Ω₁ := Ω) (Ω₂ := Ω) X X hr hf hg hf_nonneg hg_nonneg hfg
  set A := cfc (fun t ↦ f t ^ (2 * r)) X.modulus + cfc (fun t ↦ g t ^ (2 * r)) X.adjoint.modulus
  have hber : berezinNumber A ≤ ‖A‖ := berezinNumber_le_opNorm A
  have h2pow : (2 : ℝ) ^ (r - 2) * 2 = (2 : ℝ) ^ (r - 1) := by
    conv_lhs => rhs; rw [← Real.rpow_one (2 : ℝ)]
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  have h2pos : 0 ≤ (2 : ℝ) ^ (r - 2) := by positivity
  calc (blockBerezinNumber (Ω₁ := Ω) (Ω₂ := Ω) (blockOp 0 X X 0)) ^ r
      ≤ (2 : ℝ) ^ (r - 2) * (berezinNumber A + berezinNumber A) -
          (2 : ℝ) ^ (r - 2) *
            ⨅ p : {p : Ω × Ω // ‖prodNormalizedKernel H H p‖ = 1},
              theorem2_9_eta (H₁ := H) (H₂ := H) (Ω₁ := Ω) (Ω₂ := Ω) X X f g r p.1 := h
    _ = ((2 : ℝ) ^ (r - 2) * 2) * berezinNumber A -
          (2 : ℝ) ^ (r - 2) *
            ⨅ p : {p : Ω × Ω // ‖prodNormalizedKernel H H p‖ = 1},
              theorem2_9_eta (H₁ := H) (H₂ := H) (Ω₁ := Ω) (Ω₂ := Ω) X X f g r p.1 := by ring
    _ = (2 : ℝ) ^ (r - 1) * berezinNumber A -
          (2 : ℝ) ^ (r - 2) *
            ⨅ p : {p : Ω × Ω // ‖prodNormalizedKernel H H p‖ = 1},
              theorem2_9_eta (H₁ := H) (H₂ := H) (Ω₁ := Ω) (Ω₂ := Ω) X X f g r p.1 := by
          rw [h2pow]
    _ ≤ (2 : ℝ) ^ (r - 1) * ‖A‖ -
          (2 : ℝ) ^ (r - 2) *
            ⨅ p : {p : Ω × Ω // ‖prodNormalizedKernel H H p‖ = 1},
              theorem2_9_eta (H₁ := H) (H₂ := H) (Ω₁ := Ω) (Ω₂ := Ω) X X f g r p.1 := by
          gcongr

end Theorem2_9_And_Corollary2_10

/-! ### 5. Joint Non-Vacuity Witness on `EuclideanSpace ℂ (Fin 2)` -/

section NonVacuity

open scoped Papers.arxiv_2301_06603

/-- The $2 \times 2$ Jordan nilpotent shift $e_1 \mapsto e_0$, $e_0 \mapsto 0$ on
`EuclideanSpace ℂ (Fin 2)` used as a non-zero, non-normal witness. -/
private def jordanShiftFinTwo :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 ![v.ofLp 1, 0]
      map_add' := fun u v ↦ by
        apply WithLp.ofLp_injective 2
        ext i; fin_cases i <;> simp
      map_smul' := fun c v ↦ by
        apply WithLp.ofLp_injective 2
        ext i; fin_cases i <;> simp })

private theorem jordanShiftFinTwo_single_one :
    jordanShiftFinTwo (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) =
      EuclideanSpace.single (0 : Fin 2) (1 : ℂ) := by
  apply WithLp.ofLp_injective 2
  ext i
  fin_cases i <;> simp [jordanShiftFinTwo]

private theorem jordanShiftFinTwo_single_zero :
    jordanShiftFinTwo (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) = 0 := by
  apply WithLp.ofLp_injective 2
  ext i
  fin_cases i <;> simp [jordanShiftFinTwo]

private theorem jordanShiftFinTwo_adjoint_single_zero :
    jordanShiftFinTwo.adjoint (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) =
      EuclideanSpace.single (1 : Fin 2) (1 : ℂ) := by
  apply ext_inner_right ℂ
  intro v
  rw [adjoint_inner_left, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
  simp [jordanShiftFinTwo]

private theorem jordanShiftFinTwo_adjoint_single_one :
    jordanShiftFinTwo.adjoint (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) = 0 := by
  apply ext_inner_right ℂ
  intro v
  rw [adjoint_inner_left, EuclideanSpace.inner_single_left, inner_zero_left]
  simp [jordanShiftFinTwo]

/-- Joint non-vacuity witness for Section 2: on the functional Hilbert space
`EuclideanSpace ℂ (Fin 2)` over `Fin 2`, there exist non-zero operators `X, Y` with `X`
non-normal, exponent `r ≥ 1`, and nonnegative continuous functions `f, g` on `[0, ∞)` with
`f t * g t = t` such that `0 < blockBerezinNumber (blockOp 0 X Y 0)`, the unit-kernel subtype
in Theorem 2.9 is nonempty, and Theorem 2.4 and Theorem 2.9 hold simultaneously. -/
theorem section2_nonvacuity :
    ∃ (X Y : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (r : ℝ) (f g : ℝ → ℝ),
      X ≠ 0 ∧
      X.adjoint ∘L X ≠ X ∘L X.adjoint ∧
      1 ≤ r ∧
      ContinuousOn f (Set.Ici 0) ∧
      ContinuousOn g (Set.Ici 0) ∧
      (∀ t ≥ 0, 0 ≤ f t) ∧
      (∀ t ≥ 0, 0 ≤ g t) ∧
      (∀ t ≥ 0, f t * g t = t) ∧
      (∃ p : Fin 2 × Fin 2,
        ‖prodNormalizedKernel (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2)) p‖ = 1) ∧
      0 < blockBerezinNumber (Ω₁ := Fin 2) (Ω₂ := Fin 2) (blockOp 0 X Y 0) := by
  refine ⟨jordanShiftFinTwo, 1, 2, (fun t ↦ t ^ (1 / 2 : ℝ)), (fun t ↦ t ^ (1 / 2 : ℝ)),
    ?_, ?_, by norm_num,
    (Real.continuous_rpow_const (by norm_num)).continuousOn,
    (Real.continuous_rpow_const (by norm_num)).continuousOn,
    (fun t ht ↦ Real.rpow_nonneg ht _),
    (fun t ht ↦ Real.rpow_nonneg ht _),
    ?_, ?_, ?_⟩
  · intro h0
    have h := congr_arg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
      T (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))) h0
    rw [jordanShiftFinTwo_single_one, zero_apply] at h
    have hnorm := congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ ‖v‖) h
    simp at hnorm
  · intro hnorm
    have h := congr_arg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
      T (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))) hnorm
    simp only [comp_apply, jordanShiftFinTwo_single_one, jordanShiftFinTwo_adjoint_single_zero,
      jordanShiftFinTwo_adjoint_single_one, map_zero] at h
    have hn := congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ ‖v‖) h
    simp at hn
  · intro t ht
    dsimp only
    rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt ht]
  · refine ⟨((0 : Fin 2), (1 : Fin 2)), ?_⟩
    apply norm_prodNormalizedKernel_eq_one
    intro h0
    have hfst := congr_arg
      (fun v : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) ↦ ‖v.fst‖) h0
    simp [fst_prodKernelVec] at hfst
  · set p : Fin 2 × Fin 2 := ((0 : Fin 2), (1 : Fin 2))
    have hkv : ‖prodKernelVec (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2)) p‖ = √2 := by
      have hsq :
          ‖prodKernelVec (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2)) p‖ ^ 2 = 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        simp [fst_prodKernelVec, snd_prodKernelVec]
        norm_num
      have hnonneg :
          0 ≤ ‖prodKernelVec (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2)) p‖ :=
        norm_nonneg _
      rw [← Real.sqrt_sq hnonneg, hsq]
    have hsym : blockBerezinSymbol (Ω₁ := Fin 2) (Ω₂ := Fin 2)
        (blockOp 0 jordanShiftFinTwo 1 0) p = ((1 / 2 : ℝ) : ℂ) := by
      rw [blockBerezinSymbol_blockOp]
      simp only [zero_apply, inner_zero_right, zero_add, add_zero]
      simp only [prodNormalizedKernel_def, WithLp.smul_fst, WithLp.smul_snd,
        fst_prodKernelVec, snd_prodKernelVec, hkv, reproducingKernelVec_euclideanSpace, p]
      rw [one_apply_eq_self, ← Complex.coe_smul, ← Complex.coe_smul, map_smul,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        jordanShiftFinTwo_single_one, EuclideanSpace.inner_single_left,
        EuclideanSpace.inner_single_left]
      simp only [PiLp.single_apply, Fin.isValue, ↓reduceIte, one_ne_zero, mul_one,
        mul_zero, add_zero, Complex.conj_ofReal, map_one]
      norm_cast
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
      ring
    have hle := norm_blockBerezinSymbol_le_blockBerezinNumber (Ω₁ := Fin 2) (Ω₂ := Fin 2)
      (blockOp 0 jordanShiftFinTwo 1 0) p
    rw [hsym, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hle
    linarith

end NonVacuity

end Papers.arxiv_2301_06603
