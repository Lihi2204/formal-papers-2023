module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartosz Sobolewski, Lukas Spiegelhofer,
   "Block occurrences in the binary expansion", arXiv:2309.00142,
   https://arxiv.org/abs/2309.00142. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_00142.MomentsAndVariance

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gaussian Approximations and Single-Step Defect Estimates for Characteristic Functions

This module defines the Gaussian approximations $\alpha_t^*, \beta_t^*, \gamma_t^*$, the vector
approximation $S_t^*$, the defect vectors $\widetilde{S}_t = S_t - S_t^*$ and
$X_{2t} = S_{2t}^* - D_0 S_t^*$, $X_{2t+1} = S_{2t+1}^* - D_1 S_t^*$, and the $\ell^\infty$ vector
norm on $\mathbb{C}^6$. It proves the single-step defect bound
$\|X_t(\vartheta)\|_\infty \le C |\vartheta|^3$ from Bartosz
Sobolewski and Lukas Spiegelhofer, *Block occurrences in the binary expansion* (`arXiv:2309.00142`,
`Block_occurences.tex`, Subsection 3.2).

## Main declarations

* `Papers.arxiv_2309_00142.evenCharFunApprox`, `Papers.arxiv_2309_00142.oddCharFunApprox`,
  `Papers.arxiv_2309_00142.charFunApprox`: Gaussian approximations
  $\alpha_t^*, \beta_t^*, \gamma_t^*$.
* `Papers.arxiv_2309_00142.charVecApprox`, `Papers.arxiv_2309_00142.charVecErr`,
  `Papers.arxiv_2309_00142.charFunErr`: vector approximation $S_t^*$ and defects
  $\widetilde{S}_t, \widetilde{\gamma}_t$.
* `Papers.arxiv_2309_00142.singleStepDefectEven`,
  `Papers.arxiv_2309_00142.singleStepDefectOdd`,
  `Papers.arxiv_2309_00142.vecSupNorm`,
  `Papers.arxiv_2309_00142.exists_singleStepDefect_bound`: single-step defects $X_{2t}, X_{2t+1}$
  and Lemma `\ref{lem:single_step}`.

## Source correspondence

From `Block_occurences.tex` (`arXiv:2309.00142`):
* Subsection 3.2 (lines 928–1024): $\gamma_t^*, \widetilde{\gamma}_t, \alpha_t^*, \beta_t^*,
  S_t^*, \widetilde{S}_t, X_{2t}, X_{2t+1}$.
* Subsection 3.2 (lines 1060–1125): Lemma `\ref{lem:single_step}`.

## Formalization Notes

None.
-/

@[expose] public section

open Complex

namespace Papers.arxiv_2309_00142

/-! ### Gaussian approximations, defects, and $\ell^\infty$ vector norm -/

/-- Gaussian approximation $\alpha_t^*(\vartheta) = \exp(m_t^\alpha i \vartheta -
\frac{1}{2} v_t^\alpha \vartheta^2)$ (`Block_occurences.tex`, line 951). -/
noncomputable def evenCharFunApprox (t : ℕ) (θ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (evenMean t : ℂ) * (θ : ℂ) -
    ((evenVar t : ℂ) / 2) * (θ : ℂ) ^ 2)

lemma evenCharFunApprox_def (t : ℕ) (θ : ℝ) :
    evenCharFunApprox t θ = Complex.exp (Complex.I * (evenMean t : ℂ) * (θ : ℂ) -
      ((evenVar t : ℂ) / 2) * (θ : ℂ) ^ 2) := rfl

/-- Gaussian approximation $\beta_t^*(\vartheta) = \exp(m_t^\beta i \vartheta -
\frac{1}{2} v_t^\beta \vartheta^2)$ (`Block_occurences.tex`, line 952). -/
noncomputable def oddCharFunApprox (t : ℕ) (θ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (oddMean t : ℂ) * (θ : ℂ) -
    ((oddVar t : ℂ) / 2) * (θ : ℂ) ^ 2)

lemma oddCharFunApprox_def (t : ℕ) (θ : ℝ) :
    oddCharFunApprox t θ = Complex.exp (Complex.I * (oddMean t : ℂ) * (θ : ℂ) -
      ((oddVar t : ℂ) / 2) * (θ : ℂ) ^ 2) := rfl

/-- Gaussian characteristic function $\gamma_t^*(\vartheta) = \exp(-\frac{v_t}{2}\vartheta^2)$
(`Block_occurences.tex`, line 928). -/
noncomputable def charFunApprox (t : ℕ) (θ : ℝ) : ℂ :=
  Complex.exp (-((recVar t : ℂ) / 2) * (θ : ℂ) ^ 2)

lemma charFunApprox_def (t : ℕ) (θ : ℝ) :
    charFunApprox t θ = Complex.exp (-((recVar t : ℂ) / 2) * (θ : ℂ) ^ 2) := rfl

/-- Approximation error $\widetilde{\alpha}_t(\vartheta) = \alpha_t(\vartheta) -
\alpha_t^*(\vartheta)$ (`Block_occurences.tex`, line 953). -/
noncomputable def evenCharFunErr (t : ℕ) (θ : ℝ) : ℂ :=
  evenCharFun t θ - evenCharFunApprox t θ

lemma evenCharFunErr_def (t : ℕ) (θ : ℝ) :
    evenCharFunErr t θ = evenCharFun t θ - evenCharFunApprox t θ := rfl

/-- Approximation error $\widetilde{\beta}_t(\vartheta) = \beta_t(\vartheta) -
\beta_t^*(\vartheta)$ (`Block_occurences.tex`, line 954). -/
noncomputable def oddCharFunErr (t : ℕ) (θ : ℝ) : ℂ :=
  oddCharFun t θ - oddCharFunApprox t θ

lemma oddCharFunErr_def (t : ℕ) (θ : ℝ) :
    oddCharFunErr t θ = oddCharFun t θ - oddCharFunApprox t θ := rfl

/-- Approximation error $\widetilde{\gamma}_t(\vartheta) = \gamma_t(\vartheta) -
\gamma_t^*(\vartheta)$ (`Block_occurences.tex`, line 938). -/
noncomputable def charFunErr (t : ℕ) (θ : ℝ) : ℂ :=
  charFun t θ - charFunApprox t θ

lemma charFunErr_def (t : ℕ) (θ : ℝ) :
    charFunErr t θ = charFun t θ - charFunApprox t θ := rfl

/-- Gaussian vector approximation $S_t^*(\vartheta)$ (`Block_occurences.tex`, line 961). -/
noncomputable def charVecApprox (t : ℕ) (θ : ℝ) : Fin 6 → ℂ :=
  ![evenCharFunApprox (2 * t) θ, oddCharFunApprox (2 * t) θ,
    evenCharFunApprox (2 * t + 1) θ, oddCharFunApprox (2 * t + 1) θ,
    evenCharFunApprox (2 * t + 2) θ, oddCharFunApprox (2 * t + 2) θ]

lemma charVecApprox_def (t : ℕ) (θ : ℝ) :
    charVecApprox t θ =
      ![evenCharFunApprox (2 * t) θ, oddCharFunApprox (2 * t) θ,
        evenCharFunApprox (2 * t + 1) θ, oddCharFunApprox (2 * t + 1) θ,
        evenCharFunApprox (2 * t + 2) θ, oddCharFunApprox (2 * t + 2) θ] := rfl

/-- Vector error $\widetilde{S}_t(\vartheta) = S_t(\vartheta) - S_t^*(\vartheta)$
(`Block_occurences.tex`, line 984). -/
noncomputable def charVecErr (t : ℕ) (θ : ℝ) : Fin 6 → ℂ :=
  charVec t θ - charVecApprox t θ

lemma charVecErr_apply (t : ℕ) (θ : ℝ) (i : Fin 6) :
    charVecErr t θ i = charVec t θ i - charVecApprox t θ i := rfl

/-- Single-step defect $X_{2t}(\vartheta) = S_{2t}^*(\vartheta) - D_0(\vartheta) S_t^*(\vartheta)$
(`Block_occurences.tex`, line 1022). -/
noncomputable def singleStepDefectEven (t : ℕ) (θ : ℝ) : Fin 6 → ℂ :=
  charVecApprox (2 * t) θ - Matrix.mulVec (matD0 θ) (charVecApprox t θ)

lemma singleStepDefectEven_apply (t : ℕ) (θ : ℝ) (i : Fin 6) :
    singleStepDefectEven t θ i =
      charVecApprox (2 * t) θ i - Matrix.mulVec (matD0 θ) (charVecApprox t θ) i := rfl

/-- Single-step defect $X_{2t+1}(\vartheta) = S_{2t+1}^*(\vartheta) -
D_1(\vartheta) S_t^*(\vartheta)$ (`Block_occurences.tex`, line 1023). -/
noncomputable def singleStepDefectOdd (t : ℕ) (θ : ℝ) : Fin 6 → ℂ :=
  charVecApprox (2 * t + 1) θ - Matrix.mulVec (matD1 θ) (charVecApprox t θ)

lemma singleStepDefectOdd_apply (t : ℕ) (θ : ℝ) (i : Fin 6) :
    singleStepDefectOdd t θ i =
      charVecApprox (2 * t + 1) θ i - Matrix.mulVec (matD1 θ) (charVecApprox t θ) i := rfl

/-- Sup norm $\|v\|_\infty = \max_{0 \le i < 6} \|v_i\|$ on $\mathbb{C}^6$. -/
noncomputable def vecSupNorm (v : Fin 6 → ℂ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖v i‖)

@[simp]
lemma vecSupNorm_zero : vecSupNorm 0 = 0 := by
  simp [vecSupNorm]

lemma norm_apply_le_vecSupNorm (v : Fin 6 → ℂ) (i : Fin 6) : ‖v i‖ ≤ vecSupNorm v :=
  Finset.le_sup' (fun j ↦ ‖v j‖) (Finset.mem_univ i)

lemma vecSupNorm_nonneg (v : Fin 6 → ℂ) : 0 ≤ vecSupNorm v :=
  (norm_nonneg (v 0)).trans (norm_apply_le_vecSupNorm v 0)

lemma vecSupNorm_le_iff {v : Fin 6 → ℂ} {B : ℝ} :
    vecSupNorm v ≤ B ↔ ∀ i : Fin 6, ‖v i‖ ≤ B := by
  simp [vecSupNorm]

lemma vecSupNorm_add_le (u v : Fin 6 → ℂ) :
    vecSupNorm (u + v) ≤ vecSupNorm u + vecSupNorm v := by
  rw [vecSupNorm_le_iff]
  intro i
  calc ‖(u + v) i‖ = ‖u i + v i‖ := rfl
    _ ≤ ‖u i‖ + ‖v i‖ := norm_add_le _ _
    _ ≤ vecSupNorm u + vecSupNorm v :=
        add_le_add (norm_apply_le_vecSupNorm u i) (norm_apply_le_vecSupNorm v i)

lemma vecSupNorm_sub_le (u v : Fin 6 → ℂ) :
    vecSupNorm (u - v) ≤ vecSupNorm u + vecSupNorm v := by
  rw [vecSupNorm_le_iff]
  intro i
  calc ‖(u - v) i‖ = ‖u i - v i‖ := rfl
    _ ≤ ‖u i‖ + ‖v i‖ := norm_sub_le _ _
    _ ≤ vecSupNorm u + vecSupNorm v :=
        add_le_add (norm_apply_le_vecSupNorm u i) (norm_apply_le_vecSupNorm v i)

/-! ### Nonnegativity of variances and unit norm bounds for approximations -/

lemma evenVar_nonneg (t : ℕ) : 0 ≤ evenVar t := by
  rw [evenVar_def]
  exact tsum_nonneg fun k ↦ mul_nonneg (sq_nonneg _) (evenDiffDensity_nonneg t k)

lemma oddVar_nonneg (t : ℕ) : 0 ≤ oddVar t := by
  rw [oddVar_def]
  exact tsum_nonneg fun k ↦ mul_nonneg (sq_nonneg _) (oddDiffDensity_nonneg t k)

lemma recVar_nonneg (t : ℕ) : 0 ≤ recVar t := by
  have h := (recVar_bounds t).1
  have hnn : (0 : ℝ) ≤ (3 / 4 : ℝ) * (blockCount01 t : ℝ) := by positivity
  linarith

lemma norm_evenCharFunApprox_le_one (t : ℕ) (θ : ℝ) : ‖evenCharFunApprox t θ‖ ≤ 1 := by
  unfold evenCharFunApprox
  rw [Complex.norm_exp]
  have hre : (Complex.I * (evenMean t : ℂ) * (θ : ℂ) -
      ((evenVar t : ℂ) / 2) * (θ : ℂ) ^ 2).re = -(evenVar t / 2 * θ ^ 2) := by
    simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, sq]
  rw [hre, Real.exp_le_one_iff]
  have hv := evenVar_nonneg t
  have hsq : 0 ≤ θ ^ 2 := sq_nonneg θ
  nlinarith

lemma norm_oddCharFunApprox_le_one (t : ℕ) (θ : ℝ) : ‖oddCharFunApprox t θ‖ ≤ 1 := by
  unfold oddCharFunApprox
  rw [Complex.norm_exp]
  have hre : (Complex.I * (oddMean t : ℂ) * (θ : ℂ) -
      ((oddVar t : ℂ) / 2) * (θ : ℂ) ^ 2).re = -(oddVar t / 2 * θ ^ 2) := by
    simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, sq]
  rw [hre, Real.exp_le_one_iff]
  have hv := oddVar_nonneg t
  have hsq : 0 ≤ θ ^ 2 := sq_nonneg θ
  nlinarith

lemma norm_charFunApprox_le_one (t : ℕ) (θ : ℝ) : ‖charFunApprox t θ‖ ≤ 1 := by
  unfold charFunApprox
  rw [Complex.norm_exp]
  have hre : (-((recVar t : ℂ) / 2) * (θ : ℂ) ^ 2).re = -(recVar t / 2 * θ ^ 2) := by
    simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, sq]
  rw [hre, Real.exp_le_one_iff]
  have hv := recVar_nonneg t
  have hsq : 0 ≤ θ ^ 2 := sq_nonneg θ
  nlinarith

/-! ### Cubic Taylor remainder bounds and Lemma `\ref{lem:single_step}` -/

private lemma norm_cexp_sub_quad_le {z : ℂ} (hz : ‖z‖ ≤ 500) :
    ‖Complex.exp z - (1 + z + z ^ 2 / 2)‖ ≤ 10 ^ 240 * ‖z‖ ^ 3 := by
  by_cases hsmall : ‖z‖ ≤ 2
  · have hx : ‖z‖ / (3 : ℕ).succ ≤ 1 / 2 := by norm_num; linarith
    have hb := Complex.exp_bound' (x := z) (n := 3) hx
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hb
    simp only [Nat.factorial_zero, Nat.cast_one, pow_zero, div_one, Nat.factorial_one, pow_one,
      Nat.factorial_two, Nat.cast_ofNat] at hb
    have hfact : (3 : ℕ).factorial = 6 := by decide
    rw [hfact] at hb
    simp only [Nat.cast_ofNat] at hb
    have hnn : 0 ≤ ‖z‖ ^ 3 := pow_nonneg (norm_nonneg z) 3
    have hb' : ‖Complex.exp z - (1 + z + z ^ 2 / 2)‖ ≤ ‖z‖ ^ 3 / 6 * 2 := by
      simpa [add_assoc] using hb
    nlinarith
  · push Not at hsmall
    have hexp : ‖Complex.exp z‖ ≤ Real.exp 500 := by
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.mpr ((Complex.re_le_norm z).trans hz)
    have h1 : ‖Complex.exp z - (1 + z + z ^ 2 / 2)‖ ≤
        Real.exp 500 + 1 + 500 + 500 ^ 2 / 2 := by
      have htri1 : ‖Complex.exp z - (1 + z + z ^ 2 / 2)‖ ≤
          ‖Complex.exp z‖ + ‖1 + z + z ^ 2 / 2‖ := norm_sub_le _ _
      have htri2 : ‖(1 : ℂ) + z + z ^ 2 / 2‖ ≤ ‖(1 : ℂ) + z‖ + ‖z ^ 2 / 2‖ :=
        norm_add_le _ _
      have htri3 : ‖(1 : ℂ) + z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_add_le _ _
      have hdiv2 : ‖z ^ 2 / 2‖ = ‖z‖ ^ 2 / 2 := by
        simp only [norm_div, Complex.norm_ofNat, norm_pow]
      rw [norm_one] at htri3
      have hsq : ‖z‖ ^ 2 ≤ 500 ^ 2 := by nlinarith [norm_nonneg z]
      linarith
    have hsq2 : 4 ≤ ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have hcube : 8 ≤ ‖z‖ ^ 3 := by nlinarith [norm_nonneg z]
    have hexp1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have h3pow : (3 : ℝ) ^ 25 ≤ 10 ^ 12 := by norm_num
    have hexp_bound : Real.exp 500 ≤ 10 ^ 240 := by
      calc Real.exp 500 = (Real.exp 1) ^ 500 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ (3 : ℝ) ^ 500 := pow_le_pow_left₀ (Real.exp_nonneg 1) hexp1 500
        _ = ((3 : ℝ) ^ 25) ^ 20 := by rw [← pow_mul]
        _ ≤ ((10 : ℝ) ^ 12) ^ 20 := pow_le_pow_left₀ (by positivity) h3pow 20
        _ = 10 ^ 240 := by norm_num
    nlinarith

private lemma norm_two_exp_sub_exp_sub_exp_le
    {a0 a1 a2 b0 b1 b2 θ : ℝ}
    (ha0 : |a0| ≤ 2) (ha1 : |a1| ≤ 2) (ha2 : |a2| ≤ 2)
    (hb0 : |b0| ≤ 30) (hb1 : |b1| ≤ 30) (hb2 : |b2| ≤ 30)
    (hlin : 2 * a0 = a1 + a2)
    (hquad : 2 * (a0 ^ 2 + 2 * b0) = (a1 ^ 2 + 2 * b1) + (a2 ^ 2 + 2 * b2))
    (hθ : |θ| ≤ Real.pi) :
    ‖2 * Complex.exp (Complex.I * (a0 : ℂ) * (θ : ℂ) - (b0 : ℂ) * (θ : ℂ) ^ 2) -
      Complex.exp (Complex.I * (a1 : ℂ) * (θ : ℂ) - (b1 : ℂ) * (θ : ℂ) ^ 2) -
      Complex.exp (Complex.I * (a2 : ℂ) * (θ : ℂ) - (b2 : ℂ) * (θ : ℂ) ^ 2)‖ ≤
      10 ^ 250 * |θ| ^ 3 := by
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have hθ4 : |θ| ≤ 4 := hθ.trans (le_of_lt hpi)
  have hθ_nn : 0 ≤ |θ| := abs_nonneg θ
  have hθ2_le : θ ^ 2 ≤ 4 * |θ| := by
    calc θ ^ 2 = |θ| * |θ| := by rw [← sq_abs, sq]
      _ ≤ 4 * |θ| := mul_le_mul_of_nonneg_right hθ4 hθ_nn
  have hθ4_le : |θ| ^ 4 ≤ 4 * |θ| ^ 3 := by
    calc |θ| ^ 4 = |θ| * |θ| ^ 3 := by ring
      _ ≤ 4 * |θ| ^ 3 := mul_le_mul_of_nonneg_right hθ4 (pow_nonneg hθ_nn 3)
  let u : ℝ → ℝ → ℂ := fun a b ↦
    Complex.I * (a : ℂ) * (θ : ℂ) - (b : ℂ) * (θ : ℂ) ^ 2
  have hu_norm : ∀ a b : ℝ, |a| ≤ 2 → |b| ≤ 30 → ‖u a b‖ ≤ 122 * |θ| := by
    intro a b ha hb
    dsimp only [u]
    calc ‖Complex.I * (a : ℂ) * (θ : ℂ) - (b : ℂ) * (θ : ℂ) ^ 2‖
        ≤ ‖Complex.I * (a : ℂ) * (θ : ℂ)‖ + ‖(b : ℂ) * (θ : ℂ) ^ 2‖ := norm_sub_le _ _
      _ = |a| * |θ| + |b| * θ ^ 2 := by
          simp [Complex.norm_real, sq_abs]
      _ ≤ 2 * |θ| + 30 * (4 * |θ|) := by
          gcongr
      _ = 122 * |θ| := by ring
  have hu_le500 : ∀ a b : ℝ, |a| ≤ 2 → |b| ≤ 30 → ‖u a b‖ ≤ 500 := by
    intro a b ha hb
    have h1 := hu_norm a b ha hb
    linarith
  have hrem : ∀ a b : ℝ, |a| ≤ 2 → |b| ≤ 30 →
      ‖Complex.exp (u a b) - (1 + u a b + (u a b) ^ 2 / 2)‖ ≤
        10 ^ 240 * (122 ^ 3) * |θ| ^ 3 := by
    intro a b ha hb
    have h1 := norm_cexp_sub_quad_le (hu_le500 a b ha hb)
    have h2 := hu_norm a b ha hb
    have h3 : ‖u a b‖ ^ 3 ≤ (122 * |θ|) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) h2 3
    calc ‖Complex.exp (u a b) - (1 + u a b + (u a b) ^ 2 / 2)‖
        ≤ 10 ^ 240 * ‖u a b‖ ^ 3 := h1
      _ ≤ 10 ^ 240 * (122 * |θ|) ^ 3 := by gcongr
      _ = 10 ^ 240 * 122 ^ 3 * |θ| ^ 3 := by ring
  let q : ℝ → ℝ → ℂ := fun a b ↦ 1 + u a b + (u a b) ^ 2 / 2
  have hlinC : (2 : ℂ) * a0 = (a1 : ℂ) + (a2 : ℂ) := by exact_mod_cast hlin
  have hquadC : (2 : ℂ) * ((a0 : ℂ) ^ 2 + 2 * (b0 : ℂ)) =
      ((a1 : ℂ) ^ 2 + 2 * (b1 : ℂ)) + ((a2 : ℂ) ^ 2 + 2 * (b2 : ℂ)) := by
    exact_mod_cast hquad
  have hq_diff : 2 * q a0 b0 - q a1 b1 - q a2 b2 =
      (Complex.I * (-2 * (a0 : ℂ) * (b0 : ℂ) + (a1 : ℂ) * (b1 : ℂ) + (a2 : ℂ) * (b2 : ℂ))) *
        (θ : ℂ) ^ 3 +
      ((b0 : ℂ) ^ 2 - (b1 : ℂ) ^ 2 / 2 - (b2 : ℂ) ^ 2 / 2) * (θ : ℂ) ^ 4 := by
    dsimp only [q, u]
    calc 2 * (1 + (Complex.I * ↑a0 * ↑θ - ↑b0 * ↑θ ^ 2) +
            (Complex.I * ↑a0 * ↑θ - ↑b0 * ↑θ ^ 2) ^ 2 / 2) -
          (1 + (Complex.I * ↑a1 * ↑θ - ↑b1 * ↑θ ^ 2) +
            (Complex.I * ↑a1 * ↑θ - ↑b1 * ↑θ ^ 2) ^ 2 / 2) -
          (1 + (Complex.I * ↑a2 * ↑θ - ↑b2 * ↑θ ^ 2) +
            (Complex.I * ↑a2 * ↑θ - ↑b2 * ↑θ ^ 2) ^ 2 / 2)
        = Complex.I * (2 * ↑a0 - ↑a1 - ↑a2) * ↑θ -
            (2 * (↑a0 ^ 2 + 2 * ↑b0) - (↑a1 ^ 2 + 2 * ↑b1) - (↑a2 ^ 2 + 2 * ↑b2)) *
              (↑θ ^ 2 / 2) +
            (Complex.I * (-2 * ↑a0 * ↑b0 + ↑a1 * ↑b1 + ↑a2 * ↑b2)) * ↑θ ^ 3 +
            (↑b0 ^ 2 - ↑b1 ^ 2 / 2 - ↑b2 ^ 2 / 2) * ↑θ ^ 4 := by
          ring_nf; rw [Complex.I_sq]; ring
      _ = (Complex.I * (-2 * ↑a0 * ↑b0 + ↑a1 * ↑b1 + ↑a2 * ↑b2)) * ↑θ ^ 3 +
            (↑b0 ^ 2 - ↑b1 ^ 2 / 2 - ↑b2 ^ 2 / 2) * ↑θ ^ 4 := by
          rw [hlinC, hquadC]; ring
  have hq_norm : ‖2 * q a0 b0 - q a1 b1 - q a2 b2‖ ≤ 10000 * |θ| ^ 3 := by
    rw [hq_diff]
    have hcoeff1 : ‖Complex.I * (-2 * (a0 : ℂ) * (b0 : ℂ) + (a1 : ℂ) * (b1 : ℂ) +
        (a2 : ℂ) * (b2 : ℂ))‖ ≤ 240 := by
      rw [norm_mul, Complex.norm_I, one_mul]
      have ht1 := norm_add_le (-2 * (a0 : ℂ) * (b0 : ℂ) + (a1 : ℂ) * (b1 : ℂ))
        ((a2 : ℂ) * (b2 : ℂ))
      have ht2 := norm_add_le (-2 * (a0 : ℂ) * (b0 : ℂ)) ((a1 : ℂ) * (b1 : ℂ))
      have hnorm : ‖-2 * (a0 : ℂ) * (b0 : ℂ)‖ + ‖(a1 : ℂ) * (b1 : ℂ)‖ +
          ‖(a2 : ℂ) * (b2 : ℂ)‖ = 2 * |a0| * |b0| + |a1| * |b1| + |a2| * |b2| := by
        simp [Complex.norm_real]
      have hbd : 2 * |a0| * |b0| + |a1| * |b1| + |a2| * |b2| ≤ 240 := by
        calc 2 * |a0| * |b0| + |a1| * |b1| + |a2| * |b2|
            ≤ 2 * 2 * 30 + 2 * 30 + 2 * 30 := by gcongr
          _ = 240 := by norm_num
      linarith
    have hcoeff2 : ‖(b0 : ℂ) ^ 2 - (b1 : ℂ) ^ 2 / 2 - (b2 : ℂ) ^ 2 / 2‖ ≤ 1800 := by
      have ht1 := norm_sub_le ((b0 : ℂ) ^ 2 - (b1 : ℂ) ^ 2 / 2) ((b2 : ℂ) ^ 2 / 2)
      have ht2 := norm_sub_le ((b0 : ℂ) ^ 2) ((b1 : ℂ) ^ 2 / 2)
      have hnorm : ‖(b0 : ℂ) ^ 2‖ + ‖(b1 : ℂ) ^ 2 / 2‖ + ‖(b2 : ℂ) ^ 2 / 2‖ =
          |b0| ^ 2 + |b1| ^ 2 / 2 + |b2| ^ 2 / 2 := by
        simp [Complex.norm_real]
      have hbd : |b0| ^ 2 + |b1| ^ 2 / 2 + |b2| ^ 2 / 2 ≤ 1800 := by
        calc |b0| ^ 2 + |b1| ^ 2 / 2 + |b2| ^ 2 / 2
            ≤ 30 ^ 2 + 30 ^ 2 / 2 + 30 ^ 2 / 2 := by gcongr
          _ = 1800 := by norm_num
      linarith
    calc ‖(Complex.I * (-2 * ↑a0 * ↑b0 + ↑a1 * ↑b1 + ↑a2 * ↑b2)) * ↑θ ^ 3 +
          (↑b0 ^ 2 - ↑b1 ^ 2 / 2 - ↑b2 ^ 2 / 2) * ↑θ ^ 4‖
        ≤ ‖(Complex.I * (-2 * (a0 : ℂ) * (b0 : ℂ) + (a1 : ℂ) * (b1 : ℂ) +
            (a2 : ℂ) * (b2 : ℂ))) * (θ : ℂ) ^ 3‖ +
          ‖((b0 : ℂ) ^ 2 - (b1 : ℂ) ^ 2 / 2 - (b2 : ℂ) ^ 2 / 2) * (θ : ℂ) ^ 4‖ :=
          norm_add_le _ _
      _ = ‖Complex.I * (-2 * (a0 : ℂ) * (b0 : ℂ) + (a1 : ℂ) * (b1 : ℂ) +
            (a2 : ℂ) * (b2 : ℂ))‖ * |θ| ^ 3 +
          ‖(b0 : ℂ) ^ 2 - (b1 : ℂ) ^ 2 / 2 - (b2 : ℂ) ^ 2 / 2‖ * |θ| ^ 4 := by
          simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 240 * |θ| ^ 3 + 1800 * (4 * |θ| ^ 3) := by gcongr
      _ ≤ 10000 * |θ| ^ 3 := by linarith [pow_nonneg hθ_nn 3]
  have hdecomp : 2 * Complex.exp (u a0 b0) - Complex.exp (u a1 b1) - Complex.exp (u a2 b2) =
      2 * (Complex.exp (u a0 b0) - q a0 b0) - (Complex.exp (u a1 b1) - q a1 b1) -
        (Complex.exp (u a2 b2) - q a2 b2) + (2 * q a0 b0 - q a1 b1 - q a2 b2) := by ring
  change ‖2 * Complex.exp (u a0 b0) - Complex.exp (u a1 b1) - Complex.exp (u a2 b2)‖ ≤ _
  rw [hdecomp]
  have hr0 := hrem a0 b0 ha0 hb0
  have hr1 := hrem a1 b1 ha1 hb1
  have hr2 := hrem a2 b2 ha2 hb2
  have ht1 := norm_add_le (2 * (Complex.exp (u a0 b0) - q a0 b0) -
    (Complex.exp (u a1 b1) - q a1 b1) - (Complex.exp (u a2 b2) - q a2 b2))
    (2 * q a0 b0 - q a1 b1 - q a2 b2)
  have ht2 := norm_sub_le (2 * (Complex.exp (u a0 b0) - q a0 b0) -
    (Complex.exp (u a1 b1) - q a1 b1)) (Complex.exp (u a2 b2) - q a2 b2)
  have ht3 := norm_sub_le (2 * (Complex.exp (u a0 b0) - q a0 b0))
    (Complex.exp (u a1 b1) - q a1 b1)
  have h2norm : ‖(2 : ℂ) * (Complex.exp (u a0 b0) - q a0 b0)‖ =
      2 * ‖Complex.exp (u a0 b0) - q a0 b0‖ := by simp
  have hconst : 4 * (10 ^ 240 * (122 ^ 3 : ℝ)) + 10000 ≤ 10 ^ 250 := by norm_num
  calc ‖2 * (Complex.exp (u a0 b0) - q a0 b0) - (Complex.exp (u a1 b1) - q a1 b1) -
          (Complex.exp (u a2 b2) - q a2 b2) + (2 * q a0 b0 - q a1 b1 - q a2 b2)‖
      ≤ 2 * ‖Complex.exp (u a0 b0) - q a0 b0‖ + ‖Complex.exp (u a1 b1) - q a1 b1‖ +
          ‖Complex.exp (u a2 b2) - q a2 b2‖ + ‖2 * q a0 b0 - q a1 b1 - q a2 b2‖ := by
        linarith [ht1, ht2, ht3, h2norm]
    _ ≤ 2 * (10 ^ 240 * 122 ^ 3 * |θ| ^ 3) + (10 ^ 240 * 122 ^ 3 * |θ| ^ 3) +
          (10 ^ 240 * 122 ^ 3 * |θ| ^ 3) + 10000 * |θ| ^ 3 := by gcongr
    _ = (4 * (10 ^ 240 * (122 ^ 3 : ℝ)) + 10000) * |θ| ^ 3 := by ring
    _ ≤ 10 ^ 250 * |θ| ^ 3 := mul_le_mul_of_nonneg_right hconst (pow_nonneg hθ_nn 3)

private lemma norm_half_factor_two_exp_le {s : ℕ} {a0 a1 a2 b0 b1 b2 θ : ℝ}
    (ha0 : |a0| ≤ 2) (ha1 : |a1| ≤ 2) (ha2 : |a2| ≤ 2)
    (hb0 : |b0| ≤ 30) (hb1 : |b1| ≤ 30) (hb2 : |b2| ≤ 30)
    (hlin : 2 * a0 = a1 + a2)
    (hquad : 2 * (a0 ^ 2 + 2 * b0) = (a1 ^ 2 + 2 * b1) + (a2 ^ 2 + 2 * b2))
    (hθ : |θ| ≤ Real.pi) :
    ‖(evenCharFunApprox s θ / 2) *
      (2 * Complex.exp (Complex.I * (a0 : ℂ) * (θ : ℂ) - (b0 : ℂ) * (θ : ℂ) ^ 2) -
        Complex.exp (Complex.I * (a1 : ℂ) * (θ : ℂ) - (b1 : ℂ) * (θ : ℂ) ^ 2) -
        Complex.exp (Complex.I * (a2 : ℂ) * (θ : ℂ) - (b2 : ℂ) * (θ : ℂ) ^ 2))‖ ≤
      10 ^ 250 * |θ| ^ 3 := by
  rw [norm_mul, norm_div, Complex.norm_ofNat]
  have ha := norm_evenCharFunApprox_le_one s θ
  have hb := norm_two_exp_sub_exp_sub_exp_le ha0 ha1 ha2 hb0 hb1 hb2 hlin hquad hθ
  have hnn : 0 ≤ ‖2 * Complex.exp (Complex.I * ↑a0 * ↑θ - ↑b0 * ↑θ ^ 2) -
      Complex.exp (Complex.I * ↑a1 * ↑θ - ↑b1 * ↑θ ^ 2) -
      Complex.exp (Complex.I * ↑a2 * ↑θ - ↑b2 * ↑θ ^ 2)‖ := norm_nonneg _
  nlinarith

private lemma evenCharFunApprox_mul_exp_eq (s : ℕ) (a b θ : ℝ) :
    evenCharFunApprox s θ *
      Complex.exp (Complex.I * (a : ℂ) * (θ : ℂ) - (b : ℂ) * (θ : ℂ) ^ 2) =
      Complex.exp (Complex.I * ((evenMean s + a : ℝ) : ℂ) * (θ : ℂ) -
        (((evenVar s / 2 + b : ℝ) : ℂ)) * (θ : ℂ) ^ 2) := by
  unfold evenCharFunApprox
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma oddCharFunApprox_eq_evenCharFunApprox_mul (s : ℕ) (θ : ℝ) :
    oddCharFunApprox s θ =
      evenCharFunApprox s θ *
        Complex.exp (Complex.I * ((oddMean s - evenMean s : ℝ) : ℂ) * (θ : ℂ) -
          (((oddVar s - evenVar s) / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2) := by
  rw [evenCharFunApprox_mul_exp_eq]
  unfold oddCharFunApprox
  congr 1
  push_cast
  ring

private lemma expI_mul_evenCharFunApprox_eq (s : ℕ) (c θ : ℝ) :
    expI (c * θ) * evenCharFunApprox s θ =
      evenCharFunApprox s θ *
        Complex.exp (Complex.I * (c : ℂ) * (θ : ℂ) - ((0 : ℝ) : ℂ) * (θ : ℂ) ^ 2) := by
  rw [expI_def, mul_comm (Complex.exp _)]
  congr 1
  simp [Complex.ofReal_mul, mul_assoc]

private lemma expI_mul_oddCharFunApprox_eq (s : ℕ) (c θ : ℝ) :
    expI (c * θ) * oddCharFunApprox s θ =
      evenCharFunApprox s θ *
        Complex.exp (Complex.I * ((oddMean s - evenMean s + c : ℝ) : ℂ) * (θ : ℂ) -
          (((oddVar s - evenVar s) / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2) := by
  rw [oddCharFunApprox_eq_evenCharFunApprox_mul, ← mul_assoc, mul_comm (expI _), mul_assoc,
    expI_def, ← Complex.exp_add]
  congr 2
  simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub]
  ring

/-- Single-step defect bound $\|X_{2t}(\vartheta)\|_\infty \le C |\vartheta|^3$ and
$\|X_{2t+1}(\vartheta)\|_\infty \le C |\vartheta|^3$. -/
theorem exists_singleStepDefect_bound :
    ∃ C > 0, ∀ (t : ℕ) (θ : ℝ), |θ| ≤ Real.pi →
      vecSupNorm (singleStepDefectEven t θ) ≤ C * |θ| ^ 3 ∧
        vecSupNorm (singleStepDefectOdd t θ) ≤ C * |θ| ^ 3 := by
  refine ⟨10 ^ 250, by positivity, fun t θ hθ ↦ ?_⟩
  have hΔ : ∀ s : ℕ, |oddVar s - evenVar s| ≤ 48 := fun s ↦ by
    rw [abs_sub_comm]; exact abs_evenVar_sub_oddVar_le s
  obtain ⟨hm2a, hm2b, hm21a, hm21b⟩ := evenMean_and_oddMean_eq t
  obtain ⟨hm22a, hm22b, _, _⟩ := evenMean_and_oddMean_eq (t + 1)
  have h22 : 2 * (t + 1) = 2 * t + 2 := by omega
  rw [h22] at hm22a hm22b
  have hΔ2t : |oddVar (2 * t) - evenVar (2 * t)| ≤ 48 := hΔ (2 * t)
  have hΔ2t1 : |oddVar (2 * t + 1) - evenVar (2 * t + 1)| ≤ 48 := hΔ (2 * t + 1)
  have hΔ2t2 : |oddVar (2 * t + 2) - evenVar (2 * t + 2)| ≤ 48 := hΔ (2 * t + 2)
  have hcomp0 : ∀ r : ℕ,
      ‖evenCharFunApprox (4 * r) θ -
        (evenCharFunApprox (2 * r) θ + oddCharFunApprox (2 * r) θ) / 2‖ ≤ 10 ^ 250 * |θ| ^ 3 := by
    intro r
    obtain ⟨hmra, hmrb, _, _⟩ := evenMean_and_oddMean_eq r
    have hm4 : evenMean (4 * r) = 0 := by
      have h := (evenMean_and_oddMean_eq (2 * r)).1; rwa [show 2 * (2 * r) = 4 * r by omega] at h
    have hv4 : evenVar (4 * r) = (evenVar (2 * r) + oddVar (2 * r)) / 2 :=
      evenVar_four_mul_zero r
    have hΔr : |oddVar (2 * r) - evenVar (2 * r)| ≤ 48 := hΔ (2 * r)
    have hid : evenCharFunApprox (4 * r) θ -
        (evenCharFunApprox (2 * r) θ + oddCharFunApprox (2 * r) θ) / 2 =
        (evenCharFunApprox (2 * r) θ / 2) *
          (2 * Complex.exp (Complex.I * (0 : ℝ) * θ -
              ((oddVar (2 * r) - evenVar (2 * r)) / 4 : ℝ) * θ ^ 2) -
            Complex.exp (Complex.I * (0 : ℝ) * θ - (0 : ℝ) * θ ^ 2) -
            Complex.exp (Complex.I * (0 : ℝ) * θ -
              ((oddVar (2 * r) - evenVar (2 * r)) / 2 : ℝ) * θ ^ 2)) := by
      have h1 : evenCharFunApprox (4 * r) θ =
          evenCharFunApprox (2 * r) θ *
            Complex.exp (Complex.I * (0 : ℝ) * θ -
              ((oddVar (2 * r) - evenVar (2 * r)) / 4 : ℝ) * θ ^ 2) := by
        rw [evenCharFunApprox_mul_exp_eq]; unfold evenCharFunApprox
        congr 1; rw [hm4, hmra, hv4]; push_cast; ring
      have h2 := oddCharFunApprox_eq_evenCharFunApprox_mul (2 * r) θ
      rw [hmra, hmrb, sub_self] at h2
      rw [h1, h2]; simp only [Complex.ofReal_zero]; ring_nf; rw [Complex.exp_zero]; ring
    rw [hid]
    refine norm_half_factor_two_exp_le (by norm_num) (by norm_num) (by norm_num)
      ?_ (by norm_num) ?_ (by ring) (by ring) hθ
    · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith
    · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have hcomp1 : ∀ r : ℕ,
      ‖oddCharFunApprox (4 * r) θ -
        (evenCharFunApprox (2 * r) θ + oddCharFunApprox (2 * r) θ) / 2‖ ≤ 10 ^ 250 * |θ| ^ 3 := by
    intro r
    have heq : oddCharFunApprox (4 * r) θ = evenCharFunApprox (4 * r) θ := by
      unfold oddCharFunApprox evenCharFunApprox
      have hm4a : evenMean (4 * r) = 0 := by
        have h := (evenMean_and_oddMean_eq (2 * r)).1; rwa [show 2 * (2 * r) = 4 * r by omega] at h
      have hm4b : oddMean (4 * r) = 0 := by
        have h := (evenMean_and_oddMean_eq (2 * r)).2.1
        rwa [show 2 * (2 * r) = 4 * r by omega] at h
      rw [hm4a, hm4b, evenVar_four_mul_zero, oddVar_four_mul_zero]
    rw [heq]; exact hcomp0 r
  have hcomp4 : ‖evenCharFunApprox (4 * t + 2) θ -
      (evenCharFunApprox (2 * t + 1) θ + oddCharFunApprox (2 * t + 1) θ) / 2‖ ≤
      10 ^ 250 * |θ| ^ 3 := by
    have hm4 : evenMean (4 * t + 2) = 0 := by
      have h := (evenMean_and_oddMean_eq (2 * t + 1)).1
      rwa [show 2 * (2 * t + 1) = 4 * t + 2 by omega] at h
    have hv4 := evenVar_four_mul_two t
    have hid : evenCharFunApprox (4 * t + 2) θ -
        (evenCharFunApprox (2 * t + 1) θ + oddCharFunApprox (2 * t + 1) θ) / 2 =
        (evenCharFunApprox (2 * t + 1) θ / 2) *
          (2 * Complex.exp (Complex.I * (-1 / 2 : ℝ) * θ -
              ((2 * (oddVar (2 * t + 1) - evenVar (2 * t + 1)) + 1) / 8 : ℝ) * θ ^ 2) -
            Complex.exp (Complex.I * (0 : ℝ) * θ - (0 : ℝ) * θ ^ 2) -
            Complex.exp (Complex.I * (-1 : ℝ) * θ -
              ((oddVar (2 * t + 1) - evenVar (2 * t + 1)) / 2 : ℝ) * θ ^ 2)) := by
      have h1 : evenCharFunApprox (4 * t + 2) θ =
          evenCharFunApprox (2 * t + 1) θ *
            Complex.exp (Complex.I * (-1 / 2 : ℝ) * θ -
              ((2 * (oddVar (2 * t + 1) - evenVar (2 * t + 1)) + 1) / 8 : ℝ) * θ ^ 2) := by
        rw [evenCharFunApprox_mul_exp_eq]; unfold evenCharFunApprox
        congr 1; rw [hm4, hm21a, hv4]; push_cast; ring
      have h2 := oddCharFunApprox_eq_evenCharFunApprox_mul (2 * t + 1) θ
      have hmd : oddMean (2 * t + 1) - evenMean (2 * t + 1) = -1 := by linarith
      rw [hmd] at h2
      rw [h1, h2]; simp only [Complex.ofReal_zero]; ring_nf; rw [Complex.exp_zero]; ring
    rw [hid]
    refine norm_half_factor_two_exp_le (by norm_num) (by norm_num) (by norm_num)
      ?_ (by norm_num) ?_ (by ring) (by ring) hθ
    · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      have := abs_add_le (2 * (oddVar (2 * t + 1) - evenVar (2 * t + 1))) 1
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (by norm_num : (0 : ℝ) < 1)] at this
      linarith
    · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have hcomp5 : ‖oddCharFunApprox (4 * t + 2) θ -
      (expI θ * evenCharFunApprox (2 * t + 1) θ +
        expI (-θ) * oddCharFunApprox (2 * t + 1) θ) / 2‖ ≤ 10 ^ 250 * |θ| ^ 3 := by
    have hm4 : oddMean (4 * t + 2) = 0 := by
      have h := (evenMean_and_oddMean_eq (2 * t + 1)).2.1
      rwa [show 2 * (2 * t + 1) = 4 * t + 2 by omega] at h
    have hv4 := oddVar_four_mul_two t
    have hid : oddCharFunApprox (4 * t + 2) θ -
        (expI θ * evenCharFunApprox (2 * t + 1) θ +
          expI (-θ) * oddCharFunApprox (2 * t + 1) θ) / 2 =
        (evenCharFunApprox (2 * t + 1) θ / 2) *
          (2 * Complex.exp (Complex.I * (-1 / 2 : ℝ) * θ -
              ((2 * (oddVar (2 * t + 1) - evenVar (2 * t + 1)) + 9) / 8 : ℝ) * θ ^ 2) -
            Complex.exp (Complex.I * (1 : ℝ) * θ - (0 : ℝ) * θ ^ 2) -
            Complex.exp (Complex.I * (-2 : ℝ) * θ -
              ((oddVar (2 * t + 1) - evenVar (2 * t + 1)) / 2 : ℝ) * θ ^ 2)) := by
      have h1 : oddCharFunApprox (4 * t + 2) θ =
          evenCharFunApprox (2 * t + 1) θ *
            Complex.exp (Complex.I * (-1 / 2 : ℝ) * θ -
              ((2 * (oddVar (2 * t + 1) - evenVar (2 * t + 1)) + 9) / 8 : ℝ) * θ ^ 2) := by
        rw [evenCharFunApprox_mul_exp_eq]; unfold oddCharFunApprox
        congr 1; rw [hm4, hm21a, hv4]; push_cast; ring
      have he1 : expI θ * evenCharFunApprox (2 * t + 1) θ =
          evenCharFunApprox (2 * t + 1) θ *
            Complex.exp (Complex.I * (1 : ℝ) * θ - (0 : ℝ) * θ ^ 2) := by
        simpa using expI_mul_evenCharFunApprox_eq (2 * t + 1) 1 θ
      have he2 : expI (-θ) * oddCharFunApprox (2 * t + 1) θ =
          evenCharFunApprox (2 * t + 1) θ *
            Complex.exp (Complex.I * (-2 : ℝ) * θ -
              ((oddVar (2 * t + 1) - evenVar (2 * t + 1)) / 2 : ℝ) * θ ^ 2) := by
        have h := expI_mul_oddCharFunApprox_eq (2 * t + 1) (-1) θ
        have hmd : oddMean (2 * t + 1) - evenMean (2 * t + 1) + -1 = -2 := by linarith
        rw [hmd] at h
        simpa using h
      rw [h1, he1, he2]; simp only [Complex.ofReal_zero]; ring
    rw [hid]
    refine norm_half_factor_two_exp_le (by norm_num) (by norm_num) (by norm_num)
      ?_ (by norm_num) ?_ (by ring) (by ring) hθ
    · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      have := abs_add_le (2 * (oddVar (2 * t + 1) - evenVar (2 * t + 1))) 9
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (by norm_num : (0 : ℝ) < 9)] at this
      linarith
    · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have hD0_mul := matD0_mulVec θ
  have hD1_mul := matD1_mulVec θ
  constructor
  · rw [vecSupNorm_le_iff]
    intro i
    have h0 : 2 * (2 * t) = 4 * t := by omega
    have h1 : 2 * (2 * t) + 1 = 4 * t + 1 := by omega
    have h2 : 2 * (2 * t) + 2 = 4 * t + 2 := by omega
    have hdef : singleStepDefectEven t θ =
        ![evenCharFunApprox (4 * t) θ -
            (evenCharFunApprox (2 * t) θ + oddCharFunApprox (2 * t) θ) / 2,
          oddCharFunApprox (4 * t) θ -
            (evenCharFunApprox (2 * t) θ + oddCharFunApprox (2 * t) θ) / 2,
          evenCharFunApprox (4 * t + 1) θ -
            (evenCharFunApprox (2 * t) θ + expI θ * oddCharFunApprox (2 * t) θ) / 2,
          oddCharFunApprox (4 * t + 1) θ -
            (evenCharFunApprox (2 * t + 1) θ + expI (-θ) * oddCharFunApprox (2 * t + 1) θ) / 2,
          evenCharFunApprox (4 * t + 2) θ -
            (evenCharFunApprox (2 * t + 1) θ + oddCharFunApprox (2 * t + 1) θ) / 2,
          oddCharFunApprox (4 * t + 2) θ -
            (expI θ * evenCharFunApprox (2 * t + 1) θ +
              expI (-θ) * oddCharFunApprox (2 * t + 1) θ) / 2] := by
      ext j; fin_cases j <;>
        simp [singleStepDefectEven, hD0_mul, charVecApprox, h0]
    rw [hdef]
    fin_cases i
    · exact hcomp0 t
    · exact hcomp1 t
    · -- row 2: α*_{4t+1} - (α*_{2t} + e(θ) β*_{2t})/2
      have hm4 : evenMean (4 * t + 1) = 1 / 2 := by
        have h := (evenMean_and_oddMean_eq (2 * t)).2.2.1
        rwa [show 2 * (2 * t) + 1 = 4 * t + 1 by omega] at h
      have hv4 := evenVar_four_mul_one t
      have hid : evenCharFunApprox (4 * t + 1) θ -
          (evenCharFunApprox (2 * t) θ + expI θ * oddCharFunApprox (2 * t) θ) / 2 =
          (evenCharFunApprox (2 * t) θ / 2) *
            (2 * Complex.exp (Complex.I * (1 / 2 : ℝ) * θ -
                ((2 * (oddVar (2 * t) - evenVar (2 * t)) + 1) / 8 : ℝ) * θ ^ 2) -
              Complex.exp (Complex.I * (0 : ℝ) * θ - (0 : ℝ) * θ ^ 2) -
              Complex.exp (Complex.I * (1 : ℝ) * θ -
                ((oddVar (2 * t) - evenVar (2 * t)) / 2 : ℝ) * θ ^ 2)) := by
        have h1 : evenCharFunApprox (4 * t + 1) θ =
            evenCharFunApprox (2 * t) θ *
              Complex.exp (Complex.I * (1 / 2 : ℝ) * θ -
                ((2 * (oddVar (2 * t) - evenVar (2 * t)) + 1) / 8 : ℝ) * θ ^ 2) := by
          rw [evenCharFunApprox_mul_exp_eq]; unfold evenCharFunApprox
          congr 1; rw [hm4, hm2a, hv4]; push_cast; ring
        have h2 : expI θ * oddCharFunApprox (2 * t) θ =
            evenCharFunApprox (2 * t) θ *
              Complex.exp (Complex.I * (1 : ℝ) * θ -
                ((oddVar (2 * t) - evenVar (2 * t)) / 2 : ℝ) * θ ^ 2) := by
          have h := expI_mul_oddCharFunApprox_eq (2 * t) 1 θ
          have hmd : oddMean (2 * t) - evenMean (2 * t) + 1 = 1 := by linarith
          rw [hmd] at h; simpa using h
        rw [h1, h2]; simp only [Complex.ofReal_zero]; ring_nf; rw [Complex.exp_zero]; ring
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail]
      rw [hid]
      exact norm_half_factor_two_exp_le (by norm_num) (by norm_num) (by norm_num) (by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
        have := abs_add_le (2 * (oddVar (2 * t) - evenVar (2 * t))) 1
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos (by norm_num : (0 : ℝ) < 1)] at this
        linarith) (by norm_num)
        (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)
        (by ring) (by ring) hθ
    · -- row 3: β*_{4t+1} - (α*_{2t+1} + e(-θ) β*_{2t+1})/2
      have hm4 : oddMean (4 * t + 1) = -1 / 2 := by
        have h := (evenMean_and_oddMean_eq (2 * t)).2.2.2
        rwa [show 2 * (2 * t) + 1 = 4 * t + 1 by omega] at h
      have hv4 := oddVar_four_mul_one t
      have hid : oddCharFunApprox (4 * t + 1) θ -
          (evenCharFunApprox (2 * t + 1) θ + expI (-θ) * oddCharFunApprox (2 * t + 1) θ) / 2 =
          (evenCharFunApprox (2 * t + 1) θ / 2) *
            (2 * Complex.exp (Complex.I * (-1 : ℝ) * θ -
                (((oddVar (2 * t + 1) - evenVar (2 * t + 1)) + 2) / 4 : ℝ) * θ ^ 2) -
              Complex.exp (Complex.I * (0 : ℝ) * θ - (0 : ℝ) * θ ^ 2) -
              Complex.exp (Complex.I * (-2 : ℝ) * θ -
                ((oddVar (2 * t + 1) - evenVar (2 * t + 1)) / 2 : ℝ) * θ ^ 2)) := by
        have h1 : oddCharFunApprox (4 * t + 1) θ =
            evenCharFunApprox (2 * t + 1) θ *
              Complex.exp (Complex.I * (-1 : ℝ) * θ -
                (((oddVar (2 * t + 1) - evenVar (2 * t + 1)) + 2) / 4 : ℝ) * θ ^ 2) := by
          rw [evenCharFunApprox_mul_exp_eq]; unfold oddCharFunApprox
          congr 1; rw [hm4, hm21a, hv4]; push_cast; ring
        have h2 : expI (-θ) * oddCharFunApprox (2 * t + 1) θ =
            evenCharFunApprox (2 * t + 1) θ *
              Complex.exp (Complex.I * (-2 : ℝ) * θ -
                ((oddVar (2 * t + 1) - evenVar (2 * t + 1)) / 2 : ℝ) * θ ^ 2) := by
          have h := expI_mul_oddCharFunApprox_eq (2 * t + 1) (-1) θ
          have hmd : oddMean (2 * t + 1) - evenMean (2 * t + 1) + -1 = -2 := by linarith
          rw [hmd] at h; simpa using h
        rw [h1, h2]; simp only [Complex.ofReal_zero]; ring_nf; rw [Complex.exp_zero]; ring
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail]
      rw [hid]
      exact norm_half_factor_two_exp_le (by norm_num) (by norm_num) (by norm_num) (by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        have := abs_add_le (oddVar (2 * t + 1) - evenVar (2 * t + 1)) 2
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
        linarith) (by norm_num)
        (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)
        (by ring) (by ring) hθ
    · exact hcomp4
    · exact hcomp5
  · rw [vecSupNorm_le_iff]
    intro i
    have h0 : 2 * (2 * t + 1) = 4 * t + 2 := by omega
    have h1 : 2 * (2 * t + 1) + 1 = 4 * t + 3 := by omega
    have h2 : 2 * (2 * t + 1) + 2 = 4 * (t + 1) := by omega
    have hdef : singleStepDefectOdd t θ =
        ![evenCharFunApprox (4 * t + 2) θ -
            (evenCharFunApprox (2 * t + 1) θ + oddCharFunApprox (2 * t + 1) θ) / 2,
          oddCharFunApprox (4 * t + 2) θ -
            (expI θ * evenCharFunApprox (2 * t + 1) θ +
              expI (-θ) * oddCharFunApprox (2 * t + 1) θ) / 2,
          evenCharFunApprox (4 * t + 3) θ -
            (expI θ * evenCharFunApprox (2 * t + 1) θ + oddCharFunApprox (2 * t + 1) θ) / 2,
          oddCharFunApprox (4 * t + 3) θ -
            (evenCharFunApprox (2 * t + 2) θ + expI (-θ) * oddCharFunApprox (2 * t + 2) θ) / 2,
          evenCharFunApprox (4 * (t + 1)) θ -
            (evenCharFunApprox (2 * (t + 1)) θ + oddCharFunApprox (2 * (t + 1)) θ) / 2,
          oddCharFunApprox (4 * (t + 1)) θ -
            (evenCharFunApprox (2 * (t + 1)) θ + oddCharFunApprox (2 * (t + 1)) θ) / 2] := by
      ext j; fin_cases j <;>
        (simp only [singleStepDefectOdd, hD1_mul, charVecApprox, h0, Fin.isValue,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
          Matrix.vecHead, Matrix.vecTail];
         congr 2)
    rw [hdef]
    fin_cases i
    · exact hcomp4
    · exact hcomp5
    · -- row 2: α*_{4t+3} - (e(θ) α*_{2t+1} + β*_{2t+1})/2
      have hm4 : evenMean (4 * t + 3) = 1 / 2 := by
        have h := (evenMean_and_oddMean_eq (2 * t + 1)).2.2.1
        rwa [show 2 * (2 * t + 1) + 1 = 4 * t + 3 by omega] at h
      have hv4 := evenVar_four_mul_three t
      have hid : evenCharFunApprox (4 * t + 3) θ -
          (expI θ * evenCharFunApprox (2 * t + 1) θ + oddCharFunApprox (2 * t + 1) θ) / 2 =
          (evenCharFunApprox (2 * t + 1) θ / 2) *
            (2 * Complex.exp (Complex.I * (0 : ℝ) * θ -
                (((oddVar (2 * t + 1) - evenVar (2 * t + 1)) + 2) / 4 : ℝ) * θ ^ 2) -
              Complex.exp (Complex.I * (1 : ℝ) * θ - (0 : ℝ) * θ ^ 2) -
              Complex.exp (Complex.I * (-1 : ℝ) * θ -
                ((oddVar (2 * t + 1) - evenVar (2 * t + 1)) / 2 : ℝ) * θ ^ 2)) := by
        have h1 : evenCharFunApprox (4 * t + 3) θ =
            evenCharFunApprox (2 * t + 1) θ *
              Complex.exp (Complex.I * (0 : ℝ) * θ -
                (((oddVar (2 * t + 1) - evenVar (2 * t + 1)) + 2) / 4 : ℝ) * θ ^ 2) := by
          rw [evenCharFunApprox_mul_exp_eq]; unfold evenCharFunApprox
          congr 1; rw [hm4, hm21a, hv4]; push_cast; ring
        have he1 : expI θ * evenCharFunApprox (2 * t + 1) θ =
            evenCharFunApprox (2 * t + 1) θ *
              Complex.exp (Complex.I * (1 : ℝ) * θ - (0 : ℝ) * θ ^ 2) := by
          simpa using expI_mul_evenCharFunApprox_eq (2 * t + 1) 1 θ
        have h2 := oddCharFunApprox_eq_evenCharFunApprox_mul (2 * t + 1) θ
        have hmd : oddMean (2 * t + 1) - evenMean (2 * t + 1) = -1 := by linarith
        rw [hmd] at h2
        rw [h1, he1, h2]; simp only [Complex.ofReal_zero]; ring_nf
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail]
      rw [hid]
      exact norm_half_factor_two_exp_le (by norm_num) (by norm_num) (by norm_num) (by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        have := abs_add_le (oddVar (2 * t + 1) - evenVar (2 * t + 1)) 2
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
        linarith) (by norm_num)
        (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)
        (by ring) (by ring) hθ
    · -- row 3: β*_{4t+3} - (α*_{2t+2} + e(-θ) β*_{2t+2})/2
      have hm4 : oddMean (4 * t + 3) = -1 / 2 := by
        have h := (evenMean_and_oddMean_eq (2 * t + 1)).2.2.2
        rwa [show 2 * (2 * t + 1) + 1 = 4 * t + 3 by omega] at h
      have hv4 := oddVar_four_mul_three t
      have hid : oddCharFunApprox (4 * t + 3) θ -
          (evenCharFunApprox (2 * t + 2) θ + expI (-θ) * oddCharFunApprox (2 * t + 2) θ) / 2 =
          (evenCharFunApprox (2 * t + 2) θ / 2) *
            (2 * Complex.exp (Complex.I * (-1 / 2 : ℝ) * θ -
                ((2 * (oddVar (2 * t + 2) - evenVar (2 * t + 2)) + 1) / 8 : ℝ) * θ ^ 2) -
              Complex.exp (Complex.I * (0 : ℝ) * θ - (0 : ℝ) * θ ^ 2) -
              Complex.exp (Complex.I * (-1 : ℝ) * θ -
                ((oddVar (2 * t + 2) - evenVar (2 * t + 2)) / 2 : ℝ) * θ ^ 2)) := by
        have h1 : oddCharFunApprox (4 * t + 3) θ =
            evenCharFunApprox (2 * t + 2) θ *
              Complex.exp (Complex.I * (-1 / 2 : ℝ) * θ -
                ((2 * (oddVar (2 * t + 2) - evenVar (2 * t + 2)) + 1) / 8 : ℝ) * θ ^ 2) := by
          rw [evenCharFunApprox_mul_exp_eq]; unfold oddCharFunApprox
          congr 1; rw [hm4, hm22a, hv4]; push_cast; ring
        have h2 : expI (-θ) * oddCharFunApprox (2 * t + 2) θ =
            evenCharFunApprox (2 * t + 2) θ *
              Complex.exp (Complex.I * (-1 : ℝ) * θ -
                ((oddVar (2 * t + 2) - evenVar (2 * t + 2)) / 2 : ℝ) * θ ^ 2) := by
          have h := expI_mul_oddCharFunApprox_eq (2 * t + 2) (-1) θ
          have hmd : oddMean (2 * t + 2) - evenMean (2 * t + 2) + -1 = -1 := by linarith
          rw [hmd] at h; simpa using h
        rw [h1, h2]; simp only [Complex.ofReal_zero]; ring_nf; rw [Complex.exp_zero]; ring
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail]
      rw [hid]
      exact norm_half_factor_two_exp_le (by norm_num) (by norm_num) (by norm_num) (by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
        have := abs_add_le (2 * (oddVar (2 * t + 2) - evenVar (2 * t + 2))) 1
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos (by norm_num : (0 : ℝ) < 1)] at this
        linarith) (by norm_num)
        (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)
        (by ring) (by ring) hθ
    · exact hcomp0 (t + 1)
    · exact hcomp1 (t + 1)

end Papers.arxiv_2309_00142
