module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Jinbing Chen and Dmitry E. Pelinovsky, "Rogue waves arising on the standing periodic waves in the
   Ablowitz-Ladik equation", arXiv:2303.17052 (v1), https://arxiv.org/abs/2303.17052v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Analysis.RCLike.Sqrt
public import Papers.arxiv_2303_17052.LaxPair
public import Papers.arxiv_2303_17052.SpectralStability
public import Papers.arxiv_2303_17052.StandingWaves
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.Sqrt

/-!
# Dispersion Relation, Squared-Eigenfunction Identities, and Band-Endpoint Roots

Formalizes Section 3.3 and the explicit band-endpoint root formulas of Sections 4.2--4.3 of
Jinbing Chen and Dmitry E. Pelinovsky, *"Rogue waves arising on the standing periodic waves in
the Ablowitz-Ladik equation"* (`arXiv:2303.17052v1`,
`ALwaves.tex`):

* The algebraic dispersion relation $\Omega^2 + Q(\lambda) = 0$ (`dispersionQ`,
  `det_separatedTemporalMatrix`, `dispersion_relation_of_separated`) and the degree-$8$
  characteristic polynomial $P(\lambda) = 4 \lambda^4 Q(\lambda)$ for trivial-phase waves
  $F_0 = 0$ (`charPolyP`, `four_mul_pow_four_mul_dispersionQ_zero`,
  `dispersion_relation_iff_sq_eq`, `dispersion_relation_iff_omega_branches`,
  `charPolyP_eq_prod_eight_factors`).
* The root-frequency relation $\omega = \frac{1}{2}(\lambda_1^2 + \lambda_1^{-2}) +
  \sigma_1 \sqrt{F_1}$ (`eval_charPolyP_eq_zero_iff_omega_relation`), unconditional existence of
  a static separated Lax eigenfunction satisfying the squared-eigenfunction system
  (`canonicalStaticEigenP`, `canonicalStaticEigenQ`, `canonicalStaticEigen_spec`,
  `exists_staticSeparatedLaxSolution_eigenfunction`), repaired uniqueness up to scalar multiple
  under non-degeneracy (`staticSeparatedLaxSolution_eq_smul_of_nondeg`,
  `lem_relation_repaired`), and generation of zero-eigenvalue ($\Lambda = 0$) spectral stability
  solutions (`isSpectralStabilityEigenfunction_zero_of_static`).
* Explicit band-endpoint roots $\lambda_1, \lambda_2$ for the dnoidal wave (`dnoidalRoot1`,
  `dnoidalRoot2`) and $\lambda_1$ for the cnoidal wave (`cnoidalRoot`), including strict
  ordering, norm and imaginary-part bounds, root-frequency identities, complete $8$-linear-factor
  monic factorizations with pairwise distinct roots, and verification of the non-degeneracy
  condition on the dnoidal and cnoidal backgrounds.

## Main declarations

* `Papers.arxiv_2303_17052.dispersionQ`,
  `Papers.arxiv_2303_17052.det_separatedTemporalMatrix`,
  `Papers.arxiv_2303_17052.dispersion_relation_of_separated`: dispersion relation.
* `Papers.arxiv_2303_17052.charPolyP`,
  `Papers.arxiv_2303_17052.four_mul_pow_four_mul_dispersionQ_zero`,
  `Papers.arxiv_2303_17052.eval_charPolyP_eq_zero_iff_omega_relation`: characteristic
  polynomial $P(\lambda)$.
* `Papers.arxiv_2303_17052.canonicalStaticEigenP`,
  `Papers.arxiv_2303_17052.canonicalStaticEigenQ`,
  `Papers.arxiv_2303_17052.canonicalStaticEigen_spec`,
  `Papers.arxiv_2303_17052.exists_staticSeparatedLaxSolution_eigenfunction`,
  `Papers.arxiv_2303_17052.staticSeparatedLaxSolution_eq_smul_of_nondeg`,
  `Papers.arxiv_2303_17052.lem_relation_repaired`,
  `Papers.arxiv_2303_17052.lem_relation_constant_wave_counterexample`.
* `Papers.arxiv_2303_17052.dnoidalRoot1`, `Papers.arxiv_2303_17052.dnoidalRoot2`,
  `Papers.arxiv_2303_17052.dnoidalRoots_strict_order`,
  `Papers.arxiv_2303_17052.charPolyP_dnoidal_eq_prod_eight_factors`,
  `Papers.arxiv_2303_17052.dnoidalRoot1_nondeg`,
  `Papers.arxiv_2303_17052.dnoidalRoot2_nondeg`.
* `Papers.arxiv_2303_17052.cnoidalRoot`, `Papers.arxiv_2303_17052.normSq_cnoidalRoot`,
  `Papers.arxiv_2303_17052.cnoidalRoot_theta_relations`,
  `Papers.arxiv_2303_17052.charPolyP_cnoidal_eq_prod_eight_factors`,
  `Papers.arxiv_2303_17052.cnoidalRoot_nondeg`.

## Source correspondence

* `ALwaves.tex` Section 3.3 (`\eqref{3.6}`--`\eqref{eigenfunction}`, Corollary `\ref{lem-stab}`,
  Lemma `\ref{lem-relation}`).
* `ALwaves.tex` Sections 4.2--4.3 and 5 (`\eqref{3-1-1}`, `\eqref{3-1-2}`, `\eqref{3-2-2}`,
  `\eqref{theta-2-6}`).

## Formalization Notes

In `arXiv:2303.17052v1`, Lemma 3 (`\ref{lem-relation}`) asserts without a non-degeneracy guard
that for any standing-wave profile $\{U_n\}_{n \in \mathbb{Z}}$ with $F_0 = 0$ and any root
$\lambda_1$ of $P(\lambda)$, the static separated Lax eigenfunction $\{(P_n, Q_n)^{\mathrm{T}}\}$
is uniquely determined up to a multiplicative constant by the squared-eigenfunction formulas. On
the constant-amplitude standing wave $U_n = \tan(\pi / 4) = 1$, $\omega = \sec^2(\pi / 4) = 2$
($F_0 = 0$, $F_1 = 1$) at the double root $\lambda_1 = 1$, $\sigma_1 = +1$, the right-hand sides
of all three squared-eigenfunction formulas vanish identically while the bounded static Lax
solution $(P_n, Q_n) = (\cos(\pi n / 4), -\sin(\pi n / 4))$ satisfies $P_0 = 1 \neq 0$
(`lem_relation_constant_wave_counterexample`). Uniqueness up to a scalar multiple holds whenever
$\lambda_1 U_0 - \lambda_1^{-1} U_{-1} \neq 0$ or
$\lambda_1 \bar{U}_{-1} - \lambda_1^{-1} \bar{U}_0 \neq 0$ (`lem_relation_repaired`), which is
verified for all non-degenerate dnoidal and cnoidal band-endpoint roots (`dnoidalRoot1_nondeg`,
`dnoidalRoot2_nondeg`, `cnoidalRoot_nondeg`), while existence of a static Lax eigenfunction
satisfying the squared-eigenfunction system holds unconditionally (`canonicalStaticEigen_spec`).
-/

public section

namespace Papers.arxiv_2303_17052

open Complex Real Polynomial TauCeti.Real
open scoped ComplexOrder

/-! ### Dispersion relation and characteristic polynomial $P(\lambda)$ -/

/-- Rational function $Q(\lambda)$ governing the separated Lax dispersion relation
$\Omega^2 + Q(\lambda) = 0$. -/
noncomputable def dispersionQ (ω F0 F1 : ℝ) (lam : ℂ) : ℂ :=
  1 / 4 * (lam ^ 2 + lam⁻¹ ^ 2) ^ 2 - (ω : ℂ) * (lam ^ 2 + lam⁻¹ ^ 2) + (ω : ℂ) ^ 2 +
    I / 2 * (F0 : ℂ) * (lam ^ 2 - lam⁻¹ ^ 2) - 1 / 4 * (F0 : ℂ) ^ 2 - (F1 : ℂ)

theorem dispersionQ_def (ω F0 F1 : ℝ) (lam : ℂ) :
    dispersionQ ω F0 F1 lam =
      1 / 4 * (lam ^ 2 + lam⁻¹ ^ 2) ^ 2 - (ω : ℂ) * (lam ^ 2 + lam⁻¹ ^ 2) + (ω : ℂ) ^ 2 +
        I / 2 * (F0 : ℂ) * (lam ^ 2 - lam⁻¹ ^ 2) - 1 / 4 * (F0 : ℂ) ^ 2 - (F1 : ℂ) := by
  rfl

/-- Determinant of the $2 \times 2$ temporal Lax coefficient matrix after exponential separation
of variables. -/
theorem det_separatedTemporalMatrix (U : ℤ → ℂ) (ω : ℝ) (Ω : ℂ) {lam : ℂ} (hlam : lam ≠ 0)
    (n : ℤ) :
    Matrix.det (mat2 (separatedLaxW U lam n - (ω : ℂ) + I * Ω)
                     (lam * U n - lam⁻¹ * U (n - 1))
                     (-lam * starRingEnd ℂ (U (n - 1)) + lam⁻¹ * starRingEnd ℂ (U n))
                     (I * Ω + (ω : ℂ) - separatedLaxW U lam n)) =
      -(Ω ^ 2 + dispersionQ ω (conservedF0 U n) (conservedF1 U ω n) lam) := by
  rw [Matrix.det_fin_two, mat2_apply_zero_zero, mat2_apply_zero_one, mat2_apply_one_zero,
    mat2_apply_one_one, separatedLaxW_def, dispersionQ_def, coe_conservedF0, coe_conservedF1,
    ← mul_conj (U n), ← mul_conj (U (n - 1))]
  field_simp [hlam]
  ring_nf
  simp only [I_sq]
  ring

/-- Algebraic dispersion relation $\Omega^2 + Q(\lambda) = 0$ for nontrivial exponentially
separated Lax solutions on a standing-wave background. -/
theorem dispersion_relation_of_separated {U : ℤ → ℂ} {ω : ℝ} (hU : IsStandingWaveProfile U ω)
    {lam : ℂ} (hlam : lam ≠ 0) {Ω : ℂ} {Phat Qhat : ℤ → ℂ}
    (hsep : IsSeparatedLaxSolution U ω lam
      (fun t n ↦ Phat n * exp (Ω * (t : ℂ)))
      (fun t n ↦ Qhat n * exp (Ω * (t : ℂ))))
    (hnt : ∃ n₀ : ℤ, Phat n₀ ≠ 0 ∨ Qhat n₀ ≠ 0) :
    Ω ^ 2 + dispersionQ ω (conservedF0 U 0) (conservedF1 U ω 0) lam = 0 := by
  obtain ⟨n₀, hn₀⟩ := hnt
  obtain ⟨_, htm⟩ := (isSeparatedLaxSolution_mul_exp_iff U ω lam Ω Phat Qhat).1 hsep
  obtain ⟨ht1, ht2⟩ := htm n₀
  set a := separatedLaxW U lam n₀ - (ω : ℂ) + I * Ω
  set b := lam * U n₀ - lam⁻¹ * U (n₀ - 1)
  set c := -lam * starRingEnd ℂ (U (n₀ - 1)) + lam⁻¹ * starRingEnd ℂ (U n₀)
  set d := I * Ω + (ω : ℂ) - separatedLaxW U lam n₀
  have hdet_zero : a * d - b * c = 0 := by
    rcases hn₀ with hP | hQ
    · exact (mul_eq_zero.1 (by linear_combination d * ht1 - b * ht2 :
        (a * d - b * c) * Phat n₀ = 0)).resolve_right hP
    · exact (mul_eq_zero.1 (by linear_combination a * ht2 - c * ht1 :
        (a * d - b * c) * Qhat n₀ = 0)).resolve_right hQ
  have hmat : Matrix.det (mat2 a b c d) = a * d - b * c := by
    rw [Matrix.det_fin_two, mat2_apply_zero_zero, mat2_apply_zero_one, mat2_apply_one_zero,
      mat2_apply_one_one]
  have hdisp := det_separatedTemporalMatrix U ω Ω hlam n₀
  rw [hmat, hdet_zero, conservedF0_eq hU n₀ 0, conservedF1_eq hU n₀ 0] at hdisp
  linear_combination hdisp

/-- Characteristic degree-$8$ polynomial
$P(\lambda) = \lambda^8 - 4\omega \lambda^6 + 2(1 + 2\omega^2 - 2F_1)\lambda^4
  - 4\omega \lambda^2 + 1$
associated with trivial-phase standing waves ($F_0 = 0$). -/
noncomputable def charPolyP (ω F1 : ℝ) : Polynomial ℂ :=
  X ^ 8 - C (4 * (ω : ℂ)) * X ^ 6 +
    C (2 * (1 + 2 * (ω : ℂ) ^ 2 - 2 * (F1 : ℂ))) * X ^ 4 -
    C (4 * (ω : ℂ)) * X ^ 2 + 1

theorem charPolyP_def (ω F1 : ℝ) :
    charPolyP ω F1 =
      X ^ 8 - C (4 * (ω : ℂ)) * X ^ 6 +
        C (2 * (1 + 2 * (ω : ℂ) ^ 2 - 2 * (F1 : ℂ))) * X ^ 4 -
        C (4 * (ω : ℂ)) * X ^ 2 + 1 := by
  rfl

@[simp]
theorem eval_charPolyP (ω F1 : ℝ) (lam : ℂ) :
    (charPolyP ω F1).eval lam =
      lam ^ 8 - 4 * (ω : ℂ) * lam ^ 6 +
        2 * (1 + 2 * (ω : ℂ) ^ 2 - 2 * (F1 : ℂ)) * lam ^ 4 -
        4 * (ω : ℂ) * lam ^ 2 + 1 := by
  rw [charPolyP_def]
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one]

private theorem deg_C_mul_X_pow_lt (c : ℂ) {m n : ℕ} (h : (m : WithBot ℕ) < n) :
    (C c * (X : Polynomial ℂ) ^ m).degree < ((X : Polynomial ℂ) ^ n).degree := by
  calc (C c * (X : Polynomial ℂ) ^ m).degree
      ≤ (C c).degree + ((X : Polynomial ℂ) ^ m).degree := degree_mul_le _ _
    _ ≤ 0 + m := add_le_add degree_C_le (by simp)
    _ < ((X : Polynomial ℂ) ^ n).degree := by simpa using h

/-- $P(\lambda)$ is monic. -/
theorem monic_charPolyP (ω F1 : ℝ) : (charPolyP ω F1).Monic := by
  rw [charPolyP_def, show (X : Polynomial ℂ) ^ 8 - C (4 * (ω : ℂ)) * X ^ 6 +
        C (2 * (1 + 2 * (ω : ℂ) ^ 2 - 2 * (F1 : ℂ))) * X ^ 4 -
        C (4 * (ω : ℂ)) * X ^ 2 + 1 =
      (X : Polynomial ℂ) ^ 8 + (-C (4 * (ω : ℂ)) * X ^ 6 +
        C (2 * (1 + 2 * (ω : ℂ) ^ 2 - 2 * (F1 : ℂ))) * X ^ 4 -
        C (4 * (ω : ℂ)) * X ^ 2 + 1) by ring]
  refine (monic_X_pow 8).add_of_left ?_
  refine (degree_add_le _ _).trans_lt (max_lt ?_ (by simp))
  refine (degree_sub_le _ _).trans_lt (max_lt ?_ (deg_C_mul_X_pow_lt _ (by norm_num)))
  refine (degree_add_le _ _).trans_lt (max_lt ?_ (deg_C_mul_X_pow_lt _ (by norm_num)))
  simpa only [neg_mul, degree_neg] using deg_C_mul_X_pow_lt (4 * (ω : ℂ)) (n := 8) (by norm_num)

/-- Identity $4 \lambda^4 Q(\lambda) = P(\lambda)$ when $F_0 = 0$ and $\lambda \neq 0$. -/
theorem four_mul_pow_four_mul_dispersionQ_zero (ω F1 : ℝ) {lam : ℂ} (hlam : lam ≠ 0) :
    4 * lam ^ 4 * dispersionQ ω 0 F1 lam = (charPolyP ω F1).eval lam := by
  rw [dispersionQ_def, eval_charPolyP, ofReal_zero]
  field_simp [hlam]
  ring

/-- Equivalence $\Omega^2 + Q(\lambda) = 0 \iff \Omega^2 = -P(\lambda) / (4 \lambda^4)$ for
$F_0 = 0$ and $\lambda \neq 0$. -/
theorem dispersion_relation_iff_sq_eq (ω F1 : ℝ) {lam : ℂ} (hlam : lam ≠ 0) (Ω : ℂ) :
    Ω ^ 2 + dispersionQ ω 0 F1 lam = 0 ↔
      Ω ^ 2 = -((charPolyP ω F1).eval lam) / (4 * lam ^ 4) := by
  have h4 : 4 * lam ^ 4 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 4 hlam)
  rw [← four_mul_pow_four_mul_dispersionQ_zero ω F1 hlam, eq_div_iff h4]
  constructor <;> intro h
  · linear_combination 4 * lam ^ 4 * h
  · apply mul_left_cancel₀ h4
    linear_combination h

/-- Explicit branch representation $\Omega = \pm \frac{i}{2\lambda^2} \sqrt{P(\lambda)}$ of the
dispersion relation when $F_0 = 0$ and $\lambda \neq 0$. -/
theorem dispersion_relation_iff_omega_branches (ω F1 : ℝ) {lam : ℂ} (hlam : lam ≠ 0) (Ω : ℂ) :
    Ω ^ 2 + dispersionQ ω 0 F1 lam = 0 ↔
      Ω = I / (2 * lam ^ 2) * ((charPolyP ω F1).eval lam).sqrt ∨
      Ω = -(I / (2 * lam ^ 2) * ((charPolyP ω F1).eval lam).sqrt) := by
  rw [dispersion_relation_iff_sq_eq ω F1 hlam Ω]
  have h2 : 2 * lam ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hlam)
  have h4 : 4 * lam ^ 4 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 4 hlam)
  have hsq : (I / (2 * lam ^ 2) * ((charPolyP ω F1).eval lam).sqrt) ^ 2 =
      -((charPolyP ω F1).eval lam) / (4 * lam ^ 4) := by
    rw [mul_pow, Complex.sq_sqrt, div_pow, I_sq]
    field_simp [h2, h4]
    ring
  rw [← hsq, sq_eq_sq_iff_eq_or_eq_neg]

/-- Monic $8$-linear-factor factorization of $P(\lambda)$ from any pair of nonzero roots
$(r_1, r_2)$ realizing the $\sigma_1 = -1$ and $\sigma_1 = +1$ branches of the root-frequency
relation. -/
theorem charPolyP_eq_prod_eight_factors {ω F1 : ℝ} {r₁ r₂ : ℂ} (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0)
    (hω₁ : (ω : ℂ) = 1 / 2 * (r₁ ^ 2 + r₁⁻¹ ^ 2) - ((F1 : ℂ)).sqrt)
    (hω₂ : (ω : ℂ) = 1 / 2 * (r₂ ^ 2 + r₂⁻¹ ^ 2) + ((F1 : ℂ)).sqrt) :
    charPolyP ω F1 =
      (X - C r₁) * (X + C r₁) * (X - C r₁⁻¹) * (X + C r₁⁻¹) *
        (X - C r₂) * (X + C r₂) * (X - C r₂⁻¹) * (X + C r₂⁻¹) := by
  apply Polynomial.funext
  intro z
  rw [eval_charPolyP]
  simp only [eval_mul, eval_sub, eval_add, eval_X, eval_C]
  have hs1 : r₁ ^ 2 + r₁⁻¹ ^ 2 = 2 * ((ω : ℂ) + ((F1 : ℂ)).sqrt) := by
    linear_combination -2 * hω₁
  have hs2 : r₂ ^ 2 + r₂⁻¹ ^ 2 = 2 * ((ω : ℂ) - ((F1 : ℂ)).sqrt) := by
    linear_combination -2 * hω₂
  have hq1 : (z - r₁) * (z + r₁) * (z - r₁⁻¹) * (z + r₁⁻¹) =
      z ^ 4 - (r₁ ^ 2 + r₁⁻¹ ^ 2) * z ^ 2 + 1 := by field_simp [hr₁]; ring
  have hq2 : (z - r₂) * (z + r₂) * (z - r₂⁻¹) * (z + r₂⁻¹) =
      z ^ 4 - (r₂ ^ 2 + r₂⁻¹ ^ 2) * z ^ 2 + 1 := by field_simp [hr₂]; ring
  rw [show (z - r₁) * (z + r₁) * (z - r₁⁻¹) * (z + r₁⁻¹) *
        (z - r₂) * (z + r₂) * (z - r₂⁻¹) * (z + r₂⁻¹) =
      ((z - r₁) * (z + r₁) * (z - r₁⁻¹) * (z + r₁⁻¹)) *
        ((z - r₂) * (z + r₂) * (z - r₂⁻¹) * (z + r₂⁻¹)) by ring,
    hq1, hq2, hs1, hs2]
  linear_combination 4 * z ^ 4 * Complex.sq_sqrt (F1 : ℂ)

/-! ### Squared-eigenfunction relations, repair, and counterexample -/

/-- Root characterization $P(\lambda_1) = 0 \iff \omega = \frac{1}{2}(\lambda_1^2 +
\lambda_1^{-2}) + \sigma_1 \sqrt{F_1}$ for $\sigma_1 \in \{+1, -1\}$ and $\lambda_1 \neq 0$. -/
theorem eval_charPolyP_eq_zero_iff_omega_relation (ω F1 : ℝ) {lam1 : ℂ} (hlam1 : lam1 ≠ 0) :
    (charPolyP ω F1).eval lam1 = 0 ↔
      ∃ σ1 : ℤ, (σ1 = 1 ∨ σ1 = -1) ∧
        (ω : ℂ) = 1 / 2 * (lam1 ^ 2 + lam1⁻¹ ^ 2) + (σ1 : ℂ) * ((F1 : ℂ)).sqrt := by
  have h4 : 4 * lam1 ^ 4 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 4 hlam1)
  rw [← four_mul_pow_four_mul_dispersionQ_zero ω F1 hlam1, mul_eq_zero, or_iff_right h4,
    dispersionQ_def, ofReal_zero]
  have hfac :
      1 / 4 * (lam1 ^ 2 + lam1⁻¹ ^ 2) ^ 2 - (ω : ℂ) * (lam1 ^ 2 + lam1⁻¹ ^ 2) + (ω : ℂ) ^ 2 +
        I / 2 * 0 * (lam1 ^ 2 - lam1⁻¹ ^ 2) - 1 / 4 * 0 ^ 2 - (F1 : ℂ) =
      ((ω : ℂ) - 1 / 2 * (lam1 ^ 2 + lam1⁻¹ ^ 2) - ((F1 : ℂ)).sqrt) *
        ((ω : ℂ) - 1 / 2 * (lam1 ^ 2 + lam1⁻¹ ^ 2) + ((F1 : ℂ)).sqrt) := by
    linear_combination Complex.sq_sqrt (F1 : ℂ)
  rw [hfac, mul_eq_zero]
  constructor
  · rintro (hpos | hneg)
    · exact ⟨1, Or.inl rfl, by push_cast; linear_combination hpos⟩
    · exact ⟨-1, Or.inr rfl, by push_cast; linear_combination hneg⟩
  · rintro ⟨σ1, hσ | hσ, hω⟩ <;> subst hσ <;> push_cast at hω
    · exact Or.inl (by linear_combination hω)
    · exact Or.inr (by linear_combination hω)

private noncomputable def eigenQuadA (U : ℤ → ℂ) (lam1 : ℂ) (n : ℤ) : ℂ :=
  lam1 * U n - lam1⁻¹ * U (n - 1)

private noncomputable def eigenQuadB (U : ℤ → ℂ) (lam1 : ℂ) (n : ℤ) : ℂ :=
  lam1 * starRingEnd ℂ (U (n - 1)) - lam1⁻¹ * starRingEnd ℂ (U n)

private noncomputable def eigenQuadC (U : ℤ → ℂ) (ω : ℝ) (σ1 : ℤ) (n : ℤ) : ℂ :=
  (σ1 : ℂ) * ((conservedF1 U ω 0 : ℂ)).sqrt -
    1 / 2 * (U n * starRingEnd ℂ (U (n - 1)) + starRingEnd ℂ (U n) * U (n - 1))

private theorem inv_sqrt_one_add_normSq_sq (z : ℂ) :
    (((Real.sqrt (1 + normSq z) : ℝ) : ℂ)⁻¹) ^ 2 * (1 + (normSq z : ℂ)) = 1 ∧
    (((Real.sqrt (1 + normSq z) : ℝ) : ℂ)⁻¹) ^ 2 * (1 + z * starRingEnd ℂ z) = 1 := by
  have hpos : 0 < 1 + normSq z := by positivity [normSq_nonneg z]
  have hne : ((Real.sqrt (1 + normSq z) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 hpos)
  have hr : ((Real.sqrt (1 + normSq z) : ℝ) : ℂ) ^ 2 = 1 + (normSq z : ℂ) := by
    rw [← ofReal_pow, Real.sq_sqrt hpos.le]
    push_cast
    rfl
  have h1 : (((Real.sqrt (1 + normSq z) : ℝ) : ℂ)⁻¹) ^ 2 * (1 + (normSq z : ℂ)) = 1 := by
    rw [inv_pow, ← hr]
    exact inv_mul_cancel₀ (pow_ne_zero 2 hne)
  exact ⟨h1, by rwa [← mul_conj z] at h1⟩

private theorem conj_cross_eq_of_conservedF0_zero {U : ℤ → ℂ} {ω : ℝ}
    (hU : IsStandingWaveProfile U ω) (hF0 : conservedF0 U 0 = 0) (n : ℤ) :
    U n * starRingEnd ℂ (U (n - 1)) = starRingEnd ℂ (U n) * U (n - 1) := by
  have h0 : (conservedF0 U n : ℂ) = 0 := by rw [conservedF0_eq hU n 0, hF0, ofReal_zero]
  rw [coe_conservedF0] at h0
  exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left I_ne_zero)

private theorem eigenQuad_mul_eq_sq {U : ℤ → ℂ} {ω : ℝ} {lam1 : ℂ} {σ1 : ℤ}
    (hU : IsStandingWaveProfile U ω) (hF0 : conservedF0 U 0 = 0) (hlam1 : lam1 ≠ 0)
    (hσ : σ1 = 1 ∨ σ1 = -1)
    (hω : (ω : ℂ) = 1 / 2 * (lam1 ^ 2 + lam1⁻¹ ^ 2) +
      (σ1 : ℂ) * ((conservedF1 U ω 0 : ℂ)).sqrt) (n : ℤ) :
    eigenQuadA U lam1 n * eigenQuadB U lam1 n = eigenQuadC U ω σ1 n ^ 2 := by
  have hcross := conj_cross_eq_of_conservedF0_zero hU hF0 n
  have hprod_ns : (normSq (U n) : ℂ) * (normSq (U (n - 1)) : ℂ) =
      (U n * starRingEnd ℂ (U (n - 1))) ^ 2 := by
    rw [← mul_conj (U n), ← mul_conj (U (n - 1))]
    calc U n * starRingEnd ℂ (U n) * (U (n - 1) * starRingEnd ℂ (U (n - 1)))
        = (U n * starRingEnd ℂ (U (n - 1))) * (starRingEnd ℂ (U n) * U (n - 1)) := by ring
      _ = (U n * starRingEnd ℂ (U (n - 1))) ^ 2 := by rw [← hcross]; ring
  have hσ2 : (σ1 : ℂ) ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hsqrt : ((σ1 : ℂ) * ((conservedF1 U ω 0 : ℂ)).sqrt) ^ 2 =
      2 * (ω : ℂ) * (U n * starRingEnd ℂ (U (n - 1))) - U n * starRingEnd ℂ (U n) -
        U (n - 1) * starRingEnd ℂ (U (n - 1)) - (U n * starRingEnd ℂ (U (n - 1))) ^ 2 := by
    rw [mul_pow, hσ2, one_mul, Complex.sq_sqrt, ← conservedF1_eq hU n 0, coe_conservedF1,
      hprod_ns, ← hcross, ← mul_conj (U n), ← mul_conj (U (n - 1))]
    ring
  dsimp only [eigenQuadA, eigenQuadB, eigenQuadC]
  rw [← hcross, show ((σ1 : ℂ) * ((conservedF1 U ω 0 : ℂ)).sqrt -
      1 / 2 * (U n * starRingEnd ℂ (U (n - 1)) + U n * starRingEnd ℂ (U (n - 1)))) ^ 2 =
    ((σ1 : ℂ) * ((conservedF1 U ω 0 : ℂ)).sqrt) ^ 2 -
      2 * ((σ1 : ℂ) * ((conservedF1 U ω 0 : ℂ)).sqrt) * (U n * starRingEnd ℂ (U (n - 1))) +
      (U n * starRingEnd ℂ (U (n - 1))) ^ 2 by ring, hsqrt, hω]
  field_simp [hlam1]
  linear_combination -hcross

private theorem eigenQuad_step_identities {U : ℤ → ℂ} {ω : ℝ} {lam1 : ℂ} {σ1 : ℤ}
    (hU : IsStandingWaveProfile U ω) (hF0 : conservedF0 U 0 = 0) (hlam1 : lam1 ≠ 0)
    (hω : (ω : ℂ) = 1 / 2 * (lam1 ^ 2 + lam1⁻¹ ^ 2) +
      (σ1 : ℂ) * ((conservedF1 U ω 0 : ℂ)).sqrt) (n : ℤ) :
    let u := U n
    let ub := starRingEnd ℂ (U n)
    (1 + u * ub) * eigenQuadA U lam1 (n + 1) =
      lam1 ^ 2 * eigenQuadA U lam1 n + 2 * lam1 * u * eigenQuadC U ω σ1 n +
        u ^ 2 * eigenQuadB U lam1 n ∧
    (1 + u * ub) * eigenQuadB U lam1 (n + 1) =
      ub ^ 2 * eigenQuadA U lam1 n - 2 * lam1⁻¹ * ub * eigenQuadC U ω σ1 n +
        lam1⁻¹ ^ 2 * eigenQuadB U lam1 n ∧
    (1 + u * ub) * eigenQuadC U ω σ1 (n + 1) =
      -lam1 * ub * eigenQuadA U lam1 n + (1 - u * ub) * eigenQuadC U ω σ1 n +
        lam1⁻¹ * u * eigenQuadB U lam1 n := by
  have hUn : (1 + U n * starRingEnd ℂ (U n)) * U (n + 1) =
      2 * (ω : ℂ) * U n - (1 + U n * starRingEnd ℂ (U n)) * U (n - 1) := by
    have h := hU n; rw [← mul_conj (U n)] at h; linear_combination h
  have hUn_conj : (1 + U n * starRingEnd ℂ (U n)) * starRingEnd ℂ (U (n + 1)) =
      2 * (ω : ℂ) * starRingEnd ℂ (U n) -
        (1 + U n * starRingEnd ℂ (U n)) * starRingEnd ℂ (U (n - 1)) := by
    have hc := congrArg (starRingEnd ℂ) (hU n)
    simp only [map_mul, map_add, map_one, conj_ofReal, conj_ofNat] at hc
    rw [← mul_conj (U n)] at hc; linear_combination hc
  have hcross_n := conj_cross_eq_of_conservedF0_zero hU hF0 n
  have hcross_np1 : U (n + 1) * starRingEnd ℂ (U n) = starRingEnd ℂ (U (n + 1)) * U n := by
    simpa only [add_sub_cancel_right] using conj_cross_eq_of_conservedF0_zero hU hF0 (n + 1)
  dsimp only [eigenQuadA, eigenQuadB, eigenQuadC]
  simp only [add_sub_cancel_right]
  refine ⟨?_, ?_, ?_⟩
  · rw [show (1 + U n * starRingEnd ℂ (U n)) * (lam1 * U (n + 1) - lam1⁻¹ * U n) =
        lam1 * ((1 + U n * starRingEnd ℂ (U n)) * U (n + 1)) -
          lam1⁻¹ * (1 + U n * starRingEnd ℂ (U n)) * U n by ring, hUn, hω, ← hcross_n]
    have h3 : U n * starRingEnd ℂ (U n) * U (n - 1) =
        U n * (U n * starRingEnd ℂ (U (n - 1))) := by
      rw [mul_assoc, ← hcross_n]
    rw [show (1 + U n * starRingEnd ℂ (U n)) * U (n - 1) =
        U (n - 1) + U n * starRingEnd ℂ (U n) * U (n - 1) by ring, h3]
    field_simp [hlam1]; ring
  · rw [show (1 + U n * starRingEnd ℂ (U n)) *
          (lam1 * starRingEnd ℂ (U n) - lam1⁻¹ * starRingEnd ℂ (U (n + 1))) =
        lam1 * (1 + U n * starRingEnd ℂ (U n)) * starRingEnd ℂ (U n) -
          lam1⁻¹ * ((1 + U n * starRingEnd ℂ (U n)) * starRingEnd ℂ (U (n + 1))) by ring,
      hUn_conj, hω, hcross_n]
    have h3 : U n * starRingEnd ℂ (U n) * starRingEnd ℂ (U (n - 1)) =
        starRingEnd ℂ (U n) * (starRingEnd ℂ (U n) * U (n - 1)) := by
      calc U n * starRingEnd ℂ (U n) * starRingEnd ℂ (U (n - 1))
          = starRingEnd ℂ (U n) * (U n * starRingEnd ℂ (U (n - 1))) := by ring
        _ = starRingEnd ℂ (U n) * (starRingEnd ℂ (U n) * U (n - 1)) := by rw [hcross_n]
    rw [show (1 + U n * starRingEnd ℂ (U n)) * starRingEnd ℂ (U (n - 1)) =
        starRingEnd ℂ (U (n - 1)) + U n * starRingEnd ℂ (U n) * starRingEnd ℂ (U (n - 1)) by
      ring, h3]
    field_simp [hlam1]; ring
  · rw [hcross_np1, ← hcross_n, show (1 + U n * starRingEnd ℂ (U n)) *
          ((σ1 : ℂ) * ((conservedF1 U ω 0 : ℂ)).sqrt -
            1 / 2 * (starRingEnd ℂ (U (n + 1)) * U n + starRingEnd ℂ (U (n + 1)) * U n)) =
        (1 + U n * starRingEnd ℂ (U n)) * ((σ1 : ℂ) * ((conservedF1 U ω 0 : ℂ)).sqrt) -
          U n * ((1 + U n * starRingEnd ℂ (U n)) * starRingEnd ℂ (U (n + 1))) by ring,
      hUn_conj, hω]
    rw [show U n * (2 * (1 / 2 * (lam1 ^ 2 + lam1⁻¹ ^ 2) +
            (σ1 : ℂ) * ((conservedF1 U ω 0 : ℂ)).sqrt) * starRingEnd ℂ (U n) -
          (1 + U n * starRingEnd ℂ (U n)) * starRingEnd ℂ (U (n - 1))) =
        2 * (1 / 2 * (lam1 ^ 2 + lam1⁻¹ ^ 2) +
            (σ1 : ℂ) * ((conservedF1 U ω 0 : ℂ)).sqrt) * U n * starRingEnd ℂ (U n) -
          (1 + U n * starRingEnd ℂ (U n)) * (U n * starRingEnd ℂ (U (n - 1))) by ring]
    field_simp [hlam1]; linear_combination 2 * lam1 ^ 2 * hcross_n

private noncomputable def staticEigenBase (U : ℤ → ℂ) (ω : ℝ) (lam1 : ℂ) (σ1 : ℤ) : ℂ × ℂ :=
  let A0 := eigenQuadA U lam1 0
  if A0 ≠ 0 then (A0.sqrt, eigenQuadC U ω σ1 0 / A0.sqrt) else (0, (eigenQuadB U lam1 0).sqrt)

private noncomputable def staticEigenFwdStep (U : ℤ → ℂ) (lam1 : ℂ) (n : ℤ) (pq : ℂ × ℂ) :
    ℂ × ℂ :=
  let s : ℂ := ((Real.sqrt (1 + normSq (U n)) : ℝ) : ℂ)⁻¹
  (s * (lam1 * pq.1 + U n * pq.2), s * (-starRingEnd ℂ (U n) * pq.1 + lam1⁻¹ * pq.2))

private noncomputable def staticEigenBwdStep (U : ℤ → ℂ) (lam1 : ℂ) (n : ℤ) (pq : ℂ × ℂ) :
    ℂ × ℂ :=
  let s : ℂ := ((Real.sqrt (1 + normSq (U n)) : ℝ) : ℂ)⁻¹
  (s * (lam1⁻¹ * pq.1 - U n * pq.2), s * (starRingEnd ℂ (U n) * pq.1 + lam1 * pq.2))

private noncomputable def staticEigenFwd (U : ℤ → ℂ) (ω : ℝ) (lam1 : ℂ) (σ1 : ℤ) :
    ℕ → ℂ × ℂ
  | 0 => staticEigenBase U ω lam1 σ1
  | k + 1 => staticEigenFwdStep U lam1 (k : ℤ) (staticEigenFwd U ω lam1 σ1 k)

private noncomputable def staticEigenBwd (U : ℤ → ℂ) (ω : ℝ) (lam1 : ℂ) (σ1 : ℤ) :
    ℕ → ℂ × ℂ
  | 0 => staticEigenBase U ω lam1 σ1
  | k + 1 => staticEigenBwdStep U lam1 (-(k : ℤ) - 1) (staticEigenBwd U ω lam1 σ1 k)

private noncomputable def staticEigenPair (U : ℤ → ℂ) (ω : ℝ) (lam1 : ℂ) (σ1 : ℤ) :
    ℤ → ℂ × ℂ
  | Int.ofNat k => staticEigenFwd U ω lam1 σ1 k
  | Int.negSucc k => staticEigenBwd U ω lam1 σ1 (k + 1)

/-- Canonical first component $P_n$ of the static separated Lax eigenfunction at a root
$\lambda_1$ of $P(\lambda)$ with sign branch $\sigma_1 \in \{+1, -1\}$. -/
noncomputable def canonicalStaticEigenP (U : ℤ → ℂ) (ω : ℝ) (lam1 : ℂ) (σ1 : ℤ) (n : ℤ) : ℂ :=
  (staticEigenPair U ω lam1 σ1 n).1

/-- Canonical second component $Q_n$ of the static separated Lax eigenfunction at a root
$\lambda_1$ of $P(\lambda)$ with sign branch $\sigma_1 \in \{+1, -1\}$. -/
noncomputable def canonicalStaticEigenQ (U : ℤ → ℂ) (ω : ℝ) (lam1 : ℂ) (σ1 : ℤ) (n : ℤ) : ℂ :=
  (staticEigenPair U ω lam1 σ1 n).2

private theorem staticEigenFwdStep_bwdStep (U : ℤ → ℂ) {lam1 : ℂ} (hlam1 : lam1 ≠ 0) (n : ℤ)
    (pq : ℂ × ℂ) :
    staticEigenFwdStep U lam1 n (staticEigenBwdStep U lam1 n pq) = pq := by
  dsimp only [staticEigenFwdStep, staticEigenBwdStep]
  have hsq := (inv_sqrt_one_add_normSq_sq (U n)).2
  set s : ℂ := ((Real.sqrt (1 + normSq (U n)) : ℝ) : ℂ)⁻¹
  ext <;> dsimp only
  · calc s * (lam1 * (s * (lam1⁻¹ * pq.1 - U n * pq.2)) +
            U n * (s * (starRingEnd ℂ (U n) * pq.1 + lam1 * pq.2)))
        = s ^ 2 * (lam1 * lam1⁻¹ + U n * starRingEnd ℂ (U n)) * pq.1 := by ring
      _ = pq.1 := by rw [mul_inv_cancel₀ hlam1, hsq, one_mul]
  · calc s * (-starRingEnd ℂ (U n) * (s * (lam1⁻¹ * pq.1 - U n * pq.2)) +
            lam1⁻¹ * (s * (starRingEnd ℂ (U n) * pq.1 + lam1 * pq.2)))
        = s ^ 2 * (lam1 * lam1⁻¹ + U n * starRingEnd ℂ (U n)) * pq.2 := by ring
      _ = pq.2 := by rw [mul_inv_cancel₀ hlam1, hsq, one_mul]

private theorem staticEigenBwdStep_fwdStep (U : ℤ → ℂ) {lam1 : ℂ} (hlam1 : lam1 ≠ 0) (n : ℤ)
    (pq : ℂ × ℂ) :
    staticEigenBwdStep U lam1 n (staticEigenFwdStep U lam1 n pq) = pq := by
  dsimp only [staticEigenFwdStep, staticEigenBwdStep]
  have hsq := (inv_sqrt_one_add_normSq_sq (U n)).2
  set s : ℂ := ((Real.sqrt (1 + normSq (U n)) : ℝ) : ℂ)⁻¹
  ext <;> dsimp only
  · calc s * (lam1⁻¹ * (s * (lam1 * pq.1 + U n * pq.2)) -
            U n * (s * (-starRingEnd ℂ (U n) * pq.1 + lam1⁻¹ * pq.2)))
        = s ^ 2 * (lam1 * lam1⁻¹ + U n * starRingEnd ℂ (U n)) * pq.1 := by ring
      _ = pq.1 := by rw [mul_inv_cancel₀ hlam1, hsq, one_mul]
  · calc s * (starRingEnd ℂ (U n) * (s * (lam1 * pq.1 + U n * pq.2)) +
            lam1 * (s * (-starRingEnd ℂ (U n) * pq.1 + lam1⁻¹ * pq.2)))
        = s ^ 2 * (lam1 * lam1⁻¹ + U n * starRingEnd ℂ (U n)) * pq.2 := by ring
      _ = pq.2 := by rw [mul_inv_cancel₀ hlam1, hsq, one_mul]

private theorem staticEigenPair_succ (U : ℤ → ℂ) (ω : ℝ) {lam1 : ℂ} (hlam1 : lam1 ≠ 0)
    (σ1 : ℤ) (n : ℤ) :
    staticEigenPair U ω lam1 σ1 (n + 1) =
      staticEigenFwdStep U lam1 n (staticEigenPair U ω lam1 σ1 n) := by
  cases n with
  | ofNat k => rfl
  | negSucc k =>
    cases k with
    | zero => exact (staticEigenFwdStep_bwdStep U hlam1 (-1) (staticEigenBase U ω lam1 σ1)).symm
    | succ m =>
      have hidx : (Int.negSucc (m + 1) : ℤ) = -((m + 1 : ℕ) : ℤ) - 1 := by omega
      have hnext : (Int.negSucc (m + 1) + 1 : ℤ) = Int.negSucc m := by omega
      rw [hnext]
      change staticEigenBwd U ω lam1 σ1 (m + 1) =
        staticEigenFwdStep U lam1 (Int.negSucc (m + 1)) (staticEigenBwd U ω lam1 σ1 (m + 2))
      rw [hidx]
      exact (staticEigenFwdStep_bwdStep U hlam1 (-((m + 1 : ℕ) : ℤ) - 1)
        (staticEigenBwd U ω lam1 σ1 (m + 1))).symm

/-- The canonical pair `(canonicalStaticEigenP, canonicalStaticEigenQ)` solves the static
separated Lax system and satisfies the three squared-eigenfunction equations at every lattice
site $n \in \mathbb{Z}$. -/
theorem canonicalStaticEigen_spec {U : ℤ → ℂ} {ω : ℝ} {lam1 : ℂ} {σ1 : ℤ}
    (hU : IsStandingWaveProfile U ω) (hF0 : conservedF0 U 0 = 0) (hlam1 : lam1 ≠ 0)
    (hσ : σ1 = 1 ∨ σ1 = -1)
    (hω : (ω : ℂ) = 1 / 2 * (lam1 ^ 2 + lam1⁻¹ ^ 2) +
      (σ1 : ℂ) * ((conservedF1 U ω 0 : ℂ)).sqrt) :
    IsStaticSeparatedLaxSolution U ω lam1
      (canonicalStaticEigenP U ω lam1 σ1)
      (canonicalStaticEigenQ U ω lam1 σ1) ∧
    ∀ n : ℤ,
      canonicalStaticEigenP U ω lam1 σ1 n ^ 2 = lam1 * U n - lam1⁻¹ * U (n - 1) ∧
      canonicalStaticEigenQ U ω lam1 σ1 n ^ 2 =
        lam1 * starRingEnd ℂ (U (n - 1)) - lam1⁻¹ * starRingEnd ℂ (U n) ∧
      canonicalStaticEigenP U ω lam1 σ1 n * canonicalStaticEigenQ U ω lam1 σ1 n =
        (σ1 : ℂ) * ((conservedF1 U ω 0 : ℂ)).sqrt -
          1 / 2 * (U n * starRingEnd ℂ (U (n - 1)) + starRingEnd ℂ (U n) * U (n - 1)) := by
  have hquad : ∀ n : ℤ,
      (staticEigenPair U ω lam1 σ1 n).1 ^ 2 = eigenQuadA U lam1 n ∧
      (staticEigenPair U ω lam1 σ1 n).2 ^ 2 = eigenQuadB U lam1 n ∧
      (staticEigenPair U ω lam1 σ1 n).1 * (staticEigenPair U ω lam1 σ1 n).2 =
        eigenQuadC U ω σ1 n := by
    intro n
    induction n using Int.induction_on with
    | zero =>
      change (staticEigenBase U ω lam1 σ1).1 ^ 2 = eigenQuadA U lam1 0 ∧
        (staticEigenBase U ω lam1 σ1).2 ^ 2 = eigenQuadB U lam1 0 ∧
        (staticEigenBase U ω lam1 σ1).1 * (staticEigenBase U ω lam1 σ1).2 = eigenQuadC U ω σ1 0
      dsimp only [staticEigenBase]
      have habc := eigenQuad_mul_eq_sq hU hF0 hlam1 hσ hω 0
      split_ifs with hA0
      · have hsqrt_ne : (eigenQuadA U lam1 0).sqrt ≠ 0 := fun hz ↦
          hA0 (by rw [← Complex.sq_sqrt (eigenQuadA U lam1 0), hz, zero_pow two_ne_zero])
        refine ⟨Complex.sq_sqrt _, ?_, mul_div_cancel₀ _ hsqrt_ne⟩
        rw [div_pow, Complex.sq_sqrt, ← habc, mul_div_cancel_left₀ _ hA0]
      · push Not at hA0
        rw [hA0, zero_mul] at habc
        have hC0 : eigenQuadC U ω σ1 0 = 0 := sq_eq_zero_iff.1 habc.symm
        exact ⟨by simp [hA0], Complex.sq_sqrt _, by simp [hC0]⟩
    | succ k ih =>
      obtain ⟨hA, hB, hC⟩ := ih
      obtain ⟨hsA, hsB, hsC⟩ := eigenQuad_step_identities hU hF0 hlam1 hω k
      rw [staticEigenPair_succ U ω hlam1 σ1 k]
      dsimp only [staticEigenFwdStep]
      have hsq := (inv_sqrt_one_add_normSq_sq (U k)).2
      set s : ℂ := ((Real.sqrt (1 + normSq (U k)) : ℝ) : ℂ)⁻¹
      set p := (staticEigenPair U ω lam1 σ1 k).1
      set q := (staticEigenPair U ω lam1 σ1 k).2
      refine ⟨?_, ?_, ?_⟩
      · linear_combination s ^ 2 * (lam1 ^ 2 * hA + 2 * lam1 * U k * hC + U k ^ 2 * hB - hsA) +
          eigenQuadA U lam1 (k + 1) * hsq
      · linear_combination s ^ 2 * (starRingEnd ℂ (U k) ^ 2 * hA -
          2 * lam1⁻¹ * starRingEnd ℂ (U k) * hC + lam1⁻¹ ^ 2 * hB - hsB) +
          eigenQuadB U lam1 (k + 1) * hsq
      · have hll : lam1 * lam1⁻¹ = 1 := mul_inv_cancel₀ hlam1
        linear_combination s ^ 2 * (-lam1 * starRingEnd ℂ (U k) * hA +
          (1 - U k * starRingEnd ℂ (U k)) * hC + lam1⁻¹ * U k * hB + p * q * hll - hsC) +
          eigenQuadC U ω σ1 (k + 1) * hsq
    | pred k ih =>
      obtain ⟨hA, hB, hC⟩ := ih
      set m : ℤ := -(k : ℤ) - 1
      have hm1 : m + 1 = -(k : ℤ) := by omega
      have hbwd : staticEigenPair U ω lam1 σ1 m =
          staticEigenBwdStep U lam1 m (staticEigenPair U ω lam1 σ1 (-(k : ℤ))) := by
        rw [← hm1, staticEigenPair_succ U ω hlam1 σ1 m, staticEigenBwdStep_fwdStep U hlam1 m]
      obtain ⟨hsA, hsB, hsC⟩ := eigenQuad_step_identities hU hF0 hlam1 hω m
      rw [hm1] at hsA hsB hsC
      rw [hbwd]
      dsimp only [staticEigenBwdStep]
      have hsq := (inv_sqrt_one_add_normSq_sq (U m)).2
      have hd_ne : 1 + U m * starRingEnd ℂ (U m) ≠ 0 := by
        have hpos : (0 : ℝ) < 1 + normSq (U m) := by positivity [normSq_nonneg (U m)]
        have hc : ((1 + normSq (U m) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hpos.ne'
        push_cast at hc
        rwa [← mul_conj (U m)] at hc
      set s : ℂ := ((Real.sqrt (1 + normSq (U m)) : ℝ) : ℂ)⁻¹
      set p := (staticEigenPair U ω lam1 σ1 (-(k : ℤ))).1
      set q := (staticEigenPair U ω lam1 σ1 (-(k : ℤ))).2
      have hsq2 : s ^ 2 * (1 + U m * starRingEnd ℂ (U m)) ^ 2 =
          1 + U m * starRingEnd ℂ (U m) := by
        linear_combination (1 + U m * starRingEnd ℂ (U m)) * hsq
      refine ⟨mul_left_cancel₀ hd_ne ?_, mul_left_cancel₀ hd_ne ?_, mul_left_cancel₀ hd_ne ?_⟩
      · calc (1 + U m * starRingEnd ℂ (U m)) * (s * (lam1⁻¹ * p - U m * q)) ^ 2
            = s ^ 2 * (lam1⁻¹ ^ 2 * ((1 + U m * starRingEnd ℂ (U m)) * p ^ 2) -
                2 * lam1⁻¹ * U m * ((1 + U m * starRingEnd ℂ (U m)) * (p * q)) +
                U m ^ 2 * ((1 + U m * starRingEnd ℂ (U m)) * q ^ 2)) := by ring
          _ = s ^ 2 * (1 + U m * starRingEnd ℂ (U m)) ^ 2 * eigenQuadA U lam1 m := by
              rw [hA, hB, hC, hsA, hsB, hsC]; field_simp [hlam1]; ring
          _ = (1 + U m * starRingEnd ℂ (U m)) * eigenQuadA U lam1 m := by rw [hsq2]
      · calc (1 + U m * starRingEnd ℂ (U m)) *
              (s * (starRingEnd ℂ (U m) * p + lam1 * q)) ^ 2
            = s ^ 2 * (starRingEnd ℂ (U m) ^ 2 * ((1 + U m * starRingEnd ℂ (U m)) * p ^ 2) +
                2 * lam1 * starRingEnd ℂ (U m) * ((1 + U m * starRingEnd ℂ (U m)) * (p * q)) +
                lam1 ^ 2 * ((1 + U m * starRingEnd ℂ (U m)) * q ^ 2)) := by ring
          _ = s ^ 2 * (1 + U m * starRingEnd ℂ (U m)) ^ 2 * eigenQuadB U lam1 m := by
              rw [hA, hB, hC, hsA, hsB, hsC]; field_simp [hlam1]; ring
          _ = (1 + U m * starRingEnd ℂ (U m)) * eigenQuadB U lam1 m := by rw [hsq2]
      · calc (1 + U m * starRingEnd ℂ (U m)) *
              ((s * (lam1⁻¹ * p - U m * q)) * (s * (starRingEnd ℂ (U m) * p + lam1 * q)))
            = s ^ 2 * (lam1⁻¹ * starRingEnd ℂ (U m) *
                ((1 + U m * starRingEnd ℂ (U m)) * p ^ 2) +
                (lam1 * lam1⁻¹ - U m * starRingEnd ℂ (U m)) *
                  ((1 + U m * starRingEnd ℂ (U m)) * (p * q)) -
                lam1 * U m * ((1 + U m * starRingEnd ℂ (U m)) * q ^ 2)) := by ring
          _ = s ^ 2 * (1 + U m * starRingEnd ℂ (U m)) ^ 2 * eigenQuadC U ω σ1 m := by
              rw [mul_inv_cancel₀ hlam1, hA, hB, hC, hsA, hsB, hsC]; field_simp [hlam1]; ring
          _ = (1 + U m * starRingEnd ℂ (U m)) * eigenQuadC U ω σ1 m := by rw [hsq2]
  refine ⟨?_, fun n ↦ hquad n⟩
  rw [isStaticSeparatedLaxSolution_iff]
  refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
  · have hstep := staticEigenPair_succ U ω hlam1 σ1 n
    exact ⟨congrArg Prod.fst hstep, congrArg Prod.snd hstep⟩
  · obtain ⟨hA, hB, hC⟩ := hquad n
    dsimp only [canonicalStaticEigenP, canonicalStaticEigenQ]
    dsimp only [eigenQuadA, eigenQuadB, eigenQuadC] at hA hB hC
    rw [separatedLaxW_def, hω]
    exact ⟨by linear_combination -(staticEigenPair U ω lam1 σ1 n).2 * hA +
        (staticEigenPair U ω lam1 σ1 n).1 * hC,
      by linear_combination (staticEigenPair U ω lam1 σ1 n).1 * hB -
        (staticEigenPair U ω lam1 σ1 n).2 * hC⟩

/-- Unconditional existence of a static separated Lax eigenfunction: for every standing-wave
profile with $F_0 = 0$ and every nonzero root $\lambda_1$ of $P(\lambda)$, there exists a static
separated Lax solution satisfying all three squared-eigenfunction identities. -/
theorem exists_staticSeparatedLaxSolution_eigenfunction {U : ℤ → ℂ} {ω : ℝ} {lam1 : ℂ} {σ1 : ℤ}
    (hU : IsStandingWaveProfile U ω) (hF0 : conservedF0 U 0 = 0) (hlam1 : lam1 ≠ 0)
    (hσ : σ1 = 1 ∨ σ1 = -1)
    (hω : (ω : ℂ) = 1 / 2 * (lam1 ^ 2 + lam1⁻¹ ^ 2) +
      (σ1 : ℂ) * ((conservedF1 U ω 0 : ℂ)).sqrt) :
    ∃ P Q : ℤ → ℂ,
      IsStaticSeparatedLaxSolution U ω lam1 P Q ∧
      ∀ n : ℤ,
        P n ^ 2 = lam1 * U n - lam1⁻¹ * U (n - 1) ∧
        Q n ^ 2 = lam1 * starRingEnd ℂ (U (n - 1)) - lam1⁻¹ * starRingEnd ℂ (U n) ∧
        P n * Q n = (σ1 : ℂ) * ((conservedF1 U ω 0 : ℂ)).sqrt -
          1 / 2 * (U n * starRingEnd ℂ (U (n - 1)) + starRingEnd ℂ (U n) * U (n - 1)) :=
  ⟨canonicalStaticEigenP U ω lam1 σ1, canonicalStaticEigenQ U ω lam1 σ1,
    canonicalStaticEigen_spec hU hF0 hlam1 hσ hω⟩

/-- Any static separated Lax solution at $\lambda \neq 0$ that is nonzero at $n = 0$ is
everywhere nonzero on $\mathbb{Z}$. -/
theorem isStaticSeparatedLaxSolution_ne_zero_of_zero {U : ℤ → ℂ} {ω : ℝ} {lam : ℂ}
    (hlam : lam ≠ 0) {P Q : ℤ → ℂ} (hPQ : IsStaticSeparatedLaxSolution U ω lam P Q)
    (h0 : P 0 ≠ 0 ∨ Q 0 ≠ 0) (n : ℤ) : P n ≠ 0 ∨ Q n ≠ 0 := by
  by_contra hneg
  push Not at hneg
  obtain ⟨hsp, _⟩ := (isStaticSeparatedLaxSolution_iff U ω lam P Q).1 hPQ
  have hzero_at_zero : P 0 = 0 ∧ Q 0 = 0 := by
    induction n using Int.induction_on with
    | zero => exact hneg
    | succ m ih =>
      have hb := isStaticSeparatedLaxSolution_back hlam hPQ (m + 1)
      simp only [add_sub_cancel_right, hneg.1, hneg.2, mul_zero, sub_zero, add_zero] at hb
      exact ih hb
    | pred m ih =>
      have hf := hsp (-(m : ℤ) - 1)
      rw [show -(m : ℤ) - 1 + 1 = -(m : ℤ) by omega] at hf
      simp only [hneg.1, hneg.2, mul_zero, add_zero] at hf
      exact ih hf
  exact h0.elim (fun hp ↦ hp hzero_at_zero.1) (fun hq ↦ hq hzero_at_zero.2)

/-- Under the non-degeneracy hypothesis at $n = 0$, the canonical static Lax eigenfunction
satisfies $|P_n|^2 + |Q_n|^2 > 0$ at every site $n \in \mathbb{Z}$. -/
theorem canonicalStaticEigen_normSq_add_pos {U : ℤ → ℂ} {ω : ℝ} {lam1 : ℂ} {σ1 : ℤ}
    (hU : IsStandingWaveProfile U ω) (hF0 : conservedF0 U 0 = 0) (hlam1 : lam1 ≠ 0)
    (hσ : σ1 = 1 ∨ σ1 = -1)
    (hω : (ω : ℂ) = 1 / 2 * (lam1 ^ 2 + lam1⁻¹ ^ 2) +
      (σ1 : ℂ) * ((conservedF1 U ω 0 : ℂ)).sqrt)
    (hnondeg : lam1 * U 0 - lam1⁻¹ * U (-1) ≠ 0 ∨
      lam1 * starRingEnd ℂ (U (-1)) - lam1⁻¹ * starRingEnd ℂ (U 0) ≠ 0) (n : ℤ) :
    0 < normSq (canonicalStaticEigenP U ω lam1 σ1 n) +
      normSq (canonicalStaticEigenQ U ω lam1 σ1 n) := by
  obtain ⟨hstat, hsq⟩ := canonicalStaticEigen_spec hU hF0 hlam1 hσ hω
  obtain ⟨hP0, hQ0, _⟩ := hsq 0
  simp only [zero_sub] at hP0 hQ0
  have h0 : canonicalStaticEigenP U ω lam1 σ1 0 ≠ 0 ∨
      canonicalStaticEigenQ U ω lam1 σ1 0 ≠ 0 :=
    hnondeg.imp (fun hA hp ↦ hA (by rw [← hP0, hp, zero_pow two_ne_zero]))
      (fun hB hq ↦ hB (by rw [← hQ0, hq, zero_pow two_ne_zero]))
  rcases isStaticSeparatedLaxSolution_ne_zero_of_zero hlam1 hstat h0 n with hp | hq
  · exact add_pos_of_pos_of_nonneg (normSq_pos.2 hp) (normSq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (normSq_nonneg _) (normSq_pos.2 hq)

/-- Repaired uniqueness up to a scalar multiple: under the non-degeneracy guard at $n = 0$, every
static separated Lax solution is a scalar multiple of `(canonicalStaticEigenP,
canonicalStaticEigenQ)`. -/
theorem staticSeparatedLaxSolution_eq_smul_of_nondeg {U : ℤ → ℂ} {ω : ℝ} {lam1 : ℂ} {σ1 : ℤ}
    (hU : IsStandingWaveProfile U ω) (hF0 : conservedF0 U 0 = 0) (hlam1 : lam1 ≠ 0)
    (hσ : σ1 = 1 ∨ σ1 = -1)
    (hω : (ω : ℂ) = 1 / 2 * (lam1 ^ 2 + lam1⁻¹ ^ 2) +
      (σ1 : ℂ) * ((conservedF1 U ω 0 : ℂ)).sqrt)
    (hnondeg : lam1 * U 0 - lam1⁻¹ * U (-1) ≠ 0 ∨
      lam1 * starRingEnd ℂ (U (-1)) - lam1⁻¹ * starRingEnd ℂ (U 0) ≠ 0)
    {Ptilde Qtilde : ℤ → ℂ} (hPQ : IsStaticSeparatedLaxSolution U ω lam1 Ptilde Qtilde) :
    ∃ c : ℂ, ∀ n : ℤ,
      Ptilde n = c * canonicalStaticEigenP U ω lam1 σ1 n ∧
      Qtilde n = c * canonicalStaticEigenQ U ω lam1 σ1 n := by
  obtain ⟨hstat, hsq⟩ := canonicalStaticEigen_spec hU hF0 hlam1 hσ hω
  set P := canonicalStaticEigenP U ω lam1 σ1
  set Q := canonicalStaticEigenQ U ω lam1 σ1
  obtain ⟨hsp_can, _⟩ := (isStaticSeparatedLaxSolution_iff U ω lam1 P Q).1 hstat
  obtain ⟨hsp_til, htm_til⟩ := (isStaticSeparatedLaxSolution_iff U ω lam1 Ptilde Qtilde).1 hPQ
  obtain ⟨ht1, ht2⟩ := htm_til 0
  obtain ⟨hP0, hQ0, hPQ0⟩ := hsq 0
  have hW1 : separatedLaxW U lam1 0 - (ω : ℂ) = -(P 0 * Q 0) := by
    rw [hPQ0, separatedLaxW_def, hω]; ring
  rw [hW1, ← hP0] at ht1
  rw [show -lam1 * starRingEnd ℂ (U (0 - 1)) + lam1⁻¹ * starRingEnd ℂ (U 0) = -(Q 0 ^ 2) by
      rw [hQ0]; ring,
    show (ω : ℂ) - separatedLaxW U lam1 0 = P 0 * Q 0 by linear_combination -hW1] at ht2
  have hc0 : ∃ c : ℂ, Ptilde 0 = c * P 0 ∧ Qtilde 0 = c * Q 0 := by
    simp only [zero_sub] at hP0 hQ0
    rcases hnondeg with hA | hB
    · have hp_ne : P 0 ≠ 0 := fun hp ↦ hA (by rw [← hP0, hp, zero_pow two_ne_zero])
      have hprop : P 0 * Qtilde 0 = Q 0 * Ptilde 0 :=
        sub_eq_zero.1 ((mul_eq_zero.1 (by linear_combination ht1 :
          P 0 * (P 0 * Qtilde 0 - Q 0 * Ptilde 0) = 0)).resolve_left hp_ne)
      refine ⟨Ptilde 0 / P 0, (div_mul_cancel₀ _ hp_ne).symm, ?_⟩
      field_simp [hp_ne]; linear_combination hprop
    · have hq_ne : Q 0 ≠ 0 := fun hq ↦ hB (by rw [← hQ0, hq, zero_pow two_ne_zero])
      have hprop : P 0 * Qtilde 0 = Q 0 * Ptilde 0 :=
        sub_eq_zero.1 ((mul_eq_zero.1 (by linear_combination ht2 :
          Q 0 * (P 0 * Qtilde 0 - Q 0 * Ptilde 0) = 0)).resolve_left hq_ne)
      refine ⟨Qtilde 0 / Q 0, ?_, (div_mul_cancel₀ _ hq_ne).symm⟩
      field_simp [hq_ne]; linear_combination -hprop
  obtain ⟨c, hcP0, hcQ0⟩ := hc0
  refine ⟨c, fun n ↦ ?_⟩
  induction n using Int.induction_on with
  | zero => exact ⟨hcP0, hcQ0⟩
  | succ k ih =>
    obtain ⟨hPf_til, hQf_til⟩ := hsp_til k
    obtain ⟨hPf_can, hQf_can⟩ := hsp_can k
    rw [hPf_til, hQf_til, hPf_can, hQf_can, ih.1, ih.2]; exact ⟨by ring, by ring⟩
  | pred k ih =>
    obtain ⟨hPb_til, hQb_til⟩ := isStaticSeparatedLaxSolution_back hlam1 hPQ (-(k : ℤ))
    obtain ⟨hPb_can, hQb_can⟩ := isStaticSeparatedLaxSolution_back hlam1 hstat (-(k : ℤ))
    rw [hPb_til, hQb_til, hPb_can, hQb_can, ih.1, ih.2]; exact ⟨by ring, by ring⟩

/-- Repaired squared-eigenfunction uniqueness under the non-degeneracy guard: any static separated
Lax solution satisfies the squared-eigenfunction system up to a single global constant
$\kappa = c^2 \in \mathbb{C}$ ($\kappa \neq 0$ whenever the eigenfunction is nonzero). -/
theorem lem_relation_repaired {U : ℤ → ℂ} {ω : ℝ} {lam1 : ℂ} {σ1 : ℤ}
    (hU : IsStandingWaveProfile U ω) (hF0 : conservedF0 U 0 = 0) (hlam1 : lam1 ≠ 0)
    (hσ : σ1 = 1 ∨ σ1 = -1)
    (hω : (ω : ℂ) = 1 / 2 * (lam1 ^ 2 + lam1⁻¹ ^ 2) +
      (σ1 : ℂ) * ((conservedF1 U ω 0 : ℂ)).sqrt)
    (hnondeg : lam1 * U 0 - lam1⁻¹ * U (-1) ≠ 0 ∨
      lam1 * starRingEnd ℂ (U (-1)) - lam1⁻¹ * starRingEnd ℂ (U 0) ≠ 0)
    {Ptilde Qtilde : ℤ → ℂ} (hPQ : IsStaticSeparatedLaxSolution U ω lam1 Ptilde Qtilde) :
    ∃ κ : ℂ,
      ((∃ n₀ : ℤ, Ptilde n₀ ≠ 0 ∨ Qtilde n₀ ≠ 0) → κ ≠ 0) ∧
      ∀ n : ℤ,
        Ptilde n ^ 2 = κ * (lam1 * U n - lam1⁻¹ * U (n - 1)) ∧
        Qtilde n ^ 2 = κ * (lam1 * starRingEnd ℂ (U (n - 1)) - lam1⁻¹ * starRingEnd ℂ (U n)) ∧
        Ptilde n * Qtilde n =
          κ * ((σ1 : ℂ) * ((conservedF1 U ω 0 : ℂ)).sqrt -
            1 / 2 * (U n * starRingEnd ℂ (U (n - 1)) + starRingEnd ℂ (U n) * U (n - 1))) := by
  obtain ⟨_, hsq⟩ := canonicalStaticEigen_spec hU hF0 hlam1 hσ hω
  obtain ⟨c, hc⟩ := staticSeparatedLaxSolution_eq_smul_of_nondeg hU hF0 hlam1 hσ hω hnondeg hPQ
  refine ⟨c ^ 2, ?_, fun n ↦ ?_⟩
  · rintro ⟨n₀, hn₀⟩ hc2
    obtain ⟨hPn₀, hQn₀⟩ := hc n₀
    rw [sq_eq_zero_iff.1 hc2, zero_mul] at hPn₀ hQn₀
    exact hn₀.elim (fun hp ↦ hp hPn₀) (fun hq ↦ hq hQn₀)
  · obtain ⟨hcP, hcQ⟩ := hc n
    obtain ⟨hA, hB, hC⟩ := hsq n
    rw [hcP, hcQ, mul_pow, mul_pow, hA, hB]
    refine ⟨rfl, rfl, ?_⟩
    rw [show (c * canonicalStaticEigenP U ω lam1 σ1 n) *
          (c * canonicalStaticEigenQ U ω lam1 σ1 n) =
        c ^ 2 * (canonicalStaticEigenP U ω lam1 σ1 n *
          canonicalStaticEigenQ U ω lam1 σ1 n) by ring, hC]

/-- Counterexample to unguarded squared-eigenfunction uniqueness: on the constant-amplitude
standing wave $U_n = \tan(\pi / 4) = 1$, $\omega = \sec^2(\pi / 4) = 2$ at the root
$\lambda_1 = 1$, $\sigma_1 = +1$, the bounded nonzero static separated Lax eigenfunction
$(P_n, Q_n) = (\cos(\pi n / 4), -\sin(\pi n / 4))$ is not proportional to the identically
vanishing right-hand side of the squared-eigenfunction formulas. -/
theorem lem_relation_constant_wave_counterexample :
    let α : ℝ := Real.pi / 4
    let U : ℤ → ℂ := fun n ↦ (constantProfile α n : ℂ)
    let ω : ℝ := constantFreq α
    let P_ce : ℤ → ℂ := fun n ↦ (Real.cos (Real.pi / 4 * n) : ℂ)
    let Q_ce : ℤ → ℂ := fun n ↦ -(Real.sin (Real.pi / 4 * n) : ℂ)
    (0 < α ∧ α < Real.pi / 2) ∧
    IsStandingWaveProfile U ω ∧
    conservedF0 U 0 = 0 ∧
    conservedF1 U ω 0 = 1 ∧
    (charPolyP ω (conservedF1 U ω 0)).eval 1 = 0 ∧
    (ω : ℂ) = 1 / 2 * ((1 : ℂ) ^ 2 + (1 : ℂ)⁻¹ ^ 2) +
      (1 : ℂ) * ((conservedF1 U ω 0 : ℂ)).sqrt ∧
    IsStaticSeparatedLaxSolution U ω 1 P_ce Q_ce ∧
    P_ce 0 ≠ 0 ∧
    (∀ n : ℤ, ‖P_ce n‖ ≤ 1 ∧ ‖Q_ce n‖ ≤ 1) ∧
    (¬ ∃ c : ℂ, ∀ n : ℤ, P_ce n ^ 2 = c * ((1 : ℂ) * U n - (1 : ℂ)⁻¹ * U (n - 1))) ∧
    (¬ ∃ c : ℂ, c ≠ 0 ∧ ∀ n : ℤ, c * P_ce n ^ 2 = (1 : ℂ) * U n - (1 : ℂ)⁻¹ * U (n - 1)) := by
  dsimp only
  have hpi : 0 < Real.pi := Real.pi_pos
  have hα0 : 0 < Real.pi / 4 := by linarith
  have hαpi : Real.pi / 4 < Real.pi / 2 := by linarith
  have htan : Real.tan (Real.pi / 4) = 1 := Real.tan_pi_div_four
  have hcos : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hsin : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have hU_val : ∀ n : ℤ, (constantProfile (Real.pi / 4) n : ℂ) = 1 := fun n ↦ by
    rw [constantProfile_def, htan, ofReal_one]
  have hω_val : constantFreq (Real.pi / 4) = 2 := by
    rw [constantFreq_def, hcos, inv_div, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hF1_val : conservedF1 (fun n ↦ (constantProfile (Real.pi / 4) n : ℂ))
      (constantFreq (Real.pi / 4)) 0 = 1 := by
    rw [conservedF1_constant hα0 hαpi 0, htan]; norm_num
  refine ⟨⟨hα0, hαpi⟩, isStandingWaveProfile_constant hα0 hαpi,
    conservedF0_constant (Real.pi / 4) 0, hF1_val, ?_, ?_, ?_, by simp, ?_, ?_, ?_⟩
  · rw [hF1_val, hω_val, eval_charPolyP]; norm_num
  · rw [hF1_val, hω_val, ofReal_one, Complex.sqrt_one]; norm_num
  · rw [isStaticSeparatedLaxSolution_iff]
    have hs : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
      rw [← ofReal_inv]
      congr 1
      have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
      apply mul_left_cancel₀ hs2
      rw [mul_inv_cancel₀ hs2, show Real.sqrt 2 * (Real.sqrt 2 / 2) = Real.sqrt 2 ^ 2 / 2 by ring,
        Real.sq_sqrt (by norm_num)]
      norm_num
    refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
    · dsimp only
      rw [hU_val, normSq_one, show (1 + 1 : ℝ) = 2 by norm_num, hs, map_one, inv_one, one_mul,
        one_mul, show Real.pi / 4 * ((n + 1 : ℤ) : ℝ) = Real.pi / 4 * (n : ℝ) + Real.pi / 4 by
          push_cast; ring, Real.cos_add, Real.sin_add, hcos, hsin]
      push_cast
      exact ⟨by ring, by ring⟩
    · simp only [hU_val, hω_val, separatedLaxW_def, map_one, inv_one, one_pow, mul_one]
      exact ⟨by norm_num, by norm_num⟩
  · intro n
    exact ⟨by rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one _,
      by rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_sin_le_one _⟩
  · rintro ⟨c, hc⟩
    have h0 := hc 0
    simp only [hU_val, Int.cast_zero, mul_zero, Real.cos_zero, ofReal_one, one_pow, inv_one,
      mul_one, sub_self] at h0
    exact one_ne_zero h0
  · rintro ⟨c, hc_ne, hc⟩
    have h0 := hc 0
    simp only [hU_val, Int.cast_zero, mul_zero, Real.cos_zero, ofReal_one, one_pow, inv_one,
      mul_one, sub_self] at h0
    exact hc_ne h0

/-- Any static separated Lax eigenfunction generates a $\Lambda = 0$ solution of the spectral
stability problem via the first squared-eigenfunction branch. -/
theorem isSpectralStabilityEigenfunction_zero_of_static {U : ℤ → ℂ} {ω : ℝ}
    (hU : IsStandingWaveProfile U ω) {lam1 : ℂ} (hlam1 : lam1 ≠ 0) {P Q : ℤ → ℂ}
    (hPQ : IsStaticSeparatedLaxSolution U ω lam1 P Q) :
    IsSpectralStabilityEigenfunction U ω 0
      (fun n ↦ lam1 * P n ^ 2 + U n * P n * Q n)
      (fun n ↦ -lam1⁻¹ * Q n ^ 2 + starRingEnd ℂ (U n) * P n * Q n) := by
  have hsep : IsSeparatedLaxSolution U ω lam1
      (fun t n ↦ P n * exp (0 * (t : ℂ)))
      (fun t n ↦ Q n * exp (0 * (t : ℂ))) := by
    simpa only [zero_mul, Complex.exp_zero, mul_one] using
      (isSeparatedLaxSolution_const_iff U ω lam1 P Q).2 hPQ
  simpa only [mul_zero] using isSpectralStabilityEigenfunction_of_separated hU hlam1 0 hsep

/-- Any static separated Lax eigenfunction also generates the conjugate $\Lambda = 0$ solution of
the spectral stability problem. -/
theorem isSpectralStabilityEigenfunction_zero_conj_of_static {U : ℤ → ℂ} {ω : ℝ}
    (hU : IsStandingWaveProfile U ω) {lam1 : ℂ} (hlam1 : lam1 ≠ 0) {P Q : ℤ → ℂ}
    (hPQ : IsStaticSeparatedLaxSolution U ω lam1 P Q) :
    IsSpectralStabilityEigenfunction U ω 0
      (fun n ↦ -(starRingEnd ℂ lam1)⁻¹ * starRingEnd ℂ (Q n) ^ 2 +
        U n * starRingEnd ℂ (P n) * starRingEnd ℂ (Q n))
      (fun n ↦ starRingEnd ℂ lam1 * starRingEnd ℂ (P n) ^ 2 +
        starRingEnd ℂ (U n) * starRingEnd ℂ (P n) * starRingEnd ℂ (Q n)) := by
  have hsep : IsSeparatedLaxSolution U ω lam1
      (fun t n ↦ P n * exp (0 * (t : ℂ)))
      (fun t n ↦ Q n * exp (0 * (t : ℂ))) := by
    simpa only [zero_mul, Complex.exp_zero, mul_one] using
      (isSeparatedLaxSolution_const_iff U ω lam1 P Q).2 hPQ
  simpa only [map_zero, mul_zero] using
    isSpectralStabilityEigenfunction_conj_of_separated hU hlam1 0 hsep

private theorem nodup_eight_symm_roots {r₁ r₂ : ℂ} (hr₁0 : 0 < ‖r₁‖) (hr₁1 : ‖r₁‖ < 1)
    (hr₂0 : 0 < ‖r₂‖) (hr₂1 : ‖r₂‖ < 1) (hsq : r₁ ^ 2 ≠ r₂ ^ 2) :
    ([r₁, -r₁, r₁⁻¹, -r₁⁻¹, r₂, -r₂, r₂⁻¹, -r₂⁻¹] : List ℂ).Nodup := by
  have hr₁_ne : r₁ ≠ 0 := norm_pos_iff.1 hr₁0
  have hr₂_ne : r₂ ≠ 0 := norm_pos_iff.1 hr₂0
  have h1_r₁i : 1 < ‖r₁‖⁻¹ := (one_lt_inv₀ hr₁0).2 hr₁1
  have h1_r₂i : 1 < ‖r₂‖⁻¹ := (one_lt_inv₀ hr₂0).2 hr₂1
  have hne_norm : ∀ {u v : ℂ}, ‖u‖ < 1 → 1 < ‖v‖ → u ≠ v := fun hu hv h ↦ by
    rw [h] at hu; linarith
  have hsq_ne : ∀ {u v : ℂ}, u ^ 2 = r₁ ^ 2 → v ^ 2 = r₂ ^ 2 → u ≠ v := fun hu hv h ↦
    hsq (by rw [← hu, h, hv])
  have hneg_self : ∀ {u : ℂ}, u ≠ 0 → u ≠ -u := fun hu h ↦
    hu (by linear_combination 1 / 2 * h)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true]
  refine ⟨⟨hneg_self hr₁_ne,
      hne_norm hr₁1 (by simpa only [norm_inv] using h1_r₁i),
      hne_norm hr₁1 (by simpa only [norm_neg, norm_inv] using h1_r₁i),
      hsq_ne rfl rfl, hsq_ne rfl (neg_sq r₂),
      hne_norm hr₁1 (by simpa only [norm_inv] using h1_r₂i),
      hne_norm hr₁1 (by simpa only [norm_neg, norm_inv] using h1_r₂i)⟩,
    ⟨hne_norm (by simpa only [norm_neg] using hr₁1) (by simpa only [norm_inv] using h1_r₁i),
      hne_norm (by simpa only [norm_neg] using hr₁1)
        (by simpa only [norm_neg, norm_inv] using h1_r₁i),
      hsq_ne (neg_sq r₁) rfl, hsq_ne (neg_sq r₁) (neg_sq r₂),
      hne_norm (by simpa only [norm_neg] using hr₁1) (by simpa only [norm_inv] using h1_r₂i),
      hne_norm (by simpa only [norm_neg] using hr₁1)
        (by simpa only [norm_neg, norm_inv] using h1_r₂i)⟩,
    ⟨hneg_self (inv_ne_zero hr₁_ne),
      (hne_norm hr₂1 (by simpa only [norm_inv] using h1_r₁i)).symm,
      (hne_norm (by simpa only [norm_neg] using hr₂1)
        (by simpa only [norm_inv] using h1_r₁i)).symm,
      fun h ↦ hsq_ne rfl rfl (inv_injective h),
      fun h ↦ hsq_ne rfl (neg_sq r₂) (inv_injective (by rwa [← inv_neg] at h))⟩,
    ⟨(hne_norm hr₂1 (by simpa only [norm_neg, norm_inv] using h1_r₁i)).symm,
      (hne_norm (by simpa only [norm_neg] using hr₂1)
        (by simpa only [norm_neg, norm_inv] using h1_r₁i)).symm,
      fun h ↦ hsq_ne (neg_sq r₁) rfl (inv_injective (by rwa [← inv_neg] at h)),
      fun h ↦ hsq_ne (neg_sq r₁) (neg_sq r₂)
        (inv_injective (by rwa [← inv_neg, ← inv_neg] at h))⟩,
    ⟨hneg_self hr₂_ne,
      hne_norm hr₂1 (by simpa only [norm_inv] using h1_r₂i),
      hne_norm hr₂1 (by simpa only [norm_neg, norm_inv] using h1_r₂i)⟩,
    ⟨hne_norm (by simpa only [norm_neg] using hr₂1) (by simpa only [norm_inv] using h1_r₂i),
      hne_norm (by simpa only [norm_neg] using hr₂1)
        (by simpa only [norm_neg, norm_inv] using h1_r₂i)⟩,
    hneg_self (inv_ne_zero hr₂_ne)⟩

/-! ### Explicit band-endpoint roots for the dnoidal wave -/

/-- Smaller positive root $\lambda_1 \in (0, 1)$ of $P(\lambda)$ for the dnoidal wave
($\sigma_1 = -1$). -/
noncomputable def dnoidalRoot1 (α k : ℝ) : ℝ :=
  Real.sqrt ((1 - jacobiSn k α) * (jacobiDn k α - Real.sqrt (1 - k ^ 2) * jacobiSn k α)) /
    jacobiCn k α

/-- Larger positive root $\lambda_2 \in (\lambda_1, 1)$ of $P(\lambda)$ for the dnoidal wave
($\sigma_1 = +1$). -/
noncomputable def dnoidalRoot2 (α k : ℝ) : ℝ :=
  Real.sqrt ((1 - jacobiSn k α) * (jacobiDn k α + Real.sqrt (1 - k ^ 2) * jacobiSn k α)) /
    jacobiCn k α

theorem dnoidalRoot1_def (α k : ℝ) :
    dnoidalRoot1 α k =
      Real.sqrt ((1 - jacobiSn k α) * (jacobiDn k α - Real.sqrt (1 - k ^ 2) * jacobiSn k α)) /
        jacobiCn k α := by
  rfl

theorem dnoidalRoot2_def (α k : ℝ) :
    dnoidalRoot2 α k =
      Real.sqrt ((1 - jacobiSn k α) * (jacobiDn k α + Real.sqrt (1 - k ^ 2) * jacobiSn k α)) /
        jacobiCn k α := by
  rfl

private theorem jacobiDn_sub_mul_add_eq_jacobiCn_sq {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    (α : ℝ) :
    (jacobiDn k α - Real.sqrt (1 - k ^ 2) * jacobiSn k α) *
      (jacobiDn k α + Real.sqrt (1 - k ^ 2) * jacobiSn k α) = jacobiCn k α ^ 2 := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  calc (jacobiDn k α - Real.sqrt (1 - k ^ 2) * jacobiSn k α) *
        (jacobiDn k α + Real.sqrt (1 - k ^ 2) * jacobiSn k α)
      = jacobiDn k α ^ 2 - Real.sqrt (1 - k ^ 2) ^ 2 * jacobiSn k α ^ 2 := by ring
    _ = jacobiCn k α ^ 2 := by
        rw [jacobiDn_sq hk2.le α, Real.sq_sqrt (by linarith)]
        linarith [jacobiSn_sq_add_jacobiCn_sq k α]

/-- Square of `dnoidalRoot1`. -/
theorem dnoidalRoot1_sq {α k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hα0 : 0 < α)
    (hαK : α < legendreK k) :
    dnoidalRoot1 α k ^ 2 =
      (1 - jacobiSn k α) * (jacobiDn k α - Real.sqrt (1 - k ^ 2) * jacobiSn k α) /
        jacobiCn k α ^ 2 := by
  obtain ⟨hsn0, hsn1, _, _, hdn_low, _⟩ := jacobiElliptic_bounds_Ioo_legendreK hk0 hk1 hα0 hαK
  have hk_comp_pos : 0 < Real.sqrt (1 - k ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have hfactor : 0 < jacobiDn k α - Real.sqrt (1 - k ^ 2) * jacobiSn k α := by nlinarith
  rw [dnoidalRoot1_def, div_pow, Real.sq_sqrt (mul_nonneg (by linarith) hfactor.le)]

/-- Square of `dnoidalRoot2`. -/
theorem dnoidalRoot2_sq {α k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hα0 : 0 < α)
    (hαK : α < legendreK k) :
    dnoidalRoot2 α k ^ 2 =
      (1 - jacobiSn k α) * (jacobiDn k α + Real.sqrt (1 - k ^ 2) * jacobiSn k α) /
        jacobiCn k α ^ 2 := by
  obtain ⟨hsn0, hsn1, _, _, hdn_low, _⟩ := jacobiElliptic_bounds_Ioo_legendreK hk0 hk1 hα0 hαK
  have hk_comp_pos : 0 < Real.sqrt (1 - k ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have hfactor : 0 < jacobiDn k α + Real.sqrt (1 - k ^ 2) * jacobiSn k α := by nlinarith
  rw [dnoidalRoot2_def, div_pow, Real.sq_sqrt (mul_nonneg (by linarith) hfactor.le)]

/-- Strict ordering $0 < \lambda_1 < \lambda_2 < 1 < \lambda_2^{-1} < \lambda_1^{-1}$ of the
positive dnoidal roots and their reciprocals. -/
theorem dnoidalRoots_strict_order {α k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hα0 : 0 < α)
    (hαK : α < legendreK k) :
    0 < dnoidalRoot1 α k ∧
    dnoidalRoot1 α k < dnoidalRoot2 α k ∧
    dnoidalRoot2 α k < 1 ∧
    1 < (dnoidalRoot2 α k)⁻¹ ∧
    (dnoidalRoot2 α k)⁻¹ < (dnoidalRoot1 α k)⁻¹ := by
  obtain ⟨hsn0, hsn1, hcn0, _, hdn_low, hdn_high⟩ :=
    jacobiElliptic_bounds_Ioo_legendreK hk0 hk1 hα0 hαK
  have hk_comp_pos : 0 < Real.sqrt (1 - k ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have hk_comp_lt : Real.sqrt (1 - k ^ 2) < 1 :=
    (Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)).trans_eq Real.sqrt_one
  have h1msn : 0 < 1 - jacobiSn k α := by linarith
  have hf1 : 0 < jacobiDn k α - Real.sqrt (1 - k ^ 2) * jacobiSn k α := by nlinarith
  have hf2 : 0 < jacobiDn k α + Real.sqrt (1 - k ^ 2) * jacobiSn k α := by nlinarith
  have hrad1 : 0 < (1 - jacobiSn k α) * (jacobiDn k α - Real.sqrt (1 - k ^ 2) * jacobiSn k α) :=
    mul_pos h1msn hf1
  have hr1_pos : 0 < dnoidalRoot1 α k := by
    rw [dnoidalRoot1_def]; exact div_pos (Real.sqrt_pos.2 hrad1) hcn0
  have hr1_lt_r2 : dnoidalRoot1 α k < dnoidalRoot2 α k := by
    rw [dnoidalRoot1_def, dnoidalRoot2_def]
    refine div_lt_div_of_pos_right (Real.sqrt_lt_sqrt hrad1.le ?_) hcn0
    have hprod_pos : 0 < Real.sqrt (1 - k ^ 2) * jacobiSn k α := mul_pos hk_comp_pos hsn0
    nlinarith
  have hr2_lt_one : dnoidalRoot2 α k < 1 := by
    rw [dnoidalRoot2_def, div_lt_one hcn0]
    have hsc : jacobiCn k α ^ 2 = (1 - jacobiSn k α) * (1 + jacobiSn k α) := by
      linarith [jacobiSn_sq_add_jacobiCn_sq k α]
    have hlt_sq :
        (1 - jacobiSn k α) * (jacobiDn k α + Real.sqrt (1 - k ^ 2) * jacobiSn k α) <
          jacobiCn k α ^ 2 := by
      rw [hsc]; exact mul_lt_mul_of_pos_left (by nlinarith) h1msn
    exact (Real.sqrt_lt_sqrt (mul_nonneg h1msn.le hf2.le) hlt_sq).trans_eq (Real.sqrt_sq hcn0.le)
  have hr2_pos : 0 < dnoidalRoot2 α k := hr1_pos.trans hr1_lt_r2
  exact ⟨hr1_pos, hr1_lt_r2, hr2_lt_one, (one_lt_inv₀ hr2_pos).2 hr2_lt_one,
    inv_strictAnti₀ hr1_pos hr1_lt_r2⟩

/-- Principal square root of $F_1$ for the dnoidal wave. -/
theorem sqrt_conservedF1_dnoidal {α k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hα0 : 0 < α)
    (hαK : α < legendreK k) :
    ((conservedF1 (fun m ↦ (dnoidalProfile α k m : ℂ)) (dnoidalFreq α k) 0 : ℂ)).sqrt =
      ((Real.sqrt (1 - k ^ 2) * (jacobiSn k α / jacobiCn k α) ^ 2 : ℝ) : ℂ) := by
  rw [conservedF1_dnoidal hk0 hk1 hα0 hαK 0]
  set r : ℝ := Real.sqrt (1 - k ^ 2) * (jacobiSn k α / jacobiCn k α) ^ 2
  have hr_nn : 0 ≤ r := by dsimp only [r]; positivity
  have hsq : (1 - k ^ 2) * (jacobiSn k α / jacobiCn k α) ^ 4 = r ^ 2 := by
    dsimp only [r]; rw [mul_pow, Real.sq_sqrt (by nlinarith)]; ring
  rw [hsq]
  have hc_nn : (0 : ℂ) ≤ ((r ^ 2 : ℝ) : ℂ) := Complex.zero_le_real.2 (sq_nonneg r)
  rw [Complex.sqrt_of_nonneg hc_nn, ofReal_re, Real.sqrt_sq hr_nn]

/-- Root-frequency relation for `dnoidalRoot1` with branch $\sigma_1 = -1$. -/
theorem dnoidalRoot1_omega_relation {α k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hα0 : 0 < α)
    (hαK : α < legendreK k) :
    (dnoidalFreq α k : ℂ) =
      1 / 2 * ((dnoidalRoot1 α k : ℂ) ^ 2 + (dnoidalRoot1 α k : ℂ)⁻¹ ^ 2) +
        ((-1 : ℤ) : ℂ) *
          ((conservedF1 (fun m ↦ (dnoidalProfile α k m : ℂ)) (dnoidalFreq α k) 0 : ℂ)).sqrt := by
  obtain ⟨_, hsn1, hcn0, _, hdn_low, _⟩ := jacobiElliptic_bounds_Ioo_legendreK hk0 hk1 hα0 hαK
  rw [sqrt_conservedF1_dnoidal hk0 hk1 hα0 hαK]
  have h1msn : 1 - jacobiSn k α ≠ 0 := by linarith
  have hcn_ne : jacobiCn k α ≠ 0 := hcn0.ne'
  have hk_comp_pos : 0 < Real.sqrt (1 - k ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have hf1_ne : jacobiDn k α - Real.sqrt (1 - k ^ 2) * jacobiSn k α ≠ 0 := by nlinarith
  have hprod := jacobiDn_sub_mul_add_eq_jacobiCn_sq hk0.le hk1 α
  have hsc : (1 - jacobiSn k α) * (1 + jacobiSn k α) = jacobiCn k α ^ 2 := by
    linarith [jacobiSn_sq_add_jacobiCn_sq k α]
  have hr1_sq := dnoidalRoot1_sq hk0 hk1 hα0 hαK
  have hr1_inv_sq : (dnoidalRoot1 α k)⁻¹ ^ 2 =
      (1 + jacobiSn k α) * (jacobiDn k α + Real.sqrt (1 - k ^ 2) * jacobiSn k α) /
        jacobiCn k α ^ 2 := by
    rw [inv_pow, hr1_sq, inv_div,
      div_eq_div_iff (mul_ne_zero h1msn hf1_ne) (pow_ne_zero 2 hcn_ne)]
    linear_combination -jacobiCn k α ^ 2 * hprod -
      (jacobiDn k α - Real.sqrt (1 - k ^ 2) * jacobiSn k α) *
        (jacobiDn k α + Real.sqrt (1 - k ^ 2) * jacobiSn k α) * hsc
  have hreal : dnoidalFreq α k =
      1 / 2 * (dnoidalRoot1 α k ^ 2 + (dnoidalRoot1 α k)⁻¹ ^ 2) -
        Real.sqrt (1 - k ^ 2) * (jacobiSn k α / jacobiCn k α) ^ 2 := by
    rw [dnoidalFreq_def, hr1_sq, hr1_inv_sq]; field_simp [hcn_ne]; ring
  have hcast := congrArg (fun x : ℝ ↦ (x : ℂ)) hreal
  push_cast at hcast ⊢; linear_combination hcast

/-- Root-frequency relation for `dnoidalRoot2` with branch $\sigma_1 = +1$. -/
theorem dnoidalRoot2_omega_relation {α k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hα0 : 0 < α)
    (hαK : α < legendreK k) :
    (dnoidalFreq α k : ℂ) =
      1 / 2 * ((dnoidalRoot2 α k : ℂ) ^ 2 + (dnoidalRoot2 α k : ℂ)⁻¹ ^ 2) +
        ((1 : ℤ) : ℂ) *
          ((conservedF1 (fun m ↦ (dnoidalProfile α k m : ℂ)) (dnoidalFreq α k) 0 : ℂ)).sqrt := by
  obtain ⟨_, hsn1, hcn0, _, hdn_low, _⟩ := jacobiElliptic_bounds_Ioo_legendreK hk0 hk1 hα0 hαK
  rw [sqrt_conservedF1_dnoidal hk0 hk1 hα0 hαK]
  have h1msn : 1 - jacobiSn k α ≠ 0 := by linarith
  have hcn_ne : jacobiCn k α ≠ 0 := hcn0.ne'
  have hk_comp_pos : 0 < Real.sqrt (1 - k ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have hf2_ne : jacobiDn k α + Real.sqrt (1 - k ^ 2) * jacobiSn k α ≠ 0 := by nlinarith
  have hprod := jacobiDn_sub_mul_add_eq_jacobiCn_sq hk0.le hk1 α
  have hsc : (1 - jacobiSn k α) * (1 + jacobiSn k α) = jacobiCn k α ^ 2 := by
    linarith [jacobiSn_sq_add_jacobiCn_sq k α]
  have hr2_sq := dnoidalRoot2_sq hk0 hk1 hα0 hαK
  have hr2_inv_sq : (dnoidalRoot2 α k)⁻¹ ^ 2 =
      (1 + jacobiSn k α) * (jacobiDn k α - Real.sqrt (1 - k ^ 2) * jacobiSn k α) /
        jacobiCn k α ^ 2 := by
    rw [inv_pow, hr2_sq, inv_div,
      div_eq_div_iff (mul_ne_zero h1msn hf2_ne) (pow_ne_zero 2 hcn_ne)]
    linear_combination -jacobiCn k α ^ 2 * hprod -
      (jacobiDn k α - Real.sqrt (1 - k ^ 2) * jacobiSn k α) *
        (jacobiDn k α + Real.sqrt (1 - k ^ 2) * jacobiSn k α) * hsc
  have hreal : dnoidalFreq α k =
      1 / 2 * (dnoidalRoot2 α k ^ 2 + (dnoidalRoot2 α k)⁻¹ ^ 2) +
        Real.sqrt (1 - k ^ 2) * (jacobiSn k α / jacobiCn k α) ^ 2 := by
    rw [dnoidalFreq_def, hr2_sq, hr2_inv_sq]; field_simp [hcn_ne]; ring
  have hcast := congrArg (fun x : ℝ ↦ (x : ℂ)) hreal
  push_cast at hcast ⊢; linear_combination hcast

/-- Complete monic $8$-linear-factor factorization of $P(\lambda)$ for the dnoidal wave. -/
theorem charPolyP_dnoidal_eq_prod_eight_factors {α k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (hα0 : 0 < α) (hαK : α < legendreK k) :
    let r₁ : ℂ := (dnoidalRoot1 α k : ℂ)
    let r₂ : ℂ := (dnoidalRoot2 α k : ℂ)
    charPolyP (dnoidalFreq α k) ((1 - k ^ 2) * (jacobiSn k α / jacobiCn k α) ^ 4) =
      (X - C r₁) * (X + C r₁) * (X - C r₁⁻¹) * (X + C r₁⁻¹) *
        (X - C r₂) * (X + C r₂) * (X - C r₂⁻¹) * (X + C r₂⁻¹) := by
  obtain ⟨hr1_pos, hr1_lt_r2, _, _, _⟩ := dnoidalRoots_strict_order hk0 hk1 hα0 hαK
  have hr1_ne : (dnoidalRoot1 α k : ℂ) ≠ 0 := ofReal_ne_zero.2 hr1_pos.ne'
  have hr2_ne : (dnoidalRoot2 α k : ℂ) ≠ 0 := ofReal_ne_zero.2 (hr1_pos.trans hr1_lt_r2).ne'
  have hF1 := conservedF1_dnoidal hk0 hk1 hα0 hαK 0
  have hω1 := dnoidalRoot1_omega_relation hk0 hk1 hα0 hαK
  have hω2 := dnoidalRoot2_omega_relation hk0 hk1 hα0 hαK
  rw [hF1, Int.cast_neg, Int.cast_one] at hω1
  rw [hF1, Int.cast_one] at hω2
  exact charPolyP_eq_prod_eight_factors hr1_ne hr2_ne (by linear_combination hω1)
    (by linear_combination hω2)

/-- All eight values $\pm \lambda_1, \pm \lambda_1^{-1}, \pm \lambda_2, \pm \lambda_2^{-1}$ are
roots of $P(\lambda)$ for the dnoidal wave, and all eight are pairwise distinct. -/
theorem eval_charPolyP_dnoidal_eight_roots {α k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (hα0 : 0 < α) (hαK : α < legendreK k) :
    let r₁ : ℂ := (dnoidalRoot1 α k : ℂ)
    let r₂ : ℂ := (dnoidalRoot2 α k : ℂ)
    let roots : List ℂ := [r₁, -r₁, r₁⁻¹, -r₁⁻¹, r₂, -r₂, r₂⁻¹, -r₂⁻¹]
    roots.Nodup ∧
      ∀ r ∈ roots,
        (charPolyP (dnoidalFreq α k)
          ((1 - k ^ 2) * (jacobiSn k α / jacobiCn k α) ^ 4)).eval r = 0 := by
  dsimp only
  obtain ⟨hr1_pos, hr1_lt_r2, hr2_lt_1, _, _⟩ := dnoidalRoots_strict_order hk0 hk1 hα0 hαK
  have hr2_pos : 0 < dnoidalRoot2 α k := hr1_pos.trans hr1_lt_r2
  have hn1 : ‖(dnoidalRoot1 α k : ℂ)‖ = dnoidalRoot1 α k := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr1_pos.le]
  have hn2 : ‖(dnoidalRoot2 α k : ℂ)‖ = dnoidalRoot2 α k := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr2_pos.le]
  have hsq_ne : (dnoidalRoot1 α k : ℂ) ^ 2 ≠ (dnoidalRoot2 α k : ℂ) ^ 2 := fun h ↦ by
    rw [← ofReal_pow, ← ofReal_pow] at h
    have hre := ofReal_inj.1 h
    nlinarith
  refine ⟨nodup_eight_symm_roots (by rwa [hn1]) (by rw [hn1]; exact hr1_lt_r2.trans hr2_lt_1)
    (by rwa [hn2]) (by rwa [hn2]) hsq_ne, fun r hr ↦ ?_⟩
  rw [charPolyP_dnoidal_eq_prod_eight_factors hk0 hk1 hα0 hαK]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  simp only [eval_mul, eval_sub, eval_add, eval_X, eval_C]
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> ring

/-- Non-degeneracy of any positive spectral parameter $r \in (0, 1)$ on the dnoidal background at
$n = 0$. -/
theorem dnoidalRoot_nondeg_of_mem_Ioo {α k r : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hα0 : 0 < α)
    (hαK : α < legendreK k) (hr0 : 0 < r) (hr1 : r < 1) :
    (r : ℂ) * starRingEnd ℂ (dnoidalProfile α k (-1) : ℂ) -
        (r : ℂ)⁻¹ * starRingEnd ℂ (dnoidalProfile α k 0 : ℂ) ≠ 0 := by
  obtain ⟨hsn0, _, hcn0, _, _, hdn_high⟩ := jacobiElliptic_bounds_Ioo_legendreK hk0 hk1 hα0 hαK
  have h1_lt_inv : 1 < r⁻¹ := (one_lt_inv₀ hr0).2 hr1
  have hdn_pos : 0 < jacobiDn k α := jacobiDn_pos (by nlinarith) α
  have hamp_pos : 0 < jacobiSn k α / jacobiCn k α := div_pos hsn0 hcn0
  have hreal_neg : r * dnoidalProfile α k (-1) - r⁻¹ * dnoidalProfile α k 0 < 0 := by
    rw [dnoidalProfile_def, dnoidalProfile_def]
    simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one, jacobiDn_neg, Int.cast_zero,
      mul_zero, jacobiDn_zero]
    rw [show r * (jacobiSn k α / jacobiCn k α * jacobiDn k α) -
          r⁻¹ * (jacobiSn k α / jacobiCn k α) =
        (jacobiSn k α / jacobiCn k α) * (r * jacobiDn k α - r⁻¹) by ring]
    exact mul_neg_of_pos_of_neg hamp_pos (by nlinarith)
  simp only [conj_ofReal, ← ofReal_inv, ← ofReal_mul, ← ofReal_sub]
  exact ofReal_ne_zero.2 hreal_neg.ne

/-- Non-degeneracy of `dnoidalRoot1` at $n = 0$. -/
theorem dnoidalRoot1_nondeg {α k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hα0 : 0 < α)
    (hαK : α < legendreK k) :
    (dnoidalRoot1 α k : ℂ) * (dnoidalProfile α k 0 : ℂ) -
        (dnoidalRoot1 α k : ℂ)⁻¹ * (dnoidalProfile α k (-1) : ℂ) ≠ 0 ∨
      (dnoidalRoot1 α k : ℂ) * starRingEnd ℂ (dnoidalProfile α k (-1) : ℂ) -
        (dnoidalRoot1 α k : ℂ)⁻¹ * starRingEnd ℂ (dnoidalProfile α k 0 : ℂ) ≠ 0 := by
  obtain ⟨hr1_pos, hr1_lt_r2, hr2_lt_1, _, _⟩ := dnoidalRoots_strict_order hk0 hk1 hα0 hαK
  exact Or.inr (dnoidalRoot_nondeg_of_mem_Ioo hk0 hk1 hα0 hαK hr1_pos (hr1_lt_r2.trans hr2_lt_1))

/-- Non-degeneracy of `dnoidalRoot2` at $n = 0$. -/
theorem dnoidalRoot2_nondeg {α k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hα0 : 0 < α)
    (hαK : α < legendreK k) :
    (dnoidalRoot2 α k : ℂ) * (dnoidalProfile α k 0 : ℂ) -
        (dnoidalRoot2 α k : ℂ)⁻¹ * (dnoidalProfile α k (-1) : ℂ) ≠ 0 ∨
      (dnoidalRoot2 α k : ℂ) * starRingEnd ℂ (dnoidalProfile α k (-1) : ℂ) -
        (dnoidalRoot2 α k : ℂ)⁻¹ * starRingEnd ℂ (dnoidalProfile α k 0 : ℂ) ≠ 0 := by
  obtain ⟨hr1_pos, hr1_lt_r2, hr2_lt_1, _, _⟩ := dnoidalRoots_strict_order hk0 hk1 hα0 hαK
  exact Or.inr (dnoidalRoot_nondeg_of_mem_Ioo hk0 hk1 hα0 hαK (hr1_pos.trans hr1_lt_r2) hr2_lt_1)

/-! ### Explicit complex band-endpoint root for the cnoidal wave -/

/-- Complex band-endpoint root $\lambda_1$ of $P(\lambda)$ in the open unit disk for the cnoidal
wave ($\sigma_1 = +1$). -/
noncomputable def cnoidalRoot (α k : ℝ) : ℂ :=
  ((1 - k * jacobiSn k α : ℝ) *
    ((jacobiCn k α : ℂ) + I * (Real.sqrt (1 - k ^ 2) * jacobiSn k α : ℝ))).sqrt /
    (jacobiDn k α : ℂ)

theorem cnoidalRoot_def (α k : ℝ) :
    cnoidalRoot α k =
      ((1 - k * jacobiSn k α : ℝ) *
        ((jacobiCn k α : ℂ) + I * (Real.sqrt (1 - k ^ 2) * jacobiSn k α : ℝ))).sqrt /
        (jacobiDn k α : ℂ) := by
  rfl

/-- Square of `cnoidalRoot`. -/
theorem cnoidalRoot_sq (α k : ℝ) :
    cnoidalRoot α k ^ 2 =
      (1 - k * jacobiSn k α : ℝ) *
        ((jacobiCn k α : ℂ) + I * (Real.sqrt (1 - k ^ 2) * jacobiSn k α : ℝ)) /
        (jacobiDn k α : ℂ) ^ 2 := by
  rw [cnoidalRoot_def, div_pow, Complex.sq_sqrt]

/-- Squared modulus identity
$|\mathrm{cn}(\alpha; k) + i \sqrt{1 - k^2}\,\mathrm{sn}(\alpha; k)|^2 = \mathrm{dn}^2(\alpha; k)$.
-/
theorem normSq_jacobiCn_add_I_sqrt_mul_jacobiSn {α k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) :
    normSq ((jacobiCn k α : ℂ) + I * (Real.sqrt (1 - k ^ 2) * jacobiSn k α : ℝ)) =
      jacobiDn k α ^ 2 := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  have hre : ((jacobiCn k α : ℂ) + I * (Real.sqrt (1 - k ^ 2) * jacobiSn k α : ℝ)).re =
      jacobiCn k α := by simp
  have him : ((jacobiCn k α : ℂ) + I * (Real.sqrt (1 - k ^ 2) * jacobiSn k α : ℝ)).im =
      Real.sqrt (1 - k ^ 2) * jacobiSn k α := by simp
  rw [normSq_apply, hre, him, ← sq, ← sq, mul_pow, Real.sq_sqrt (by linarith),
    jacobiDn_sq hk2.le α]
  linarith [jacobiSn_sq_add_jacobiCn_sq k α]

/-- Squared modulus $|\lambda_1|^2 = (1 - k\,\mathrm{sn}(\alpha; k)) / \mathrm{dn}(\alpha; k)$ of
`cnoidalRoot`. -/
theorem normSq_cnoidalRoot {α k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hα0 : 0 < α)
    (hα2K : α < 2 * legendreK k) :
    normSq (cnoidalRoot α k) = (1 - k * jacobiSn k α) / jacobiDn k α := by
  obtain ⟨_, hdn0⟩ := jacobiElliptic_pos_Ioo_two_mul_legendreK hk1 hk0.le hα0 hα2K
  have hsn_le : jacobiSn k α ≤ 1 := by rw [jacobiSn_def]; exact Real.sin_le_one _
  have h1mk : 0 < 1 - k * jacobiSn k α := by nlinarith
  have hdn_ne : jacobiDn k α ≠ 0 := hdn0.ne'
  have hsq : normSq (cnoidalRoot α k) ^ 2 = ((1 - k * jacobiSn k α) / jacobiDn k α) ^ 2 := by
    rw [← map_pow normSq, cnoidalRoot_sq, map_div₀, map_mul, normSq_ofReal,
      normSq_jacobiCn_add_I_sqrt_mul_jacobiSn hk0.le hk1, map_pow normSq, normSq_ofReal]
    field_simp [hdn_ne]
  exact (sq_eq_sq₀ (normSq_nonneg _) (div_nonneg h1mk.le hdn0.le)).1 hsq

/-- Strict unit-disk bounds $0 < |\lambda_1| < 1$ for `cnoidalRoot`. -/
theorem cnoidalRoot_norm_bounds {α k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hα0 : 0 < α)
    (hα2K : α < 2 * legendreK k) :
    0 < ‖cnoidalRoot α k‖ ∧ ‖cnoidalRoot α k‖ < 1 := by
  obtain ⟨hsn0, hdn0⟩ := jacobiElliptic_pos_Ioo_two_mul_legendreK hk1 hk0.le hα0 hα2K
  have hk2 : k ^ 2 < 1 := by nlinarith
  have hsn_le : jacobiSn k α ≤ 1 := by rw [jacobiSn_def]; exact Real.sin_le_one _
  have h1mk : 0 < 1 - k * jacobiSn k α := by nlinarith
  have hdiff : jacobiDn k α ^ 2 - (1 - k * jacobiSn k α) ^ 2 =
      2 * k * jacobiSn k α * (1 - k * jacobiSn k α) := by rw [jacobiDn_sq hk2.le α]; ring
  have hlt_dn : 1 - k * jacobiSn k α < jacobiDn k α := by
    have hpos : 0 < 2 * k * jacobiSn k α * (1 - k * jacobiSn k α) := by positivity
    nlinarith
  have hns := normSq_cnoidalRoot hk0 hk1 hα0 hα2K
  rw [normSq_eq_norm_sq] at hns
  have hpos_ns : 0 < ‖cnoidalRoot α k‖ ^ 2 := by rw [hns]; exact div_pos h1mk hdn0
  have hlt_ns : ‖cnoidalRoot α k‖ ^ 2 < 1 := by rw [hns, div_lt_one hdn0]; exact hlt_dn
  refine ⟨?_, by nlinarith [norm_nonneg (cnoidalRoot α k)]⟩
  by_contra hle
  have hz : ‖cnoidalRoot α k‖ = 0 := le_antisymm (not_lt.1 hle) (norm_nonneg _)
  rw [hz] at hpos_ns; norm_num at hpos_ns

/-- Nonvanishing of `cnoidalRoot` on $k \in (0, 1)$, $\alpha \in (0, 2K(k))$. -/
theorem cnoidalRoot_ne_zero {α k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hα0 : 0 < α)
    (hα2K : α < 2 * legendreK k) : cnoidalRoot α k ≠ 0 :=
  norm_pos_iff.1 (cnoidalRoot_norm_bounds hk0 hk1 hα0 hα2K).1

/-- `cnoidalRoot` lies strictly off the unit circle. -/
theorem norm_cnoidalRoot_ne_one {α k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hα0 : 0 < α)
    (hα2K : α < 2 * legendreK k) : ‖cnoidalRoot α k‖ ≠ 1 :=
  (cnoidalRoot_norm_bounds hk0 hk1 hα0 hα2K).2.ne

/-- Positivity of $\mathrm{Im}(\lambda_1^2)$ for `cnoidalRoot` on $k \in (0, 1)$,
$\alpha \in (0, 2K(k))$. -/
theorem cnoidalRoot_sq_im_pos {α k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hα0 : 0 < α)
    (hα2K : α < 2 * legendreK k) : 0 < ((cnoidalRoot α k) ^ 2).im := by
  obtain ⟨hsn0, hdn0⟩ := jacobiElliptic_pos_Ioo_two_mul_legendreK hk1 hk0.le hα0 hα2K
  have hsn_le : jacobiSn k α ≤ 1 := by rw [jacobiSn_def]; exact Real.sin_le_one _
  have h1mk : 0 < 1 - k * jacobiSn k α := by nlinarith
  have hk_comp : 0 < Real.sqrt (1 - k ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  rw [cnoidalRoot_sq, ← ofReal_pow, div_ofReal_im]
  simp only [mul_im, ofReal_re, add_im, ofReal_im, I_re, zero_mul, I_im, one_mul, zero_add,
    add_re, mul_re, sub_self, mul_zero, add_zero]
  positivity

/-- Principal square root $\sqrt{F_1} = i k \sqrt{1 - k^2} \mathrm{sn}^2(\alpha; k) /
\mathrm{dn}^2(\alpha; k)$ for the cnoidal wave. -/
theorem sqrt_conservedF1_cnoidal {α k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hα0 : 0 < α)
    (hα2K : α < 2 * legendreK k) :
    ((conservedF1 (fun m ↦ (cnoidalProfile α k m : ℂ)) (cnoidalFreq α k) 0 : ℂ)).sqrt =
      I * ((k * Real.sqrt (1 - k ^ 2) * (jacobiSn k α / jacobiDn k α) ^ 2 : ℝ) : ℂ) := by
  rw [conservedF1_cnoidal hk1 hk0.le hα0 hα2K 0]
  set a : ℝ := k * Real.sqrt (1 - k ^ 2) * (jacobiSn k α / jacobiDn k α) ^ 2
  have ha_nn : 0 ≤ a := by dsimp only [a]; positivity
  have hneg : -k ^ 2 * (1 - k ^ 2) * (jacobiSn k α / jacobiDn k α) ^ 4 = -(a ^ 2) := by
    dsimp only [a]; rw [mul_pow, mul_pow, Real.sq_sqrt (by nlinarith)]; ring
  rw [hneg, ofReal_neg]
  have hc_nn : (0 : ℂ) ≤ ((a ^ 2 : ℝ) : ℂ) := Complex.zero_le_real.2 (sq_nonneg a)
  rw [Complex.sqrt_neg_of_nonneg hc_nn, Complex.sqrt_of_nonneg hc_nn, ofReal_re,
    Real.sqrt_sq ha_nn]

/-- Root-frequency relation for `cnoidalRoot` with branch $\sigma_1 = +1$. -/
theorem cnoidalRoot_omega_relation {α k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hα0 : 0 < α)
    (hα2K : α < 2 * legendreK k) :
    (cnoidalFreq α k : ℂ) =
      1 / 2 * (cnoidalRoot α k ^ 2 + (cnoidalRoot α k)⁻¹ ^ 2) +
        ((1 : ℤ) : ℂ) *
          ((conservedF1 (fun m ↦ (cnoidalProfile α k m : ℂ)) (cnoidalFreq α k) 0 : ℂ)).sqrt := by
  obtain ⟨_, hdn0⟩ := jacobiElliptic_pos_Ioo_two_mul_legendreK hk1 hk0.le hα0 hα2K
  have hk2 : k ^ 2 < 1 := by nlinarith
  have hsn_le : jacobiSn k α ≤ 1 := by rw [jacobiSn_def]; exact Real.sin_le_one _
  have h1mk_ne : ((1 - k * jacobiSn k α : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by nlinarith)
  have hdn_ne : (jacobiDn k α : ℂ) ≠ 0 := ofReal_ne_zero.2 hdn0.ne'
  set w : ℂ := (jacobiCn k α : ℂ) + I * (Real.sqrt (1 - k ^ 2) * jacobiSn k α : ℝ)
  set wb : ℂ := (jacobiCn k α : ℂ) - I * (Real.sqrt (1 - k ^ 2) * jacobiSn k α : ℝ)
  have hwwb : w * wb = (jacobiDn k α : ℂ) ^ 2 := by
    have hsq1 : Real.sqrt (1 - k ^ 2) ^ 2 = 1 - k ^ 2 := Real.sq_sqrt (by linarith)
    have hid : jacobiCn k α ^ 2 + (1 - k ^ 2) * jacobiSn k α ^ 2 = jacobiDn k α ^ 2 := by
      rw [jacobiDn_sq hk2.le α]; linarith [jacobiSn_sq_add_jacobiCn_sq k α]
    dsimp only [w, wb]
    calc ((jacobiCn k α : ℂ) + I * (Real.sqrt (1 - k ^ 2) * jacobiSn k α : ℝ)) *
          ((jacobiCn k α : ℂ) - I * (Real.sqrt (1 - k ^ 2) * jacobiSn k α : ℝ))
        = ((jacobiCn k α ^ 2 + Real.sqrt (1 - k ^ 2) ^ 2 * jacobiSn k α ^ 2 : ℝ) : ℂ) := by
          push_cast; ring_nf; rw [I_sq]; ring
      _ = (jacobiDn k α : ℂ) ^ 2 := by rw [hsq1, hid, ofReal_pow]
  have hw_ne : w ≠ 0 := fun hw ↦
    pow_ne_zero 2 hdn_ne (by rw [hw, zero_mul] at hwwb; exact hwwb.symm)
  have hdn_fac : (jacobiDn k α : ℂ) ^ 2 =
      ((1 - k * jacobiSn k α : ℝ) : ℂ) * ((1 + k * jacobiSn k α : ℝ) : ℂ) := by
    rw [← ofReal_pow, jacobiDn_sq hk2.le α]; push_cast; ring
  have hinv_sq : (cnoidalRoot α k)⁻¹ ^ 2 =
      ((1 + k * jacobiSn k α : ℝ) : ℂ) * wb / (jacobiDn k α : ℂ) ^ 2 := by
    rw [inv_pow, cnoidalRoot_sq, inv_div]
    change (jacobiDn k α : ℂ) ^ 2 / (((1 - k * jacobiSn k α : ℝ) : ℂ) * w) =
      ((1 + k * jacobiSn k α : ℝ) : ℂ) * wb / (jacobiDn k α : ℂ) ^ 2
    rw [div_eq_div_iff (mul_ne_zero h1mk_ne hw_ne) (pow_ne_zero 2 hdn_ne)]
    linear_combination (jacobiDn k α : ℂ) ^ 2 * hdn_fac -
      ((1 - k * jacobiSn k α : ℝ) : ℂ) * ((1 + k * jacobiSn k α : ℝ) : ℂ) * hwwb
  rw [sqrt_conservedF1_cnoidal hk0 hk1 hα0 hα2K, cnoidalRoot_sq, hinv_sq, cnoidalFreq_def]
  dsimp only [w, wb]; push_cast; field_simp [hdn_ne]; ring

/-- Conjugate root-frequency relation for `starRingEnd ℂ (cnoidalRoot α k)` with branch
$\sigma_1 = -1$. -/
theorem conj_cnoidalRoot_omega_relation {α k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hα0 : 0 < α)
    (hα2K : α < 2 * legendreK k) :
    (cnoidalFreq α k : ℂ) =
      1 / 2 * (starRingEnd ℂ (cnoidalRoot α k) ^ 2 +
        (starRingEnd ℂ (cnoidalRoot α k))⁻¹ ^ 2) +
        ((-1 : ℤ) : ℂ) *
          ((conservedF1 (fun m ↦ (cnoidalProfile α k m : ℂ)) (cnoidalFreq α k) 0 : ℂ)).sqrt := by
  have hω := cnoidalRoot_omega_relation hk0 hk1 hα0 hα2K
  rw [sqrt_conservedF1_cnoidal hk0 hk1 hα0 hα2K] at hω ⊢
  have hconj := congrArg (starRingEnd ℂ) hω
  simp only [conj_ofReal, map_add, map_mul, map_div₀, map_one, map_ofNat, map_pow, map_inv₀,
    conj_I, Int.cast_one, Int.cast_neg] at hconj ⊢
  linear_combination hconj

/-- Real and imaginary combinations of $\lambda_1^2 + \lambda_1^{-2}$ and
$\bar{\lambda}_1^2 + \bar{\lambda}_1^{-2}$ for the cnoidal wave. -/
theorem cnoidalRoot_theta_relations {α k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hα0 : 0 < α)
    (hα2K : α < 2 * legendreK k) :
    let lam1 := cnoidalRoot α k
    let lam1b := starRingEnd ℂ lam1
    let F1 := conservedF1 (fun m ↦ (cnoidalProfile α k m : ℂ)) (cnoidalFreq α k) 0
    (lam1 ^ 2 + lam1⁻¹ ^ 2 + lam1b ^ 2 + lam1b⁻¹ ^ 2 = 4 * (cnoidalFreq α k : ℂ)) ∧
    (lam1 ^ 2 + lam1⁻¹ ^ 2 - lam1b ^ 2 - lam1b⁻¹ ^ 2 = -4 * ((F1 : ℂ)).sqrt) := by
  dsimp only
  have h1 := cnoidalRoot_omega_relation hk0 hk1 hα0 hα2K
  have h2 := conj_cnoidalRoot_omega_relation hk0 hk1 hα0 hα2K
  push_cast at h1 h2
  exact ⟨by linear_combination -2 * h1 - 2 * h2, by linear_combination -2 * h1 + 2 * h2⟩

/-- Complete monic $8$-linear-factor factorization of $P(\lambda)$ for the cnoidal wave. -/
theorem charPolyP_cnoidal_eq_prod_eight_factors {α k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (hα0 : 0 < α) (hα2K : α < 2 * legendreK k) :
    let lam1 : ℂ := cnoidalRoot α k
    let lam1b : ℂ := starRingEnd ℂ lam1
    charPolyP (cnoidalFreq α k)
        (-k ^ 2 * (1 - k ^ 2) * (jacobiSn k α / jacobiDn k α) ^ 4) =
      (X - C lam1b) * (X + C lam1b) * (X - C lam1b⁻¹) * (X + C lam1b⁻¹) *
        (X - C lam1) * (X + C lam1) * (X - C lam1⁻¹) * (X + C lam1⁻¹) := by
  have hne : cnoidalRoot α k ≠ 0 := cnoidalRoot_ne_zero hk0 hk1 hα0 hα2K
  have hneb : starRingEnd ℂ (cnoidalRoot α k) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).2 hne
  have hF1 := conservedF1_cnoidal hk1 hk0.le hα0 hα2K 0
  have hω1 := conj_cnoidalRoot_omega_relation hk0 hk1 hα0 hα2K
  have hω2 := cnoidalRoot_omega_relation hk0 hk1 hα0 hα2K
  rw [hF1, Int.cast_neg, Int.cast_one] at hω1
  rw [hF1, Int.cast_one] at hω2
  exact charPolyP_eq_prod_eight_factors hneb hne (by linear_combination hω1)
    (by linear_combination hω2)

/-- All eight values $\pm \lambda_1, \pm \lambda_1^{-1}, \pm \bar{\lambda}_1,
\pm \bar{\lambda}_1^{-1}$ are roots of $P(\lambda)$ for the cnoidal wave, and all eight are
pairwise distinct. -/
theorem eval_charPolyP_cnoidal_eight_roots {α k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (hα0 : 0 < α) (hα2K : α < 2 * legendreK k) :
    let lam1 : ℂ := cnoidalRoot α k
    let lam1b : ℂ := starRingEnd ℂ lam1
    let roots : List ℂ := [lam1, -lam1, lam1⁻¹, -lam1⁻¹, lam1b, -lam1b, lam1b⁻¹, -lam1b⁻¹]
    roots.Nodup ∧
      ∀ r ∈ roots,
        (charPolyP (cnoidalFreq α k)
          (-k ^ 2 * (1 - k ^ 2) * (jacobiSn k α / jacobiDn k α) ^ 4)).eval r = 0 := by
  dsimp only
  obtain ⟨hpos, hlt1⟩ := cnoidalRoot_norm_bounds hk0 hk1 hα0 hα2K
  have him_pos : 0 < (cnoidalRoot α k ^ 2).im := cnoidalRoot_sq_im_pos hk0 hk1 hα0 hα2K
  have hsq_ne : cnoidalRoot α k ^ 2 ≠ starRingEnd ℂ (cnoidalRoot α k) ^ 2 := fun heq ↦ by
    have him := congrArg Complex.im heq
    rw [← map_pow, conj_im] at him
    linarith
  refine ⟨nodup_eight_symm_roots hpos hlt1 (by rwa [norm_conj]) (by rwa [norm_conj]) hsq_ne,
    fun r hr ↦ ?_⟩
  rw [charPolyP_cnoidal_eq_prod_eight_factors hk0 hk1 hα0 hα2K]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  simp only [eval_mul, eval_sub, eval_add, eval_X, eval_C]
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> ring

/-- Non-degeneracy $\lambda_1 U_0 - \lambda_1^{-1} U_{-1} \neq 0$ of `cnoidalRoot` at $n = 0$. -/
theorem cnoidalRoot_nondeg_A0 {α k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hα0 : 0 < α)
    (hα2K : α < 2 * legendreK k) :
    cnoidalRoot α k * (cnoidalProfile α k 0 : ℂ) -
      (cnoidalRoot α k)⁻¹ * (cnoidalProfile α k (-1) : ℂ) ≠ 0 := by
  obtain ⟨hsn0, hdn0⟩ := jacobiElliptic_pos_Ioo_two_mul_legendreK hk1 hk0.le hα0 hα2K
  have hz_ne : cnoidalRoot α k ≠ 0 := cnoidalRoot_ne_zero hk0 hk1 hα0 hα2K
  have him_pos : 0 < (cnoidalRoot α k ^ 2).im := cnoidalRoot_sq_im_pos hk0 hk1 hα0 hα2K
  have hU0_pos : 0 < cnoidalProfile α k 0 := by
    rw [cnoidalProfile_def, Int.cast_zero, mul_zero, jacobiCn_zero, mul_one]; positivity
  intro hzero
  have hmul : cnoidalRoot α k ^ 2 * (cnoidalProfile α k 0 : ℂ) =
      (cnoidalProfile α k (-1) : ℂ) := by
    have h1 := congrArg (cnoidalRoot α k * ·) hzero
    rw [mul_zero] at h1; field_simp [hz_ne] at h1; linear_combination h1
  have him := congrArg Complex.im hmul
  simp only [mul_im, ofReal_re, ofReal_im, mul_zero] at him
  linarith [mul_pos him_pos hU0_pos]

/-- Non-degeneracy disjunction for `cnoidalRoot` at $n = 0$. -/
theorem cnoidalRoot_nondeg {α k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hα0 : 0 < α)
    (hα2K : α < 2 * legendreK k) :
    cnoidalRoot α k * (cnoidalProfile α k 0 : ℂ) -
        (cnoidalRoot α k)⁻¹ * (cnoidalProfile α k (-1) : ℂ) ≠ 0 ∨
      cnoidalRoot α k * starRingEnd ℂ (cnoidalProfile α k (-1) : ℂ) -
        (cnoidalRoot α k)⁻¹ * starRingEnd ℂ (cnoidalProfile α k 0 : ℂ) ≠ 0 :=
  Or.inl (cnoidalRoot_nondeg_A0 hk0 hk1 hα0 hα2K)

end Papers.arxiv_2303_17052

end
