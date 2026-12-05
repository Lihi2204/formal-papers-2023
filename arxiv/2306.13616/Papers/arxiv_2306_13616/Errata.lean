module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seungjae Lee, Katharina Krischer, "Chimera
   Dynamics of Generalized Kuramoto-Sakaguchi Oscillators in Two-population Networks",
   arXiv:2306.13616 (v1), https://arxiv.org/abs/2306.13616v1, DOI:
   https://doi.org/10.1088/1751-8121/acf4d6. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_13616.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Source Discrepancy Counterexamples and Sharp Repairs

This module documents typographical and branch-sign discrepancies in the compiled source
`IOPLaTeXGuidelines.tex` (`arXiv:2306.13616v1`), together with
concrete counterexamples on the paper's canonical spaces ($\mathbb{C}^2$, $\mathbb{R}^3$,
$\mathbb{R}^4$) and proofs of the intended formulas:

1. **Microscopic conserved quantity $C_2(t)$ (`subsec:microscopic_complex`, line 426)**:
   The printed expression $(|m^{(1)}_1||m^{(2)}_2| - |m^{(2)}_2||m^{(1)}_1|)^2$ vanishes
   identically for all order-parameter vectors by commutativity of real multiplication
   (`literal_microscopic_C2_eq_zero`). The intended quantity matching Eq. (`eq:sym2`) is
   `complexConservedC2 m₁ m₂`, which is strictly positive on unit-ball order parameters.
2. **Real cross-term derivative (`append:derivation2`, Eq. (`eq:derv1`), line 638)**:
   The first term on the right-hand side of $\partial_t\langle \boldsymbol{\psi}_1, \mathbf{K}
   \boldsymbol{\psi}_2\rangle$ prints $-\mu h_2(\|\boldsymbol{\psi}_1\|^2\cos\alpha
   \langle \boldsymbol{\psi}_1, \mathbf{K}\boldsymbol{\psi}_2\rangle -
   \langle \boldsymbol{\psi}_1, \boldsymbol{\psi}_2\rangle)$ with
   $h_2 = h(\|\boldsymbol{\psi}_2\|^2, M)$ in place of $h_1 = h(\|\boldsymbol{\psi}_1\|^2, M)$.
3. **Real four-dimensional phase angle $\phi_2$ (`sec:real_system`, line 526)**:
   Line 526 defines $\phi_2 := \tan^{-1}(x_4 / x_3)$ (duplicating $\theta_2$) instead of
   $\phi_2 := \tan^{-1}(y_4 / y_3)$ for $\boldsymbol{\psi}_2 = (y_1, y_2, y_3, y_4)^\top$.
4. **Square-root branch sign in Eq. (`eq:derv2`) (`append:derivation2`, lines 641–646)**:
   When $\xi = \rho_1 \rho_2 \cos\theta$, the positive square root
   $\sin\alpha \sqrt{\rho_1^2 \rho_2^2 - \xi^2}$ holds on the branch $\sin\theta \ge 0$, whereas
   for $\sin\theta < 0$ (e.g., $\theta = -\pi / 2$) the sign before $\sin\alpha$ reverses.
5. **Missing $\xi$ factor in Eq. (`eq:magnitude_dynamics_real`) (`sec:real_system`, line 516)**:
   The $\nu h(\rho_1^2, M)$ term of $\dot{\xi}$ prints
   $((\rho_1^2 - \xi^2)\cos 2\alpha - \sin 2\alpha\sqrt{\rho_1^2\rho_2^2 - \xi^2})$ without the
   factor $\xi$ multiplying $\sin 2\alpha\sqrt{\rho_1^2\rho_2^2 - \xi^2}$.
6. **Missing $\rho$ factor in 3D Poisson generating formula (`subsec:microscopic_complex`,
   line 486)**:
   Line 486 prints $(1 + \rho^2 - 2\hat{r}\cdot\hat{\rho})^{-1/2}$ instead of
   $(1 + \rho^2 - 2\rho\,\hat{r}\cdot\hat{\rho})^{-1/2}$ (compare line 489).
7. **Repeated $C_1(t)$ without absolute value (`sec:real_system`, line 545)**:
   Line 545 prints $\sup C_1(t)$ twice without absolute value instead of $\sup |C_1(t)|$ and
   $\sup |C_2(t)|$.

## Source correspondence

Formalizes counterexamples and sharp repairs for `subsec:microscopic_complex` (lines 426, 486),
`sec:real_system` (lines 516, 526, 545), and `append:derivation2` (lines 638, 643–645) of
`IOPLaTeXGuidelines.tex` (`arXiv:2306.13616v1`).

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2306_13616

open scoped InnerProductSpace

/-! ### 1. Microscopic $C_2$ typo (`subsec:microscopic_complex`, line 426) -/

/-- The literal printed expression $(|m^{(1)}_1||m^{(2)}_2| - |m^{(2)}_2||m^{(1)}_1|)^2$ in
`subsec:microscopic_complex` (line 426) vanishes identically for every pair of vectors in
$\mathbb{C}^2$. -/
theorem literal_microscopic_C2_eq_zero (m₁ m₂ : EuclideanSpace ℂ (Fin 2)) :
    (‖m₁ 0‖ * ‖m₂ 1‖ - ‖m₂ 1‖ * ‖m₁ 0‖) ^ 2 = 0 := by
  ring

/-- Counterexample showing that the corrected invariant `complexConservedC2` is strictly
positive on concrete open-unit-ball order-parameter vectors $\mathbf{m}^{(1)} = (1/2, 0)^\top$
and $\mathbf{m}^{(2)} = (0, 1/2)^\top$ in $\mathbb{C}^2$ where the literal printed expression
vanishes. -/
theorem microscopic_C2_counterexample :
    ∃ m₁ m₂ : EuclideanSpace ℂ (Fin 2),
      0 < ‖m₁‖ ∧ ‖m₁‖ < 1 ∧ 0 < ‖m₂‖ ∧ ‖m₂‖ < 1 ∧
      (‖m₁ 0‖ * ‖m₂ 1‖ - ‖m₂ 1‖ * ‖m₁ 0‖) ^ 2 = 0 ∧
        0 < complexConservedC2 m₁ m₂ := by
  refine ⟨WithLp.toLp 2 ![((1 / 2 : ℝ) : ℂ), 0],
    WithLp.toLp 2 ![0, ((1 / 2 : ℝ) : ℂ)], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  · simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    norm_num
  · simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  · simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    norm_num
  · ring
  · rw [complexConservedC2_def]
    norm_num

/-! ### 2. Real cross-term derivative factor $h_1$ vs $h_2$ (`append:derivation2`, line 638) -/

/-- Counterexample showing that the printed coefficient $-\mu h_2$ in the first term of
Eq. (`eq:derv1`) (line 638) differs from the true coefficient $-\mu h_1$ whenever $\mu \neq 0$,
$h_1 \neq h_2$, and $|\boldsymbol{\psi}_1|^2\cos\alpha \langle \boldsymbol{\psi}_1|\mathbf{K}|
\boldsymbol{\psi}_2\rangle - \langle \boldsymbol{\psi}_1|\boldsymbol{\psi}_2\rangle \neq 0$. -/
theorem real_cross_term_h1_vs_h2_counterexample :
    ∃ (μ h₁ h₂ r₁sq α ξ ip : ℝ),
      -μ * h₂ * (r₁sq * Real.cos α * ξ - ip) ≠ -μ * h₁ * (r₁sq * Real.cos α * ξ - ip) := by
  refine ⟨1, 2 / 3, 1, 0, 0, 0, 1, ?_⟩
  norm_num

private lemma ascPochhammer_eval_pos_errata {x : ℝ} (hx : 0 < x) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (by positivity)

private lemma summable_realOrderScale_four {s : ℝ} (hs : ‖s‖ < 1) :
    Summable (fun n : ℕ ↦ ((Nat.factorial n : ℝ)⁻¹ * (ascPochhammer ℝ n).eval (1 / 2 : ℝ) *
      (ascPochhammer ℝ n).eval (1 : ℝ) *
      ((ascPochhammer ℝ n).eval (((4 : ℝ) + 2) / 2))⁻¹) * s ^ n) := by
  have hrad :
      (ordinaryHypergeometricSeries ℝ (1 / 2 : ℝ) (1 : ℝ) (((4 : ℝ) + 2) / 2)).radius = 1 := by
    refine ordinaryHypergeometricSeries_radius_eq_one ℝ _ _ _ fun k ↦ ⟨?_, ?_, ?_⟩ <;>
      linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
  have hball : s ∈ Metric.eball (0 : ℝ)
      (ordinaryHypergeometricSeries ℝ (1 / 2 : ℝ) (1 : ℝ) (((4 : ℝ) + 2) / 2)).radius := by
    rw [hrad, show (1 : ENNReal) = ENNReal.ofReal 1 by norm_num, Metric.eball_ofReal,
      Metric.mem_ball, dist_zero_right]
    exact hs
  have hsum :=
    ((ordinaryHypergeometricSeries ℝ (1 / 2 : ℝ) (1 : ℝ)
      (((4 : ℝ) + 2) / 2)).hasSum hball).summable
  have heq : (fun n : ℕ ↦
      ordinaryHypergeometricSeries ℝ (1 / 2 : ℝ) (1 : ℝ) (((4 : ℝ) + 2) / 2) n fun _ ↦ s) =
      fun n : ℕ ↦ ((Nat.factorial n : ℝ)⁻¹ * (ascPochhammer ℝ n).eval (1 / 2 : ℝ) *
        (ascPochhammer ℝ n).eval (1 : ℝ) *
        ((ascPochhammer ℝ n).eval (((4 : ℝ) + 2) / 2))⁻¹) * s ^ n := by
    funext n
    rw [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul]
  rwa [heq] at hsum

private lemma realOrderScale_four_pos {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    0 < realOrderScale s 4 := by
  have hnorm : ‖s‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hs0]
    exact hs1
  have hsum := summable_realOrderScale_four hnorm
  rw [realOrderScale_def, ordinaryHypergeometric, ordinaryHypergeometric_sum_eq]
  simp only [smul_eq_mul]
  have hpos : 0 < ∑' n : ℕ, ((Nat.factorial n : ℝ)⁻¹ * (ascPochhammer ℝ n).eval (1 / 2 : ℝ) *
      (ascPochhammer ℝ n).eval (1 : ℝ) *
      ((ascPochhammer ℝ n).eval (((4 : ℝ) + 2) / 2))⁻¹) * s ^ n := by
    refine hsum.tsum_pos (fun n ↦ ?_) 0 (by simp)
    have h1 := ascPochhammer_eval_pos_errata (by norm_num : (0 : ℝ) < 1 / 2) n
    have h2 := ascPochhammer_eval_pos_errata zero_lt_one n
    have h3 := ascPochhammer_eval_pos_errata (by norm_num : (0 : ℝ) < ((4 : ℝ) + 2) / 2) n
    positivity
  have hpref : (0 : ℝ) < ((4 : ℝ) - 1) / (4 : ℝ) := by norm_num
  exact mul_pos hpref hpos

private lemma realOrderScale_four_strictMono {s₁ s₂ : ℝ}
    (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ < s₂) (hs₂ : s₂ < 1) :
    realOrderScale s₁ 4 < realOrderScale s₂ 4 := by
  have hnorm₁ : ‖s₁‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hs₁]
    linarith
  have hnorm₂ : ‖s₂‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    exact hs₂
  have hsum₁ := summable_realOrderScale_four hnorm₁
  have hsum₂ := summable_realOrderScale_four hnorm₂
  simp only [realOrderScale_def, ordinaryHypergeometric, ordinaryHypergeometric_sum_eq,
    smul_eq_mul, Nat.cast_ofNat]
  have hpref : (0 : ℝ) < ((4 : ℝ) - 1) / (4 : ℝ) := by norm_num
  refine mul_lt_mul_of_pos_left ?_ hpref
  refine hsum₁.tsum_lt_tsum (i := 1) (fun n ↦ ?_) ?_ hsum₂
  · have h1 := ascPochhammer_eval_pos_errata (by norm_num : (0 : ℝ) < 1 / 2) n
    have h2 := ascPochhammer_eval_pos_errata zero_lt_one n
    have h3 := ascPochhammer_eval_pos_errata (by norm_num : (0 : ℝ) < ((4 : ℝ) + 2) / 2) n
    have hpow : s₁ ^ n ≤ s₂ ^ n := pow_le_pow_left₀ hs₁ hs₁₂.le n
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  · simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_mul, ascPochhammer_one,
      Polynomial.eval_X, pow_one]
    norm_num
    linarith

/-- Genuine-carrier $\mathbb{R}^4$ counterexample to the printed factor $-\mu h_2$ in Eq.
(`eq:derv1`) (line 638): for $\boldsymbol{\psi}_1 = (1/2, 0, 0, 0)^\top$ and
$\boldsymbol{\psi}_2 = (1/4, 0, 0, 0)^\top$ with $\alpha = 0$, $\mu = 1$, and $\nu = 0$, the
actual `twoPopRealRHS` contribution
$\langle \mathrm{twoPopRealRHS}(\mathbf{K}, 1, 0, \boldsymbol{\psi}_1, \boldsymbol{\psi}_2),
\mathbf{K}\boldsymbol{\psi}_2\rangle$ equals $-\mu h_1 (\|\boldsymbol{\psi}_1\|^2\cos 0\,\xi
- \langle \boldsymbol{\psi}_1, \boldsymbol{\psi}_2\rangle)$ and differs from the printed
expression using $h_2 = h(\|\boldsymbol{\psi}_2\|^2, 4)$. -/
theorem real_cross_term_h1_vs_h2_carrier_counterexample :
    ∃ (ψ₁ ψ₂ : EuclideanSpace ℝ (Fin 4)),
      0 < ‖ψ₁‖ ∧ ‖ψ₁‖ < 1 ∧ 0 < ‖ψ₂‖ ∧ ‖ψ₂‖ < 1 ∧
      let K := evenCouplingMatrix 2 0
      let h₁ := realOrderScale (‖ψ₁‖ ^ 2) 4
      let h₂ := realOrderScale (‖ψ₂‖ ^ 2) 4
      let ξ := inner ℝ ψ₁ (applyMat K ψ₂)
      let ip := inner ℝ ψ₁ ψ₂
      inner ℝ (twoPopRealRHS K 1 0 ψ₁ ψ₂) (applyMat K ψ₂) =
        -1 * h₁ * (‖ψ₁‖ ^ 2 * Real.cos 0 * ξ - ip) ∧
      -1 * h₂ * (‖ψ₁‖ ^ 2 * Real.cos 0 * ξ - ip) ≠
        inner ℝ (twoPopRealRHS K 1 0 ψ₁ ψ₂) (applyMat K ψ₂) := by
  let ψ₁ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1 / 2, 0, 0, 0]
  let ψ₂ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1 / 4, 0, 0, 0]
  refine ⟨ψ₁, ψ₂, ?_, ?_, ?_, ?_, ?_⟩
  · simp [ψ₁, EuclideanSpace.norm_eq, Fin.sum_univ_four]
  · simp [ψ₁, EuclideanSpace.norm_eq, Fin.sum_univ_four]; norm_num
  · simp [ψ₂, EuclideanSpace.norm_eq, Fin.sum_univ_four]
  · simp [ψ₂, EuclideanSpace.norm_eq, Fin.sum_univ_four]; norm_num
  · dsimp only
    have hK0 : ∀ v : EuclideanSpace ℝ (Fin 4), applyMat (evenCouplingMatrix 2 0) v = v := by
      intro v
      ext i
      fin_cases i <;> simp [Fin.sum_univ_four, evenCouplingMatrix_apply]
    have hn1 : ‖ψ₁‖ ^ 2 = 1 / 4 := by
      simp [ψ₁, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]; norm_num
    have hn2 : ‖ψ₂‖ ^ 2 = 1 / 16 := by
      simp [ψ₂, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]; norm_num
    have hip : inner ℝ ψ₁ ψ₂ = 1 / 8 := by
      simp [ψ₁, ψ₂, PiLp.inner_apply, Fin.sum_univ_four]; norm_num
    have hξ : inner ℝ ψ₁ (applyMat (evenCouplingMatrix 2 0) ψ₂) = 1 / 8 := by
      rw [hK0, hip]
    have hlhs :
        inner ℝ (twoPopRealRHS (evenCouplingMatrix 2 0) 1 0 ψ₁ ψ₂)
          (applyMat (evenCouplingMatrix 2 0) ψ₂) =
        -1 * realOrderScale (‖ψ₁‖ ^ 2) 4 *
          (‖ψ₁‖ ^ 2 * Real.cos 0 * inner ℝ ψ₁ (applyMat (evenCouplingMatrix 2 0) ψ₂) -
            inner ℝ ψ₁ ψ₂) := by
      rw [twoPopRealRHS_def, microVectorField_def, hK0, hK0, one_mul, zero_mul, zero_smul,
        add_zero, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, Real.cos_zero]
      ring
    refine ⟨hlhs, ?_⟩
    rw [hlhs, hn1, hn2, hξ, hip, Real.cos_zero]
    have hlt : realOrderScale (1 / 16 : ℝ) 4 < realOrderScale (1 / 4 : ℝ) 4 :=
      realOrderScale_four_strictMono (by norm_num) (by norm_num) (by norm_num)
    intro heq
    have hsub : (realOrderScale (1 / 4 : ℝ) 4 - realOrderScale (1 / 16 : ℝ) 4) *
        (3 / 32 : ℝ) = 0 := by
      linarith
    rcases mul_eq_zero.mp hsub with h | h <;> linarith

/-! ### 3. Phase angle $\phi_2$ definition in $\mathbb{R}^4$ (`sec:real_system`, line 526) -/

/-- Counterexample showing that defining $\phi_2 = \arctan(x_4 / x_3)$ from $\boldsymbol{\psi}_1$
(line 526) disagrees with the intended $\phi_2 = \arctan(y_4 / y_3)$ from $\boldsymbol{\psi}_2$
on concrete open-unit-ball vectors in $\mathbb{R}^4$. -/
theorem real4_phi2_definition_counterexample :
    ∃ (x y : EuclideanSpace ℝ (Fin 4)),
      0 < ‖x‖ ∧ ‖x‖ < 1 ∧ 0 < ‖y‖ ∧ ‖y‖ < 1 ∧ x 2 ≠ 0 ∧ y 2 ≠ 0 ∧
      Real.arctan (x 3 / x 2) ≠ Real.arctan (y 3 / y 2) := by
  refine ⟨WithLp.toLp 2 ![1 / 2, 0, 1 / 2, 0], WithLp.toLp 2 ![0, 1 / 2, 1 / 2, 1 / 2],
    ?_, ?_, ?_, ?_, by simp, by simp, ?_⟩
  · simp [EuclideanSpace.norm_eq, Fin.sum_univ_four]
  · rw [EuclideanSpace.norm_eq, Fin.sum_univ_four, Real.sqrt_lt' one_pos]
    norm_num
  · simp [EuclideanSpace.norm_eq, Fin.sum_univ_four]; norm_num
  · rw [EuclideanSpace.norm_eq, Fin.sum_univ_four, Real.sqrt_lt' one_pos]
    norm_num
  · simp only [Fin.isValue, one_div, Matrix.cons_val, div_inv_eq_mul, zero_mul, Real.arctan_zero,
      ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, not_false_eq_true, div_self, Real.arctan_one]
    exact ne_of_lt (by positivity)

/-! ### 4. Square-root branch sign in Eq. (`eq:derv2`) (`append:derivation2`, line 643) -/

/-- Counterexample on genuine $\mathbb{R}^4$ vectors on the branch $\theta = -\pi / 2$
($\sin\theta = -1 < 0$) showing that $\langle \boldsymbol{\psi}_1, \boldsymbol{\psi}_2 \rangle$
differs from $\xi\cos\alpha + \sin\alpha\sqrt{\|\boldsymbol{\psi}_1\|^2\|\boldsymbol{\psi}_2\|^2
- \xi^2}$ when $\sin\alpha \neq 0$. -/
theorem real_trig_branch_counterexample :
    ∃ (ψ₁ ψ₂ : EuclideanSpace ℝ (Fin 4)) (α : ℝ),
      0 < ‖ψ₁‖ ∧ ‖ψ₁‖ < 1 ∧ 0 < ‖ψ₂‖ ∧ ‖ψ₂‖ < 1 ∧
        let ξ := inner ℝ ψ₁ (applyMat (evenCouplingMatrix 2 α) ψ₂)
        inner ℝ ψ₁ ψ₂ ≠
          ξ * Real.cos α + Real.sin α * Real.sqrt (‖ψ₁‖ ^ 2 * ‖ψ₂‖ ^ 2 - ξ ^ 2) := by
  refine ⟨WithLp.toLp 2 ![1 / 2, 0, 0, 0], WithLp.toLp 2 ![-(1 / 2), 0, 0, 0],
    Real.pi / 2, ?_, ?_, ?_, ?_, ?_⟩
  · simp [EuclideanSpace.norm_eq, Fin.sum_univ_four]
  · rw [EuclideanSpace.norm_eq, Fin.sum_univ_four, Real.sqrt_lt' one_pos]; norm_num
  · simp [EuclideanSpace.norm_eq, Fin.sum_univ_four]
  · rw [EuclideanSpace.norm_eq, Fin.sum_univ_four, Real.sqrt_lt' one_pos]; norm_num
  · dsimp only
    have hn1 : ‖(WithLp.toLp 2 ![1 / 2, 0, 0, 0] : EuclideanSpace ℝ (Fin 4))‖ = 1 / 2 := by
      simp [EuclideanSpace.norm_eq, Fin.sum_univ_four]
    have hn2 : ‖(WithLp.toLp 2 ![-(1 / 2), 0, 0, 0] : EuclideanSpace ℝ (Fin 4))‖ = 1 / 2 := by
      simp [EuclideanSpace.norm_eq, Fin.sum_univ_four]
    have hxi : inner ℝ (WithLp.toLp 2 ![1 / 2, 0, 0, 0] : EuclideanSpace ℝ (Fin 4))
        (applyMat (evenCouplingMatrix 2 (Real.pi / 2))
          (WithLp.toLp 2 ![-(1 / 2), 0, 0, 0])) = 0 := by
      simp [PiLp.inner_apply, Fin.sum_univ_four, evenCouplingMatrix_apply, Real.cos_pi_div_two]
    have hip : inner ℝ (WithLp.toLp 2 ![1 / 2, 0, 0, 0] : EuclideanSpace ℝ (Fin 4))
        (WithLp.toLp 2 ![-(1 / 2), 0, 0, 0]) = -(1 / 4) := by
      simp [PiLp.inner_apply, Fin.sum_univ_four]
      norm_num
    rw [hxi, hip, hn1, hn2, Real.cos_pi_div_two, Real.sin_pi_div_two]
    have hnn : 0 ≤ Real.sqrt ((1 / 2 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2 - 0 ^ 2) :=
      Real.sqrt_nonneg _
    linarith

/-! ### 5. Missing $\xi$ factor (`sec:real_system`, Eq. `eq:magnitude_dynamics_real`, line 516) -/

/-- Counterexample in $\mathbb{R}^4$ on the positive square-root branch $\sin\theta = 1 > 0$
showing that the printed $\nu h_1$ term in Eq. (`eq:magnitude_dynamics_real`) (line 516) without
the factor $\xi$ before $\sin 2\alpha \sqrt{\rho_1^2\rho_2^2 - \xi^2}$ differs from the true
term in `hasDerivAt_reduced_magnitude_ode`. -/
theorem real_magnitude_dynamics_missing_xi_counterexample :
    ∃ (ψ₁ ψ₂ : EuclideanSpace ℝ (Fin 4)) (α ν : ℝ),
      0 < ‖ψ₁‖ ∧ ‖ψ₁‖ < 1 ∧ 0 < ‖ψ₂‖ ∧ ‖ψ₂‖ < 1 ∧
      let K := evenCouplingMatrix 2 α
      let ρ₁ := ‖ψ₁‖
      let ρ₂ := ‖ψ₂‖
      let ξ := inner ℝ ψ₁ (applyMat K ψ₂)
      let h₁ := realOrderScale (ρ₁ ^ 2) 4
      let sq := Real.sqrt (ρ₁ ^ 2 * ρ₂ ^ 2 - ξ ^ 2)
      ξ = ρ₁ * ρ₂ * Real.cos (Real.pi / 2) ∧
      inner ℝ ψ₁ ψ₂ = ρ₁ * ρ₂ * Real.cos (Real.pi / 2 - α) ∧
      0 ≤ Real.sin (Real.pi / 2) ∧
      ν * h₁ * ((ρ₁ ^ 2 - ξ ^ 2) * Real.cos (2 * α) - Real.sin (2 * α) * sq) ≠
        ν * h₁ * ((ρ₁ ^ 2 - ξ ^ 2) * Real.cos (2 * α) - ξ * Real.sin (2 * α) * sq) := by
  let ψ₁ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1 / 2, 0, 0, 0]
  let ψ₂ : EuclideanSpace ℝ (Fin 4) :=
    WithLp.toLp 2 ![Real.sqrt 2 / 4, Real.sqrt 2 / 4, 0, 0]
  have hn1_sq : ‖ψ₁‖ ^ 2 = 1 / 4 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
    simp only [ψ₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hn2_sq : ‖ψ₂‖ ^ 2 = 1 / 4 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
    simp only [ψ₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hn1 : ‖ψ₁‖ = 1 / 2 := by
    nlinarith [norm_nonneg ψ₁]
  have hn2 : ‖ψ₂‖ = 1 / 2 := by
    nlinarith [norm_nonneg ψ₂]
  refine ⟨ψ₁, ψ₂, Real.pi / 4, 1, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · dsimp only
    have hξ : inner ℝ ψ₁ (applyMat (evenCouplingMatrix 2 (Real.pi / 4)) ψ₂) = 0 := by
      simp [ψ₁, ψ₂, PiLp.inner_apply, Fin.sum_univ_four, evenCouplingMatrix_apply,
        Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hip : inner ℝ ψ₁ ψ₂ = Real.sqrt 2 / 8 := by
      simp [ψ₁, ψ₂, PiLp.inner_apply, Fin.sum_univ_four]
      ring
    have hcos_sub : Real.cos (Real.pi / 2 - Real.pi / 4) = Real.sqrt 2 / 2 := by
      rw [show Real.pi / 2 - Real.pi / 4 = Real.pi / 4 by ring, Real.cos_pi_div_four]
    have h2α : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
    have hh₁ : 0 < realOrderScale ((1 / 2 : ℝ) ^ 2) 4 :=
      realOrderScale_four_pos (by norm_num) (by norm_num)
    refine ⟨?_, ?_, by simp, ?_⟩
    · rw [hξ, Real.cos_pi_div_two, mul_zero]
    · rw [hip, hn1, hn2, hcos_sub]
      ring
    · rw [hξ, hn1, hn2, h2α, Real.cos_pi_div_two, Real.sin_pi_div_two]
      have hsq : Real.sqrt ((1 / 2 : ℝ) ^ 2 * (1 / 2) ^ 2 - 0 ^ 2) = 1 / 4 := by
        rw [show (1 / 2 : ℝ) ^ 2 * (1 / 2) ^ 2 - 0 ^ 2 = (1 / 4 : ℝ) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      rw [hsq]
      nlinarith

/-! ### 6. Missing $\rho$ in 3D Poisson formula (`subsec:microscopic_complex`, line 486) -/

/-- For $\rho = 1/2$ and aligned unit vectors $\hat{r} \cdot \hat{\rho} = 1$, the printed
radicand $1 + \rho^2 - 2\hat{r}\cdot\hat{\rho}$ (line 486, missing $\rho$) is strictly negative
whereas the intended radicand $1 + \rho^2 - 2\rho\,\hat{r}\cdot\hat{\rho}$ is strictly positive. -/
theorem poisson3d_missing_rho_counterexample :
    ∃ (ρ u : ℝ), ρ ∈ Set.Ioo (0 : ℝ) 1 ∧ u ∈ Set.Icc (-1 : ℝ) 1 ∧
      1 + ρ ^ 2 - 2 * u < 0 ∧ 0 < 1 + ρ ^ 2 - 2 * ρ * u := by
  refine ⟨1 / 2, 1, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    by norm_num, by norm_num⟩

/-! ### 7. Repeated $C_1(t)$ without absolute value (`sec:real_system`, line 545) -/

/-- `realConservedC1` and `realConservedC2` are distinct invariants and `realConservedC1` can be
strictly negative while `realConservedC2` is everywhere nonnegative. -/
theorem real4_C1_ne_C2_counterexample :
    ∃ (Θ₁ Θ₂ : ℝ) (x y : EuclideanSpace ℝ (Fin 4)),
      realConservedC1 Θ₁ Θ₂ < 0 ∧ 0 < realConservedC2 x y := by
  refine ⟨0, Real.pi / 2, WithLp.toLp 2 ![1 / 2, 0, 0, 0],
    WithLp.toLp 2 ![0, 0, 1 / 2, 0], ?_, ?_⟩
  · simp [realConservedC1_def, Real.sin_neg, Real.sin_pi_div_two]
  · rw [realConservedC2_def, Fin.sum_univ_four, Fin.sum_univ_four]
    norm_num

end Papers.arxiv_2306_13616
