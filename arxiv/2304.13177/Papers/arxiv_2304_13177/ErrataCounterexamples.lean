module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Thi Yen Ngoc, Vo Anh Khoa, "An
   explicit Fourier-Klibanov method for an age-dependent tumor growth model of Gompertz type",
   arXiv:2304.13177, https://arxiv.org/abs/2304.13177. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_13177.CharacteristicScheme
public import Papers.arxiv_2304_13177.FourierKlibanovBasis
public import Papers.arxiv_2304_13177.GompertzTransformation

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Counterexamples for Source Statement Discrepancies in arXiv:2304.13177

This module provides compiling Lean counterexamples on genuine carriers for the source statement
discrepancies documented in `README.md#formalization-notes`:

1. `eq_2_4_missing_exp_counterexample`: in `prob.tex`, Section 2.1, Eq. (2.3) (line 244),
substituting $u = e^{\mathfrak{K}/\mathrm{d}} e^{\Pi(a) v}$ into
   $\rho u \ln(u / e^{\mathfrak{K}/\mathrm{d}})$ omits the leading factor
   $e^{\mathfrak{K}/\mathrm{d}}$. At $\mathfrak{K} = \mathrm{d} = \rho = \Pi = v = 1$
   ($u = e^2 > 0$), the exact Gompertz reaction term equals $e^2$ whereas the displayed expression
   equals $e$.
2. `fkPoly_degree_counterexample`: in `prob.tex`, line 276, the polynomial factor $P_n(x)$ of the
   $1$-indexed basis element $\Psi_n(x) = P_n(x) e^x$ is stated to have degree $n$, whereas for
   $n = 1$ ($0$-indexed `fkPoly 1 0`) the polynomial has degree $0 \ne 1$.
3. `theorem2_linearized_gronwall_counterexample`: in `prob.tex`, line 538 (and Theorem 2, line
   510), the discrete Grönwall / Salem–Raslan bound replaces
   $\exp((1 + 4C)\ln(\frac{C+1}{C+1/2}))$ by its first-order linearization
   $1 + (1 + 4C)\ln(\frac{C+1}{C+1/2})$. On the genuine $N = 1$ Fourier–Klibanov characteristic
   scheme with stiffness matrix $S_1 = \mathrm{stiffnessMatrix}(1, 1)$, $C = 1/64$, $M = K = 2$,
   and $\Delta t = 1$, all hypotheses of Theorem 1 hold, yet
   $\|W_2^2\|_2 > \|W_0^0\|_2 [1 + (1 + 4C)\ln(\frac{C+1}{C+1/2})]$.

## Main declarations

* `eq_2_4_missing_exp_counterexample`
* `fkPoly_degree_counterexample`
* `theorem2_linearized_gronwall_counterexample`

## Source correspondence

* `prob.tex`, Section 2.1 (Eq. (2.3), line 244), Section 2.2
  (line 276), and Section 3 (Theorem 2, lines 506–512, and proof line 538).
-/

@[expose] public section

open Real Finset Matrix
open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2304_13177

/-- Counterexample to Eq. (2.3) (`\label{eq:2.4}`, `prob.tex`, line 244): for $\mathfrak{K} =
\mathrm{d} = \rho = \Pi = v = 1$ and $u = e^{\mathfrak{K}/\mathrm{d}} e^{\Pi v} = e^2 > 0$, the
exact Gompertz reaction term $\rho u \ln(u / e^{\mathfrak{K}/\mathrm{d}}) = e^2$ differs from the
displayed formula $\rho e^{\Pi v} \Pi v = e$. -/
theorem eq_2_4_missing_exp_counterexample :
    let κ : ℝ := 1
    let d : ℝ := 1
    let ρ : ℝ := 1
    let pi : ℝ := 1
    let v : ℝ := 1
    let u : ℝ := gompertzInvTransform κ d pi v
    0 < u ∧
      ρ * u * Real.log (u / Real.exp (κ / d)) ≠ ρ * Real.exp (pi * v) * (pi * v) := by
  dsimp only
  refine ⟨gompertzInvTransform_pos 1 1 1 1, ?_⟩
  rw [gompertz_reaction_exact]
  simp only [div_self (one_ne_zero : (1 : ℝ) ≠ 0), one_mul, mul_one]
  intro heq
  have h1 : Real.exp 1 * Real.exp 1 = Real.exp 1 * 1 := by simp at heq
  have h2 : Real.exp 1 = 1 := mul_left_cancel₀ (Real.exp_ne_zero 1) h1
  have h3 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  linarith

/-- Counterexample to the degree statement on `prob.tex`, line 276: for $1$-indexed $n = 1$
($0$-indexed `0`) and $\ell = 1 > 0$, the polynomial factor $P_1$ has degree $0 \ne 1$. -/
theorem fkPoly_degree_counterexample :
    (fkPoly 1 0).natDegree ≠ 1 := by
  rw [fkPoly_natDegree (by norm_num : (0 : ℝ) < 1) 0]
  norm_num

private noncomputable def ceIterate (L : ℝ) : ℕ → ℕ → EuclideanSpace ℝ (Fin 1)
  | 0, 0 => WithLp.toLp 2 ![1 / 64]
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | i + 1, j + 1 =>
      if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then
        (1 + L / 2) • ceIterate L i j
      else
        ceIterate L i j

/-- Counterexample to the linearized discrete Grönwall bound in `prob.tex`, line 538 (and Theorem 2,
line 510, in the $i \ge j$ regime): on the genuine $N = 1$ Fourier–Klibanov characteristic scheme
with $S_1 = \mathrm{stiffnessMatrix}(1, 1)$, $C = 1/64 > 0$, $M = K = 2$, and $\Delta t = 1$, all
hypotheses of Theorem 1 are satisfied by $V \equiv 0$ and $\tilde{V} =
\mathrm{ceIterate}(L)$, yet at $(i, j) = (2, 2)$ we have
$\|W_2^2\|_2 > \|W_0^0\|_2 [1 + (1 + 4C)\ln(\frac{C+1}{C+1/2})]$. -/
theorem theorem2_linearized_gronwall_counterexample :
    ∃ (dt C : ℝ) (KMat : ℕ → ℕ → Matrix (Fin 1) (Fin 1) ℝ)
      (GMat : ℕ → ℕ → Fin 1 → Matrix (Fin 1) (Fin 1) ℝ)
      (V V' : ℕ → ℕ → EuclideanSpace ℝ (Fin 1))
      (P : ℕ → ℕ → ℝ),
      0 < dt ∧ 0 < C ∧
      IsCharacteristicSchemeSolution (stiffnessMatrix 1 1) dt KMat GMat V ∧
      IsCharacteristicSchemeSolution (stiffnessMatrix 1 1) dt KMat GMat V' ∧
      (∀ j ≤ 2, ‖V 0 j‖ ≤ C) ∧
      (∀ i ≤ 2, ‖V i 0‖ ≤ C) ∧
      (∀ j ≤ 2, ‖V' 0 j‖ ≤ C) ∧
      (∀ i ≤ 2, ‖V' i 0‖ ≤ C) ∧
      (∀ i j, 0 ≤ P i j) ∧
      (∀ i ≤ 2, ∀ j ≤ 2, ‖KMat i j‖ + ∑ m : Fin 1, ‖GMat i j m‖ ≤ P i j) ∧
      (dt * ‖(stiffnessMatrix 1 1)⁻¹‖ *
          ∑ p ∈ Finset.range 3, ∑ q ∈ Finset.range 3, P p q ≤
        Real.log ((C + 1) / (C + 1 / 2))) ∧
      ‖V 0 0 - V' 0 0‖ * (1 + (1 + 4 * C) * Real.log ((C + 1) / (C + 1 / 2))) <
        ‖V 2 2 - V' 2 2‖ := by
  let C : ℝ := 1 / 64
  let L : ℝ := Real.log ((C + 1) / (C + 1 / 2))
  have hL_ge : 32 / 65 ≤ L := by
    have hlog := Real.one_sub_inv_le_log_of_pos (by norm_num [C] : (0 : ℝ) < (C + 1) / (C + 1 / 2))
    have hval : (1 : ℝ) - ((C + 1) / (C + 1 / 2))⁻¹ = 32 / 65 := by
      dsimp [C]
      norm_num
    dsimp [L]
    linarith
  have hL_pos : 0 < L := by linarith
  have hS_eq_one : stiffnessMatrix 1 1 = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [stiffnessMatrix_apply, stiffnessEntry_self (by norm_num : (0 : ℝ) < 1) 0]
  have hSinv_norm : ‖(stiffnessMatrix 1 1)⁻¹‖ = 1 := by
    rw [hS_eq_one, inv_one, Matrix.frobenius_norm_def]
    simp
  let KMat : ℕ → ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun i j ↦
    if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then (L / 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) else 0
  let GMat : ℕ → ℕ → Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ _ ↦ 0
  let V : ℕ → ℕ → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
  let V' : ℕ → ℕ → EuclideanSpace ℝ (Fin 1) := ceIterate L
  let P : ℕ → ℕ → ℝ := fun i j ↦ ‖KMat i j‖
  have hK_norm : ∀ i j, ‖KMat i j‖ =
      if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then L / 2 else 0 := by
    intro i j
    dsimp [KMat]
    split_ifs
    · rw [norm_smul, Real.norm_of_nonneg (by linarith), Matrix.frobenius_norm_def]
      simp
    · simp
  refine ⟨1, C, KMat, GMat, V, V', P, zero_lt_one, by norm_num [C], ?_, ?_, ?_, ?_, ?_, ?_,
    fun _ _ ↦ norm_nonneg _, fun _ _ _ _ ↦ by simp [P, GMat], ?_, ?_⟩
  · intro i j
    ext m
    simp [V, schemeNonlinOp_apply, quadVec_apply]
  · intro i j
    have hG0 : ∀ X : EuclideanSpace ℝ (Fin 1), quadVec (GMat i j) X = 0 := by
      intro X
      ext m
      simp [quadVec_apply, GMat]
    ext m
    fin_cases m
    by_cases hcond : (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1)
    · simp [V', ceIterate, hS_eq_one, schemeNonlinOp_apply, hG0, KMat, hcond, Matrix.smul_mulVec]
      ring
    · simp [V', ceIterate, hS_eq_one, schemeNonlinOp_apply, hG0, KMat, hcond]
  · intro _ _
    simp [V, C]
  · intro _ _
    simp [V, C]
  · intro j _
    cases j with
    | zero =>
      rw [PiLp.norm_eq_of_L2]
      simp [V', ceIterate, C]
    | succ j =>
      simp [V', ceIterate, C]
  · intro i _
    cases i with
    | zero =>
      rw [PiLp.norm_eq_of_L2]
      simp [V', ceIterate, C]
    | succ i =>
      simp [V', ceIterate, C]
  · have hsumP : ∑ p ∈ Finset.range 3, ∑ q ∈ Finset.range 3, P p q = L := by
      simp only [P, hK_norm, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
      norm_num
    rw [one_mul, hSinv_norm, one_mul, hsumP]
  · have hnorm00 : ‖V 0 0 - V' 0 0‖ = C := by
      rw [PiLp.norm_eq_of_L2]
      simp [V, V', ceIterate, C]
    have hnorm22 : ‖V 2 2 - V' 2 2‖ = C * (1 + L / 2) ^ 2 := by
      rw [PiLp.norm_eq_of_L2]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      have hval22 : (V 2 2).ofLp 0 - (V' 2 2).ofLp 0 = -(C * (1 + L / 2) ^ 2) := by
        simp [V, V', ceIterate, C]
        ring
      rw [hval22, neg_sq, Real.sqrt_sq (by positivity)]
    rw [hnorm00, hnorm22]
    change C * (1 + (1 + 4 * C) * L) < C * (1 + L / 2) ^ 2
    dsimp [C]
    nlinarith [sq_nonneg (L - 32 / 65)]

end Papers.arxiv_2304_13177
