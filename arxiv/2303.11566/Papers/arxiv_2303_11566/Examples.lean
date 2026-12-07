module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinan Hu, Quanyan Zhu, "Detection in
   Human-sensor Systems under Quantum Prospect Theory using Bayesian Persuasion Frameworks",
   arXiv:2303.11566 (v2), https://arxiv.org/abs/2303.11566. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11566.QLRT
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Concrete Decision Paradoxes and Sharpness Counterexamples

This module formalizes the Section 4 sure-thing principle
violation and the Section 3 Proposition 1 refutations of Hu
and Zhu (`arXiv:2303.11566v2`):

1. `prisoners_dilemma_stp_violation` and `prisoners_dilemma_tensor_stp_violation`: concrete
   realizations on $\mathbb{C}^3$ and in the paper's tensor-product prospect space
   $\mathbb{C}^2 \otimes_{\mathbb{C}} \mathbb{C}^5$ ($d = 2$, $K = 5$) of the Section 4
   Prisoner's Dilemma scenario (Figure 2, `main.tex:345-351`, $u_{00} = 20,
   u_{01} = 5, u_{10} = 10, u_{11} = 25$, $\epsilon = 1$), constructing a unit prospect state,
   an orthogonal decomposition into cooperative ($H_0$) and defective ($H_1$) components, and a
   projective decision operator $P$ with known-state defection probabilities $0.26$ and $0.39$,
   attraction factor $q > 0.001$, and unknown-state defection probability
   $\mathbb{P}(a = 1 \mid \Phi) \notin [0.26, 0.39]$, violating the classical law of total
   probability.
2. `strict_qlrt_not_globally_optimal_counterexample`, `strict_qlrt_not_projective_optimal`,
   `strict_qlrt_not_isOptimalReceiverMeasurement`, and
   `strict_qlrt_not_isOptimalReceiverMeasurement_optimistic`: non-degenerate $\mathbb{C}^3$
   counterexamples (`Papers/arxiv_2303_11566/README.md`, `## Formalization Notes`) using strictly
   positive-definite distinct density operators
   $\rho_1 = \frac{2}{100}|0\rangle\langle 0| + \frac{97}{100}|1\rangle\langle 1| +
   \frac{1}{100}|2\rangle\langle 2| \ne
   \frac{1}{100}|0\rangle\langle 0| + \frac{97}{100}|1\rangle\langle 1| +
   \frac{2}{100}|2\rangle\langle 2| = \rho_0$, valid prior $p_0 = p_1 = 1/2$, normalized
   prospect state $|\Phi\rangle = |1\rangle$ with positive evidence, and the rank-$1$ orthogonal
   projection $P' = |v\rangle\langle v|$ for $|v\rangle = \sqrt{1/2}(|1\rangle + |2\rangle)$. For
   **every** threshold $\tau \ge 0$, the strict positive-eigenvalue QLRT projector $P^*_\tau$
   fails to minimize weighted risk (even over orthogonal projections `IsStarProjection P`) both in
   the pessimistic regime $\epsilon = 1/2$ ($u_{00} = u_{11} = -10 < 0$, $u_{01} = u_{10} = 1 > 0$)
   and in the optimistic regime $\epsilon = 2$ ($u_{00} = u_{11} = -1 < 0$,
   $u_{01} = u_{10} = 10 > 0$).

## Main declarations

- `stdBasis2`, `stdBasis3`: standard orthonormal basis vectors of $\mathbb{C}^2$
  (`EuclideanSpace ℂ (Fin 2)`) and $\mathbb{C}^3$ (`EuclideanSpace ℂ (Fin 3)`).
- `prisoners_dilemma_stp_violation`, `prisoners_dilemma_tensor_stp_violation`,
  `prisoners_dilemma_tensor_qlrt_stp_violation`: violations of the sure-thing principle in the
  Prisoner's Dilemma on $\mathbb{C}^3$ and on $\mathbb{C}^2 \otimes_{\mathbb{C}} \mathbb{C}^5$.
- `strict_qlrt_not_globally_optimal_counterexample`, `strict_qlrt_not_projective_optimal`,
  `strict_qlrt_not_isOptimalReceiverMeasurement`,
  `strict_qlrt_not_isOptimalReceiverMeasurement_optimistic`: non-degenerate ($\rho_1 \ne \rho_0$)
  refutations of unguarded Proposition 1 across general
  effects, projective measurements, pessimistic ($\epsilon = 1/2$), and optimistic ($\epsilon = 2$)
  weighting (`Papers/arxiv_2303_11566/README.md`, `## Formalization Notes`).

## Source correspondence

- `main.tex` (`arXiv:2303.11566v2`):
  - Section 4, Figure 2 (`main.tex:345-351`): `prisoners_dilemma_stp_violation`,
    `prisoners_dilemma_tensor_stp_violation`, `prisoners_dilemma_tensor_qlrt_stp_violation`
  - Proposition 1 (`main.tex:288-314`): `strict_qlrt_not_globally_optimal_counterexample`,
    `strict_qlrt_not_projective_optimal`, `strict_qlrt_not_isOptimalReceiverMeasurement`,
    `strict_qlrt_not_isOptimalReceiverMeasurement_optimistic`

## Formalization notes

See `Papers/arxiv_2303_11566/README.md` (`## Formalization Notes`) for the detailed analysis of
`strict_qlrt_not_globally_optimal_counterexample`, `strict_qlrt_not_projective_optimal`,
`strict_qlrt_not_isOptimalReceiverMeasurement`, and
`strict_qlrt_not_isOptimalReceiverMeasurement_optimistic`.
-/

public section

namespace Papers.arxiv_2303_11566

open scoped InnerProductSpace ComplexOrder TensorProduct

section BasisDefinitions

/-- Standard orthonormal basis vector $|i\rangle$ ($i \in \{0, 1\}$) of $\mathbb{C}^2$
(`EuclideanSpace ℂ (Fin 2)`). -/
noncomputable def stdBasis2 (i : Fin 2) : EuclideanSpace ℂ (Fin 2) :=
  EuclideanSpace.single i (1 : ℂ)

/-- Unfolding identity for `stdBasis2`. -/
lemma stdBasis2_def (i : Fin 2) :
    stdBasis2 i = EuclideanSpace.single i (1 : ℂ) := (rfl)

/-- Standard orthonormal basis vector $|i\rangle$ ($i \in \{0, 1, 2\}$) of $\mathbb{C}^3$
(`EuclideanSpace ℂ (Fin 3)`). -/
noncomputable def stdBasis3 (i : Fin 3) : EuclideanSpace ℂ (Fin 3) :=
  EuclideanSpace.single i (1 : ℂ)

/-- Unfolding identity for `stdBasis3`. -/
lemma stdBasis3_def (i : Fin 3) :
    stdBasis3 i = EuclideanSpace.single i (1 : ℂ) := (rfl)

end BasisDefinitions

section QutritHelpers

private abbrev Qutrit3 := EuclideanSpace ℂ (Fin 3)

private noncomputable def e3 (i : Fin 3) : Qutrit3 := stdBasis3 i

private lemma inner_e3 (i j : Fin 3) : ⟪e3 i, e3 j⟫_ℂ = if i = j then 1 else 0 := by
  simp [e3, stdBasis3, EuclideanSpace.inner_single_left, PiLp.single_apply]

private lemma inner_e3_self (i : Fin 3) : ⟪e3 i, e3 i⟫_ℂ = 1 := by
  rw [inner_e3]
  simp

private lemma inner_e3_eq_zero {i j : Fin 3} (hij : i ≠ j) : ⟪e3 i, e3 j⟫_ℂ = 0 := by
  simp [inner_e3, hij]

private lemma inner_e3_left (i : Fin 3) (x : Qutrit3) : ⟪e3 i, x⟫_ℂ = x i := by
  simp [e3, stdBasis3, EuclideanSpace.inner_single_left]

private lemma inner_e3_linComb3 (a₀ a₁ a₂ : ℝ) (i : Fin 3) :
    ⟪e3 i, (a₀ : ℂ) • e3 0 + (a₁ : ℂ) • e3 1 + (a₂ : ℂ) • e3 2⟫_ℂ =
      if i = 0 then (a₀ : ℂ) else if i = 1 then (a₁ : ℂ) else (a₂ : ℂ) := by
  rw [inner_e3_left]
  fin_cases i <;> simp [e3, stdBasis3]

private noncomputable def rankOne3 (v : Qutrit3) : Qutrit3 →ₗ[ℂ] Qutrit3 :=
  (InnerProductSpace.rankOne ℂ v v : Qutrit3 →ₗ[ℂ] Qutrit3)

private lemma rankOne3_apply (v x : Qutrit3) :
    rankOne3 v x = ⟪v, x⟫_ℂ • v :=
  rfl

private lemma isPositive_rankOne3 (v : Qutrit3) : (rankOne3 v).IsPositive :=
  (ContinuousLinearMap.isPositive_toLinearMap_iff _).mpr
    (InnerProductSpace.isPositive_rankOne_self v)

end QutritHelpers

section PrisonersDilemma

/-- Section 4 Prisoner's Dilemma violation of the sure-thing principle
(Figure 2, `main.tex:345-351`, $d = 2$, $u_{00} = 20$, $u_{01} = 5$,
$u_{10} = 10$, $u_{11} = 25$, $\epsilon = 1$): there exists a unit-norm prospect state
$|\Phi\rangle$ decomposed into orthogonal cooperative ($H_0$) and defective ($H_1$) components
$\Phi_0, \Phi_1$ and a projective decision operator $P$ whose conditional defection probabilities
under $H_0$ and $H_1$ are $0.26$ and $0.39$, whose attraction factor exceeds $0.001$, and whose
unknown-state defection probability $\mathbb{P}(a = 1 \mid \Phi)$ lies outside the convex hull
$[0.26, 0.39]$ (specifically exceeding $\max(0.26, 0.39) = 0.39$), violating the classical law of
total probability. -/
theorem prisoners_dilemma_stp_violation :
    ∃ (Φ : EuclideanSpace ℂ (Fin 3)) (Φk : Fin 2 → EuclideanSpace ℂ (Fin 3))
      (P : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)),
      ‖Φ‖ = 1 ∧
      (∃ c : Fin 2 → ℂ, (∀ k, Φk k = c k • stdBasis3 k.castSucc) ∧ ∑ k, ‖c k‖ ^ 2 = 1) ∧
      Φ = Φk 0 + Φk 1 ∧
      ⟪Φk 0, Φk 1⟫_ℂ = 0 ∧
      IsStarProjection P ∧
      (⟪stdBasis3 0, P (stdBasis3 0)⟫_ℂ).re = 26 / 100 ∧
      (⟪stdBasis3 1, P (stdBasis3 1)⟫_ℂ).re = 39 / 100 ∧
      (1 : ℝ) / 1000 < attractionFactor P Φ Φk ∧
      max ((⟪stdBasis3 0, P (stdBasis3 0)⟫_ℂ).re)
        ((⟪stdBasis3 1, P (stdBasis3 1)⟫_ℂ).re) < decisionProb P Φ := by
  let shalf : ℝ := Real.sqrt (1 / 2)
  let Φk : Fin 2 → Qutrit3 := ![(shalf : ℂ) • e3 0, (shalf : ℂ) • e3 1]
  let Φ : Qutrit3 := Φk 0 + Φk 1
  let b₀ : ℝ := Real.sqrt (26 / 100)
  let b₁ : ℝ := Real.sqrt (39 / 100)
  let b₂ : ℝ := Real.sqrt (35 / 100)
  let u : Qutrit3 := (b₀ : ℂ) • e3 0 + (b₁ : ℂ) • e3 1 + (b₂ : ℂ) • e3 2
  let P : Qutrit3 →ₗ[ℂ] Qutrit3 := rankOne3 u
  have hshalf_sq : shalf ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hb₀_sq : b₀ ^ 2 = 26 / 100 := Real.sq_sqrt (by norm_num)
  have hb₁_sq : b₁ ^ 2 = 39 / 100 := Real.sq_sqrt (by norm_num)
  have hb₂_sq : b₂ ^ 2 = 35 / 100 := Real.sq_sqrt (by norm_num)
  have hu_e : ∀ i : Fin 3, ⟪e3 i, u⟫_ℂ =
      if i = 0 then (b₀ : ℂ) else if i = 1 then (b₁ : ℂ) else (b₂ : ℂ) :=
    inner_e3_linComb3 b₀ b₁ b₂
  have hu_norm : ‖u‖ = 1 := by
    have hu_sq : ‖u‖ ^ 2 = 1 := by
      rw [← Complex.ofReal_inj]
      push_cast
      change (RCLike.ofReal ‖u‖) ^ 2 = 1
      rw [← inner_self_eq_norm_sq_to_K]
      have hlhs : ⟪u, u⟫_ℂ =
          (b₀ : ℂ) * ⟪e3 0, u⟫_ℂ + (b₁ : ℂ) * ⟪e3 1, u⟫_ℂ + (b₂ : ℂ) * ⟪e3 2, u⟫_ℂ := by
        simp only [u, inner_add_left, inner_smul_left, Complex.conj_ofReal]
      rw [hlhs, hu_e 0, hu_e 1, hu_e 2]
      simp only [ite_true, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
        show (2 : Fin 3) ≠ 1 by decide, ite_false]
      exact_mod_cast (by linear_combination hb₀_sq + hb₁_sq + hb₂_sq :
        b₀ * b₀ + b₁ * b₁ + b₂ * b₂ = 1)
    have hnn : 0 ≤ ‖u‖ := norm_nonneg u
    nlinarith
  have hΦ_orth : ⟪Φk 0, Φk 1⟫_ℂ = 0 := by
    simp only [Φk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      inner_smul_left, inner_smul_right, inner_e3_eq_zero (show (0 : Fin 3) ≠ 1 by decide),
      mul_zero]
  have hΦ_norm : ‖Φ‖ = 1 := by
    have hΦ_sq : ‖Φ‖ ^ 2 = 1 := by
      rw [← Complex.ofReal_inj]
      push_cast
      change (RCLike.ofReal ‖Φ‖) ^ 2 = 1
      rw [← inner_self_eq_norm_sq_to_K]
      simp only [Φ, Φk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        inner_e3_self, inner_e3_eq_zero (show (0 : Fin 3) ≠ 1 by decide),
        inner_e3_eq_zero (show (1 : Fin 3) ≠ 0 by decide),
        Complex.conj_ofReal, mul_one, mul_zero, add_zero, zero_add]
      exact_mod_cast (by linear_combination hshalf_sq + hshalf_sq :
        shalf * shalf + shalf * shalf = 1)
    have hnn : 0 ≤ ‖Φ‖ := norm_nonneg Φ
    nlinarith
  have hP_proj : IsStarProjection P := by
    rw [LinearMap.isStarProjection_iff_isSymmetricProjection]
    refine ⟨?_, (isPositive_rankOne3 u).isSymmetric⟩
    have hu_inner : ⟪u, u⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hu_norm]
      simp
    ext x
    simp only [P, mul_apply_eq_comp, rankOne3_apply, inner_smul_right, hu_inner, mul_one]
  have hp0 : (⟪e3 0, P (e3 0)⟫_ℂ).re = 26 / 100 := by
    have h0 : ⟪u, e3 0⟫_ℂ = (b₀ : ℂ) := by
      rw [← inner_conj_symm, hu_e 0]
      simp
    simp only [P, rankOne3_apply, h0, inner_smul_right, hu_e 0, ite_true]
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
    nlinarith
  have hp1 : (⟪e3 1, P (e3 1)⟫_ℂ).re = 39 / 100 := by
    have h1 : ⟪u, e3 1⟫_ℂ = (b₁ : ℂ) := by
      rw [← inner_conj_symm, hu_e 1]
      simp [show (1 : Fin 3) ≠ 0 by decide]
    simp only [P, rankOne3_apply, h1, inner_smul_right, hu_e 1,
      show (1 : Fin 3) ≠ 0 by decide, ite_false, ite_true]
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
    nlinarith
  have hutil : utilityFactor P Φk = 65 / 200 := by
    rw [utilityFactor_def, Fin.sum_univ_two]
    simp only [Φk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    have h0 : ((shalf : ℂ) * ((shalf : ℂ) * ⟪e3 0, P (e3 0)⟫_ℂ)).re =
        shalf ^ 2 * (⟪e3 0, P (e3 0)⟫_ℂ).re := by
      simp [sq, mul_assoc]
    have h1 : ((shalf : ℂ) * ((shalf : ℂ) * ⟪e3 1, P (e3 1)⟫_ℂ)).re =
        shalf ^ 2 * (⟪e3 1, P (e3 1)⟫_ℂ).re := by
      simp [sq, mul_assoc]
    rw [h0, h1, hshalf_sq, hp0, hp1]
    norm_num
  have hcross : (⟪Φk 0, P (Φk 1)⟫_ℂ).re = (1 / 2) * (b₀ * b₁) := by
    have h1 : ⟪u, e3 1⟫_ℂ = (b₁ : ℂ) := by
      rw [← inner_conj_symm, hu_e 1]
      simp [show (1 : Fin 3) ≠ 0 by decide]
    simp only [Φk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      P, rankOne3_apply, map_smul, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, h1, hu_e 0, ite_true]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    calc
      shalf * (b₁ * (shalf * b₀)) = shalf ^ 2 * (b₀ * b₁) := by ring
      _ = (1 / 2) * (b₀ * b₁) := by rw [hshalf_sq]
  have hcross_symm : (⟪Φk 1, P (Φk 0)⟫_ℂ).re = (⟪Φk 0, P (Φk 1)⟫_ℂ).re := by
    have hsym := (isPositive_rankOne3 u).isSymmetric (Φk 1) (Φk 0)
    have hre : (⟪P (Φk 1), Φk 0⟫_ℂ).re = (⟪Φk 1, P (Φk 0)⟫_ℂ).re := congr_arg Complex.re hsym
    have hconj : (⟪Φk 0, P (Φk 1)⟫_ℂ).re = (⟪P (Φk 1), Φk 0⟫_ℂ).re := by
      rw [← inner_conj_symm, Complex.conj_re]
    rw [← hre, hconj]
  have hdec : decisionProb P Φ = utilityFactor P Φk + 2 * (⟪Φk 0, P (Φk 1)⟫_ℂ).re := by
    rw [decisionProb_def]
    simp only [Φ, map_add, inner_add_left, inner_add_right, Complex.add_re]
    rw [utilityFactor_def, Fin.sum_univ_two, hcross_symm]
    ring
  have hq_eq : attractionFactor P Φ Φk = 2 * (⟪Φk 0, P (Φk 1)⟫_ℂ).re := by
    rw [attractionFactor_def, hdec, add_sub_cancel_left]
  have hprod : (31 : ℝ) / 100 < b₀ * b₁ := by
    have hsq1 : (31 : ℝ) / 100 < b₀ + b₁ := by
      have hb₀_pos : 0 < b₀ := Real.sqrt_pos.mpr (by norm_num)
      have hb₁_pos : 0 < b₁ := Real.sqrt_pos.mpr (by norm_num)
      have hgt : (1 : ℝ) / 2 < b₀ := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
    have hb_prod_sq : (b₀ * b₁) ^ 2 = (26 / 100) * (39 / 100) := by
      calc
        (b₀ * b₁) ^ 2 = b₀ ^ 2 * b₁ ^ 2 := by ring
        _ = (26 / 100) * (39 / 100) := by rw [hb₀_sq, hb₁_sq]
    have hb_nonneg : 0 ≤ b₀ * b₁ := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith
  have hq_pos : (1 : ℝ) / 1000 < attractionFactor P Φ Φk := by
    rw [hq_eq, hcross]
    linarith
  have hc_witness :
      ∃ c : Fin 2 → ℂ, (∀ k, Φk k = c k • stdBasis3 k.castSucc) ∧ ∑ k, ‖c k‖ ^ 2 = 1 := by
    refine ⟨fun _ ↦ (shalf : ℂ), fun k ↦ by fin_cases k <;> rfl, ?_⟩
    rw [Fin.sum_univ_two, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    linear_combination hshalf_sq + hshalf_sq
  refine ⟨Φ, Φk, P, hΦ_norm, hc_witness, rfl, hΦ_orth, hP_proj, hp0, hp1, hq_pos, ?_⟩
  change max ((⟪e3 0, P (e3 0)⟫_ℂ).re) ((⟪e3 1, P (e3 1)⟫_ℂ).re) < decisionProb P Φ
  rw [hp0, hp1, max_eq_right (by norm_num), hdec, hutil, hcross]
  linarith

/-- Section 4 Prisoner's Dilemma violation of the sure-thing principle
(Figure 2, `main.tex:345-351`, $d = 2$, $K = 5$ matching `main.tex:345`,
$u_{00} = 20$, $u_{01} = 5$, $u_{10} = 10$, $u_{11} = 25$, $\epsilon = 1$) realized directly in
the paper's tensor-product prospect space
$\mathbb{C}^2 \otimes_{\mathbb{C}} \mathbb{C}^5$ using `prospectState`: there exist a unit
cognitive state $|\psi\rangle \in \mathbb{C}^2$, an orthonormal perception basis
$\{|\varphi_k\rangle\}_{k=0}^4 \subset \mathbb{C}^5$, normalized amplitudes
$\sum_k \|a_k\|^2 = 1$, and a projective decision operator $P$ on
$\mathbb{C}^2 \otimes_{\mathbb{C}} \mathbb{C}^5$ whose component defection probabilities are
$0.26$ and $0.39$, whose attraction factor exceeds $0.001$, and whose prospect-state defection
probability $\mathbb{P}(a = 1 \mid \Phi) \notin [0.26, 0.39]$. -/
theorem prisoners_dilemma_tensor_stp_violation :
    ∃ (ψ : Unit → EuclideanSpace ℂ (Fin 2))
      (φ : Fin 5 → EuclideanSpace ℂ (Fin 5))
      (a : Unit → Fin 5 → ℂ)
      (P : (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 5)) →ₗ[ℂ]
        (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 5))),
      (∀ s, ‖ψ s‖ = 1) ∧
      Orthonormal ℂ φ ∧
      (∀ s, ∑ k, ‖a s k‖ ^ 2 = 1) ∧
      (∀ k : Fin 5, k ≠ 0 → k ≠ 1 → a () k = 0) ∧
      ‖prospectState ψ φ a ()‖ = 1 ∧
      IsStarProjection P ∧
      decisionProb P (ψ () ⊗ₜ[ℂ] φ 0) = 26 / 100 ∧
      decisionProb P (ψ () ⊗ₜ[ℂ] φ 1) = 39 / 100 ∧
      utilityFactor P (fun k ↦ a () k • (ψ () ⊗ₜ[ℂ] φ k)) ∈ Set.Icc (26 / 100 : ℝ) (39 / 100) ∧
      (1 : ℝ) / 1000 <
        attractionFactor P (prospectState ψ φ a ())
          (fun k ↦ a () k • (ψ () ⊗ₜ[ℂ] φ k)) ∧
      decisionProb P (prospectState ψ φ a ()) ∉ Set.Icc (26 / 100 : ℝ) (39 / 100) := by
  let ψ : Unit → EuclideanSpace ℂ (Fin 2) := fun _ ↦ stdBasis2 0
  let φ : Fin 5 → EuclideanSpace ℂ (Fin 5) := fun i ↦ EuclideanSpace.single i (1 : ℂ)
  let shalf : ℝ := Real.sqrt (1 / 2)
  let a : Unit → Fin 5 → ℂ := fun _ k ↦ if k = 0 ∨ k = 1 then (shalf : ℂ) else 0
  let b₀ : ℝ := Real.sqrt (26 / 100)
  let b₁ : ℝ := Real.sqrt (39 / 100)
  let b₂ : ℝ := Real.sqrt (35 / 100)
  let t00 : EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 5) := stdBasis2 0 ⊗ₜ[ℂ] φ 0
  let t01 : EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 5) := stdBasis2 0 ⊗ₜ[ℂ] φ 1
  let t10 : EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 5) := stdBasis2 1 ⊗ₜ[ℂ] φ 0
  let u : EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 5) :=
    (b₀ : ℂ) • t00 + (b₁ : ℂ) • t01 + (b₂ : ℂ) • t10
  let P : (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 5)) →ₗ[ℂ]
      (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 5)) :=
    (InnerProductSpace.rankOne ℂ u u :
      (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 5)) →ₗ[ℂ]
      (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 5)))
  have hshalf_sq : shalf ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hb₀_sq : b₀ ^ 2 = 26 / 100 := Real.sq_sqrt (by norm_num)
  have hb₁_sq : b₁ ^ 2 = 39 / 100 := Real.sq_sqrt (by norm_num)
  have hb₂_sq : b₂ ^ 2 = 35 / 100 := Real.sq_sqrt (by norm_num)
  have he2_inner : ∀ i j : Fin 2, ⟪stdBasis2 i, stdBasis2 j⟫_ℂ = if i = j then 1 else 0 :=
    fun i j ↦ by simp [stdBasis2, EuclideanSpace.inner_single_left, PiLp.single_apply]
  have hφ_inner : ∀ i j : Fin 5, ⟪φ i, φ j⟫_ℂ = if i = j then 1 else 0 := fun i j ↦ by
    simp [φ, EuclideanSpace.inner_single_left, PiLp.single_apply]
  have hψ_orth : Orthonormal ℂ stdBasis2 := orthonormal_iff_ite.mpr he2_inner
  have hφ_orth : Orthonormal ℂ φ := orthonormal_iff_ite.mpr hφ_inner
  have hψ_norm : ∀ s, ‖ψ s‖ = 1 := fun _ ↦ hψ_orth.1 0
  have ha_norm : ∀ s, ∑ k, ‖a s k‖ ^ 2 = 1 := fun _ ↦ by
    have hshalf_nn : 0 ≤ shalf := Real.sqrt_nonneg _
    rw [Fin.sum_univ_five]
    simp only [a, Fin.isValue, true_or, or_true, reduceIte, Complex.norm_real,
      Real.norm_of_nonneg hshalf_nn, show ¬((2 : Fin 5) = 0 ∨ (2 : Fin 5) = 1) by decide,
      show ¬((3 : Fin 5) = 0 ∨ (3 : Fin 5) = 1) by decide,
      show ¬((4 : Fin 5) = 0 ∨ (4 : Fin 5) = 1) by decide, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    linear_combination hshalf_sq + hshalf_sq
  have hΦ_norm : ‖prospectState ψ φ a ()‖ = 1 :=
    norm_prospectState_eq_one () (hψ_norm ()) hφ_orth (ha_norm ())
  have ht_inner : ∀ (i₁ i₂ : Fin 2) (j₁ j₂ : Fin 5),
      ⟪stdBasis2 i₁ ⊗ₜ[ℂ] φ j₁, stdBasis2 i₂ ⊗ₜ[ℂ] φ j₂⟫_ℂ =
        if i₁ = i₂ ∧ j₁ = j₂ then 1 else 0 := fun i₁ i₂ j₁ j₂ ↦ by
    rw [TensorProduct.inner_tmul, he2_inner, hφ_inner]
    split_ifs <;> simp_all
  have hu_t00 : ⟪t00, u⟫_ℂ = (b₀ : ℂ) := by
    simp only [u, t00, t01, t10, inner_add_right, inner_smul_right]
    rw [ht_inner 0 0 0 0, ht_inner 0 0 0 1, ht_inner 0 1 0 0]
    simp
  have hu_t01 : ⟪t01, u⟫_ℂ = (b₁ : ℂ) := by
    simp only [u, t00, t01, t10, inner_add_right, inner_smul_right]
    rw [ht_inner 0 0 1 0, ht_inner 0 0 1 1, ht_inner 0 1 1 0]
    simp
  have hu_t10 : ⟪t10, u⟫_ℂ = (b₂ : ℂ) := by
    simp only [u, t00, t01, t10, inner_add_right, inner_smul_right]
    rw [ht_inner 1 0 0 0, ht_inner 1 0 0 1, ht_inner 1 1 0 0]
    simp
  have hu_inner : ⟪u, u⟫_ℂ = 1 := by
    have hlhs : ⟪u, u⟫_ℂ =
        (b₀ : ℂ) * ⟪t00, u⟫_ℂ + (b₁ : ℂ) * ⟪t01, u⟫_ℂ + (b₂ : ℂ) * ⟪t10, u⟫_ℂ := by
      simp only [u, inner_add_left, inner_smul_left, Complex.conj_ofReal]
    rw [hlhs, hu_t00, hu_t01, hu_t10]
    exact_mod_cast (by linear_combination hb₀_sq + hb₁_sq + hb₂_sq :
      b₀ * b₀ + b₁ * b₁ + b₂ * b₂ = 1)
  have hP_pos : P.IsPositive :=
    (ContinuousLinearMap.isPositive_toLinearMap_iff _).mpr
      (InnerProductSpace.isPositive_rankOne_self u)
  have hP_proj : IsStarProjection P := by
    rw [LinearMap.isStarProjection_iff_isSymmetricProjection]
    refine ⟨?_, hP_pos.isSymmetric⟩
    refine LinearMap.ext fun x ↦ ?_
    simp only [P, mul_apply_eq_comp, ContinuousLinearMap.coe_coe,
      InnerProductSpace.rankOne_apply, inner_smul_right, hu_inner, mul_one]
  have hp0 : decisionProb P (ψ () ⊗ₜ[ℂ] φ 0) = 26 / 100 := by
    have h0 : ⟪u, t00⟫_ℂ = (b₀ : ℂ) := by
      rw [← inner_conj_symm, hu_t00, Complex.conj_ofReal]
    rw [decisionProb_def]
    change (⟪t00, ⟪u, t00⟫_ℂ • u⟫_ℂ).re = 26 / 100
    rw [inner_smul_right, h0, hu_t00, ← Complex.ofReal_mul, Complex.ofReal_re]
    nlinarith
  have hp1 : decisionProb P (ψ () ⊗ₜ[ℂ] φ 1) = 39 / 100 := by
    have h1 : ⟪u, t01⟫_ℂ = (b₁ : ℂ) := by
      rw [← inner_conj_symm, hu_t01, Complex.conj_ofReal]
    rw [decisionProb_def]
    change (⟪t01, ⟪u, t01⟫_ℂ • u⟫_ℂ).re = 39 / 100
    rw [inner_smul_right, h1, hu_t01, ← Complex.ofReal_mul, Complex.ofReal_re]
    nlinarith
  have hp_ge2 : ∀ k : Fin 5, k ≠ 0 → k ≠ 1 → decisionProb P (ψ () ⊗ₜ[ℂ] φ k) = 0 := by
    intro k hk0 hk1
    have huk : ⟪u, stdBasis2 0 ⊗ₜ[ℂ] φ k⟫_ℂ = 0 := by
      rw [← inner_conj_symm]
      simp only [u, inner_add_right, inner_smul_right, t00, t01, t10]
      rw [ht_inner 0 0 k 0, ht_inner 0 0 k 1, ht_inner 0 1 k 0]
      simp [hk0, hk1]
    rw [decisionProb_def]
    change (⟪stdBasis2 0 ⊗ₜ[ℂ] φ k, ⟪u, stdBasis2 0 ⊗ₜ[ℂ] φ k⟫_ℂ • u⟫_ℂ).re = 0
    rw [huk, zero_smul, inner_zero_right, Complex.zero_re]
  have hutil : utilityFactor P (fun k ↦ a () k • (ψ () ⊗ₜ[ℂ] φ k)) = 65 / 200 := by
    have hshalf_nn : 0 ≤ shalf := Real.sqrt_nonneg _
    rw [utilityFactor_prospectState, Fin.sum_univ_five]
    simp only [a, Fin.isValue, true_or, or_true, reduceIte, Complex.norm_real,
      Real.norm_of_nonneg hshalf_nn, show ¬((2 : Fin 5) = 0 ∨ (2 : Fin 5) = 1) by decide,
      show ¬((3 : Fin 5) = 0 ∨ (3 : Fin 5) = 1) by decide,
      show ¬((4 : Fin 5) = 0 ∨ (4 : Fin 5) = 1) by decide, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero]
    rw [hshalf_sq, hp0, hp1]
    norm_num
  have hΦ_eq : prospectState ψ φ a () = (shalf : ℂ) • t00 + (shalf : ℂ) • t01 := by
    rw [prospectState_def, Fin.sum_univ_five]
    simp only [a, ψ, t00, t01, Fin.isValue, true_or, or_true, reduceIte,
      show ¬((2 : Fin 5) = 0 ∨ (2 : Fin 5) = 1) by decide,
      show ¬((3 : Fin 5) = 0 ∨ (3 : Fin 5) = 1) by decide,
      show ¬((4 : Fin 5) = 0 ∨ (4 : Fin 5) = 1) by decide, zero_smul, add_zero]
  have hcross_val : ⟪u, prospectState ψ φ a ()⟫_ℂ = ((shalf * (b₀ + b₁) : ℝ) : ℂ) := by
    have h0 : ⟪u, t00⟫_ℂ = (b₀ : ℂ) := by
      rw [← inner_conj_symm, hu_t00, Complex.conj_ofReal]
    have h1 : ⟪u, t01⟫_ℂ = (b₁ : ℂ) := by
      rw [← inner_conj_symm, hu_t01, Complex.conj_ofReal]
    rw [hΦ_eq, inner_add_right, inner_smul_right, inner_smul_right, h0, h1]
    push_cast
    ring
  have hdec : decisionProb P (prospectState ψ φ a ()) = 65 / 200 + b₀ * b₁ := by
    have hleft : ⟪prospectState ψ φ a (), u⟫_ℂ = ((shalf * (b₀ + b₁) : ℝ) : ℂ) := by
      rw [← inner_conj_symm, hcross_val, Complex.conj_ofReal]
    rw [decisionProb_def]
    change (⟪prospectState ψ φ a (), ⟪u, prospectState ψ φ a ()⟫_ℂ • u⟫_ℂ).re = 65 / 200 + b₀ * b₁
    rw [inner_smul_right, hcross_val, hleft, ← Complex.ofReal_mul, Complex.ofReal_re]
    calc
      shalf * (b₀ + b₁) * (shalf * (b₀ + b₁)) =
          shalf ^ 2 * (b₀ ^ 2 + b₁ ^ 2 + 2 * (b₀ * b₁)) := by ring
      _ = (1 / 2) * (26 / 100 + 39 / 100 + 2 * (b₀ * b₁)) := by
          rw [hshalf_sq, hb₀_sq, hb₁_sq]
      _ = 65 / 200 + b₀ * b₁ := by ring
  have hprod : (31 : ℝ) / 100 < b₀ * b₁ := by
    have hb_prod_sq : (b₀ * b₁) ^ 2 = (26 / 100) * (39 / 100) := by
      calc
        (b₀ * b₁) ^ 2 = b₀ ^ 2 * b₁ ^ 2 := by ring
        _ = (26 / 100) * (39 / 100) := by rw [hb₀_sq, hb₁_sq]
    have hb_nonneg : 0 ≤ b₀ * b₁ := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith
  have hq_pos : (1 : ℝ) / 1000 <
      attractionFactor P (prospectState ψ φ a ()) (fun k ↦ a () k • (ψ () ⊗ₜ[ℂ] φ k)) := by
    rw [attractionFactor_def, hdec, hutil]
    linarith
  have hnot_mem : decisionProb P (prospectState ψ φ a ()) ∉ Set.Icc (26 / 100 : ℝ) (39 / 100) := by
    intro hmem
    linarith [hmem.2, hdec, hprod]
  have ha_supp : ∀ k : Fin 5, k ≠ 0 → k ≠ 1 → a () k = 0 := fun k hk0 hk1 ↦ by
    simp [a, hk0, hk1]
  have hutil_mem :
      utilityFactor P (fun k ↦ a () k • (ψ () ⊗ₜ[ℂ] φ k)) ∈ Set.Icc (26 / 100 : ℝ) (39 / 100) := by
    rw [hutil]
    norm_num
  exact ⟨ψ, φ, a, P, hψ_norm, hφ_orth, ha_norm, ha_supp, hΦ_norm, hP_proj, hp0, hp1,
    hutil_mem, hq_pos, hnot_mem⟩

private lemma qlrtProjector_rankOne_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {u w : E} (hu : ⟪u, u⟫_ℂ = 1) (hw : ⟪w, w⟫_ℂ = 1)
    (huw : ⟪u, w⟫_ℂ = 0) {τ : ℝ} (hτ : 0 ≤ τ)
    (hρ₁ : ((InnerProductSpace.rankOne ℂ u u : E →ₗ[ℂ] E)).IsSymmetric)
    (hρ₀ : ((InnerProductSpace.rankOne ℂ w w : E →ₗ[ℂ] E)).IsSymmetric) :
    qlrtProjector hρ₁ hρ₀ τ = (InnerProductSpace.rankOne ℂ u u : E →ₗ[ℂ] E) := by
  let ρ₁ : E →ₗ[ℂ] E := (InnerProductSpace.rankOne ℂ u u : E →ₗ[ℂ] E)
  let ρ₀ : E →ₗ[ℂ] E := (InnerProductSpace.rankOne ℂ w w : E →ₗ[ℂ] E)
  have hwu : ⟪w, u⟫_ℂ = 0 := by rw [← inner_conj_symm, huw, map_zero]
  have hρ₁_apply : ∀ v : E, ρ₁ v = ⟪u, v⟫_ℂ • u := fun _ ↦ rfl
  have hρ₀_apply : ∀ v : E, ρ₀ v = ⟪w, v⟫_ℂ • w := fun _ ↦ rfl
  have hDu : likelihoodDiff ρ₁ ρ₀ τ u = ((1 : ℝ) : ℂ) • u := by
    rw [likelihoodDiff_def, LinearMap.sub_apply, LinearMap.smul_apply, hρ₁_apply, hρ₀_apply,
      hu, hwu, Complex.ofReal_one, one_smul, zero_smul, smul_zero, sub_zero]
  have hDw : likelihoodDiff ρ₁ ρ₀ τ w = ((-τ : ℝ) : ℂ) • w := by
    rw [likelihoodDiff_def, LinearMap.sub_apply, LinearMap.smul_apply, hρ₁_apply, hρ₀_apply,
      huw, hw, one_smul, zero_smul, zero_sub, Complex.ofReal_neg, neg_smul]
  have hPu : qlrtProjector hρ₁ hρ₀ τ u = u :=
    qlrtProjector_apply_of_eigenvector_pos hρ₁ hρ₀ τ one_pos hDu
  have hPw : qlrtProjector hρ₁ hρ₀ τ w = 0 :=
    qlrtProjector_apply_of_eigenvector_nonpos hρ₁ hρ₀ τ (by linarith only [hτ]) hDw
  refine LinearMap.ext fun x ↦ ?_
  let z : E := x - ⟪u, x⟫_ℂ • u - ⟪w, x⟫_ℂ • w
  have huz : ⟪u, z⟫_ℂ = 0 := by
    simp only [z, inner_sub_right, inner_smul_right, hu, huw, mul_one, mul_zero, sub_self]
  have hwz : ⟪w, z⟫_ℂ = 0 := by
    simp only [z, inner_sub_right, inner_smul_right, hwu, hw, mul_zero, mul_one, sub_zero, sub_self]
  have hDz : likelihoodDiff ρ₁ ρ₀ τ z = ((0 : ℝ) : ℂ) • z := by
    rw [likelihoodDiff_def, LinearMap.sub_apply, LinearMap.smul_apply, hρ₁_apply, hρ₀_apply,
      huz, hwz]
    simp only [zero_smul, smul_zero, sub_zero, Complex.ofReal_zero]
  have hPz : qlrtProjector hρ₁ hρ₀ τ z = 0 :=
    qlrtProjector_apply_of_eigenvector_nonpos hρ₁ hρ₀ τ le_rfl hDz
  have hx : x = ⟪u, x⟫_ℂ • u + ⟪w, x⟫_ℂ • w + z := by dsimp [z]; abel
  conv_lhs => rw [hx]
  rw [map_add, map_add, map_smul, map_smul, hPu, hPw, hPz, smul_zero, add_zero, add_zero]
  rfl

private lemma humanWeightedRisk_shifted_loss_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (ρ₁ ρ₀ P : E →ₗ[ℂ] E) (p₀ p₁ : ℝ)
    (Φ : E) (hden : p₀ * (⟪Φ, ρ₀ Φ⟫_ℂ).re + p₁ * (⟪Φ, ρ₁ Φ⟫_ℂ).re ≠ 0) :
    humanWeightedRisk (prospectWeight 1) (-5) 10 5 (-10) ρ₁ ρ₀ P p₀ p₁ Φ =
      15 - humanWeightedRisk (prospectWeight 1) 20 5 10 25 ρ₁ ρ₀ P p₀ p₁ Φ := by
  have hsum : posteriorNormal ρ₀ ρ₁ p₀ p₁ Φ + posteriorAbnormal ρ₀ ρ₁ p₀ p₁ Φ = 1 :=
    posteriorNormal_add_posteriorAbnormal_eq_one ρ₀ ρ₁ p₀ p₁ Φ hden
  simp only [humanWeightedRisk_def, prospectWeight_one_exp]
  linear_combination 15 * hsum

/-- Section 4 Prisoner's Dilemma violation of the sure-thing principle derived directly from
QLRT receiver optimality (`isOptimalReceiverMeasurement_qlrtProjector_prospectWeight_one`) with
$\epsilon = 1$, $d = 2$, $K = 5$, and shifted reward-to-loss payoffs
$(u_{00}, u_{01}, u_{10}, u_{11}) = (-5, 10, 5, -10) = 15 - (20, 5, 10, 25)$ matching the
Section 4 payoff differences $u_{01} - u_{00} = 15$ and $u_{10} - u_{11} = 15$: there exist
distinct density operators $\rho_1 \ne \rho_0$ and a prospect state `prospectState ψ φ a ()` on
$\mathbb{C}^2 \otimes_{\mathbb{C}} \mathbb{C}^5$ whose optimal linear-weight QLRT projector
$P = P^*_{\tau^*}$ satisfies `IsOptimalReceiverMeasurement`, maximizes the literal Section 4
reward objective $(20, 5, 10, 25)$, achieves conditional defection probabilities $0.26$ and
$0.39$, has attraction factor $> 0.001$, and yields
$\mathbb{P}(a = 1 \mid \Phi) \notin [0.26, 0.39]$. -/
theorem prisoners_dilemma_tensor_qlrt_stp_violation :
    ∃ (ψ : Unit → EuclideanSpace ℂ (Fin 2))
      (φ : Fin 5 → EuclideanSpace ℂ (Fin 5))
      (a : Unit → Fin 5 → ℂ)
      (ρ₁ ρ₀ : (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 5)) →ₗ[ℂ]
        (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 5)))
      (hρ₁ : QuantumInformation.IsDensityOperator ρ₁)
      (hρ₀ : QuantumInformation.IsDensityOperator ρ₀)
      (Φ : EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 5))
      (P : (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 5)) →ₗ[ℂ]
        (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 5))),
      Φ = prospectState ψ φ a () ∧
      P = qlrtProjector hρ₁.isPositive.isSymmetric hρ₀.isPositive.isSymmetric
        (linearOptimalThreshold (-5) 10 5 (-10) ρ₁ ρ₀ (1 / 2) (1 / 2) Φ) ∧
      (∀ s, ‖ψ s‖ = 1) ∧
      Orthonormal ℂ φ ∧
      (∀ s, ∑ k, ‖a s k‖ ^ 2 = 1) ∧
      (∀ k : Fin 5, k ≠ 0 → k ≠ 1 → a () k = 0) ∧
      ‖Φ‖ = 1 ∧
      ρ₁ ≠ ρ₀ ∧
      IsValidPrior (1 / 2) (1 / 2) ∧
      0 < (1 / 2 : ℝ) * (⟪Φ, ρ₁ Φ⟫_ℂ).re ∧
      0 < linearOptimalThreshold (-5) 10 5 (-10) ρ₁ ρ₀ (1 / 2) (1 / 2) Φ ∧
      IsStarProjection P ∧
      IsOptimalReceiverMeasurement (prospectWeight 1) (-5) 10 5 (-10) ρ₁ ρ₀ P
        (1 / 2) (1 / 2) Φ ∧
      (∀ P' : (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 5)) →ₗ[ℂ]
        (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 5)),
        P'.IsPositive → (1 - P').IsPositive →
        humanWeightedRisk (prospectWeight 1) 20 5 10 25 ρ₁ ρ₀ P' (1 / 2) (1 / 2) Φ ≤
          humanWeightedRisk (prospectWeight 1) 20 5 10 25 ρ₁ ρ₀ P (1 / 2) (1 / 2) Φ) ∧
      decisionProb P (ψ () ⊗ₜ[ℂ] φ 0) = 26 / 100 ∧
      decisionProb P (ψ () ⊗ₜ[ℂ] φ 1) = 39 / 100 ∧
      utilityFactor P (fun k ↦ a () k • (ψ () ⊗ₜ[ℂ] φ k)) ∈ Set.Icc (26 / 100 : ℝ) (39 / 100) ∧
      (1 : ℝ) / 1000 < attractionFactor P Φ (fun k ↦ a () k • (ψ () ⊗ₜ[ℂ] φ k)) ∧
      decisionProb P Φ ∉ Set.Icc (26 / 100 : ℝ) (39 / 100) := by
  let ψ : Unit → EuclideanSpace ℂ (Fin 2) := fun _ ↦ stdBasis2 0
  let φ : Fin 5 → EuclideanSpace ℂ (Fin 5) := fun i ↦ EuclideanSpace.single i (1 : ℂ)
  let shalf : ℝ := Real.sqrt (1 / 2)
  let a : Unit → Fin 5 → ℂ := fun _ k ↦ if k = 0 ∨ k = 1 then (shalf : ℂ) else 0
  let b₀ : ℝ := Real.sqrt (26 / 100)
  let b₁ : ℝ := Real.sqrt (39 / 100)
  let b₂ : ℝ := Real.sqrt (35 / 100)
  let c : ℝ := Real.sqrt (65 / 100)
  let E := EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 5)
  let t00 : E := stdBasis2 0 ⊗ₜ[ℂ] φ 0
  let t01 : E := stdBasis2 0 ⊗ₜ[ℂ] φ 1
  let t10 : E := stdBasis2 1 ⊗ₜ[ℂ] φ 0
  let u : E := (b₀ : ℂ) • t00 + (b₁ : ℂ) • t01 + (b₂ : ℂ) • t10
  let w : E := ((b₁ / c : ℝ) : ℂ) • t00 - ((b₀ / c : ℝ) : ℂ) • t01
  let ρ₁ : E →ₗ[ℂ] E := (InnerProductSpace.rankOne ℂ u u : E →ₗ[ℂ] E)
  let ρ₀ : E →ₗ[ℂ] E := (InnerProductSpace.rankOne ℂ w w : E →ₗ[ℂ] E)
  have hshalf_sq : shalf ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hb₀_sq : b₀ ^ 2 = 26 / 100 := Real.sq_sqrt (by norm_num)
  have hb₁_sq : b₁ ^ 2 = 39 / 100 := Real.sq_sqrt (by norm_num)
  have hb₂_sq : b₂ ^ 2 = 35 / 100 := Real.sq_sqrt (by norm_num)
  have hc_sq : c ^ 2 = 65 / 100 := Real.sq_sqrt (by norm_num)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by norm_num)
  have he2_inner : ∀ i j : Fin 2, ⟪stdBasis2 i, stdBasis2 j⟫_ℂ = if i = j then 1 else 0 :=
    fun i j ↦ by simp [stdBasis2, EuclideanSpace.inner_single_left, PiLp.single_apply]
  have hφ_inner : ∀ i j : Fin 5, ⟪φ i, φ j⟫_ℂ = if i = j then 1 else 0 := fun i j ↦ by
    simp [φ, EuclideanSpace.inner_single_left, PiLp.single_apply]
  have hψ_orth : Orthonormal ℂ stdBasis2 := orthonormal_iff_ite.mpr he2_inner
  have hφ_orth : Orthonormal ℂ φ := orthonormal_iff_ite.mpr hφ_inner
  have hψ_norm : ∀ s, ‖ψ s‖ = 1 := fun _ ↦ hψ_orth.1 0
  have ha_norm : ∀ s, ∑ k, ‖a s k‖ ^ 2 = 1 := fun _ ↦ by
    have hshalf_nn : 0 ≤ shalf := Real.sqrt_nonneg _
    rw [Fin.sum_univ_five]
    simp only [a, Fin.isValue, true_or, or_true, reduceIte, Complex.norm_real,
      Real.norm_of_nonneg hshalf_nn, show ¬((2 : Fin 5) = 0 ∨ (2 : Fin 5) = 1) by decide,
      show ¬((3 : Fin 5) = 0 ∨ (3 : Fin 5) = 1) by decide,
      show ¬((4 : Fin 5) = 0 ∨ (4 : Fin 5) = 1) by decide, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    linear_combination hshalf_sq + hshalf_sq
  have hΦ_norm : ‖prospectState ψ φ a ()‖ = 1 :=
    norm_prospectState_eq_one () (hψ_norm ()) hφ_orth (ha_norm ())
  have ht_inner : ∀ (i₁ i₂ : Fin 2) (j₁ j₂ : Fin 5),
      ⟪stdBasis2 i₁ ⊗ₜ[ℂ] φ j₁, stdBasis2 i₂ ⊗ₜ[ℂ] φ j₂⟫_ℂ =
        if i₁ = i₂ ∧ j₁ = j₂ then 1 else 0 := fun i₁ i₂ j₁ j₂ ↦ by
    rw [TensorProduct.inner_tmul, he2_inner, hφ_inner]
    split_ifs <;> simp_all
  have hu_t00 : ⟪t00, u⟫_ℂ = (b₀ : ℂ) := by
    simp only [u, t00, t01, t10, inner_add_right, inner_smul_right]
    rw [ht_inner 0 0 0 0, ht_inner 0 0 0 1, ht_inner 0 1 0 0]
    simp
  have hu_t01 : ⟪t01, u⟫_ℂ = (b₁ : ℂ) := by
    simp only [u, t00, t01, t10, inner_add_right, inner_smul_right]
    rw [ht_inner 0 0 1 0, ht_inner 0 0 1 1, ht_inner 0 1 1 0]
    simp
  have hu_t10 : ⟪t10, u⟫_ℂ = (b₂ : ℂ) := by
    simp only [u, t00, t01, t10, inner_add_right, inner_smul_right]
    rw [ht_inner 1 0 0 0, ht_inner 1 0 0 1, ht_inner 1 1 0 0]
    simp
  have hu_inner : ⟪u, u⟫_ℂ = 1 := by
    have hlhs : ⟪u, u⟫_ℂ =
        (b₀ : ℂ) * ⟪t00, u⟫_ℂ + (b₁ : ℂ) * ⟪t01, u⟫_ℂ + (b₂ : ℂ) * ⟪t10, u⟫_ℂ := by
      simp only [u, inner_add_left, inner_smul_left, Complex.conj_ofReal]
    rw [hlhs, hu_t00, hu_t01, hu_t10]
    exact_mod_cast (by linear_combination hb₀_sq + hb₁_sq + hb₂_sq :
      b₀ * b₀ + b₁ * b₁ + b₂ * b₂ = 1)
  have hu_norm : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      rw [← Complex.ofReal_inj]
      push_cast
      change (RCLike.ofReal ‖u‖) ^ 2 = 1
      rw [← inner_self_eq_norm_sq_to_K, hu_inner]
    nlinarith [norm_nonneg u]
  have hw_t00 : ⟪t00, w⟫_ℂ = ((b₁ / c : ℝ) : ℂ) := by
    simp only [w, t00, t01, inner_sub_right, inner_smul_right]
    rw [ht_inner 0 0 0 0, ht_inner 0 0 0 1]
    simp
  have hw_t01 : ⟪t01, w⟫_ℂ = ((-(b₀ / c) : ℝ) : ℂ) := by
    simp only [w, t00, t01, inner_sub_right, inner_smul_right]
    rw [ht_inner 0 0 1 0, ht_inner 0 0 1 1]
    simp
  have hw_t10 : ⟪t10, w⟫_ℂ = 0 := by
    simp only [w, t00, t01, t10, inner_sub_right, inner_smul_right]
    rw [ht_inner 1 0 0 0, ht_inner 1 0 0 1]
    simp
  have hw_inner : ⟪w, w⟫_ℂ = 1 := by
    have hlhs : ⟪w, w⟫_ℂ =
        ((b₁ / c : ℝ) : ℂ) * ⟪t00, w⟫_ℂ - ((b₀ / c : ℝ) : ℂ) * ⟪t01, w⟫_ℂ := by
      simp only [w, inner_sub_left, inner_smul_left, Complex.conj_ofReal]
    rw [hlhs, hw_t00, hw_t01]
    have hreal : (b₁ / c) * (b₁ / c) - (b₀ / c) * (-(b₀ / c)) = 1 := by
      have hc_ne : c ≠ 0 := hc_pos.ne'
      field_simp [hc_ne]
      linear_combination hb₀_sq + hb₁_sq - hc_sq
    exact_mod_cast hreal
  have hw_norm : ‖w‖ = 1 := by
    have hsq : ‖w‖ ^ 2 = 1 := by
      rw [← Complex.ofReal_inj]
      push_cast
      change (RCLike.ofReal ‖w‖) ^ 2 = 1
      rw [← inner_self_eq_norm_sq_to_K, hw_inner]
    nlinarith [norm_nonneg w]
  have huw_inner : ⟪u, w⟫_ℂ = 0 := by
    have hlhs : ⟪u, w⟫_ℂ =
        (b₀ : ℂ) * ⟪t00, w⟫_ℂ + (b₁ : ℂ) * ⟪t01, w⟫_ℂ + (b₂ : ℂ) * ⟪t10, w⟫_ℂ := by
      simp only [u, inner_add_left, inner_smul_left, Complex.conj_ofReal]
    rw [hlhs, hw_t00, hw_t01, hw_t10]
    push_cast
    ring
  have hwu_inner : ⟪w, u⟫_ℂ = 0 := by
    rw [← inner_conj_symm, huw_inner, map_zero]
  have hρ₁ : QuantumInformation.IsDensityOperator ρ₁ :=
    QuantumInformation.isDensityOperator_rankOne hu_norm
  have hρ₀ : QuantumInformation.IsDensityOperator ρ₀ :=
    QuantumInformation.isDensityOperator_rankOne hw_norm
  have hρ_ne : ρ₁ ≠ ρ₀ := fun h ↦ by
    have h0 := congr_arg (fun T : E →ₗ[ℂ] E ↦ ⟪u, T u⟫_ℂ) h
    simp only [ρ₁, ρ₀, ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply,
      hu_inner, hwu_inner, one_smul, zero_smul, inner_zero_right] at h0
    exact one_ne_zero h0
  have hΦ_eq : prospectState ψ φ a () = (shalf : ℂ) • t00 + (shalf : ℂ) • t01 := by
    rw [prospectState_def, Fin.sum_univ_five]
    simp only [a, ψ, t00, t01, Fin.isValue, true_or, or_true, reduceIte,
      show ¬((2 : Fin 5) = 0 ∨ (2 : Fin 5) = 1) by decide,
      show ¬((3 : Fin 5) = 0 ∨ (3 : Fin 5) = 1) by decide,
      show ¬((4 : Fin 5) = 0 ∨ (4 : Fin 5) = 1) by decide, zero_smul, add_zero]
  have hu_Φ : ⟪u, prospectState ψ φ a ()⟫_ℂ = ((shalf * (b₀ + b₁) : ℝ) : ℂ) := by
    have h0 : ⟪u, t00⟫_ℂ = (b₀ : ℂ) := by
      rw [← inner_conj_symm, hu_t00, Complex.conj_ofReal]
    have h1 : ⟪u, t01⟫_ℂ = (b₁ : ℂ) := by
      rw [← inner_conj_symm, hu_t01, Complex.conj_ofReal]
    rw [hΦ_eq, inner_add_right, inner_smul_right, inner_smul_right, h0, h1]
    push_cast
    ring
  have hw_Φ : ⟪w, prospectState ψ φ a ()⟫_ℂ = ((shalf * (b₁ - b₀) / c : ℝ) : ℂ) := by
    have h0 : ⟪w, t00⟫_ℂ = ((b₁ / c : ℝ) : ℂ) := by
      rw [← inner_conj_symm, hw_t00, Complex.conj_ofReal]
    have h1 : ⟪w, t01⟫_ℂ = ((-(b₀ / c) : ℝ) : ℂ) := by
      rw [← inner_conj_symm, hw_t01, Complex.conj_ofReal]
    rw [hΦ_eq, inner_add_right, inner_smul_right, inner_smul_right, h0, h1]
    push_cast
    ring
  have hinner₁_val : (⟪prospectState ψ φ a (), ρ₁ (prospectState ψ φ a ())⟫_ℂ).re =
      (shalf * (b₀ + b₁)) ^ 2 := by
    have hΦu : ⟪prospectState ψ φ a (), u⟫_ℂ = ((shalf * (b₀ + b₁) : ℝ) : ℂ) := by
      rw [← inner_conj_symm, hu_Φ, Complex.conj_ofReal]
    change (⟪prospectState ψ φ a (), ⟪u, prospectState ψ φ a ()⟫_ℂ • u⟫_ℂ).re =
      (shalf * (b₀ + b₁)) ^ 2
    rw [inner_smul_right, hu_Φ, hΦu, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  have hinner₀_val : (⟪prospectState ψ φ a (), ρ₀ (prospectState ψ φ a ())⟫_ℂ).re =
      (shalf * (b₁ - b₀) / c) ^ 2 := by
    have hΦw : ⟪prospectState ψ φ a (), w⟫_ℂ = ((shalf * (b₁ - b₀) / c : ℝ) : ℂ) := by
      rw [← inner_conj_symm, hw_Φ, Complex.conj_ofReal]
    change (⟪prospectState ψ φ a (), ⟪w, prospectState ψ φ a ()⟫_ℂ • w⟫_ℂ).re =
      (shalf * (b₁ - b₀) / c) ^ 2
    rw [inner_smul_right, hw_Φ, hΦw, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  have hshalf_pos : 0 < shalf := Real.sqrt_pos.mpr (by norm_num)
  have hb₀_pos : 0 < b₀ := Real.sqrt_pos.mpr (by norm_num)
  have hb₁_pos : 0 < b₁ := Real.sqrt_pos.mpr (by norm_num)
  have hb₀_lt_b₁ : b₀ < b₁ := by
    have hb₀_nn : 0 ≤ b₀ := hb₀_pos.le
    nlinarith
  have hpos₁ : 0 < (1 / 2 : ℝ) *
      (⟪prospectState ψ φ a (), ρ₁ (prospectState ψ φ a ())⟫_ℂ).re := by
    rw [hinner₁_val]
    positivity
  have hpos₀ : 0 < (1 / 2 : ℝ) *
      (⟪prospectState ψ φ a (), ρ₀ (prospectState ψ φ a ())⟫_ℂ).re := by
    rw [hinner₀_val]
    have hdiff : 0 < shalf * (b₁ - b₀) / c :=
      div_pos (mul_pos hshalf_pos (sub_pos.mpr hb₀_lt_b₁)) hc_pos
    positivity
  let τ : ℝ :=
    ((1 / 2 : ℝ) * (⟪prospectState ψ φ a (), ρ₀ (prospectState ψ φ a ())⟫_ℂ).re * (10 - (-5))) /
      ((1 / 2 : ℝ) * (⟪prospectState ψ φ a (), ρ₁ (prospectState ψ φ a ())⟫_ℂ).re * (5 - (-10)))
  have hτ_pos : 0 < τ := by
    dsimp [τ]
    exact div_pos (mul_pos hpos₀ (by norm_num)) (mul_pos hpos₁ (by norm_num))
  have hprior : IsValidPrior (1 / 2) (1 / 2) := ⟨by norm_num, by norm_num, by norm_num⟩
  have hprod : (31 : ℝ) / 100 < b₀ * b₁ := by
    have hb_prod_sq : (b₀ * b₁) ^ 2 = (26 / 100) * (39 / 100) := by
      calc
        (b₀ * b₁) ^ 2 = b₀ ^ 2 * b₁ ^ 2 := by ring
        _ = (26 / 100) * (39 / 100) := by rw [hb₀_sq, hb₁_sq]
    have hb_nonneg : 0 ≤ b₀ * b₁ := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith
  have hρ₁_apply : ∀ v : E, ρ₁ v = ⟪u, v⟫_ℂ • u := fun _ ↦ rfl
  let P : E →ₗ[ℂ] E := qlrtProjector hρ₁.isPositive.isSymmetric hρ₀.isPositive.isSymmetric τ
  have hP_eq : P = ρ₁ :=
    qlrtProjector_rankOne_eq hu_inner hw_inner huw_inner hτ_pos.le
      hρ₁.isPositive.isSymmetric hρ₀.isPositive.isSymmetric
  have hp0_val : decisionProb P (ψ () ⊗ₜ[ℂ] φ 0) = 26 / 100 := by
    have h0 : ⟪u, t00⟫_ℂ = (b₀ : ℂ) := by
      rw [← inner_conj_symm, hu_t00, Complex.conj_ofReal]
    rw [hP_eq, decisionProb_def, show ψ () ⊗ₜ[ℂ] φ 0 = t00 from rfl, hρ₁_apply t00,
      inner_smul_right, h0, hu_t00, ← Complex.ofReal_mul, Complex.ofReal_re, ← sq, hb₀_sq]
  have hp1_val : decisionProb P (ψ () ⊗ₜ[ℂ] φ 1) = 39 / 100 := by
    have h1 : ⟪u, t01⟫_ℂ = (b₁ : ℂ) := by
      rw [← inner_conj_symm, hu_t01, Complex.conj_ofReal]
    rw [hP_eq, decisionProb_def, show ψ () ⊗ₜ[ℂ] φ 1 = t01 from rfl, hρ₁_apply t01,
      inner_smul_right, h1, hu_t01, ← Complex.ofReal_mul, Complex.ofReal_re, ← sq, hb₁_sq]
  have hutil_val : utilityFactor P (fun k ↦ a () k • (ψ () ⊗ₜ[ℂ] φ k)) = 65 / 200 := by
    have hshalf_nn : 0 ≤ shalf := Real.sqrt_nonneg _
    rw [utilityFactor_prospectState, Fin.sum_univ_five]
    simp only [a, Fin.isValue, true_or, or_true, reduceIte, Complex.norm_real,
      Real.norm_of_nonneg hshalf_nn, show ¬((2 : Fin 5) = 0 ∨ (2 : Fin 5) = 1) by decide,
      show ¬((3 : Fin 5) = 0 ∨ (3 : Fin 5) = 1) by decide,
      show ¬((4 : Fin 5) = 0 ∨ (4 : Fin 5) = 1) by decide, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero]
    rw [hshalf_sq, hp0_val, hp1_val]
    norm_num
  have hdec_val : decisionProb P (prospectState ψ φ a ()) = 65 / 200 + b₀ * b₁ := by
    rw [hP_eq, decisionProb_def, hinner₁_val]
    calc
      (shalf * (b₀ + b₁)) ^ 2 = shalf ^ 2 * (b₀ ^ 2 + b₁ ^ 2 + 2 * (b₀ * b₁)) := by ring
      _ = (1 / 2) * (26 / 100 + 39 / 100 + 2 * (b₀ * b₁)) := by
        rw [hshalf_sq, hb₀_sq, hb₁_sq]
      _ = 65 / 200 + b₀ * b₁ := by ring
  have hopt :
      IsOptimalReceiverMeasurement (prospectWeight 1) (-5) 10 5 (-10) ρ₁ ρ₀ P
        (1 / 2) (1 / 2) (prospectState ψ φ a ()) :=
    isOptimalReceiverMeasurement_qlrtProjector_prospectWeight_one hρ₁ hρ₀
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hprior hpos₁
  have hden_ne :
      (1 / 2 : ℝ) * (⟪prospectState ψ φ a (), ρ₀ (prospectState ψ φ a ())⟫_ℂ).re +
        (1 / 2 : ℝ) * (⟪prospectState ψ φ a (), ρ₁ (prospectState ψ φ a ())⟫_ℂ).re ≠ 0 := by
    linarith [hpos₀, hpos₁]
  have hrew :
      ∀ P' : E →ₗ[ℂ] E, P'.IsPositive → (1 - P').IsPositive →
        humanWeightedRisk (prospectWeight 1) 20 5 10 25 ρ₁ ρ₀ P' (1 / 2) (1 / 2)
            (prospectState ψ φ a ()) ≤
          humanWeightedRisk (prospectWeight 1) 20 5 10 25 ρ₁ ρ₀ P (1 / 2) (1 / 2)
            (prospectState ψ φ a ()) := by
    intro P' hP'₀ hP'₁
    have hle := hopt.2.2.2 P' hP'₀ hP'₁
    rw [humanWeightedRisk_shifted_loss_eq ρ₁ ρ₀ P (1 / 2) (1 / 2) _ hden_ne,
      humanWeightedRisk_shifted_loss_eq ρ₁ ρ₀ P' (1 / 2) (1 / 2) _ hden_ne] at hle
    linarith
  have ha_supp : ∀ k : Fin 5, k ≠ 0 → k ≠ 1 → a () k = 0 := fun k hk0 hk1 ↦ by
    simp [a, hk0, hk1]
  have hutil_mem :
      utilityFactor P (fun k ↦ a () k • (ψ () ⊗ₜ[ℂ] φ k)) ∈ Set.Icc (26 / 100 : ℝ) (39 / 100) := by
    rw [hutil_val]
    norm_num
  refine ⟨ψ, φ, a, ρ₁, ρ₀, hρ₁, hρ₀, prospectState ψ φ a (), P, rfl, rfl, hψ_norm, hφ_orth,
    ha_norm, ha_supp, hΦ_norm, hρ_ne, hprior, hpos₁, hτ_pos, ?_, hopt, hrew, hp0_val, hp1_val,
    hutil_mem, ?_, ?_⟩
  · exact isStarProjection_qlrtProjector hρ₁.isPositive.isSymmetric hρ₀.isPositive.isSymmetric _
  · rw [attractionFactor_def, hdec_val, hutil_val]; linarith only [hprod]
  · intro hmem
    have hle : decisionProb P (prospectState ψ φ a ()) ≤ 39 / 100 := hmem.2
    linarith only [hle, hdec_val, hprod]

end PrisonersDilemma

section QutritCounterexample

private lemma norm_e3 (i : Fin 3) : ‖e3 i‖ = 1 := by
  have h : ‖e3 i‖ ^ 2 = 1 := by
    rw [← Complex.ofReal_inj]
    push_cast
    change (RCLike.ofReal ‖e3 i‖) ^ 2 = 1
    rw [← inner_self_eq_norm_sq_to_K, inner_e3_self]
  nlinarith [norm_nonneg (e3 i)]

private lemma qutrit3_eq_sum (x : Qutrit3) :
    x = x 0 • e3 0 + x 1 • e3 1 + x 2 • e3 2 := by
  ext j
  fin_cases j <;> simp [e3, stdBasis3]

private lemma eq_of_apply_e3 {S T : Qutrit3 →ₗ[ℂ] Qutrit3}
    (h0 : S (e3 0) = T (e3 0)) (h1 : S (e3 1) = T (e3 1)) (h2 : S (e3 2) = T (e3 2)) :
    S = T := by
  refine LinearMap.ext fun x ↦ ?_
  rw [qutrit3_eq_sum x]
  simp only [map_add, map_smul, h0, h1, h2]

private lemma isPositive_smul_rankOne3 {c : ℝ} (hc : 0 ≤ c) (v : Qutrit3) :
    ((c : ℂ) • rankOne3 v).IsPositive := by
  have hr := isPositive_rankOne3 v
  refine (LinearMap.isPositive_iff _).mpr ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · simp only [LinearMap.smul_apply, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      hr.isSymmetric x y]
  · simp only [LinearMap.smul_apply, inner_smul_left, Complex.conj_ofReal]
    exact mul_nonneg (Complex.nonneg_iff.mpr ⟨hc, rfl⟩) (hr.inner_nonneg_left x)

private lemma isPositive_add3 {A B : Qutrit3 →ₗ[ℂ] Qutrit3}
    (hA : A.IsPositive) (hB : B.IsPositive) : (A + B).IsPositive := by
  refine (LinearMap.isPositive_iff _).mpr ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · simp only [LinearMap.add_apply, inner_add_left, inner_add_right,
      hA.isSymmetric x y, hB.isSymmetric x y]
  · simp only [LinearMap.add_apply, inner_add_left]
    exact add_nonneg (hA.inner_nonneg_left x) (hB.inner_nonneg_left x)

private noncomputable def diagOp3 (a₀ a₁ a₂ : ℝ) : Qutrit3 →ₗ[ℂ] Qutrit3 :=
  (a₀ : ℂ) • rankOne3 (e3 0) + (a₁ : ℂ) • rankOne3 (e3 1) + (a₂ : ℂ) • rankOne3 (e3 2)

private lemma diagOp3_apply_e3 (a₀ a₁ a₂ : ℝ) (i : Fin 3) :
    diagOp3 a₀ a₁ a₂ (e3 i) =
      ((if i = 0 then a₀ else if i = 1 then a₁ else a₂ : ℝ) : ℂ) • e3 i := by
  fin_cases i <;>
    simp [diagOp3, rankOne3_apply, inner_e3, norm_e3,
      show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]

private lemma isDensityOperator_diagOp3 {a₀ a₁ a₂ : ℝ} (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁)
    (ha₂ : 0 ≤ a₂) (hsum : a₀ + a₁ + a₂ = 1) :
    QuantumInformation.IsDensityOperator (diagOp3 a₀ a₁ a₂) := by
  rw [QuantumInformation.isDensityOperator_iff]
  refine ⟨isPositive_add3 (isPositive_add3 (isPositive_smul_rankOne3 ha₀ (e3 0))
    (isPositive_smul_rankOne3 ha₁ (e3 1))) (isPositive_smul_rankOne3 ha₂ (e3 2)), ?_⟩
  simp only [diagOp3, map_add, map_smul, rankOne3,
    QuantumInformation.trace_rankOne_self_eq_norm_sq, norm_e3, Complex.ofReal_one, one_pow,
    smul_eq_mul, mul_one]
  exact_mod_cast hsum

private lemma ker_diagOp3_eq_bot {a₀ a₁ a₂ : ℝ} (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) :
    LinearMap.ker (diagOp3 a₀ a₁ a₂) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro x hx
  have hcoord : ∀ i : Fin 3, x i = 0 := by
    intro i
    have hip : ⟪e3 i, diagOp3 a₀ a₁ a₂ x⟫_ℂ = 0 := by rw [hx, inner_zero_right]
    simp only [diagOp3, LinearMap.add_apply, LinearMap.smul_apply, rankOne3_apply,
      inner_add_right, inner_smul_right] at hip
    rw [inner_e3 i 0, inner_e3 i 1, inner_e3 i 2, inner_e3_left, inner_e3_left,
      inner_e3_left] at hip
    fin_cases i <;> simp at hip
    · exact hip.resolve_left ha₀
    · exact hip.resolve_left ha₁
    · exact hip.resolve_left ha₂
  ext j
  exact hcoord j

private lemma likelihoodDiff_diagOp3 (a₀ a₁ a₂ b₀ b₁ b₂ τ : ℝ) :
    likelihoodDiff (diagOp3 a₀ a₁ a₂) (diagOp3 b₀ b₁ b₂) τ =
      diagOp3 (a₀ - τ * b₀) (a₁ - τ * b₁) (a₂ - τ * b₂) := by
  refine eq_of_apply_e3 ?_ ?_ ?_ <;>
    · rw [likelihoodDiff_def, LinearMap.sub_apply, LinearMap.smul_apply]
      simp only [diagOp3_apply_e3, Fin.isValue, ite_true, show (1 : Fin 3) ≠ 0 by decide,
        show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ite_false,
        smul_smul, ← sub_smul]
      congr 1
      push_cast
      ring

private lemma trace_diagOp3 (a₀ a₁ a₂ : ℝ) :
    LinearMap.trace ℂ Qutrit3 (diagOp3 a₀ a₁ a₂) = ((a₀ + a₁ + a₂ : ℝ) : ℂ) := by
  simp only [diagOp3, map_add, map_smul, rankOne3,
    QuantumInformation.trace_rankOne_self_eq_norm_sq, norm_e3, Complex.ofReal_one, one_pow,
    smul_eq_mul, mul_one, Complex.ofReal_add]

private lemma diagOp3_mul_diagOp3 (c₀ c₁ c₂ b₀ b₁ b₂ : ℝ) :
    diagOp3 c₀ c₁ c₂ * diagOp3 b₀ b₁ b₂ = diagOp3 (c₀ * b₀) (c₁ * b₁) (c₂ * b₂) := by
  refine eq_of_apply_e3 ?_ ?_ ?_ <;>
    · simp only [mul_apply_eq_comp, diagOp3_apply_e3, Fin.isValue, ite_true,
        show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
        show (2 : Fin 3) ≠ 1 by decide, ite_false, map_smul, smul_smul]
      congr 1
      push_cast
      ring

private lemma falseAlarmRate_diagOp3 (b₀ b₁ b₂ c₀ c₁ c₂ : ℝ) :
    falseAlarmRate (diagOp3 b₀ b₁ b₂) (diagOp3 c₀ c₁ c₂) =
      c₀ * b₀ + c₁ * b₁ + c₂ * b₂ := by
  rw [falseAlarmRate_def, diagOp3_mul_diagOp3, trace_diagOp3, Complex.ofReal_re]

private lemma detectionRate_diagOp3 (a₀ a₁ a₂ c₀ c₁ c₂ : ℝ) :
    detectionRate (diagOp3 a₀ a₁ a₂) (diagOp3 c₀ c₁ c₂) =
      c₀ * a₀ + c₁ * a₁ + c₂ * a₂ := by
  rw [detectionRate_def, ← falseAlarmRate_def]
  exact falseAlarmRate_diagOp3 a₀ a₁ a₂ c₀ c₁ c₂

private lemma qlrtProjector_eq_diag3 {ρ₁ ρ₀ : Qutrit3 →ₗ[ℂ] Qutrit3}
    (hρ₁ : ρ₁.IsSymmetric) (hρ₀ : ρ₀.IsSymmetric) {τ d₀ d₁ d₂ : ℝ}
    (hD_eq : likelihoodDiff ρ₁ ρ₀ τ = diagOp3 d₀ d₁ d₂) :
    qlrtProjector hρ₁ hρ₀ τ =
      diagOp3 (if 0 < d₀ then 1 else 0) (if 0 < d₁ then 1 else 0)
        (if 0 < d₂ then 1 else 0) := by
  set hD := isSymmetric_likelihoodDiff hρ₁ hρ₀ τ
  set b := hD.eigenvectorBasis rfl
  set η := hD.eigenvalues rfl
  let d : Fin 3 → ℝ := ![d₀, d₁, d₂]
  have hT_e3 : ∀ j : Fin 3, likelihoodDiff ρ₁ ρ₀ τ (e3 j) = (d j : ℂ) • e3 j := by
    intro j
    rw [hD_eq, diagOp3_apply_e3]
    fin_cases j <;> simp [d]
  have h_eigen_eq : ∀ (i : Fin (Module.finrank ℂ Qutrit3)) (j : Fin 3),
      ⟪b i, e3 j⟫_ℂ ≠ 0 → η i = d j := by
    intro i j hij
    have hlhs : ⟪likelihoodDiff ρ₁ ρ₀ τ (b i), e3 j⟫_ℂ = (η i : ℂ) * ⟪b i, e3 j⟫_ℂ := by
      dsimp only [b, η]
      rw [hD.apply_eigenvectorBasis rfl i, inner_smul_left]
      simp
    have hrhs : ⟪likelihoodDiff ρ₁ ρ₀ τ (b i), e3 j⟫_ℂ = (d j : ℂ) * ⟪b i, e3 j⟫_ℂ := by
      rw [hD (b i) (e3 j), hT_e3 j, inner_smul_right]
    have hdiff0 : ((η i : ℂ) - (d j : ℂ)) * ⟪b i, e3 j⟫_ℂ = 0 := by
      rw [sub_mul, ← hlhs, ← hrhs, sub_self]
    have hceq : (η i : ℂ) = (d j : ℂ) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hdiff0).resolve_right hij)
    exact Complex.ofReal_injective hceq
  have h_pos : ∀ j : Fin 3, 0 < d j → qlrtProjector hρ₁ hρ₀ τ (e3 j) = e3 j := by
    intro j hdj
    rw [qlrtProjector_def, ContinuousLinearMap.coe_coe, Submodule.starProjection_eq_self_iff,
      qlrtSubspace_def, hD.mem_positiveSpectralSubspace_iff rfl]
    intro i hi
    have hrep : b.repr (e3 j) i ≠ 0 := Finsupp.mem_support_iff.mp hi
    have hij : ⟪b i, e3 j⟫_ℂ ≠ 0 := by rwa [← b.repr_apply_apply]
    change 0 < η i
    rw [h_eigen_eq i j hij]
    exact hdj
  have h_nonpos : ∀ j : Fin 3, d j ≤ 0 → qlrtProjector hρ₁ hρ₀ τ (e3 j) = 0 := by
    intro j hdj
    rw [qlrtProjector_def, ContinuousLinearMap.coe_coe, Submodule.starProjection_apply_eq_zero_iff,
      Submodule.mem_orthogonal']
    intro u hu
    rw [qlrtSubspace_def, hD.mem_positiveSpectralSubspace_iff rfl] at hu
    rw [← b.sum_repr u, inner_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [inner_smul_right]
    by_cases hri : b.repr u i = 0
    · simp [hri]
    · have hmem : i ∈ (b.toBasis.repr u).support := Finsupp.mem_support_iff.mpr hri
      have hηpos : 0 < η i := hu i hmem
      have hij : ⟪b i, e3 j⟫_ℂ = 0 := by
        by_contra hne
        have heq := h_eigen_eq i j hne
        linarith
      have hij' : ⟪e3 j, b i⟫_ℂ = 0 := by rw [← inner_conj_symm, hij, map_zero]
      simp [hij']
  refine eq_of_apply_e3 ?_ ?_ ?_
  · rw [diagOp3_apply_e3]
    simp only [Fin.isValue, ite_true]
    by_cases h0 : 0 < d₀
    · simp [h0, h_pos 0 (by simpa [d] using h0)]
    · simp [h0, h_nonpos 0 (by simpa [d] using le_of_not_gt h0)]
  · rw [diagOp3_apply_e3]
    simp only [Fin.isValue, show (1 : Fin 3) ≠ 0 by decide, ite_false, ite_true]
    by_cases h1 : 0 < d₁
    · simp [h1, h_pos 1 (by simpa [d] using h1)]
    · simp [h1, h_nonpos 1 (by simpa [d] using le_of_not_gt h1)]
  · rw [diagOp3_apply_e3]
    simp only [Fin.isValue, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide, ite_false]
    by_cases h2 : 0 < d₂
    · simp [h2, h_pos 2 (by simpa [d] using h2)]
    · simp [h2, h_nonpos 2 (by simpa [d] using le_of_not_gt h2)]

private noncomputable def ρ₁_ex : Qutrit3 →ₗ[ℂ] Qutrit3 :=
  diagOp3 (2 / 100) (97 / 100) (1 / 100)

private noncomputable def ρ₀_ex : Qutrit3 →ₗ[ℂ] Qutrit3 :=
  diagOp3 (1 / 100) (97 / 100) (2 / 100)

private lemma hρ₁_ex_dens : QuantumInformation.IsDensityOperator ρ₁_ex :=
  isDensityOperator_diagOp3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hρ₀_ex_dens : QuantumInformation.IsDensityOperator ρ₀_ex :=
  isDensityOperator_diagOp3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hρ_ex_ne : ρ₁_ex ≠ ρ₀_ex := by
  intro heq
  have hip : ⟪e3 0, ρ₁_ex (e3 0)⟫_ℂ = ⟪e3 0, ρ₀_ex (e3 0)⟫_ℂ := by rw [heq]
  simp only [ρ₁_ex, ρ₀_ex, diagOp3_apply_e3, Fin.isValue, ite_true, inner_smul_right,
    inner_e3_self, mul_one] at hip
  norm_num at hip

private lemma hρ₁_ex_ker : LinearMap.ker ρ₁_ex = ⊥ :=
  ker_diagOp3_eq_bot (by norm_num) (by norm_num) (by norm_num)

private lemma hρ₀_ex_ker : LinearMap.ker ρ₀_ex = ⊥ :=
  ker_diagOp3_eq_bot (by norm_num) (by norm_num) (by norm_num)

private lemma hΦ_ex_inner₀ : (⟪e3 1, ρ₀_ex (e3 1)⟫_ℂ).re = 97 / 100 := by
  simp only [ρ₀_ex, diagOp3_apply_e3, Fin.isValue, show (1 : Fin 3) ≠ 0 by decide,
    ite_false, ite_true, inner_smul_right, inner_e3_self, mul_one, Complex.ofReal_re]

private lemma hΦ_ex_inner₁ : (⟪e3 1, ρ₁_ex (e3 1)⟫_ℂ).re = 97 / 100 := by
  simp only [ρ₁_ex, diagOp3_apply_e3, Fin.isValue, show (1 : Fin 3) ≠ 0 by decide,
    ite_false, ite_true, inner_smul_right, inner_e3_self, mul_one, Complex.ofReal_re]

private lemma hΦ_ex_den :
    0 < (1 / 2 : ℝ) * (⟪e3 1, ρ₀_ex (e3 1)⟫_ℂ).re +
      (1 / 2 : ℝ) * (⟪e3 1, ρ₁_ex (e3 1)⟫_ℂ).re := by
  rw [hΦ_ex_inner₀, hΦ_ex_inner₁]
  norm_num

private lemma hpost₀_ex : posteriorNormal ρ₀_ex ρ₁_ex (1 / 2) (1 / 2) (e3 1) = 1 / 2 := by
  rw [posteriorNormal_def, hΦ_ex_inner₀, hΦ_ex_inner₁]
  norm_num

private lemma hpost₁_ex : posteriorAbnormal ρ₀_ex ρ₁_ex (1 / 2) (1 / 2) (e3 1) = 1 / 2 := by
  rw [posteriorAbnormal_def, hΦ_ex_inner₀, hΦ_ex_inner₁]
  norm_num

private lemma qlrt_ex_rates (τ : ℝ) :
    let P_star :=
      qlrtProjector hρ₁_ex_dens.isPositive.isSymmetric hρ₀_ex_dens.isPositive.isSymmetric τ
    (falseAlarmRate ρ₀_ex P_star = 1 ∧ detectionRate ρ₁_ex P_star = 1) ∨
    (falseAlarmRate ρ₀_ex P_star = 98 / 100 ∧ detectionRate ρ₁_ex P_star = 99 / 100) ∨
    (falseAlarmRate ρ₀_ex P_star = 1 / 100 ∧ detectionRate ρ₁_ex P_star = 2 / 100) ∨
    (falseAlarmRate ρ₀_ex P_star = 0 ∧ detectionRate ρ₁_ex P_star = 0) := by
  intro P_star
  have hD_eq : likelihoodDiff ρ₁_ex ρ₀_ex τ =
      diagOp3 (2 / 100 - τ * (1 / 100)) (97 / 100 - τ * (97 / 100))
        (1 / 100 - τ * (2 / 100)) :=
    likelihoodDiff_diagOp3 _ _ _ _ _ _ τ
  have hP_eq : P_star =
      diagOp3 (if 0 < 2 / 100 - τ * (1 / 100) then 1 else 0)
        (if 0 < 97 / 100 - τ * (97 / 100) then 1 else 0)
        (if 0 < 1 / 100 - τ * (2 / 100) then 1 else 0) :=
    qlrtProjector_eq_diag3 hρ₁_ex_dens.isPositive.isSymmetric hρ₀_ex_dens.isPositive.isSymmetric
      hD_eq
  by_cases h1 : τ < 1 / 2
  · left
    have hc₀ : 0 < 2 / 100 - τ * (1 / 100) := by linarith
    have hc₁ : 0 < 97 / 100 - τ * (97 / 100) := by linarith
    have hc₂ : 0 < 1 / 100 - τ * (2 / 100) := by linarith
    rw [hP_eq, ite_eq_left hc₀, ite_eq_left hc₁, ite_eq_left hc₂]
    exact ⟨by rw [ρ₀_ex, falseAlarmRate_diagOp3]; norm_num,
      by rw [ρ₁_ex, detectionRate_diagOp3]; norm_num⟩
  · push Not at h1
    by_cases h2 : τ < 1
    · right; left
      have hc₀ : 0 < 2 / 100 - τ * (1 / 100) := by linarith
      have hc₁ : 0 < 97 / 100 - τ * (97 / 100) := by linarith
      have hc₂ : ¬ (0 < 1 / 100 - τ * (2 / 100)) := by linarith
      rw [hP_eq, ite_eq_left hc₀, ite_eq_left hc₁, ite_eq_right hc₂]
      exact ⟨by rw [ρ₀_ex, falseAlarmRate_diagOp3]; norm_num,
        by rw [ρ₁_ex, detectionRate_diagOp3]; norm_num⟩
    · push Not at h2
      by_cases h3 : τ < 2
      · right; right; left
        have hc₀ : 0 < 2 / 100 - τ * (1 / 100) := by linarith
        have hc₁ : ¬ (0 < 97 / 100 - τ * (97 / 100)) := by linarith
        have hc₂ : ¬ (0 < 1 / 100 - τ * (2 / 100)) := by linarith
        rw [hP_eq, ite_eq_left hc₀, ite_eq_right hc₁, ite_eq_right hc₂]
        exact ⟨by rw [ρ₀_ex, falseAlarmRate_diagOp3]; norm_num,
          by rw [ρ₁_ex, detectionRate_diagOp3]; norm_num⟩
      · push Not at h3
        right; right; right
        have hc₀ : ¬ (0 < 2 / 100 - τ * (1 / 100)) := by linarith
        have hc₁ : ¬ (0 < 97 / 100 - τ * (97 / 100)) := by linarith
        have hc₂ : ¬ (0 < 1 / 100 - τ * (2 / 100)) := by linarith
        rw [hP_eq, ite_eq_right hc₀, ite_eq_right hc₁, ite_eq_right hc₂]
        exact ⟨by rw [ρ₀_ex, falseAlarmRate_diagOp3]; norm_num,
          by rw [ρ₁_ex, detectionRate_diagOp3]; norm_num⟩

private noncomputable def v_ex : Qutrit3 :=
  (Real.sqrt (1 / 2) : ℂ) • e3 1 + (Real.sqrt (1 / 2) : ℂ) • e3 2

private noncomputable def P'_ex : Qutrit3 →ₗ[ℂ] Qutrit3 := rankOne3 v_ex

private lemma inner_v_ex_linComb (c₁ c₂ : ℝ) :
    ⟪v_ex, (c₁ : ℂ) • e3 1 + (c₂ : ℂ) • e3 2⟫_ℂ =
      ((Real.sqrt (1 / 2) * (c₁ + c₂) : ℝ) : ℂ) := by
  simp only [v_ex, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, inner_e3_self,
    inner_e3_eq_zero (show (1 : Fin 3) ≠ 2 by decide),
    inner_e3_eq_zero (show (2 : Fin 3) ≠ 1 by decide),
    mul_one, mul_zero, add_zero, zero_add]
  push_cast
  ring

private lemma hv_ex_inner : ⟪v_ex, v_ex⟫_ℂ = 1 := by
  have hsq : Real.sqrt (1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hv : v_ex = (Real.sqrt (1 / 2) : ℂ) • e3 1 + (Real.sqrt (1 / 2) : ℂ) • e3 2 := rfl
  conv_rhs => rw [← Complex.ofReal_one]
  calc
    ⟪v_ex, v_ex⟫_ℂ = ⟪v_ex, (Real.sqrt (1 / 2) : ℂ) • e3 1 + (Real.sqrt (1 / 2) : ℂ) • e3 2⟫_ℂ :=
      by rw [← hv]
    _ = ((Real.sqrt (1 / 2) * (Real.sqrt (1 / 2) + Real.sqrt (1 / 2)) : ℝ) : ℂ) :=
      inner_v_ex_linComb _ _
    _ = ((1 : ℝ) : ℂ) := by
      congr 1
      linear_combination hsq + hsq

private lemma hP'_ex_proj : IsStarProjection P'_ex := by
  rw [LinearMap.isStarProjection_iff_isSymmetricProjection]
  refine ⟨?_, (isPositive_rankOne3 v_ex).isSymmetric⟩
  ext x
  simp only [P'_ex, mul_apply_eq_comp, rankOne3_apply, inner_smul_right, hv_ex_inner, mul_one]

private lemma hP'_ex_falseAlarm : falseAlarmRate ρ₀_ex P'_ex = 99 / 200 := by
  have hsq : Real.sqrt (1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  rw [falseAlarmRate_def, LinearMap.trace_mul_comm]
  dsimp [P'_ex, rankOne3]
  rw [QuantumInformation.trace_mul_rankOne_self]
  have happly : ρ₀_ex v_ex =
      ((Real.sqrt (1 / 2) * (97 / 100) : ℝ) : ℂ) • e3 1 +
        ((Real.sqrt (1 / 2) * (2 / 100) : ℝ) : ℂ) • e3 2 := by
    simp only [v_ex, map_add, map_smul, ρ₀_ex, diagOp3_apply_e3, Fin.isValue,
      show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide, ite_false, ite_true, smul_smul, Complex.ofReal_mul]
  rw [happly, inner_v_ex_linComb, Complex.ofReal_re]
  linear_combination (99 / 100) * hsq

private lemma hP'_ex_detection : detectionRate ρ₁_ex P'_ex = 98 / 200 := by
  have hsq : Real.sqrt (1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  rw [detectionRate_def, LinearMap.trace_mul_comm]
  dsimp [P'_ex, rankOne3]
  rw [QuantumInformation.trace_mul_rankOne_self]
  have happly : ρ₁_ex v_ex =
      ((Real.sqrt (1 / 2) * (97 / 100) : ℝ) : ℂ) • e3 1 +
        ((Real.sqrt (1 / 2) * (1 / 100) : ℝ) : ℂ) • e3 2 := by
    simp only [v_ex, map_add, map_smul, ρ₁_ex, diagOp3_apply_e3, Fin.isValue,
      show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide, ite_false, ite_true, smul_smul, Complex.ofReal_mul]
  rw [happly, inner_v_ex_linComb, Complex.ofReal_re]
  linear_combination (98 / 100) * hsq

private lemma hqlrt_ex_pessimistic_gt (τ : ℝ) :
    (-39 / 5 : ℝ) <
      humanWeightedRisk (prospectWeight (1 / 2)) (-10) 1 1 (-10) ρ₁_ex ρ₀_ex
        (qlrtProjector hρ₁_ex_dens.isPositive.isSymmetric hρ₀_ex_dens.isPositive.isSymmetric τ)
        (1 / 2) (1 / 2) (e3 1) := by
  have hsqrt_half : Real.sqrt (1 / 2) < 3 / 4 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsqrt_99 : Real.sqrt (99 / 200) < 3 / 4 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsqrt_98 : Real.sqrt (98 / 200) = 7 / 10 := by
    rw [show (98 / 200 : ℝ) = (7 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt_2 : Real.sqrt (2 / 200) = 1 / 10 := by
    rw [show (2 / 200 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt_1_pos : 0 ≤ Real.sqrt (1 / 200) := Real.sqrt_nonneg _
  rcases qlrt_ex_rates τ with ⟨hPF, hPD⟩ | ⟨hPF, hPD⟩ | ⟨hPF, hPD⟩ | ⟨hPF, hPD⟩
  · simp only [humanWeightedRisk_def, hpost₀_ex, hpost₁_ex, hPF, hPD, prospectWeight_def]
    have hs0 : ((1 / 2 : ℝ) * (1 - 1)) ^ (1 / 2 : ℝ) = 0 := by norm_num
    have hs1 : ((1 / 2 : ℝ) * 1) ^ (1 / 2 : ℝ) = Real.sqrt (1 / 2) := by
      rw [mul_one, ← Real.sqrt_eq_rpow]
    rw [hs0, hs1]
    linarith
  · simp only [humanWeightedRisk_def, hpost₀_ex, hpost₁_ex, hPF, hPD, prospectWeight_def]
    rw [show (1 / 2 : ℝ) * (98 / 100) = 98 / 200 by norm_num,
      show (1 / 2 : ℝ) * (99 / 100) = 99 / 200 by norm_num,
      show (1 / 2 : ℝ) * (1 - 98 / 100) = 2 / 200 by norm_num,
      show (1 / 2 : ℝ) * (1 - 99 / 100) = 1 / 200 by norm_num,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      hsqrt_98, hsqrt_2]
    linarith
  · simp only [humanWeightedRisk_def, hpost₀_ex, hpost₁_ex, hPF, hPD, prospectWeight_def]
    rw [show (1 / 2 : ℝ) * (1 / 100) = 1 / 200 by norm_num,
      show (1 / 2 : ℝ) * (2 / 100) = 2 / 200 by norm_num,
      show (1 / 2 : ℝ) * (1 - 1 / 100) = 99 / 200 by norm_num,
      show (1 / 2 : ℝ) * (1 - 2 / 100) = 98 / 200 by norm_num,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      hsqrt_98, hsqrt_2]
    linarith
  · simp only [humanWeightedRisk_def, hpost₀_ex, hpost₁_ex, hPF, hPD, prospectWeight_def]
    have hs0 : ((1 / 2 : ℝ) * 0) ^ (1 / 2 : ℝ) = 0 := by norm_num
    have hs1 : ((1 / 2 : ℝ) * (1 - 0)) ^ (1 / 2 : ℝ) = Real.sqrt (1 / 2) := by
      rw [sub_zero, mul_one, ← Real.sqrt_eq_rpow]
    rw [hs0, hs1]
    linarith

private lemma hP'_ex_pessimistic_lt :
    humanWeightedRisk (prospectWeight (1 / 2)) (-10) 1 1 (-10) ρ₁_ex ρ₀_ex P'_ex
      (1 / 2) (1 / 2) (e3 1) < -169 / 20 := by
  have hsqrt_99 : Real.sqrt (99 / 400) < 1 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsqrt_102 : Real.sqrt (102 / 400) < 11 / 20 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsqrt_98 : (9 / 20 : ℝ) < Real.sqrt (98 / 400) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hsqrt_101 : (1 / 2 : ℝ) < Real.sqrt (101 / 400) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  simp only [humanWeightedRisk_def, hpost₀_ex, hpost₁_ex, hP'_ex_falseAlarm, hP'_ex_detection,
    prospectWeight_def]
  rw [show (1 / 2 : ℝ) * (99 / 200) = 99 / 400 by norm_num,
    show (1 / 2 : ℝ) * (98 / 200) = 98 / 400 by norm_num,
    show (1 / 2 : ℝ) * (1 - 99 / 200) = 101 / 400 by norm_num,
    show (1 / 2 : ℝ) * (1 - 98 / 200) = 102 / 400 by norm_num,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  linarith

/-- Non-degenerate $\mathbb{C}^3$ counterexample refuting unguarded Proposition 1
(Proposition 1, `main.tex:288-314`, `Papers/arxiv_2303_11566/README.md`, `## Formalization Notes`):
under all standing assumptions of the paper, with strictly positive-definite distinct density
operators
$\rho_1 = \frac{2}{100}|0\rangle\langle 0| + \frac{97}{100}|1\rangle\langle 1| +
\frac{1}{100}|2\rangle\langle 2| \ne
\frac{1}{100}|0\rangle\langle 0| + \frac{97}{100}|1\rangle\langle 1| +
\frac{2}{100}|2\rangle\langle 2| = \rho_0$,
valid prior $p_0 = p_1 = 1/2$, normalized prospect state $|\Phi\rangle = |1\rangle$ with positive
evidence, payoffs $u_{00} = u_{11} = -10 < 0$, $u_{01} = u_{10} = 1 > 0$, and strictly increasing
power weight $w(z; 1/2) = z^{1/2}$ ($\epsilon = 1/2$), for **every** threshold $\tau \ge 0$,
the strict positive-eigenvalue QLRT projector $P^*_\tau$ incurs weighted risk strictly above
$-39/5 = -7.8$, whereas the rank-$1$ orthogonal projection $P' = |v\rangle\langle v|$ for
$|v\rangle = \sqrt{1/2}(|1\rangle + |2\rangle)$ achieves weighted risk strictly below
$-169/20 = -8.45 < -39/5$. -/
theorem strict_qlrt_not_globally_optimal_counterexample :
    ∃ (ρ₁ ρ₀ : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3))
      (Φ : EuclideanSpace ℂ (Fin 3)),
      ∃ (hρ₁ : QuantumInformation.IsDensityOperator ρ₁)
        (hρ₀ : QuantumInformation.IsDensityOperator ρ₀),
        ρ₁ ≠ ρ₀ ∧
        LinearMap.ker ρ₁ = ⊥ ∧
        LinearMap.ker ρ₀ = ⊥ ∧
        ‖Φ‖ = 1 ∧
        IsValidPrior (1 / 2) (1 / 2) ∧
        0 < (1 / 2 : ℝ) * (⟪Φ, ρ₀ Φ⟫_ℂ).re + (1 / 2 : ℝ) * (⟪Φ, ρ₁ Φ⟫_ℂ).re ∧
        (∀ τ : ℝ, 0 ≤ τ →
          (-39 / 5 : ℝ) <
            humanWeightedRisk (prospectWeight (1 / 2)) (-10) 1 1 (-10) ρ₁ ρ₀
              (qlrtProjector hρ₁.isPositive.isSymmetric hρ₀.isPositive.isSymmetric τ)
              (1 / 2) (1 / 2) Φ) ∧
        ∃ P' : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3),
          IsStarProjection P' ∧
          humanWeightedRisk (prospectWeight (1 / 2)) (-10) 1 1 (-10) ρ₁ ρ₀ P'
            (1 / 2) (1 / 2) Φ < -169 / 20 ∧
          ∀ τ : ℝ, 0 ≤ τ →
            humanWeightedRisk (prospectWeight (1 / 2)) (-10) 1 1 (-10) ρ₁ ρ₀ P'
              (1 / 2) (1 / 2) Φ <
            humanWeightedRisk (prospectWeight (1 / 2)) (-10) 1 1 (-10) ρ₁ ρ₀
              (qlrtProjector hρ₁.isPositive.isSymmetric hρ₀.isPositive.isSymmetric τ)
              (1 / 2) (1 / 2) Φ := by
  refine ⟨ρ₁_ex, ρ₀_ex, e3 1, hρ₁_ex_dens, hρ₀_ex_dens, hρ_ex_ne, hρ₁_ex_ker, hρ₀_ex_ker,
    norm_e3 1, ⟨by norm_num, by norm_num, by norm_num⟩, hΦ_ex_den,
    fun τ _ ↦ hqlrt_ex_pessimistic_gt τ, P'_ex, hP'_ex_proj, hP'_ex_pessimistic_lt, ?_⟩
  intro τ _
  linarith [hP'_ex_pessimistic_lt, hqlrt_ex_pessimistic_gt τ]

/-- Refutation of projective optimality in Proposition 1 (`main.tex:288-314`,
`Papers/arxiv_2303_11566/README.md`, `## Formalization Notes`): even when restricted solely to
orthogonal projections (`IsStarProjection`), for every threshold $\tau \ge 0$ the strict
positive-eigenvalue QLRT projector $P^*_\tau$ fails to minimize the pessimistic ($\epsilon = 1/2$)
weighted risk for the non-degenerate density pair $\rho_1 \ne \rho_0$. -/
theorem strict_qlrt_not_projective_optimal :
    ∃ (ρ₁ ρ₀ : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3))
      (Φ : EuclideanSpace ℂ (Fin 3)),
      ∃ (hρ₁ : QuantumInformation.IsDensityOperator ρ₁)
        (hρ₀ : QuantumInformation.IsDensityOperator ρ₀),
        ρ₁ ≠ ρ₀ ∧
        LinearMap.ker ρ₁ = ⊥ ∧
        LinearMap.ker ρ₀ = ⊥ ∧
        ‖Φ‖ = 1 ∧
        IsValidPrior (1 / 2) (1 / 2) ∧
        0 < (1 / 2 : ℝ) * (⟪Φ, ρ₀ Φ⟫_ℂ).re + (1 / 2 : ℝ) * (⟪Φ, ρ₁ Φ⟫_ℂ).re ∧
        ∀ τ : ℝ, 0 ≤ τ →
          ¬ (∀ P : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3),
              IsStarProjection P →
              humanWeightedRisk (prospectWeight (1 / 2)) (-10) 1 1 (-10) ρ₁ ρ₀
                (qlrtProjector hρ₁.isPositive.isSymmetric hρ₀.isPositive.isSymmetric τ)
                (1 / 2) (1 / 2) Φ ≤
              humanWeightedRisk (prospectWeight (1 / 2)) (-10) 1 1 (-10) ρ₁ ρ₀ P
                (1 / 2) (1 / 2) Φ) := by
  rcases strict_qlrt_not_globally_optimal_counterexample with
    ⟨ρ₁, ρ₀, Φ, hρ₁, hρ₀, hne, hker₁, hker₀, hΦ, hprior, hden, _, P', hP', _, hstrict⟩
  refine ⟨ρ₁, ρ₀, Φ, hρ₁, hρ₀, hne, hker₁, hker₀, hΦ, hprior, hden, fun τ hτ hopt ↦ ?_⟩
  exact not_le_of_gt (hstrict τ hτ) (hopt P' hP')

/-- Direct refutation of unguarded `IsOptimalReceiverMeasurement` for $\epsilon = 1/2$
(Proposition 1, `main.tex:288-314`, `Papers/arxiv_2303_11566/README.md`,
`## Formalization Notes`): for the non-degenerate density pair $\rho_1 \ne \rho_0$ and **every**
threshold $\tau \ge 0$, `qlrtProjector` fails `IsOptimalReceiverMeasurement` because the rank-$1$
orthogonal projection $P' = |v\rangle\langle v|$ satisfies both `P'.IsPositive` and
`(1 - P').IsPositive` yet achieves strictly lower weighted risk. -/
theorem strict_qlrt_not_isOptimalReceiverMeasurement :
    ∃ (ρ₁ ρ₀ : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3))
      (Φ : EuclideanSpace ℂ (Fin 3)),
      ∃ (hρ₁ : QuantumInformation.IsDensityOperator ρ₁)
        (hρ₀ : QuantumInformation.IsDensityOperator ρ₀),
        ρ₁ ≠ ρ₀ ∧
        LinearMap.ker ρ₁ = ⊥ ∧
        LinearMap.ker ρ₀ = ⊥ ∧
        ‖Φ‖ = 1 ∧
        IsValidPrior (1 / 2) (1 / 2) ∧
        0 < (1 / 2 : ℝ) * (⟪Φ, ρ₀ Φ⟫_ℂ).re + (1 / 2 : ℝ) * (⟪Φ, ρ₁ Φ⟫_ℂ).re ∧
        ∀ τ : ℝ, 0 ≤ τ →
          ¬ IsOptimalReceiverMeasurement (prospectWeight (1 / 2)) (-10) 1 1 (-10)
            ρ₁ ρ₀ (qlrtProjector hρ₁.isPositive.isSymmetric hρ₀.isPositive.isSymmetric τ)
            (1 / 2) (1 / 2) Φ := by
  rcases strict_qlrt_not_globally_optimal_counterexample with
    ⟨ρ₁, ρ₀, Φ, hρ₁, hρ₀, hne, hker₁, hker₀, hΦ, hprior, hden, _, P', hP', _, hstrict⟩
  refine ⟨ρ₁, ρ₀, Φ, hρ₁, hρ₀, hne, hker₁, hker₀, hΦ, hprior, hden, fun τ hτ hopt ↦ ?_⟩
  have hle := hopt.2.2.2 P' (IsStarProjection.isPositive hP')
    (IsStarProjection.isPositive_one_sub hP')
  exact not_le_of_gt (hstrict τ hτ) hle

/-- Refutation of unguarded `IsOptimalReceiverMeasurement` in the optimistic weighting regime
$\epsilon = 2 > 1$ (Proposition 1, `main.tex:269, 288-314`,
`Papers/arxiv_2303_11566/README.md`, `## Formalization Notes`): on the same strictly
positive-definite distinct density pair $\rho_1 \ne \rho_0$ and $|\Phi\rangle = |1\rangle$ with
payoffs $u_{00} = u_{11} = -1 < 0$, $u_{01} = u_{10} = 10 > 0$, and $w(z; 2) = z^2$, for
**every** threshold $\tau \ge 0$ the strict positive-eigenvalue QLRT projector $P^*_\tau$ incurs
weighted risk $\ge 17249/8000 \approx 2.156$, whereas $P' = |v\rangle\langle v|$ achieves
weighted risk $36449/32000 \approx 1.139 < 17249/8000$. -/
theorem strict_qlrt_not_isOptimalReceiverMeasurement_optimistic :
    ∃ (ρ₁ ρ₀ : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3))
      (Φ : EuclideanSpace ℂ (Fin 3)),
      ∃ (hρ₁ : QuantumInformation.IsDensityOperator ρ₁)
        (hρ₀ : QuantumInformation.IsDensityOperator ρ₀),
        ρ₁ ≠ ρ₀ ∧
        LinearMap.ker ρ₁ = ⊥ ∧
        LinearMap.ker ρ₀ = ⊥ ∧
        ‖Φ‖ = 1 ∧
        IsValidPrior (1 / 2) (1 / 2) ∧
        0 < (1 / 2 : ℝ) * (⟪Φ, ρ₀ Φ⟫_ℂ).re + (1 / 2 : ℝ) * (⟪Φ, ρ₁ Φ⟫_ℂ).re ∧
        ∀ τ : ℝ, 0 ≤ τ →
          ¬ IsOptimalReceiverMeasurement (prospectWeight 2) (-1) 10 10 (-1)
            ρ₁ ρ₀ (qlrtProjector hρ₁.isPositive.isSymmetric hρ₀.isPositive.isSymmetric τ)
            (1 / 2) (1 / 2) Φ := by
  have hP'_risk :
      humanWeightedRisk (prospectWeight 2) (-1) 10 10 (-1) ρ₁_ex ρ₀_ex P'_ex
        (1 / 2) (1 / 2) (e3 1) = 36449 / 32000 := by
    simp only [humanWeightedRisk_def, hpost₀_ex, hpost₁_ex, hP'_ex_falseAlarm, hP'_ex_detection,
      prospectWeight_def, Real.rpow_two]
    norm_num
  have hqlrt_risk_gt : ∀ τ : ℝ,
      (36449 / 32000 : ℝ) <
        humanWeightedRisk (prospectWeight 2) (-1) 10 10 (-1) ρ₁_ex ρ₀_ex
          (qlrtProjector hρ₁_ex_dens.isPositive.isSymmetric hρ₀_ex_dens.isPositive.isSymmetric τ)
          (1 / 2) (1 / 2) (e3 1) := by
    intro τ
    rcases qlrt_ex_rates τ with ⟨hPF, hPD⟩ | ⟨hPF, hPD⟩ | ⟨hPF, hPD⟩ | ⟨hPF, hPD⟩ <;>
      · simp only [humanWeightedRisk_def, hpost₀_ex, hpost₁_ex, hPF, hPD,
          prospectWeight_def, Real.rpow_two]
        norm_num
  refine ⟨ρ₁_ex, ρ₀_ex, e3 1, hρ₁_ex_dens, hρ₀_ex_dens, hρ_ex_ne, hρ₁_ex_ker, hρ₀_ex_ker,
    norm_e3 1, ⟨by norm_num, by norm_num, by norm_num⟩, hΦ_ex_den, fun τ _ hopt ↦ ?_⟩
  have hle := hopt.2.2.2 P'_ex (IsStarProjection.isPositive hP'_ex_proj)
    (IsStarProjection.isPositive_one_sub hP'_ex_proj)
  linarith [hP'_risk, hqlrt_risk_gt τ]

end QutritCounterexample

end Papers.arxiv_2303_11566
