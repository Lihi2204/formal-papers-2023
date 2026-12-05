module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Medvedev, Anton V. Proskurnikov,
   Zhanybai T. Zhusubaliyev, "Design of the Impulsive Goodwin's Oscillator: A Case Study",
   arXiv:2305.11136 (v1), https://arxiv.org/abs/2305.11136, DOI:
   https://doi.org/10.1016/j.ifacol.2023.10.368. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_11136.DividedDifferences

import Mathlib.Analysis.Complex.Exponential
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Impulse-to-Impulse Map and Closed-Form Fixed Point (Proposition 2 and Eq. (5))

This module formalizes the impulse-to-impulse Poincaré map $Q$ and 1-cycle fixed-point equation
from Section II-B, together with Section III-B (the auxiliary function
$\mu(z) = (\mathrm{e}^{-z} - 1)^{-1}$, its divided differences, and Proposition 2 providing the
closed-form fixed point formulas in terms of divided differences of $\mu$ and $\exp$) and the
partial-fraction output characterization eq. (5) of Proposition 1 from Medvedev, Proskurnikov,
and Zhusubaliyev (`arXiv:2305.11136v1`).

## Main declarations

- `Papers.arxiv_2305_11136.impulseMap`:
  the impulse-to-impulse Poincaré map $Q(\xi) = \mathrm{e}^{A \Phi(C \xi)}(\xi + F(C \xi) B)$
  (eq. (4)).
- `Papers.arxiv_2305_11136.muAux`,
  `Papers.arxiv_2305_11136.muAux_eq_exp_div_one_sub_exp`,
  `Papers.arxiv_2305_11136.divDiff1_muAux`,
  `Papers.arxiv_2305_11136.divDiff2_muAux`:
  the auxiliary function $\mu(z) = (\mathrm{e}^{-z} - 1)^{-1} = \mathrm{e}^z / (1 - \mathrm{e}^z)$
  and its closed-form first and second divided differences in terms of divided differences of
  `Real.exp`.
- `Papers.arxiv_2305_11136.fixedPointVec`,
  `Papers.arxiv_2305_11136.fixedPointVec_eq_iff`,
  `Papers.arxiv_2305_11136.fixedPointVec_apply_zero`,
  `Papers.arxiv_2305_11136.fixedPointVec_apply_one`,
  `Papers.arxiv_2305_11136.fixedPointVec_apply_two`,
  `Papers.arxiv_2305_11136.fixedPointVec_pos`:
  **Proposition 2**, proving that for given 1-cycle parameters $T > 0$ and
  $\lambda > 0$, the unique fixed point $X$ satisfying $X = \mathrm{e}^{T A}(X + \lambda B)$
  is given by the divided-difference formulas of eq. (8) and satisfies $X > 0$ entrywise.
- `Papers.arxiv_2305_11136.alphaCoeff`,
  `Papers.arxiv_2305_11136.fixedPointOutput_eq_sum_alphaCoeff`:
  the partial-fraction formula
  $z_0 = \lambda g_1 g_2 \sum_{i=1}^3 \frac{\alpha_i}{\mathrm{e}^{a_i T} - 1}$ of
  **Proposition 1 (`\label{th:1-cycle}`, eq. (5))**.
-/

@[expose] public section

namespace Papers.arxiv_2305_11136

open Matrix NormedSpace

/-! ### Section II-B: The Impulse-to-Impulse Map $Q$ -/

/-- The impulse-to-impulse map $Q : \mathbb{R}^3 \to \mathbb{R}^3$ of the Impulsive Goodwin's
Oscillator (eq. (4)):
$$Q(\xi) = \mathrm{e}^{A \Phi(C \xi)} (\xi + F(C \xi) B).$$ -/
noncomputable def impulseMap (a₁ a₂ a₃ g₁ g₂ : ℝ) (Φ F : ℝ → ℝ) (ξ : Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  NormedSpace.exp (Φ (outputCoord ξ) • plantMatrix a₁ a₂ a₃ g₁ g₂) *ᵥ
    (ξ + F (outputCoord ξ) • inputVec)

theorem impulseMap_def (a₁ a₂ a₃ g₁ g₂ : ℝ) (Φ F : ℝ → ℝ) (ξ : Fin 3 → ℝ) :
    impulseMap a₁ a₂ a₃ g₁ g₂ Φ F ξ =
      NormedSpace.exp (Φ (outputCoord ξ) • plantMatrix a₁ a₂ a₃ g₁ g₂) *ᵥ
        (ξ + F (outputCoord ξ) • inputVec) :=
  rfl

/-- Equivalence of the 1-cycle fixed-point condition $X = Q(X)$ (eq. (4a)) with the output-coupled
equation $X = \mathrm{e}^{A \Phi(z)}(X + F(z) B)$, $z = C X$
(eq. (6)). -/
theorem impulseMap_fixedPoint_iff (a₁ a₂ a₃ g₁ g₂ : ℝ) (Φ F : ℝ → ℝ) (X : Fin 3 → ℝ) :
    impulseMap a₁ a₂ a₃ g₁ g₂ Φ F X = X ↔
      ∃ z : ℝ, z = outputCoord X ∧
        X = NormedSpace.exp (Φ z • plantMatrix a₁ a₂ a₃ g₁ g₂) *ᵥ (X + F z • inputVec) := by
  constructor
  · intro h
    exact ⟨outputCoord X, rfl, h.symm⟩
  · rintro ⟨z, rfl, h⟩
    exact h.symm

/-! ### Section III-B: The Function $\mu(z)$ and its Divided Differences -/

/-- The auxiliary function $\mu(z) = \frac{1}{\mathrm{e}^{-z} - 1}$ (Section III-B, line 343). -/
noncomputable def muAux (z : ℝ) : ℝ :=
  1 / (Real.exp (-z) - 1)

theorem muAux_def (z : ℝ) : muAux z = 1 / (Real.exp (-z) - 1) :=
  rfl

/-- For all $z \in \mathbb{R}$, $\mu(z) = \frac{\mathrm{e}^z}{1 - \mathrm{e}^z}$
(Section III-B, line 343). -/
theorem muAux_eq_exp_div_one_sub_exp (z : ℝ) :
    muAux z = Real.exp z / (1 - Real.exp z) := by
  rw [muAux, Real.exp_neg]
  have hexp : Real.exp z ≠ 0 := (Real.exp_pos z).ne'
  have hsub : (Real.exp z)⁻¹ - 1 = (1 - Real.exp z) / Real.exp z := by
    field_simp
  rw [hsub, one_div_div]

/-- For $z < 0$, $\mathrm{e}^{-z} > 1$ and $0 < \mathrm{e}^z < 1$, so $\mu(z) > 0$. -/
theorem muAux_pos_of_neg {z : ℝ} (hz : z < 0) : 0 < muAux z := by
  rw [muAux_eq_exp_div_one_sub_exp]
  have hlt : Real.exp z < 1 := Real.exp_lt_one_iff.mpr hz
  exact div_pos (Real.exp_pos z) (sub_pos.mpr hlt)

/-- For $z \neq 0$, $(\mathrm{e}^{-z} - 1) \mu(z) = 1$. -/
theorem exp_neg_sub_one_mul_muAux {z : ℝ} (hz : z ≠ 0) :
    (Real.exp (-z) - 1) * muAux z = 1 := by
  rw [muAux, one_div]
  have hne : Real.exp (-z) - 1 ≠ 0 := by simp [sub_ne_zero, hz]
  exact mul_inv_cancel₀ hne

/-- For $z \neq 0$, $\mu(z) (\mathrm{e}^{-z} - 1) = 1$. -/
theorem muAux_mul_exp_neg_sub_one {z : ℝ} (hz : z ≠ 0) :
    muAux z * (Real.exp (-z) - 1) = 1 := by
  rw [mul_comm, exp_neg_sub_one_mul_muAux hz]

/-- Closed-form identity for the first divided difference of $\mu$ in terms of the first divided
difference of `Real.exp` (Proposition 2, eq. (8), lines 352–353):
$$\mu[z_1, z_2] = \frac{\mathrm{e}[z_1, z_2]}{(1 - \mathrm{e}^{z_1})(1 - \mathrm{e}^{z_2})}.$$ -/
theorem divDiff1_muAux {z₁ z₂ : ℝ} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) :
    divDiff1 muAux z₁ z₂ =
      divDiff1 Real.exp z₁ z₂ / ((1 - Real.exp z₁) * (1 - Real.exp z₂)) := by
  have h1 : 1 - Real.exp z₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm (by simp [hz₁]))
  have h2 : 1 - Real.exp z₂ ≠ 0 := sub_ne_zero.mpr (Ne.symm (by simp [hz₂]))
  simp only [divDiff1_def, muAux_eq_exp_div_one_sub_exp]
  have hsub : Real.exp z₂ / (1 - Real.exp z₂) - Real.exp z₁ / (1 - Real.exp z₁) =
      (Real.exp z₂ - Real.exp z₁) / ((1 - Real.exp z₁) * (1 - Real.exp z₂)) := by
    field_simp
    ring
  rw [hsub, div_right_comm]

/-- For distinct $z_1, z_2 < 0$, $\mu[z_1, z_2] > 0$. -/
theorem divDiff1_muAux_pos {z₁ z₂ : ℝ} (h₁₂ : z₁ ≠ z₂) (hz₁ : z₁ < 0) (hz₂ : z₂ < 0) :
    0 < divDiff1 muAux z₁ z₂ := by
  rw [divDiff1_muAux hz₁.ne hz₂.ne]
  have h1 : 0 < 1 - Real.exp z₁ := sub_pos.mpr (Real.exp_lt_one_iff.mpr hz₁)
  have h2 : 0 < 1 - Real.exp z₂ := sub_pos.mpr (Real.exp_lt_one_iff.mpr hz₂)
  have hexp : 0 < divDiff1 Real.exp z₁ z₂ := divDiff1_exp_pos h₁₂
  positivity

/-- Closed-form identity for the second divided difference of $\mu$ in terms of the second divided
differences of `Real.exp` (Proposition 2, eq. (8), lines 354–358):
$$\mu[z_1, z_2, z_3] =
  \frac{\mathrm{e}[z_1, z_2, z_3] + \mathrm{e}[z_1 + z_2, z_1 + z_3, z_2 + z_3]}
       {(1 - \mathrm{e}^{z_1})(1 - \mathrm{e}^{z_2})(1 - \mathrm{e}^{z_3})}.$$ -/
theorem divDiff2_muAux {z₁ z₂ z₃ : ℝ}
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hz₃ : z₃ ≠ 0)
    (h₁₂ : z₁ ≠ z₂) (h₁₃ : z₁ ≠ z₃) (h₂₃ : z₂ ≠ z₃) :
    divDiff2 muAux z₁ z₂ z₃ =
      (divDiff2 Real.exp z₁ z₂ z₃ +
        divDiff2 Real.exp (z₁ + z₂) (z₁ + z₃) (z₂ + z₃)) /
      ((1 - Real.exp z₁) * (1 - Real.exp z₂) * (1 - Real.exp z₃)) := by
  have he₁ : 1 - Real.exp z₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm (by simp [hz₁]))
  have he₂ : 1 - Real.exp z₂ ≠ 0 := sub_ne_zero.mpr (Ne.symm (by simp [hz₂]))
  have he₃ : 1 - Real.exp z₃ ≠ 0 := sub_ne_zero.mpr (Ne.symm (by simp [hz₃]))
  have hd₁₂ : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr h₁₂.symm
  have hd₁₃ : z₃ - z₁ ≠ 0 := sub_ne_zero.mpr h₁₃.symm
  have hd₂₃ : z₃ - z₂ ≠ 0 := sub_ne_zero.mpr h₂₃.symm
  rw [divDiff2_def, divDiff1_muAux hz₂ hz₃, divDiff1_muAux hz₁ hz₂]
  simp only [divDiff2_def, divDiff1_def, Real.exp_add]
  have h_w1 : z₁ + z₃ - (z₁ + z₂) = z₃ - z₂ := by ring
  have h_w2 : z₂ + z₃ - (z₁ + z₃) = z₂ - z₁ := by ring
  have h_w3 : z₂ + z₃ - (z₁ + z₂) = z₃ - z₁ := by ring
  rw [h_w1, h_w2, h_w3]
  have hd₂₁ : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr h₁₂
  field_simp
  ring

/-- For pairwise distinct $z_1, z_2, z_3 < 0$, $\mu[z_1, z_2, z_3] > 0$. -/
theorem divDiff2_muAux_pos {z₁ z₂ z₃ : ℝ}
    (h₁₂ : z₁ ≠ z₂) (h₁₃ : z₁ ≠ z₃) (h₂₃ : z₂ ≠ z₃)
    (hz₁ : z₁ < 0) (hz₂ : z₂ < 0) (hz₃ : z₃ < 0) :
    0 < divDiff2 muAux z₁ z₂ z₃ := by
  rw [divDiff2_muAux hz₁.ne hz₂.ne hz₃.ne h₁₂ h₁₃ h₂₃]
  have h1 : 0 < 1 - Real.exp z₁ := sub_pos.mpr (Real.exp_lt_one_iff.mpr hz₁)
  have h2 : 0 < 1 - Real.exp z₂ := sub_pos.mpr (Real.exp_lt_one_iff.mpr hz₂)
  have h3 : 0 < 1 - Real.exp z₃ := sub_pos.mpr (Real.exp_lt_one_iff.mpr hz₃)
  have hexp1 : 0 < divDiff2 Real.exp z₁ z₂ z₃ := divDiff2_exp_pos h₁₂ h₁₃ h₂₃
  have hw₁₂ : z₁ + z₂ ≠ z₁ + z₃ := fun h ↦ h₂₃ (add_left_cancel h)
  have hw₁₃ : z₁ + z₂ ≠ z₂ + z₃ := fun h ↦ h₁₃ (by linarith)
  have hw₂₃ : z₁ + z₃ ≠ z₂ + z₃ := fun h ↦ h₁₂ (add_right_cancel h)
  have hexp2 : 0 < divDiff2 Real.exp (z₁ + z₂) (z₁ + z₃) (z₂ + z₃) :=
    divDiff2_exp_pos hw₁₂ hw₁₃ hw₂₃
  positivity

/-! ### Section III-B: Proposition 2 (Closed-Form Fixed Point Formulas) -/

/-- Opitz representation of $\mathrm{e}^{-T A} - I$:
$$\mathrm{e}^{-T A} - I = \mathrm{opitzMatrix}(a_1, a_2, a_3, g_1, g_2,
  z \mapsto \mathrm{e}^{-z T} - 1).$$ -/
theorem exp_neg_smul_plantMatrix_sub_one_eq_opitzMatrix {a₁ a₂ a₃ : ℝ} (g₁ g₂ T : ℝ)
    (h₁₂ : a₁ ≠ a₂) (h₁₃ : a₁ ≠ a₃) (h₂₃ : a₂ ≠ a₃) :
    NormedSpace.exp ((-T) • plantMatrix a₁ a₂ a₃ g₁ g₂) - 1 =
      opitzMatrix a₁ a₂ a₃ g₁ g₂ (fun z ↦ Real.exp (-(z * T)) - 1) := by
  rw [exp_smul_plantMatrix_eq_opitzMatrix g₁ g₂ (-T) h₁₂ h₁₃ h₂₃,
    ← opitzMatrix_const_one a₁ a₂ a₃ g₁ g₂]
  have hsub : (fun z ↦ Real.exp (-(z * T)) - 1) =
      fun z ↦ Real.exp (z * -T) + (-1 : ℝ) * (1 : ℝ) := by
    funext z; rw [mul_neg]; ring
  rw [hsub, opitzMatrix_add, opitzMatrix_smul, sub_eq_add_neg, neg_one_smul]

/-- Left-inverse identity for $\mathrm{e}^{-T A} - I$ and $\mu(T A)$:
$$\mathrm{opitz}(z \mapsto \mu(z T)) \cdot (\mathrm{e}^{-T A} - I) = I.$$ -/
theorem opitzMatrix_muAux_mul_exp_neg_sub_one {a₁ a₂ a₃ g₁ g₂ T : ℝ}
    (h₁₂ : a₁ ≠ a₂) (h₁₃ : a₁ ≠ a₃) (h₂₃ : a₂ ≠ a₃)
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0) (hT : T ≠ 0) :
    opitzMatrix a₁ a₂ a₃ g₁ g₂ (fun z ↦ muAux (z * T)) *
      (NormedSpace.exp ((-T) • plantMatrix a₁ a₂ a₃ g₁ g₂) - 1) = 1 := by
  rw [exp_neg_smul_plantMatrix_sub_one_eq_opitzMatrix g₁ g₂ T h₁₂ h₁₃ h₂₃,
    ← opitzMatrix_mul g₁ g₂ _ _ h₁₂ h₁₃ h₂₃, ← opitzMatrix_const_one a₁ a₂ a₃ g₁ g₂]
  have hz₁ : muAux (-(a₁ * T)) * (Real.exp (a₁ * T) - 1) = 1 := by
    simpa [neg_mul] using muAux_mul_exp_neg_sub_one (mul_ne_zero (neg_ne_zero.mpr ha₁) hT)
  have hz₂ : muAux (-(a₂ * T)) * (Real.exp (a₂ * T) - 1) = 1 := by
    simpa [neg_mul] using muAux_mul_exp_neg_sub_one (mul_ne_zero (neg_ne_zero.mpr ha₂) hT)
  have hz₃ : muAux (-(a₃ * T)) * (Real.exp (a₃ * T) - 1) = 1 := by
    simpa [neg_mul] using muAux_mul_exp_neg_sub_one (mul_ne_zero (neg_ne_zero.mpr ha₃) hT)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [opitzMatrix_def, divDiff1_def, divDiff2_def, hz₁, hz₂, hz₃]

/-- Right-inverse identity for $\mathrm{e}^{-T A} - I$ and $\mu(T A)$:
$$(\mathrm{e}^{-T A} - I) \cdot \mathrm{opitz}(z \mapsto \mu(z T)) = I.$$ -/
theorem exp_neg_sub_one_mul_opitzMatrix_muAux {a₁ a₂ a₃ g₁ g₂ T : ℝ}
    (h₁₂ : a₁ ≠ a₂) (h₁₃ : a₁ ≠ a₃) (h₂₃ : a₂ ≠ a₃)
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0) (hT : T ≠ 0) :
    (NormedSpace.exp ((-T) • plantMatrix a₁ a₂ a₃ g₁ g₂) - 1) *
      opitzMatrix a₁ a₂ a₃ g₁ g₂ (fun z ↦ muAux (z * T)) = 1 := by
  rw [exp_neg_smul_plantMatrix_sub_one_eq_opitzMatrix g₁ g₂ T h₁₂ h₁₃ h₂₃,
    ← opitzMatrix_mul g₁ g₂ _ _ h₁₂ h₁₃ h₂₃, ← opitzMatrix_const_one a₁ a₂ a₃ g₁ g₂]
  have hz₁ : (Real.exp (a₁ * T) - 1) * muAux (-(a₁ * T)) = 1 := by
    simpa [neg_mul] using exp_neg_sub_one_mul_muAux (mul_ne_zero (neg_ne_zero.mpr ha₁) hT)
  have hz₂ : (Real.exp (a₂ * T) - 1) * muAux (-(a₂ * T)) = 1 := by
    simpa [neg_mul] using exp_neg_sub_one_mul_muAux (mul_ne_zero (neg_ne_zero.mpr ha₂) hT)
  have hz₃ : (Real.exp (a₃ * T) - 1) * muAux (-(a₃ * T)) = 1 := by
    simpa [neg_mul] using exp_neg_sub_one_mul_muAux (mul_ne_zero (neg_ne_zero.mpr ha₃) hT)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [opitzMatrix_def, divDiff1_def, divDiff2_def, hz₁, hz₂, hz₃]

/-- The matrix inverse $(\mathrm{e}^{-T A} - I)^{-1}$ equals $\mu(T A)$ via the Opitz formula
(Proof of Proposition 2, lines 370–374). -/
theorem inv_exp_neg_smul_plantMatrix_sub_one {a₁ a₂ a₃ g₁ g₂ T : ℝ}
    (h₁₂ : a₁ ≠ a₂) (h₁₃ : a₁ ≠ a₃) (h₂₃ : a₂ ≠ a₃)
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0) (hT : T ≠ 0) :
    (NormedSpace.exp ((-T) • plantMatrix a₁ a₂ a₃ g₁ g₂) - 1)⁻¹ =
      opitzMatrix a₁ a₂ a₃ g₁ g₂ (fun z ↦ muAux (z * T)) :=
  Matrix.inv_eq_right_inv
    (exp_neg_sub_one_mul_opitzMatrix_muAux h₁₂ h₁₃ h₂₃ ha₁ ha₂ ha₃ hT)

/-- The closed-form fixed-point state vector $X \in \mathbb{R}^3$ for 1-cycle parameters
$T$ and $\lambda$ (Proposition 2, eq. (8)):
$$X = \lambda \mu(A T) B = \begin{bmatrix}
  \lambda \mu(-a_1 T) \\
  \lambda g_1 T \mu[-a_1 T, -a_2 T] \\
  \lambda g_1 g_2 T^2 \mu[-a_1 T, -a_2 T, -a_3 T]
\end{bmatrix}.$$ -/
noncomputable def fixedPointVec (a₁ a₂ a₃ g₁ g₂ T lam : ℝ) : Fin 3 → ℝ :=
  ![lam * muAux (-a₁ * T),
    lam * g₁ * T * divDiff1 muAux (-a₁ * T) (-a₂ * T),
    lam * g₁ * g₂ * T ^ 2 * divDiff2 muAux (-a₁ * T) (-a₂ * T) (-a₃ * T)]

theorem fixedPointVec_def (a₁ a₂ a₃ g₁ g₂ T lam : ℝ) :
    fixedPointVec a₁ a₂ a₃ g₁ g₂ T lam =
      ![lam * muAux (-a₁ * T),
        lam * g₁ * T * divDiff1 muAux (-a₁ * T) (-a₂ * T),
        lam * g₁ * g₂ * T ^ 2 * divDiff2 muAux (-a₁ * T) (-a₂ * T) (-a₃ * T)] :=
  rfl

/-- `fixedPointVec` equals $\lambda \mathrm{opitzMatrix}(z \mapsto \mu(z T)) B$
for $T \neq 0$. -/
theorem fixedPointVec_eq_smul_opitzMatrix_mulVec (a₁ a₂ a₃ g₁ g₂ : ℝ) {T : ℝ}
    (hT : T ≠ 0) (lam : ℝ) :
    fixedPointVec a₁ a₂ a₃ g₁ g₂ T lam =
      lam • (opitzMatrix a₁ a₂ a₃ g₁ g₂ (fun z ↦ muAux (z * T)) *ᵥ inputVec) := by
  ext i
  fin_cases i
  · dsimp [fixedPointVec, opitzMatrix_def, inputVec_def, Matrix.mulVec, dotProduct]
    rw [Fin.sum_univ_three]
    dsimp
    ring
  · dsimp [fixedPointVec, opitzMatrix_def, inputVec_def, Matrix.mulVec, dotProduct]
    rw [Fin.sum_univ_three, divDiff1_comp_mul_right muAux hT]
    dsimp
    ring
  · dsimp [fixedPointVec, opitzMatrix_def, inputVec_def, Matrix.mulVec, dotProduct]
    rw [Fin.sum_univ_three, divDiff2_comp_mul_right muAux hT]
    dsimp
    ring

/-- **Proposition 2, fixed-point equivalence (`\label{th:fp}`, lines 348–375)**:
for pairwise distinct $a_1, a_2, a_3 > 0$ and $T > 0$, a vector $X \in \mathbb{R}^3$ satisfies
$X = \mathrm{e}^{T A}(X + \lambda B)$ if and only if
$X = \lambda (\mathrm{e}^{-T A} - I)^{-1} B$, and if and only if
$X = \mathrm{fixedPointVec}(a_1, a_2, a_3, g_1, g_2, T, \lambda)$. -/
theorem fixedPointVec_eq_iff {a₁ a₂ a₃ g₁ g₂ T : ℝ} (lam : ℝ) (X : Fin 3 → ℝ)
    (h₁₂ : a₁ ≠ a₂) (h₁₃ : a₁ ≠ a₃) (h₂₃ : a₂ ≠ a₃)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hT : 0 < T) :
    (X = NormedSpace.exp (T • plantMatrix a₁ a₂ a₃ g₁ g₂) *ᵥ (X + lam • inputVec) ↔
      X = lam • ((NormedSpace.exp ((-T) • plantMatrix a₁ a₂ a₃ g₁ g₂) - 1)⁻¹ *ᵥ inputVec)) ∧
    (X = NormedSpace.exp (T • plantMatrix a₁ a₂ a₃ g₁ g₂) *ᵥ (X + lam • inputVec) ↔
      X = fixedPointVec a₁ a₂ a₃ g₁ g₂ T lam) := by
  let A := plantMatrix a₁ a₂ a₃ g₁ g₂
  let E := NormedSpace.exp (T • A)
  let Einv := NormedSpace.exp ((-T) • A)
  let M := opitzMatrix a₁ a₂ a₃ g₁ g₂ (fun z ↦ muAux (z * T))
  have hEE : Einv * E = 1 := by
    change NormedSpace.exp ((-T) • A) * NormedSpace.exp (T • A) = 1
    rw [neg_smul]
    exact Matrix.exp_neg_mul_exp (T • A)
  have hEE' : E * Einv = 1 := by
    change NormedSpace.exp (T • A) * NormedSpace.exp ((-T) • A) = 1
    rw [neg_smul]
    exact Matrix.exp_mul_exp_neg (T • A)
  have hMinv : M * (Einv - 1) = 1 :=
    opitzMatrix_muAux_mul_exp_neg_sub_one h₁₂ h₁₃ h₂₃ ha₁.ne' ha₂.ne' ha₃.ne' hT.ne'
  have hinvM : (Einv - 1) * M = 1 :=
    exp_neg_sub_one_mul_opitzMatrix_muAux h₁₂ h₁₃ h₂₃ ha₁.ne' ha₂.ne' ha₃.ne' hT.ne'
  have hinv_eq : (Einv - 1)⁻¹ = M :=
    inv_exp_neg_smul_plantMatrix_sub_one h₁₂ h₁₃ h₂₃ ha₁.ne' ha₂.ne' ha₃.ne' hT.ne'
  have hfp_eq : fixedPointVec a₁ a₂ a₃ g₁ g₂ T lam = lam • (M *ᵥ inputVec) :=
    fixedPointVec_eq_smul_opitzMatrix_mulVec a₁ a₂ a₃ g₁ g₂ hT.ne' lam
  have main_iff : X = E *ᵥ (X + lam • inputVec) ↔ X = lam • (M *ᵥ inputVec) := by
    constructor
    · intro hX
      have h1 : Einv *ᵥ X = X + lam • inputVec := by
        calc Einv *ᵥ X = Einv *ᵥ (E *ᵥ (X + lam • inputVec)) := by rw [← hX]
          _ = (Einv * E) *ᵥ (X + lam • inputVec) := by rw [Matrix.mulVec_mulVec]
          _ = X + lam • inputVec := by rw [hEE, Matrix.one_mulVec]
      have h2 : (Einv - 1) *ᵥ X = lam • inputVec := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, h1, add_sub_cancel_left]
      calc X = (M * (Einv - 1)) *ᵥ X := by rw [hMinv, Matrix.one_mulVec]
        _ = M *ᵥ ((Einv - 1) *ᵥ X) := by rw [← Matrix.mulVec_mulVec]
        _ = M *ᵥ (lam • inputVec) := by rw [h2]
        _ = lam • (M *ᵥ inputVec) := by rw [Matrix.mulVec_smul]
    · intro hX
      have h1 : (Einv - 1) *ᵥ X = lam • inputVec := by
        calc (Einv - 1) *ᵥ X = (Einv - 1) *ᵥ (lam • (M *ᵥ inputVec)) := by rw [hX]
          _ = lam • (((Einv - 1) * M) *ᵥ inputVec) := by
              rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
          _ = lam • inputVec := by rw [hinvM, Matrix.one_mulVec]
      have h2 : Einv *ᵥ X = X + lam • inputVec := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h1
        ext i
        have hi := congr_fun h1 i
        dsimp at hi ⊢
        linarith
      calc X = (E * Einv) *ᵥ X := by rw [hEE', Matrix.one_mulVec]
        _ = E *ᵥ (Einv *ᵥ X) := by rw [← Matrix.mulVec_mulVec]
        _ = E *ᵥ (X + lam • inputVec) := by rw [h2]
  refine ⟨?_, ?_⟩
  · rwa [hinv_eq]
  · rwa [hfp_eq]

/-- **Proposition 2, first component (`\label{th:fp}`, eq. (8), line 351)**:
$$x_1 = \lambda \mu(-a_1 T) = \frac{\lambda \mathrm{e}^{-a_1 T}}{1 - \mathrm{e}^{-a_1 T}}.$$ -/
theorem fixedPointVec_apply_zero (a₁ a₂ a₃ g₁ g₂ T lam : ℝ) :
    fixedPointVec a₁ a₂ a₃ g₁ g₂ T lam 0 = lam * muAux (-a₁ * T) ∧
    fixedPointVec a₁ a₂ a₃ g₁ g₂ T lam 0 =
      lam * Real.exp (-a₁ * T) / (1 - Real.exp (-a₁ * T)) := by
  refine ⟨rfl, ?_⟩
  change lam * muAux (-a₁ * T) = _
  rw [muAux_eq_exp_div_one_sub_exp, mul_div_assoc]

/-- **Proposition 2, second component (`\label{th:fp}`, eq. (8), lines 352–353)**:
$$x_2 = \lambda g_1 T \mu[-a_1 T, -a_2 T] =
  \frac{\lambda g_1 T \mathrm{e}[-a_1 T, -a_2 T]}
       {(1 - \mathrm{e}^{-a_1 T})(1 - \mathrm{e}^{-a_2 T})}.$$ -/
theorem fixedPointVec_apply_one {a₁ a₂ : ℝ} (a₃ g₁ g₂ : ℝ) {T : ℝ} (lam : ℝ)
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hT : T ≠ 0) :
    fixedPointVec a₁ a₂ a₃ g₁ g₂ T lam 1 =
      lam * g₁ * T * divDiff1 muAux (-a₁ * T) (-a₂ * T) ∧
    fixedPointVec a₁ a₂ a₃ g₁ g₂ T lam 1 =
      lam * g₁ * T * divDiff1 Real.exp (-a₁ * T) (-a₂ * T) /
        ((1 - Real.exp (-a₁ * T)) * (1 - Real.exp (-a₂ * T))) := by
  refine ⟨rfl, ?_⟩
  change lam * g₁ * T * divDiff1 muAux (-a₁ * T) (-a₂ * T) = _
  rw [divDiff1_muAux (mul_ne_zero (neg_ne_zero.mpr ha₁) hT)
    (mul_ne_zero (neg_ne_zero.mpr ha₂) hT), mul_div_assoc]

/-- **Proposition 2, third component (`\label{th:fp}`, eq. (8), lines 354–358)**:
$$x_3 = \lambda g_1 g_2 T^2 \mu[-a_1 T, -a_2 T, -a_3 T] =
  \frac{\lambda g_1 g_2 T^2}
       {(1 - \mathrm{e}^{-a_1 T})(1 - \mathrm{e}^{-a_2 T})(1 - \mathrm{e}^{-a_3 T})}
  \big(\mathrm{e}[-a_1 T, -a_2 T, -a_3 T] +
    \mathrm{e}[-(a_1 + a_2)T, -(a_1 + a_3)T, -(a_2 + a_3)T]\big).$$ -/
theorem fixedPointVec_apply_two {a₁ a₂ a₃ : ℝ} (g₁ g₂ : ℝ) {T : ℝ} (lam : ℝ)
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0)
    (h₁₂ : a₁ ≠ a₂) (h₁₃ : a₁ ≠ a₃) (h₂₃ : a₂ ≠ a₃) (hT : T ≠ 0) :
    fixedPointVec a₁ a₂ a₃ g₁ g₂ T lam 2 =
      lam * g₁ * g₂ * T ^ 2 * divDiff2 muAux (-a₁ * T) (-a₂ * T) (-a₃ * T) ∧
    fixedPointVec a₁ a₂ a₃ g₁ g₂ T lam 2 =
      lam * g₁ * g₂ * T ^ 2 *
        (divDiff2 Real.exp (-a₁ * T) (-a₂ * T) (-a₃ * T) +
          divDiff2 Real.exp (-(a₁ + a₂) * T) (-(a₁ + a₃) * T) (-(a₂ + a₃) * T)) /
        ((1 - Real.exp (-a₁ * T)) * (1 - Real.exp (-a₂ * T)) * (1 - Real.exp (-a₃ * T))) := by
  refine ⟨rfl, ?_⟩
  change lam * g₁ * g₂ * T ^ 2 * divDiff2 muAux (-a₁ * T) (-a₂ * T) (-a₃ * T) = _
  have ht₁ : -a₁ * T ≠ 0 := mul_ne_zero (neg_ne_zero.mpr ha₁) hT
  have ht₂ : -a₂ * T ≠ 0 := mul_ne_zero (neg_ne_zero.mpr ha₂) hT
  have ht₃ : -a₃ * T ≠ 0 := mul_ne_zero (neg_ne_zero.mpr ha₃) hT
  have ht₁₂ : -a₁ * T ≠ -a₂ * T := fun h ↦ h₁₂ (by nlinarith [mul_right_cancel₀ hT h])
  have ht₁₃ : -a₁ * T ≠ -a₃ * T := fun h ↦ h₁₃ (by nlinarith [mul_right_cancel₀ hT h])
  have ht₂₃ : -a₂ * T ≠ -a₃ * T := fun h ↦ h₂₃ (by nlinarith [mul_right_cancel₀ hT h])
  rw [divDiff2_muAux ht₁ ht₂ ht₃ ht₁₂ ht₁₃ ht₂₃, mul_div_assoc]
  have hs₁ : -a₁ * T + -a₂ * T = -(a₁ + a₂) * T := by ring
  have hs₂ : -a₁ * T + -a₃ * T = -(a₁ + a₃) * T := by ring
  have hs₃ : -a₂ * T + -a₃ * T = -(a₂ + a₃) * T := by ring
  rw [hs₁, hs₂, hs₃]

/-- **Proposition 2, strict positivity (`\label{th:fp}`, line 349)**:
for pairwise distinct $a_1, a_2, a_3 > 0$, $g_1, g_2 > 0$, $T > 0$, and $\lambda > 0$, every
component of the fixed point $X = \mathrm{fixedPointVec}(a_1, a_2, a_3, g_1, g_2, T, \lambda)$
is strictly positive ($X > 0$). -/
theorem fixedPointVec_pos {a₁ a₂ a₃ g₁ g₂ T lam : ℝ}
    (h₁₂ : a₁ ≠ a₂) (h₁₃ : a₁ ≠ a₃) (h₂₃ : a₂ ≠ a₃)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) (hT : 0 < T) (hlam : 0 < lam) :
    0 < fixedPointVec a₁ a₂ a₃ g₁ g₂ T lam 0 ∧
    0 < fixedPointVec a₁ a₂ a₃ g₁ g₂ T lam 1 ∧
    0 < fixedPointVec a₁ a₂ a₃ g₁ g₂ T lam 2 := by
  have hz₁ : -a₁ * T < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos ha₁) hT
  have hz₂ : -a₂ * T < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos ha₂) hT
  have hz₃ : -a₃ * T < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos ha₃) hT
  have ht₁₂ : -a₁ * T ≠ -a₂ * T := fun h ↦ h₁₂ (by nlinarith [mul_right_cancel₀ hT.ne' h])
  have ht₁₃ : -a₁ * T ≠ -a₃ * T := fun h ↦ h₁₃ (by nlinarith [mul_right_cancel₀ hT.ne' h])
  have ht₂₃ : -a₂ * T ≠ -a₃ * T := fun h ↦ h₂₃ (by nlinarith [mul_right_cancel₀ hT.ne' h])
  have hmu0 : 0 < muAux (-a₁ * T) := muAux_pos_of_neg hz₁
  have hmu1 : 0 < divDiff1 muAux (-a₁ * T) (-a₂ * T) := divDiff1_muAux_pos ht₁₂ hz₁ hz₂
  have hmu2 : 0 < divDiff2 muAux (-a₁ * T) (-a₂ * T) (-a₃ * T) :=
    divDiff2_muAux_pos ht₁₂ ht₁₃ ht₂₃ hz₁ hz₂ hz₃
  refine ⟨?_, ?_, ?_⟩
  · change 0 < lam * muAux (-a₁ * T); positivity
  · change 0 < lam * g₁ * T * divDiff1 muAux (-a₁ * T) (-a₂ * T); positivity
  · change 0 < lam * g₁ * g₂ * T ^ 2 * divDiff2 muAux (-a₁ * T) (-a₂ * T) (-a₃ * T); positivity

/-! ### Section II-B: Proposition 1, Partial-Fraction Equation (5) -/

/-- The partial-fraction coefficients $\alpha_1, \alpha_2, \alpha_3$ of Proposition 1 (eq. (5),
line 195):
$$\alpha_i = \prod_{\substack{j = 1 \\ j \neq i}}^3 \frac{1}{a_j - a_i}.$$ -/
noncomputable def alphaCoeff (a₁ a₂ a₃ : ℝ) : Fin 3 → ℝ :=
  ![1 / ((a₂ - a₁) * (a₃ - a₁)),
    1 / ((a₁ - a₂) * (a₃ - a₂)),
    1 / ((a₁ - a₃) * (a₂ - a₃))]

theorem alphaCoeff_def (a₁ a₂ a₃ : ℝ) :
    alphaCoeff a₁ a₂ a₃ =
      ![1 / ((a₂ - a₁) * (a₃ - a₁)),
        1 / ((a₁ - a₂) * (a₃ - a₂)),
        1 / ((a₁ - a₃) * (a₂ - a₃))] :=
  rfl

/-- **Proposition 1, partial-fraction output equation (5) (`\label{eq.z0}`, line 195)**:
for pairwise distinct $a_1, a_2, a_3$ and $T \neq 0$, the output component
$z_0 = C X = x_3$ of `fixedPointVec` satisfies
$$z_0 = \lambda g_1 g_2 \sum_{i=1}^3 \frac{\alpha_i}{\mathrm{e}^{a_i T} - 1}.$$ -/
theorem fixedPointOutput_eq_sum_alphaCoeff {a₁ a₂ a₃ : ℝ} (g₁ g₂ : ℝ) {T : ℝ} (lam : ℝ)
    (h₁₂ : a₁ ≠ a₂) (h₁₃ : a₁ ≠ a₃) (h₂₃ : a₂ ≠ a₃) (hT : T ≠ 0) :
    outputCoord (fixedPointVec a₁ a₂ a₃ g₁ g₂ T lam) =
      lam * g₁ * g₂ *
        (alphaCoeff a₁ a₂ a₃ 0 / (Real.exp (a₁ * T) - 1) +
         alphaCoeff a₁ a₂ a₃ 1 / (Real.exp (a₂ * T) - 1) +
         alphaCoeff a₁ a₂ a₃ 2 / (Real.exp (a₃ * T) - 1)) := by
  have hn₁₂ : -a₁ ≠ -a₂ := neg_inj.ne.mpr h₁₂
  have hn₁₃ : -a₁ ≠ -a₃ := neg_inj.ne.mpr h₁₃
  have hn₂₃ : -a₂ ≠ -a₃ := neg_inj.ne.mpr h₂₃
  change lam * g₁ * g₂ * T ^ 2 * divDiff2 muAux (-a₁ * T) (-a₂ * T) (-a₃ * T) = _
  rw [mul_assoc (lam * g₁ * g₂), ← divDiff2_comp_mul_right muAux hT (-a₁) (-a₂) (-a₃),
    divDiff2_eq_sum_lagrange (fun z ↦ muAux (z * T)) hn₁₂ hn₁₃ hn₂₃]
  dsimp [muAux, alphaCoeff]
  have he1 : -(-a₁ * T) = a₁ * T := by ring
  have he2 : -(-a₂ * T) = a₂ * T := by ring
  have he3 : -(-a₃ * T) = a₃ * T := by ring
  rw [he1, he2, he3]
  ring

end Papers.arxiv_2305_11136
