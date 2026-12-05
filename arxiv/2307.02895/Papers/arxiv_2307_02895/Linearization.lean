module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Loredana Camelia Culda, Eva Kaslik, and Mihaela Neamțu, "Dynamics of a discrete-time mixed
oligopoly Cournot-type model with three time delays", arXiv:2307.02895,
https://arxiv.org/abs/2307.02895. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2307_02895/README.md. -/

public import PaperLib.Dynamics.DifferenceEquation.DelayLinearization
public import Papers.arxiv_2307_02895.CharPoly
public import Papers.arxiv_2307_02895.Model

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Topology.Order.IntermediateValue

/-!
# Linearization and Characteristic Equations of the Mixed Cournot Three-Delay Model

This module formalizes the linearization and $\mathcal{Z}$-transform characteristic equations of
Section 3 (`\eqref{eq.liniarized}`–`\eqref{ec.char.Eplus}`) and the private-only model
(`\eqref{ec.char.without.public.firm}`) of `main.tex`
(`arXiv:2307.02895`):

1. **Linearized delay matrices**:
   `Papers.arxiv_2307_02895.matAe`, `Papers.arxiv_2307_02895.matB0`,
   `Papers.arxiv_2307_02895.matB1`, `Papers.arxiv_2307_02895.matB2` (with zero public-firm
   row/column and corrected private-block sign for `\eqref{eq.liniarized}`), and
   `Papers.arxiv_2307_02895.cournotDelayMatrices`.
2. **Fréchet differentiability**:
   `Papers.arxiv_2307_02895.cournotLinearMap`,
   `Papers.arxiv_2307_02895.hasFDerivAt_cournotDelayStep`, and
   `Papers.arxiv_2307_02895.hasFDerivAt_cournotMap` at arbitrary symmetric vectors
   `constDelayState (maxDelay τ₀ τ₁ τ₂) (symmVec n q₀e q₁e)`.
3. **Characteristic determinants and Schur equivalences**:
   `Papers.arxiv_2307_02895.zTransformPencil_cournotDelayMatrices_det`
   (`\eqref{ec.char.general}`), `Papers.arxiv_2307_02895.cournotE0Matrices`,
   `Papers.arxiv_2307_02895.zTransformPencil_E0_det` (`\eqref{ec.char.gen.}`),
   `Papers.arxiv_2307_02895.cournotEPlusMatrices`,
   `Papers.arxiv_2307_02895.zTransformPencil_EPlus_det` (`\eqref{ec.char.Eplus}`), and
   `Papers.arxiv_2307_02895.isSchurStable_cournotEPlus_iff`.
4. **Private-only linearization (`\eqref{ec.char.without.public.firm}`)**:
   `Papers.arxiv_2307_02895.privateDelayMat`, `Papers.arxiv_2307_02895.privateDelayMatrices`,
   `Papers.arxiv_2307_02895.hasFDerivAt_privateMap`,
   `Papers.arxiv_2307_02895.zTransformPencil_privateDelayMatrices_det`, and
   `Papers.arxiv_2307_02895.isSchurStable_privateDelayCompanion_iff`.

## Main declarations

- `Papers.arxiv_2307_02895.matAe`, `Papers.arxiv_2307_02895.matB0`,
  `Papers.arxiv_2307_02895.matB1`, `Papers.arxiv_2307_02895.matB2`,
  `Papers.arxiv_2307_02895.cournotDelayMatrices`.
- `Papers.arxiv_2307_02895.cournotLinearMap`,
  `Papers.arxiv_2307_02895.hasFDerivAt_cournotDelayStep`,
  `Papers.arxiv_2307_02895.hasFDerivAt_cournotMap`.
- `Papers.arxiv_2307_02895.zTransformPencil_cournotDelayMatrices_det`,
  `Papers.arxiv_2307_02895.cournotE0Matrices`,
  `Papers.arxiv_2307_02895.zTransformPencil_E0_det`,
  `Papers.arxiv_2307_02895.cournotEPlusMatrices`,
  `Papers.arxiv_2307_02895.zTransformPencil_EPlus_det`,
  `Papers.arxiv_2307_02895.isSchurStable_cournotEPlus_iff`.
- `Papers.arxiv_2307_02895.privateDelayMat`, `Papers.arxiv_2307_02895.privateDelayMatrices`,
  `Papers.arxiv_2307_02895.hasFDerivAt_privateDelayStep`,
  `Papers.arxiv_2307_02895.hasFDerivAt_privateMap`,
  `Papers.arxiv_2307_02895.zTransformPencil_privateDelayMatrices_det`,
  `Papers.arxiv_2307_02895.isSchurStable_privateDelayCompanion_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2307_02895

open Filter Dynamics
open scoped Matrix Topology

/-! ### 1. Linearized matrices `A^e`, `B₀`, `B₁^e`, `B₂` and lag family -/

section LinearMatrices

/-- Instantaneous Jacobian block `A^e` at a symmetric point `(q₀e, q₁e, ..., q₁e)`:
entry `(0, 0)` is `1 + α * (a₀ - 2 * b * q₀e - n * b * δ * q₁e)`, all other entries `0`. -/
noncomputable def matAe (n : ℕ) (a₀ b δ α q₀e q₁e : ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1 + α * (a₀ - 2 * b * q₀e - (n : ℝ) * b * δ * q₁e) else 0

/-- Definitional unfolding of `matAe`. -/
theorem matAe_def (n : ℕ) (a₀ b δ α q₀e q₁e : ℝ) :
    matAe n a₀ b δ α q₀e q₁e =
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then 1 + α * (a₀ - 2 * b * q₀e - (n : ℝ) * b * δ * q₁e) else 0 := rfl

/-- Entry formula for `matAe`. -/
@[simp, grind =]
theorem matAe_apply (n : ℕ) (a₀ b δ α q₀e q₁e : ℝ) (i j : Fin (n + 1)) :
    matAe n a₀ b δ α q₀e q₁e i j =
      if i = 0 ∧ j = 0 then 1 + α * (a₀ - 2 * b * q₀e - (n : ℝ) * b * δ * q₁e) else 0 := rfl

/-- Lag-`τ₀` matrix `B₀` in `-B₀ y(t - τ₀)`: entries `(i, 0)` for `i ≠ 0` equal `δ / 2`. -/
noncomputable def matB0 (n : ℕ) (δ : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦ if i ≠ 0 ∧ j = 0 then δ / 2 else 0

/-- Definitional unfolding of `matB0`. -/
theorem matB0_def (n : ℕ) (δ : ℝ) :
    matB0 n δ = Matrix.of fun i j ↦ if i ≠ 0 ∧ j = 0 then δ / 2 else 0 := rfl

/-- Entry formula for `matB0`. -/
@[simp, grind =]
theorem matB0_apply (n : ℕ) (δ : ℝ) (i j : Fin (n + 1)) :
    matB0 n δ i j = if i ≠ 0 ∧ j = 0 then δ / 2 else 0 := rfl

/-- Lag-`τ₁` matrix `B₁^e` in `-B₁^e y(t - τ₁)`: entries `(0, j)` for `j ≠ 0` equal
`b * α * δ * q₀e`. -/
noncomputable def matB1 (n : ℕ) (b δ α q₀e : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j ≠ 0 then b * α * δ * q₀e else 0

/-- Definitional unfolding of `matB1`. -/
theorem matB1_def (n : ℕ) (b δ α q₀e : ℝ) :
    matB1 n b δ α q₀e = Matrix.of fun i j ↦ if i = 0 ∧ j ≠ 0 then b * α * δ * q₀e else 0 := rfl

/-- Entry formula for `matB1`. -/
@[simp, grind =]
theorem matB1_apply (n : ℕ) (b δ α q₀e : ℝ) (i j : Fin (n + 1)) :
    matB1 n b δ α q₀e i j = if i = 0 ∧ j ≠ 0 then b * α * δ * q₀e else 0 := rfl

/-- Lag-`τ₂` matrix `B₂` in `-B₂ y(t - τ₂)`: row `0` and column `0` are zero, and off-diagonal
private entries `(i, j)` (`i ≠ 0, j ≠ 0, i ≠ j`) equal `δ / 2`. -/
noncomputable def matB2 (n : ℕ) (δ : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦ if i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j then δ / 2 else 0

/-- Definitional unfolding of `matB2`. -/
theorem matB2_def (n : ℕ) (δ : ℝ) :
    matB2 n δ = Matrix.of fun i j ↦ if i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j then δ / 2 else 0 := rfl

/-- Entry formula for `matB2`. -/
@[simp, grind =]
theorem matB2_apply (n : ℕ) (δ : ℝ) (i j : Fin (n + 1)) :
    matB2 n δ i j = if i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j then δ / 2 else 0 := rfl

/-- Complete `(maxDelay τ₀ τ₁ τ₂ + 1)`-lag Jacobian matrix family for `\eqref{system}` at
`symmVec n q₀e q₁e`, summing coincident delay terms whenever any delays overlap. -/
noncomputable def cournotDelayMatrices (n : ℕ) (a₀ b δ α q₀e q₁e : ℝ) (τ₀ τ₁ τ₂ : ℕ) :
    Fin (maxDelay τ₀ τ₁ τ₂ + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun k ↦
    (if k = 0 then matAe n a₀ b δ α q₀e q₁e else 0) -
    (if k = delayIdx₀ τ₀ τ₁ τ₂ then matB0 n δ else 0) -
    (if k = delayIdx₁ τ₀ τ₁ τ₂ then matB1 n b δ α q₀e else 0) -
    (if k = delayIdx₂ τ₀ τ₁ τ₂ then matB2 n δ else 0)

/-- Definitional unfolding of `cournotDelayMatrices`. -/
theorem cournotDelayMatrices_def (n : ℕ) (a₀ b δ α q₀e q₁e : ℝ) (τ₀ τ₁ τ₂ : ℕ)
    (k : Fin (maxDelay τ₀ τ₁ τ₂ + 1)) :
    cournotDelayMatrices n a₀ b δ α q₀e q₁e τ₀ τ₁ τ₂ k =
      (if k = 0 then matAe n a₀ b δ α q₀e q₁e else 0) -
      (if k = delayIdx₀ τ₀ τ₁ τ₂ then matB0 n δ else 0) -
      (if k = delayIdx₁ τ₀ τ₁ τ₂ then matB1 n b δ α q₀e else 0) -
      (if k = delayIdx₂ τ₀ τ₁ τ₂ then matB2 n δ else 0) := rfl

/-- Entry formula for `cournotDelayMatrices`. -/
@[simp, grind =]
theorem cournotDelayMatrices_apply (n : ℕ) (a₀ b δ α q₀e q₁e : ℝ) (τ₀ τ₁ τ₂ : ℕ)
    (k : Fin (maxDelay τ₀ τ₁ τ₂ + 1)) (i j : Fin (n + 1)) :
    cournotDelayMatrices n a₀ b δ α q₀e q₁e τ₀ τ₁ τ₂ k i j =
      (if k = 0 then matAe n a₀ b δ α q₀e q₁e i j else 0) -
      (if k = delayIdx₀ τ₀ τ₁ τ₂ then matB0 n δ i j else 0) -
      (if k = delayIdx₁ τ₀ τ₁ τ₂ then matB1 n b δ α q₀e i j else 0) -
      (if k = delayIdx₂ τ₀ τ₁ τ₂ then matB2 n δ i j else 0) := by
  rw [cournotDelayMatrices_def]
  simp only [Matrix.sub_apply]
  split_ifs <;> simp

private lemma matAe_mulVec_zero (n : ℕ) (a₀ b δ α q₀e q₁e : ℝ) (v : Fin (n + 1) → ℝ) :
    (matAe n a₀ b δ α q₀e q₁e *ᵥ v) 0 =
      (1 + α * (a₀ - 2 * b * q₀e - (n : ℝ) * b * δ * q₁e)) * v 0 := by
  simp only [Matrix.mulVec, dotProduct, matAe_apply]
  rw [Finset.sum_eq_single (0 : Fin (n + 1))]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact (h (Finset.mem_univ 0)).elim

private lemma matAe_mulVec_succ (n : ℕ) (a₀ b δ α q₀e q₁e : ℝ) (v : Fin (n + 1) → ℝ)
    (j : Fin n) :
    (matAe n a₀ b δ α q₀e q₁e *ᵥ v) j.succ = 0 := by
  simp only [Matrix.mulVec, dotProduct, matAe_apply]
  exact Finset.sum_eq_zero fun k _ ↦ by simp [Fin.succ_ne_zero]

private lemma matB0_mulVec_zero (n : ℕ) (δ : ℝ) (v : Fin (n + 1) → ℝ) :
    (matB0 n δ *ᵥ v) 0 = 0 := by
  simp only [Matrix.mulVec, dotProduct, matB0_apply]
  exact Finset.sum_eq_zero fun k _ ↦ by simp

private lemma matB0_mulVec_succ (n : ℕ) (δ : ℝ) (v : Fin (n + 1) → ℝ) (j : Fin n) :
    (matB0 n δ *ᵥ v) j.succ = (δ / 2) * v 0 := by
  simp only [Matrix.mulVec, dotProduct, matB0_apply]
  rw [Finset.sum_eq_single (0 : Fin (n + 1))]
  · simp [Fin.succ_ne_zero]
  · intro k _ hk; simp [hk]
  · intro h; exact (h (Finset.mem_univ 0)).elim

private lemma matB1_mulVec_zero (n : ℕ) (b δ α q₀e : ℝ) (v : Fin (n + 1) → ℝ) :
    (matB1 n b δ α q₀e *ᵥ v) 0 = (b * α * δ * q₀e) * ∑ i : Fin n, v i.succ := by
  simp only [Matrix.mulVec, dotProduct, matB1_apply]
  rw [Fin.sum_univ_succ]
  simp [Fin.succ_ne_zero, Finset.mul_sum]

private lemma matB1_mulVec_succ (n : ℕ) (b δ α q₀e : ℝ) (v : Fin (n + 1) → ℝ) (j : Fin n) :
    (matB1 n b δ α q₀e *ᵥ v) j.succ = 0 := by
  simp only [Matrix.mulVec, dotProduct, matB1_apply]
  exact Finset.sum_eq_zero fun k _ ↦ by simp [Fin.succ_ne_zero]

private lemma matB2_mulVec_zero (n : ℕ) (δ : ℝ) (v : Fin (n + 1) → ℝ) :
    (matB2 n δ *ᵥ v) 0 = 0 := by
  simp only [Matrix.mulVec, dotProduct, matB2_apply]
  exact Finset.sum_eq_zero fun k _ ↦ by simp

private lemma matB2_mulVec_succ (n : ℕ) (δ : ℝ) (v : Fin (n + 1) → ℝ) (j : Fin n) :
    (matB2 n δ *ᵥ v) j.succ = (δ / 2) * ∑ i : Fin n, if i = j then 0 else v i.succ := by
  simp only [Matrix.mulVec, dotProduct, matB2_apply]
  rw [Fin.sum_univ_succ]
  simp only [Fin.succ_ne_zero, ne_eq, not_false_eq_true, not_true_eq_false, false_and,
    ↓reduceIte, zero_mul, zero_add, true_and, Fin.succ_inj, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

private lemma cournotDelayMatrices_mulVec (n : ℕ) (a₀ b δ α q₀e q₁e : ℝ) (τ₀ τ₁ τ₂ : ℕ)
    (k : Fin (maxDelay τ₀ τ₁ τ₂ + 1)) (v : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    (cournotDelayMatrices n a₀ b δ α q₀e q₁e τ₀ τ₁ τ₂ k *ᵥ v) i =
      (if k = 0 then (matAe n a₀ b δ α q₀e q₁e *ᵥ v) i else 0) -
      (if k = delayIdx₀ τ₀ τ₁ τ₂ then (matB0 n δ *ᵥ v) i else 0) -
      (if k = delayIdx₁ τ₀ τ₁ τ₂ then (matB1 n b δ α q₀e *ᵥ v) i else 0) -
      (if k = delayIdx₂ τ₀ τ₁ τ₂ then (matB2 n δ *ᵥ v) i else 0) := by
  have hterm : ∀ (p : Prop) [Decidable p] (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ),
      (∑ x : Fin (n + 1), (if p then M i x else 0) * v x) = if p then (M *ᵥ v) i else 0 := by
    intro p _ M
    by_cases hp : p <;> simp [hp, Matrix.mulVec, dotProduct]
  simp only [Matrix.mulVec, dotProduct, cournotDelayMatrices_apply, sub_mul, Finset.sum_sub_distrib]
  rw [hterm, hterm, hterm, hterm]
  rfl

end LinearMatrices

/-! ### 2. Fréchet derivatives of `cournotDelayStep` and `cournotMap` -/

section FrechetLinearization

/-- Continuous linear map computing the Fréchet derivative of `cournotDelayStep` at any
symmetric constant window `fun _ ↦ symmVec n q₀e q₁e`. -/
noncomputable def cournotLinearMap (n : ℕ) (a₀ b δ α q₀e q₁e : ℝ) (τ₀ τ₁ τ₂ : ℕ) :
    (Fin (maxDelay τ₀ τ₁ τ₂ + 1) → Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) where
  toFun h :=
    Fin.cases
      ((1 + α * (a₀ - 2 * b * q₀e - (n : ℝ) * b * δ * q₁e)) * h 0 0 -
        (b * α * δ * q₀e) * ∑ i : Fin n, h (delayIdx₁ τ₀ τ₁ τ₂) i.succ)
      (fun j ↦
        -(δ / 2) * h (delayIdx₀ τ₀ τ₁ τ₂) 0 -
          (δ / 2) * ∑ i : Fin n, if i = j then 0 else h (delayIdx₂ τ₀ τ₁ τ₂) i.succ)
  map_add' u v := by
    ext i
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.cases_zero, Pi.add_apply, Finset.sum_add_distrib]
      ring
    | succ j =>
      simp only [Fin.cases_succ, Pi.add_apply]
      have hsum :
          (∑ x : Fin n, if x = j then (0 : ℝ) else u (delayIdx₂ τ₀ τ₁ τ₂) x.succ +
              v (delayIdx₂ τ₀ τ₁ τ₂) x.succ) =
            ∑ x : Fin n, ((if x = j then (0 : ℝ) else u (delayIdx₂ τ₀ τ₁ τ₂) x.succ) +
              if x = j then (0 : ℝ) else v (delayIdx₂ τ₀ τ₁ τ₂) x.succ) := by
        refine Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
      rw [hsum, Finset.sum_add_distrib]
      ring
  map_smul' r u := by
    ext i
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.cases_zero, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]
      ring
    | succ j =>
      simp only [Fin.cases_succ, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      have hsum :
          (∑ x : Fin n, if x = j then (0 : ℝ) else r * u (delayIdx₂ τ₀ τ₁ τ₂) x.succ) =
            r * ∑ x : Fin n, if x = j then (0 : ℝ) else u (delayIdx₂ τ₀ τ₁ τ₂) x.succ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
      rw [hsum]
      ring
  cont := by
    refine continuous_pi fun i ↦ ?_
    cases i using Fin.cases with
    | zero => simp only [Fin.cases_zero]; fun_prop
    | succ j =>
      have hrewrite :
          (fun h : Fin (maxDelay τ₀ τ₁ τ₂ + 1) → Fin (n + 1) → ℝ ↦
            -(δ / 2) * h (delayIdx₀ τ₀ τ₁ τ₂) 0 -
              (δ / 2) * ∑ x : Fin n, if x = j then 0 else h (delayIdx₂ τ₀ τ₁ τ₂) x.succ) =
          (fun h ↦ -(δ / 2) * h (delayIdx₀ τ₀ τ₁ τ₂) 0 -
            (δ / 2) * ((∑ x : Fin n, h (delayIdx₂ τ₀ τ₁ τ₂) x.succ) -
              h (delayIdx₂ τ₀ τ₁ τ₂) j.succ)) := by
        funext h
        have hsplit : ∀ x : Fin n,
            (if x = j then (0 : ℝ) else h (delayIdx₂ τ₀ τ₁ τ₂) x.succ) =
              h (delayIdx₂ τ₀ τ₁ τ₂) x.succ -
                if x = j then h (delayIdx₂ τ₀ τ₁ τ₂) x.succ else 0 :=
          fun x ↦ by split_ifs <;> ring
        simp [hsplit, Finset.sum_sub_distrib]
      simp only [Fin.cases_succ]
      rw [hrewrite]
      fun_prop

/-- Public-firm output coordinate of `cournotLinearMap`. -/
@[simp, grind =]
theorem cournotLinearMap_zero (n : ℕ) (a₀ b δ α q₀e q₁e : ℝ) (τ₀ τ₁ τ₂ : ℕ)
    (h : Fin (maxDelay τ₀ τ₁ τ₂ + 1) → Fin (n + 1) → ℝ) :
    cournotLinearMap n a₀ b δ α q₀e q₁e τ₀ τ₁ τ₂ h 0 =
      (1 + α * (a₀ - 2 * b * q₀e - (n : ℝ) * b * δ * q₁e)) * h 0 0 -
        (b * α * δ * q₀e) * ∑ i : Fin n, h (delayIdx₁ τ₀ τ₁ τ₂) i.succ := rfl

/-- Private-firm output coordinate of `cournotLinearMap`. -/
@[simp, grind =]
theorem cournotLinearMap_succ (n : ℕ) (a₀ b δ α q₀e q₁e : ℝ) (τ₀ τ₁ τ₂ : ℕ)
    (h : Fin (maxDelay τ₀ τ₁ τ₂ + 1) → Fin (n + 1) → ℝ) (j : Fin n) :
    cournotLinearMap n a₀ b δ α q₀e q₁e τ₀ τ₁ τ₂ h j.succ =
      -(δ / 2) * h (delayIdx₀ τ₀ τ₁ τ₂) 0 -
        (δ / 2) * ∑ i : Fin n, if i = j then 0 else h (delayIdx₂ τ₀ τ₁ τ₂) i.succ := rfl

/-- Matrix-sum representation of `cournotLinearMap` via `cournotDelayMatrices`. -/
theorem cournotLinearMap_eq_sum_mulVec (n : ℕ) (a₀ b δ α q₀e q₁e : ℝ) (τ₀ τ₁ τ₂ : ℕ)
    (h : Fin (maxDelay τ₀ τ₁ τ₂ + 1) → Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    cournotLinearMap n a₀ b δ α q₀e q₁e τ₀ τ₁ τ₂ h i =
      ∑ k : Fin (maxDelay τ₀ τ₁ τ₂ + 1),
        (cournotDelayMatrices n a₀ b δ α q₀e q₁e τ₀ τ₁ τ₂ k *ᵥ h k) i := by
  simp_rw [cournotDelayMatrices_mulVec, Finset.sum_sub_distrib]
  cases i using Fin.cases with
  | zero =>
    simp [matAe_mulVec_zero, matB0_mulVec_zero, matB1_mulVec_zero, matB2_mulVec_zero]
  | succ j =>
    simp [matAe_mulVec_succ, matB0_mulVec_succ, matB1_mulVec_succ, matB2_mulVec_succ]

/-- **Fréchet derivative of `cournotDelayStep`** at any constant symmetric history window
`fun _ ↦ symmVec n q₀e q₁e`. -/
theorem hasFDerivAt_cournotDelayStep (n : ℕ) (a₀ a₁ b δ α q₀e q₁e : ℝ) (τ₀ τ₁ τ₂ : ℕ) :
    HasFDerivAt (cournotDelayStep n a₀ a₁ b δ α τ₀ τ₁ τ₂)
      (cournotLinearMap n a₀ b δ α q₀e q₁e τ₀ τ₁ τ₂) (fun _ ↦ symmVec n q₀e q₁e) := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  let K : ℝ := |α * b| * (1 + |δ| * (n : ℝ)) + 1
  have hK_pos : 0 < K := by positivity
  filter_upwards [Metric.ball_mem_nhds
    (0 : Fin (maxDelay τ₀ τ₁ τ₂ + 1) → Fin (n + 1) → ℝ) (div_pos hc hK_pos)] with h hh
  rw [mem_ball_zero_iff] at hh
  have hcoord : ∀ (k : Fin (maxDelay τ₀ τ₁ τ₂ + 1)) (i : Fin (n + 1)), |h k i| ≤ ‖h‖ :=
    fun k i ↦ by
      have h1 : |h k i| ≤ ‖h k‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (h k) i
      exact h1.trans (norm_le_pi_norm h k)
  let Sh : ℝ := ∑ i : Fin n, h (delayIdx₁ τ₀ τ₁ τ₂) i.succ
  have hrem_zero :
      (cournotDelayStep n a₀ a₁ b δ α τ₀ τ₁ τ₂ ((fun _ ↦ symmVec n q₀e q₁e) + h) -
        cournotDelayStep n a₀ a₁ b δ α τ₀ τ₁ τ₂ (fun _ ↦ symmVec n q₀e q₁e) -
        cournotLinearMap n a₀ b δ α q₀e q₁e τ₀ τ₁ τ₂ h) 0 =
        -(α * b) * h 0 0 * (h 0 0 + δ * Sh) := by
    simp only [Pi.sub_apply, cournotDelayStep_zero, Pi.add_apply, symmVec_zero, symmVec_succ,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      cournotLinearMap_zero]
    dsimp [Sh]
    ring
  have hrem_succ : ∀ j : Fin n,
      (cournotDelayStep n a₀ a₁ b δ α τ₀ τ₁ τ₂ ((fun _ ↦ symmVec n q₀e q₁e) + h) -
        cournotDelayStep n a₀ a₁ b δ α τ₀ τ₁ τ₂ (fun _ ↦ symmVec n q₀e q₁e) -
        cournotLinearMap n a₀ b δ α q₀e q₁e τ₀ τ₁ τ₂ h) j.succ = 0 := fun j ↦ by
    simp only [Pi.sub_apply, cournotDelayStep_succ, Pi.add_apply, symmVec_zero, symmVec_succ,
      cournotLinearMap_succ]
    have hsplit :
        (∑ i : Fin n, if i = j then (0 : ℝ) else q₁e + h (delayIdx₂ τ₀ τ₁ τ₂) i.succ) =
          (∑ i : Fin n, if i = j then (0 : ℝ) else q₁e) +
            ∑ i : Fin n, if i = j then (0 : ℝ) else h (delayIdx₂ τ₀ τ₁ τ₂) i.succ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
    rw [hsplit]
    ring
  have hSh : |Sh| ≤ (n : ℝ) * ‖h‖ := by
    calc |Sh| ≤ ∑ i : Fin n, |h (delayIdx₁ τ₀ τ₁ τ₂) i.succ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, ‖h‖ := Finset.sum_le_sum fun i _ ↦ hcoord _ _
      _ = (n : ℝ) * ‖h‖ := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hbound_zero : |-(α * b) * h 0 0 * (h 0 0 + δ * Sh)| ≤ K * ‖h‖ ^ 2 := by
    have h1 : |h 0 0| ≤ ‖h‖ := hcoord 0 0
    have h2 : |h 0 0 + δ * Sh| ≤ (1 + |δ| * (n : ℝ)) * ‖h‖ := by
      calc |h 0 0 + δ * Sh| ≤ |h 0 0| + |δ * Sh| := abs_add_le _ _
        _ = |h 0 0| + |δ| * |Sh| := by rw [abs_mul]
        _ ≤ ‖h‖ + |δ| * ((n : ℝ) * ‖h‖) := by gcongr
        _ = (1 + |δ| * (n : ℝ)) * ‖h‖ := by ring
    have hK_le : |α * b| * (1 + |δ| * (n : ℝ)) ≤ K := by dsimp [K]; linarith
    calc |-(α * b) * h 0 0 * (h 0 0 + δ * Sh)|
        = |α * b| * (|h 0 0| * |h 0 0 + δ * Sh|) := by rw [abs_mul, abs_mul, abs_neg]; ring
      _ ≤ |α * b| * (‖h‖ * ((1 + |δ| * (n : ℝ)) * ‖h‖)) := by gcongr
      _ = (|α * b| * (1 + |δ| * (n : ℝ))) * ‖h‖ ^ 2 := by ring
      _ ≤ K * ‖h‖ ^ 2 := mul_le_mul_of_nonneg_right hK_le (sq_nonneg _)
  have hKnorm : K * ‖h‖ ≤ c := by
    have : ‖h‖ * K ≤ c := (lt_div_iff₀ hK_pos).mp hh |>.le
    linarith
  have hnorm_rem :
      ‖cournotDelayStep n a₀ a₁ b δ α τ₀ τ₁ τ₂ ((fun _ ↦ symmVec n q₀e q₁e) + h) -
        cournotDelayStep n a₀ a₁ b δ α τ₀ τ₁ τ₂ (fun _ ↦ symmVec n q₀e q₁e) -
        cournotLinearMap n a₀ b δ α q₀e q₁e τ₀ τ₁ τ₂ h‖ ≤ c * ‖h‖ := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hc.le (norm_nonneg h))).mpr fun i ↦ ?_
    cases i using Fin.cases with
    | zero =>
      rw [Real.norm_eq_abs, hrem_zero]
      calc |-(α * b) * h 0 0 * (h 0 0 + δ * Sh)| ≤ K * ‖h‖ ^ 2 := hbound_zero
        _ = (K * ‖h‖) * ‖h‖ := by ring
        _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hKnorm (norm_nonneg h)
    | succ j =>
      rw [Real.norm_eq_abs, hrem_succ j, abs_zero]
      exact mul_nonneg hc.le (norm_nonneg h)
  exact hnorm_rem

/-- **Fréchet derivative of the lifted state-space map `cournotMap`** at any constant symmetric
delay state `constDelayState (maxDelay τ₀ τ₁ τ₂) (symmVec n q₀e q₁e)`. -/
theorem hasFDerivAt_cournotMap (n : ℕ) (a₀ a₁ b δ α q₀e q₁e : ℝ) (τ₀ τ₁ τ₂ : ℕ) :
    HasFDerivAt (cournotMap n a₀ a₁ b δ α τ₀ τ₁ τ₂)
      (Matrix.mulVecLin
        (Matrix.delayCompanionMatrix
          (cournotDelayMatrices n a₀ b δ α q₀e q₁e τ₀ τ₁ τ₂))).toContinuousLinearMap
      (constDelayState (maxDelay τ₀ τ₁ τ₂) (symmVec n q₀e q₁e)) := by
  rw [cournotMap_def]
  exact Dynamics.hasFDerivAt_delayStateStep
    (hasFDerivAt_cournotDelayStep n a₀ a₁ b δ α q₀e q₁e τ₀ τ₁ τ₂)
    (cournotLinearMap_eq_sum_mulVec n a₀ b δ α q₀e q₁e τ₀ τ₁ τ₂)

end FrechetLinearization

/-! ### 3. Characteristic determinants (`ec.char.general`, `ec.char.gen.`, `ec.char.Eplus`) -/

section CharacteristicEquations

private lemma sum_zpow_ite_eq {m : ℕ} (idx : Fin (m + 1)) (lam : ℂ) (x : ℝ) :
    (∑ k : Fin (m + 1), lam ^ (-(k.1 : ℤ)) * (if k = idx then (x : ℂ) else 0)) =
      (x : ℂ) * lam ^ (-(idx.1 : ℤ)) := by
  rw [Finset.sum_eq_single idx]
  · simp [mul_comm]
  · intro k _ hk; simp [hk]
  · intro h; exact (h (Finset.mem_univ idx)).elim

private lemma zpow_neg_add_zpow_neg (lam : ℂ) (a b : ℕ) :
    lam ^ (-(a : ℤ)) * lam ^ (-(b : ℤ)) = lam ^ (-((a + b : ℕ) : ℤ)) := by
  by_cases h0 : lam = 0
  · subst h0
    cases a with
    | zero =>
      cases b with
      | zero => simp
      | succ b => simp
    | succ a =>
      cases b with
      | zero => simp
      | succ b =>
        rw [zero_zpow _ (by omega), zero_zpow _ (by omega), zero_zpow _ (by omega), zero_mul]
  · rw [← zpow_add₀ h0]
    congr 1
    push_cast
    ring

/-- Identification of the $\mathcal{Z}$-transform pencil of `cournotDelayMatrices` with
`cournotPencilMatrix`. -/
theorem zTransformPencil_cournotDelayMatrices_eq (n : ℕ) (a₀ b δ α q₀e q₁e : ℝ) (τ₀ τ₁ τ₂ : ℕ)
    (lam : ℂ) :
    Matrix.zTransformPencil (cournotDelayMatrices n a₀ b δ α q₀e q₁e τ₀ τ₁ τ₂) lam =
      cournotPencilMatrix n
        ((1 + α * (a₀ - 2 * b * q₀e - (n : ℝ) * b * δ * q₁e) : ℝ) : ℂ)
        (((δ / 2 : ℝ) : ℂ) * lam ^ (-(τ₀ : ℤ)))
        (((b * α * δ * q₀e : ℝ) : ℂ) * lam ^ (-(τ₁ : ℤ)))
        (((δ / 2 : ℝ) : ℂ) * lam ^ (-(τ₂ : ℤ)))
        lam := by
  ext i j
  rw [Matrix.zTransformPencil_apply, cournotPencilMatrix_apply]
  have hsum :
      (∑ k : Fin (maxDelay τ₀ τ₁ τ₂ + 1),
          lam ^ (-(k.1 : ℤ)) *
            ((cournotDelayMatrices n a₀ b δ α q₀e q₁e τ₀ τ₁ τ₂ k i j : ℝ) : ℂ)) =
        (if i = 0 ∧ j = 0 then
          ((1 + α * (a₀ - 2 * b * q₀e - (n : ℝ) * b * δ * q₁e) : ℝ) : ℂ) else 0) -
        (if i ≠ 0 ∧ j = 0 then ((δ / 2 : ℝ) : ℂ) * lam ^ (-(τ₀ : ℤ)) else 0) -
        (if i = 0 ∧ j ≠ 0 then ((b * α * δ * q₀e : ℝ) : ℂ) * lam ^ (-(τ₁ : ℤ)) else 0) -
        (if i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j then ((δ / 2 : ℝ) : ℂ) * lam ^ (-(τ₂ : ℤ)) else 0) := by
    have hsplit : ∀ k : Fin (maxDelay τ₀ τ₁ τ₂ + 1),
        lam ^ (-(k.1 : ℤ)) *
            ((cournotDelayMatrices n a₀ b δ α q₀e q₁e τ₀ τ₁ τ₂ k i j : ℝ) : ℂ) =
          (lam ^ (-(k.1 : ℤ)) * (if k = 0 then (matAe n a₀ b δ α q₀e q₁e i j : ℂ) else 0)) -
          (lam ^ (-(k.1 : ℤ)) *
            (if k = delayIdx₀ τ₀ τ₁ τ₂ then (matB0 n δ i j : ℂ) else 0)) -
          (lam ^ (-(k.1 : ℤ)) *
            (if k = delayIdx₁ τ₀ τ₁ τ₂ then (matB1 n b δ α q₀e i j : ℂ) else 0)) -
          (lam ^ (-(k.1 : ℤ)) *
            (if k = delayIdx₂ τ₀ τ₁ τ₂ then (matB2 n δ i j : ℂ) else 0)) := fun k ↦ by
      rw [cournotDelayMatrices_apply]
      push_cast
      split_ifs <;> simp <;> ring
    simp_rw [hsplit, Finset.sum_sub_distrib]
    have h0 :
        (∑ k : Fin (maxDelay τ₀ τ₁ τ₂ + 1),
            lam ^ (-(k.1 : ℤ)) * (if k = 0 then (matAe n a₀ b δ α q₀e q₁e i j : ℂ) else 0)) =
          if i = 0 ∧ j = 0 then
            ((1 + α * (a₀ - 2 * b * q₀e - (n : ℝ) * b * δ * q₁e) : ℝ) : ℂ) else 0 := by
      rw [Finset.sum_eq_single (0 : Fin (maxDelay τ₀ τ₁ τ₂ + 1))]
      · simp only [↓reduceIte, Fin.val_zero, CharP.cast_eq_zero, neg_zero, zpow_zero, one_mul,
          matAe_apply]
        split_ifs <;> simp
      · intro k _ hk; simp [hk]
      · intro h; exact (h (Finset.mem_univ 0)).elim
    have hd0 :
        (∑ k : Fin (maxDelay τ₀ τ₁ τ₂ + 1),
            lam ^ (-(k.1 : ℤ)) * (if k = delayIdx₀ τ₀ τ₁ τ₂ then (matB0 n δ i j : ℂ) else 0)) =
          if i ≠ 0 ∧ j = 0 then ((δ / 2 : ℝ) : ℂ) * lam ^ (-(τ₀ : ℤ)) else 0 := by
      have hs :
          (∑ k : Fin (maxDelay τ₀ τ₁ τ₂ + 1),
              lam ^ (-(k.1 : ℤ)) *
                (if k = delayIdx₀ τ₀ τ₁ τ₂ then ((matB0 n δ i j : ℝ) : ℂ) else 0)) =
            ((matB0 n δ i j : ℝ) : ℂ) * lam ^ (-((delayIdx₀ τ₀ τ₁ τ₂).1 : ℤ)) :=
        sum_zpow_ite_eq (delayIdx₀ τ₀ τ₁ τ₂) lam _
      rw [hs, delayIdx₀_val, matB0_apply]
      split_ifs <;> simp
    have hd1 :
        (∑ k : Fin (maxDelay τ₀ τ₁ τ₂ + 1),
            lam ^ (-(k.1 : ℤ)) *
              (if k = delayIdx₁ τ₀ τ₁ τ₂ then (matB1 n b δ α q₀e i j : ℂ) else 0)) =
          if i = 0 ∧ j ≠ 0 then ((b * α * δ * q₀e : ℝ) : ℂ) * lam ^ (-(τ₁ : ℤ)) else 0 := by
      have hs :
          (∑ k : Fin (maxDelay τ₀ τ₁ τ₂ + 1),
              lam ^ (-(k.1 : ℤ)) *
                (if k = delayIdx₁ τ₀ τ₁ τ₂ then ((matB1 n b δ α q₀e i j : ℝ) : ℂ) else 0)) =
            ((matB1 n b δ α q₀e i j : ℝ) : ℂ) * lam ^ (-((delayIdx₁ τ₀ τ₁ τ₂).1 : ℤ)) :=
        sum_zpow_ite_eq (delayIdx₁ τ₀ τ₁ τ₂) lam _
      rw [hs, delayIdx₁_val, matB1_apply]
      split_ifs <;> simp
    have hd2 :
        (∑ k : Fin (maxDelay τ₀ τ₁ τ₂ + 1),
            lam ^ (-(k.1 : ℤ)) * (if k = delayIdx₂ τ₀ τ₁ τ₂ then (matB2 n δ i j : ℂ) else 0)) =
          if i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j then ((δ / 2 : ℝ) : ℂ) * lam ^ (-(τ₂ : ℤ)) else 0 := by
      have hs :
          (∑ k : Fin (maxDelay τ₀ τ₁ τ₂ + 1),
              lam ^ (-(k.1 : ℤ)) *
                (if k = delayIdx₂ τ₀ τ₁ τ₂ then ((matB2 n δ i j : ℝ) : ℂ) else 0)) =
            ((matB2 n δ i j : ℝ) : ℂ) * lam ^ (-((delayIdx₂ τ₀ τ₁ τ₂).1 : ℤ)) :=
        sum_zpow_ite_eq (delayIdx₂ τ₀ τ₁ τ₂) lam _
      rw [hs, delayIdx₂_val, matB2_apply]
      split_ifs <;> simp
    rw [h0, hd0, hd1, hd2]
  rw [hsum]
  rcases eq_or_ne i 0 with rfl | hi
  · rcases eq_or_ne j 0 with rfl | hj
    · simp
    · simp [hj, Ne.symm hj]
  · rcases eq_or_ne j 0 with rfl | hj
    · simp [hi]
    · by_cases hij : i = j
      · subst hij; simp [hi]
      · simp [hi, hj, hij]

/-- **General characteristic determinant `\eqref{ec.char.general}`** at any symmetric point
`symmVec n q₀e q₁e` for `1 ≤ n`. -/
theorem zTransformPencil_cournotDelayMatrices_det {n : ℕ} (hn : 1 ≤ n)
    (a₀ b δ α q₀e q₁e : ℝ) (τ₀ τ₁ τ₂ : ℕ) (lam : ℂ) :
    (Matrix.zTransformPencil (cournotDelayMatrices n a₀ b δ α q₀e q₁e τ₀ τ₁ τ₂) lam).det =
      (-1) ^ n * (lam - ((δ / 2 : ℝ) : ℂ) * lam ^ (-(τ₂ : ℤ))) ^ (n - 1) *
        ((n : ℂ) * ((b : ℂ) * (α : ℂ) * (q₀e : ℂ)) * (((δ ^ 2 / 2 : ℝ) : ℂ)) *
            lam ^ (-((τ₀ + τ₁ : ℕ) : ℤ)) -
          (lam - ((1 + α * (a₀ - 2 * b * q₀e - (n : ℝ) * b * δ * q₁e) : ℝ) : ℂ)) *
            (lam + ((n : ℂ) - 1) * ((δ / 2 : ℝ) : ℂ) * lam ^ (-(τ₂ : ℤ)))) := by
  rw [zTransformPencil_cournotDelayMatrices_eq, det_cournotPencilMatrix hn]
  have hzpow := zpow_neg_add_zpow_neg lam τ₀ τ₁
  have hcoupl :
      (n : ℂ) * (((δ / 2 : ℝ) : ℂ) * lam ^ (-(τ₀ : ℤ))) *
          (((b * α * δ * q₀e : ℝ) : ℂ) * lam ^ (-(τ₁ : ℤ))) =
        (n : ℂ) * ((b : ℂ) * (α : ℂ) * (q₀e : ℂ)) * (((δ ^ 2 / 2 : ℝ) : ℂ)) *
          lam ^ (-((τ₀ + τ₁ : ℕ) : ℤ)) := by
    calc (n : ℂ) * (((δ / 2 : ℝ) : ℂ) * lam ^ (-(τ₀ : ℤ))) *
            (((b * α * δ * q₀e : ℝ) : ℂ) * lam ^ (-(τ₁ : ℤ)))
        = (n : ℂ) * ((b : ℂ) * (α : ℂ) * (q₀e : ℂ)) * (((δ : ℂ) ^ 2 / 2)) *
            (lam ^ (-(τ₀ : ℤ)) * lam ^ (-(τ₁ : ℤ))) := by push_cast; ring
      _ = (n : ℂ) * ((b : ℂ) * (α : ℂ) * (q₀e : ℂ)) * (((δ ^ 2 / 2 : ℝ) : ℂ)) *
            lam ^ (-((τ₀ + τ₁ : ℕ) : ℤ)) := by rw [hzpow]; push_cast; ring
  rw [hcoupl]
  ring_nf

/-- Delay Jacobian matrix family at the boundary equilibrium `E₀`. -/
noncomputable def cournotE0Matrices (n : ℕ) (a₀ a₁ b δ α : ℝ) (τ₀ τ₁ τ₂ : ℕ) :
    Fin (maxDelay τ₀ τ₁ τ₂ + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  cournotDelayMatrices n a₀ b δ α 0 (qPrivBoundary n a₁ b δ) τ₀ τ₁ τ₂

/-- Definitional unfolding of `cournotE0Matrices`. -/
theorem cournotE0Matrices_def (n : ℕ) (a₀ a₁ b δ α : ℝ) (τ₀ τ₁ τ₂ : ℕ) :
    cournotE0Matrices n a₀ a₁ b δ α τ₀ τ₁ τ₂ =
      cournotDelayMatrices n a₀ b δ α 0 (qPrivBoundary n a₁ b δ) τ₀ τ₁ τ₂ := rfl

/-- Unstable real eigenvalue
`λ₁ = 1 + α * (((2 + (n - 1) * δ) * a₀ - n * δ * a₁) / (2 + (n - 1) * δ))`
of the linearization at `E₀` (note the missing factor `α` in the displayed text of Section 3.1). -/
noncomputable def boundaryUnstableEig (n : ℕ) (a₀ a₁ δ α : ℝ) : ℝ :=
  1 + α * (((2 + ((n : ℝ) - 1) * δ) * a₀ - (n : ℝ) * δ * a₁) / (2 + ((n : ℝ) - 1) * δ))

/-- Definitional unfolding of `boundaryUnstableEig`. -/
theorem boundaryUnstableEig_def (n : ℕ) (a₀ a₁ δ α : ℝ) :
    boundaryUnstableEig n a₀ a₁ δ α =
      1 + α * (((2 + ((n : ℝ) - 1) * δ) * a₀ - (n : ℝ) * δ * a₁) / (2 + ((n : ℝ) - 1) * δ)) :=
  rfl

/-- Under `1 ≤ n`, `0 ≤ δ`, `0 < α`, and `(A.1)`, `1 < boundaryUnstableEig n a₀ a₁ δ α`. -/
theorem one_lt_boundaryUnstableEig {n : ℕ} (hn : 1 ≤ n) {a₀ a₁ δ α : ℝ}
    (hδ0 : 0 ≤ δ) (hα : 0 < α) (hA1 : CondA1 n a₀ a₁ δ) :
    1 < boundaryUnstableEig n a₀ a₁ δ α := by
  have hn' : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hden : 0 < 2 + ((n : ℝ) - 1) * δ := by
    have : 0 ≤ ((n : ℝ) - 1) * δ := mul_nonneg (sub_nonneg.mpr hn') hδ0
    linarith
  have hnum : 0 < (2 + ((n : ℝ) - 1) * δ) * a₀ - (n : ℝ) * δ * a₁ :=
    sub_pos.mpr (condA1_iff.mp hA1)
  rw [boundaryUnstableEig_def]
  linarith [mul_pos hα (div_pos hnum hden)]

/-- **Characteristic determinant `\eqref{ec.char.gen.}`** at the boundary equilibrium `E₀`. -/
theorem zTransformPencil_E0_det {n : ℕ} (hn : 1 ≤ n) {a₀ a₁ b δ α : ℝ}
    (hb : 0 < b) (hδ0 : 0 ≤ δ) (τ₀ τ₁ τ₂ : ℕ) (lam : ℂ) :
    (Matrix.zTransformPencil (cournotE0Matrices n a₀ a₁ b δ α τ₀ τ₁ τ₂) lam).det =
      (-1) ^ (n + 1) * (lam - ((δ / 2 : ℝ) : ℂ) * lam ^ (-(τ₂ : ℤ))) ^ (n - 1) *
        (lam - (boundaryUnstableEig n a₀ a₁ δ α : ℂ)) *
        (lam + ((n : ℂ) - 1) * ((δ / 2 : ℝ) : ℂ) * lam ^ (-(τ₂ : ℤ))) := by
  have hn' : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hden : 2 + ((n : ℝ) - 1) * δ ≠ 0 := by
    have : 0 ≤ ((n : ℝ) - 1) * δ := mul_nonneg (sub_nonneg.mpr hn') hδ0
    linarith
  have hdiag :
      1 + α * (a₀ - 2 * b * 0 - (n : ℝ) * b * δ * qPrivBoundary n a₁ b δ) =
        boundaryUnstableEig n a₀ a₁ δ α := by
    rw [qPrivBoundary_def, boundaryUnstableEig_def]
    field_simp [hb.ne', hden]
    ring
  rw [cournotE0Matrices_def, zTransformPencil_cournotDelayMatrices_det hn, hdiag]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
  rw [pow_succ']
  ring

/-- Delay Jacobian matrix family at the positive equilibrium `E_+`. -/
noncomputable def cournotEPlusMatrices (n : ℕ) (a₀ a₁ b δ α : ℝ) (τ₀ τ₁ τ₂ : ℕ) :
    Fin (maxDelay τ₀ τ₁ τ₂ + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  cournotDelayMatrices n a₀ b δ α (q0Star n a₀ a₁ b δ) (q1Star n a₀ a₁ b δ) τ₀ τ₁ τ₂

/-- Definitional unfolding of `cournotEPlusMatrices`. -/
theorem cournotEPlusMatrices_def (n : ℕ) (a₀ a₁ b δ α : ℝ) (τ₀ τ₁ τ₂ : ℕ) :
    cournotEPlusMatrices n a₀ a₁ b δ α τ₀ τ₁ τ₂ =
      cournotDelayMatrices n a₀ b δ α (q0Star n a₀ a₁ b δ) (q1Star n a₀ a₁ b δ) τ₀ τ₁ τ₂ := rfl

/-- **Characteristic determinant `\eqref{ec.char.Eplus}`** at the positive equilibrium `E_+`. -/
theorem zTransformPencil_EPlus_det {n : ℕ} (hn : 1 ≤ n) {a₀ a₁ b δ : ℝ}
    (hb : 0 < b) (hδ0 : 0 < δ) (hδ1 : δ < 1) (α : ℝ) (τ₀ τ₁ τ₂ : ℕ) (lam : ℂ) :
    (Matrix.zTransformPencil (cournotEPlusMatrices n a₀ a₁ b δ α τ₀ τ₁ τ₂) lam).det =
      (-1) ^ n * (lam - ((δ / 2 : ℝ) : ℂ) * lam ^ (-(τ₂ : ℤ))) ^ (n - 1) *
        reducedCharVal (eps0 n δ) (eps1 n a₀ a₁ δ α) (eps2 n δ) τ₀ τ₁ τ₂ lam := by
  have hden : cournotDenom n δ ≠ 0 := (cournotDenom_pos hn hδ0 hδ1).ne'
  have hdiag :
      1 + α * (a₀ - 2 * b * q0Star n a₀ a₁ b δ - (n : ℝ) * b * δ * q1Star n a₀ a₁ b δ) =
        -eps1 n a₀ a₁ δ α := by
    rw [q0Star_def, q1Star_def, eps1_def]
    field_simp [hb.ne', hden]
    rw [cournotDenom_def]
    ring
  have hcoupl :
      (n : ℝ) * (b * α * q0Star n a₀ a₁ b δ) * (δ ^ 2 / 2) =
        eps0 n δ * (eps1 n a₀ a₁ δ α + 1) := by
    rw [q0Star_def, eps0_def, eps1_def]
    field_simp [hb.ne', hden]
    ring
  rw [cournotEPlusMatrices_def, zTransformPencil_cournotDelayMatrices_det hn, hdiag]
  have hcouplC :
      (n : ℂ) * ((b : ℂ) * (α : ℂ) * (q0Star n a₀ a₁ b δ : ℂ)) * (((δ ^ 2 / 2 : ℝ) : ℂ)) =
        ((eps0 n δ : ℝ) : ℂ) * (((eps1 n a₀ a₁ δ α : ℝ) : ℂ) + 1) := by
    have hcast := congrArg (fun r : ℝ ↦ (r : ℂ)) hcoupl
    push_cast at hcast ⊢
    exact hcast
  have heps2C :
      ((n : ℂ) - 1) * ((δ / 2 : ℝ) : ℂ) = ((eps2 n δ : ℝ) : ℂ) := by
    rw [eps2_def]
    push_cast
    ring
  rw [hcouplC, heps2C, reducedCharVal_def]
  push_cast
  ring

private lemma unit_disk_sub_half_delta_ne_zero {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (τ₂ : ℕ) {lam : ℂ} (hlam : 1 ≤ ‖lam‖) :
    lam - ((δ / 2 : ℝ) : ℂ) * lam ^ (-(τ₂ : ℤ)) ≠ 0 := by
  intro h0
  have heq := congrArg norm (sub_eq_zero.mp h0)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_zpow, zpow_neg,
    zpow_natCast] at heq
  have hinv : (‖lam‖ ^ τ₂)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hlam)
  have hmul : (δ / 2) * (‖lam‖ ^ τ₂)⁻¹ ≤ δ / 2 := mul_le_of_le_one_right (by linarith) hinv
  linarith

/-- **Schur stability equivalence at `E_+`**: for `1 ≤ n`, `0 < b`, and `0 < δ < 1`, the delay
companion matrix at `E_+` is Schur stable if and only if `reducedCharVal` has no complex root with
`1 ≤ ‖lam‖`. -/
theorem isSchurStable_cournotEPlus_iff {n : ℕ} (hn : 1 ≤ n) {a₀ a₁ b δ : ℝ}
    (hb : 0 < b) (hδ0 : 0 < δ) (hδ1 : δ < 1) (α : ℝ) (τ₀ τ₁ τ₂ : ℕ) :
    (Matrix.delayCompanionMatrix (cournotEPlusMatrices n a₀ a₁ b δ α τ₀ τ₁ τ₂)).IsSchurStable ↔
      ∀ lam : ℂ, 1 ≤ ‖lam‖ →
        reducedCharVal (eps0 n δ) (eps1 n a₀ a₁ δ α) (eps2 n δ) τ₀ τ₁ τ₂ lam ≠ 0 := by
  rw [Matrix.isSchurStable_delayCompanionMatrix_iff]
  refine forall₂_congr fun lam hlam ↦ ?_
  rw [zTransformPencil_EPlus_det hn hb hδ0 hδ1 α τ₀ τ₁ τ₂ lam]
  have hfac1 : (-1 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have hfac2 : (lam - ((δ / 2 : ℝ) : ℂ) * lam ^ (-(τ₂ : ℤ))) ^ (n - 1) ≠ 0 :=
    pow_ne_zero _ (unit_disk_sub_half_delta_ne_zero hδ0.le hδ1 τ₂ hlam)
  have hprod : (-1 : ℂ) ^ n * (lam - ((δ / 2 : ℝ) : ℂ) * lam ^ (-(τ₂ : ℤ))) ^ (n - 1) ≠ 0 :=
    mul_ne_zero hfac1 hfac2
  rw [mul_ne_zero_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hprod, h⟩⟩

end CharacteristicEquations

/-! ### 4. Linearization of the private-only model (`\eqref{ec.char.without.public.firm}`) -/

section PrivateOnlyLinearization

/-- Lag-`τ₂` Jacobian matrix for the private-only model `\eqref{system.without.public.firm}`:
diagonal entries `0`, off-diagonal entries `-(δ / 2)`. -/
noncomputable def privateDelayMat (n : ℕ) (δ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else -(δ / 2)

/-- Definitional unfolding of `privateDelayMat`. -/
theorem privateDelayMat_def (n : ℕ) (δ : ℝ) :
    privateDelayMat n δ = Matrix.of fun i j ↦ if i = j then 0 else -(δ / 2) := rfl

/-- Entry formula for `privateDelayMat`. -/
@[simp, grind =]
theorem privateDelayMat_apply (n : ℕ) (δ : ℝ) (i j : Fin n) :
    privateDelayMat n δ i j = if i = j then 0 else -(δ / 2) := rfl

/-- `(τ₂ + 1)`-lag matrix family for `\eqref{system.without.public.firm}`. -/
noncomputable def privateDelayMatrices (n : ℕ) (δ : ℝ) (τ₂ : ℕ) :
    Fin (τ₂ + 1) → Matrix (Fin n) (Fin n) ℝ :=
  fun k ↦ if k = ⟨τ₂, Nat.lt_succ_self τ₂⟩ then privateDelayMat n δ else 0

/-- Definitional unfolding of `privateDelayMatrices`. -/
theorem privateDelayMatrices_def (n : ℕ) (δ : ℝ) (τ₂ : ℕ) (k : Fin (τ₂ + 1)) :
    privateDelayMatrices n δ τ₂ k =
      if k = ⟨τ₂, Nat.lt_succ_self τ₂⟩ then privateDelayMat n δ else 0 := rfl

/-- Entry formula for `privateDelayMatrices`. -/
@[simp, grind =]
theorem privateDelayMatrices_apply (n : ℕ) (δ : ℝ) (τ₂ : ℕ) (k : Fin (τ₂ + 1)) (i j : Fin n) :
    privateDelayMatrices n δ τ₂ k i j =
      if k = ⟨τ₂, Nat.lt_succ_self τ₂⟩ then privateDelayMat n δ i j else 0 := by
  rw [privateDelayMatrices_def]
  split_ifs <;> rfl

/-- Continuous linear derivative map of `privateDelayStep`. -/
noncomputable def privateLinearMap (n : ℕ) (δ : ℝ) (τ₂ : ℕ) :
    (Fin (τ₂ + 1) → Fin n → ℝ) →L[ℝ] (Fin n → ℝ) where
  toFun h j := -(δ / 2) * ∑ i : Fin n, if i = j then 0 else h ⟨τ₂, Nat.lt_succ_self τ₂⟩ i
  map_add' u v := by
    ext j
    simp only [Pi.add_apply]
    have hsum :
        (∑ i : Fin n, if i = j then (0 : ℝ) else u ⟨τ₂, Nat.lt_succ_self τ₂⟩ i +
            v ⟨τ₂, Nat.lt_succ_self τ₂⟩ i) =
          ∑ i : Fin n, ((if i = j then (0 : ℝ) else u ⟨τ₂, Nat.lt_succ_self τ₂⟩ i) +
            if i = j then (0 : ℝ) else v ⟨τ₂, Nat.lt_succ_self τ₂⟩ i) := by
      refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
    rw [hsum, Finset.sum_add_distrib]
    ring
  map_smul' r u := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have hsum :
        (∑ i : Fin n, if i = j then (0 : ℝ) else r * u ⟨τ₂, Nat.lt_succ_self τ₂⟩ i) =
          r * ∑ i : Fin n, if i = j then (0 : ℝ) else u ⟨τ₂, Nat.lt_succ_self τ₂⟩ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
    rw [hsum]
    ring
  cont := by
    refine continuous_pi fun j ↦ ?_
    have hrewrite :
        (fun h : Fin (τ₂ + 1) → Fin n → ℝ ↦
          -(δ / 2) * ∑ i : Fin n, if i = j then 0 else h ⟨τ₂, Nat.lt_succ_self τ₂⟩ i) =
        (fun h ↦ -(δ / 2) * ((∑ i : Fin n, h ⟨τ₂, Nat.lt_succ_self τ₂⟩ i) -
          h ⟨τ₂, Nat.lt_succ_self τ₂⟩ j)) := by
      funext h
      have hsplit : ∀ i : Fin n,
          (if i = j then (0 : ℝ) else h ⟨τ₂, Nat.lt_succ_self τ₂⟩ i) =
            h ⟨τ₂, Nat.lt_succ_self τ₂⟩ i -
              if i = j then h ⟨τ₂, Nat.lt_succ_self τ₂⟩ i else 0 :=
        fun i ↦ by split_ifs <;> ring
      simp [hsplit, Finset.sum_sub_distrib]
    rw [hrewrite]
    fun_prop

/-- Evaluation formula for `privateLinearMap`. -/
@[simp, grind =]
theorem privateLinearMap_apply (n : ℕ) (δ : ℝ) (τ₂ : ℕ)
    (h : Fin (τ₂ + 1) → Fin n → ℝ) (j : Fin n) :
    privateLinearMap n δ τ₂ h j =
      -(δ / 2) * ∑ i : Fin n, if i = j then 0 else h ⟨τ₂, Nat.lt_succ_self τ₂⟩ i := rfl

private lemma privateLinearMap_eq_sum_mulVec (n : ℕ) (δ : ℝ) (τ₂ : ℕ)
    (h : Fin (τ₂ + 1) → Fin n → ℝ) (j : Fin n) :
    privateLinearMap n δ τ₂ h j =
      ∑ k : Fin (τ₂ + 1), (privateDelayMatrices n δ τ₂ k *ᵥ h k) j := by
  rw [Finset.sum_eq_single ⟨τ₂, Nat.lt_succ_self τ₂⟩]
  · simp only [privateLinearMap_apply, privateDelayMatrices_def, ↓reduceIte, Matrix.mulVec,
      dotProduct, privateDelayMat_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  · intro k _ hk; simp [privateDelayMatrices_def, hk]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Exact global Fréchet derivative of `privateDelayStep`. -/
theorem hasFDerivAt_privateDelayStep (n : ℕ) (a₁ b δ : ℝ) (τ₂ : ℕ)
    (h₀ : Fin (τ₂ + 1) → Fin n → ℝ) :
    HasFDerivAt (privateDelayStep n a₁ b δ τ₂) (privateLinearMap n δ τ₂) h₀ := by
  have heq :
      privateDelayStep n a₁ b δ τ₂ =
        fun h j ↦ a₁ / (2 * b) + privateLinearMap n δ τ₂ h j := by
    ext h j
    simp [privateDelayStep_apply, privateLinearMap_apply]
    ring
  rw [heq]
  exact (privateLinearMap n δ τ₂).hasFDerivAt.const_add (fun _ : Fin n ↦ a₁ / (2 * b))

/-- Exact global Fréchet derivative of `privateMap`. -/
theorem hasFDerivAt_privateMap (n : ℕ) (a₁ b δ : ℝ) (τ₂ : ℕ)
    (x : Fin (τ₂ + 1) × Fin n → ℝ) :
    HasFDerivAt (privateMap n a₁ b δ τ₂)
      (Matrix.mulVecLin
        (Matrix.delayCompanionMatrix (privateDelayMatrices n δ τ₂))).toContinuousLinearMap
      x := by
  rw [privateMap_def]
  exact Dynamics.hasFDerivAt_delayStateStep
    (hasFDerivAt_privateDelayStep n a₁ b δ τ₂ (delayWindow x))
    (privateLinearMap_eq_sum_mulVec n δ τ₂)

/-- Identification of `Matrix.zTransformPencil (privateDelayMatrices n δ τ₂) lam` with
`privatePencilMatrix`. -/
theorem zTransformPencil_privateDelayMatrices_eq (n : ℕ) (δ : ℝ) (τ₂ : ℕ) (lam : ℂ) :
    Matrix.zTransformPencil (privateDelayMatrices n δ τ₂) lam =
      privatePencilMatrix n (((δ / 2 : ℝ) : ℂ) * lam ^ (-(τ₂ : ℤ))) lam := by
  ext i j
  rw [Matrix.zTransformPencil_apply, privatePencilMatrix_apply]
  have hsum :
      (∑ k : Fin (τ₂ + 1),
          lam ^ (-(k.1 : ℤ)) * ((privateDelayMatrices n δ τ₂ k i j : ℝ) : ℂ)) =
        (if i = j then 0 else -(((δ / 2 : ℝ) : ℂ) * lam ^ (-(τ₂ : ℤ)))) := by
    rw [Finset.sum_eq_single ⟨τ₂, Nat.lt_succ_self τ₂⟩]
    · simp only [privateDelayMatrices_apply, ↓reduceIte, privateDelayMat_apply]
      split_ifs <;> simp [mul_comm]
    · intro k _ hk; simp [privateDelayMatrices_apply, hk]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [hsum]
  split_ifs <;> simp

/-- **Characteristic determinant `\eqref{ec.char.without.public.firm}`** for the private-only
model without the public firm (`1 ≤ n`). -/
theorem zTransformPencil_privateDelayMatrices_det {n : ℕ} (hn : 1 ≤ n)
    (δ : ℝ) (τ₂ : ℕ) (lam : ℂ) :
    (Matrix.zTransformPencil (privateDelayMatrices n δ τ₂) lam).det =
      (-1) ^ n * (lam - ((δ / 2 : ℝ) : ℂ) * lam ^ (-(τ₂ : ℤ))) ^ (n - 1) *
        (lam + ((n : ℂ) - 1) * ((δ / 2 : ℝ) : ℂ) * lam ^ (-(τ₂ : ℤ))) := by
  rw [zTransformPencil_privateDelayMatrices_eq, det_privatePencilMatrix hn]
  ring_nf

/-- **Schur stability equivalence for the private-only model `\eqref{system.without.public.firm}`**:
under `1 ≤ n` and `0 ≤ δ < 1`, the companion matrix of `privateDelayMatrices` is Schur stable if
and only if `eps2 n δ < 1`. -/
theorem isSchurStable_privateDelayCompanion_iff {n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (τ₂ : ℕ) :
    (Matrix.delayCompanionMatrix (privateDelayMatrices n δ τ₂)).IsSchurStable ↔ eps2 n δ < 1 := by
  rw [Matrix.isSchurStable_delayCompanionMatrix_iff]
  constructor
  · intro hno
    by_contra! hge
    let e2 : ℝ := eps2 n δ
    let f : ℝ → ℝ := fun t ↦ t ^ (τ₂ + 1) - e2
    have hf_cont : Continuous f := by fun_prop
    have hf1 : f 1 ≤ 0 := by dsimp [f]; rw [one_pow]; linarith
    have hpow_ge : 1 + e2 ≤ (e2 + 1) ^ (τ₂ + 1) := by
      have hbern := one_add_mul_le_pow (by linarith [eps2_nonneg hn hδ0] : (-2 : ℝ) ≤ e2) (τ₂ + 1)
      have hcast : 1 + ((τ₂ + 1 : ℕ) : ℝ) * e2 ≥ 1 + e2 := by
        have ht : (1 : ℝ) ≤ ((τ₂ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos τ₂
        nlinarith [eps2_nonneg hn hδ0]
      linarith [show (1 + e2) ^ (τ₂ + 1) = (e2 + 1) ^ (τ₂ + 1) by ring]
    have hfe2 : 0 ≤ f (e2 + 1) := by dsimp [f]; linarith
    obtain ⟨r, hr_mem, hfr⟩ := intermediate_value_Icc
      (by linarith [eps2_nonneg hn hδ0] : (1 : ℝ) ≤ e2 + 1) hf_cont.continuousOn ⟨hf1, hfe2⟩
    have hr_ge : 1 ≤ r := hr_mem.1
    have hr_pow : r ^ (τ₂ + 1) = e2 := sub_eq_zero.mp hfr
    let θ : ℝ := Real.pi / ((τ₂ : ℝ) + 1)
    let u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    let lam : ℂ := (r : ℂ) * u
    have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have hlam_norm : ‖lam‖ = r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hr_ge), hu_norm,
        mul_one]
    have hu_pow : u ^ (τ₂ + 1) = -1 := by
      dsimp [u, θ]
      rw [← Complex.exp_nat_mul]
      have hexp : ((τ₂ + 1 : ℕ) : ℂ) * ((Real.pi / ((τ₂ : ℝ) + 1) : ℝ) * Complex.I) =
          Real.pi * Complex.I := by
        have ht : ((τ₂ : ℝ) + 1) ≠ 0 := by positivity
        push_cast
        field_simp [ht]
      rw [hexp, Complex.exp_pi_mul_I]
    have hlam_pow : lam ^ (τ₂ + 1) = -(e2 : ℂ) := by
      dsimp [lam]
      rw [mul_pow, hu_pow, ← Complex.ofReal_pow, hr_pow]
      ring
    have hlam_ne : lam ≠ 0 := fun h0 ↦ by simp [h0] at hlam_norm; linarith
    have hfac : lam + ((n : ℂ) - 1) * ((δ / 2 : ℝ) : ℂ) * lam ^ (-(τ₂ : ℤ)) = 0 := by
      have heps2C : ((n : ℂ) - 1) * ((δ / 2 : ℝ) : ℂ) = (e2 : ℂ) := by
        dsimp [e2]; rw [eps2_def]; push_cast; ring
      rw [heps2C]
      have hmul : lam ^ (τ₂ : ℤ) ≠ 0 := zpow_ne_zero _ hlam_ne
      apply (mul_eq_zero_iff_right hmul).mp
      calc (lam + (e2 : ℂ) * lam ^ (-(τ₂ : ℤ))) * lam ^ (τ₂ : ℤ)
          = lam * lam ^ (τ₂ : ℤ) + (e2 : ℂ) * (lam ^ (-(τ₂ : ℤ)) * lam ^ (τ₂ : ℤ)) := by ring
        _ = lam ^ (τ₂ + 1) + (e2 : ℂ) * 1 := by
            rw [← zpow_add₀ hlam_ne, neg_add_cancel, zpow_zero, zpow_natCast, pow_succ']
        _ = 0 := by rw [hlam_pow]; ring
    have hdet0 : (Matrix.zTransformPencil (privateDelayMatrices n δ τ₂) lam).det = 0 := by
      rw [zTransformPencil_privateDelayMatrices_det hn δ τ₂ lam, hfac, mul_zero]
    exact hno lam (hlam_norm ▸ hr_ge) hdet0
  · intro he2 lam hlam
    rw [zTransformPencil_privateDelayMatrices_det hn δ τ₂ lam]
    have hfac1 : (-1 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
    have hfac2 : (lam - ((δ / 2 : ℝ) : ℂ) * lam ^ (-(τ₂ : ℤ))) ^ (n - 1) ≠ 0 :=
      pow_ne_zero _ (unit_disk_sub_half_delta_ne_zero hδ0 hδ1 τ₂ hlam)
    have hfac3 : lam + ((n : ℂ) - 1) * ((δ / 2 : ℝ) : ℂ) * lam ^ (-(τ₂ : ℤ)) ≠ 0 := by
      have heps2C : ((n : ℂ) - 1) * ((δ / 2 : ℝ) : ℂ) = ((eps2 n δ : ℝ) : ℂ) := by
        rw [eps2_def]; push_cast; ring
      rw [heps2C]
      intro h0
      have heq := congrArg norm (add_eq_zero_iff_eq_neg.mp h0)
      rw [norm_neg, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (eps2_nonneg hn hδ0), norm_zpow, zpow_neg, zpow_natCast] at heq
      have hinv : (‖lam‖ ^ τ₂)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hlam)
      have hmul : eps2 n δ * (‖lam‖ ^ τ₂)⁻¹ ≤ eps2 n δ :=
        mul_le_of_le_one_right (eps2_nonneg hn hδ0) hinv
      linarith
    exact mul_ne_zero (mul_ne_zero hfac1 hfac2) hfac3

end PrivateOnlyLinearization

end Papers.arxiv_2307_02895
