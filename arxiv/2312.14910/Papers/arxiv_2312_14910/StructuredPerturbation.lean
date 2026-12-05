module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrii Dmytryshyn, "Versal deformations: A
   tool of linear algebra", arXiv:2312.14910 (v1), https://arxiv.org/abs/2312.14910v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_14910.CompanionLinearization

import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic.NoncommRing

/-!
# Iterative Reduction to Structured Companion Perturbations

Iterative similarity-transformation algorithm reducing a full perturbation `C_P + E₁` of the block
companion linearization `C_P` of a monic matrix polynomial `P(λ)` to a structured perturbation
`C_{P + F}` up to arbitrarily small unstructured Frobenius residual `‖E_k^u‖ < tol`, using at each
step the unique minimum Frobenius-norm least-squares solution
`X_i = sylvesterMinNormSolve A E_i E_i` to the projected Sylvester equation
`((X_i (C_P + E_i^s) - (C_P + E_i^s) X_i))^u = -E_i^u`.

## Main declarations

* `Papers.arxiv_2312_14910.algStep`, `algStep_def`, `algIter`, `algIter_zero`, `algIter_succ`:
  single step `(E, S) ↦ (E', S')` using `sylvesterMinNormSolve A E E` and `k`-fold iteration from
  `(E₁, 1)`.
* `algStep_equation`, `algStep_conj`, `algIter_similarity`: linear update equation
  `(1 - X) * E' = E * (1 - X) - C_P * X + X * C_P`, one-step similarity conjugation, and
  cumulative similarity invariance `S_k⁻¹ * (C_P + E₁) * S_k = C_P + E_k`.
* `unstructuredPart_algStep_eq`, `norm_unstructuredPart_algStep_le`: exact second-order
  unstructured residual identity `(E')^u = (X * (E' - E) + X * E^u - E^u * X)^u` and local
  quadratic Frobenius contraction `‖(E')^u‖ ≤ K * ‖E^u‖^2`.
* `algIter_terminates`, `algIter_structured_approx`: finite termination with strict tolerance bound
  `‖E_k^u‖ < tol`, invertibility `IsUnit S_k`, exact similarity `S_k⁻¹ * (C_P + E₁) * S_k =
  C_P + E_k`, and decomposition `C_P + E_k = C_{P + F_k} + E_k^u`.

## Source correspondence

In `MinDef_Andrii.tex` (`arXiv:2312.14910v1`):

* Section 5, lines 1180–1188: `algStep_conj`, `unstructuredPart_algStep_eq`,
  `norm_unstructuredPart_algStep_le`.
* Section 5, Algorithm 5.1 (`\label{alg}`, lines 1189–1227): `algStep`, `algIter`,
  `algStep_equation`, `algIter_similarity`, `algIter_terminates`, `algIter_structured_approx`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Matrix Topology
open scoped Matrix.Norms.Frobenius

namespace Papers.arxiv_2312_14910

private lemma isUnit_inv_and_inv_inv' {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ} (h : IsUnit M) :
    IsUnit M⁻¹ ∧ (M⁻¹)⁻¹ = M ∧ M * M⁻¹ = 1 ∧ M⁻¹ * M = 1 := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).mp h
  have hmul_inv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have hinv_mul : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul _ hdet
  have hu_inv : IsUnit M⁻¹ := IsUnit.of_mul_eq_one M hinv_mul
  refine ⟨hu_inv, ?_, hmul_inv, hinv_mul⟩
  rw [← Matrix.mul_one (M⁻¹)⁻¹, ← hinv_mul, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu_inv), Matrix.one_mul]

/-! ### Iterative Similarity Reduction to Structured Companion Perturbations -/

section IterativeReduction

/-- One iterative similarity-reduction step `(E, S) ↦ (E', S')`:
`X = sylvesterMinNormSolve A E E`,
`E' = (1 - X)⁻¹ * (E * (1 - X) - C_P * X + X * C_P)`,
`S' = S * (1 - X)`. -/
def algStep {d n : ℕ} (A : Fin d → Matrix (Fin n) (Fin n) ℂ)
    (p : Matrix (Fin (d * n)) (Fin (d * n)) ℂ × Matrix (Fin (d * n)) (Fin (d * n)) ℂ) :
    Matrix (Fin (d * n)) (Fin (d * n)) ℂ × Matrix (Fin (d * n)) (Fin (d * n)) ℂ :=
  let X := sylvesterMinNormSolve A p.1 p.1
  let C := companionLinearization A
  ((1 - X)⁻¹ * (p.1 * (1 - X) - C * X + X * C), p.2 * (1 - X))

/-- Definitional unfolding of `algStep`. -/
theorem algStep_def {d n : ℕ} (A : Fin d → Matrix (Fin n) (Fin n) ℂ)
    (p : Matrix (Fin (d * n)) (Fin (d * n)) ℂ × Matrix (Fin (d * n)) (Fin (d * n)) ℂ) :
    algStep A p =
      let X := sylvesterMinNormSolve A p.1 p.1
      let C := companionLinearization A
      ((1 - X)⁻¹ * (p.1 * (1 - X) - C * X + X * C), p.2 * (1 - X)) := by
  rw [algStep]

/-- `k`-fold iterative structured-perturbation reduction starting from `(E₁, 1)`. -/
def algIter {d n : ℕ} (A : Fin d → Matrix (Fin n) (Fin n) ℂ)
    (E₁ : Matrix (Fin (d * n)) (Fin (d * n)) ℂ) :
    ℕ → Matrix (Fin (d * n)) (Fin (d * n)) ℂ × Matrix (Fin (d * n)) (Fin (d * n)) ℂ
  | 0 => (E₁, 1)
  | k + 1 => algStep A (algIter A E₁ k)

@[simp] theorem algIter_zero {d n : ℕ} (A : Fin d → Matrix (Fin n) (Fin n) ℂ)
    (E₁ : Matrix (Fin (d * n)) (Fin (d * n)) ℂ) : algIter A E₁ 0 = (E₁, 1) := by rw [algIter]

@[simp] theorem algIter_succ {d n : ℕ} (A : Fin d → Matrix (Fin n) (Fin n) ℂ)
    (E₁ : Matrix (Fin (d * n)) (Fin (d * n)) ℂ) (k : ℕ) :
    algIter A E₁ (k + 1) = algStep A (algIter A E₁ k) := by rw [algIter]

/-- Exact linear step equation `(1 - X) * E' = E * (1 - X) - C_P * X + X * C_P` for
`X = sylvesterMinNormSolve A E E` whenever `1 - X` is a unit. -/
theorem algStep_equation {d n : ℕ} (A : Fin d → Matrix (Fin n) (Fin n) ℂ)
    (E S : Matrix (Fin (d * n)) (Fin (d * n)) ℂ)
    (hu : IsUnit (1 - sylvesterMinNormSolve A E E)) :
    (1 - sylvesterMinNormSolve A E E) * (algStep A (E, S)).1 =
      E * (1 - sylvesterMinNormSolve A E E) -
        companionLinearization A * sylvesterMinNormSolve A E E +
        sylvesterMinNormSolve A E E * companionLinearization A := by
  obtain ⟨_, _, hmul_inv, _⟩ := isUnit_inv_and_inv_inv' hu
  rw [algStep]; dsimp only; rw [← Matrix.mul_assoc, hmul_inv, Matrix.one_mul]

/-- One-step similarity conjugation `(1 - X)⁻¹ * (C_P + E) * (1 - X) = C_P + E'` for
`X = sylvesterMinNormSolve A E E` whenever `1 - X` is a unit. -/
theorem algStep_conj {d n : ℕ} (A : Fin d → Matrix (Fin n) (Fin n) ℂ)
    (E S : Matrix (Fin (d * n)) (Fin (d * n)) ℂ)
    (hu : IsUnit (1 - sylvesterMinNormSolve A E E)) :
    (1 - sylvesterMinNormSolve A E E)⁻¹ * (companionLinearization A + E) *
      (1 - sylvesterMinNormSolve A E E) =
      companionLinearization A + (algStep A (E, S)).1 := by
  obtain ⟨_, _, _, hinv_mul⟩ := isUnit_inv_and_inv_inv' hu
  have heq := algStep_equation A E S hu
  generalize companionLinearization A = C at heq ⊢
  generalize sylvesterMinNormSolve A E E = X at hu hinv_mul heq ⊢
  generalize (algStep A (E, S)).1 = E' at heq ⊢
  have hcomm : (1 - X) * (C + E') = (C + E) * (1 - X) := by rw [mul_add, heq]; noncomm_ring
  calc (1 - X)⁻¹ * (C + E) * (1 - X) = (1 - X)⁻¹ * ((1 - X) * (C + E')) := by
        rw [Matrix.mul_assoc, hcomm]
    _ = C + E' := by rw [← Matrix.mul_assoc, hinv_mul, Matrix.one_mul]

/-- Exact similarity invariance along `k` steps of `algIter` whenever `1 - X_i` is a unit at every
step `i < k`. -/
theorem algIter_similarity {d n : ℕ} (A : Fin d → Matrix (Fin n) (Fin n) ℂ)
    (E₁ : Matrix (Fin (d * n)) (Fin (d * n)) ℂ) (k : ℕ)
    (hu : ∀ i < k, IsUnit (1 - sylvesterMinNormSolve A
      (algIter A E₁ i).1 (algIter A E₁ i).1)) :
    IsUnit (algIter A E₁ k).2 ∧
      (algIter A E₁ k).2⁻¹ * (companionLinearization A + E₁) * (algIter A E₁ k).2 =
        companionLinearization A + (algIter A E₁ k).1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨huS, hsim⟩ := ih fun i hi ↦ hu i (Nat.lt_succ_of_lt hi)
    have huX := hu k (Nat.lt_succ_self k)
    refine ⟨huS.mul huX, ?_⟩
    simp only [algIter_succ]
    have hS_eq : (algStep A (algIter A E₁ k)).2 =
        (algIter A E₁ k).2 * (1 - sylvesterMinNormSolve A (algIter A E₁ k).1
          (algIter A E₁ k).1) := by rw [algStep]
    have hstep := algStep_conj A (algIter A E₁ k).1 (algIter A E₁ k).2 huX
    generalize algIter A E₁ k = pk at hsim hstep hS_eq ⊢
    generalize companionLinearization A = C at hsim hstep ⊢
    generalize sylvesterMinNormSolve A pk.1 pk.1 = Xk at huX hstep hS_eq ⊢
    generalize (algStep A (pk.1, pk.2)).1 = Ek' at hstep ⊢
    rw [hS_eq, Matrix.mul_inv_rev]
    calc ((1 - Xk)⁻¹ * pk.2⁻¹) * (C + E₁) * (pk.2 * (1 - Xk))
          = (1 - Xk)⁻¹ * ((pk.2⁻¹ * (C + E₁) * pk.2) * (1 - Xk)) := by simp only [Matrix.mul_assoc]
      _ = (1 - Xk)⁻¹ * (C + pk.1) * (1 - Xk) := by rw [hsim, Matrix.mul_assoc]
      _ = C + Ek' := hstep

/-- **Exact quadratic residual identity.** Whenever `1 - X` is a unit for
`X = sylvesterMinNormSolve A E E`, the unstructured part of `E' = (algStep A (E, S)).1` satisfies
`unstructuredPart E' = unstructuredPart (X * (E' - E) + X * E^u - E^u * X)`. -/
theorem unstructuredPart_algStep_eq {d n : ℕ} (A : Fin d → Matrix (Fin n) (Fin n) ℂ)
    (E S : Matrix (Fin (d * n)) (Fin (d * n)) ℂ)
    (hu : IsUnit (1 - sylvesterMinNormSolve A E E)) :
    unstructuredPart (algStep A (E, S)).1 =
      unstructuredPart (sylvesterMinNormSolve A E E * ((algStep A (E, S)).1 - E) +
        sylvesterMinNormSolve A E E * unstructuredPart E -
        unstructuredPart E * sylvesterMinNormSolve A E E) := by
  have heq := algStep_equation A E S hu
  have hsol : unstructuredPart (sylvesterMinNormSolve A E E *
      (companionLinearization A + structuredPart E) -
      (companionLinearization A + structuredPart E) * sylvesterMinNormSolve A E E) =
      -unstructuredPart E := unstructuredPart_sylvester_sylvesterMinNormSolve A E E
  have hE_split : E = structuredPart E + unstructuredPart E :=
    (structuredPart_add_unstructuredPart E).symm
  have hEs_zero := unstructuredPart_structuredPart E
  have hEu_idem := unstructuredPart_unstructuredPart E
  generalize companionLinearization A = C at heq hsol
  generalize sylvesterMinNormSolve A E E = X at heq hsol ⊢
  generalize (algStep A (E, S)).1 = E' at heq ⊢
  generalize structuredPart E = Es at hsol hE_split hEs_zero
  generalize unstructuredPart E = Eu at hsol hE_split hEu_idem ⊢
  have hdecomp : E' = Es + (Eu + (X * (C + Es) - (C + Es) * X)) +
      (X * (E' - E) + X * Eu - Eu * X) := by
    have h1 : (1 - X) * E' - (E * (1 - X) - C * X + X * C) = 0 := sub_eq_zero.mpr heq
    have h2 : E - (Es + Eu) = 0 := sub_eq_zero.mpr hE_split
    calc E' = E' - ((1 - X) * E' - (E * (1 - X) - C * X + X * C)) +
            (E - (Es + Eu)) * X - (E - (Es + Eu)) - X * (E - (Es + Eu)) := by
          rw [h1, h2]; simp only [sub_zero, zero_mul, mul_zero, add_zero]
      _ = Es + (Eu + (X * (C + Es) - (C + Es) * X)) +
            (X * (E' - E) + X * Eu - Eu * X) := by noncomm_ring
  conv_lhs => rw [hdecomp]
  simp only [unstructuredPart_add, hEs_zero, hEu_idem, hsol, add_neg_cancel, zero_add]

private theorem isUnit_one_sub_and_norm_inv_le {N : ℕ}
    {X : Matrix (Fin N) (Fin N) ℂ} (hX : ‖X‖ ≤ 1 / 2) :
    IsUnit (1 - X) ∧ ‖(1 - X)⁻¹‖ ≤ 2 * ‖(1 : Matrix (Fin N) (Fin N) ℂ)‖ := by
  have hu : IsUnit (1 - X) := (Units.oneSub X (lt_of_le_of_lt hX (by norm_num))).isUnit
  obtain ⟨_, _, hmul_inv, _⟩ := isUnit_inv_and_inv_inv' hu
  have hres : (1 - X)⁻¹ = 1 + X * (1 - X)⁻¹ := by
    calc (1 - X)⁻¹ = ((1 - X) + X) * (1 - X)⁻¹ := by rw [sub_add_cancel, Matrix.one_mul]
      _ = 1 + X * (1 - X)⁻¹ := by rw [add_mul, hmul_inv]
  have hnorm : ‖(1 - X)⁻¹‖ ≤ ‖(1 : Matrix (Fin N) (Fin N) ℂ)‖ + (1 / 2) * ‖(1 - X)⁻¹‖ := by
    calc ‖(1 - X)⁻¹‖ = ‖1 + X * (1 - X)⁻¹‖ := congrArg norm hres
      _ ≤ ‖(1 : Matrix (Fin N) (Fin N) ℂ)‖ + ‖X‖ * ‖(1 - X)⁻¹‖ :=
          (norm_add_le _ _).trans (add_le_add_right (Matrix.frobenius_norm_mul _ _) _)
      _ ≤ ‖(1 : Matrix (Fin N) (Fin N) ℂ)‖ + (1 / 2) * ‖(1 - X)⁻¹‖ := by gcongr
  exact ⟨hu, by linarith⟩

private theorem algStep_step_bounds {d n : ℕ} (A : Fin d → Matrix (Fin n) (Fin n) ℂ) :
    ∃ (C_X C_diff K : ℝ), 1 ≤ C_X ∧ 0 ≤ C_diff ∧ 0 < K ∧
      ∀ (E S : Matrix (Fin (d * n)) (Fin (d * n)) ℂ),
        ‖E‖ ≤ 1 → C_X * ‖unstructuredPart E‖ ≤ 1 / 2 →
        IsUnit (1 - sylvesterMinNormSolve A E E) ∧
          ‖(algStep A (E, S)).1 - E‖ ≤ C_diff * ‖unstructuredPart E‖ ∧
          ‖unstructuredPart (algStep A (E, S)).1‖ ≤ K * ‖unstructuredPart E‖ ^ 2 := by
  obtain ⟨C_X, hCX1, hCX⟩ := exists_sylvesterMinNormSolve_bound A
  let C_id : ℝ := ‖(1 : Matrix (Fin (d * n)) (Fin (d * n)) ℂ)‖
  refine ⟨C_X, 4 * C_id * C_X * (‖companionLinearization A‖ + 1),
    C_X * (4 * C_id * C_X * (‖companionLinearization A‖ + 1) + 2) + 1,
    hCX1, by positivity, by positivity, fun E S hE hEu ↦ ?_⟩
  have hX_norm : ‖sylvesterMinNormSolve A E E‖ ≤ C_X * ‖unstructuredPart E‖ := hCX E E hE
  obtain ⟨hu, hinv_norm⟩ := isUnit_one_sub_and_norm_inv_le (hX_norm.trans hEu)
  obtain ⟨_, _, _, hinv_mul⟩ := isUnit_inv_and_inv_inv' hu
  have heq := algStep_equation A E S hu
  have hquad_eq := unstructuredPart_algStep_eq A E S hu
  have hCE : ‖companionLinearization A + E‖ ≤ ‖companionLinearization A‖ + 1 :=
    (norm_add_le _ _).trans (by gcongr)
  generalize companionLinearization A = C₀ at hCE heq ⊢
  let C_diff : ℝ := 4 * C_id * C_X * (‖C₀‖ + 1)
  let K : ℝ := C_X * (C_diff + 2) + 1
  change IsUnit (1 - sylvesterMinNormSolve A E E) ∧
    ‖(algStep A (E, S)).1 - E‖ ≤ C_diff * ‖unstructuredPart E‖ ∧
    ‖unstructuredPart (algStep A (E, S)).1‖ ≤ K * ‖unstructuredPart E‖ ^ 2
  generalize sylvesterMinNormSolve A E E = X at hu hinv_norm hinv_mul hX_norm heq hquad_eq ⊢
  generalize (algStep A (E, S)).1 = E' at heq hquad_eq ⊢
  have hdiff_eq : E' - E = (1 - X)⁻¹ * (X * (C₀ + E) - (C₀ + E) * X) := by
    have h1 : (1 - X) * (E' - E) = X * (C₀ + E) - (C₀ + E) * X := by rw [mul_sub, heq]; noncomm_ring
    calc E' - E = 1 * (E' - E) := (Matrix.one_mul _).symm
      _ = ((1 - X)⁻¹ * (1 - X)) * (E' - E) := by rw [hinv_mul]
      _ = (1 - X)⁻¹ * ((1 - X) * (E' - E)) := Matrix.mul_assoc _ _ _
      _ = (1 - X)⁻¹ * (X * (C₀ + E) - (C₀ + E) * X) := by rw [h1]
  have hcomm_norm : ‖X * (C₀ + E) - (C₀ + E) * X‖ ≤
      2 * C_X * (‖C₀‖ + 1) * ‖unstructuredPart E‖ := by
    have h1 : ‖X * (C₀ + E)‖ ≤ C_X * (‖C₀‖ + 1) * ‖unstructuredPart E‖ :=
      (Matrix.frobenius_norm_mul _ _).trans
        ((mul_le_mul hX_norm hCE (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have h2 : ‖(C₀ + E) * X‖ ≤ C_X * (‖C₀‖ + 1) * ‖unstructuredPart E‖ :=
      (Matrix.frobenius_norm_mul _ _).trans
        ((mul_le_mul hCE hX_norm (norm_nonneg _) (by positivity)).trans_eq (by ring))
    exact (norm_sub_le _ _).trans (by linarith)
  have hdiff_norm : ‖E' - E‖ ≤ C_diff * ‖unstructuredPart E‖ := by
    rw [hdiff_eq]
    exact (Matrix.frobenius_norm_mul _ _).trans ((mul_le_mul hinv_norm hcomm_norm
      (norm_nonneg _) (by positivity)).trans_eq (by simp only [C_diff]; ring))
  have hquad_norm : ‖unstructuredPart E'‖ ≤ K * ‖unstructuredPart E‖ ^ 2 := by
    rw [hquad_eq]
    have h1 : ‖X * (E' - E)‖ ≤ C_X * C_diff * ‖unstructuredPart E‖ ^ 2 :=
      (Matrix.frobenius_norm_mul _ _).trans
        ((mul_le_mul hX_norm hdiff_norm (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have h2 : ‖X * unstructuredPart E‖ ≤ C_X * ‖unstructuredPart E‖ ^ 2 :=
      (Matrix.frobenius_norm_mul _ _).trans
        ((mul_le_mul_of_nonneg_right hX_norm (norm_nonneg _)).trans_eq (by ring))
    have h3 : ‖unstructuredPart E * X‖ ≤ C_X * ‖unstructuredPart E‖ ^ 2 :=
      (Matrix.frobenius_norm_mul _ _).trans
        ((mul_le_mul_of_nonneg_left hX_norm (norm_nonneg _)).trans_eq (by ring))
    have htri3 : ‖unstructuredPart (X * (E' - E) + X * unstructuredPart E -
        unstructuredPart E * X)‖ ≤
        ‖X * (E' - E)‖ + ‖X * unstructuredPart E‖ + ‖unstructuredPart E * X‖ :=
      (norm_unstructuredPart_le _).trans
        ((norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _))
    have hsq_nn : 0 ≤ ‖unstructuredPart E‖ ^ 2 := sq_nonneg _
    have hK : C_X * C_diff + C_X + C_X ≤ K := by simp only [K]; linarith
    nlinarith
  exact ⟨hu, hdiff_norm, hquad_norm⟩

/-- **Quadratic contraction of the unstructured residual.** For all sufficiently small
perturbations `E`, one step `(E', S') = algStep A (E, S)` satisfies `‖(E')^u‖ ≤ K * ‖E^u‖^2`. -/
theorem norm_unstructuredPart_algStep_le {d n : ℕ} (A : Fin d → Matrix (Fin n) (Fin n) ℂ) :
    ∃ K > 0, ∃ δ > 0, ∀ (E S : Matrix (Fin (d * n)) (Fin (d * n)) ℂ),
      ‖E‖ ≤ δ → ‖unstructuredPart (algStep A (E, S)).1‖ ≤ K * ‖unstructuredPart E‖ ^ 2 := by
  obtain ⟨C_X, _, K, hCX1, _, hK, hbounds⟩ := algStep_step_bounds A
  let δ : ℝ := min 1 (1 / (2 * C_X))
  refine ⟨K, hK, δ, by positivity, fun E S hE ↦ ?_⟩
  have h1 : ‖unstructuredPart E‖ ≤ 1 / (2 * C_X) :=
    (norm_unstructuredPart_le E).trans (hE.trans (min_le_right _ _))
  have hEu : C_X * ‖unstructuredPart E‖ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left h1 (by linarith)).trans_eq (by field_simp)
  exact (hbounds E S (hE.trans (min_le_left _ _)) hEu).2.2

/-- **Finite termination of the iterative structured-perturbation reduction.** For every tolerance
`tol > 0`, when the initial perturbation `E₁` has sufficiently small Frobenius norm, there exists
a step count `k : ℕ` at which `(E_k, S_k) = algIter A E₁ k` satisfies the strict residual bound
`‖E_k^u‖ < tol`, `IsUnit S_k`, and `S_k⁻¹ * (C_P + E₁) * S_k = C_P + E_k`. -/
theorem algIter_terminates {d n : ℕ} (A : Fin d → Matrix (Fin n) (Fin n) ℂ)
    {tol : ℝ} (htol : 0 < tol) :
    ∃ δ > 0, ∀ E₁ : Matrix (Fin (d * n)) (Fin (d * n)) ℂ, ‖E₁‖ ≤ δ →
      ∃ k : ℕ, ‖unstructuredPart (algIter A E₁ k).1‖ < tol ∧
        IsUnit (algIter A E₁ k).2 ∧
        (algIter A E₁ k).2⁻¹ * (companionLinearization A + E₁) * (algIter A E₁ k).2 =
          companionLinearization A + (algIter A E₁ k).1 := by
  obtain ⟨C_X, C_diff, K, hCX1, hCdiff_nn, hK, hbounds⟩ := algStep_step_bounds A
  let δ : ℝ := min (1 / 2) (min (1 / (2 * C_X)) (min (1 / (2 * K)) (1 / (4 * C_diff + 1))))
  have hδ_pos : 0 < δ := by positivity
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_CX : C_X * δ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _))
      (by linarith)).trans_eq (by field_simp)
  have hδ_K : K * δ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))) hK.le).trans_eq (by field_simp)
  have hδ_diff : 2 * C_diff * δ ≤ 1 / 2 := by
    have h1 : (4 * C_diff + 1) * δ ≤ 1 :=
      (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _))) (by linarith)).trans_eq (by field_simp)
    linarith
  refine ⟨δ, hδ_pos, fun E₁ hE₁ ↦ ?_⟩
  have hinv : ∀ k : ℕ, ‖(algIter A E₁ k).1‖ ≤ 1 ∧
      ‖unstructuredPart (algIter A E₁ k).1‖ ≤ (1 / 2 : ℝ) ^ k * δ ∧
      ‖(algIter A E₁ k).1‖ ≤ ‖E₁‖ + C_diff * δ * (2 - 2 * (1 / 2 : ℝ) ^ k) ∧
      (∀ i < k, IsUnit (1 - sylvesterMinNormSolve A
        (algIter A E₁ i).1 (algIter A E₁ i).1)) := by
    intro k; induction k with
    | zero =>
      simp only [algIter_zero, pow_zero, one_mul, mul_one, sub_self, mul_zero, add_zero]
      exact ⟨by linarith, (norm_unstructuredPart_le E₁).trans hE₁, le_refl _,
        fun i hi ↦ (Nat.not_lt_zero i hi).elim⟩
    | succ k ih =>
      obtain ⟨hEk_1, hEuk, hEk_sum, hu_prev⟩ := ih
      simp only [algIter_succ]
      have hEuk_δ : ‖unstructuredPart (algIter A E₁ k).1‖ ≤ δ :=
        hEuk.trans (mul_le_of_le_one_left hδ_pos.le (pow_le_one₀ (by norm_num) (by norm_num)))
      have hCX_k : C_X * ‖unstructuredPart (algIter A E₁ k).1‖ ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_left hEuk_δ (by linarith)).trans hδ_CX
      obtain ⟨huk, hdiff_k, hquad_k⟩ := hbounds (algIter A E₁ k).1 (algIter A E₁ k).2 hEk_1 hCX_k
      have hEu_succ : ‖unstructuredPart (algStep A (algIter A E₁ k)).1‖ ≤
          (1 / 2 : ℝ) ^ (k + 1) * δ := by
        calc ‖unstructuredPart (algStep A (algIter A E₁ k)).1‖
              ≤ (K * ‖unstructuredPart (algIter A E₁ k).1‖) *
                ‖unstructuredPart (algIter A E₁ k).1‖ := hquad_k.trans_eq (by ring)
          _ ≤ (K * δ) * ((1 / 2 : ℝ) ^ k * δ) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hEuk_δ hK.le) hEuk
                (norm_nonneg _) (by positivity)
          _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * δ) := mul_le_mul_of_nonneg_right hδ_K (by positivity)
          _ = (1 / 2 : ℝ) ^ (k + 1) * δ := by ring
      have hE_succ_sum : ‖(algStep A (algIter A E₁ k)).1‖ ≤
          ‖E₁‖ + C_diff * δ * (2 - 2 * (1 / 2 : ℝ) ^ (k + 1)) := by
        have htri : ‖(algStep A (algIter A E₁ k)).1‖ ≤
            ‖(algIter A E₁ k).1‖ + ‖(algStep A (algIter A E₁ k)).1 - (algIter A E₁ k).1‖ := by
          simpa using norm_add_le (algIter A E₁ k).1
            ((algStep A (algIter A E₁ k)).1 - (algIter A E₁ k).1)
        have hstep_diff := hdiff_k.trans (mul_le_mul_of_nonneg_left hEuk hCdiff_nn)
        exact (htri.trans (add_le_add hEk_sum hstep_diff)).trans_eq (by ring)
      have hE_succ_1 : ‖(algStep A (algIter A E₁ k)).1‖ ≤ 1 := by
        have hpow_nn : 0 ≤ (1 / 2 : ℝ) ^ (k + 1) := by positivity
        have hsub_le : 2 - 2 * (1 / 2 : ℝ) ^ (k + 1) ≤ 2 := by linarith
        have hterm : C_diff * δ * (2 - 2 * (1 / 2 : ℝ) ^ (k + 1)) ≤ 1 / 2 :=
          (mul_le_mul_of_nonneg_left hsub_le (by positivity)).trans (by linarith)
        linarith
      refine ⟨hE_succ_1, hEu_succ, hE_succ_sum, fun i hi ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact hu_prev i hlt
      · exact huk
  have htend : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * δ) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).mul_const δ
  obtain ⟨k, hk⟩ := ((tendsto_order.mp htend).2 tol htol).exists
  obtain ⟨_, hEuk, _, huk_all⟩ := hinv k
  obtain ⟨huS, hsim⟩ := algIter_similarity A E₁ k huk_all
  exact ⟨k, hEuk.trans_lt hk, huS, hsim⟩

/-- **Structured companion approximation at termination.** For every tolerance `tol > 0` and
sufficiently small `E₁`, there exist a step `k : ℕ` and a polynomial coefficient perturbation
`F : Fin d → Matrix (Fin n) (Fin n) ℂ` such that `(E_k, S_k) = algIter A E₁ k` satisfies
`IsUnit S_k`, `‖E_k^u‖ < tol`, and `S_k⁻¹ * (C_P + E₁) * S_k = C_{P + F} + E_k^u`. -/
theorem algIter_structured_approx {d n : ℕ} (A : Fin d → Matrix (Fin n) (Fin n) ℂ)
    {tol : ℝ} (htol : 0 < tol) :
    ∃ δ > 0, ∀ E₁ : Matrix (Fin (d * n)) (Fin (d * n)) ℂ, ‖E₁‖ ≤ δ →
      ∃ (k : ℕ) (F : Fin d → Matrix (Fin n) (Fin n) ℂ),
        ‖unstructuredPart (algIter A E₁ k).1‖ < tol ∧
        IsUnit (algIter A E₁ k).2 ∧
        (algIter A E₁ k).2⁻¹ * (companionLinearization A + E₁) * (algIter A E₁ k).2 =
          companionLinearization (A + F) + unstructuredPart (algIter A E₁ k).1 := by
  obtain ⟨δ, hδ, hterm⟩ := algIter_terminates A htol
  refine ⟨δ, hδ, fun E₁ hE₁ ↦ ?_⟩
  obtain ⟨k, hlt, huS, hsim⟩ := hterm E₁ hE₁
  obtain ⟨F, hF⟩ := companionLinearization_add_structuredPart A (algIter A E₁ k).1
  refine ⟨k, F, hlt, huS, ?_⟩
  conv_lhs => rw [hsim, ← structuredPart_add_unstructuredPart (algIter A E₁ k).1, ← add_assoc, hF]

end IterativeReduction

end Papers.arxiv_2312_14910
