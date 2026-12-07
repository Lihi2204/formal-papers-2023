module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Doliwa, "B\"{a}cklund transformations
   as integrable discretization. The geometric approach", arXiv:2308.15959 (v3),
   https://arxiv.org/abs/2308.15959v3, DOI: https://doi.org/10.46298/ocnmp.12215. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_15959.FundamentalSuperposition

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# K = 3 Superposition and Extended Theorem of Permutability

This module formalizes the $K = 3$ superposition formula, Schur composition, box uniqueness,
and the extended theorem of permutability of Section 3.4 of Adam Doliwa, *"Bäcklund transformations
as integrable discretization. The geometric approach"*, `arXiv:2308.15959v3`, under standard Lean
axioms.

## Main declarations

* `fundSuperposition3R`, `fundSuperposition3R_def`, `fundSuperposition3R_apply`,
  `fundSuperposition3R_eq_vectorial`: explicit $K = 3$ superposition formula and equivalence with
  `Fin 3` `fundamentalTransformR`.
* `fundSuperposition3R_eq_iterated`, `fundSuperposition3R_eq_iterated_scalar`,
  `fundSuperposition3R_eq_iterated_fst`, `fundSuperposition3R_no_new_constants_on_box`:
  order-independent Schur composition (`{a, b}` then `{c}`, and `{a}` then `{b, c}`) and
  vanishing of new integration constants on open convex boxes.
* `fundSuperposition2R_swap`, `fundSuperposition3Face`, `fundSuperposition3Face_zero`,
  `fundSuperposition3Face_one`, `fundSuperposition3Face_two`,
  `fundSuperposition3R_mem_three_planes`, `fundSuperposition3R_triangles_not_collinear`,
  `eq_fundSuperposition3R_of_mem_three_planes`, `existsUnique_fundSuperposition3R_plane_inter`:
  the extended theorem of permutability characterizing `r^{a,b,c}` as the unique intersection of
  `<r^{a}, r^{a,b}, r^{a,c}>`, `<r^{b}, r^{a,b}, r^{b,c}>`, and `<r^{c}, r^{a,c}, r^{b,c}>`.

## Source correspondence

Corresponds to `OCNMP_Special_1_Doliwa.tex` (Section 3.4,
lines 751–759): Eq. (3.39) and the extended theorem of permutability for three fundamental
transformations. (See `FundamentalDiscreteReduction.lean` for the discrete reduction
`\label{eq:fund-Xa-b}` on lines 760–808, congruence collinearity `\label{fig:fund-uv}`, and
the concrete 3D witness.)

## Formalization Notes

None.
-/

public section

open Filter Function Matrix Set
open scoped Affine ContDiff Matrix.Norms.Operator Topology

namespace Papers.arxiv_2308_15959

/-! ### 1. Explicit `K = 3` Superposition and Schur Composition -/

section SuperpositionK3

variable {N : ℕ}

/-- Explicit `K = 3` scalar-triple fundamental superposition `r^{{a,b,c}}`. -/
noncomputable def fundSuperposition3R {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r Xa Xb Xc : (Fin N → ℝ) → E) (θa θb θc : (Fin N → ℝ) → ℝ)
    (Θ : (Fin N → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (x : Fin N → ℝ) : E :=
  let v := (Θ x)⁻¹ *ᵥ ![θa x, θb x, θc x]
  r x - (v 0 • Xa x + v 1 • Xb x + v 2 • Xc x)

/-- Definitional unfolding of `fundSuperposition3R`. -/
theorem fundSuperposition3R_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r Xa Xb Xc : (Fin N → ℝ) → E) (θa θb θc : (Fin N → ℝ) → ℝ)
    (Θ : (Fin N → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (x : Fin N → ℝ) :
    fundSuperposition3R r Xa Xb Xc θa θb θc Θ x =
      r x - (((Θ x)⁻¹ *ᵥ ![θa x, θb x, θc x]) 0 • Xa x +
        ((Θ x)⁻¹ *ᵥ ![θa x, θb x, θc x]) 1 • Xb x +
        ((Θ x)⁻¹ *ᵥ ![θa x, θb x, θc x]) 2 • Xc x) := by rfl

/-- Pointwise evaluation of `fundSuperposition3R`. -/
@[simp, grind =]
theorem fundSuperposition3R_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r Xa Xb Xc : (Fin N → ℝ) → E) (θa θb θc : (Fin N → ℝ) → ℝ)
    (Θ : (Fin N → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (x : Fin N → ℝ) :
    fundSuperposition3R r Xa Xb Xc θa θb θc Θ x =
      r x - (((Θ x)⁻¹ *ᵥ ![θa x, θb x, θc x]) 0 • Xa x +
        ((Θ x)⁻¹ *ᵥ ![θa x, θb x, θc x]) 1 • Xb x +
        ((Θ x)⁻¹ *ᵥ ![θa x, θb x, θc x]) 2 • Xc x) := by rfl

/-- Explicit `K = 3` superposition `fundSuperposition3R` equals the `Fin 3` vectorial fundamental
transform `fundamentalTransformR`. -/
theorem fundSuperposition3R_eq_vectorial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r Xa Xb Xc : (Fin N → ℝ) → E) (θa θb θc : (Fin N → ℝ) → ℝ)
    (Θ : (Fin N → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (x : Fin N → ℝ) :
    fundSuperposition3R r Xa Xb Xc θa θb θc Θ x =
      fundamentalTransformR r (fun y ↦ ![Xa y, Xb y, Xc y]) Θ
        (fun y ↦ ![θa y, θb y, θc y]) x := by
  rw [fundSuperposition3R_apply, fundamentalTransformR_apply, Fin.sum_univ_three]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

private def fin2SumFin1EquivFin3 : Fin 2 ⊕ Fin 1 ≃ Fin 3 where
  toFun | Sum.inl 0 => 0 | Sum.inl 1 => 1 | Sum.inr _ => 2
  invFun | 0 => Sum.inl 0 | 1 => Sum.inl 1 | 2 => Sum.inr 0
  left_inv x := by rcases x with i | j <;> [fin_cases i; fin_cases j] <;> rfl
  right_inv x := by fin_cases x <;> rfl

private def fin1SumFin2EquivFin3 : Fin 1 ⊕ Fin 2 ≃ Fin 3 where
  toFun | Sum.inl _ => 0 | Sum.inr 0 => 1 | Sum.inr 1 => 2
  invFun | 0 => Sum.inl 0 | 1 => Sum.inr 0 | 2 => Sum.inr 1
  left_inv x := by rcases x with i | j <;> [fin_cases i; fin_cases j] <;> rfl
  right_inv x := by fin_cases x <;> rfl

private lemma fundSuperposition3R_eq_iterated_gen {p q : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : Fin p ⊕ Fin q ≃ Fin 3)
    (r Xa Xb Xc : (Fin N → ℝ) → E) (θa θb θc : (Fin N → ℝ) → ℝ)
    (Θ : (Fin N → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) {x : Fin N → ℝ}
    (h11 : IsUnit ((Θ x).submatrix (e ∘ Sum.inl) (e ∘ Sum.inl))) (hΘ : IsUnit (Θ x)) :
    let Θ₁₁ : (Fin N → ℝ) → Matrix (Fin p) (Fin p) ℝ :=
      fun y ↦ (Θ y).submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)
    let Θ₁₂ : (Fin N → ℝ) → Matrix (Fin p) (Fin q) ℝ :=
      fun y ↦ (Θ y).submatrix (e ∘ Sum.inl) (e ∘ Sum.inr)
    let Θ₂₁ : (Fin N → ℝ) → Matrix (Fin q) (Fin p) ℝ :=
      fun y ↦ (Θ y).submatrix (e ∘ Sum.inr) (e ∘ Sum.inl)
    let Θ₂₂ : (Fin N → ℝ) → Matrix (Fin q) (Fin q) ℝ :=
      fun y ↦ (Θ y).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)
    let Ω₁ : (Fin N → ℝ) → Fin p → E := fun y i ↦ ![Xa y, Xb y, Xc y] (e (Sum.inl i))
    let Ω₂ : (Fin N → ℝ) → Fin q → E := fun y j ↦ ![Xa y, Xb y, Xc y] (e (Sum.inr j))
    let φ₁ : (Fin N → ℝ) → Fin p → ℝ := fun y i ↦ ![θa y, θb y, θc y] (e (Sum.inl i))
    let φ₂ : (Fin N → ℝ) → Fin q → ℝ := fun y j ↦ ![θa y, θb y, θc y] (e (Sum.inr j))
    fundamentalTransformR (fundamentalTransformR r Ω₁ Θ₁₁ φ₁)
        (schurVecPot Ω₂ Ω₁ Θ₁₁ Θ₁₂) (schurMatPot Θ₂₂ Θ₂₁ Θ₁₁ Θ₁₂)
        (schurColPot φ₂ Θ₂₁ Θ₁₁ φ₁) x =
      fundSuperposition3R r Xa Xb Xc θa θb θc Θ x := by
  extract_lets Θ₁₁ Θ₁₂ Θ₂₁ Θ₂₂ Ω₁ Ω₂ φ₁ φ₂
  have hblock : ∀ y, splitBlockMatrix Θ₁₁ Θ₁₂ Θ₂₁ Θ₂₂ y = (Θ y).submatrix e e := by
    intro y; ext i j; rw [splitBlockMatrix_apply]
    rcases i with i | i <;> rcases j with j | j <;> rfl
  have hfull : IsUnit (splitBlockMatrix Θ₁₁ Θ₁₂ Θ₂₁ Θ₂₂ x) := by
    rw [hblock]; exact (Matrix.isUnit_submatrix_equiv e e).mpr hΘ
  have hS : IsUnit (schurMatPot Θ₂₂ Θ₂₁ Θ₁₁ Θ₁₂ x) :=
    (isUnit_splitBlockMatrix_iff Θ₁₁ Θ₁₂ Θ₂₁ Θ₂₂ h11).mp hfull
  have hsup := (fundamentalTransformSuperposition_eq r (fun _ _ ↦ 0) (fun _ _ ↦ 0)
    (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
    Ω₁ Ω₂ Θ₁₁ Θ₁₂ Θ₂₁ Θ₂₂ φ₁ φ₂ h11 hS).1
  have heqΩ : splitVecE Ω₁ Ω₂ = fun y ↦ (![Xa y, Xb y, Xc y] ∘ e) := by
    ext y k; rw [splitVecE_apply]; rcases k with i | j <;> rfl
  have heqφ : splitVecE φ₁ φ₂ = fun y ↦ (![θa y, θb y, θc y] ∘ e) := by
    ext y k; rw [splitVecE_apply]; rcases k with i | j <;> rfl
  rw [← hsup, heqΩ, heqφ, funext hblock, fundSuperposition3R_eq_vectorial]
  exact fundamentalTransformR_submatrix_equiv e r (fun y ↦ ![Xa y, Xb y, Xc y]) Θ
    (fun y ↦ ![θa y, θb y, θc y]) x

/-- **Order-independent Schur composition (`{a, b}` then `{c}`)**: applying `K = 2`
superposition for `{a, b}` first and then `{c}` with Schur-reduced data `(schurVecPot,
schurMatPot, schurColPot)` yields `fundSuperposition3R` with zero new integration constants. -/
theorem fundSuperposition3R_eq_iterated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r Xa Xb Xc : (Fin N → ℝ) → E) (θa θb θc : (Fin N → ℝ) → ℝ)
    (Θ : (Fin N → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) {x : Fin N → ℝ}
    (hdet12 : Θ x 0 0 * Θ x 1 1 - Θ x 0 1 * Θ x 1 0 ≠ 0) (hΘ : IsUnit (Θ x)) :
    let Θab : (Fin N → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun y ↦ Matrix.of fun i j ↦
      Θ y i.castSucc j.castSucc
    let Θac : (Fin N → ℝ) → Matrix (Fin 2) (Fin 1) ℝ := fun y ↦ Matrix.of fun i _ ↦
      Θ y i.castSucc 2
    let Θca : (Fin N → ℝ) → Matrix (Fin 1) (Fin 2) ℝ := fun y ↦ Matrix.of fun _ j ↦
      Θ y 2 j.castSucc
    let Θcc : (Fin N → ℝ) → Matrix (Fin 1) (Fin 1) ℝ := fun y ↦ Matrix.of fun _ _ ↦ Θ y 2 2
    let Ωab : (Fin N → ℝ) → Fin 2 → E := fun y ↦ ![Xa y, Xb y]
    let Ωc : (Fin N → ℝ) → Fin 1 → E := fun y _ ↦ Xc y
    let φab : (Fin N → ℝ) → Fin 2 → ℝ := fun y ↦ ![θa y, θb y]
    let φc : (Fin N → ℝ) → Fin 1 → ℝ := fun y _ ↦ θc y
    fundamentalTransformR
        (fundSuperposition2R r Xa Xb θa θb (fun y ↦ Θ y 0 0) (fun y ↦ Θ y 0 1)
          (fun y ↦ Θ y 1 0) (fun y ↦ Θ y 1 1))
        (schurVecPot Ωc Ωab Θab Θac) (schurMatPot Θcc Θca Θab Θac)
        (schurColPot φc Θca Θab φab) x =
      fundSuperposition3R r Xa Xb Xc θa θb θc Θ x := by
  extract_lets Θab Θac Θca Θcc Ωab Ωc φab φc
  let e := fin2SumFin1EquivFin3
  have hΘab : Θab = fun y ↦ (Θ y).submatrix (e ∘ Sum.inl) (e ∘ Sum.inl) := by
    funext y; ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hΘac : Θac = fun y ↦ (Θ y).submatrix (e ∘ Sum.inl) (e ∘ Sum.inr) := by
    funext y; ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hΘca : Θca = fun y ↦ (Θ y).submatrix (e ∘ Sum.inr) (e ∘ Sum.inl) := by
    funext y; ext i j; fin_cases i; fin_cases j <;> rfl
  have hΘcc : Θcc = fun y ↦ (Θ y).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr) := by
    funext y; ext i j; fin_cases i; fin_cases j; rfl
  have hΩab : Ωab = fun y i ↦ ![Xa y, Xb y, Xc y] (e (Sum.inl i)) := by
    funext y i; fin_cases i <;> rfl
  have hΩc : Ωc = fun y j ↦ ![Xa y, Xb y, Xc y] (e (Sum.inr j)) := by
    funext y j; fin_cases j; rfl
  have hφab : φab = fun y i ↦ ![θa y, θb y, θc y] (e (Sum.inl i)) := by
    funext y i; fin_cases i <;> rfl
  have hφc : φc = fun y j ↦ ![θa y, θb y, θc y] (e (Sum.inr j)) := by
    funext y j; fin_cases j; rfl
  have h11 : IsUnit ((Θ x).submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
    simpa [e, fin2SumFin1EquivFin3] using hdet12.isUnit
  have h2eq : fundSuperposition2R r Xa Xb θa θb (fun y ↦ Θ y 0 0) (fun y ↦ Θ y 0 1)
      (fun y ↦ Θ y 1 0) (fun y ↦ Θ y 1 1) x = fundamentalTransformR r Ωab Θab φab x := by
    refine (fundSuperposition2R_eq_vectorial r Xa Xb θa θb (fun y ↦ Θ y 0 0)
      (fun y ↦ Θ y 0 1) (fun y ↦ Θ y 1 0) (fun y ↦ Θ y 1 1) hdet12).trans ?_
    congr 1; funext y; ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [fundamentalTransformR_apply, h2eq, ← fundamentalTransformR_apply,
    hΘab, hΘac, hΘca, hΘcc, hΩab, hΩc, hφab, hφc]
  exact fundSuperposition3R_eq_iterated_gen e r Xa Xb Xc θa θb θc Θ h11 hΘ

/-- Scalar-step form of `fundSuperposition3R_eq_iterated`: applying `scalarFundamentalTransformR`
to `r^{a,b}` with the `{a, b}`-Schur-reduced vector, column, and `1 × 1` matrix potentials yields
`fundSuperposition3R`. -/
theorem fundSuperposition3R_eq_iterated_scalar {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (r Xa Xb Xc : (Fin N → ℝ) → E) (θa θb θc : (Fin N → ℝ) → ℝ)
    (Θ : (Fin N → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) {x : Fin N → ℝ}
    (hdet12 : Θ x 0 0 * Θ x 1 1 - Θ x 0 1 * Θ x 1 0 ≠ 0) (hΘ : IsUnit (Θ x)) :
    scalarFundamentalTransformR
        (fundSuperposition2R r Xa Xb θa θb (fun y ↦ Θ y 0 0) (fun y ↦ Θ y 0 1)
          (fun y ↦ Θ y 1 0) (fun y ↦ Θ y 1 1))
        (fun y ↦ schurVecPot (fun y _ ↦ Xc y) (fun y ↦ ![Xa y, Xb y])
          (fun y ↦ Matrix.of fun i j : Fin 2 ↦ Θ y i.castSucc j.castSucc)
          (fun y ↦ Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ Θ y i.castSucc 2) y 0)
        (fun y ↦ schurColPot (fun y (_ : Fin 1) ↦ θc y)
          (fun y ↦ Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ Θ y 2 j.castSucc)
          (fun y ↦ Matrix.of fun i j : Fin 2 ↦ Θ y i.castSucc j.castSucc)
          (fun y ↦ ![θa y, θb y]) y 0)
        (fun y ↦ schurMatPot (fun y ↦ Matrix.of fun (_ _ : Fin 1) ↦ Θ y 2 2)
          (fun y ↦ Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ Θ y 2 j.castSucc)
          (fun y ↦ Matrix.of fun i j : Fin 2 ↦ Θ y i.castSucc j.castSucc)
          (fun y ↦ Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ Θ y i.castSucc 2) y 0 0) x =
      fundSuperposition3R r Xa Xb Xc θa θb θc Θ x := by
  rw [scalarFundamentalTransformR_eq_vectorial]
  have hM : (fun y ↦ Matrix.of fun (_ _ : Fin 1) ↦
      schurMatPot (fun y ↦ Matrix.of fun (_ _ : Fin 1) ↦ Θ y 2 2)
        (fun y ↦ Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ Θ y 2 j.castSucc)
        (fun y ↦ Matrix.of fun i j : Fin 2 ↦ Θ y i.castSucc j.castSucc)
        (fun y ↦ Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ Θ y i.castSucc 2) y 0 0) =
      schurMatPot (fun y ↦ Matrix.of fun (_ _ : Fin 1) ↦ Θ y 2 2)
        (fun y ↦ Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ Θ y 2 j.castSucc)
        (fun y ↦ Matrix.of fun i j : Fin 2 ↦ Θ y i.castSucc j.castSucc)
        (fun y ↦ Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ Θ y i.castSucc 2) := by
    funext y; ext p q; fin_cases p; fin_cases q; rfl
  have hV : (fun y (_ : Fin 1) ↦ schurVecPot (fun y _ ↦ Xc y) (fun y ↦ ![Xa y, Xb y])
      (fun y ↦ Matrix.of fun i j : Fin 2 ↦ Θ y i.castSucc j.castSucc)
      (fun y ↦ Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ Θ y i.castSucc 2) y 0) =
      schurVecPot (fun y _ ↦ Xc y) (fun y ↦ ![Xa y, Xb y])
        (fun y ↦ Matrix.of fun i j : Fin 2 ↦ Θ y i.castSucc j.castSucc)
        (fun y ↦ Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ Θ y i.castSucc 2) := by
    funext y p; fin_cases p; rfl
  have hC : (fun y (_ : Fin 1) ↦ schurColPot (fun y (_ : Fin 1) ↦ θc y)
      (fun y ↦ Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ Θ y 2 j.castSucc)
      (fun y ↦ Matrix.of fun i j : Fin 2 ↦ Θ y i.castSucc j.castSucc)
      (fun y ↦ ![θa y, θb y]) y 0) =
      schurColPot (fun y (_ : Fin 1) ↦ θc y)
        (fun y ↦ Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ Θ y 2 j.castSucc)
        (fun y ↦ Matrix.of fun i j : Fin 2 ↦ Θ y i.castSucc j.castSucc)
        (fun y ↦ ![θa y, θb y]) := by
    funext y p; fin_cases p; rfl
  rw [hM, hV, hC]
  exact fundSuperposition3R_eq_iterated r Xa Xb Xc θa θb θc Θ hdet12 hΘ

/-- **Order-independent Schur composition (`{a}` then `{b, c}`)**: applying the scalar transform
along `a` first and then the `Fin 2` `{b, c}` Schur reduction equals `fundSuperposition3R`. -/
theorem fundSuperposition3R_eq_iterated_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r Xa Xb Xc : (Fin N → ℝ) → E) (θa θb θc : (Fin N → ℝ) → ℝ)
    (Θ : (Fin N → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) {x : Fin N → ℝ}
    (h00 : Θ x 0 0 ≠ 0) (hΘ : IsUnit (Θ x)) :
    let Θa : (Fin N → ℝ) → Matrix (Fin 1) (Fin 1) ℝ := fun y ↦ Matrix.of fun _ _ ↦ Θ y 0 0
    let Θabc : (Fin N → ℝ) → Matrix (Fin 1) (Fin 2) ℝ := fun y ↦ Matrix.of fun _ j ↦
      Θ y 0 j.succ
    let Θbca : (Fin N → ℝ) → Matrix (Fin 2) (Fin 1) ℝ := fun y ↦ Matrix.of fun i _ ↦
      Θ y i.succ 0
    let Θbc : (Fin N → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun y ↦ Matrix.of fun i j ↦
      Θ y i.succ j.succ
    let Ωa : (Fin N → ℝ) → Fin 1 → E := fun y _ ↦ Xa y
    let Ωbc : (Fin N → ℝ) → Fin 2 → E := fun y ↦ ![Xb y, Xc y]
    let φa : (Fin N → ℝ) → Fin 1 → ℝ := fun y _ ↦ θa y
    let φbc : (Fin N → ℝ) → Fin 2 → ℝ := fun y ↦ ![θb y, θc y]
    fundamentalTransformR (scalarFundamentalTransformR r Xa θa (fun y ↦ Θ y 0 0))
        (schurVecPot Ωbc Ωa Θa Θabc) (schurMatPot Θbc Θbca Θa Θabc)
        (schurColPot φbc Θbca Θa φa) x =
      fundSuperposition3R r Xa Xb Xc θa θb θc Θ x := by
  extract_lets Θa Θabc Θbca Θbc Ωa Ωbc φa φbc
  let e := fin1SumFin2EquivFin3
  have hΘa : Θa = fun y ↦ (Θ y).submatrix (e ∘ Sum.inl) (e ∘ Sum.inl) := by
    funext y; ext i j; fin_cases i; fin_cases j; rfl
  have hΘabc : Θabc = fun y ↦ (Θ y).submatrix (e ∘ Sum.inl) (e ∘ Sum.inr) := by
    funext y; ext i j; fin_cases i; fin_cases j <;> rfl
  have hΘbca : Θbca = fun y ↦ (Θ y).submatrix (e ∘ Sum.inr) (e ∘ Sum.inl) := by
    funext y; ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hΘbc : Θbc = fun y ↦ (Θ y).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr) := by
    funext y; ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hΩa : Ωa = fun y i ↦ ![Xa y, Xb y, Xc y] (e (Sum.inl i)) := by
    funext y i; fin_cases i; rfl
  have hΩbc : Ωbc = fun y j ↦ ![Xa y, Xb y, Xc y] (e (Sum.inr j)) := by
    funext y j; fin_cases j <;> rfl
  have hφa : φa = fun y i ↦ ![θa y, θb y, θc y] (e (Sum.inl i)) := by
    funext y i; fin_cases i; rfl
  have hφbc : φbc = fun y j ↦ ![θa y, θb y, θc y] (e (Sum.inr j)) := by
    funext y j; fin_cases j <;> rfl
  have h11 : IsUnit ((Θ x).submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_unique]
    simpa [e, fin1SumFin2EquivFin3] using h00.isUnit
  have h1eq := scalarFundamentalTransformR_eq_vectorial r Xa θa (fun y ↦ Θ y 0 0) x
  rw [fundamentalTransformR_apply, h1eq, ← fundamentalTransformR_apply,
    hΘa, hΘabc, hΘbca, hΘbc, hΩa, hΩbc, hφa, hφbc]
  exact fundSuperposition3R_eq_iterated_gen e r Xa Xb Xc θa θb θc Θ h11 hΘ

/-- **No new integration constants on an open convex box**: any `C¹` potentials
`(φc', Θcc', Ωc')` for the `{a, b}`-Schur-reduced Darboux data on `Set.univ.pi I` that match
`(schurColPot, schurMatPot, schurVecPot)` at one base point `x₀` determine the iterated
transform to be identically equal to `fundSuperposition3R` throughout `Set.univ.pi I`. -/
theorem fundSuperposition3R_no_new_constants_on_box {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {I : Fin N → Set ℝ} (hI : ∀ m : Fin N, IsOpen (I m) ∧ Convex ℝ (I m))
    {x₀ : Fin N → ℝ} (hx₀ : x₀ ∈ Set.univ.pi I)
    {r Xa Xb Xc : (Fin N → ℝ) → E} {X : Fin N → (Fin N → ℝ) → E}
    {h : Fin N → (Fin N → ℝ) → ℝ} {Ya Ysa : Fin N → (Fin N → ℝ) → Fin 2 → ℝ}
    {Yc Ysc : Fin N → (Fin N → ℝ) → Fin 1 → ℝ} {θa θb θc : (Fin N → ℝ) → ℝ}
    {Θ : (Fin N → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {Ωc' : (Fin N → ℝ) → Fin 1 → E} {Θcc' : (Fin N → ℝ) → Matrix (Fin 1) (Fin 1) ℝ}
    {φc' : (Fin N → ℝ) → Fin 1 → ℝ}
    (hΘ_cd : ContDiffOn ℝ 1 Θ (Set.univ.pi I))
    (hΘcc'_cd : ContDiffOn ℝ 1 Θcc' (Set.univ.pi I))
    (hθa_cd : ContDiffOn ℝ 1 θa (Set.univ.pi I)) (hθb_cd : ContDiffOn ℝ 1 θb (Set.univ.pi I))
    (hθc_cd : ContDiffOn ℝ 1 θc (Set.univ.pi I))
    (hφc'_cd : ∀ q, ContDiffOn ℝ 1 (fun y ↦ φc' y q) (Set.univ.pi I))
    (hXa_cd : ContDiffOn ℝ 1 Xa (Set.univ.pi I)) (hXb_cd : ContDiffOn ℝ 1 Xb (Set.univ.pi I))
    (hXc_cd : ContDiffOn ℝ 1 Xc (Set.univ.pi I))
    (hΩc'_cd : ∀ q, ContDiffOn ℝ 1 (fun y ↦ Ωc' y q) (Set.univ.pi I))
    (hdet12 : ∀ y ∈ Set.univ.pi I, Θ y 0 0 * Θ y 1 1 - Θ y 0 1 * Θ y 1 0 ≠ 0)
    (hΘ_unit : ∀ y ∈ Set.univ.pi I, IsUnit (Θ y))
    (hΘab : IsMatrixPotentialOn (Set.univ.pi I) Ya Ysa
      (fun y ↦ Matrix.of fun i j : Fin 2 ↦ Θ y i.castSucc j.castSucc))
    (hΘac : IsMatrixPotentialOn (Set.univ.pi I) Ya Ysc
      (fun y ↦ Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ Θ y i.castSucc 2))
    (hΘca : IsMatrixPotentialOn (Set.univ.pi I) Yc Ysa
      (fun y ↦ Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ Θ y 2 j.castSucc))
    (hΘcc : IsMatrixPotentialOn (Set.univ.pi I) Yc Ysc
      (fun y ↦ Matrix.of fun (_ _ : Fin 1) ↦ Θ y 2 2))
    (hφab : IsColPotentialOn (Set.univ.pi I) Ya h (fun y ↦ ![θa y, θb y]))
    (hφc : IsColPotentialOn (Set.univ.pi I) Yc h (fun y (_ : Fin 1) ↦ θc y))
    (hΩab : IsVecPotentialOn (Set.univ.pi I) X Ysa (fun y ↦ ![Xa y, Xb y]))
    (hΩc : IsVecPotentialOn (Set.univ.pi I) X Ysc (fun y (_ : Fin 1) ↦ Xc y))
    (hφc' : IsColPotentialOn (Set.univ.pi I)
      (schurLinData Yc (fun y ↦ Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ Θ y 2 j.castSucc)
        (fun y ↦ Matrix.of fun i j : Fin 2 ↦ Θ y i.castSucc j.castSucc) Ya)
      (fundamentalTransformH h Ysa
        (fun y ↦ Matrix.of fun i j : Fin 2 ↦ Θ y i.castSucc j.castSucc)
        (fun y ↦ ![θa y, θb y])) φc')
    (hΘcc' : IsMatrixPotentialOn (Set.univ.pi I)
      (schurLinData Yc (fun y ↦ Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ Θ y 2 j.castSucc)
        (fun y ↦ Matrix.of fun i j : Fin 2 ↦ Θ y i.castSucc j.castSucc) Ya)
      (schurAdjData Ysc Ysa
        (fun y ↦ Matrix.of fun i j : Fin 2 ↦ Θ y i.castSucc j.castSucc)
        (fun y ↦ Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ Θ y i.castSucc 2)) Θcc')
    (hΩc' : IsVecPotentialOn (Set.univ.pi I)
      (fundamentalTransformX X (fun y ↦ ![Xa y, Xb y])
        (fun y ↦ Matrix.of fun i j : Fin 2 ↦ Θ y i.castSucc j.castSucc) Ya)
      (schurAdjData Ysc Ysa
        (fun y ↦ Matrix.of fun i j : Fin 2 ↦ Θ y i.castSucc j.castSucc)
        (fun y ↦ Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ Θ y i.castSucc 2)) Ωc')
    (hφ₀ : φc' x₀ = schurColPot (fun y (_ : Fin 1) ↦ θc y)
      (fun y ↦ Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ Θ y 2 j.castSucc)
      (fun y ↦ Matrix.of fun i j : Fin 2 ↦ Θ y i.castSucc j.castSucc)
      (fun y ↦ ![θa y, θb y]) x₀)
    (hΘ₀ : Θcc' x₀ = schurMatPot (fun y ↦ Matrix.of fun (_ _ : Fin 1) ↦ Θ y 2 2)
      (fun y ↦ Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ Θ y 2 j.castSucc)
      (fun y ↦ Matrix.of fun i j : Fin 2 ↦ Θ y i.castSucc j.castSucc)
      (fun y ↦ Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ Θ y i.castSucc 2) x₀)
    (hΩ₀ : Ωc' x₀ = schurVecPot (fun y (_ : Fin 1) ↦ Xc y) (fun y ↦ ![Xa y, Xb y])
      (fun y ↦ Matrix.of fun i j : Fin 2 ↦ Θ y i.castSucc j.castSucc)
      (fun y ↦ Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ Θ y i.castSucc 2) x₀) :
    ∀ x ∈ Set.univ.pi I,
      fundamentalTransformR
          (fundSuperposition2R r Xa Xb θa θb (fun y ↦ Θ y 0 0) (fun y ↦ Θ y 0 1)
            (fun y ↦ Θ y 1 0) (fun y ↦ Θ y 1 1))
          Ωc' Θcc' φc' x =
        fundSuperposition3R r Xa Xb Xc θa θb θc Θ x := by
  let U := Set.univ.pi I
  have hmat_cd : ∀ {K L : Type} [Fintype K] [Fintype L] (idx : K → Fin 3) (jdx : L → Fin 3),
      ContDiffOn ℝ 1 (fun y ↦ Matrix.of fun i j ↦ Θ y (idx i) (jdx j)) U := fun idx jdx ↦
    ({ toFun := fun M ↦ Matrix.of fun i j ↦ M (idx i) (jdx j)
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl
       cont := continuous_matrix fun i j ↦ (continuous_apply (jdx j)).comp
         ((continuous_apply (idx i)).comp continuous_id) } :
      Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] Matrix _ _ ℝ).contDiff.comp_contDiffOn hΘ_cd
  have hφab_cd : ∀ p : Fin 2, ContDiffOn ℝ 1 (fun y ↦ ![θa y, θb y] p) U := fun p ↦ by
    fin_cases p <;> [exact hθa_cd; exact hθb_cd]
  have hΩab_cd : ∀ p : Fin 2, ContDiffOn ℝ 1 (fun y ↦ ![Xa y, Xb y] p) U := fun p ↦ by
    fin_cases p <;> [exact hXa_cd; exact hXb_cd]
  have hΘab_unit : ∀ y ∈ U, IsUnit (Matrix.of fun i j : Fin 2 ↦ Θ y i.castSucc j.castSucc) :=
    fun y hy ↦ by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
      exact (hdet12 y hy).isUnit
  have heq := schurPotentials_eq_of_eq_at hI hx₀ (hmat_cd Fin.castSucc Fin.castSucc)
    (hmat_cd Fin.castSucc (fun _ ↦ 2)) (hmat_cd (fun _ ↦ 2) Fin.castSucc)
    (hmat_cd (fun _ ↦ 2) (fun _ ↦ 2)) hΘcc'_cd hφab_cd (fun _ ↦ hθc_cd) hφc'_cd
    hΩab_cd (fun _ ↦ hXc_cd) hΩc'_cd hΘab_unit hΘab hΘac hΘca hΘcc hφab hφc hΩab hΩc
    hφc' hΘcc' hΩc' hφ₀ hΘ₀ hΩ₀
  intro x hx
  obtain ⟨h1, h2, h3⟩ := heq x hx
  rw [fundamentalTransformR_apply, h1, h2, h3, ← fundamentalTransformR_apply]
  exact fundSuperposition3R_eq_iterated r Xa Xb Xc θa θb θc Θ (hdet12 x hx) (hΘ_unit x hx)

end SuperpositionK3

/-! ### 2. Extended Theorem of Permutability (`K = 3`) -/

section ExtendedPermutability

variable {N : ℕ}

/-- Swapping the two indices leaves `fundSuperposition2R` unchanged unconditionally. -/
theorem fundSuperposition2R_swap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r Xa Xb : (Fin N → ℝ) → E) (θa θb θaa θab θba θbb : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) :
    fundSuperposition2R r Xb Xa θb θa θbb θba θab θaa x =
      fundSuperposition2R r Xa Xb θa θb θaa θab θba θbb x := by
  have hd : θbb x * θaa x - θba x * θab x = θaa x * θbb x - θab x * θba x := by ring
  rw [fundSuperposition2R_apply, fundSuperposition2R_apply, hd]
  module

private lemma fundSuperposition3R_swap01 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r Xa Xb Xc : (Fin N → ℝ) → E) (θa θb θc : (Fin N → ℝ) → ℝ)
    (Θ : (Fin N → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (x : Fin N → ℝ) :
    fundSuperposition3R r Xb Xa Xc θb θa θc
        (fun y ↦ (Θ y).submatrix (Equiv.swap (0 : Fin 3) 1) (Equiv.swap (0 : Fin 3) 1)) x =
      fundSuperposition3R r Xa Xb Xc θa θb θc Θ x := by
  rw [fundSuperposition3R_eq_vectorial, fundSuperposition3R_eq_vectorial]
  have hX : (fun y ↦ ![Xb y, Xa y, Xc y]) =
      (fun y ↦ ![Xa y, Xb y, Xc y] ∘ Equiv.swap (0 : Fin 3) 1) := by
    funext y i; fin_cases i <;> rfl
  have hθ : (fun y ↦ ![θb y, θa y, θc y]) =
      (fun y ↦ ![θa y, θb y, θc y] ∘ Equiv.swap (0 : Fin 3) 1) := by
    funext y i; fin_cases i <;> rfl
  rw [hX, hθ]
  exact fundamentalTransformR_submatrix_equiv (Equiv.swap (0 : Fin 3) 1) r
    (fun y ↦ ![Xa y, Xb y, Xc y]) Θ (fun y ↦ ![θa y, θb y, θc y]) x

private lemma fundSuperposition3R_swap02 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r Xa Xb Xc : (Fin N → ℝ) → E) (θa θb θc : (Fin N → ℝ) → ℝ)
    (Θ : (Fin N → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (x : Fin N → ℝ) :
    fundSuperposition3R r Xc Xb Xa θc θb θa
        (fun y ↦ (Θ y).submatrix (Equiv.swap (0 : Fin 3) 2) (Equiv.swap (0 : Fin 3) 2)) x =
      fundSuperposition3R r Xa Xb Xc θa θb θc Θ x := by
  rw [fundSuperposition3R_eq_vectorial, fundSuperposition3R_eq_vectorial]
  have hX : (fun y ↦ ![Xc y, Xb y, Xa y]) =
      (fun y ↦ ![Xa y, Xb y, Xc y] ∘ Equiv.swap (0 : Fin 3) 2) := by
    funext y i; fin_cases i <;> rfl
  have hθ : (fun y ↦ ![θc y, θb y, θa y]) =
      (fun y ↦ ![θa y, θb y, θc y] ∘ Equiv.swap (0 : Fin 3) 2) := by
    funext y i; fin_cases i <;> rfl
  rw [hX, hθ]
  exact fundamentalTransformR_submatrix_equiv (Equiv.swap (0 : Fin 3) 2) r
    (fun y ↦ ![Xa y, Xb y, Xc y]) Θ (fun y ↦ ![θa y, θb y, θc y]) x

private def affComb3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r0 X0 X1 X2 : E) (u : Fin 3 → ℝ) : E :=
  r0 - (u 0 • X0 + u 1 • X1 + u 2 • X2)

private lemma affComb3_comb {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r0 X0 X1 X2 : E) (u0 u1 u2 : Fin 3 → ℝ) (c1 c2 : ℝ) :
    affComb3 r0 X0 X1 X2 u0 +
        c1 • (affComb3 r0 X0 X1 X2 u1 - affComb3 r0 X0 X1 X2 u0) +
        c2 • (affComb3 r0 X0 X1 X2 u2 - affComb3 r0 X0 X1 X2 u0) =
      affComb3 r0 X0 X1 X2 (fun i ↦ u0 i + c1 * (u1 i - u0 i) + c2 * (u2 i - u0 i)) := by
  dsimp [affComb3]; module

private lemma mem_affineSpan_three_comb {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p p₀ p₁ p₂ : E} (hp : p ∈ affineSpan ℝ ({p₀, p₁, p₂} : Set E)) :
    ∃ c₁ c₂ : ℝ, p = p₀ + c₁ • (p₁ - p₀) + c₂ • (p₂ - p₀) := by
  have hv : p -ᵥ p₀ ∈ vectorSpan ℝ ({p₀, p₁, p₂} : Set E) := by
    rw [← direction_affineSpan]
    exact AffineSubspace.vsub_mem_direction hp (mem_affineSpan ℝ (by simp))
  rw [vectorSpan_eq_span_vsub_set_right ℝ (by simp : p₀ ∈ ({p₀, p₁, p₂} : Set E))] at hv
  have himg : ((· -ᵥ p₀) '' ({p₀, p₁, p₂} : Set E)) = {0, p₁ - p₀, p₂ - p₀} := by
    ext v; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, vsub_eq_sub]
    exact ⟨by rintro ⟨w, rfl | rfl | rfl, rfl⟩ <;> simp,
      by rintro (rfl | rfl | rfl)
         · exact ⟨p₀, Or.inl rfl, sub_self p₀⟩
         · exact ⟨p₁, Or.inr (Or.inl rfl), rfl⟩
         · exact ⟨p₂, Or.inr (Or.inr rfl), rfl⟩⟩
  rw [himg, Submodule.span_insert_zero, Submodule.mem_span_pair] at hv
  rcases hv with ⟨c₁, c₂, hc⟩
  rw [vsub_eq_sub] at hc
  refine ⟨c₁, c₂, ?_⟩
  calc p = p₀ + (p - p₀) := (add_sub_cancel p₀ p).symm
    _ = p₀ + c₁ • (p₁ - p₀) + c₂ • (p₂ - p₀) := by rw [← hc, add_assoc]

private lemma comb_mem_affineSpan_three {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p p₀ p₁ p₂ : E} (c₁ c₂ : ℝ) (hp : p = p₀ + c₁ • (p₁ - p₀) + c₂ • (p₂ - p₀)) :
    p ∈ affineSpan ℝ ({p₀, p₁, p₂} : Set E) := by
  let S : Set E := {p₀, p₁, p₂}
  have hp₀ : p₀ ∈ affineSpan ℝ S := mem_affineSpan ℝ (by simp [S])
  have hp₁ : p₁ ∈ affineSpan ℝ S := mem_affineSpan ℝ (by simp [S])
  have hp₂ : p₂ ∈ affineSpan ℝ S := mem_affineSpan ℝ (by simp [S])
  have hv : p -ᵥ p₀ ∈ (affineSpan ℝ S).direction := by
    change p - p₀ ∈ (affineSpan ℝ S).direction
    rw [hp, show p₀ + c₁ • (p₁ - p₀) + c₂ • (p₂ - p₀) - p₀ =
      c₁ • (p₁ - p₀) + c₂ • (p₂ - p₀) by abel]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction hp₁ hp₀))
      (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction hp₂ hp₀))
  simpa only [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hv hp₀

private lemma face0_core {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r Xa Xb Xc : (Fin N → ℝ) → E) (θa θb θc : (Fin N → ℝ) → ℝ)
    (Θ : (Fin N → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) {x : Fin N → ℝ}
    (h00 : Θ x 0 0 ≠ 0)
    (hdet12 : Θ x 0 0 * Θ x 1 1 - Θ x 0 1 * Θ x 1 0 ≠ 0)
    (hdet13 : Θ x 0 0 * Θ x 2 2 - Θ x 0 2 * Θ x 2 0 ≠ 0) :
    (IsUnit (Θ x) →
      schurScalarPot θb (fun y ↦ Θ y 1 0) (fun y ↦ Θ y 0 0) θa x ≠ 0 →
      schurScalarPot θc (fun y ↦ Θ y 2 0) (fun y ↦ Θ y 0 0) θa x ≠ 0 →
      fundSuperposition3R r Xa Xb Xc θa θb θc Θ x ∈
        affineSpan ℝ ({scalarFundamentalTransformR r Xa θa (fun y ↦ Θ y 0 0) x,
          fundSuperposition2R r Xa Xb θa θb (fun y ↦ Θ y 0 0) (fun y ↦ Θ y 0 1)
            (fun y ↦ Θ y 1 0) (fun y ↦ Θ y 1 1) x,
          fundSuperposition2R r Xa Xc θa θc (fun y ↦ Θ y 0 0) (fun y ↦ Θ y 0 2)
            (fun y ↦ Θ y 2 0) (fun y ↦ Θ y 2 2) x} : Set E)) ∧
    (LinearIndependent ℝ ![Xa x, Xb x, Xc x] →
      schurScalarPot θb (fun y ↦ Θ y 1 0) (fun y ↦ Θ y 0 0) θa x ≠ 0 →
      schurScalarPot θc (fun y ↦ Θ y 2 0) (fun y ↦ Θ y 0 0) θa x ≠ 0 →
      ¬ Collinear ℝ ({scalarFundamentalTransformR r Xa θa (fun y ↦ Θ y 0 0) x,
        fundSuperposition2R r Xa Xb θa θb (fun y ↦ Θ y 0 0) (fun y ↦ Θ y 0 1)
          (fun y ↦ Θ y 1 0) (fun y ↦ Θ y 1 1) x,
        fundSuperposition2R r Xa Xc θa θc (fun y ↦ Θ y 0 0) (fun y ↦ Θ y 0 2)
          (fun y ↦ Θ y 2 0) (fun y ↦ Θ y 2 2) x} : Set E)) ∧
    (∀ p ∈ affineSpan ℝ ({scalarFundamentalTransformR r Xa θa (fun y ↦ Θ y 0 0) x,
        fundSuperposition2R r Xa Xb θa θb (fun y ↦ Θ y 0 0) (fun y ↦ Θ y 0 1)
          (fun y ↦ Θ y 1 0) (fun y ↦ Θ y 1 1) x,
        fundSuperposition2R r Xa Xc θa θc (fun y ↦ Θ y 0 0) (fun y ↦ Θ y 0 2)
          (fun y ↦ Θ y 2 0) (fun y ↦ Θ y 2 2) x} : Set E),
      ∃ u : Fin 3 → ℝ, p = affComb3 (r x) (Xa x) (Xb x) (Xc x) u ∧ (Θ x *ᵥ u) 0 = θa x) := by
  let d12 := Θ x 0 0 * Θ x 1 1 - Θ x 0 1 * Θ x 1 0
  let d13 := Θ x 0 0 * Θ x 2 2 - Θ x 0 2 * Θ x 2 0
  let u0 : Fin 3 → ℝ := ![θa x / Θ x 0 0, 0, 0]
  let u1 : Fin 3 → ℝ := ![(Θ x 1 1 * θa x - Θ x 0 1 * θb x) / d12,
    (Θ x 0 0 * θb x - Θ x 1 0 * θa x) / d12, 0]
  let u2 : Fin 3 → ℝ := ![(Θ x 2 2 * θa x - Θ x 0 2 * θc x) / d13, 0,
    (Θ x 0 0 * θc x - Θ x 2 0 * θa x) / d13]
  have hr0 : scalarFundamentalTransformR r Xa θa (fun y ↦ Θ y 0 0) x =
      affComb3 (r x) (Xa x) (Xb x) (Xc x) u0 := by
    rw [scalarFundamentalTransformR_apply]; dsimp [affComb3, u0]; module
  have hr1 : fundSuperposition2R r Xa Xb θa θb (fun y ↦ Θ y 0 0) (fun y ↦ Θ y 0 1)
      (fun y ↦ Θ y 1 0) (fun y ↦ Θ y 1 1) x = affComb3 (r x) (Xa x) (Xb x) (Xc x) u1 := by
    rw [fundSuperposition2R_apply]; dsimp [affComb3, u1, d12]; module
  have hr2 : fundSuperposition2R r Xa Xc θa θc (fun y ↦ Θ y 0 0) (fun y ↦ Θ y 0 2)
      (fun y ↦ Θ y 2 0) (fun y ↦ Θ y 2 2) x = affComb3 (r x) (Xa x) (Xb x) (Xc x) u2 := by
    rw [fundSuperposition2R_apply]; dsimp [affComb3, u2, d13]; module
  have hMu0 : (Θ x *ᵥ u0) 0 = θa x := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue, u0,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp; ring
  have hMu1 : (Θ x *ᵥ u1) 0 = θa x := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue, u1, d12,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hdet12]; ring
  have hMu2 : (Θ x *ᵥ u2) 0 = θa x := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue, u2, d13,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hdet13]; ring
  have hu1_ne : schurScalarPot θb (fun y ↦ Θ y 1 0) (fun y ↦ Θ y 0 0) θa x ≠ 0 → u1 1 ≠ 0 := by
    intro hsba; dsimp [u1]; refine div_ne_zero ?_ hdet12
    rw [schurScalarPot_apply] at hsba; intro h; apply hsba; field_simp; linear_combination h
  have hu2_ne : schurScalarPot θc (fun y ↦ Θ y 2 0) (fun y ↦ Θ y 0 0) θa x ≠ 0 → u2 2 ≠ 0 := by
    intro hsca; dsimp [u2]; refine div_ne_zero ?_ hdet13
    rw [schurScalarPot_apply] at hsca; intro h; apply hsca; field_simp; linear_combination h
  refine ⟨?_, ?_, ?_⟩
  · intro hΘ hsba hsca
    let v : Fin 3 → ℝ := (Θ x)⁻¹ *ᵥ ![θa x, θb x, θc x]
    let c1 := v 1 / u1 1; let c2 := v 2 / u2 2
    let w : Fin 3 → ℝ := fun i ↦ u0 i + c1 * (u1 i - u0 i) + c2 * (u2 i - u0 i)
    have hw1 : w 1 = v 1 := by
      have hu01 : u0 1 = 0 := rfl
      have hu21 : u2 1 = 0 := rfl
      calc w 1 = (v 1 / u1 1) * u1 1 := by dsimp [w, c1]; rw [hu01, hu21]; ring
        _ = v 1 := div_mul_cancel₀ (v 1) (hu1_ne hsba)
    have hw2 : w 2 = v 2 := by
      have hu02 : u0 2 = 0 := rfl
      have hu12 : u1 2 = 0 := rfl
      calc w 2 = (v 2 / u2 2) * u2 2 := by dsimp [w, c2]; rw [hu02, hu12]; ring
        _ = v 2 := div_mul_cancel₀ (v 2) (hu2_ne hsca)
    have hMv0 : (Θ x *ᵥ v) 0 = θa x := by
      dsimp [v]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hΘ),
        Matrix.one_mulVec]; rfl
    have hMw0 : (Θ x *ᵥ w) 0 = θa x := by
      have heq : Θ x *ᵥ w =
          Θ x *ᵥ u0 + c1 • (Θ x *ᵥ u1 - Θ x *ᵥ u0) + c2 • (Θ x *ᵥ u2 - Θ x *ᵥ u0) := by
        ext i; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.add_apply,
          Pi.smul_apply, Pi.sub_apply, smul_eq_mul, w]; ring
      rw [heq]; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rw [hMu0, hMu1, hMu2]; ring
    have hw0 : w 0 = v 0 := by
      have h0 : (Θ x *ᵥ w) 0 - (Θ x *ᵥ v) 0 = 0 := by rw [hMw0, hMv0, sub_self]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue, hw1, hw2] at h0
      have hmul0 : Θ x 0 0 * (w 0 - v 0) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left h00)
    have hvw : v = w := by ext i; fin_cases i <;> [exact hw0.symm; exact hw1.symm; exact hw2.symm]
    refine comb_mem_affineSpan_three c1 c2 ?_
    rw [hr0, hr1, hr2, show fundSuperposition3R r Xa Xb Xc θa θb θc Θ x =
      affComb3 (r x) (Xa x) (Xb x) (Xc x) v from rfl, hvw]
    exact (affComb3_comb (r x) (Xa x) (Xb x) (Xc x) u0 u1 u2 c1 c2).symm
  · intro hli hsba hsca
    let p0 := scalarFundamentalTransformR r Xa θa (fun y ↦ Θ y 0 0) x
    let p1 := fundSuperposition2R r Xa Xb θa θb (fun y ↦ Θ y 0 0) (fun y ↦ Θ y 0 1)
      (fun y ↦ Θ y 1 0) (fun y ↦ Θ y 1 1) x
    let p2 := fundSuperposition2R r Xa Xc θa θc (fun y ↦ Θ y 0 0) (fun y ↦ Θ y 0 2)
      (fun y ↦ Θ y 2 0) (fun y ↦ Θ y 2 2) x
    change ¬ Collinear ℝ ({p0, p1, p2} : Set E)
    rw [← affineIndependent_iff_not_collinear_set,
      affineIndependent_iff_linearIndependent_vsub ℝ ![p0, p1, p2] (0 : Fin 3),
      Fintype.linearIndependent_iff]
    intro g hg
    have huniv : (Finset.univ : Finset {i : Fin 3 // i ≠ 0}) =
        {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
    rw [huniv, Finset.sum_pair (by decide)] at hg
    simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val,
      vsub_eq_sub] at hg
    have hzero : (-(g ⟨1, by decide⟩ * (u1 0 - u0 0) + g ⟨2, by decide⟩ * (u2 0 - u0 0))) • Xa x +
        (-(g ⟨1, by decide⟩ * u1 1)) • Xb x + (-(g ⟨2, by decide⟩ * u2 2)) • Xc x = 0 := by
      rw [← hg]; dsimp only [p0, p1, p2]; rw [hr0, hr1, hr2]; dsimp [affComb3, u0, u1, u2]; module
    have hlin := Fintype.linearIndependent_iff.mp hli
      ![-(g ⟨1, by decide⟩ * (u1 0 - u0 0) + g ⟨2, by decide⟩ * (u2 0 - u0 0)),
        -(g ⟨1, by decide⟩ * u1 1), -(g ⟨2, by decide⟩ * u2 2)]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hlin
    rintro ⟨i, hi⟩; fin_cases i
    · exact absurd rfl hi
    · exact (mul_eq_zero.mp (neg_eq_zero.mp (hlin hzero 1))).resolve_right (hu1_ne hsba)
    · exact (mul_eq_zero.mp (neg_eq_zero.mp (hlin hzero 2))).resolve_right (hu2_ne hsca)
  · intro p hp
    obtain ⟨c₁, c₂, hc⟩ := mem_affineSpan_three_comb hp
    let u : Fin 3 → ℝ := fun i ↦ u0 i + c₁ * (u1 i - u0 i) + c₂ * (u2 i - u0 i)
    refine ⟨u, ?_, ?_⟩
    · rw [hc, hr0, hr1, hr2]; exact affComb3_comb (r x) (Xa x) (Xb x) (Xc x) u0 u1 u2 c₁ c₂
    · have heq : (Θ x *ᵥ u) 0 = (Θ x *ᵥ u0) 0 + c₁ * ((Θ x *ᵥ u1) 0 - (Θ x *ᵥ u0) 0) +
          c₂ * ((Θ x *ᵥ u2) 0 - (Θ x *ᵥ u0) 0) := by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, u]; ring
      rw [heq, hMu0, hMu1, hMu2]; ring

private lemma set_swap23 {α : Type*} (a b c : α) : ({a, c, b} : Set α) = {a, b, c} := by
  ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

private lemma face1_core {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r Xa Xb Xc : (Fin N → ℝ) → E) (θa θb θc : (Fin N → ℝ) → ℝ)
    (Θ : (Fin N → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) {x : Fin N → ℝ}
    (h11 : Θ x 1 1 ≠ 0)
    (hdet12 : Θ x 0 0 * Θ x 1 1 - Θ x 0 1 * Θ x 1 0 ≠ 0)
    (hdet23 : Θ x 1 1 * Θ x 2 2 - Θ x 1 2 * Θ x 2 1 ≠ 0) :
    (IsUnit (Θ x) →
      schurScalarPot θa (fun y ↦ Θ y 0 1) (fun y ↦ Θ y 1 1) θb x ≠ 0 →
      schurScalarPot θc (fun y ↦ Θ y 2 1) (fun y ↦ Θ y 1 1) θb x ≠ 0 →
      fundSuperposition3R r Xa Xb Xc θa θb θc Θ x ∈
        affineSpan ℝ ({scalarFundamentalTransformR r Xb θb (fun y ↦ Θ y 1 1) x,
          fundSuperposition2R r Xa Xb θa θb (fun y ↦ Θ y 0 0) (fun y ↦ Θ y 0 1)
            (fun y ↦ Θ y 1 0) (fun y ↦ Θ y 1 1) x,
          fundSuperposition2R r Xb Xc θb θc (fun y ↦ Θ y 1 1) (fun y ↦ Θ y 1 2)
            (fun y ↦ Θ y 2 1) (fun y ↦ Θ y 2 2) x} : Set E)) ∧
    (LinearIndependent ℝ ![Xa x, Xb x, Xc x] →
      schurScalarPot θa (fun y ↦ Θ y 0 1) (fun y ↦ Θ y 1 1) θb x ≠ 0 →
      schurScalarPot θc (fun y ↦ Θ y 2 1) (fun y ↦ Θ y 1 1) θb x ≠ 0 →
      ¬ Collinear ℝ ({scalarFundamentalTransformR r Xb θb (fun y ↦ Θ y 1 1) x,
        fundSuperposition2R r Xa Xb θa θb (fun y ↦ Θ y 0 0) (fun y ↦ Θ y 0 1)
          (fun y ↦ Θ y 1 0) (fun y ↦ Θ y 1 1) x,
        fundSuperposition2R r Xb Xc θb θc (fun y ↦ Θ y 1 1) (fun y ↦ Θ y 1 2)
          (fun y ↦ Θ y 2 1) (fun y ↦ Θ y 2 2) x} : Set E)) ∧
    (∀ p ∈ affineSpan ℝ ({scalarFundamentalTransformR r Xb θb (fun y ↦ Θ y 1 1) x,
        fundSuperposition2R r Xa Xb θa θb (fun y ↦ Θ y 0 0) (fun y ↦ Θ y 0 1)
          (fun y ↦ Θ y 1 0) (fun y ↦ Θ y 1 1) x,
        fundSuperposition2R r Xb Xc θb θc (fun y ↦ Θ y 1 1) (fun y ↦ Θ y 1 2)
          (fun y ↦ Θ y 2 1) (fun y ↦ Θ y 2 2) x} : Set E),
      ∃ u : Fin 3 → ℝ, p = affComb3 (r x) (Xa x) (Xb x) (Xc x) u ∧ (Θ x *ᵥ u) 1 = θb x) := by
  let σ := Equiv.swap (0 : Fin 3) 1
  have e00 : (fun y ↦ (Θ y).submatrix σ σ 0 0) = fun y ↦ Θ y 1 1 := funext fun _ ↦ rfl
  have e01 : (fun y ↦ (Θ y).submatrix σ σ 0 1) = fun y ↦ Θ y 1 0 := funext fun _ ↦ rfl
  have e10 : (fun y ↦ (Θ y).submatrix σ σ 1 0) = fun y ↦ Θ y 0 1 := funext fun _ ↦ rfl
  have e11 : (fun y ↦ (Θ y).submatrix σ σ 1 1) = fun y ↦ Θ y 0 0 := funext fun _ ↦ rfl
  have e02 : (fun y ↦ (Θ y).submatrix σ σ 0 2) = fun y ↦ Θ y 1 2 := funext fun _ ↦ rfl
  have e20 : (fun y ↦ (Θ y).submatrix σ σ 2 0) = fun y ↦ Θ y 2 1 := funext fun _ ↦ rfl
  have e22 : (fun y ↦ (Θ y).submatrix σ σ 2 2) = fun y ↦ Θ y 2 2 := funext fun _ ↦ rfl
  obtain ⟨hmem, hncol, hmul⟩ := face0_core r Xb Xa Xc θb θa θc (fun y ↦ (Θ y).submatrix σ σ) h11
    (by change Θ x 1 1 * Θ x 0 0 - Θ x 1 0 * Θ x 0 1 ≠ 0; intro h; apply hdet12; linarith)
    hdet23
  rw [e00, e01, e10, e11, e02, e20, e22, fundSuperposition2R_swap r Xa Xb] at hmem hncol hmul
  refine ⟨fun hΘ hsab hscb ↦ ?_, fun hli hsab hscb ↦ ?_, fun p hp ↦ ?_⟩
  · have h := hmem ((Matrix.isUnit_submatrix_equiv σ σ).mpr hΘ) hsab hscb
    rwa [fundSuperposition3R_swap01] at h
  · have hli' : LinearIndependent ℝ ![Xb x, Xa x, Xc x] := by
      have heq : ![Xb x, Xa x, Xc x] = ![Xa x, Xb x, Xc x] ∘ σ := by ext i; fin_cases i <;> rfl
      rw [heq]; exact hli.comp σ σ.injective
    exact hncol hli' hsab hscb
  · obtain ⟨u', hpu', hMu'⟩ := hmul p hp
    refine ⟨u' ∘ σ, ?_, ?_⟩
    · rw [hpu']; simp only [affComb3, Function.comp_apply, σ, Equiv.swap_apply_def]
      norm_num; module
    · rw [← hMu']; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Function.comp_apply,
        Matrix.submatrix_apply, σ, Equiv.swap_apply_def]; norm_num; ring

private lemma face2_core {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r Xa Xb Xc : (Fin N → ℝ) → E) (θa θb θc : (Fin N → ℝ) → ℝ)
    (Θ : (Fin N → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) {x : Fin N → ℝ}
    (h22 : Θ x 2 2 ≠ 0)
    (hdet13 : Θ x 0 0 * Θ x 2 2 - Θ x 0 2 * Θ x 2 0 ≠ 0)
    (hdet23 : Θ x 1 1 * Θ x 2 2 - Θ x 1 2 * Θ x 2 1 ≠ 0) :
    (IsUnit (Θ x) →
      schurScalarPot θa (fun y ↦ Θ y 0 2) (fun y ↦ Θ y 2 2) θc x ≠ 0 →
      schurScalarPot θb (fun y ↦ Θ y 1 2) (fun y ↦ Θ y 2 2) θc x ≠ 0 →
      fundSuperposition3R r Xa Xb Xc θa θb θc Θ x ∈
        affineSpan ℝ ({scalarFundamentalTransformR r Xc θc (fun y ↦ Θ y 2 2) x,
          fundSuperposition2R r Xa Xc θa θc (fun y ↦ Θ y 0 0) (fun y ↦ Θ y 0 2)
            (fun y ↦ Θ y 2 0) (fun y ↦ Θ y 2 2) x,
          fundSuperposition2R r Xb Xc θb θc (fun y ↦ Θ y 1 1) (fun y ↦ Θ y 1 2)
            (fun y ↦ Θ y 2 1) (fun y ↦ Θ y 2 2) x} : Set E)) ∧
    (LinearIndependent ℝ ![Xa x, Xb x, Xc x] →
      schurScalarPot θa (fun y ↦ Θ y 0 2) (fun y ↦ Θ y 2 2) θc x ≠ 0 →
      schurScalarPot θb (fun y ↦ Θ y 1 2) (fun y ↦ Θ y 2 2) θc x ≠ 0 →
      ¬ Collinear ℝ ({scalarFundamentalTransformR r Xc θc (fun y ↦ Θ y 2 2) x,
        fundSuperposition2R r Xa Xc θa θc (fun y ↦ Θ y 0 0) (fun y ↦ Θ y 0 2)
          (fun y ↦ Θ y 2 0) (fun y ↦ Θ y 2 2) x,
        fundSuperposition2R r Xb Xc θb θc (fun y ↦ Θ y 1 1) (fun y ↦ Θ y 1 2)
          (fun y ↦ Θ y 2 1) (fun y ↦ Θ y 2 2) x} : Set E)) ∧
    (∀ p ∈ affineSpan ℝ ({scalarFundamentalTransformR r Xc θc (fun y ↦ Θ y 2 2) x,
        fundSuperposition2R r Xa Xc θa θc (fun y ↦ Θ y 0 0) (fun y ↦ Θ y 0 2)
          (fun y ↦ Θ y 2 0) (fun y ↦ Θ y 2 2) x,
        fundSuperposition2R r Xb Xc θb θc (fun y ↦ Θ y 1 1) (fun y ↦ Θ y 1 2)
          (fun y ↦ Θ y 2 1) (fun y ↦ Θ y 2 2) x} : Set E),
      ∃ u : Fin 3 → ℝ, p = affComb3 (r x) (Xa x) (Xb x) (Xc x) u ∧ (Θ x *ᵥ u) 2 = θc x) := by
  let τ := Equiv.swap (0 : Fin 3) 2
  have e00 : (fun y ↦ (Θ y).submatrix τ τ 0 0) = fun y ↦ Θ y 2 2 := funext fun _ ↦ rfl
  have e01 : (fun y ↦ (Θ y).submatrix τ τ 0 1) = fun y ↦ Θ y 2 1 := funext fun _ ↦ rfl
  have e10 : (fun y ↦ (Θ y).submatrix τ τ 1 0) = fun y ↦ Θ y 1 2 := funext fun _ ↦ rfl
  have e11 : (fun y ↦ (Θ y).submatrix τ τ 1 1) = fun y ↦ Θ y 1 1 := funext fun _ ↦ rfl
  have e02 : (fun y ↦ (Θ y).submatrix τ τ 0 2) = fun y ↦ Θ y 2 0 := funext fun _ ↦ rfl
  have e20 : (fun y ↦ (Θ y).submatrix τ τ 2 0) = fun y ↦ Θ y 0 2 := funext fun _ ↦ rfl
  have e22 : (fun y ↦ (Θ y).submatrix τ τ 2 2) = fun y ↦ Θ y 0 0 := funext fun _ ↦ rfl
  obtain ⟨hmem, hncol, hmul⟩ := face0_core r Xc Xb Xa θc θb θa (fun y ↦ (Θ y).submatrix τ τ) h22
    (by change Θ x 2 2 * Θ x 1 1 - Θ x 2 1 * Θ x 1 2 ≠ 0; intro h; apply hdet23; linarith)
    (by change Θ x 2 2 * Θ x 0 0 - Θ x 2 0 * Θ x 0 2 ≠ 0; intro h; apply hdet13; linarith)
  rw [e00, e01, e10, e11, e02, e20, e22, fundSuperposition2R_swap r Xb Xc,
    fundSuperposition2R_swap r Xa Xc, set_swap23] at hmem hncol hmul
  refine ⟨fun hΘ hsac hsbc ↦ ?_, fun hli hsac hsbc ↦ ?_, fun p hp ↦ ?_⟩
  · have h := hmem ((Matrix.isUnit_submatrix_equiv τ τ).mpr hΘ) hsbc hsac
    rwa [fundSuperposition3R_swap02] at h
  · have hli'' : LinearIndependent ℝ ![Xc x, Xb x, Xa x] := by
      have heq : ![Xc x, Xb x, Xa x] = ![Xa x, Xb x, Xc x] ∘ τ := by ext i; fin_cases i <;> rfl
      rw [heq]; exact hli.comp τ τ.injective
    exact hncol hli'' hsbc hsac
  · obtain ⟨u'', hpu'', hMu''⟩ := hmul p hp
    refine ⟨u'' ∘ τ, ?_, ?_⟩
    · rw [hpu'']; simp only [affComb3, Function.comp_apply, τ, Equiv.swap_apply_def]
      norm_num; module
    · rw [← hMu'']; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Function.comp_apply,
        Matrix.submatrix_apply, τ, Equiv.swap_apply_def]; norm_num; ring

/-- The shifted face triplet `{r^{a}, r^{a,b}, r^{a,c}}` determined by face index `0, 1, 2` on
the `K = 3` fundamental superposition cube. -/
noncomputable def fundSuperposition3Face {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r Xa Xb Xc : (Fin N → ℝ) → E) (θa θb θc : (Fin N → ℝ) → ℝ)
    (Θ : (Fin N → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (x : Fin N → ℝ) : Fin 3 → Set E
  | 0 => {scalarFundamentalTransformR r Xa θa (fun y ↦ Θ y 0 0) x,
          fundSuperposition2R r Xa Xb θa θb (fun y ↦ Θ y 0 0) (fun y ↦ Θ y 0 1)
            (fun y ↦ Θ y 1 0) (fun y ↦ Θ y 1 1) x,
          fundSuperposition2R r Xa Xc θa θc (fun y ↦ Θ y 0 0) (fun y ↦ Θ y 0 2)
            (fun y ↦ Θ y 2 0) (fun y ↦ Θ y 2 2) x}
  | 1 => {scalarFundamentalTransformR r Xb θb (fun y ↦ Θ y 1 1) x,
          fundSuperposition2R r Xa Xb θa θb (fun y ↦ Θ y 0 0) (fun y ↦ Θ y 0 1)
            (fun y ↦ Θ y 1 0) (fun y ↦ Θ y 1 1) x,
          fundSuperposition2R r Xb Xc θb θc (fun y ↦ Θ y 1 1) (fun y ↦ Θ y 1 2)
            (fun y ↦ Θ y 2 1) (fun y ↦ Θ y 2 2) x}
  | 2 => {scalarFundamentalTransformR r Xc θc (fun y ↦ Θ y 2 2) x,
          fundSuperposition2R r Xa Xc θa θc (fun y ↦ Θ y 0 0) (fun y ↦ Θ y 0 2)
            (fun y ↦ Θ y 2 0) (fun y ↦ Θ y 2 2) x,
          fundSuperposition2R r Xb Xc θb θc (fun y ↦ Θ y 1 1) (fun y ↦ Θ y 1 2)
            (fun y ↦ Θ y 2 1) (fun y ↦ Θ y 2 2) x}

/-- Face triplet `0` of `fundSuperposition3Face`: `{r^{a}, r^{a,b}, r^{a,c}}`. -/
@[simp, grind =]
theorem fundSuperposition3Face_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r Xa Xb Xc : (Fin N → ℝ) → E) (θa θb θc : (Fin N → ℝ) → ℝ)
    (Θ : (Fin N → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (x : Fin N → ℝ) :
    fundSuperposition3Face r Xa Xb Xc θa θb θc Θ x 0 =
      {scalarFundamentalTransformR r Xa θa (fun y ↦ Θ y 0 0) x,
       fundSuperposition2R r Xa Xb θa θb (fun y ↦ Θ y 0 0) (fun y ↦ Θ y 0 1)
         (fun y ↦ Θ y 1 0) (fun y ↦ Θ y 1 1) x,
       fundSuperposition2R r Xa Xc θa θc (fun y ↦ Θ y 0 0) (fun y ↦ Θ y 0 2)
         (fun y ↦ Θ y 2 0) (fun y ↦ Θ y 2 2) x} := by rfl

/-- Face triplet `1` of `fundSuperposition3Face`: `{r^{b}, r^{a,b}, r^{b,c}}`. -/
@[simp, grind =]
theorem fundSuperposition3Face_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r Xa Xb Xc : (Fin N → ℝ) → E) (θa θb θc : (Fin N → ℝ) → ℝ)
    (Θ : (Fin N → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (x : Fin N → ℝ) :
    fundSuperposition3Face r Xa Xb Xc θa θb θc Θ x 1 =
      {scalarFundamentalTransformR r Xb θb (fun y ↦ Θ y 1 1) x,
       fundSuperposition2R r Xa Xb θa θb (fun y ↦ Θ y 0 0) (fun y ↦ Θ y 0 1)
         (fun y ↦ Θ y 1 0) (fun y ↦ Θ y 1 1) x,
       fundSuperposition2R r Xb Xc θb θc (fun y ↦ Θ y 1 1) (fun y ↦ Θ y 1 2)
         (fun y ↦ Θ y 2 1) (fun y ↦ Θ y 2 2) x} := by rfl

/-- Face triplet `2` of `fundSuperposition3Face`: `{r^{c}, r^{a,c}, r^{b,c}}`. -/
@[simp, grind =]
theorem fundSuperposition3Face_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r Xa Xb Xc : (Fin N → ℝ) → E) (θa θb θc : (Fin N → ℝ) → ℝ)
    (Θ : (Fin N → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (x : Fin N → ℝ) :
    fundSuperposition3Face r Xa Xb Xc θa θb θc Θ x 2 =
      {scalarFundamentalTransformR r Xc θc (fun y ↦ Θ y 2 2) x,
       fundSuperposition2R r Xa Xc θa θc (fun y ↦ Θ y 0 0) (fun y ↦ Θ y 0 2)
         (fun y ↦ Θ y 2 0) (fun y ↦ Θ y 2 2) x,
       fundSuperposition2R r Xb Xc θb θc (fun y ↦ Θ y 1 1) (fun y ↦ Θ y 1 2)
         (fun y ↦ Θ y 2 1) (fun y ↦ Θ y 2 2) x} := by rfl

/-- **Extended theorem of permutability (plane membership)**: under nonvanishing diagonal entries
`Θ x i i`, pairwise `2 × 2` determinants, `IsUnit (Θ x)`, and the six Schur scalar potentials
`θ_j^{i}`, the `K = 3` superposition `r^{a,b,c}` lies in all three face planes
`<r^{a}, r^{a,b}, r^{a,c}>`, `<r^{b}, r^{a,b}, r^{b,c}>`, and `<r^{c}, r^{a,c}, r^{b,c}>`. -/
theorem fundSuperposition3R_mem_three_planes {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r Xa Xb Xc : (Fin N → ℝ) → E) (θa θb θc : (Fin N → ℝ) → ℝ)
    (Θ : (Fin N → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) {x : Fin N → ℝ}
    (h00 : Θ x 0 0 ≠ 0) (h11 : Θ x 1 1 ≠ 0) (h22 : Θ x 2 2 ≠ 0)
    (hdet12 : Θ x 0 0 * Θ x 1 1 - Θ x 0 1 * Θ x 1 0 ≠ 0)
    (hdet13 : Θ x 0 0 * Θ x 2 2 - Θ x 0 2 * Θ x 2 0 ≠ 0)
    (hdet23 : Θ x 1 1 * Θ x 2 2 - Θ x 1 2 * Θ x 2 1 ≠ 0)
    (hΘ : IsUnit (Θ x))
    (hsba : schurScalarPot θb (fun y ↦ Θ y 1 0) (fun y ↦ Θ y 0 0) θa x ≠ 0)
    (hsca : schurScalarPot θc (fun y ↦ Θ y 2 0) (fun y ↦ Θ y 0 0) θa x ≠ 0)
    (hsab : schurScalarPot θa (fun y ↦ Θ y 0 1) (fun y ↦ Θ y 1 1) θb x ≠ 0)
    (hscb : schurScalarPot θc (fun y ↦ Θ y 2 1) (fun y ↦ Θ y 1 1) θb x ≠ 0)
    (hsac : schurScalarPot θa (fun y ↦ Θ y 0 2) (fun y ↦ Θ y 2 2) θc x ≠ 0)
    (hsbc : schurScalarPot θb (fun y ↦ Θ y 1 2) (fun y ↦ Θ y 2 2) θc x ≠ 0) :
    fundSuperposition3R r Xa Xb Xc θa θb θc Θ x ∈
        affineSpan ℝ (fundSuperposition3Face r Xa Xb Xc θa θb θc Θ x 0) ∧
      fundSuperposition3R r Xa Xb Xc θa θb θc Θ x ∈
        affineSpan ℝ (fundSuperposition3Face r Xa Xb Xc θa θb θc Θ x 1) ∧
      fundSuperposition3R r Xa Xb Xc θa θb θc Θ x ∈
        affineSpan ℝ (fundSuperposition3Face r Xa Xb Xc θa θb θc Θ x 2) := by
  simp only [fundSuperposition3Face_zero, fundSuperposition3Face_one, fundSuperposition3Face_two]
  exact ⟨(face0_core r Xa Xb Xc θa θb θc Θ h00 hdet12 hdet13).1 hΘ hsba hsca,
    (face1_core r Xa Xb Xc θa θb θc Θ h11 hdet12 hdet23).1 hΘ hsab hscb,
    (face2_core r Xa Xb Xc θa θb θc Θ h22 hdet13 hdet23).1 hΘ hsac hsbc⟩

/-- Under `LinearIndependent ℝ ![Xa x, Xb x, Xc x]` and nondegeneracy, the three defining
triangles of the face planes `<r^{a}, r^{a,b}, r^{a,c}>`, `<r^{b}, r^{a,b}, r^{b,c}>`, and
`<r^{c}, r^{a,c}, r^{b,c}>` are non-collinear. -/
theorem fundSuperposition3R_triangles_not_collinear {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (r Xa Xb Xc : (Fin N → ℝ) → E) (θa θb θc : (Fin N → ℝ) → ℝ)
    (Θ : (Fin N → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) {x : Fin N → ℝ}
    (hli : LinearIndependent ℝ ![Xa x, Xb x, Xc x])
    (h00 : Θ x 0 0 ≠ 0) (h11 : Θ x 1 1 ≠ 0) (h22 : Θ x 2 2 ≠ 0)
    (hdet12 : Θ x 0 0 * Θ x 1 1 - Θ x 0 1 * Θ x 1 0 ≠ 0)
    (hdet13 : Θ x 0 0 * Θ x 2 2 - Θ x 0 2 * Θ x 2 0 ≠ 0)
    (hdet23 : Θ x 1 1 * Θ x 2 2 - Θ x 1 2 * Θ x 2 1 ≠ 0)
    (hsba : schurScalarPot θb (fun y ↦ Θ y 1 0) (fun y ↦ Θ y 0 0) θa x ≠ 0)
    (hsca : schurScalarPot θc (fun y ↦ Θ y 2 0) (fun y ↦ Θ y 0 0) θa x ≠ 0)
    (hsab : schurScalarPot θa (fun y ↦ Θ y 0 1) (fun y ↦ Θ y 1 1) θb x ≠ 0)
    (hscb : schurScalarPot θc (fun y ↦ Θ y 2 1) (fun y ↦ Θ y 1 1) θb x ≠ 0)
    (hsac : schurScalarPot θa (fun y ↦ Θ y 0 2) (fun y ↦ Θ y 2 2) θc x ≠ 0)
    (hsbc : schurScalarPot θb (fun y ↦ Θ y 1 2) (fun y ↦ Θ y 2 2) θc x ≠ 0) :
    ¬ Collinear ℝ (fundSuperposition3Face r Xa Xb Xc θa θb θc Θ x 0) ∧
      ¬ Collinear ℝ (fundSuperposition3Face r Xa Xb Xc θa θb θc Θ x 1) ∧
      ¬ Collinear ℝ (fundSuperposition3Face r Xa Xb Xc θa θb θc Θ x 2) := by
  simp only [fundSuperposition3Face_zero, fundSuperposition3Face_one, fundSuperposition3Face_two]
  exact ⟨(face0_core r Xa Xb Xc θa θb θc Θ h00 hdet12 hdet13).2.1 hli hsba hsca,
    (face1_core r Xa Xb Xc θa θb θc Θ h11 hdet12 hdet23).2.1 hli hsab hscb,
    (face2_core r Xa Xb Xc θa θb θc Θ h22 hdet13 hdet23).2.1 hli hsac hsbc⟩

/-- Any point `p` lying in all three face planes `<r^{a}, r^{a,b}, r^{a,c}>`,
`<r^{b}, r^{a,b}, r^{b,c}>`, and `<r^{c}, r^{a,c}, r^{b,c}>` necessarily equals `r^{a,b,c}` when
`Xa x, Xb x, Xc x` are linearly independent and `Θ x` has nonzero diagonal entries, nonzero
`2 × 2` principal minors, and `IsUnit (Θ x)`. -/
theorem eq_fundSuperposition3R_of_mem_three_planes {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (r Xa Xb Xc : (Fin N → ℝ) → E) (θa θb θc : (Fin N → ℝ) → ℝ)
    (Θ : (Fin N → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) {x : Fin N → ℝ}
    (hli : LinearIndependent ℝ ![Xa x, Xb x, Xc x])
    (h00 : Θ x 0 0 ≠ 0) (h11 : Θ x 1 1 ≠ 0) (h22 : Θ x 2 2 ≠ 0)
    (hdet12 : Θ x 0 0 * Θ x 1 1 - Θ x 0 1 * Θ x 1 0 ≠ 0)
    (hdet13 : Θ x 0 0 * Θ x 2 2 - Θ x 0 2 * Θ x 2 0 ≠ 0)
    (hdet23 : Θ x 1 1 * Θ x 2 2 - Θ x 1 2 * Θ x 2 1 ≠ 0)
    (hΘ : IsUnit (Θ x)) {p : E}
    (hp1 : p ∈ affineSpan ℝ (fundSuperposition3Face r Xa Xb Xc θa θb θc Θ x 0))
    (hp2 : p ∈ affineSpan ℝ (fundSuperposition3Face r Xa Xb Xc θa θb θc Θ x 1))
    (hp3 : p ∈ affineSpan ℝ (fundSuperposition3Face r Xa Xb Xc θa θb θc Θ x 2)) :
    p = fundSuperposition3R r Xa Xb Xc θa θb θc Θ x := by
  rw [fundSuperposition3Face_zero] at hp1
  rw [fundSuperposition3Face_one] at hp2
  rw [fundSuperposition3Face_two] at hp3
  obtain ⟨u, hpu, hMu0⟩ := (face0_core r Xa Xb Xc θa θb θc Θ h00 hdet12 hdet13).2.2 p hp1
  obtain ⟨u1, hpu1, hMu1'⟩ := (face1_core r Xa Xb Xc θa θb θc Θ h11 hdet12 hdet23).2.2 p hp2
  obtain ⟨u2, hpu2, hMu2'⟩ := (face2_core r Xa Xb Xc θa θb θc Θ h22 hdet13 hdet23).2.2 p hp3
  have haff_inj : ∀ {w₁ w₂ : Fin 3 → ℝ},
      affComb3 (r x) (Xa x) (Xb x) (Xc x) w₁ = affComb3 (r x) (Xa x) (Xb x) (Xc x) w₂ →
        w₁ = w₂ := by
    intro w₁ w₂ heq
    have hzero : (w₂ 0 - w₁ 0) • Xa x + (w₂ 1 - w₁ 1) • Xb x + (w₂ 2 - w₁ 2) • Xc x = 0 := by
      rw [show (w₂ 0 - w₁ 0) • Xa x + (w₂ 1 - w₁ 1) • Xb x + (w₂ 2 - w₁ 2) • Xc x =
        affComb3 (r x) (Xa x) (Xb x) (Xc x) w₁ -
          affComb3 (r x) (Xa x) (Xb x) (Xc x) w₂ by dsimp [affComb3]; module,
        sub_eq_zero.mpr heq]
    have hlin := Fintype.linearIndependent_iff.mp hli ![w₂ 0 - w₁ 0, w₂ 1 - w₁ 1, w₂ 2 - w₁ 2]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hlin
    ext i; fin_cases i
    · exact (sub_eq_zero.mp (hlin hzero 0)).symm
    · exact (sub_eq_zero.mp (hlin hzero 1)).symm
    · exact (sub_eq_zero.mp (hlin hzero 2)).symm
  have hu1 : u = u1 := haff_inj (hpu.symm.trans hpu1)
  have hu2 : u = u2 := haff_inj (hpu.symm.trans hpu2)
  have hMu : Θ x *ᵥ u = ![θa x, θb x, θc x] := by
    ext i; fin_cases i
    · exact hMu0
    · rw [hu1]; exact hMu1'
    · rw [hu2]; exact hMu2'
  have hu_eq : u = (Θ x)⁻¹ *ᵥ ![θa x, θb x, θc x] := by
    calc u = (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ u := (Matrix.one_mulVec u).symm
      _ = ((Θ x)⁻¹ * Θ x) *ᵥ u := by
          rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hΘ)]
      _ = (Θ x)⁻¹ *ᵥ (Θ x *ᵥ u) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = (Θ x)⁻¹ *ᵥ ![θa x, θb x, θc x] := by rw [hMu]
  rw [hpu, hu_eq, fundSuperposition3R_apply]; rfl

/-- **Extended theorem of permutability (unique intersection)**: under linear independence of
`Xa x, Xb x, Xc x` and nondegeneracy, there is a unique point lying in all three face planes
`<r^{a}, r^{a,b}, r^{a,c}>`, `<r^{b}, r^{a,b}, r^{b,c}>`, and `<r^{c}, r^{a,c}, r^{b,c}>` (namely
`r^{a,b,c}`). -/
theorem existsUnique_fundSuperposition3R_plane_inter {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (r Xa Xb Xc : (Fin N → ℝ) → E) (θa θb θc : (Fin N → ℝ) → ℝ)
    (Θ : (Fin N → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) {x : Fin N → ℝ}
    (hli : LinearIndependent ℝ ![Xa x, Xb x, Xc x])
    (h00 : Θ x 0 0 ≠ 0) (h11 : Θ x 1 1 ≠ 0) (h22 : Θ x 2 2 ≠ 0)
    (hdet12 : Θ x 0 0 * Θ x 1 1 - Θ x 0 1 * Θ x 1 0 ≠ 0)
    (hdet13 : Θ x 0 0 * Θ x 2 2 - Θ x 0 2 * Θ x 2 0 ≠ 0)
    (hdet23 : Θ x 1 1 * Θ x 2 2 - Θ x 1 2 * Θ x 2 1 ≠ 0)
    (hΘ : IsUnit (Θ x))
    (hsba : schurScalarPot θb (fun y ↦ Θ y 1 0) (fun y ↦ Θ y 0 0) θa x ≠ 0)
    (hsca : schurScalarPot θc (fun y ↦ Θ y 2 0) (fun y ↦ Θ y 0 0) θa x ≠ 0)
    (hsab : schurScalarPot θa (fun y ↦ Θ y 0 1) (fun y ↦ Θ y 1 1) θb x ≠ 0)
    (hscb : schurScalarPot θc (fun y ↦ Θ y 2 1) (fun y ↦ Θ y 1 1) θb x ≠ 0)
    (hsac : schurScalarPot θa (fun y ↦ Θ y 0 2) (fun y ↦ Θ y 2 2) θc x ≠ 0)
    (hsbc : schurScalarPot θb (fun y ↦ Θ y 1 2) (fun y ↦ Θ y 2 2) θc x ≠ 0) :
    ∃! p : E,
      p ∈ affineSpan ℝ (fundSuperposition3Face r Xa Xb Xc θa θb θc Θ x 0) ∧
      p ∈ affineSpan ℝ (fundSuperposition3Face r Xa Xb Xc θa θb θc Θ x 1) ∧
      p ∈ affineSpan ℝ (fundSuperposition3Face r Xa Xb Xc θa θb θc Θ x 2) := by
  refine ⟨fundSuperposition3R r Xa Xb Xc θa θb θc Θ x,
    fundSuperposition3R_mem_three_planes r Xa Xb Xc θa θb θc Θ h00 h11 h22 hdet12 hdet13 hdet23
      hΘ hsba hsca hsab hscb hsac hsbc, ?_⟩
  rintro p ⟨hp1, hp2, hp3⟩
  exact eq_fundSuperposition3R_of_mem_three_planes r Xa Xb Xc θa θb θc Θ hli h00 h11 h22
    hdet12 hdet13 hdet23 hΘ hp1 hp2 hp3

end ExtendedPermutability

end Papers.arxiv_2308_15959
