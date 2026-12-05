/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2311_12219.EigenvaluePerturbation

import PaperLib.Analysis.Spectral.RiccatiDecoupling.PolynomialPencil
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# Eigenvector Perturbation and Puiseux Series (Theorem 1(b))

Formalizes the block-companion eigenvector lifts `jordanWtU` and `scaledEigenvector` together
with the Lidskii--Moro--Burke--Overton eigenvector Puiseux series (`Theorem 1(b)`) under standard
Lean axioms for Hongguo Xu's *Invariant subspace perturbation of a matrix with Jordan blocks*
(`main.tex`, `arXiv:2311.12219`, Sections 2–3).

## Main declarations

* `Papers.arxiv_2311_12219.jordanWtU`, `Papers.arxiv_2311_12219.jordanWtU_def`,
  `Papers.arxiv_2311_12219.jordanWtU_apply`,
  `Papers.arxiv_2311_12219.jordanTheta_mulVec_jordanWtU`: block-companion eigenvector lift on
  Jordan order `ρ`.
* `Papers.arxiv_2311_12219.scaledEigenvector`, `Papers.arxiv_2311_12219.scaledEigenvector_def`,
  `Papers.arxiv_2311_12219.scaledEigenvector_apply_rho`,
  `Papers.arxiv_2311_12219.scaledEigenvector_apply_gt`,
  `Papers.arxiv_2311_12219.scaledEigenvector_apply_lt`,
  `Papers.arxiv_2311_12219.scaledEigenvector_mul_pencil_zero`,
  `Papers.arxiv_2311_12219.xi_mulVec_jordanScaleR_zero_scaledEigenvector`: unperturbed scaled
  pencil eigenvector lift and `z = 0` recovery of `jordanWtXi Ξ ρ *ᵥ ν`.
* `Papers.arxiv_2311_12219.eigenvector_puiseux_of_simple_eigenvalue`,
  `Papers.arxiv_2311_12219.theorem_1b_eigenvectors`: analytic eigenvalue/eigenvector branches
  and convergent `t^{1/\rho}`-Puiseux expansions.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2311.12219`):
* `(\ref{thm1})(b)` (`lines 461-473`): `eigenvector_puiseux_of_simple_eigenvalue`,
  `theorem_1b_eigenvectors`.
* `lines 846-887`, `1654-1658`: `jordanWtU`, `jordanTheta_mulVec_jordanWtU`, `scaledEigenvector`,
  `scaledEigenvector_mul_pencil_zero`, `xi_mulVec_jordanScaleR_zero_scaledEigenvector`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_12219

open Matrix Polynomial Filter Metric Set Topology
open scoped Matrix Matrix.Norms.Elementwise Topology

variable {n mc : Type*} [Fintype n] [DecidableEq n] [Fintype mc] [DecidableEq mc]
  {k : ℕ} {s : Fin k → ℕ}

/-! ### 1. Block-companion and scaled-pencil eigenvector lifts -/

/-- Block-companion eigenvector lift `(l, u) ↦ μ ^ l.1 * φ u` on Jordan order `ρ`. -/
def jordanWtU (ρ : Fin k) (μ : ℂ) (φ : Fin (s ρ) → ℂ) : Fin (ρ.1 + 1) × Fin (s ρ) → ℂ :=
  fun p ↦ μ ^ p.1.1 * φ p.2

/-- Definitional unfolding of `jordanWtU`. -/
theorem jordanWtU_def (ρ : Fin k) (μ : ℂ) (φ : Fin (s ρ) → ℂ) :
    jordanWtU ρ μ φ = fun p ↦ μ ^ p.1.1 * φ p.2 := by rfl

/-- Entrywise formula for `jordanWtU`. -/
@[simp, grind =]
theorem jordanWtU_apply (ρ : Fin k) (μ : ℂ) (φ : Fin (s ρ) → ℂ) (l : Fin (ρ.1 + 1))
    (u : Fin (s ρ)) : jordanWtU ρ μ φ (l, u) = μ ^ l.1 * φ u := by rfl

/-- If `φ` is a `γ`-eigenvector of `jordanS Ξ Ξc D ρ ρ` and `μ ^ (ρ.1 + 1) = γ`, then
`jordanWtU ρ μ φ` is a `μ`-eigenvector of `jordanTheta Ξ Ξc D ρ`. -/
theorem jordanTheta_mulVec_jordanWtU {Ξ : Matrix n (JordanIdx s) ℂ} {Ξc : Matrix n mc ℂ}
    {D : Matrix n n ℂ} {ρ : Fin k} {γ μ : ℂ} {φ : Fin (s ρ) → ℂ}
    (hS : jordanS Ξ Ξc D ρ ρ *ᵥ φ = γ • φ) (hμ : μ ^ (ρ.1 + 1) = γ) :
    jordanTheta Ξ Ξc D ρ *ᵥ jordanWtU ρ μ φ = μ • jordanWtU ρ μ φ := by
  ext ⟨l, u⟩; simp only [mulVec, dotProduct, Fintype.sum_prod_type, jordanTheta_apply,
    jordanWtU_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hl : l.1 + 1 < ρ.1 + 1
  · simp only [hl.ne, false_and, ↓reduceIte]
    rw [Finset.sum_eq_single ⟨l.1 + 1, hl⟩
      (fun l' _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp [show l.1 + 1 ≠ l'.1 from fun e ↦ h (Fin.ext e.symm)])
      (by simp), Finset.sum_eq_single u (fun _ _ h ↦ by simp [h.symm]) (by simp)]
    simp [pow_succ', mul_assoc]
  · have hlast : l.1 + 1 = ρ.1 + 1 := by omega
    simp only [hlast, true_and]; rw [Finset.sum_eq_single (0 : Fin (ρ.1 + 1))
      (fun l' _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp [show ρ.1 + 1 ≠ l'.1 from by have := l'.isLt; omega,
          show l'.1 ≠ 0 from fun e ↦ h (Fin.ext e)])
      (by simp)]
    have hu := congrFun hS u
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, ← hμ] at hu
    have hp : μ ^ (ρ.1 + 1) = μ * μ ^ l.1 := by conv_lhs => rw [← hlast, pow_succ']
    simpa [hp, mul_assoc] using hu

/-- Unperturbed scaled-pencil eigenvector on `JordanIdx s` extending `jordanWtU ρ μ φ` on block
`ρ` by `(jordanG Ξ Ξc D ρ ρ *ᵥ φ)` on the top coordinates of blocks `j > ρ`. -/
noncomputable def scaledEigenvector (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (μ : ℂ) (φ : Fin (s ρ) → ℂ) : JordanIdx s → ℂ :=
  fun p ↦ if h : p.1 = ρ then
      jordanWtU ρ μ φ
        (p.2.1.cast (congrArg (· + 1) (congrArg Fin.val h)), p.2.2.cast (congrArg s h))
    else if hgt : ρ < p.1 then
      if p.2.1.1 = 0 then (jordanG Ξ Ξc D ρ ρ *ᵥ φ) ⟨⟨p.1, hgt⟩, p.2.2⟩ else 0
    else 0

/-- Definitional unfolding of `scaledEigenvector`. -/
theorem scaledEigenvector_def (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (μ : ℂ) (φ : Fin (s ρ) → ℂ) :
    scaledEigenvector Ξ Ξc D ρ μ φ = fun p ↦ if h : p.1 = ρ then
        jordanWtU ρ μ φ
          (p.2.1.cast (congrArg (· + 1) (congrArg Fin.val h)), p.2.2.cast (congrArg s h))
      else if hgt : ρ < p.1 then
        if p.2.1.1 = 0 then (jordanG Ξ Ξc D ρ ρ *ᵥ φ) ⟨⟨p.1, hgt⟩, p.2.2⟩ else 0
      else 0 := by rfl

/-- Evaluation of `scaledEigenvector` on block `ρ`. -/
@[simp, grind =]
theorem scaledEigenvector_apply_rho (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (μ : ℂ) (φ : Fin (s ρ) → ℂ) (l : Fin (ρ.1 + 1))
    (u : Fin (s ρ)) : scaledEigenvector Ξ Ξc D ρ μ φ ⟨ρ, l, u⟩ = jordanWtU ρ μ φ (l, u) := by
  simp [scaledEigenvector_def]

/-- Evaluation of `scaledEigenvector` on blocks `j > ρ`. -/
@[simp, grind =]
theorem scaledEigenvector_apply_gt (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (μ : ℂ) (φ : Fin (s ρ) → ℂ) {j : Fin k} (hj : ρ < j)
    (l : Fin (j.1 + 1)) (u : Fin (s j)) : scaledEigenvector Ξ Ξc D ρ μ φ ⟨j, l, u⟩ =
      if l.1 = 0 then (jordanG Ξ Ξc D ρ ρ *ᵥ φ) ⟨⟨j, hj⟩, u⟩ else 0 := by
  simp [scaledEigenvector_def, hj.ne', hj]

/-- Evaluation of `scaledEigenvector` on blocks `j < ρ`. -/
@[simp, grind =]
theorem scaledEigenvector_apply_lt (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (μ : ℂ) (φ : Fin (s ρ) → ℂ) {j : Fin k} (hj : j < ρ)
    (l : Fin (j.1 + 1)) (u : Fin (s j)) : scaledEigenvector Ξ Ξc D ρ μ φ ⟨j, l, u⟩ = 0 := by
  simp [scaledEigenvector_def, hj.ne, hj.not_gt]

private def scaledEigenvectorHat (ρ : Fin k) (μ : ℂ) (φ : Fin (s ρ) → ℂ) : HatIdx s ρ → ℂ :=
  Sum.elim 0 (Sum.elim (fun p : HatIdx2 s ρ ↦ jordanWtU ρ μ φ (p.sub, p.rep)) 0)

private lemma scaledEigenvector_comp_hatPermR (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (μ : ℂ) (φ : Fin (s ρ) → ℂ) :
    scaledEigenvector Ξ Ξc D ρ μ φ ∘ hatPermR s ρ =
      hatG Ξ Ξc D ρ *ᵥ scaledEigenvectorHat ρ μ φ := by
  ext x; simp only [Function.comp_apply, mulVec, dotProduct, Fintype.sum_sum_type,
    scaledEigenvectorHat, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, zero_add, add_zero]
  rcases x with ⟨⟨j, hj⟩, l, u⟩ | ⟨l, u⟩ | ⟨⟨i, hi⟩, u⟩ | ⟨⟨i, hi⟩, l, u⟩
  · simp [hatG_apply, hatPermR_apply_inl, scaledEigenvector_apply_lt _ _ _ _ _ _ hj]
  · rw [hatPermR_apply_inr_inl, scaledEigenvector_apply_rho,
      Finset.sum_eq_single ⟨l, u⟩ (fun _ _ h ↦ by simp [hatG_apply, h.symm]) (by simp)]; simp
  · rw [hatPermR_apply_inr_inr_inl, scaledEigenvector_apply_gt _ _ _ _ _ _ hi,
      show (∑ a : HatIdx2 s ρ, hatG Ξ Ξc D ρ (.inr (.inr (.inl ⟨⟨i, hi⟩, u⟩))) (.inr (.inl a)) *
        jordanWtU ρ μ φ (a.sub, a.rep)) = ∑ l' : Fin (ρ.1 + 1), ∑ v : Fin (s ρ),
          hatG Ξ Ξc D ρ (.inr (.inr (.inl ⟨⟨i, hi⟩, u⟩))) (.inr (.inl ⟨l', v⟩)) *
            jordanWtU ρ μ φ (l', v) from by
        rw [← Fintype.sum_prod_type']; exact Fintype.sum_equiv (hatIdx2Equiv s ρ) _ _ fun _ ↦ rfl,
      Finset.sum_eq_single 0 (fun l' _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp [hatG_apply, show l'.1 ≠ 0 from fun e ↦ h (Fin.ext e)]) (by simp)]
    simp [mulVec, dotProduct]
  · simp [hatPermR_apply_inr_inr_inr, hi, Fin.val_succ, hatG_apply]

/-- `scaledEigenvector Ξ Ξc D ρ μ φ` lies in the kernel of `μ • scaledU s ρ 0 - scaledV s ρ M 0`
whenever `M 0 = jordanD11 Ξ Ξc D`, `jordanWSucc Ξ Ξc D ρ` is a unit, `φ` is a `γ`-eigenvector of
`jordanS Ξ Ξc D ρ ρ`, and `μ ^ (ρ.1 + 1) = γ`. -/
theorem scaledEigenvector_mul_pencil_zero {Ξ : Matrix n (JordanIdx s) ℂ} {Ξc : Matrix n mc ℂ}
    {D : Matrix n n ℂ} {ρ : Fin k} {M : ℂ → Matrix (JordanIdx s) (JordanIdx s) ℂ} {γ μ : ℂ}
    {φ : Fin (s ρ) → ℂ} (hWSucc : IsUnit (jordanWSucc Ξ Ξc D ρ))
    (hM0 : M 0 = jordanD11 Ξ Ξc D) (hS : jordanS Ξ Ξc D ρ ρ *ᵥ φ = γ • φ)
    (hμ : μ ^ (ρ.1 + 1) = γ) :
    (μ • scaledU s ρ 0 - scaledV s ρ M 0) *ᵥ scaledEigenvector Ξ Ξc D ρ μ φ = 0 := by
  let U₀ := hatPencilU Ξ Ξc D ρ 0; let V₀ := hatPencilV Ξ Ξc D ρ M 0
  have hhat : (μ • U₀ - V₀) *ᵥ scaledEigenvectorHat ρ μ φ = 0 := by
    rw [sub_mulVec, smul_mulVec, sub_eq_zero]
    ext (p | p | p) <;> simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
      Fintype.sum_sum_type, scaledEigenvectorHat, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
      mul_zero, Finset.sum_const_zero, zero_add, add_zero]
    · simp [show ∀ q, U₀ (.inl p) (.inr (.inl q)) = 0 from fun _ ↦ by
        rw [← hatBlock12_apply U₀, hatBlock12_hatPencilU, Matrix.zero_apply],
        show ∀ q, V₀ (.inl p) (.inr (.inl q)) = 0 from fun _ ↦ by
        rw [← hatBlock12_apply V₀, hatBlock12_hatPencilV_zero, Matrix.zero_apply]]
    · simp_rw [show ∀ q, U₀ (.inr (.inl p)) (.inr (.inl q)) = (1 : Matrix _ _ ℂ) p q from
        fun _ ↦ by rw [← hatBlock22_apply U₀, hatBlock22_hatPencilU],
        show ∀ q, V₀ (.inr (.inl p)) (.inr (.inl q)) = hatV22 Ξ Ξc D ρ p q from
        fun _ ↦ by rw [← hatBlock22_apply V₀, hatBlock22_hatPencilV_zero hM0],
        Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq Finset.univ p,
        Finset.mem_univ, ite_true]
      rw [show (∑ q : HatIdx2 s ρ, hatV22 Ξ Ξc D ρ p q * jordanWtU ρ μ φ (q.sub, q.rep)) =
          (jordanTheta Ξ Ξc D ρ *ᵥ jordanWtU ρ μ φ) (p.sub, p.rep) from
        Fintype.sum_equiv (hatIdx2Equiv s ρ) _ _ fun _ ↦ by rw [hatV22_apply]; rfl]
      simpa [Pi.smul_apply, smul_eq_mul, jordanWtU_apply] using
        (congrFun (jordanTheta_mulVec_jordanWtU hS hμ) (p.sub, p.rep)).symm
    · simp [show ∀ q, U₀ (.inr (.inr p)) (.inr (.inl q)) = 0 from fun _ ↦ by
        rw [← hatBlock32_apply U₀, hatBlock32_hatPencilU_zero, Matrix.zero_apply],
        show ∀ q, V₀ (.inr (.inr p)) (.inr (.inl q)) = 0 from fun _ ↦ by
        rw [← hatBlock32_apply V₀, hatBlock32_hatPencilV_zero hM0 hWSucc, Matrix.zero_apply]]
  let P := μ • scaledU s ρ 0 - scaledV s ρ M 0
  have hL : (P *ᵥ scaledEigenvector Ξ Ξc D ρ μ φ) ∘ hatPermL s ρ = 0 := by
    rw [show (P *ᵥ scaledEigenvector Ξ Ξc D ρ μ φ) ∘ hatPermL s ρ =
      P.submatrix (hatPermL s ρ) (hatPermR s ρ) *ᵥ (scaledEigenvector Ξ Ξc D ρ μ φ ∘ hatPermR s ρ)
      from by ext _; exact (Fintype.sum_equiv (hatPermR s ρ) _ _ fun _ ↦ rfl).symm,
      scaledEigenvector_comp_hatPermR, mulVec_mulVec]
    simpa [P, U₀, V₀, hatPencilU_def, hatPencilV_def, sub_mul, smul_mul, submatrix_sub,
      submatrix_smul] using hhat
  ext q; simpa using congrFun hL ((hatPermL s ρ).symm q)

/-- Applying `Ξ` and `jordanScaleR s ρ 0` to `scaledEigenvector` recovers `jordanWtXi Ξ ρ *ᵥ ν`
for any null vector `ν` of `γ • jordanPenU s ρ - jordanW Ξ Ξc D ρ`. -/
theorem xi_mulVec_jordanScaleR_zero_scaledEigenvector (Ξ : Matrix n (JordanIdx s) ℂ)
    (Ξc : Matrix n mc ℂ) (D : Matrix n n ℂ) (ρ : Fin k) (μ : ℂ) {γ : ℂ}
    {ν : TailTopIdx s ρ → ℂ} (hWSucc : IsUnit (jordanWSucc Ξ Ξc D ρ))
    (hν : (γ • jordanPenU s ρ - jordanW Ξ Ξc D ρ) *ᵥ ν = 0) :
    Ξ *ᵥ (jordanScaleR s ρ 0 *ᵥ
      scaledEigenvector Ξ Ξc D ρ μ (fun u ↦ ν ⟨⟨ρ, le_rfl⟩, u⟩)) = jordanWtXi Ξ ρ *ᵥ ν := by
  obtain ⟨_, hψ⟩ := (jordanPen_mulVec_eq_zero_iff hWSucc γ ν).mp hν
  have hsc : ∀ p : JordanIdx s, (jordanScaleR s ρ 0 *ᵥ
      scaledEigenvector Ξ Ξc D ρ μ (fun u ↦ ν ⟨⟨ρ, le_rfl⟩, u⟩)) p =
      if h : ρ ≤ p.1 ∧ p.2.1.1 = 0 then ν ⟨⟨p.1, h.1⟩, p.2.2⟩ else 0 := fun ⟨j, l, u⟩ ↦ by
    rw [jordanScaleR_def, mulVec_diagonal, expScaleR_def]
    rcases lt_trichotomy j ρ with hlt | rfl | hgt
    · simp [hlt.not_ge, scaledEigenvector_apply_lt _ _ _ _ _ _ hlt]
    · by_cases hl0 : l.1 = 0 <;> simp [hl0]
    · by_cases hl0 : l.1 = 0 <;> simp [hgt, hgt.le, hl0, congrFun hψ ⟨⟨j, hgt⟩, u⟩]
  ext r; change (∑ p : JordanIdx s, Ξ r p * (jordanScaleR s ρ 0 *ᵥ _) p) = _
  simp_rw [hsc, Fintype.sum_sigma, Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl fun j _ ↦ show (∑ l : Fin (j.1 + 1), ∑ u : Fin (s j),
      Ξ r ⟨j, l, u⟩ * if h : ρ ≤ j ∧ l.1 = 0 then ν ⟨⟨j, h.1⟩, u⟩ else 0) =
      if hj : ρ ≤ j then ∑ u : Fin (s j), Ξ r ⟨j, 0, u⟩ * ν ⟨⟨j, hj⟩, u⟩ else 0 from by
    by_cases hj : ρ ≤ j
    · simp only [hj, ↓reduceDIte]; rw [Finset.sum_eq_single 0 (fun l _ h ↦
        Finset.sum_eq_zero fun _ _ ↦ by
          simp [show l.1 ≠ 0 from fun e ↦ h (Fin.ext e)]) (by simp)]; simp
    · simp [hj], Finset.sum_dite, Finset.sum_const_zero, add_zero, jordanWtXi_def]
  simp only [of_apply, mulVec, dotProduct, Fintype.sum_sigma]
  let e : {j : Fin k // ρ ≤ j} ≃ {j : Fin k // j ∈ Finset.filter (fun x ↦ ρ ≤ x) Finset.univ} :=
    ⟨fun j ↦ ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩⟩,
      fun j ↦ ⟨j.1, (Finset.mem_filter.mp j.2).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm

/-! ### 2. Analytic eigenvector branches and Puiseux series -/

private lemma hatPencil_threeBlock_mul (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (M : ℂ → Matrix (JordanIdx s) (JordanIdx s) ℂ) (z : ℂ)
    (X₁ : Matrix (HatIdx1 s ρ) (HatIdx2 s ρ) ℂ) (X₂ : Matrix (HatIdx3 s ρ) (HatIdx2 s ρ) ℂ)
    (Θhat : Matrix (HatIdx2 s ρ) (HatIdx2 s ρ) ℂ)
    (h1 : Θhat = hatBlock22 (hatPencilV Ξ Ξc D ρ M z) +
      hatBlock21 (hatPencilV Ξ Ξc D ρ M z) * X₁ + hatBlock23 (hatPencilV Ξ Ξc D ρ M z) * X₂)
    (h2 : X₁ * Θhat = hatBlock11 (hatPencilV Ξ Ξc D ρ M z) * X₁ +
      hatBlock12 (hatPencilV Ξ Ξc D ρ M z) + hatBlock13 (hatPencilV Ξ Ξc D ρ M z) * X₂)
    (h3 : (hatBlock31 (hatPencilU Ξ Ξc D ρ z) * X₁ + hatBlock32 (hatPencilU Ξ Ξc D ρ z) +
        hatBlock33 (hatPencilU Ξ Ξc D ρ z) * X₂) * Θhat =
      hatBlock31 (hatPencilV Ξ Ξc D ρ M z) * X₁ + hatBlock32 (hatPencilV Ξ Ξc D ρ M z) +
        hatBlock33 (hatPencilV Ξ Ξc D ρ M z) * X₂) :
    hatPencilU Ξ Ξc D ρ z *
        fromRows X₁ (fromRows (1 : Matrix (HatIdx2 s ρ) (HatIdx2 s ρ) ℂ) X₂) * Θhat =
      hatPencilV Ξ Ξc D ρ M z *
        fromRows X₁ (fromRows (1 : Matrix (HatIdx2 s ρ) (HatIdx2 s ρ) ℂ) X₂) := by
  have hm : ∀ (A : Matrix (HatIdx s ρ) (HatIdx s ρ) ℂ) x q,
      (A * fromRows X₁ (fromRows (1 : Matrix (HatIdx2 s ρ) (HatIdx2 s ρ) ℂ) X₂)) x q =
      match x with
      | .inl i => (hatBlock11 A * X₁ + hatBlock12 A + hatBlock13 A * X₂) i q
      | .inr (.inl i) => (hatBlock21 A * X₁ + hatBlock22 A + hatBlock23 A * X₂) i q
      | .inr (.inr i) => (hatBlock31 A * X₁ + hatBlock32 A + hatBlock33 A * X₂) i q := by
    intro A x q
    rcases x with i | i | i <;>
      simp [Matrix.mul_apply, Matrix.add_apply, Fintype.sum_sum_type, Matrix.one_apply, add_assoc]
  ext (i | i | i) j <;> rw [Matrix.mul_apply, hm]
  · simp_rw [show ∀ q, (hatPencilU Ξ Ξc D ρ z *
        fromRows X₁ (fromRows (1 : Matrix (HatIdx2 s ρ) (HatIdx2 s ρ) ℂ) X₂)) (.inl i) q =
        X₁ i q from fun q ↦ by
      rw [hm, hatBlock11_hatPencilU, hatBlock12_hatPencilU, hatBlock13_hatPencilU]; simp]
    rw [← Matrix.mul_apply, h2]
  · simp_rw [show ∀ q, (hatPencilU Ξ Ξc D ρ z *
        fromRows X₁ (fromRows (1 : Matrix (HatIdx2 s ρ) (HatIdx2 s ρ) ℂ) X₂))
        (.inr (.inl i)) q = (1 : Matrix _ _ ℂ) i q from fun q ↦ by
      rw [hm, hatBlock21_hatPencilU, hatBlock22_hatPencilU, hatBlock23_hatPencilU]; simp,
      Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq Finset.univ i,
      Finset.mem_univ, ite_true]
    rw [h1, add_comm (hatBlock22 _) (hatBlock21 _ * X₁)]
  · simp_rw [show ∀ q, (hatPencilU Ξ Ξc D ρ z *
        fromRows X₁ (fromRows (1 : Matrix (HatIdx2 s ρ) (HatIdx2 s ρ) ℂ) X₂))
        (.inr (.inr i)) q = _ from fun q ↦ hm _ (.inr (.inr i)) q]; rw [← Matrix.mul_apply, h3]

private lemma pencil_root_ne_zero_of_isUnit {Ξ : Matrix n (JordanIdx s) ℂ}
    {Ξc : Matrix n mc ℂ} {D : Matrix n n ℂ} {ρ : Fin k} {γ : ℂ}
    (hW : IsUnit (jordanW Ξ Ξc D ρ)) (hWSucc : IsUnit (jordanWSucc Ξ Ξc D ρ))
    (hmem : γ ∈ (pencilCharPoly (jordanPenU s ρ) (jordanW Ξ Ξc D ρ)).roots) : γ ≠ 0 := by
  rintro rfl; rw [pencilCharPoly_jordanPenU_jordanW_roots hWSucc] at hmem
  exact isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp
    ((isUnit_jordanS_iff_of_isUnit hWSucc).mpr hW)) (by
      simpa [IsRoot, eval_charpoly, det_neg] using
        (mem_roots (charpoly_monic _).ne_zero).mp hmem)

/-- When `jordanW Ξ Ξc D ρ` and `jordanWSucc Ξ Ξc D ρ` are invertible, `γ` is a simple root of
`(jordanPenU s ρ, jordanW Ξ Ξc D ρ)` with nonzero null vector `ν`, and `μ ^ (ρ.1 + 1) = γ`,
there exist analytic branches `μhat` and `xhat` at `0` with `μhat 0 = μ` and
`xhat 0 = jordanWtXi Ξ ρ *ᵥ ν ≠ 0` producing convergent `t ^ (1 / (ρ.1 + 1))`-Puiseux series for
both the perturbed eigenvalue and eigenvector of `A + t • D`. -/
theorem eigenvector_puiseux_of_simple_eigenvalue {A D : Matrix n n ℂ}
    {Ξ : Matrix n (JordanIdx s) ℂ} {Ξc : Matrix n mc ℂ} {A₂₂ : Matrix mc mc ℂ}
    {lam₀ γ μ : ℂ} {ρ : Fin k} {ν : TailTopIdx s ρ → ℂ}
    (hBij : Function.Bijective (fromCols Ξ Ξc).toLin')
    (hA : A * fromCols Ξ Ξc = fromCols Ξ Ξc * fromBlocks (lam₀ • 1 + jordanNilp s) 0 0 A₂₂)
    (hSpec : lam₀ ∉ spectrum ℂ A₂₂) (hW : IsUnit (jordanW Ξ Ξc D ρ))
    (hWSucc : IsUnit (jordanWSucc Ξ Ξc D ρ))
    (hsimple : (pencilCharPoly (jordanPenU s ρ) (jordanW Ξ Ξc D ρ)).rootMultiplicity γ = 1)
    (hμ : μ ^ (ρ.1 + 1) = γ) (hν0 : ν ≠ 0)
    (hν : (γ • jordanPenU s ρ - jordanW Ξ Ξc D ρ) *ᵥ ν = 0) :
    ∃ (μhat : ℂ → ℂ) (xhat : ℂ → n → ℂ) (τ : ℕ → ℂ) (v : ℕ → n → ℂ) (r : ℝ),
      AnalyticAt ℂ μhat 0 ∧ AnalyticAt ℂ xhat 0 ∧
      μhat 0 = μ ∧ xhat 0 = jordanWtXi Ξ ρ *ᵥ ν ∧ xhat 0 ≠ 0 ∧ 0 < r ∧
      ∀ t : ℝ, 0 < t → t < r →
        let z : ℂ := ((t ^ ((ρ.1 + 1 : ℝ)⁻¹) : ℝ) : ℂ)
        let lam := lam₀ + z * μhat z
        let x := xhat z
        x ≠ 0 ∧ (A + t • D) *ᵥ x = lam • x ∧ (A + t • D).charpoly.IsRoot lam ∧
        HasSum (fun l ↦ ((t ^ (((l + 2 : ℕ) : ℝ) / (ρ.1 + 1 : ℝ)) : ℝ) : ℂ) * τ l)
          (lam - lam₀ - z * μ) ∧
        HasSum (fun l ↦ ((t ^ (((l + 1 : ℕ) : ℝ) / (ρ.1 + 1 : ℝ)) : ℝ) : ℂ) • v l)
          (x - jordanWtXi Ξ ρ *ᵥ ν) := by
  obtain ⟨hφ0, hφS⟩ := isEigenvector_jordanS_of_pencil hWSucc hν0 hν
  let φ : Fin (s ρ) → ℂ := fun u ↦ ν ⟨⟨ρ, le_rfl⟩, u⟩
  have hγ_ne := pencil_root_ne_zero_of_isUnit hW hWSucc
    (Multiset.count_pos.mp (by rw [count_roots, hsimple]; exact zero_lt_one))
  obtain ⟨P, hP_an, hP0, hMz_an, hMz0, hP_ev, -, -⟩ :=
    exists_riccati_hatPencil_data (D := D) ρ hBij hA hSpec
  let M := fun t ↦ jordanD11 Ξ Ξc D + jordanD12 Ξ Ξc D * P t
  let Mz := fun w ↦ M (w ^ (ρ.1 + 1)); have hMz0' : Mz 0 = jordanD11 Ξ Ξc D := hMz0
  have hUb := analyticAt_hatBlocks (analyticAt_hatPencilU Ξ Ξc D ρ 0)
  have hVb := analyticAt_hatBlocks (analyticAt_hatPencilV Ξ Ξc D ρ hMz_an)
  let U := hatPencilU Ξ Ξc D ρ; let V := hatPencilV Ξ Ξc D ρ Mz
  obtain ⟨X₁, X₂, Θhat, hX₁_an, hX₂_an, hΘ_an, hX₁0, hX₂0, hΘ0, hdec_ev, -, -, -⟩ :=
    exists_analyticAt_threeBlock_deflating_decoupling (hatV11 s ρ) (hatV21 Ξ Ξc D ρ)
      (hatV22 Ξ Ξc D ρ) (hatV23 Ξ Ξc D ρ) (hatU33 s ρ) (hatV33 Ξ Ξc D ρ) (isNilpotent_hatV11 s ρ)
      ((isUnit_hatV22_iff Ξ Ξc D ρ).mpr (isUnit_jordanTheta_of_isUnit_W hW hWSucc))
      (isUnit_hatV33 hWSucc) (isNilpotent_hatV33_inv_mul_hatU33 hWSucc)
      (EU₃₁ := fun z ↦ hatBlock31 (U z)) (EU₃₂ := fun z ↦ hatBlock32 (U z))
      (EU₃₃ := fun z ↦ hatBlock33 (U z) - hatU33 s ρ)
      (EV₁₁ := fun z ↦ hatBlock11 (V z) - hatV11 s ρ) (EV₁₂ := fun z ↦ hatBlock12 (V z))
      (EV₁₃ := fun z ↦ hatBlock13 (V z)) (EV₂₁ := fun z ↦ hatBlock21 (V z) - hatV21 Ξ Ξc D ρ)
      (EV₂₂ := fun z ↦ hatBlock22 (V z) - hatV22 Ξ Ξc D ρ)
      (EV₂₃ := fun z ↦ hatBlock23 (V z) - hatV23 Ξ Ξc D ρ) (EV₃₁ := fun z ↦ hatBlock31 (V z))
      (EV₃₂ := fun z ↦ hatBlock32 (V z)) (EV₃₃ := fun z ↦ hatBlock33 (V z) - hatV33 Ξ Ξc D ρ)
      hUb.2.2.2.2.2.2.1 hUb.2.2.2.2.2.2.2.1 (hUb.2.2.2.2.2.2.2.2.sub analyticAt_const)
      (hVb.1.sub analyticAt_const) hVb.2.1 hVb.2.2.1 (hVb.2.2.2.1.sub analyticAt_const)
      (hVb.2.2.2.2.1.sub analyticAt_const) (hVb.2.2.2.2.2.1.sub analyticAt_const)
      hVb.2.2.2.2.2.2.1 hVb.2.2.2.2.2.2.2.1 (hVb.2.2.2.2.2.2.2.2.sub analyticAt_const)
      (hatBlock31_hatPencilU_zero Ξ Ξc D ρ) (hatBlock32_hatPencilU_zero Ξ Ξc D ρ) (by simp [U])
      (by simp [V, hatBlock11_hatPencilV_zero]) (hatBlock12_hatPencilV_zero Ξ Ξc D ρ Mz)
      (hatBlock13_hatPencilV_zero Ξ Ξc D ρ Mz) (by simp [V, hatBlock21_hatPencilV_zero hMz0'])
      (by simp [V, hatBlock22_hatPencilV_zero hMz0'])
      (by simp [V, hatBlock23_hatPencilV_zero hMz0'])
      (hatBlock31_hatPencilV_zero hMz0' hWSucc) (hatBlock32_hatPencilV_zero hMz0' hWSucc)
      (by simp [V, hatBlock33_hatPencilV_zero hMz0'])
  let Φ₀ : Matrix (HatIdx2 s ρ) (Fin 1) ℂ := Matrix.of fun p _ ↦ jordanWtU ρ μ φ (p.sub, p.rep)
  let Ω₀ : Matrix (Fin 1) (Fin 1) ℂ := μ • 1
  obtain ⟨u₀, hu₀⟩ : ∃ u₀, φ u₀ ≠ 0 := by by_contra! hall; exact hφ0 (funext hall)
  have hΦ₀_rk : Φ₀.rank = Fintype.card (Fin 1) := le_antisymm Φ₀.rank_le_card_width <| by
    rw [rank, LinearMap.finrank_range_of_inj, Module.finrank_fintype_fun_eq_card]
    intro a b hab; ext i; rw [Fin.eq_zero i]
    exact mul_left_cancel₀ hu₀ <| by
      simpa [mulVecLin_apply, mulVec, dotProduct, Φ₀] using congrFun hab ⟨0, u₀⟩
  have hΘΦ₀ : Θhat 0 * Φ₀ = Φ₀ * Ω₀ := by
    rw [hΘ0]; ext p j; have hp := congrFun (jordanTheta_mulVec_jordanWtU hφS hμ) (p.sub, p.rep)
    simp only [Matrix.mul_apply, hatV22_apply, Φ₀, Ω₀, of_apply, Matrix.smul_apply,
      Matrix.one_apply, Fin.eq_zero j, smul_eq_mul, Fintype.sum_unique, Fin.default_eq_zero,
      ↓reduceIte, mul_one]
    rw [show (∑ q : HatIdx2 s ρ, jordanTheta Ξ Ξc D ρ (p.sub, p.rep) (q.sub, q.rep) *
        jordanWtU ρ μ φ (q.sub, q.rep)) = (jordanTheta Ξ Ξc D ρ *ᵥ jordanWtU ρ μ φ) (p.sub, p.rep)
      from Fintype.sum_equiv (hatIdx2Equiv s ρ) _ _ fun _ ↦ rfl, hp]; simp [φ, mul_comm]
  have hcop : IsCoprime Ω₀.charpoly ((Θhat 0).charpoly /ₘ Ω₀.charpoly) := by
    rw [show Ω₀.charpoly = X - C μ from by
      rw [Matrix.charpoly, det_unique]; simp [Ω₀, charmatrix]]
    exact isCoprime_of_is_root_of_eval_derivative_ne_zero _ _ (rootMultiplicity_eq_one_iff.mp (by
      rw [hΘ0, charpoly_hatV22]
      exact jordanTheta_rootMultiplicity_eq_one hWSucc hsimple hμ (.inr hγ_ne))).2
  obtain ⟨_, _, _, _, Φ, Ω, _, _, _, _, _, _, _, hΦ_an, hΩ_an, hΦ0, hΩ0, hinv_ev, _, _⟩ :=
    exists_analyticAt_invariantBasis_of_rank_isCoprime hΘ_an Φ₀ Ω₀ hΦ₀_rk hΘΦ₀ hcop
  let μhat (z : ℂ) := Ω z 0 0
  let FMat (z : ℂ) : Matrix (HatIdx s ρ) (HatIdx2 s ρ) ℂ := fromRows (X₁ z) (fromRows 1 (X₂ z))
  let WMat (z : ℂ) := (hatG Ξ Ξc D ρ * (FMat z * Φ z)).submatrix (hatPermR s ρ).symm id
  let xMat (z : ℂ) := (Ξ + Ξc * P (z ^ (ρ.1 + 1))) * (jordanScaleR s ρ z * WMat z)
  let xhat (z : ℂ) (r : n) := xMat z r 0
  have hμhat_an : AnalyticAt ℂ μhat 0 := (analyticAt_iff.mp hΩ_an) 0 0
  have hFMat_an : AnalyticAt ℂ FMat 0 := analyticAt_iff.mpr fun i j ↦ by
    rcases i with i | i | i; exacts [analyticAt_iff.mp hX₁_an i j, analyticAt_const,
      analyticAt_iff.mp hX₂_an i j]
  have hxhat_an : AnalyticAt ℂ xhat 0 := AnalyticAt.pi fun r ↦
    (analyticAt_iff.mp (analyticAt_fun_mul
      (analyticAt_const.add (analyticAt_fun_mul analyticAt_const
        (hP_an.comp_of_eq (analyticAt_id.pow _) (by simp))))
      (analyticAt_fun_mul (analyticAt_jordanScaleR s ρ 0) (analyticAt_iff.mpr fun p j ↦
        analyticAt_iff.mp (analyticAt_fun_mul analyticAt_const (analyticAt_fun_mul hFMat_an hΦ_an))
          ((hatPermR s ρ).symm p) j)))) r 0
  have hμhat0 : μhat 0 = μ := by simp [μhat, hΩ0, Ω₀]
  have hw0 : (fun p ↦ WMat 0 p 0) = scaledEigenvector Ξ Ξc D ρ μ φ := by
    have hFΦ0 : (FMat 0 * Φ 0) *ᵥ (fun _ : Fin 1 ↦ (1 : ℂ)) = scaledEigenvectorHat ρ μ φ := by
      ext (p | p | p) <;> simp [FMat, hX₁0, hX₂0, hΦ0, Φ₀, scaledEigenvectorHat,
        mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply]
    ext q
    have hG0 := congrFun (by rw [← mulVec_mulVec, hFΦ0] :
      (hatG Ξ Ξc D ρ * (FMat 0 * Φ 0)) *ᵥ (fun _ : Fin 1 ↦ (1 : ℂ)) = _) ((hatPermR s ρ).symm q)
    simpa [WMat, mulVec, dotProduct] using hG0.trans
      (congrFun (scaledEigenvector_comp_hatPermR Ξ Ξc D ρ μ φ) ((hatPermR s ρ).symm q)).symm
  have hxhat0 : xhat 0 = jordanWtXi Ξ ρ *ᵥ ν := by
    rw [show xhat 0 = Ξ *ᵥ (jordanScaleR s ρ 0 *ᵥ fun p ↦ WMat 0 p 0) from by
      ext r; simp only [xhat, xMat, zero_pow (Nat.succ_ne_zero _), hP0, Matrix.mul_zero, add_zero,
        mulVec, dotProduct, Matrix.mul_apply], hw0]
    exact xi_mulVec_jordanScaleR_zero_scaledEigenvector Ξ Ξc D ρ μ hWSucc hν
  have hxhat0_ne : xhat 0 ≠ 0 := fun h0 ↦ by
    have hv : Ξ *ᵥ (jordanScaleR s ρ 0 *ᵥ scaledEigenvector Ξ Ξc D ρ μ φ) = 0 := by
      rw [← hw0]; ext r
      simpa only [xhat, xMat, zero_pow (Nat.succ_ne_zero _), hP0, Matrix.mul_zero, add_zero,
        mulVec, dotProduct, Matrix.mul_apply, Pi.zero_apply] using congrFun h0 r
    have hsc0 : jordanScaleR s ρ 0 *ᵥ scaledEigenvector Ξ Ξc D ρ μ φ = 0 := by
      have hv' := congrArg ((jordanSigma Ξ Ξc)ᴴ *ᵥ ·) hv
      rwa [mulVec_mulVec, jordanSigma_conjTranspose_mul_xi hBij, one_mulVec, mulVec_zero] at hv'
    have h00 := congrFun hsc0 ⟨ρ, 0, u₀⟩
    rw [jordanScaleR_def, mulVec_diagonal, expScaleR_def] at h00; simp [hu₀] at h00
  let f : ℂ → ℂ := fun z ↦ lam₀ + z * μhat z
  have hf_an : AnalyticAt ℂ f 0 := analyticAt_const.add (analyticAt_id.mul hμhat_an)
  have hderiv_f : deriv f 0 = μ := by
    simpa [f, hμhat0] using
      (((hasDerivAt_id (0 : ℂ)).mul hμhat_an.differentiableAt.hasDerivAt).const_add lam₀).deriv
  obtain ⟨cτ, r₁, hr₁_pos, hsum_τ⟩ := Complex.analyticAt_rpow_sub_linear_hasSum (ρ.1 + 1) hf_an
  obtain ⟨cv', r₂, hr₂_pos, hsum_v'⟩ :=
    Complex.analyticAt_rpow_sub_linear_hasSum (ρ.1 + 1) hxhat_an
  let cv : ℕ → n → ℂ := fun l ↦ match l with | 0 => deriv xhat 0 | l + 1 => cv' (l + 2)
  have htend_z : Tendsto (fun t : ℝ ↦ ((t ^ ((ρ.1 + 1 : ℝ)⁻¹) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Nat.cast_add_one] using Complex.tendsto_rpow_inv_nhdsGT (ρ.1 + 1)
  have hev_eig : ∀ᶠ t : ℝ in 𝓝[>] 0, let z : ℂ := ((t ^ ((ρ.1 + 1 : ℝ)⁻¹) : ℝ) : ℂ)
      xhat z ≠ 0 ∧ (A + t • D) *ᵥ xhat z = (lam₀ + z * μhat z) • xhat z := by
    filter_upwards [self_mem_nhdsWithin, htend_z.eventually hdec_ev, htend_z.eventually hinv_ev,
      htend_z.eventually (hxhat_an.continuousAt.eventually_ne hxhat0_ne),
      ((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds).eventually hP_ev]
      with t (ht : 0 < t) hdec hinv hxne hRic
    let z : ℂ := ((t ^ ((ρ.1 + 1 : ℝ)⁻¹) : ℝ) : ℂ)
    have hz_ne : z ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ht _).ne'
    have hpow : z ^ (ρ.1 + 1) = (t : ℂ) := by
      rw [show z = ((t ^ (((ρ.1 + 1 : ℕ) : ℝ)⁻¹) : ℝ) : ℂ) by simp [z, Nat.cast_add_one],
        ← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul ht.le,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero ρ.1)), Real.rpow_one]
    have hpen_mat := hatPencil_threeBlock_mul Ξ Ξc D ρ Mz z (X₁ z) (X₂ z) (Θhat z)
      (by simpa [sub_add_cancel] using hdec.1) (by simpa [sub_add_cancel] using hdec.2.1)
      (by simpa [sub_add_cancel] using hdec.2.2)
    have hΘΦ : Θhat z * Φ z = μhat z • Φ z := by
      rw [show Θhat z * Φ z = Φ z * Ω z from hinv.1]
      ext _ j; simp [Fin.eq_zero j, Matrix.mul_apply, Matrix.smul_apply, μhat, mul_comm]
    have hpen_hat : (μhat z • U z - V z) * (FMat z * Φ z) = 0 := by
      rw [Matrix.sub_mul, Matrix.smul_mul, sub_eq_zero]
      calc μhat z • (U z * (FMat z * Φ z)) = U z * FMat z * (μhat z • Φ z) := by
            simp [Matrix.mul_assoc, Matrix.mul_smul]
        _ = (U z * FMat z * Θhat z) * Φ z := by rw [← hΘΦ]; simp only [Matrix.mul_assoc]
        _ = V z * (FMat z * Φ z) := by rw [hpen_mat, Matrix.mul_assoc]
    have hsc_zero : (μhat z • scaledU s ρ z - scaledV s ρ Mz z) * WMat z = 0 := by
      have h0 : (μhat z • scaledU s ρ z - scaledV s ρ Mz z).submatrix
          (hatPermL s ρ) (hatPermR s ρ) * (WMat z).submatrix (hatPermR s ρ) id = 0 := by
        rw [show (WMat z).submatrix (hatPermR s ρ) id = hatG Ξ Ξc D ρ * (FMat z * Φ z) from by
          ext _ _; simp [WMat]]
        simpa [U, V, hatPencilU_def, hatPencilV_def, Matrix.sub_mul, Matrix.smul_mul,
          submatrix_sub, submatrix_smul, Matrix.mul_assoc] using hpen_hat
      ext p j; rw [Matrix.mul_apply, ← Fintype.sum_equiv (hatPermR s ρ) _ _ (fun _ ↦ rfl)]
      simpa [Matrix.mul_apply] using congrFun (congrFun h0 ((hatPermL s ρ).symm p)) j
    have hJ : (lam₀ • 1 + jordanNilp s + (t : ℂ) • M t) * (jordanScaleR s ρ z * WMat z) =
        (lam₀ + z * μhat z) • (jordanScaleR s ρ z * WMat z) := by
      have h0 : jordanScaleL s ρ z * ((z • μhat z • 1 - (jordanNilp s + z ^ (ρ.1 + 1) • Mz z)) *
          (jordanScaleR s ρ z * WMat z)) = 0 := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
          jordanScaleL_mul_pencil_mul_jordanScaleR s ρ Mz hz_ne (μhat z), hsc_zero]
      have h1' := congrArg ((jordanScaleL s ρ z)⁻¹ * ·) h0
      rw [← Matrix.mul_assoc, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp
        (isUnit_jordanScaleL s ρ hz_ne)), Matrix.one_mul, Matrix.mul_zero, Matrix.sub_mul,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, sub_eq_zero] at h1'
      calc (lam₀ • 1 + jordanNilp s + (t : ℂ) • M t) * (jordanScaleR s ρ z * WMat z)
          = lam₀ • (jordanScaleR s ρ z * WMat z) +
              (jordanNilp s + z ^ (ρ.1 + 1) • Mz z) * (jordanScaleR s ρ z * WMat z) := by
            simp [Matrix.add_mul, Matrix.smul_mul, Mz, hpow, add_assoc]
        _ = (lam₀ + z * μhat z) • (jordanScaleR s ρ z * WMat z) := by
            rw [← h1', smul_smul, ← add_smul]
    refine ⟨hxne, ?_⟩; ext r
    have hmat_eq : (A + (t : ℂ) • D) * xMat z = (lam₀ + z * μhat z) • xMat z := by
      calc (A + (t : ℂ) • D) * xMat z
          = ((A + (t : ℂ) • D) * (Ξ + Ξc * P t)) * (jordanScaleR s ρ z * WMat z) := by
            simp [xMat, hpow, Matrix.mul_assoc]
        _ = (Ξ + Ξc * P t) * ((lam₀ • 1 + jordanNilp s + (t : ℂ) • M t) *
              (jordanScaleR s ρ z * WMat z)) := by
            simpa [M, Matrix.mul_assoc] using
              congrArg (· * (jordanScaleR s ρ z * WMat z)) hRic.2.1
        _ = (lam₀ + z * μhat z) • xMat z := by rw [hJ, Matrix.mul_smul]; simp [xMat, hpow]
    change ((A + (t : ℝ) • D) * xMat z) r 0 = _
    rw [show (t : ℝ) • D = (t : ℂ) • D from by ext _ _; simp [Complex.real_smul], hmat_eq]; rfl
  obtain ⟨r₃, hr₃_pos, hr₃⟩ := Metric.mem_nhdsWithin_iff.mp hev_eig
  refine ⟨μhat, xhat, fun l ↦ cτ (l + 2), cv, min r₁ (min r₂ r₃),
    hμhat_an, hxhat_an, hμhat0, hxhat0, hxhat0_ne, lt_min hr₁_pos (lt_min hr₂_pos hr₃_pos),
    fun t ht0 htr ↦ ?_⟩
  obtain ⟨hx_ne, heig⟩ := hr₃ ⟨by
    simpa [Real.dist_eq, abs_of_pos ht0] using
      htr.trans_le ((min_le_right _ _).trans (min_le_right _ _)), ht0⟩
  have hroot : (A + t • D).charpoly.IsRoot (lam₀ + ((t ^ ((ρ.1 + 1 : ℝ)⁻¹) : ℝ) : ℂ) *
      μhat ((t ^ ((ρ.1 + 1 : ℝ)⁻¹) : ℝ) : ℂ)) := by
    rw [IsRoot, eval_charpoly]
    exact exists_mulVec_eq_zero_iff.mp ⟨_, hx_ne, by
      ext _; simp [sub_mulVec, scalar_apply, heig]⟩
  refine ⟨hx_ne, heig, hroot, by
    simpa [f, hderiv_f, smul_eq_mul, Nat.cast_add_one] using
      hsum_τ t ht0 (htr.trans_le (min_le_left _ _)), ?_⟩
  have hsum' := hsum_v' t ht0 (htr.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  rw [← hxhat0]; rw [← show ((t ^ (((0 + 1 : ℕ) : ℝ) / ((ρ.1 + 1 : ℕ) : ℝ)) : ℝ) : ℂ) • cv 0 =
    ((t ^ (((ρ.1 + 1 : ℕ) : ℝ)⁻¹) : ℝ) : ℂ) • deriv xhat 0 by simp [cv, one_div]] at hsum'
  simpa [cv, Nat.cast_add_one] using
    (hasSum_nat_add_iff' 1).mp (by simpa [cv, Nat.cast_add_one] using hsum')

private lemma inj_of_nodup_map_univ {ι α : Type*} [Fintype ι] {f : ι → α}
    (h : ((Finset.univ : Finset ι).val.map f).Nodup) : Function.Injective f := by
  classical
  intro a b hab; by_contra hne
  have hle : (a ::ₘ b ::ₘ 0 : Multiset ι) ≤ Finset.univ.val :=
    Multiset.le_iff_count.mpr fun x ↦ by by_cases ha : x = a <;> by_cases hb : x = b <;> simp_all
  have hnd := Multiset.nodup_of_le (Multiset.map_le_map hle) h; simp [hab] at hnd

/-- Under invertibility of all `jordanW Ξ Ξc D i` (`i : Fin k`) and simplicity of all roots of
`pencilCharPoly (jordanPenU s ρ) (jordanW Ξ Ξc D ρ)`, all `(ρ.1 + 1) * s ρ` perturbed eigenvalues
and eigenvectors of `A + t • D` admit convergent `t ^ (1 / (ρ.1 + 1))`-Puiseux series on `(0, r)`
starting at `jordanWtXi Ξ ρ *ᵥ ν i`. -/
theorem theorem_1b_eigenvectors {A D : Matrix n n ℂ} {Ξ : Matrix n (JordanIdx s) ℂ}
    {Ξc : Matrix n mc ℂ} {A₂₂ : Matrix mc mc ℂ} {lam₀ : ℂ} {ρ : Fin k}
    (hBij : Function.Bijective (fromCols Ξ Ξc).toLin')
    (hA : A * fromCols Ξ Ξc = fromCols Ξ Ξc * fromBlocks (lam₀ • 1 + jordanNilp s) 0 0 A₂₂)
    (hSpec : lam₀ ∉ spectrum ℂ A₂₂) (hWAll : ∀ i : Fin k, IsUnit (jordanW Ξ Ξc D i))
    (hNodup : (pencilCharPoly (jordanPenU s ρ) (jordanW Ξ Ξc D ρ)).roots.Nodup)
    (γ : Fin (s ρ) → ℂ) (μ : Fin (s ρ) → Fin (ρ.1 + 1) → ℂ)
    (ν : Fin (s ρ) → TailTopIdx s ρ → ℂ)
    (hγ : (Finset.univ : Finset (Fin (s ρ))).val.map γ =
      (pencilCharPoly (jordanPenU s ρ) (jordanW Ξ Ξc D ρ)).roots)
    (hμ : ∀ i, (Finset.univ : Finset (Fin (ρ.1 + 1))).val.map (μ i) =
      (X ^ (ρ.1 + 1) - C (γ i)).roots)
    (hν0 : ∀ i, ν i ≠ 0) (hν : ∀ i, (γ i • jordanPenU s ρ - jordanW Ξ Ξc D ρ) *ᵥ ν i = 0) :
    ∃ (lam : Fin (s ρ) → Fin (ρ.1 + 1) → ℝ → ℂ)
      (x : Fin (s ρ) → Fin (ρ.1 + 1) → ℝ → n → ℂ)
      (τ : Fin (s ρ) → Fin (ρ.1 + 1) → ℕ → ℂ)
      (v : Fin (s ρ) → Fin (ρ.1 + 1) → ℕ → n → ℂ) (r : ℝ),
      0 < r ∧ ∀ t : ℝ, 0 < t → t < r →
        (Finset.univ : Finset (Fin (s ρ) × Fin (ρ.1 + 1))).val.map (fun p ↦ lam p.1 p.2 t) ≤
          (A + t • D).charpoly.roots ∧
        ∀ i j,
          x i j t ≠ 0 ∧ (A + t • D) *ᵥ x i j t = lam i j t • x i j t ∧
          HasSum (fun l ↦ ((t ^ (((l + 2 : ℕ) : ℝ) / (ρ.1 + 1 : ℝ)) : ℝ) : ℂ) * τ i j l)
            (lam i j t - lam₀ - ((t ^ ((ρ.1 + 1 : ℝ)⁻¹) : ℝ) : ℂ) * μ i j) ∧
          HasSum (fun l ↦ ((t ^ (((l + 1 : ℕ) : ℝ) / (ρ.1 + 1 : ℝ)) : ℝ) : ℂ) • v i j l)
            (x i j t - jordanWtXi Ξ ρ *ᵥ ν i) := by
  classical
  have hW : IsUnit (jordanW Ξ Ξc D ρ) := hWAll ρ
  have hWSucc : IsUnit (jordanWSucc Ξ Ξc D ρ) :=
    (isUnit_jordanWSucc_iff Ξ Ξc D ρ).mpr fun h ↦ hWAll ⟨ρ.1 + 1, h⟩
  have hγ_simple : ∀ i : Fin (s ρ),
      (pencilCharPoly (jordanPenU s ρ) (jordanW Ξ Ξc D ρ)).rootMultiplicity (γ i) = 1 :=
    fun i ↦ by
      rw [← count_roots]
      exact Multiset.count_eq_one_of_mem hNodup
        (by rw [← hγ]; exact Multiset.mem_map_of_mem γ (Finset.mem_univ i))
  have hμ_pow : ∀ i j, μ i j ^ (ρ.1 + 1) = γ i := fun i j ↦ by
    have hrt := (mem_roots (monic_X_pow_sub_C _ (Nat.succ_ne_zero _)).ne_zero).mp
      (by rw [← hμ i]; exact Multiset.mem_map_of_mem (μ i) (Finset.mem_univ j))
    simpa [IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] using hrt
  have hμ_inj : Function.Injective (fun p : Fin (s ρ) × Fin (ρ.1 + 1) ↦ μ p.1 p.2) := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hEq
    obtain rfl : i₁ = i₂ := inj_of_nodup_map_univ (hγ.symm ▸ hNodup) (by
      rw [← hμ_pow i₁ j₁, ← hμ_pow i₂ j₂]; exact congrArg (· ^ (ρ.1 + 1)) hEq)
    have hγ_ne := pencil_root_ne_zero_of_isUnit hW hWSucc
      (by rw [← hγ]; exact Multiset.mem_map_of_mem γ (Finset.mem_univ i₁))
    have hnd_i : ((Finset.univ : Finset (Fin (ρ.1 + 1))).val.map (μ i₁)).Nodup := by
      rw [hμ i₁, Multiset.nodup_iff_count_le_one]; intro w
      by_cases hmem : w ∈ (X ^ (ρ.1 + 1) - C (γ i₁)).roots
      · have hwp : w ^ (ρ.1 + 1) = γ i₁ := by simpa [IsRoot, sub_eq_zero] using
          (mem_roots (monic_X_pow_sub_C _ (Nat.succ_ne_zero _)).ne_zero).mp hmem
        have hw0 : w ≠ 0 := fun h0 ↦ hγ_ne (by simpa [h0] using hwp.symm)
        rw [count_roots, rootMultiplicity_eq_one_iff.mpr ⟨by simp [IsRoot, hwp],
          by simp [derivative_sub, Nat.cast_add_one_ne_zero, hw0]⟩]
      · rw [Multiset.count_eq_zero.mpr hmem]; exact zero_le_one
    exact Prod.ext rfl (inj_of_nodup_map_univ hnd_i hEq)
  choose μhat xhat τ v r_p hμhat_an _ hμhat0 _ _ hr_p_pos hspec_p using
    fun p : Fin (s ρ) × Fin (ρ.1 + 1) ↦ eigenvector_puiseux_of_simple_eigenvalue hBij hA hSpec
      hW hWSucc (hγ_simple p.1) (hμ_pow p.1 p.2) (hν0 p.1) (hν p.1)
  let zof (t : ℝ) : ℂ := ((t ^ ((ρ.1 + 1 : ℝ)⁻¹) : ℝ) : ℂ)
  let lam (i : Fin (s ρ)) (j : Fin (ρ.1 + 1)) (t : ℝ) := lam₀ + zof t * μhat (i, j) (zof t)
  let x (i : Fin (s ρ)) (j : Fin (ρ.1 + 1)) (t : ℝ) := xhat (i, j) (zof t)
  by_cases hs0 : s ρ = 0
  · refine ⟨lam, x, fun i j ↦ τ (i, j), fun i j ↦ v (i, j), 1, one_pos, fun _ _ _ ↦ ⟨?_, ?_⟩⟩
    · have : IsEmpty (Fin (s ρ) × Fin (ρ.1 + 1)) := ⟨fun p ↦ by have := p.1.isLt; omega⟩; simp
    · intro i; exact absurd i.isLt (by omega)
  · have hne_idx : (Finset.univ : Finset (Fin (s ρ) × Fin (ρ.1 + 1))).Nonempty :=
      ⟨(⟨0, Nat.pos_of_ne_zero hs0⟩, 0), Finset.mem_univ _⟩
    have hpair_sep : ∀ p q : Fin (s ρ) × Fin (ρ.1 + 1),
        ∃ r' > 0, p ≠ q → ∀ t : ℝ, 0 < t → t < r' → lam p.1 p.2 t ≠ lam q.1 q.2 t := fun p q ↦ by
      by_cases hpq : p = q; · exact ⟨1, one_pos, fun h ↦ absurd hpq h⟩
      have hδ : 0 < ‖μ p.1 p.2 - μ q.1 q.2‖ / 2 :=
        half_pos (norm_sub_pos_iff.mpr fun h ↦ hpq (hμ_inj h))
      have htend_z : Tendsto zof (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa [zof, Nat.cast_add_one] using Complex.tendsto_rpow_inv_nhdsGT (ρ.1 + 1)
      obtain ⟨r', hr'_pos, hr'⟩ := Metric.mem_nhdsWithin_iff.mp
        ((htend_z.eventually ((hμhat_an p).continuousAt.eventually
            (Metric.ball_mem_nhds _ hδ))).and
          (htend_z.eventually ((hμhat_an q).continuousAt.eventually (Metric.ball_mem_nhds _ hδ))))
      refine ⟨r', hr'_pos, fun _ t ht0 htr hlam ↦ ?_⟩
      obtain ⟨hp_d, hq_d⟩ := hr' ⟨by simpa [Real.dist_eq, abs_of_pos ht0] using htr, ht0⟩
      have hμ_eq := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ht0 _).ne')
        (add_left_cancel hlam)
      rw [dist_eq_norm, norm_sub_rev, hμhat0 p] at hp_d
      rw [dist_eq_norm, hμhat0 q, ← hμ_eq] at hq_d
      linarith [norm_sub_le_norm_sub_add_norm_sub (μ p.1 p.2) (μhat p (zof t)) (μ q.1 q.2)]
    choose r_sep hr_sep_pos hr_sep using hpair_sep
    let hne_pair : (Finset.univ : Finset
        ((Fin (s ρ) × Fin (ρ.1 + 1)) × (Fin (s ρ) × Fin (ρ.1 + 1)))).Nonempty :=
      ⟨(hne_idx.choose, hne_idx.choose), Finset.mem_univ _⟩
    refine ⟨lam, x, fun i j ↦ τ (i, j), fun i j ↦ v (i, j),
      min (Finset.univ.inf' hne_idx r_p) (Finset.univ.inf' hne_pair fun pq ↦ r_sep pq.1 pq.2),
      lt_min ((Finset.lt_inf'_iff _).mpr fun p _ ↦ hr_p_pos p)
        ((Finset.lt_inf'_iff _).mpr fun pq _ ↦ hr_sep_pos pq.1 pq.2), fun t ht0 htr ↦ ?_⟩
    have htr₁ : ∀ p, t < r_p p := fun p ↦
      (htr.trans_le (min_le_left _ _)).trans_le (Finset.inf'_le _ (Finset.mem_univ p))
    have hinj_t : Function.Injective (fun p : Fin (s ρ) × Fin (ρ.1 + 1) ↦ lam p.1 p.2 t) :=
      fun p q hpq ↦ by
        by_contra hne; exact hr_sep p q hne t ht0 ((htr.trans_le (min_le_right _ _)).trans_le
          (Finset.inf'_le _ (Finset.mem_univ (p, q)))) hpq
    refine ⟨Multiset.le_iff_count.mpr fun w ↦ ?_, fun i j ↦
      let h := hspec_p (i, j) t ht0 (htr₁ (i, j)); ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩
    by_cases hw : w ∈ (Finset.univ : Finset (Fin (s ρ) × Fin (ρ.1 + 1))).val.map
        (fun p ↦ lam p.1 p.2 t)
    · obtain ⟨p, -, rfl⟩ := Multiset.mem_map.mp hw
      have hnd := Multiset.Nodup.map hinj_t (Finset.univ : Finset _).nodup
      rw [Multiset.count_eq_one_of_mem hnd hw]
      exact Multiset.count_pos.mpr ((mem_roots (charpoly_monic _).ne_zero).mpr
        (hspec_p p t ht0 (htr₁ p)).2.2.1)
    · rw [Multiset.count_eq_zero.mpr hw]; exact Nat.zero_le _

end Papers.arxiv_2311_12219
