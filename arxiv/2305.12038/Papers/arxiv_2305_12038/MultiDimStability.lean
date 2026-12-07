/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Esmaily, Dongjie Jia,
   "Stabilized finite element methods for the time-spectral convection-diffusion equation",
   arXiv:2305.12038 (v4), https://arxiv.org/abs/2305.12038v4. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_12038.MultiDim
public import Papers.arxiv_2305_12038.MultiDimStabilized

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Multidimensional Tangent Matrix Stability and Energy Identities

This module formalizes the tangent matrix stability criteria and quadratic energy identities from
Section 3.1 of Esmaily and Jia (`arXiv:2305.12038v4`), building on
`Papers.arxiv_2305_12038.MultiDim` and `Papers.arxiv_2305_12038.MultiDimStabilized`:

1. Block `2M × 2M` tangent matrix `tangentMatrix` (`pd-req`, `pd-req2`), quadratic form pairing
   identities, and nonsingularity / unique solvability of non-symmetric matrices with strictly
   positive quadratic form;
2. Energy identities and coercivity bounds for Galerkin (`cv-gal`), VMS/GLS (`cv-vms`), SUPG
   (`cv-supg`), and ASU (`cv-asu`);
3. Open unit interval `(0, 1) ⊂ ℝ^1` domain `unitIntervalE1` used by the positive stability
   witnesses (`Papers.arxiv_2305_12038.MultiDimStabilityPosWitnesses`) and high-frequency
   negative/erratum counterexamples (`Papers.arxiv_2305_12038.MultiDimStabilityNegWitnesses`).

## Main declarations

* Tangent matrix and linear system stability: `tangentMatrix`, `tangentMatrix_def`,
  `dotProduct_tangentMatrix_mulVec`, `dotProduct_tangentMatrix_mulVec_self`,
  `isUnit_of_dotProduct_mulVec_pos`, `existsUnique_mulVec_eq_of_dotProduct_pos`.
* Energy identities: `galerkinFormMD_self_eq`, `galerkinFormMD_self_nonneg`,
  `galerkinFormMD_self_pos`, `vmsFormMD_self_eq`, `galerkinFormMD_self_le_vmsFormMD_self`,
  `vmsFormMD_self_nonneg`, `vmsFormMD_self_pos`, `supgFormMD_self_eq_raw`, `supgFormMD_self_eq`,
  `asuFormMD_self_eq`.
* Reference 1D Euclidean domain: `unitIntervalE1`, `unitIntervalE1_def`.

## Source correspondence

* `main.tex` (`arXiv:2305.12038v4`, Section 3.1):
  * , : `tangentMatrix`,
    `dotProduct_tangentMatrix_mulVec_self`, `isUnit_of_dotProduct_mulVec_pos`,
    `existsUnique_mulVec_eq_of_dotProduct_pos`.
  * , , , :
    `galerkinFormMD_self_eq`, `supgFormMD_self_eq`, `vmsFormMD_self_eq`, `asuFormMD_self_eq`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_2305_12038

private lemma integrableOn_fun_add' {E : Type*} [MeasurableSpace E] {μ : Measure E} {Ω : Set E}
    {f g : E → ℝ} (hf : IntegrableOn f Ω μ) (hg : IntegrableOn g Ω μ) :
    IntegrableOn (fun x ↦ f x + g x) Ω μ :=
  hf.add hg

private lemma integrableOn_fun_sub' {E : Type*} [MeasurableSpace E] {μ : Measure E} {Ω : Set E}
    {f g : E → ℝ} (hf : IntegrableOn f Ω μ) (hg : IntegrableOn g Ω μ) :
    IntegrableOn (fun x ↦ f x - g x) Ω μ :=
  hf.sub hg

private lemma integrableOn_fun_neg' {E : Type*} [MeasurableSpace E] {μ : Measure E} {Ω : Set E}
    {f : E → ℝ} (hf : IntegrableOn f Ω μ) :
    IntegrableOn (fun x ↦ -(f x)) Ω μ :=
  hf.neg

private lemma integral_fun_add' {E : Type*} [MeasurableSpace E] {μ : Measure E} {Ω : Set E}
    {f g : E → ℝ} (hf : IntegrableOn f Ω μ) (hg : IntegrableOn g Ω μ) :
    (∫ x in Ω, (f x + g x) ∂μ) = (∫ x in Ω, f x ∂μ) + (∫ x in Ω, g x ∂μ) :=
  integral_add hf hg

private lemma integral_fun_neg' {E : Type*} [MeasurableSpace E] {μ : Measure E} {Ω : Set E}
    {f : E → ℝ} : (∫ x in Ω, -(f x) ∂μ) = -(∫ x in Ω, f x ∂μ) :=
  integral_neg f

/-! ### 1. Tangent Matrix and Stability Properties -/

section TangentAndStability

/-- Block `2M × 2M` tangent matrix `K` associated with `B` and basis `Φ` (`pd-req`). -/
def tangentMatrix {E : Type*} {M : ℕ}
    (B : (E → ℝ) → (E → ℝ) → (E → ℝ) → (E → ℝ) → ℝ)
    (Φ : Fin M → (E → ℝ)) : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℝ :=
  Matrix.of fun p q ↦ match p, q with
    | Sum.inl i, Sum.inl j => B (Φ i) 0 (Φ j) 0
    | Sum.inl i, Sum.inr j => B (Φ i) 0 0 (Φ j)
    | Sum.inr i, Sum.inl j => B 0 (Φ i) (Φ j) 0
    | Sum.inr i, Sum.inr j => B 0 (Φ i) 0 (Φ j)

/-- Definitional entry formula for `tangentMatrix`. -/
theorem tangentMatrix_def {E : Type*} {M : ℕ}
    (B : (E → ℝ) → (E → ℝ) → (E → ℝ) → (E → ℝ) → ℝ)
    (Φ : Fin M → (E → ℝ)) (p q : Fin M ⊕ Fin M) :
    tangentMatrix B Φ p q = match p, q with
      | Sum.inl i, Sum.inl j => B (Φ i) 0 (Φ j) 0
      | Sum.inl i, Sum.inr j => B (Φ i) 0 0 (Φ j)
      | Sum.inr i, Sum.inl j => B 0 (Φ i) (Φ j) 0
      | Sum.inr i, Sum.inr j => B 0 (Φ i) 0 (Φ j) := by rfl

/-- Bilinear pairing identity `cᵀ K d = B (w_r, w_i; φ_r, φ_i)` on a submodule `V`. -/
theorem dotProduct_tangentMatrix_mulVec {E : Type*} {M : ℕ}
    (B : (E → ℝ) → (E → ℝ) → (E → ℝ) → (E → ℝ) → ℝ)
    (Φ : Fin M → (E → ℝ)) (V : Submodule ℝ (E → ℝ)) (hΦ : ∀ i, Φ i ∈ V)
    (hadd_l : ∀ u₁ u₂ v₁ v₂ w₁ w₂, u₁ ∈ V → u₂ ∈ V → v₁ ∈ V → v₂ ∈ V → w₁ ∈ V → w₂ ∈ V →
      B (u₁ + u₂) (v₁ + v₂) w₁ w₂ = B u₁ v₁ w₁ w₂ + B u₂ v₂ w₁ w₂)
    (hsmul_l : ∀ (r : ℝ) u v w₁ w₂, u ∈ V → v ∈ V → w₁ ∈ V → w₂ ∈ V →
      B (r • u) (r • v) w₁ w₂ = r * B u v w₁ w₂)
    (hadd_r : ∀ u₁ u₂ v₁ v₂ w₁ w₂, u₁ ∈ V → u₂ ∈ V → v₁ ∈ V → v₂ ∈ V → w₁ ∈ V → w₂ ∈ V →
      B u₁ u₂ (v₁ + v₂) (w₁ + w₂) = B u₁ u₂ v₁ w₁ + B u₁ u₂ v₂ w₂)
    (hsmul_r : ∀ (r : ℝ) u₁ u₂ v w, u₁ ∈ V → u₂ ∈ V → v ∈ V → w ∈ V →
      B u₁ u₂ (r • v) (r • w) = r * B u₁ u₂ v w)
    (c d : Fin M ⊕ Fin M → ℝ) :
    dotProduct c (tangentMatrix B Φ *ᵥ d) =
      B (∑ i : Fin M, c (Sum.inl i) • Φ i) (∑ i : Fin M, c (Sum.inr i) • Φ i)
        (∑ j : Fin M, d (Sum.inl j) • Φ j) (∑ j : Fin M, d (Sum.inr j) • Φ j) := by
  classical
  have hzero_l : ∀ w₁ w₂, w₁ ∈ V → w₂ ∈ V → B 0 0 w₁ w₂ = 0 := fun w₁ w₂ hw₁ hw₂ ↦ by
    simpa using hsmul_l 0 0 0 w₁ w₂ V.zero_mem V.zero_mem hw₁ hw₂
  have hzero_r : ∀ u₁ u₂, u₁ ∈ V → u₂ ∈ V → B u₁ u₂ 0 0 = 0 := fun u₁ u₂ hu₁ hu₂ ↦ by
    simpa using hsmul_r 0 u₁ u₂ 0 0 hu₁ hu₂ V.zero_mem V.zero_mem
  have hsum_l : ∀ (s : Finset (Fin M)) (w₁ w₂ : E → ℝ), w₁ ∈ V → w₂ ∈ V →
      B (∑ i ∈ s, c (Sum.inl i) • Φ i) (∑ i ∈ s, c (Sum.inr i) • Φ i) w₁ w₂ =
        ∑ i ∈ s, (c (Sum.inl i) * B (Φ i) 0 w₁ w₂ + c (Sum.inr i) * B 0 (Φ i) w₁ w₂) := by
    intro s w₁ w₂ hw₁ hw₂
    induction s using Finset.induction_on with
    | empty => simp [hzero_l w₁ w₂ hw₁ hw₂]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi,
        hadd_l _ _ _ _ _ _ (V.smul_mem _ (hΦ i)) (V.sum_mem fun j _ ↦ V.smul_mem _ (hΦ j))
          (V.smul_mem _ (hΦ i)) (V.sum_mem fun j _ ↦ V.smul_mem _ (hΦ j)) hw₁ hw₂, ih]
      have hsplit : B (c (Sum.inl i) • Φ i) (c (Sum.inr i) • Φ i) w₁ w₂ =
          B (c (Sum.inl i) • Φ i + 0) (0 + c (Sum.inr i) • Φ i) w₁ w₂ := by simp
      rw [hsplit, hadd_l _ _ _ _ _ _ (V.smul_mem _ (hΦ i)) V.zero_mem V.zero_mem
        (V.smul_mem _ (hΦ i)) hw₁ hw₂]
      have h1 : B (c (Sum.inl i) • Φ i) 0 w₁ w₂ = c (Sum.inl i) * B (Φ i) 0 w₁ w₂ := by
        simpa using hsmul_l (c (Sum.inl i)) (Φ i) 0 w₁ w₂ (hΦ i) V.zero_mem hw₁ hw₂
      have h2 : B 0 (c (Sum.inr i) • Φ i) w₁ w₂ = c (Sum.inr i) * B 0 (Φ i) w₁ w₂ := by
        simpa using hsmul_l (c (Sum.inr i)) 0 (Φ i) w₁ w₂ V.zero_mem (hΦ i) hw₁ hw₂
      rw [h1, h2]
  have hsum_r : ∀ (s : Finset (Fin M)) (u₁ u₂ : E → ℝ), u₁ ∈ V → u₂ ∈ V →
      B u₁ u₂ (∑ j ∈ s, d (Sum.inl j) • Φ j) (∑ j ∈ s, d (Sum.inr j) • Φ j) =
        ∑ j ∈ s, (d (Sum.inl j) * B u₁ u₂ (Φ j) 0 + d (Sum.inr j) * B u₁ u₂ 0 (Φ j)) := by
    intro s u₁ u₂ hu₁ hu₂
    induction s using Finset.induction_on with
    | empty => simp [hzero_r u₁ u₂ hu₁ hu₂]
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, Finset.sum_insert hj,
        hadd_r _ _ _ _ _ _ hu₁ hu₂ (V.smul_mem _ (hΦ j))
          (V.sum_mem fun k _ ↦ V.smul_mem _ (hΦ k))
          (V.smul_mem _ (hΦ j)) (V.sum_mem fun k _ ↦ V.smul_mem _ (hΦ k)), ih]
      have hsplit : B u₁ u₂ (d (Sum.inl j) • Φ j) (d (Sum.inr j) • Φ j) =
          B u₁ u₂ (d (Sum.inl j) • Φ j + 0) (0 + d (Sum.inr j) • Φ j) := by simp
      rw [hsplit, hadd_r _ _ _ _ _ _ hu₁ hu₂ (V.smul_mem _ (hΦ j)) V.zero_mem V.zero_mem
        (V.smul_mem _ (hΦ j))]
      have h1 : B u₁ u₂ (d (Sum.inl j) • Φ j) 0 = d (Sum.inl j) * B u₁ u₂ (Φ j) 0 := by
        simpa using hsmul_r (d (Sum.inl j)) u₁ u₂ (Φ j) 0 hu₁ hu₂ (hΦ j) V.zero_mem
      have h2 : B u₁ u₂ 0 (d (Sum.inr j) • Φ j) = d (Sum.inr j) * B u₁ u₂ 0 (Φ j) := by
        simpa using hsmul_r (d (Sum.inr j)) u₁ u₂ 0 (Φ j) hu₁ hu₂ V.zero_mem (hΦ j)
      rw [h1, h2]
  rw [hsum_l Finset.univ _ _ (V.sum_mem fun j _ ↦ V.smul_mem _ (hΦ j))
    (V.sum_mem fun j _ ↦ V.smul_mem _ (hΦ j))]
  simp only [hsum_r Finset.univ _ _ (hΦ _) V.zero_mem,
    hsum_r Finset.univ _ _ V.zero_mem (hΦ _), dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
    tangentMatrix_def]
  simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  have hcongr : ∀ f g : Fin M → Fin M → ℝ, (∀ i j, f i j = g i j) →
      (∑ i : Fin M, ∑ j : Fin M, f i j) = ∑ i : Fin M, ∑ j : Fin M, g i j :=
    fun _ _ h ↦ Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ h i j
  rw [hcongr (fun i j ↦ c (Sum.inl i) * (d (Sum.inl j) * B (Φ i) 0 (Φ j) 0))
      (fun i j ↦ c (Sum.inl i) * (B (Φ i) 0 (Φ j) 0 * d (Sum.inl j))) (fun _ _ ↦ by ring),
    hcongr (fun i j ↦ c (Sum.inl i) * (d (Sum.inr j) * B (Φ i) 0 0 (Φ j)))
      (fun i j ↦ c (Sum.inl i) * (B (Φ i) 0 0 (Φ j) * d (Sum.inr j))) (fun _ _ ↦ by ring),
    hcongr (fun i j ↦ c (Sum.inr i) * (d (Sum.inl j) * B 0 (Φ i) (Φ j) 0))
      (fun i j ↦ c (Sum.inr i) * (B 0 (Φ i) (Φ j) 0 * d (Sum.inl j))) (fun _ _ ↦ by ring),
    hcongr (fun i j ↦ c (Sum.inr i) * (d (Sum.inr j) * B 0 (Φ i) 0 (Φ j)))
      (fun i j ↦ c (Sum.inr i) * (B 0 (Φ i) 0 (Φ j) * d (Sum.inr j))) (fun _ _ ↦ by ring)]

/-- Quadratic form identity `cᵀ K c = B(w_r, w_i; w_r, w_i)` (`pd-req2`). -/
theorem dotProduct_tangentMatrix_mulVec_self {E : Type*} {M : ℕ}
    (B : (E → ℝ) → (E → ℝ) → (E → ℝ) → (E → ℝ) → ℝ)
    (Φ : Fin M → (E → ℝ)) (V : Submodule ℝ (E → ℝ)) (hΦ : ∀ i, Φ i ∈ V)
    (hadd_l : ∀ u₁ u₂ v₁ v₂ w₁ w₂, u₁ ∈ V → u₂ ∈ V → v₁ ∈ V → v₂ ∈ V → w₁ ∈ V → w₂ ∈ V →
      B (u₁ + u₂) (v₁ + v₂) w₁ w₂ = B u₁ v₁ w₁ w₂ + B u₂ v₂ w₁ w₂)
    (hsmul_l : ∀ (r : ℝ) u v w₁ w₂, u ∈ V → v ∈ V → w₁ ∈ V → w₂ ∈ V →
      B (r • u) (r • v) w₁ w₂ = r * B u v w₁ w₂)
    (hadd_r : ∀ u₁ u₂ v₁ v₂ w₁ w₂, u₁ ∈ V → u₂ ∈ V → v₁ ∈ V → v₂ ∈ V → w₁ ∈ V → w₂ ∈ V →
      B u₁ u₂ (v₁ + v₂) (w₁ + w₂) = B u₁ u₂ v₁ w₁ + B u₁ u₂ v₂ w₂)
    (hsmul_r : ∀ (r : ℝ) u₁ u₂ v w, u₁ ∈ V → u₂ ∈ V → v ∈ V → w ∈ V →
      B u₁ u₂ (r • v) (r • w) = r * B u₁ u₂ v w)
    (c : Fin M ⊕ Fin M → ℝ) :
    dotProduct c (tangentMatrix B Φ *ᵥ c) =
      B (∑ i : Fin M, c (Sum.inl i) • Φ i) (∑ i : Fin M, c (Sum.inr i) • Φ i)
        (∑ i : Fin M, c (Sum.inl i) • Φ i) (∑ i : Fin M, c (Sum.inr i) • Φ i) :=
  dotProduct_tangentMatrix_mulVec B Φ V hΦ hadd_l hsmul_l hadd_r hsmul_r c c

/-- Any square real matrix `K` (symmetric or not) with `0 < cᵀ K c` for `c ≠ 0` is nonsingular. -/
theorem isUnit_of_dotProduct_mulVec_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} (hpos : ∀ c : ι → ℝ, c ≠ 0 → 0 < dotProduct c (K *ᵥ c)) : IsUnit K := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨c, hc_ne, hc_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hlt := hpos c hc_ne
  rw [hc_zero, dotProduct_zero] at hlt
  exact lt_irrefl 0 hlt

/-- Any square real matrix `K` with strictly positive quadratic form has a unique solution to
`K *ᵥ x = b`. -/
theorem existsUnique_mulVec_eq_of_dotProduct_pos {ι : Type*} [Fintype ι]
    {K : Matrix ι ι ℝ} (hpos : ∀ c : ι → ℝ, c ≠ 0 → 0 < dotProduct c (K *ᵥ c))
    (b : ι → ℝ) : ∃! x : ι → ℝ, K *ᵥ x = b := by
  classical
  obtain ⟨u, hu⟩ := isUnit_of_dotProduct_mulVec_pos hpos
  refine ⟨((u⁻¹ : (Matrix ι ι ℝ)ˣ) : Matrix ι ι ℝ) *ᵥ b, ?_, ?_⟩
  · dsimp only
    rw [Matrix.mulVec_mulVec, ← hu, Units.mul_inv, Matrix.one_mulVec]
  · intro y hy
    rw [← hy, Matrix.mulVec_mulVec, ← hu, Units.inv_mul, Matrix.one_mulVec]

section EnergyIdentities

variable {d : ℕ}

/-- Galerkin energy identity (`cv-gal`): `E_G = ∫_Ω κ (‖∇w_r‖² + ‖∇w_i‖²)`. -/
theorem galerkinFormMD_self_eq (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ω : ℝ)
    (κ w_r w_i : EuclideanSpace ℝ (Fin d) → ℝ)
    (hconv_r : l2Inner Ω w_r (fun x ↦ inner ℝ (a x) (euclidGrad w_r x)) = 0)
    (hconv_i : l2Inner Ω w_i (fun x ↦ inner ℝ (a x) (euclidGrad w_i x)) = 0)
    (hκ_r : IntegrableOn (fun x ↦ κ x * ‖euclidGrad w_r x‖ ^ 2) Ω)
    (hκ_i : IntegrableOn (fun x ↦ κ x * ‖euclidGrad w_i x‖ ^ 2) Ω) :
    galerkinFormMD Ω a ω κ w_r w_i w_r w_i =
      ∫ x in Ω, κ x * (‖euclidGrad w_r x‖ ^ 2 + ‖euclidGrad w_i x‖ ^ 2) := by
  rw [galerkinFormMD_def, hconv_r, hconv_i]
  have hfreq : l2Inner Ω w_r (fun x ↦ ω * w_i x) = l2Inner Ω w_i (fun x ↦ ω * w_r x) := by
    rw [l2Inner_def, l2Inner_def]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
  rw [hfreq, l2VecInner_def, l2VecInner_def]
  simp only [inner_smul_right, real_inner_self_eq_norm_sq]
  have hsum_eq :
      (-(l2Inner Ω w_i fun x ↦ ω * w_r x) + 0 +
          ∫ x in Ω, κ x * ‖euclidGrad w_r x‖ ^ 2) +
        (l2Inner Ω w_i fun x ↦ ω * w_r x) + 0 +
        (∫ x in Ω, κ x * ‖euclidGrad w_i x‖ ^ 2) =
      (∫ x in Ω, κ x * ‖euclidGrad w_r x‖ ^ 2) +
        ∫ x in Ω, κ x * ‖euclidGrad w_i x‖ ^ 2 := by ring
  rw [hsum_eq, ← integral_fun_add' hκ_r hκ_i]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)

/-- Nonnegativity of `galerkinFormMD Ω a ω κ w_r w_i w_r w_i` when `κ ≥ 0`. -/
theorem galerkinFormMD_self_nonneg (Ω : Set (EuclideanSpace ℝ (Fin d))) (hΩ : MeasurableSet Ω)
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ω : ℝ)
    (κ w_r w_i : EuclideanSpace ℝ (Fin d) → ℝ) (hκ_nonneg : ∀ x ∈ Ω, 0 ≤ κ x)
    (hconv_r : l2Inner Ω w_r (fun x ↦ inner ℝ (a x) (euclidGrad w_r x)) = 0)
    (hconv_i : l2Inner Ω w_i (fun x ↦ inner ℝ (a x) (euclidGrad w_i x)) = 0)
    (hκ_r : IntegrableOn (fun x ↦ κ x * ‖euclidGrad w_r x‖ ^ 2) Ω)
    (hκ_i : IntegrableOn (fun x ↦ κ x * ‖euclidGrad w_i x‖ ^ 2) Ω) :
    0 ≤ galerkinFormMD Ω a ω κ w_r w_i w_r w_i := by
  rw [galerkinFormMD_self_eq Ω a ω κ w_r w_i hconv_r hconv_i hκ_r hκ_i]
  exact setIntegral_nonneg hΩ fun x hx ↦
    mul_nonneg (hκ_nonneg x hx) (add_nonneg (sq_nonneg _) (sq_nonneg _))

private lemma integrableOn_kappa_grad_sq_sum {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {κ w_r w_i : EuclideanSpace ℝ (Fin d) → ℝ}
    (hκ_r : IntegrableOn (fun x ↦ κ x * ‖euclidGrad w_r x‖ ^ 2) Ω)
    (hκ_i : IntegrableOn (fun x ↦ κ x * ‖euclidGrad w_i x‖ ^ 2) Ω) :
    IntegrableOn (fun x ↦ κ x * (‖euclidGrad w_r x‖ ^ 2 + ‖euclidGrad w_i x‖ ^ 2)) Ω := by
  have hfun : (fun x ↦ κ x * (‖euclidGrad w_r x‖ ^ 2 + ‖euclidGrad w_i x‖ ^ 2)) =
      fun x ↦ κ x * ‖euclidGrad w_r x‖ ^ 2 + κ x * ‖euclidGrad w_i x‖ ^ 2 := by
    ext x; ring
  rw [hfun]
  exact integrableOn_fun_add' hκ_r hκ_i

/-- Strict positivity of `galerkinFormMD Ω a ω κ w_r w_i w_r w_i` when `κ ≥ κ₀ > 0` and
`(∇w_r, ∇w_i)` is not a.e. zero on `Ω`. -/
theorem galerkinFormMD_self_pos (Ω : Set (EuclideanSpace ℝ (Fin d))) (hΩ : MeasurableSet Ω)
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ω κ₀ : ℝ)
    (κ w_r w_i : EuclideanSpace ℝ (Fin d) → ℝ)
    (hκ₀ : 0 < κ₀) (hκ_lb : ∀ x ∈ Ω, κ₀ ≤ κ x)
    (hconv_r : l2Inner Ω w_r (fun x ↦ inner ℝ (a x) (euclidGrad w_r x)) = 0)
    (hconv_i : l2Inner Ω w_i (fun x ↦ inner ℝ (a x) (euclidGrad w_i x)) = 0)
    (hκ_r : IntegrableOn (fun x ↦ κ x * ‖euclidGrad w_r x‖ ^ 2) Ω)
    (hκ_i : IntegrableOn (fun x ↦ κ x * ‖euclidGrad w_i x‖ ^ 2) Ω)
    (hnz : ¬ ((∀ᵐ x ∂(volume.restrict Ω), euclidGrad w_r x = 0) ∧
      (∀ᵐ x ∂(volume.restrict Ω), euclidGrad w_i x = 0))) :
    0 < galerkinFormMD Ω a ω κ w_r w_i w_r w_i := by
  rw [galerkinFormMD_self_eq Ω a ω κ w_r w_i hconv_r hconv_i hκ_r hκ_i]
  have hint : Integrable (fun x ↦ κ x * (‖euclidGrad w_r x‖ ^ 2 + ‖euclidGrad w_i x‖ ^ 2))
      (volume.restrict Ω) := integrableOn_kappa_grad_sq_sum hκ_r hκ_i
  have hnonneg : 0 ≤ᵐ[volume.restrict Ω]
      fun x ↦ κ x * (‖euclidGrad w_r x‖ ^ 2 + ‖euclidGrad w_i x‖ ^ 2) := by
    filter_upwards [ae_restrict_mem hΩ] with x hx
    exact mul_nonneg (le_trans hκ₀.le (hκ_lb x hx)) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [integral_pos_iff_support_of_nonneg_ae hnonneg hint]
  by_contra hsupp
  rw [not_lt, nonpos_iff_eq_zero] at hsupp
  have hae0 : ∀ᵐ x ∂(volume.restrict Ω),
      κ x * (‖euclidGrad w_r x‖ ^ 2 + ‖euclidGrad w_i x‖ ^ 2) = 0 := by
    rw [ae_iff]; exact hsupp
  apply hnz
  constructor <;> filter_upwards [ae_restrict_mem hΩ, hae0] with x hx hzero
  · have hsum0 := (mul_eq_zero.mp hzero).resolve_left (lt_of_lt_of_le hκ₀ (hκ_lb x hx)).ne'
    have hsq0 : ‖euclidGrad w_r x‖ ^ 2 = 0 := by
      linarith [sq_nonneg ‖euclidGrad w_r x‖, sq_nonneg ‖euclidGrad w_i x‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  · have hsum0 := (mul_eq_zero.mp hzero).resolve_left (lt_of_lt_of_le hκ₀ (hκ_lb x hx)).ne'
    have hsq0 : ‖euclidGrad w_i x‖ ^ 2 = 0 := by
      linarith [sq_nonneg ‖euclidGrad w_r x‖, sq_nonneg ‖euclidGrad w_i x‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

/-- VMS/GLS energy identity (`cv-vms`). -/
theorem vmsFormMD_self_eq (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ω : ℝ)
    (κ τ w_r w_i : EuclideanSpace ℝ (Fin d) → ℝ)
    (hconv_r : l2Inner Ω w_r (fun x ↦ inner ℝ (a x) (euclidGrad w_r x)) = 0)
    (hconv_i : l2Inner Ω w_i (fun x ↦ inner ℝ (a x) (euclidGrad w_i x)) = 0)
    (hκ_r : IntegrableOn (fun x ↦ κ x * ‖euclidGrad w_r x‖ ^ 2) Ω)
    (hκ_i : IntegrableOn (fun x ↦ κ x * ‖euclidGrad w_i x‖ ^ 2) Ω)
    (hr₁ : IntegrableOn
      (fun x ↦ (τ x * inner ℝ (a x) (euclidGrad w_r x)) * resRealLin a ω w_r w_i x) Ω)
    (hr₂ : IntegrableOn (fun x ↦ (τ x * ω * w_i x) * resRealLin a ω w_r w_i x) Ω)
    (hi₁ : IntegrableOn
      (fun x ↦ (τ x * inner ℝ (a x) (euclidGrad w_i x)) * resImagLin a ω w_r w_i x) Ω)
    (hi₂ : IntegrableOn (fun x ↦ (τ x * ω * w_r x) * resImagLin a ω w_r w_i x) Ω) :
    vmsFormMD Ω a ω κ τ w_r w_i w_r w_i =
      ∫ x in Ω, (κ x * (‖euclidGrad w_r x‖ ^ 2 + ‖euclidGrad w_i x‖ ^ 2) +
        τ x * ((ω * w_i x - inner ℝ (a x) (euclidGrad w_r x)) ^ 2 +
          (ω * w_r x + inner ℝ (a x) (euclidGrad w_i x)) ^ 2)) := by
  rw [vmsFormMD_eq_gls Ω a ω κ τ w_r w_i w_r w_i hr₁ hr₂ hi₁ hi₂,
    galerkinFormMD_self_eq Ω a ω κ w_r w_i hconv_r hconv_i hκ_r hκ_i]
  have hrr : IntegrableOn (fun x ↦ (τ x * resRealLin a ω w_r w_i x) *
      resRealLin a ω w_r w_i x) Ω := by
    have hfun : (fun x ↦ (τ x * resRealLin a ω w_r w_i x) * resRealLin a ω w_r w_i x) =
        fun x ↦ (τ x * inner ℝ (a x) (euclidGrad w_r x)) * resRealLin a ω w_r w_i x -
          (τ x * ω * w_i x) * resRealLin a ω w_r w_i x := by
      ext x; rw [resRealLin_def]; ring
    rw [hfun]; exact integrableOn_fun_sub' hr₁ hr₂
  have hii : IntegrableOn (fun x ↦ (τ x * resImagLin a ω w_r w_i x) *
      resImagLin a ω w_r w_i x) Ω := by
    have hfun : (fun x ↦ (τ x * resImagLin a ω w_r w_i x) * resImagLin a ω w_r w_i x) =
        fun x ↦ (τ x * inner ℝ (a x) (euclidGrad w_i x)) * resImagLin a ω w_r w_i x +
          (τ x * ω * w_r x) * resImagLin a ω w_r w_i x := by
      ext x; rw [resImagLin_def]; ring
    rw [hfun]; exact integrableOn_fun_add' hi₁ hi₂
  have hκsum := integrableOn_kappa_grad_sq_sum hκ_r hκ_i
  rw [l2Inner_def, l2Inner_def, add_assoc, ← integral_fun_add' hrr hii,
    ← integral_fun_add' hκsum (integrableOn_fun_add' hrr hii)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [resRealLin_def, resImagLin_def]; ring

/-- Monotonicity `E_G ≤ E_V` when `0 ≤ τ` on `Ω`. -/
theorem galerkinFormMD_self_le_vmsFormMD_self (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (hΩ : MeasurableSet Ω) (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ω : ℝ)
    (κ τ w_r w_i : EuclideanSpace ℝ (Fin d) → ℝ) (hτ_nonneg : ∀ x ∈ Ω, 0 ≤ τ x)
    (hr₁ : IntegrableOn
      (fun x ↦ (τ x * inner ℝ (a x) (euclidGrad w_r x)) * resRealLin a ω w_r w_i x) Ω)
    (hr₂ : IntegrableOn (fun x ↦ (τ x * ω * w_i x) * resRealLin a ω w_r w_i x) Ω)
    (hi₁ : IntegrableOn
      (fun x ↦ (τ x * inner ℝ (a x) (euclidGrad w_i x)) * resImagLin a ω w_r w_i x) Ω)
    (hi₂ : IntegrableOn (fun x ↦ (τ x * ω * w_r x) * resImagLin a ω w_r w_i x) Ω) :
    galerkinFormMD Ω a ω κ w_r w_i w_r w_i ≤ vmsFormMD Ω a ω κ τ w_r w_i w_r w_i := by
  rw [vmsFormMD_eq_gls Ω a ω κ τ w_r w_i w_r w_i hr₁ hr₂ hi₁ hi₂]
  have h1 : 0 ≤ l2Inner Ω (fun x ↦ τ x * resRealLin a ω w_r w_i x) (resRealLin a ω w_r w_i) := by
    rw [l2Inner_def]
    exact setIntegral_nonneg hΩ fun x hx ↦ by
      rw [mul_assoc]; exact mul_nonneg (hτ_nonneg x hx) (mul_self_nonneg _)
  have h2 : 0 ≤ l2Inner Ω (fun x ↦ τ x * resImagLin a ω w_r w_i x) (resImagLin a ω w_r w_i) := by
    rw [l2Inner_def]
    exact setIntegral_nonneg hΩ fun x hx ↦ by
      rw [mul_assoc]; exact mul_nonneg (hτ_nonneg x hx) (mul_self_nonneg _)
  linarith

/-- Nonnegativity of `vmsFormMD Ω a ω κ τ w_r w_i w_r w_i` when `κ ≥ 0` and `τ ≥ 0`. -/
theorem vmsFormMD_self_nonneg (Ω : Set (EuclideanSpace ℝ (Fin d))) (hΩ : MeasurableSet Ω)
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ω : ℝ)
    (κ τ w_r w_i : EuclideanSpace ℝ (Fin d) → ℝ)
    (hκ_nonneg : ∀ x ∈ Ω, 0 ≤ κ x) (hτ_nonneg : ∀ x ∈ Ω, 0 ≤ τ x)
    (hconv_r : l2Inner Ω w_r (fun x ↦ inner ℝ (a x) (euclidGrad w_r x)) = 0)
    (hconv_i : l2Inner Ω w_i (fun x ↦ inner ℝ (a x) (euclidGrad w_i x)) = 0)
    (hκ_r : IntegrableOn (fun x ↦ κ x * ‖euclidGrad w_r x‖ ^ 2) Ω)
    (hκ_i : IntegrableOn (fun x ↦ κ x * ‖euclidGrad w_i x‖ ^ 2) Ω)
    (hr₁ : IntegrableOn
      (fun x ↦ (τ x * inner ℝ (a x) (euclidGrad w_r x)) * resRealLin a ω w_r w_i x) Ω)
    (hr₂ : IntegrableOn (fun x ↦ (τ x * ω * w_i x) * resRealLin a ω w_r w_i x) Ω)
    (hi₁ : IntegrableOn
      (fun x ↦ (τ x * inner ℝ (a x) (euclidGrad w_i x)) * resImagLin a ω w_r w_i x) Ω)
    (hi₂ : IntegrableOn (fun x ↦ (τ x * ω * w_r x) * resImagLin a ω w_r w_i x) Ω) :
    0 ≤ vmsFormMD Ω a ω κ τ w_r w_i w_r w_i :=
  le_trans
    (galerkinFormMD_self_nonneg Ω hΩ a ω κ w_r w_i hκ_nonneg hconv_r hconv_i hκ_r hκ_i)
    (galerkinFormMD_self_le_vmsFormMD_self Ω hΩ a ω κ τ w_r w_i hτ_nonneg hr₁ hr₂ hi₁ hi₂)

/-- Strict positivity of `vmsFormMD Ω a ω κ τ w_r w_i w_r w_i` when `κ ≥ κ₀ > 0`, `τ ≥ 0`,
and `(∇w_r, ∇w_i)` is not a.e. zero on `Ω`. -/
theorem vmsFormMD_self_pos (Ω : Set (EuclideanSpace ℝ (Fin d))) (hΩ : MeasurableSet Ω)
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ω κ₀ : ℝ)
    (κ τ w_r w_i : EuclideanSpace ℝ (Fin d) → ℝ)
    (hκ₀ : 0 < κ₀) (hκ_lb : ∀ x ∈ Ω, κ₀ ≤ κ x) (hτ_nonneg : ∀ x ∈ Ω, 0 ≤ τ x)
    (hconv_r : l2Inner Ω w_r (fun x ↦ inner ℝ (a x) (euclidGrad w_r x)) = 0)
    (hconv_i : l2Inner Ω w_i (fun x ↦ inner ℝ (a x) (euclidGrad w_i x)) = 0)
    (hκ_r : IntegrableOn (fun x ↦ κ x * ‖euclidGrad w_r x‖ ^ 2) Ω)
    (hκ_i : IntegrableOn (fun x ↦ κ x * ‖euclidGrad w_i x‖ ^ 2) Ω)
    (hr₁ : IntegrableOn
      (fun x ↦ (τ x * inner ℝ (a x) (euclidGrad w_r x)) * resRealLin a ω w_r w_i x) Ω)
    (hr₂ : IntegrableOn (fun x ↦ (τ x * ω * w_i x) * resRealLin a ω w_r w_i x) Ω)
    (hi₁ : IntegrableOn
      (fun x ↦ (τ x * inner ℝ (a x) (euclidGrad w_i x)) * resImagLin a ω w_r w_i x) Ω)
    (hi₂ : IntegrableOn (fun x ↦ (τ x * ω * w_r x) * resImagLin a ω w_r w_i x) Ω)
    (hnz : ¬ ((∀ᵐ x ∂(volume.restrict Ω), euclidGrad w_r x = 0) ∧
      (∀ᵐ x ∂(volume.restrict Ω), euclidGrad w_i x = 0))) :
    0 < vmsFormMD Ω a ω κ τ w_r w_i w_r w_i :=
  lt_of_lt_of_le
    (galerkinFormMD_self_pos Ω hΩ a ω κ₀ κ w_r w_i hκ₀ hκ_lb hconv_r hconv_i hκ_r hκ_i hnz)
    (galerkinFormMD_self_le_vmsFormMD_self Ω hΩ a ω κ τ w_r w_i hτ_nonneg hr₁ hr₂ hi₁ hi₂)

/-- Raw SUPG energy identity (`cv-supg`) without cross skew-symmetry. -/
theorem supgFormMD_self_eq_raw (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ω : ℝ)
    (κ τ w_r w_i : EuclideanSpace ℝ (Fin d) → ℝ)
    (hconv_r : l2Inner Ω w_r (fun x ↦ inner ℝ (a x) (euclidGrad w_r x)) = 0)
    (hconv_i : l2Inner Ω w_i (fun x ↦ inner ℝ (a x) (euclidGrad w_i x)) = 0)
    (hκ_r : IntegrableOn (fun x ↦ κ x * ‖euclidGrad w_r x‖ ^ 2) Ω)
    (hκ_i : IntegrableOn (fun x ↦ κ x * ‖euclidGrad w_i x‖ ^ 2) Ω)
    (hsupg_r : IntegrableOn
      (fun x ↦ (τ x * inner ℝ (a x) (euclidGrad w_r x)) * resRealLin a ω w_r w_i x) Ω)
    (hsupg_i : IntegrableOn
      (fun x ↦ (τ x * inner ℝ (a x) (euclidGrad w_i x)) * resImagLin a ω w_r w_i x) Ω) :
    supgFormMD Ω a ω κ τ w_r w_i w_r w_i =
      ∫ x in Ω, (κ x * (‖euclidGrad w_r x‖ ^ 2 + ‖euclidGrad w_i x‖ ^ 2) +
        τ x * ((inner ℝ (a x) (euclidGrad w_r x)) ^ 2 +
          (inner ℝ (a x) (euclidGrad w_i x)) ^ 2) +
        τ x * ω * (w_r x * inner ℝ (a x) (euclidGrad w_i x) -
          w_i x * inner ℝ (a x) (euclidGrad w_r x))) := by
  rw [supgFormMD_def, galerkinFormMD_self_eq Ω a ω κ w_r w_i hconv_r hconv_i hκ_r hκ_i,
    l2Inner_def, l2Inner_def]
  have hκsum := integrableOn_kappa_grad_sq_sum hκ_r hκ_i
  rw [add_assoc, ← integral_fun_add' hsupg_r hsupg_i,
    ← integral_fun_add' hκsum (integrableOn_fun_add' hsupg_r hsupg_i)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [resRealLin_def, resImagLin_def]; ring

/-- Simplified SUPG energy identity (`cv-supg`) under cross convective skew-symmetry
`∫_Ω τ ω (w_r (a·∇w_i) + w_i (a·∇w_r)) = 0`. -/
theorem supgFormMD_self_eq (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ω : ℝ)
    (κ τ w_r w_i : EuclideanSpace ℝ (Fin d) → ℝ)
    (hconv_r : l2Inner Ω w_r (fun x ↦ inner ℝ (a x) (euclidGrad w_r x)) = 0)
    (hconv_i : l2Inner Ω w_i (fun x ↦ inner ℝ (a x) (euclidGrad w_i x)) = 0)
    (hcross : (∫ x in Ω, τ x * ω * (w_r x * inner ℝ (a x) (euclidGrad w_i x) +
      w_i x * inner ℝ (a x) (euclidGrad w_r x))) = 0)
    (hκ_r : IntegrableOn (fun x ↦ κ x * ‖euclidGrad w_r x‖ ^ 2) Ω)
    (hκ_i : IntegrableOn (fun x ↦ κ x * ‖euclidGrad w_i x‖ ^ 2) Ω)
    (hsupg_r : IntegrableOn
      (fun x ↦ (τ x * inner ℝ (a x) (euclidGrad w_r x)) * resRealLin a ω w_r w_i x) Ω)
    (hsupg_i : IntegrableOn
      (fun x ↦ (τ x * inner ℝ (a x) (euclidGrad w_i x)) * resImagLin a ω w_r w_i x) Ω)
    (hcross_int : IntegrableOn
      (fun x ↦ τ x * ω * (w_r x * inner ℝ (a x) (euclidGrad w_i x) +
        w_i x * inner ℝ (a x) (euclidGrad w_r x))) Ω) :
    supgFormMD Ω a ω κ τ w_r w_i w_r w_i =
      ∫ x in Ω, (κ x * (‖euclidGrad w_r x‖ ^ 2 + ‖euclidGrad w_i x‖ ^ 2) +
        τ x * ((inner ℝ (a x) (euclidGrad w_r x)) ^ 2 +
          (inner ℝ (a x) (euclidGrad w_i x)) ^ 2) +
        2 * τ x * ω * w_r x * inner ℝ (a x) (euclidGrad w_i x)) := by
  have hraw := supgFormMD_self_eq_raw Ω a ω κ τ w_r w_i hconv_r hconv_i hκ_r hκ_i hsupg_r hsupg_i
  have hraw_int : IntegrableOn
      (fun x ↦ κ x * (‖euclidGrad w_r x‖ ^ 2 + ‖euclidGrad w_i x‖ ^ 2) +
        τ x * ((inner ℝ (a x) (euclidGrad w_r x)) ^ 2 +
          (inner ℝ (a x) (euclidGrad w_i x)) ^ 2) +
        τ x * ω * (w_r x * inner ℝ (a x) (euclidGrad w_i x) -
          w_i x * inner ℝ (a x) (euclidGrad w_r x))) Ω := by
    have hκsum := integrableOn_kappa_grad_sq_sum hκ_r hκ_i
    have hfun2 :
        (fun x ↦ κ x * (‖euclidGrad w_r x‖ ^ 2 + ‖euclidGrad w_i x‖ ^ 2) +
          τ x * ((inner ℝ (a x) (euclidGrad w_r x)) ^ 2 +
            (inner ℝ (a x) (euclidGrad w_i x)) ^ 2) +
          τ x * ω * (w_r x * inner ℝ (a x) (euclidGrad w_i x) -
            w_i x * inner ℝ (a x) (euclidGrad w_r x))) =
        fun x ↦ κ x * (‖euclidGrad w_r x‖ ^ 2 + ‖euclidGrad w_i x‖ ^ 2) +
          ((τ x * inner ℝ (a x) (euclidGrad w_r x)) * resRealLin a ω w_r w_i x +
            (τ x * inner ℝ (a x) (euclidGrad w_i x)) * resImagLin a ω w_r w_i x) := by
      ext x; rw [resRealLin_def, resImagLin_def]; ring
    rw [hfun2]
    exact integrableOn_fun_add' hκsum (integrableOn_fun_add' hsupg_r hsupg_i)
  rw [hraw, ← add_zero (∫ x in Ω, _), ← hcross, ← integral_fun_add' hraw_int hcross_int]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)

/-- Exact ASU energy identity derived from `asuFormMD` (`asu`), with `-(ω̂_i) * (w_r² + w_i²)`
(see `cv_asu_sign_discrepancy_counterexample` for comparison with the printed `cv-asu`). -/
theorem asuFormMD_self_eq (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (κ τ ωHat_r ωHat_i κ_r κ_i w_r w_i : EuclideanSpace ℝ (Fin d) → ℝ)
    (hconv_r : l2Inner Ω w_r (fun x ↦ inner ℝ (a x) (euclidGrad w_r x)) = 0)
    (hconv_i : l2Inner Ω w_i (fun x ↦ inner ℝ (a x) (euclidGrad w_i x)) = 0)
    (hω_r : IntegrableOn (fun x ↦ ωHat_i x * w_r x ^ 2) Ω)
    (hω_i : IntegrableOn (fun x ↦ ωHat_i x * w_i x ^ 2) Ω)
    (hκ_r : IntegrableOn (fun x ↦ κ x * ‖euclidGrad w_r x‖ ^ 2) Ω)
    (hκ_i : IntegrableOn (fun x ↦ κ x * ‖euclidGrad w_i x‖ ^ 2) Ω)
    (hκr_r : IntegrableOn (fun x ↦ κ_r x * ‖euclidGrad w_r x‖ ^ 2) Ω)
    (hκr_i : IntegrableOn (fun x ↦ κ_r x * ‖euclidGrad w_i x‖ ^ 2) Ω)
    (hτ_r : IntegrableOn (fun x ↦ τ x * (inner ℝ (a x) (euclidGrad w_r x)) ^ 2) Ω)
    (hτ_i : IntegrableOn (fun x ↦ τ x * (inner ℝ (a x) (euclidGrad w_i x)) ^ 2) Ω) :
    asuFormMD Ω a κ τ ωHat_r ωHat_i κ_r κ_i w_r w_i w_r w_i =
      ∫ x in Ω, (-(ωHat_i x) * (w_r x ^ 2 + w_i x ^ 2) +
        (κ x + κ_r x) * (‖euclidGrad w_r x‖ ^ 2 + ‖euclidGrad w_i x‖ ^ 2) +
        τ x * ((inner ℝ (a x) (euclidGrad w_r x)) ^ 2 +
          (inner ℝ (a x) (euclidGrad w_i x)) ^ 2)) := by
  rw [asuFormMD_def, hconv_r, hconv_i]
  have hω_skew : l2Inner Ω w_r (fun x ↦ ωHat_r x * w_i x) =
      l2Inner Ω w_i (fun x ↦ ωHat_r x * w_r x) := by
    rw [l2Inner_def, l2Inner_def]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
  have hκi_skew : l2VecInner Ω (euclidGrad w_r) (fun x ↦ κ_i x • euclidGrad w_i x) =
      l2VecInner Ω (euclidGrad w_i) (fun x ↦ κ_i x • euclidGrad w_r x) := by
    rw [l2VecInner_def, l2VecInner_def]
    simp only [inner_smul_right, real_inner_comm]
  rw [hω_skew, hκi_skew]
  simp only [l2Inner_def, l2VecInner_def, inner_smul_right, real_inner_self_eq_norm_sq]
  have h1 : IntegrableOn (fun x ↦ ωHat_i x * w_r x ^ 2 + ωHat_i x * w_i x ^ 2) Ω :=
    integrableOn_fun_add' hω_r hω_i
  have h2 : IntegrableOn (fun x ↦ κ x * ‖euclidGrad w_r x‖ ^ 2 + κ x * ‖euclidGrad w_i x‖ ^ 2) Ω :=
    integrableOn_fun_add' hκ_r hκ_i
  have h3 : IntegrableOn
      (fun x ↦ κ_r x * ‖euclidGrad w_r x‖ ^ 2 + κ_r x * ‖euclidGrad w_i x‖ ^ 2) Ω :=
    integrableOn_fun_add' hκr_r hκr_i
  have h4 : IntegrableOn (fun x ↦ τ x * (inner ℝ (a x) (euclidGrad w_r x)) ^ 2 +
      τ x * (inner ℝ (a x) (euclidGrad w_i x)) ^ 2) Ω :=
    integrableOn_fun_add' hτ_r hτ_i
  have hsq_r : (∫ x in Ω, w_r x * (ωHat_i x * w_r x)) = ∫ x in Ω, ωHat_i x * w_r x ^ 2 :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
  have hsq_i : (∫ x in Ω, w_i x * (ωHat_i x * w_i x)) = ∫ x in Ω, ωHat_i x * w_i x ^ 2 :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
  have hτ_eq_r : (∫ x in Ω, (τ x * inner ℝ (a x) (euclidGrad w_r x)) *
      inner ℝ (a x) (euclidGrad w_r x)) =
      ∫ x in Ω, τ x * (inner ℝ (a x) (euclidGrad w_r x)) ^ 2 :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
  have hτ_eq_i : (∫ x in Ω, (τ x * inner ℝ (a x) (euclidGrad w_i x)) *
      inner ℝ (a x) (euclidGrad w_i x)) =
      ∫ x in Ω, τ x * (inner ℝ (a x) (euclidGrad w_i x)) ^ 2 :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
  rw [hsq_r, hsq_i, hτ_eq_r, hτ_eq_i]
  have hsum_all := integral_fun_add'
    (integrableOn_fun_add' (integrableOn_fun_neg' h1) (integrableOn_fun_add' h2 h3)) h4
  rw [integral_fun_add' (integrableOn_fun_neg' h1) (integrableOn_fun_add' h2 h3),
    integral_fun_neg', integral_fun_add' hω_r hω_i, integral_fun_add' h2 h3,
    integral_fun_add' hκ_r hκ_i, integral_fun_add' hκr_r hκr_i,
    integral_fun_add' hτ_r hτ_i] at hsum_all
  have hcong : (∫ x in Ω, (-(ωHat_i x * w_r x ^ 2 + ωHat_i x * w_i x ^ 2) +
      ((κ x * ‖euclidGrad w_r x‖ ^ 2 + κ x * ‖euclidGrad w_i x‖ ^ 2) +
        (κ_r x * ‖euclidGrad w_r x‖ ^ 2 + κ_r x * ‖euclidGrad w_i x‖ ^ 2))) +
      (τ x * (inner ℝ (a x) (euclidGrad w_r x)) ^ 2 +
        τ x * (inner ℝ (a x) (euclidGrad w_i x)) ^ 2)) =
      ∫ x in Ω, (-(ωHat_i x) * (w_r x ^ 2 + w_i x ^ 2) +
        (κ x + κ_r x) * (‖euclidGrad w_r x‖ ^ 2 + ‖euclidGrad w_i x‖ ^ 2) +
        τ x * ((inner ℝ (a x) (euclidGrad w_r x)) ^ 2 +
          (inner ℝ (a x) (euclidGrad w_i x)) ^ 2)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
  linarith

end EnergyIdentities

end TangentAndStability

/-- The open unit interval `(0, 1)` embedded in `EuclideanSpace ℝ (Fin 1)`. -/
def unitIntervalE1 : Set (EuclideanSpace ℝ (Fin 1)) := {x | x.ofLp 0 ∈ Set.Ioo 0 1}

/-- Definitional unfolding of `unitIntervalE1`. -/
theorem unitIntervalE1_def :
    unitIntervalE1 = {x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 ∈ Set.Ioo 0 1} := by rfl

end Papers.arxiv_2305_12038

end
