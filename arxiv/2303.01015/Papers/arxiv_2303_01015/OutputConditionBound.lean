/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Pradovera, "Toward a certified
   greedy Loewner framework with minimal sampling", arXiv:2303.01015v3,
   https://arxiv.org/abs/2303.01015v3, DOI: https://doi.org/10.1007/s10444-023-10091-7. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_01015.ResidualEquivalence

import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Polynomial/Barycentric Equivalence, SISO Loewner, and Uniform Output Conditioning

This module formalizes rational-format equivalence, SISO Loewner interpolation, descriptor pencil
characteristic polynomials, and the unconditional uniform bound on `outputConditionFactor`
(`arXiv:2303.01015v3`, Section 2 and Subsection 3.1). The meromorphic pole-order and asymptotic
$\delta$ regime theory lives in `MeromorphicRegimes`.

## Main declarations

All local declarations live in `namespace Papers.arxiv_2303_01015`:

* `monomialToBarycentricWeights`, `monomialToBarycentricMatrixNum`,
  `barycentricMatrixNum_monomialToBarycentric_eq_basisRationalEval`,
  `barycentricGeneralEval_monomialToBarycentric_eq_basisRationalEval`,
  `exists_barycentric_of_polyBasisRationalEval`,
  `exists_monomial_basisRationalEval_of_barycentricGeneralEval`,
  `barycentricInterpEval_eq_of_mimoLoewnerObjective_eq_zero`,
  `barycentricOutputSurrogate_left_of_mimoLoewnerObjective_eq_zero`,
  `exists_unit_siso_barycentricOutputSurrogate_interp`: equivalence between degree-bounded
  polynomial-basis rational functions and general barycentric form, plus SISO Loewner exact left
  interpolation.
* `pencilCharPoly`, `eval_pencilCharPoly`, `isRoot_pencilCharPoly_iff`,
  `degree_pencilCharPoly_le`, `natDegree_pencilCharPoly_le`,
  `pencilCharPoly_ne_zero_of_exists_isUnit`, `pencilCharPoly_ne_zero`, `continuousOn_pencil_inv`,
  `exists_uniform_bound_outputConditionFactor_barycentricStateDefect`,
  `exists_uniform_bound_outputConditionFactor_and_adjustedRelError`: descriptor pencil
  characteristic polynomial, resolvent continuity on regular sets, and unconditional uniform
  bounds on `outputConditionFactor` and `adjustedRelError` (without invertibility assumptions on
  `E` or general-position assumptions on `B, C`).

## Source correspondence

Corresponds to `arXiv:2303.01015v3` (`paper.tex`),
Section 2
and Subsection 3.1, under standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_01015

open Filter Matrix Polynomial Set Topology

/-! ### 1. Monomial Basis vs. General Barycentric Format and SISO Left-Point Interpolation -/

section MonomialBarycentricEquiv

private lemma eval_barycentricDenPoly_support_local {r : ℕ} (ζ q : Fin (r + 1) → ℂ)
    (j : Fin (r + 1)) :
    (Complex.barycentricDenPoly ζ q).eval (ζ j) =
      q j * ∏ k ∈ Finset.univ.erase j, (ζ j - ζ k) := by
  rw [Complex.barycentricDenPoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [map_mul, map_prod, map_sub, Polynomial.coe_evalRingHom, Polynomial.eval_C,
    Polynomial.eval_X]
  refine Finset.sum_eq_single j (fun i _ hij ↦ ?_) (fun hj ↦ (hj (Finset.mem_univ j)).elim)
  rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩) (sub_self _),
    mul_zero]

private lemma eq_of_natDegree_le_of_eval_eq_local {r : ℕ} {ζ : Fin (r + 1) → ℂ}
    (hζ : Function.Injective ζ) {f g : ℂ[X]} (hf : f.natDegree ≤ r) (hg : g.natDegree ≤ r)
    (heval : ∀ j, f.eval (ζ j) = g.eval (ζ j)) : f = g := by
  by_contra hne
  have hsub_ne : f - g ≠ 0 := sub_ne_zero.mpr hne
  have hdeg : (f - g).natDegree ≤ r := (Polynomial.natDegree_sub_le f g).trans (max_le hf hg)
  let s : Finset ℂ := Finset.univ.image ζ
  have hs_sub : ∀ z ∈ s, z ∈ (f - g).roots := fun z hzs ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hzs
    rw [Polynomial.mem_roots hsub_ne, Polynomial.IsRoot, Polynomial.eval_sub, heval j, sub_self]
  have hcard_le : s.card ≤ (f - g).natDegree :=
    (Finset.card_le_card fun z hzs ↦ Multiset.mem_toFinset.mpr (hs_sub z hzs)).trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
  have hcard_eq : s.card = r + 1 := by rw [Finset.card_image_of_injective _ hζ, Finset.card_fin]
  omega

private lemma natDegree_sum_monomial_le {d : ℕ} (c : Fin (d + 1) → ℂ) :
    (∑ i : Fin (d + 1), Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).natDegree ≤ d := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦ Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_pow]; omega

variable {p m : Type*}

/-- Barycentric weights `q j = (∑ i, q_coeff i * ζ j ^ i) / ∏ k ≠ j, (ζ j - ζ k)` converting a
monomial-basis scalar denominator of degree at most `N` to barycentric format on support points
`ζ : Fin (max M N + 1) → ℂ`. -/
noncomputable def monomialToBarycentricWeights {M N : ℕ} (q_coeff : Fin (N + 1) → ℂ)
    (ζ : Fin (max M N + 1) → ℂ) (j : Fin (max M N + 1)) : ℂ :=
  (∑ i : Fin (N + 1), q_coeff i * ζ j ^ (i : ℕ)) / ∏ k ∈ Finset.univ.erase j, (ζ j - ζ k)

/-- Definitional formula for `monomialToBarycentricWeights`. -/
theorem monomialToBarycentricWeights_def {M N : ℕ} (q_coeff : Fin (N + 1) → ℂ)
    (ζ : Fin (max M N + 1) → ℂ) (j : Fin (max M N + 1)) :
    monomialToBarycentricWeights q_coeff ζ j =
      (∑ i : Fin (N + 1), q_coeff i * ζ j ^ (i : ℕ)) /
        ∏ k ∈ Finset.univ.erase j, (ζ j - ζ k) := by rfl

/-- Barycentric numerator matrices `P j = (∏ k ≠ j, (ζ j - ζ k))⁻¹ • ∑ i, ζ j ^ i • P_coeff i`
converting a monomial-basis matrix numerator of degree at most `M` to barycentric format on
support points `ζ : Fin (max M N + 1) → ℂ`. -/
noncomputable def monomialToBarycentricMatrixNum {M N : ℕ}
    (P_coeff : Fin (M + 1) → Matrix p m ℂ) (ζ : Fin (max M N + 1) → ℂ)
    (j : Fin (max M N + 1)) : Matrix p m ℂ :=
  (∏ k ∈ Finset.univ.erase j, (ζ j - ζ k))⁻¹ • ∑ i : Fin (M + 1), ζ j ^ (i : ℕ) • P_coeff i

/-- Definitional formula for `monomialToBarycentricMatrixNum`. -/
theorem monomialToBarycentricMatrixNum_def {M N : ℕ}
    (P_coeff : Fin (M + 1) → Matrix p m ℂ) (ζ : Fin (max M N + 1) → ℂ)
    (j : Fin (max M N + 1)) :
    monomialToBarycentricMatrixNum P_coeff ζ j =
      (∏ k ∈ Finset.univ.erase j, (ζ j - ζ k))⁻¹ •
        ∑ i : Fin (M + 1), ζ j ^ (i : ℕ) • P_coeff i := by rfl

@[simp, grind =]
theorem monomialToBarycentricMatrixNum_apply {M N : ℕ}
    (P_coeff : Fin (M + 1) → Matrix p m ℂ) (ζ : Fin (max M N + 1) → ℂ)
    (j : Fin (max M N + 1)) (a : p) (b : m) :
    monomialToBarycentricMatrixNum P_coeff ζ j a b =
      (∏ k ∈ Finset.univ.erase j, (ζ j - ζ k))⁻¹ *
        ∑ i : Fin (M + 1), ζ j ^ (i : ℕ) * P_coeff i a b := by
  simp [monomialToBarycentricMatrixNum_def, Matrix.sum_apply]

private lemma eval_sum_C_mul_X_pow {d : ℕ} (c : Fin (d + 1) → ℂ) (z : ℂ) :
    (∑ i : Fin (d + 1), Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).eval z =
      ∑ i : Fin (d + 1), c i * z ^ (i : ℕ) := by
  rw [← Polynomial.coe_evalRingHom, map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp

private lemma barycentricDenPoly_monomialToBarycentricWeights {M N : ℕ}
    (q_coeff : Fin (N + 1) → ℂ) {ζ : Fin (max M N + 1) → ℂ} (hζ : Function.Injective ζ) :
    Complex.barycentricDenPoly ζ (monomialToBarycentricWeights (M := M) q_coeff ζ) =
      ∑ i : Fin (N + 1), Polynomial.C (q_coeff i) * Polynomial.X ^ (i : ℕ) := by
  refine eq_of_natDegree_le_of_eval_eq_local hζ (Complex.natDegree_barycentricDenPoly_le _ _)
    ((natDegree_sum_monomial_le q_coeff).trans (Nat.le_max_right M N)) fun j ↦ ?_
  have hnodal : ∏ k ∈ Finset.univ.erase j, (ζ j - ζ k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk ↦ sub_ne_zero.mpr (hζ.ne (Finset.ne_of_mem_erase hk)).symm
  rw [eval_barycentricDenPoly_support_local, monomialToBarycentricWeights_def,
    div_mul_cancel₀ _ hnodal, eval_sum_C_mul_X_pow]

private lemma barycentricDenPoly_monomialToBarycentricMatrixNum {M N : ℕ}
    (P_coeff : Fin (M + 1) → Matrix p m ℂ) {ζ : Fin (max M N + 1) → ℂ}
    (hζ : Function.Injective ζ) (a : p) (b : m) :
    Complex.barycentricDenPoly ζ
        (fun j ↦ monomialToBarycentricMatrixNum (N := N) P_coeff ζ j a b) =
      ∑ i : Fin (M + 1), Polynomial.C (P_coeff i a b) * Polynomial.X ^ (i : ℕ) := by
  refine eq_of_natDegree_le_of_eval_eq_local hζ (Complex.natDegree_barycentricDenPoly_le _ _)
    ((natDegree_sum_monomial_le (fun i ↦ P_coeff i a b)).trans (Nat.le_max_left M N)) fun j ↦ ?_
  have hnodal : ∏ k ∈ Finset.univ.erase j, (ζ j - ζ k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk ↦ sub_ne_zero.mpr (hζ.ne (Finset.ne_of_mem_erase hk)).symm
  rw [eval_barycentricDenPoly_support_local, monomialToBarycentricMatrixNum_apply,
    mul_right_comm, inv_mul_cancel₀ hnodal, one_mul, eval_sum_C_mul_X_pow]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Conversion from monomial `basisRationalEval` to the barycentric quotient
`(Complex.barycentricDen ζ q z)⁻¹ • barycentricMatrixNum ζ P z` on arbitrary injective support
nodes `ζ : Fin (max M N + 1) → ℂ`: off `Set.range ζ`, vanishing of `Complex.barycentricDen`
matches vanishing of the monomial denominator and both rational expressions agree wherever
`Complex.barycentricDen ζ q z ≠ 0`. -/
theorem barycentricMatrixNum_monomialToBarycentric_eq_basisRationalEval {M N : ℕ}
    (P_coeff : Fin (M + 1) → Matrix p m ℂ) (q_coeff : Fin (N + 1) → ℂ)
    {ζ : Fin (max M N + 1) → ℂ} (hζ : Function.Injective ζ) {z : ℂ} (hz : z ∉ Set.range ζ) :
    (Complex.barycentricDen ζ (monomialToBarycentricWeights (M := M) q_coeff ζ) z = 0 ↔
        ∑ i : Fin (N + 1), q_coeff i * z ^ (i : ℕ) = 0) ∧
      (Complex.barycentricDen ζ (monomialToBarycentricWeights (M := M) q_coeff ζ) z ≠ 0 →
        (Complex.barycentricDen ζ (monomialToBarycentricWeights (M := M) q_coeff ζ) z)⁻¹ •
            barycentricMatrixNum ζ (monomialToBarycentricMatrixNum (N := N) P_coeff ζ) z =
          basisRationalEval P_coeff q_coeff (fun i w ↦ w ^ (i : ℕ))
            (fun i w ↦ w ^ (i : ℕ)) z) := by
  let q := monomialToBarycentricWeights (M := M) q_coeff ζ
  let P := monomialToBarycentricMatrixNum (N := N) P_coeff ζ
  have hnodal : ∏ j : Fin (max M N + 1), (z - ζ j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr fun h ↦ hz ⟨j, h.symm⟩
  have hden_eval : ∑ i : Fin (N + 1), q_coeff i * z ^ (i : ℕ) =
      (∏ j, (z - ζ j)) * Complex.barycentricDen ζ q z := by
    have hpoly := congrArg (Polynomial.eval z)
      (barycentricDenPoly_monomialToBarycentricWeights (M := M) q_coeff hζ)
    rw [Complex.eval_barycentricDenPoly_eq ζ q hz, eval_sum_C_mul_X_pow] at hpoly; exact hpoly.symm
  refine ⟨by rw [hden_eval, mul_eq_zero_iff_left hnodal], fun hden_ne ↦ ?_⟩
  ext a b
  have hnum_eval : ∑ i : Fin (M + 1), z ^ (i : ℕ) * P_coeff i a b =
      (∏ j, (z - ζ j)) * barycentricMatrixNum ζ P z a b := by
    have hpoly := congrArg (Polynomial.eval z)
      (barycentricDenPoly_monomialToBarycentricMatrixNum (N := N) P_coeff hζ a b)
    rw [Complex.eval_barycentricDenPoly_eq ζ (fun j ↦ P j a b) hz, eval_sum_C_mul_X_pow] at hpoly
    rw [show Complex.barycentricDen ζ (fun j ↦ P j a b) z = barycentricMatrixNum ζ P z a b by
      rw [Complex.barycentricDen_def, barycentricMatrixNum_apply]
      exact Finset.sum_congr rfl fun j _ ↦ div_eq_inv_mul _ _] at hpoly
    exact (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _).trans hpoly.symm
  rw [Matrix.smul_apply, smul_eq_mul, basisRationalEval_apply]
  change (Complex.barycentricDen ζ q z)⁻¹ * barycentricMatrixNum ζ P z a b =
    (∑ i : Fin (N + 1), q_coeff i * z ^ (i : ℕ))⁻¹ * ∑ i : Fin (M + 1), z ^ (i : ℕ) * P_coeff i a b
  rw [hden_eval, hnum_eval]; field_simp [hnodal, hden_ne]

/-- Global conversion from monomial `basisRationalEval` to `barycentricGeneralEval` (including
removable-discontinuity support evaluation): when the monomial denominator does not vanish at any
support node `ζ j`, all weights `monomialToBarycentricWeights` are nonzero and
`barycentricGeneralEval` equals `basisRationalEval` at every `z : ℂ` where the denominator does
not vanish. -/
theorem barycentricGeneralEval_monomialToBarycentric_eq_basisRationalEval {M N : ℕ}
    (P_coeff : Fin (M + 1) → Matrix p m ℂ) (q_coeff : Fin (N + 1) → ℂ)
    {ζ : Fin (max M N + 1) → ℂ} (hζ : Function.Injective ζ)
    (hq_supp : ∀ j, ∑ i : Fin (N + 1), q_coeff i * ζ j ^ (i : ℕ) ≠ 0) :
    (∀ j, monomialToBarycentricWeights (M := M) q_coeff ζ j ≠ 0) ∧
      ∀ z : ℂ, ∑ i : Fin (N + 1), q_coeff i * z ^ (i : ℕ) ≠ 0 →
        barycentricGeneralEval ζ (monomialToBarycentricMatrixNum (N := N) P_coeff ζ)
            (monomialToBarycentricWeights (M := M) q_coeff ζ) z =
          basisRationalEval P_coeff q_coeff (fun i w ↦ w ^ (i : ℕ))
            (fun i w ↦ w ^ (i : ℕ)) z := by
  have hnodal : ∀ j, ∏ k ∈ Finset.univ.erase j, (ζ j - ζ k) ≠ 0 := fun j ↦
    Finset.prod_ne_zero_iff.mpr fun k hk ↦ sub_ne_zero.mpr (hζ.ne (Finset.ne_of_mem_erase hk)).symm
  have hq_ne : ∀ j, monomialToBarycentricWeights (M := M) q_coeff ζ j ≠ 0 := fun j ↦
    div_ne_zero (hq_supp j) (hnodal j)
  refine ⟨hq_ne, fun z hz_den ↦ ?_⟩
  by_cases hmem : z ∈ Set.range ζ
  · obtain ⟨j, rfl⟩ := hmem
    rw [barycentricGeneralEval_support hζ (hq_ne j)]; ext a b
    rw [Matrix.smul_apply, smul_eq_mul, monomialToBarycentricWeights_def,
      monomialToBarycentricMatrixNum_apply, basisRationalEval_apply]
    have h1 := hq_supp j; have h2 := hnodal j; field_simp [h1, h2]
  · obtain ⟨hiff, hquot⟩ :=
      barycentricMatrixNum_monomialToBarycentric_eq_basisRationalEval P_coeff q_coeff hζ hmem
    rw [barycentricGeneralEval_of_notMem_range hq_ne hmem, hquot (fun h0 ↦ hz_den (hiff.mp h0))]

/-- Global conversion from general degree-bounded polynomial-basis `basisRationalEval` (such as
monomial or Legendre expansions) to `barycentricGeneralEval` on arbitrary injective support
nodes `ζ : Fin (max M N + 1) → ℂ`: when the denominator does not vanish at any support node
`ζ j`, there exist `P` and nonzero barycentric weights `q` such that `barycentricGeneralEval`
agrees with `basisRationalEval` at every `z : ℂ` where the denominator is nonzero. -/
theorem exists_barycentric_of_polyBasisRationalEval {M N : ℕ}
    (φ_num : Fin (M + 1) → ℂ[X]) (φ_den : Fin (N + 1) → ℂ[X])
    (hφ_num : ∀ i, (φ_num i).natDegree ≤ M) (hφ_den : ∀ i, (φ_den i).natDegree ≤ N)
    (P_coeff : Fin (M + 1) → Matrix p m ℂ) (q_coeff : Fin (N + 1) → ℂ)
    {ζ : Fin (max M N + 1) → ℂ} (hζ : Function.Injective ζ)
    (hq_supp : ∀ j, ∑ i : Fin (N + 1), q_coeff i * (φ_den i).eval (ζ j) ≠ 0) :
    ∃ (P : Fin (max M N + 1) → Matrix p m ℂ) (q : Fin (max M N + 1) → ℂ),
      (∀ j, q j ≠ 0) ∧
      ∀ z : ℂ, ∑ i : Fin (N + 1), q_coeff i * (φ_den i).eval z ≠ 0 →
        barycentricGeneralEval ζ P q z =
          basisRationalEval P_coeff q_coeff (fun i w ↦ (φ_num i).eval w)
            (fun i w ↦ (φ_den i).eval w) z := by
  let P_mono : Fin (M + 1) → Matrix p m ℂ := fun k ↦
    ∑ i : Fin (M + 1), (φ_num i).coeff (k : ℕ) • P_coeff i
  let q_mono : Fin (N + 1) → ℂ := fun k ↦
    ∑ i : Fin (N + 1), q_coeff i * (φ_den i).coeff (k : ℕ)
  have hnum_eq : ∀ z : ℂ,
      ∑ k : Fin (M + 1), z ^ (k : ℕ) • P_mono k =
        ∑ i : Fin (M + 1), (φ_num i).eval z • P_coeff i := fun z ↦ by
    calc ∑ k : Fin (M + 1), z ^ (k : ℕ) • ∑ i : Fin (M + 1), (φ_num i).coeff (k : ℕ) • P_coeff i
        = ∑ k : Fin (M + 1), ∑ i : Fin (M + 1),
            ((φ_num i).coeff (k : ℕ) * z ^ (k : ℕ)) • P_coeff i := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [smul_smul, mul_comm]
      _ = ∑ i : Fin (M + 1),
            (∑ k : Fin (M + 1), (φ_num i).coeff (k : ℕ) * z ^ (k : ℕ)) • P_coeff i := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_smul.symm
      _ = ∑ i : Fin (M + 1), (φ_num i).eval z • P_coeff i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hφ_num i)),
              ← Fin.sum_univ_eq_sum_range]
  have hden_eq : ∀ z : ℂ,
      ∑ k : Fin (N + 1), q_mono k * z ^ (k : ℕ) =
        ∑ i : Fin (N + 1), q_coeff i * (φ_den i).eval z := fun z ↦ by
    calc ∑ k : Fin (N + 1), (∑ i : Fin (N + 1), q_coeff i * (φ_den i).coeff (k : ℕ)) * z ^ (k : ℕ)
        = ∑ k : Fin (N + 1), ∑ i : Fin (N + 1),
            q_coeff i * ((φ_den i).coeff (k : ℕ) * z ^ (k : ℕ)) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _
      _ = ∑ i : Fin (N + 1),
            q_coeff i * ∑ k : Fin (N + 1), (φ_den i).coeff (k : ℕ) * z ^ (k : ℕ) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ i : Fin (N + 1), q_coeff i * (φ_den i).eval z := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hφ_den i)),
              ← Fin.sum_univ_eq_sum_range]
  have hq_mono_supp : ∀ j, ∑ k : Fin (N + 1), q_mono k * ζ j ^ (k : ℕ) ≠ 0 := fun j ↦ by
    rw [hden_eq (ζ j)]; exact hq_supp j
  obtain ⟨hq_ne, heval⟩ :=
    barycentricGeneralEval_monomialToBarycentric_eq_basisRationalEval P_mono q_mono hζ hq_mono_supp
  refine ⟨monomialToBarycentricMatrixNum (N := N) P_mono ζ,
    monomialToBarycentricWeights (M := M) q_mono ζ, hq_ne, fun z hz ↦ ?_⟩
  rw [heval z (by rwa [hden_eq z]), basisRationalEval_def, basisRationalEval_def,
    hnum_eq z, hden_eq z]

/-- Converse equivalence from general barycentric format `barycentricGeneralEval` to
monomial-expanded `basisRationalEval`: for injective support nodes `ζ` and nonzero weights `q`,
clearing nodal denominators produces monomial coefficients `P_coeff, q_coeff` of degree at most
`r` that agree with `barycentricGeneralEval ζ P q` wherever the denominator is nonzero. -/
theorem exists_monomial_basisRationalEval_of_barycentricGeneralEval {r : ℕ}
    {ζ : Fin (r + 1) → ℂ} (P : Fin (r + 1) → Matrix p m ℂ) {q : Fin (r + 1) → ℂ}
    (hζ : Function.Injective ζ) (hq : ∀ j, q j ≠ 0) :
    ∃ (P_coeff : Fin (r + 1) → Matrix p m ℂ) (q_coeff : Fin (r + 1) → ℂ),
      (∀ j, ∑ i : Fin (r + 1), q_coeff i * ζ j ^ (i : ℕ) ≠ 0) ∧
      ∀ z : ℂ, ∑ i : Fin (r + 1), q_coeff i * z ^ (i : ℕ) ≠ 0 →
        barycentricGeneralEval ζ P q z =
          basisRationalEval P_coeff q_coeff (fun i w ↦ w ^ (i : ℕ))
            (fun i w ↦ w ^ (i : ℕ)) z := by
  let Q_poly : ℂ[X] := Complex.barycentricDenPoly ζ q
  let N_poly : p → m → ℂ[X] := fun a b ↦ Complex.barycentricNumPoly ζ (fun j ↦ P j a b / q j) q
  let P_coeff : Fin (r + 1) → Matrix p m ℂ := fun i ↦ Matrix.of fun a b ↦ (N_poly a b).coeff i
  let q_coeff : Fin (r + 1) → ℂ := fun i ↦ Q_poly.coeff i
  have heval_poly : ∀ (f : ℂ[X]), f.natDegree ≤ r → ∀ z : ℂ,
      f.eval z = ∑ i : Fin (r + 1), f.coeff (i : ℕ) * z ^ (i : ℕ) := fun f hf z ↦ by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hf), ← Fin.sum_univ_eq_sum_range]
  have hQ_eval : ∀ z : ℂ, Q_poly.eval z = ∑ i : Fin (r + 1), q_coeff i * z ^ (i : ℕ) :=
    heval_poly Q_poly (Complex.natDegree_barycentricDenPoly_le ζ q)
  have hN_eval : ∀ a b (z : ℂ),
      (N_poly a b).eval z = ∑ i : Fin (r + 1), z ^ (i : ℕ) * P_coeff i a b := fun a b z ↦
    (heval_poly (N_poly a b) (Complex.natDegree_barycentricNumPoly_le _ _ _) z).trans
      (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)
  have hQ_supp : ∀ j, ∑ i : Fin (r + 1), q_coeff i * ζ j ^ (i : ℕ) ≠ 0 := fun j ↦ by
    rw [← hQ_eval (ζ j)]
    change (Complex.barycentricDenPoly ζ q).eval (ζ j) ≠ 0
    rw [eval_barycentricDenPoly_support_local]
    exact mul_ne_zero (hq j) (Finset.prod_ne_zero_iff.mpr fun k hk ↦
      sub_ne_zero.mpr (hζ.ne (Finset.ne_of_mem_erase hk)).symm)
  refine ⟨P_coeff, q_coeff, hQ_supp, fun z hz ↦ ?_⟩
  have hden_ne : (Complex.barycentricDenPoly ζ q).eval z ≠ 0 := by rwa [hQ_eval]
  ext a b; rw [barycentricGeneralEval_apply,
    Complex.barycentricEval_eq_poly_div_of_denPoly_ne_zero hζ hden_ne, basisRationalEval_apply,
    ← hQ_eval z, ← hN_eval a b z, div_eq_inv_mul]

end MonomialBarycentricEquiv

section SISOLoewnerInterp

open scoped Matrix.Norms.Frobenius

/-- SISO Loewner exact left-point interpolation for `barycentricInterpEval`: if the linearized
SISO Loewner objective vanishes at `q`, `z_left l ∉ Set.range z_right`, and
`Complex.barycentricDen z_right q (z_left l) ≠ 0`, then `barycentricInterpEval` interpolates
`H_left l` exactly at `z_left l`. -/
theorem barycentricInterpEval_eq_of_mimoLoewnerObjective_eq_zero {r s : ℕ}
    {z_right : Fin (r + 1) → ℂ} {H_right : Fin (r + 1) → Matrix (Fin 1) (Fin 1) ℂ}
    {z_left : Fin s → ℂ} {H_left : Fin s → Matrix (Fin 1) (Fin 1) ℂ} {q : Fin (r + 1) → ℂ}
    (hobj : mimoLoewnerObjective z_right H_right z_left H_left q = 0) {l : Fin s}
    (hl : z_left l ∉ Set.range z_right) (hden : Complex.barycentricDen z_right q (z_left l) ≠ 0) :
    barycentricInterpEval z_right H_right q (z_left l) = H_left l := by
  have hker := (mimoLoewnerObjective_fin_one_eq_zero_iff z_right H_right z_left H_left q).mp hobj
  ext a b; fin_cases a; fin_cases b; rw [barycentricInterpEval_apply]
  exact Complex.barycentricEval_eq_of_loewnerMatrix_mulVec_zero hker hl hden

/-- SISO Loewner exact left-point interpolation for `barycentricOutputSurrogate` on any SISO
descriptor system (`p = m = Fin 1`). -/
theorem barycentricOutputSurrogate_left_of_mimoLoewnerObjective_eq_zero {n : Type*} [Fintype n]
    [DecidableEq n] {r s : ℕ} (E A : Matrix n n ℂ) (B : Matrix n (Fin 1) ℂ)
    (C : Matrix (Fin 1) n ℂ) {z_right : Fin (r + 1) → ℂ} {z_left : Fin s → ℂ}
    {q : Fin (r + 1) → ℂ}
    (hobj : mimoLoewnerObjective z_right (fun j ↦ pencilTransfer E A B C (z_right j))
      z_left (fun l ↦ pencilTransfer E A B C (z_left l)) q = 0)
    {l : Fin s} (hl : z_left l ∉ Set.range z_right)
    (hden : Complex.barycentricDen z_right q (z_left l) ≠ 0) :
    barycentricOutputSurrogate E A B C z_right q (z_left l) =
      pencilTransfer E A B C (z_left l) := by
  rw [barycentricOutputSurrogate_def]
  exact barycentricInterpEval_eq_of_mimoLoewnerObjective_eq_zero hobj hl hden

/-- SISO Loewner surrogate construction with `S - 1 = r` left sample frequencies and `S = r + 1`
right sample frequencies: there exists a unit-norm weight vector `q` with zero Loewner objective
such that `barycentricOutputSurrogate` interpolates `Matrix.pencilTransfer` at every right node
with `q j ≠ 0` (when `z_right` is injective) and at every non-support left node with nonzero
barycentric denominator. -/
theorem exists_unit_siso_barycentricOutputSurrogate_interp {n : Type*} [Fintype n]
    [DecidableEq n] {r : ℕ} (E A : Matrix n n ℂ) (B : Matrix n (Fin 1) ℂ)
    (C : Matrix (Fin 1) n ℂ) (z_right : Fin (r + 1) → ℂ) (z_left : Fin r → ℂ) :
    ∃ q : Fin (r + 1) → ℂ, (∑ j, ‖q j‖ ^ 2 = 1) ∧
      mimoLoewnerObjective z_right (fun j ↦ pencilTransfer E A B C (z_right j))
        z_left (fun l ↦ pencilTransfer E A B C (z_left l)) q = 0 ∧
      (Function.Injective z_right → ∀ j, q j ≠ 0 →
        barycentricOutputSurrogate E A B C z_right q (z_right j) =
          pencilTransfer E A B C (z_right j)) ∧
      (∀ l, z_left l ∉ Set.range z_right →
        Complex.barycentricDen z_right q (z_left l) ≠ 0 →
        barycentricOutputSurrogate E A B C z_right q (z_left l) =
          pencilTransfer E A B C (z_left l)) := by
  obtain ⟨q, hunit, hobj⟩ := exists_unit_mimoLoewnerObjective_eq_zero_fin_one z_right
    (fun j ↦ pencilTransfer E A B C (z_right j)) z_left (fun l ↦ pencilTransfer E A B C (z_left l))
  exact ⟨q, hunit, hobj, fun hz_inj _ hqj ↦ barycentricOutputSurrogate_support hz_inj hqj,
    fun _ hl hden ↦
      barycentricOutputSurrogate_left_of_mimoLoewnerObjective_eq_zero E A B C hobj hl hden⟩

end SISOLoewnerInterp

/-! ### 2. Pencil Characteristic Polynomial and Unconditional Uniform Bound on `Δ(z)` -/

section PencilCharPoly

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Characteristic polynomial `det (X • E - A)` of a complex descriptor matrix pencil `(E, A)`. -/
noncomputable def pencilCharPoly (E A : Matrix n n ℂ) : ℂ[X] :=
  (Matrix.of fun i j ↦ Polynomial.C (E i j) * Polynomial.X - Polynomial.C (A i j)).det

/-- Definitional formula for `pencilCharPoly`. -/
theorem pencilCharPoly_def (E A : Matrix n n ℂ) :
    pencilCharPoly E A =
      (Matrix.of fun i j ↦ Polynomial.C (E i j) * Polynomial.X - Polynomial.C (A i j)).det := by rfl

private lemma map_evalRingHom_pencilPoly (E A : Matrix n n ℂ) (z : ℂ) :
    (Polynomial.evalRingHom z).mapMatrix
        (Matrix.of fun i j ↦ Polynomial.C (E i j) * Polynomial.X - Polynomial.C (A i j)) =
      z • E - A := by
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_sub, map_mul,
    Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_C,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]

/-- Evaluating `pencilCharPoly E A` at `z` yields `(z • E - A).det`. -/
@[simp, grind =]
theorem eval_pencilCharPoly (E A : Matrix n n ℂ) (z : ℂ) :
    (pencilCharPoly E A).eval z = (z • E - A).det := by
  rw [pencilCharPoly_def, ← Polynomial.coe_evalRingHom,
    RingHom.map_det (Polynomial.evalRingHom z), map_evalRingHom_pencilPoly]

/-- `z` is a root of `pencilCharPoly E A` if and only if `(z • E - A).det = 0`. -/
@[grind =]
theorem isRoot_pencilCharPoly_iff (E A : Matrix n n ℂ) (z : ℂ) :
    (pencilCharPoly E A).IsRoot z ↔ (z • E - A).det = 0 := by
  rw [Polynomial.IsRoot, eval_pencilCharPoly]

/-- The polynomial degree of `pencilCharPoly E A` is at most `Fintype.card n`. -/
theorem degree_pencilCharPoly_le (E A : Matrix n n ℂ) :
    (pencilCharPoly E A).degree ≤ Fintype.card n := by
  let M : Matrix n n ℂ[X] :=
    Matrix.of fun i j ↦ Polynomial.C (E i j) * Polynomial.X - Polynomial.C (A i j)
  have hentry : ∀ i j : n, (M i j).degree ≤ 1 := fun i j ↦ (Polynomial.degree_sub_le _ _).trans
    (max_le ((Polynomial.degree_mul_le (Polynomial.C (E i j)) Polynomial.X).trans (by
      simpa using add_le_add (Polynomial.degree_C_le (a := E i j))
        (Polynomial.degree_X_le (R := ℂ))))
      ((Polynomial.degree_C_le (a := A i j)).trans (by norm_num)))
  rw [pencilCharPoly_def,
    show (Matrix.of fun i j ↦
      Polynomial.C (E i j) * Polynomial.X - Polynomial.C (A i j)) = M from rfl,
    Matrix.det_apply]
  refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun σ _ ↦ ?_)
  have hsign : (Equiv.Perm.sign σ • ∏ i : n, M (σ i) i).degree ≤
      (∏ i : n, M (σ i) i).degree := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
  exact hsign.trans ((Polynomial.degree_prod_le _ _).trans
    ((Finset.sum_le_sum fun i _ ↦ hentry (σ i) i).trans_eq (by simp)))

/-- The `natDegree` of `pencilCharPoly E A` is at most `Fintype.card n`. -/
theorem natDegree_pencilCharPoly_le (E A : Matrix n n ℂ) :
    (pencilCharPoly E A).natDegree ≤ Fintype.card n :=
  Polynomial.natDegree_le_iff_degree_le.mpr (degree_pencilCharPoly_le E A)

/-- Whenever `(E, A)` is regular (i.e., `z₀ • E - A` is invertible for at least one `z₀ : ℂ`),
`pencilCharPoly E A` is nonzero. -/
theorem pencilCharPoly_ne_zero_of_exists_isUnit {E A : Matrix n n ℂ}
    (hreg : ∃ z₀ : ℂ, IsUnit (z₀ • E - A)) : pencilCharPoly E A ≠ 0 := by
  obtain ⟨z₀, hz₀⟩ := hreg
  exact fun hp0 ↦ ((isUnit_iff_isUnit_det _).mp hz₀).ne_zero
    (by rw [← eval_pencilCharPoly, hp0, Polynomial.eval_zero])

open scoped Matrix.Norms.Frobenius in
private lemma isUnit_pencil_of_norm_gt (E A : Matrix n n ℂ) (hE : IsUnit E)
    {z : ℂ} (hz : ‖E⁻¹ * A‖ < ‖z‖) : IsUnit (z • E - A) := by
  have hz0 : z ≠ 0 := fun h ↦ (norm_nonneg _).not_gt (by simpa [h] using hz)
  have hsub : ‖z⁻¹ • (E⁻¹ * A)‖ < 1 := by
    rw [norm_smul, norm_inv]; exact (inv_mul_lt_iff₀ (norm_pos_iff.mpr hz0)).mpr (by simpa using hz)
  have hEdet : IsUnit E.det := (isUnit_iff_isUnit_det E).mp hE
  have hfac : z • E - A = (z • E) * (1 - z⁻¹ • (E⁻¹ * A)) := by
    calc z • E - A = z • E - (z * z⁻¹) • (E * E⁻¹ * A) := by
          rw [mul_inv_cancel₀ hz0, one_smul, Matrix.mul_nonsing_inv E hEdet, Matrix.one_mul]
      _ = (z • E) * (1 - z⁻¹ • (E⁻¹ * A)) := by
          rw [Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
            Matrix.mul_assoc]
  have hzE : IsUnit (z • E) := by
    rw [isUnit_iff_isUnit_det, det_smul, isUnit_iff_ne_zero, mul_ne_zero_iff]
    exact ⟨pow_ne_zero _ hz0, isUnit_iff_ne_zero.mp hEdet⟩
  rw [hfac]; exact hzE.mul (Units.oneSub _ hsub).isUnit

/-- When `E` is invertible, `pencilCharPoly E A` is nonzero. -/
theorem pencilCharPoly_ne_zero {E A : Matrix n n ℂ} (hE : IsUnit E) : pencilCharPoly E A ≠ 0 := by
  open scoped Matrix.Norms.Frobenius in
  refine pencilCharPoly_ne_zero_of_exists_isUnit ⟨((‖E⁻¹ * A‖ + 1 : ℝ) : ℂ), ?_⟩
  open scoped Matrix.Norms.Frobenius in
  refine isUnit_pencil_of_norm_gt E A hE ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith

end PencilCharPoly

section UnconditionalUniformBound

open scoped Matrix.Norms.Frobenius

variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]

/-- Continuity of the matrix pencil inverse `z ↦ (z • E - A)⁻¹` on any set `S : Set ℂ` where
`z • E - A` is pointwise invertible. -/
theorem continuousOn_pencil_inv (E A : Matrix n n ℂ) {S : Set ℂ}
    (hS : ∀ z ∈ S, IsUnit (z • E - A)) :
    ContinuousOn (fun z : ℂ ↦ (z • E - A)⁻¹) S := fun z hz ↦ by
  obtain ⟨u, hu⟩ := hS z hz
  have hlin : ContinuousAt (fun w : ℂ ↦ w • E - A) z :=
    ((continuous_id.smul continuous_const).sub continuous_const).continuousAt
  have hinv : ContinuousAt (fun M : Matrix n n ℂ ↦ M⁻¹) (z • E - A) :=
    ((by rw [← hu]; exact NormedRing.inverse_continuousAt u :
      ContinuousAt (fun M : Matrix n n ℂ ↦ Ring.inverse M) (z • E - A)).congr
      (Eventually.of_forall fun M ↦ (Matrix.nonsing_inv_eq_ringInverse M).symm))
  exact (hinv.comp (f := fun w : ℂ ↦ w • E - A) hlin).continuousWithinAt

private lemma exists_bound_generator_stateTransfer (E A : Matrix n n ℂ) (B : Matrix n m ℂ)
    (C : Matrix p n ℂ) {δ : ℝ} (hδ : 0 < δ) {w : ℂ} (hw : IsUnit (w • E - A)) :
    ∃ M ≥ 0, ∀ z : ℂ,
      ‖C * (z • E - A)⁻¹ * (E * stateTransfer E A B w)‖ ≤
        M * (‖pencilTransfer E A B C z‖ + δ) := by
  have hopen : IsOpen {z : ℂ | IsUnit (z • E - A)} :=
    Units.isOpen.preimage ((continuous_id.smul continuous_const).sub continuous_const)
  obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hw)
  let r : ℝ := ε / 2
  have hK_unit : ∀ z ∈ Metric.closedBall w r, IsUnit (z • E - A) := fun z hz ↦
    hball (Metric.closedBall_subset_ball (half_lt_self hε_pos) hz)
  let f : ℂ → ℝ := fun z ↦ ‖C * (z • E - A)⁻¹ * (E * stateTransfer E A B w)‖
  have hf_cont : ContinuousOn f (Metric.closedBall w r) := by
    let g₁ : Matrix n n ℂ →L[ℂ] Matrix p n ℂ := LinearMap.mkContinuous
      { toFun := (C * ·), map_add' := Matrix.mul_add C, map_smul' := Matrix.mul_smul C }
      ‖C‖ (Matrix.frobenius_norm_mul C)
    let g₂ : Matrix p n ℂ →L[ℂ] Matrix p m ℂ := LinearMap.mkContinuous
      { toFun := (· * (E * stateTransfer E A B w)),
        map_add' := fun X Y ↦ Matrix.add_mul X Y _,
        map_smul' := fun c X ↦ Matrix.smul_mul c X _ }
      ‖E * stateTransfer E A B w‖ (fun X ↦ (Matrix.frobenius_norm_mul X _).trans (mul_comm _ _).le)
    exact (g₂.comp g₁).continuous.comp_continuousOn (continuousOn_pencil_inv E A hK_unit) |>.norm
  obtain ⟨z₀, _, hz₀⟩ := (isCompact_closedBall w r).exists_isMaxOn
    (Metric.nonempty_closedBall.mpr (half_pos hε_pos).le) hf_cont
  let B_loc : ℝ := f z₀
  let M_far : ℝ := (‖pencilTransfer E A B C w‖ / δ + 1) / r
  refine ⟨max (B_loc / δ) M_far, le_trans (div_nonneg (norm_nonneg _) hδ.le) (le_max_left _ _),
    fun z ↦ ?_⟩
  have hden_nonneg : 0 ≤ ‖pencilTransfer E A B C z‖ + δ := by positivity
  by_cases hz_unit : IsUnit (z • E - A)
  · by_cases hz_ball : z ∈ Metric.closedBall w r
    · calc f z ≤ (B_loc / δ) * δ := by rw [div_mul_cancel₀ _ hδ.ne']; exact hz₀ hz_ball
        _ ≤ (B_loc / δ) * (‖pencilTransfer E A B C z‖ + δ) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _))
              (div_nonneg (norm_nonneg _) hδ.le)
        _ ≤ max (B_loc / δ) M_far * (‖pencilTransfer E A B C z‖ + δ) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hden_nonneg
    · have hr_lt : r < ‖z - w‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz_ball
      have hdiv_id := smul_mul_pencilResolvent_mul_stateTransfer (B := B) C hz_unit hw
      rw [pencilResolvent_def] at hdiv_id; simp only [Matrix.mul_assoc] at hdiv_id
      have hdiv_id' : (z - w) • (C * (z • E - A)⁻¹ * (E * stateTransfer E A B w)) =
          pencilTransfer E A B C w - pencilTransfer E A B C z := by
        simpa only [Matrix.mul_assoc] using hdiv_id
      have hnorm_id : ‖z - w‖ * f z ≤ ‖pencilTransfer E A B C w‖ + ‖pencilTransfer E A B C z‖ :=
        calc ‖z - w‖ * f z = ‖pencilTransfer E A B C w - pencilTransfer E A B C z‖ := by
              rw [← norm_smul, hdiv_id']
          _ ≤ ‖pencilTransfer E A B C w‖ + ‖pencilTransfer E A B C z‖ := norm_sub_le _ _
      have hrf : r * f z ≤
          (‖pencilTransfer E A B C w‖ / δ + 1) * (‖pencilTransfer E A B C z‖ + δ) := by
        have h1 := (mul_le_mul_of_nonneg_right hr_lt.le (norm_nonneg _)).trans hnorm_id
        have hwδ : (‖pencilTransfer E A B C w‖ / δ) * δ = ‖pencilTransfer E A B C w‖ :=
          div_mul_cancel₀ _ hδ.ne'
        have hfac : (‖pencilTransfer E A B C w‖ / δ + 1) * (‖pencilTransfer E A B C z‖ + δ) =
            (‖pencilTransfer E A B C w‖ / δ) * ‖pencilTransfer E A B C z‖ +
              ((‖pencilTransfer E A B C w‖ / δ) * δ + ‖pencilTransfer E A B C z‖ + δ) := by ring
        rw [hfac, hwδ]
        exact h1.trans ((le_add_of_le_of_nonneg le_rfl hδ.le).trans (le_add_of_nonneg_left
          (mul_nonneg (div_nonneg (norm_nonneg _) hδ.le) (norm_nonneg _))))
      have hf_far : f z ≤ M_far * (‖pencilTransfer E A B C z‖ + δ) := by
        simpa only [M_far, div_mul_eq_mul_div] using
          (le_div_iff₀ (half_pos hε_pos)).mpr ((mul_comm (f z) r).trans_le hrf)
      exact hf_far.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hden_nonneg)
  · have hinv0 : (z • E - A)⁻¹ = 0 :=
      Matrix.nonsing_inv_apply_not_isUnit _ fun hd ↦ hz_unit ((isUnit_iff_isUnit_det _).mpr hd)
    change ‖C * (z • E - A)⁻¹ * (E * stateTransfer E A B w)‖ ≤ _
    rw [hinv0, Matrix.mul_zero, Matrix.zero_mul, norm_zero]
    exact mul_nonneg (le_trans (div_nonneg (norm_nonneg _) hδ.le) (le_max_left _ _)) hden_nonneg

private lemma exists_submodule_bound_outputConditionFactor (E A : Matrix n n ℂ)
    (B : Matrix n m ℂ) (C : Matrix p n ℂ) {δ : ℝ} (hδ : 0 < δ) :
    let V : Submodule ℂ (Matrix n m ℂ) :=
      Submodule.span ℂ {v | ∃ w : ℂ, IsUnit (w • E - A) ∧ v = E * stateTransfer E A B w}
    ∃ K₀ ≥ 0, ∀ v ∈ V, ∀ z : ℂ, outputConditionFactor E A B C δ v z ≤ K₀ * ‖v‖ := by
  classical
  let V : Submodule ℂ (Matrix n m ℂ) :=
    Submodule.span ℂ {v | ∃ w : ℂ, IsUnit (w • E - A) ∧ v = E * stateTransfer E A B w}
  have hV_pointwise : ∀ v ∈ V, ∃ M ≥ 0, ∀ z : ℂ,
      ‖C * (z • E - A)⁻¹ * v‖ ≤ M * (‖pencilTransfer E A B C z‖ + δ) := fun v hv ↦ by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨w, hw, rfl⟩; exact exists_bound_generator_stateTransfer E A B C hδ hw
    · refine ⟨0, le_rfl, fun z ↦ by simp⟩
    · rintro x y _ _ ⟨Mx, hMx, hx⟩ ⟨My, hMy, hy⟩
      refine ⟨Mx + My, add_nonneg hMx hMy, fun z ↦ ?_⟩
      calc ‖C * (z • E - A)⁻¹ * (x + y)‖
          ≤ ‖C * (z • E - A)⁻¹ * x‖ + ‖C * (z • E - A)⁻¹ * y‖ := by
              rw [Matrix.mul_add]; exact norm_add_le _ _
        _ ≤ (Mx + My) * (‖pencilTransfer E A B C z‖ + δ) := by
              rw [add_mul]; exact add_le_add (hx z) (hy z)
    · rintro c x _ ⟨Mx, hMx, hx⟩
      refine ⟨‖c‖ * Mx, mul_nonneg (norm_nonneg c) hMx, fun z ↦ ?_⟩
      calc ‖C * (z • E - A)⁻¹ * (c • x)‖ = ‖c‖ * ‖C * (z • E - A)⁻¹ * x‖ := by
              rw [Matrix.mul_smul, norm_smul]
        _ ≤ (‖c‖ * Mx) * (‖pencilTransfer E A B C z‖ + δ) := by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hx z) (norm_nonneg c)
  let b := Module.Free.chooseBasis ℂ V
  let ι := Module.Free.ChooseBasisIndex ℂ V
  have _ : Fintype ι := Module.Free.ChooseBasisIndex.fintype ℂ V
  have hbasis_bound : ∀ i : ι, ∃ M ≥ 0, ∀ z : ℂ,
      ‖C * (z • E - A)⁻¹ * (b i : Matrix n m ℂ)‖ ≤ M * (‖pencilTransfer E A B C z‖ + δ) :=
    fun i ↦ hV_pointwise (b i) (b i).2
  let M_b : ι → ℝ := fun i ↦ Classical.choose (hbasis_bound i)
  have hMb_nonneg : ∀ i, 0 ≤ M_b i := fun i ↦ (Classical.choose_spec (hbasis_bound i)).1
  have hMb_le : ∀ i z, ‖C * (z • E - A)⁻¹ * (b i : Matrix n m ℂ)‖ ≤
      M_b i * (‖pencilTransfer E A B C z‖ + δ) :=
    fun i z ↦ (Classical.choose_spec (hbasis_bound i)).2 z
  have hcoord_bound : ∀ i : ι, ∃ c ≥ 0, ∀ v : V, ‖b.repr v i‖ ≤ c * ‖(v : Matrix n m ℂ)‖ :=
    fun i ↦ by
    let f₀ : V →ₗ[ℂ] ℂ :=
      { toFun := fun v ↦ b.repr v i, map_add' := fun _ _ ↦ by simp,
        map_smul' := fun _ _ ↦ by simp }
    obtain ⟨p, hp⟩ := f₀.exists_extend
    obtain ⟨c, hc_pos, hc⟩ :=
      SemilinearMapClass.bound_of_continuous p p.continuous_of_finiteDimensional
    refine ⟨c, hc_pos.le, fun v ↦ ?_⟩
    have hv_eq : p (v : Matrix n m ℂ) = b.repr v i := DFunLike.congr_fun hp v
    rw [← hv_eq]; exact hc (v : Matrix n m ℂ)
  let c_b : ι → ℝ := fun i ↦ Classical.choose (hcoord_bound i)
  let K₀ : ℝ := ∑ i : ι, c_b i * M_b i
  have hK₀_nonneg : 0 ≤ K₀ := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (Classical.choose_spec (hcoord_bound i)).1 (hMb_nonneg i)
  refine ⟨K₀, hK₀_nonneg, fun v hv z ↦ ?_⟩
  let vsub : V := ⟨v, hv⟩
  have hv_sum : v = ∑ i : ι, b.repr vsub i • (b i : Matrix n m ℂ) := by
    have h1 : (↑(∑ i : ι, b.repr vsub i • b i) : Matrix n m ℂ) = v :=
      congrArg Subtype.val (b.sum_repr vsub)
    rw [Submodule.coe_sum] at h1; simpa only [Submodule.coe_smul] using h1.symm
  have hden_pos : 0 < ‖pencilTransfer E A B C z‖ + δ := by positivity
  rw [outputConditionFactor_def, div_le_iff₀ hden_pos]
  calc ‖C * (z • E - A)⁻¹ * v‖
      = ‖∑ i : ι, b.repr vsub i • (C * (z • E - A)⁻¹ * (b i : Matrix n m ℂ))‖ := by
        rw [hv_sum, Matrix.mul_sum]; congr 1
        exact Finset.sum_congr rfl fun i _ ↦ Matrix.mul_smul _ _ _
    _ ≤ ∑ i : ι, ‖b.repr vsub i‖ * ‖C * (z • E - A)⁻¹ * (b i : Matrix n m ℂ)‖ :=
        (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ norm_smul _ _)
    _ ≤ ∑ i : ι, ‖b.repr vsub i‖ * (M_b i * (‖pencilTransfer E A B C z‖ + δ)) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hMb_le i z) (norm_nonneg _)
    _ ≤ ∑ i : ι, (c_b i * ‖v‖) * (M_b i * (‖pencilTransfer E A B C z‖ + δ)) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul ((Classical.choose_spec (hcoord_bound i)).2 vsub)
          le_rfl (mul_nonneg (hMb_nonneg i) hden_pos.le)
          (mul_nonneg (Classical.choose_spec (hcoord_bound i)).1 (norm_nonneg _))
    _ = (K₀ * ‖v‖) * (‖pencilTransfer E A B C z‖ + δ) := by
        simp only [K₀, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Unconditional uniform bound on `outputConditionFactor` for any barycentric state defect**:
for ANY descriptor system `(E, A, B, C)` (with no invertibility assumption on `E` and no
general-position assumption on `B, C`) and any `0 < δ`, there exists a global constant `K ≥ 0`
depending ONLY on `(E, A, B, C, δ)` such that for every `r`, every family of regular sample nodes
`z_nodes : Fin (r + 1) → ℂ`, every weight vector `q : Fin (r + 1) → ℂ`, every `γ : ℝ` with
`‖C‖ * ‖barycentricStateDefect E A B z_nodes q‖ ≤ γ`, and every frequency `z : ℂ`,
`outputConditionFactor E A B C δ (barycentricStateDefect E A B z_nodes q) z ≤ γ * K`. -/
theorem exists_uniform_bound_outputConditionFactor_barycentricStateDefect
    (E A : Matrix n n ℂ) (B : Matrix n m ℂ) (C : Matrix p n ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K ≥ 0, ∀ (r : ℕ) (z_nodes q : Fin (r + 1) → ℂ) (γ : ℝ),
      (∀ j, IsUnit (z_nodes j • E - A)) →
      ‖C‖ * ‖barycentricStateDefect E A B z_nodes q‖ ≤ γ →
      ∀ z : ℂ, outputConditionFactor E A B C δ (barycentricStateDefect E A B z_nodes q) z ≤
        γ * K := by
  obtain ⟨K₀, hK₀_nonneg, hV⟩ := exists_submodule_bound_outputConditionFactor E A B C hδ
  let K : ℝ := if C = 0 then 0 else K₀ / ‖C‖
  have hK_nonneg : 0 ≤ K := by
    dsimp only [K]; split_ifs
    · exact le_rfl
    · exact div_nonneg hK₀_nonneg (norm_nonneg C)
  refine ⟨K, hK_nonneg, fun r z_nodes q γ hreg hγ z ↦ ?_⟩
  by_cases hC0 : C = 0
  · subst hC0; rw [outputConditionFactor_zero_C]; exact mul_nonneg (by simpa using hγ) hK_nonneg
  · have hC_pos : 0 < ‖C‖ := norm_pos_iff.mpr hC0
    have hK_eq : K = K₀ / ‖C‖ := ite_eq_right_iff.mpr fun h ↦ (hC0 h).elim
    have hv_mem : barycentricStateDefect E A B z_nodes q ∈
        Submodule.span ℂ {v | ∃ w : ℂ, IsUnit (w • E - A) ∧ v = E * stateTransfer E A B w} := by
      rw [barycentricStateDefect_def]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨z_nodes j, hreg j, rfl⟩)
    calc outputConditionFactor E A B C δ (barycentricStateDefect E A B z_nodes q) z
        ≤ K₀ * ‖barycentricStateDefect E A B z_nodes q‖ := hV _ hv_mem z
      _ = (‖C‖ * ‖barycentricStateDefect E A B z_nodes q‖) * (K₀ / ‖C‖) := by
          field_simp [hC_pos.ne']
      _ ≤ γ * K := by rw [← hK_eq]; exact mul_le_mul_of_nonneg_right hγ hK_nonneg

/-- Uniform global bound pairing `outputConditionFactor` with the exact output relative error
factorization `adjustedRelError_barycentricOutputSurrogate` for any descriptor system `(E, A, B, C)`
and `0 < δ`. -/
theorem exists_uniform_bound_outputConditionFactor_and_adjustedRelError
    (E A : Matrix n n ℂ) (B : Matrix n m ℂ) (C : Matrix p n ℂ) {δ : ℝ} (hδ : 0 < δ)
    {r : ℕ} {z_nodes : Fin (r + 1) → ℂ} (q : Fin (r + 1) → ℂ)
    (hreg : ∀ j, IsUnit (z_nodes j • E - A)) :
    ∃ Δ_bar ≥ 0,
      (∀ z : ℂ,
        outputConditionFactor E A B C δ (barycentricStateDefect E A B z_nodes q) z ≤ Δ_bar) ∧
      (∀ z : ℂ, IsUnit (z • E - A) → z ∉ Set.range z_nodes →
        Complex.barycentricDen z_nodes q z ≠ 0 →
        adjustedRelError (barycentricOutputSurrogate E A B C z_nodes q)
          (pencilTransfer E A B C) δ z ≤
          Δ_bar * ‖Complex.barycentricDen z_nodes q z‖⁻¹) := by
  obtain ⟨K, hK_nonneg, hbound⟩ :=
    exists_uniform_bound_outputConditionFactor_barycentricStateDefect E A B C hδ
  let γ : ℝ := ‖C‖ * ‖barycentricStateDefect E A B z_nodes q‖
  refine ⟨γ * K, mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hK_nonneg,
    fun z ↦ hbound r z_nodes q γ hreg le_rfl z, fun z hz_unit hz hden ↦ ?_⟩
  rw [adjustedRelError_barycentricOutputSurrogate C δ hreg hz_unit hz hden]
  exact mul_le_mul_of_nonneg_right (hbound r z_nodes q γ hreg le_rfl z)
    (inv_nonneg.mpr (norm_nonneg _))

end UnconditionalUniformBound

end Papers.arxiv_2303_01015
