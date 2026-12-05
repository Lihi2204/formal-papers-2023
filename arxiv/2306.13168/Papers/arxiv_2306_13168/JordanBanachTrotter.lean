/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Chehade, Shuzhou Wang, Zhenhua Wang,
   "Suzuki Type Estimates for Exponentiated Sums and Generalized Lie-Trotter Formulas in
   JB-Algebras", arXiv:2306.13168 (v1), https://arxiv.org/abs/2306.13168v1, DOI:
   https://doi.org/10.1016/j.laa.2023.10.004. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_13168.Defs

/-!
# Generalized Lie–Trotter Formulas in Jordan–Banach Algebras

This module formalizes all generalized Lie–Trotter convergence formulas in Section 4 of Chehade,
Wang, and Wang (`arxiv-2306.13168`) for arbitrary unital Jordan–Banach algebras over `𝕜 ∈ {ℝ, ℂ}`
(`RCLike 𝕜`, `[JordanBanachAlgebra 𝕜 A]`) and real JB-algebras (`[JBAlgebra A]`), remaining 100%
standard Lean axioms without importing `ShirshovCohn`:

1. **Left-nested generalized Lie–Trotter formula
   (`Papers.arxiv_2306_13168.jordanBanach_tendsto_trotterProduct`)**:
   `trotterProduct 𝕜 x n → exp 𝕜 (∑ j, x j)` for every finite family `x : Fin m → A` in a unital
   Jordan–Banach `𝕜`-algebra.
2. **Odd-length nested triple Lie–Trotter formula
   (`Papers.arxiv_2306_13168.jordanBanach_tendsto_oddTripleTrotterProduct`)**:
   `oddTripleTrotterProduct 𝕜 x n → exp 𝕜 (∑ j, x j)` for every `(2 * m + 1)`-element family in a
   unital Jordan–Banach `𝕜`-algebra, proved directly from the curve Lie–Trotter theorem via the
   value and derivative at `0` of `oddTripleCurve 𝕜 x`.
3. **JB-algebra specialization
   (`Papers.arxiv_2306_13168.jbAlgebra_tendsto_oddTripleTrotterProduct`)**:
   `oddTripleTrotterProduct ℝ x n → exp ℝ (∑ j, x j)` in any unital `[JBAlgebra A]`, deduced
   directly by instantiating `𝕜 = ℝ` without requiring complexification.
4. **Symmetrized generalized Lie–Trotter formula
   (`Papers.arxiv_2306_13168.jordanBanach_tendsto_symmTrotterProduct` and
   `Papers.arxiv_2306_13168.jordanBanach_tendsto_symmTrotterProduct'`)**:
   `symmTrotterProduct 𝕜 x n → exp 𝕜 (∑ j, x j)` for every positive-length family `hm : 0 < m` via
   `symmToOddPair` index reduction to the odd-length triple formula, together with the unrestricted
   `m : ℕ` extension covering `m = 0`.
5. **Non-associative intended-domain witnesses
   (`Papers.arxiv_2306_13168.pauli_sectionFour_witness`,
   `Papers.arxiv_2306_13168.complex_normSymAlg_trotter_witness`)**: joint non-associativity and
   convergence witnesses on the real JB-algebra `CStarAlgebra.selfAdjointSubalgebra` of operators
   on `EuclideanSpace ℂ (Fin 2)` and on the complex non-JB Jordan–Banach algebra `NormSymAlg ℂ`
   of the same operator algebra.

## Main declarations

* `Papers.arxiv_2306_13168.jordanBanach_tendsto_trotterProduct`
* `Papers.arxiv_2306_13168.jordanBanach_tendsto_oddTripleTrotterProduct`
* `Papers.arxiv_2306_13168.jbAlgebra_tendsto_oddTripleTrotterProduct`
* `Papers.arxiv_2306_13168.jordanBanach_tendsto_symmTrotterProduct`
* `Papers.arxiv_2306_13168.jordanBanach_tendsto_symmTrotterProduct'`
* `Papers.arxiv_2306_13168.pauli_sectionFour_witness`
* `Papers.arxiv_2306_13168.complex_normSymAlg_trotter_witness`

## Source correspondence

* `main.tex`:
  - `\label{PJBLie1}`, `\label{STformula2}` —
    `Papers.arxiv_2306_13168.jordanBanach_tendsto_trotterProduct`
  - Unlabelled odd-length triple Lie–Trotter proposition (`h_n(\{A_j\})`) —
    `Papers.arxiv_2306_13168.jordanBanach_tendsto_oddTripleTrotterProduct`
  - Unlabelled JB-algebra odd-length triple corollary —
    `Papers.arxiv_2306_13168.jbAlgebra_tendsto_oddTripleTrotterProduct`
  - `\label{STformula}` (symmetrized Lie–Trotter corollary for positive `m`) —
    `Papers.arxiv_2306_13168.jordanBanach_tendsto_symmTrotterProduct`,
    `Papers.arxiv_2306_13168.jordanBanach_tendsto_symmTrotterProduct'`

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace Papers.arxiv_2306_13168

open JordanBanach
open PaperLib
open PaperLib.CommJordan PaperLib.JordanBanach

section GeneralizedTrotter

/-- Left-nested generalized Lie–Trotter formula in any unital Jordan–Banach `𝕜`-algebra
(`𝕜 ∈ {ℝ, ℂ}`): `trotterProduct 𝕜 x n` converges to `exp 𝕜 (∑ j, x j)` as `n → ∞`. -/
theorem jordanBanach_tendsto_trotterProduct {𝕜 A : Type*} [RCLike 𝕜] [JordanBanachAlgebra 𝕜 A]
    {m : ℕ} (x : Fin m → A) :
    Tendsto (fun n : ℕ ↦ trotterProduct 𝕜 x n) atTop (𝓝 (exp 𝕜 (∑ j, x j))) := by
  simpa only [trotterProduct_def, one_div, one_smul] using
    tendsto_unitalMulPow_leftJordanProd_exp x (1 : 𝕜)

/-- Odd-length nested triple Lie–Trotter formula in any unital Jordan–Banach `𝕜`-algebra
(`𝕜 ∈ {ℝ, ℂ}`): `oddTripleTrotterProduct 𝕜 x n` converges to `exp 𝕜 (∑ j, x j)` as `n → ∞`. -/
theorem jordanBanach_tendsto_oddTripleTrotterProduct {𝕜 A : Type*} [RCLike 𝕜]
    [JordanBanachAlgebra 𝕜 A] (m : ℕ) (x : Fin (2 * m + 1) → A) :
    Tendsto (fun n : ℕ ↦ oddTripleTrotterProduct 𝕜 x n) atTop (𝓝 (exp 𝕜 (∑ j, x j))) := by
  simpa only [oddTripleTrotterProduct_def, oddTripleTrotterStep_def] using
    tendsto_unitalMulPow_inv_exp (𝕜 := 𝕜) (𝔽 := 𝕜) (oddTripleCurve 𝕜 x) (∑ j, x j)
      (oddTripleCurve_at_zero 𝕜 x) (hasDerivAt_oddTripleCurve_at_zero 𝕜 x)

/-- Odd-length nested triple Lie–Trotter formula in any unital real JB-algebra:
`oddTripleTrotterProduct ℝ x n` converges to `exp ℝ (∑ j, x j)` as `n → ∞`. -/
theorem jbAlgebra_tendsto_oddTripleTrotterProduct {A : Type*} [JBAlgebra A] (m : ℕ)
    (x : Fin (2 * m + 1) → A) :
    Tendsto (fun n : ℕ ↦ oddTripleTrotterProduct ℝ x n) atTop (𝓝 (exp ℝ (∑ j, x j))) :=
  jordanBanach_tendsto_oddTripleTrotterProduct m x

/-- Symmetrized generalized Lie–Trotter formula in any unital Jordan–Banach `𝕜`-algebra
(`𝕜 ∈ {ℝ, ℂ}`) for every positive length `0 < m`: `symmTrotterProduct 𝕜 x n` converges to
`exp 𝕜 (∑ j, x j)` as `n → ∞`. -/
theorem jordanBanach_tendsto_symmTrotterProduct {𝕜 A : Type*} [RCLike 𝕜] [JordanBanachAlgebra 𝕜 A]
    {m : ℕ} (hm : 0 < m) (x : Fin m → A) :
    Tendsto (fun n : ℕ ↦ symmTrotterProduct 𝕜 x n) atTop (𝓝 (exp 𝕜 (∑ j, x j))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  simpa only [oddTripleTrotterProduct_symmToOddPair, sum_symmToOddPair] using
    jordanBanach_tendsto_oddTripleTrotterProduct (𝕜 := 𝕜) k (symmToOddPair 𝕜 x)

/-- Unrestricted-length symmetrized generalized Lie–Trotter formula in any unital Jordan–Banach
`𝕜`-algebra (`𝕜 ∈ {ℝ, ℂ}`), covering `m = 0` as well as `0 < m`. -/
theorem jordanBanach_tendsto_symmTrotterProduct' {𝕜 A : Type*} [RCLike 𝕜]
    [JordanBanachAlgebra 𝕜 A] {m : ℕ} (x : Fin m → A) :
    Tendsto (fun n : ℕ ↦ symmTrotterProduct 𝕜 x n) atTop (𝓝 (exp 𝕜 (∑ j, x j))) := by
  cases m with
  | zero =>
    simpa only [symmTrotterProduct_zero_dim, Finset.univ_eq_empty, Finset.sum_empty, exp_zero]
      using tendsto_const_nhds
  | succ k =>
    exact jordanBanach_tendsto_symmTrotterProduct k.succ_pos x

end GeneralizedTrotter

section Witnesses

private lemma pauliX_mul_pauliZ_add :
    CStarAlgebra.pauliX * CStarAlgebra.pauliZ +
      CStarAlgebra.pauliZ * CStarAlgebra.pauliX = 0 := by
  ext v i
  fin_cases i <;> simp [mul_apply_eq_comp]

private lemma pauliZ_mul_pauliZ :
    CStarAlgebra.pauliZ * CStarAlgebra.pauliZ = 1 := by
  ext v i
  fin_cases i <;> simp [mul_apply_eq_comp]

private lemma pauliX_ne_zero : CStarAlgebra.pauliX ≠ 0 := by
  intro h0
  have hval := congrArg
    (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
      T (WithLp.toLp 2 ![0, 1]) 0) h0
  simp at hval

/-- Joint intended-domain witness on the genuinely non-associative real JB-algebra
`CStarAlgebra.selfAdjointSubalgebra (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))`,
exhibiting non-associativity via Pauli operators and instantiating the left-nested (`m = 2`),
odd-length triple (`m = 1` over both `JordanBanachAlgebra ℝ` and `JBAlgebra`), and symmetrized
(`m = 2`) Lie–Trotter convergence formulas simultaneously. -/
theorem pauli_sectionFour_witness :
    ∃ x z : CStarAlgebra.selfAdjointSubalgebra
        (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      NormSymAlg.ofNormSym x.1 = CStarAlgebra.pauliX ∧
      NormSymAlg.ofNormSym z.1 = CStarAlgebra.pauliZ ∧
      x * z * z ≠ x * (z * z) ∧
      Tendsto (fun n : ℕ ↦ trotterProduct ℝ ![x, z] n) atTop
        (𝓝 (exp ℝ (∑ j : Fin 2, ![x, z] j))) ∧
      Tendsto (fun n : ℕ ↦ oddTripleTrotterProduct ℝ (m := 1) ![x, z, x * x] n) atTop
        (𝓝 (exp ℝ (∑ j : Fin 3, ![x, z, x * x] j))) ∧
      Tendsto (fun n : ℕ ↦ oddTripleTrotterProduct ℝ (m := 1) ![z, x, z * z] n) atTop
        (𝓝 (exp ℝ (∑ j : Fin 3, ![z, x, z * z] j))) ∧
      Tendsto (fun n : ℕ ↦ symmTrotterProduct ℝ ![x, z] n) atTop
        (𝓝 (exp ℝ (∑ j : Fin 2, ![x, z] j))) := by
  let x : CStarAlgebra.selfAdjointSubalgebra
      (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    ⟨NormSymAlg.toNormSym ℝ CStarAlgebra.pauliX,
      CStarAlgebra.mem_selfAdjointSubalgebra.mpr
        (by simpa only [NormSymAlg.ofNormSym_toNormSym] using CStarAlgebra.isSelfAdjoint_pauliX)⟩
  let z : CStarAlgebra.selfAdjointSubalgebra
      (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    ⟨NormSymAlg.toNormSym ℝ CStarAlgebra.pauliZ,
      CStarAlgebra.mem_selfAdjointSubalgebra.mpr
        (by simpa only [NormSymAlg.ofNormSym_toNormSym] using CStarAlgebra.isSelfAdjoint_pauliZ)⟩
  have hxz : x * z = 0 := by
    ext1
    apply NormSymAlg.ext
    change NormSymAlg.ofNormSym
      (NormSymAlg.toNormSym ℝ CStarAlgebra.pauliX * NormSymAlg.toNormSym ℝ CStarAlgebra.pauliZ) = 0
    rw [NormSymAlg.ofNormSym_mul, NormSymAlg.ofNormSym_toNormSym, NormSymAlg.ofNormSym_toNormSym,
      pauliX_mul_pauliZ_add]
    ext v i
    simp
  have hzz : z * z = 1 := by
    ext1
    apply NormSymAlg.ext
    change NormSymAlg.ofNormSym
      (NormSymAlg.toNormSym ℝ CStarAlgebra.pauliZ * NormSymAlg.toNormSym ℝ CStarAlgebra.pauliZ) = 1
    rw [NormSymAlg.ofNormSym_mul_self, NormSymAlg.ofNormSym_toNormSym, pauliZ_mul_pauliZ]
  have hx_ne : x ≠ 0 := fun h0 ↦
    pauliX_ne_zero (congrArg (fun t : CStarAlgebra.selfAdjointSubalgebra
      (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ↦
      NormSymAlg.ofNormSym t.1) h0)
  refine ⟨x, z, rfl, rfl, ?_,
    jordanBanach_tendsto_trotterProduct ![x, z],
    jordanBanach_tendsto_oddTripleTrotterProduct 1 ![x, z, x * x],
    jbAlgebra_tendsto_oddTripleTrotterProduct 1 ![z, x, z * z],
    jordanBanach_tendsto_symmTrotterProduct (by decide : 0 < 2) ![x, z]⟩
  rw [hxz, zero_mul, hzz, mul_one]
  exact hx_ne.symm

/-- Joint intended-domain witness on the non-associative complex Jordan–Banach algebra
`NormSymAlg ℂ (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))` (which is over `ℂ` and
fails the real JB-algebra positivity axiom `‖a * a‖ ≤ ‖a * a + b * b‖`), witnessing
non-associativity and instantiating the left-nested (`m = 2`), odd-length triple (`m = 1`), and
symmetrized (`m = 2`) complex Lie–Trotter convergence formulas simultaneously. -/
theorem complex_normSymAlg_trotter_witness :
    ∃ x z : NormSymAlg ℂ
        (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      NormSymAlg.ofNormSym x = CStarAlgebra.pauliX ∧
      NormSymAlg.ofNormSym z = CStarAlgebra.pauliZ ∧
      x * z * z ≠ x * (z * z) ∧
      (¬ ∀ a b : NormSymAlg ℂ (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
        ‖a * a‖ ≤ ‖a * a + b * b‖) ∧
      Tendsto (fun n : ℕ ↦ trotterProduct ℂ ![x, Complex.I • z] n) atTop
        (𝓝 (exp ℂ (∑ j : Fin 2, ![x, Complex.I • z] j))) ∧
      Tendsto (fun n : ℕ ↦ oddTripleTrotterProduct ℂ (m := 1) ![x, Complex.I • z, x * x] n) atTop
        (𝓝 (exp ℂ (∑ j : Fin 3, ![x, Complex.I • z, x * x] j))) ∧
      Tendsto (fun n : ℕ ↦ symmTrotterProduct ℂ ![x, Complex.I • z] n) atTop
        (𝓝 (exp ℂ (∑ j : Fin 2, ![x, Complex.I • z] j))) := by
  let x : NormSymAlg ℂ (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    NormSymAlg.toNormSym ℂ CStarAlgebra.pauliX
  let z : NormSymAlg ℂ (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    NormSymAlg.toNormSym ℂ CStarAlgebra.pauliZ
  have hxz : x * z = 0 := by
    apply NormSymAlg.ext
    rw [NormSymAlg.ofNormSym_mul, NormSymAlg.ofNormSym_toNormSym, NormSymAlg.ofNormSym_toNormSym,
      pauliX_mul_pauliZ_add]
    ext v i
    simp
  have hzz : z * z = 1 := by
    apply NormSymAlg.ext
    rw [NormSymAlg.ofNormSym_mul_self, NormSymAlg.ofNormSym_toNormSym, pauliZ_mul_pauliZ,
      NormSymAlg.ofNormSym_one]
  have hx_ne : x ≠ 0 := fun h0 ↦
    pauliX_ne_zero (congrArg NormSymAlg.ofNormSym h0)
  have hnot_jb : ¬ ∀ a b : NormSymAlg ℂ
      (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      ‖a * a‖ ≤ ‖a * a + b * b‖ := by
    intro h
    have h0 := h 1 (Complex.I • (1 : NormSymAlg ℂ
      (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))))
    have hsq : (Complex.I • (1 : NormSymAlg ℂ
        (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))) *
        (Complex.I • (1 : NormSymAlg ℂ
        (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))) = -1 := by
      apply NormSymAlg.ext
      rw [NormSymAlg.ofNormSym_mul_self, NormSymAlg.ofNormSym_smul, NormSymAlg.ofNormSym_one]
      ext v i
      simp [← mul_assoc]
    rw [one_mul, hsq, add_neg_cancel, norm_zero] at h0
    have h1_pos : (0 : ℝ) < ‖(1 : NormSymAlg ℂ
        (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))‖ := by
      rw [← NormSymAlg.norm_ofNormSym, NormSymAlg.ofNormSym_one, norm_pos_iff]
      exact one_ne_zero
    linarith
  refine ⟨x, z, rfl, rfl, ?_, hnot_jb,
    jordanBanach_tendsto_trotterProduct ![x, Complex.I • z],
    jordanBanach_tendsto_oddTripleTrotterProduct 1 ![x, Complex.I • z, x * x],
    jordanBanach_tendsto_symmTrotterProduct (by decide : 0 < 2) ![x, Complex.I • z]⟩
  rw [hxz, zero_mul, hzz, mul_one]
  exact hx_ne.symm

end Witnesses

end Papers.arxiv_2306_13168

end
