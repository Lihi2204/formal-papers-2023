module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Yang Yang, Xiaomin Tang, and Abror Khudoyberdiyev,
"Transposed Poisson structures on Schrodinger algebra in (n+1)-dimensional space-time",
arXiv:2303.08180, https://arxiv.org/abs/2303.08180.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2303_08180.EvenHalfDeriv
public import Papers.arxiv_2303_08180.OddHalfDeriv

import Mathlib.Analysis.Real.Sqrt

/-!
# Main Classification of $\frac{1}{2}$-Derivations, Transposed Poisson Structures, and Hom-Lie
Structures on the Schrödinger Lie Algebra

This module combines the even and odd degree classifications of $\frac{1}{2}$-derivations on
`Papers.arxiv_2303_08180.Schrodinger n K` (`1 ≤ n`, characteristic zero) to obtain the complete
classification of $\frac{1}{2}$-derivations, the classification (up to isomorphism) of transposed
Poisson algebra structures, and the nontrivial Hom-Lie structures on `Schrodinger 2 K` (via
Filippov's theorem as well as directly on `reMap R`), together with concrete sanity checks on
`Schrodinger 1 ℂ`, `Schrodinger 2 ℂ`, and `Schrodinger 3 ℂ` and a formalization of the
middle-bracket misprint in the displayed Hom-Jacobi condition of the source paper.

## Main declarations

* `Papers.arxiv_2303_08180.halfDeriv_eq_smul_id_of_ne_two`,
  `Papers.arxiv_2303_08180.isDeltaDerivation_of_ne_two_iff`,
  `Papers.arxiv_2303_08180.halfDeriv_submodule_of_ne_two`: every `2⁻¹`-derivation of
  `Schrodinger n K` (`1 ≤ n`, `n ≠ 2`) is a scalar multiple of `LinearMap.id`.
* `Papers.arxiv_2303_08180.isDeltaDerivation_fin_two_iff`,
  `Papers.arxiv_2303_08180.isDeltaDerivation_fin_two_iff_coords`,
  `Papers.arxiv_2303_08180.halfDeriv_submodule_fin_two`: complete classification and coordinate
  characterization of `2⁻¹`-derivations on `Schrodinger 2 K`.
* `Papers.arxiv_2303_08180.halfDeriv_classification`,
  `Papers.arxiv_2303_08180.halfDeriv_submodule_eq_span`,
  `Papers.arxiv_2303_08180.finrank_halfDerivSubmodule_of_ne_two`,
  `Papers.arxiv_2303_08180.finrank_halfDerivSubmodule_two`,
  `Papers.arxiv_2303_08180.finrank_halfDerivSubmodule`: unified classification of
  `2⁻¹`-derivations and dimensions (`1` for `n ≠ 2`, `2` for `n = 2`).
* `Papers.arxiv_2303_08180.transposedPoissonMul_eq_zero_of_ne_two`,
  `Papers.arxiv_2303_08180.not_isTransposedPoissonAlgebra_of_ne_two`: triviality of transposed
  Poisson structures on `Schrodinger n K` for `n ≠ 2`.
* `Papers.arxiv_2303_08180.canonicalTransposedMul`,
  `Papers.arxiv_2303_08180.isTransposedPoissonMul_canonicalTransposedMul`,
  `Papers.arxiv_2303_08180.isTransposedPoissonAlgebra_canonicalTransposedMul`,
  `Papers.arxiv_2303_08180.isTransposedPoissonMul_fin_two_iff`,
  `Papers.arxiv_2303_08180.rescaleAut`,
  `Papers.arxiv_2303_08180.transposedPoissonEquiv_canonicalTransposedMul`,
  `Papers.arxiv_2303_08180.transposedPoissonEquiv_canonicalTransposedMul_complex`,
  `Papers.arxiv_2303_08180.isTransposedPoissonAlgebra_fin_two_iff_exists_equiv`,
  `Papers.arxiv_2303_08180.isTransposedPoissonAlgebra_fin_two_iff_exists_equiv_complex`,
  `Papers.arxiv_2303_08180.main_transposedPoisson_classification`,
  `Papers.arxiv_2303_08180.main_transposedPoisson_classification_complex`:
  classification and uniqueness up to isomorphism of nontrivial transposed Poisson structures on
  `Schrodinger n K` (and `Schrodinger n ℂ`).
* `Papers.arxiv_2303_08180.isHomLieStructure_smul_id_add_reMap`,
  `Papers.arxiv_2303_08180.isNontrivialHomLieStructure_smul_id_add_reMap`,
  `Papers.arxiv_2303_08180.exists_isNontrivialHomLieStructure_schrodinger_two_of_filippov`,
  `Papers.arxiv_2303_08180.exists_isNontrivialHomLieStructure_schrodinger_two`,
  `Papers.arxiv_2303_08180.exists_isNontrivialHomLieStructure_schrodinger_two_complex`:
  existence and family of nontrivial Hom-Lie structures on `Schrodinger 2 K` / `Schrodinger 2 R`.
* `Papers.arxiv_2303_08180.LiteralLine841HomLieCondition`,
  `Papers.arxiv_2303_08180.not_literalLine841HomLieCondition_smul_id_add_reMap`,
  `Papers.arxiv_2303_08180.not_literalLine841HomLieCondition_id`,
  `Papers.arxiv_2303_08180.literalLine841HomLieCondition_reMap`: formal verification of the
  typographic misprint in the source Hom-Jacobi display (`[z, y]` instead of `[z, x]`).
* `Papers.arxiv_2303_08180.sanity_schrodinger_one_complex`,
  `Papers.arxiv_2303_08180.sanity_schrodinger_two_complex`,
  `Papers.arxiv_2303_08180.sanity_schrodinger_three_complex`: concrete instantiations for
  `n = 1, 2, 3` over `ℂ`.

## Source correspondence

* Section 3 (arXiv:2303.08180):
  - `\label{lma3}` — `Papers.arxiv_2303_08180.halfDeriv_eq_smul_id_of_ne_two`,
    `Papers.arxiv_2303_08180.isDeltaDerivation_of_ne_two_iff`,
    `Papers.arxiv_2303_08180.halfDeriv_submodule_of_ne_two`.
  - `\label{lmtang}` (`\eqref{dern=2}`) — `Papers.arxiv_2303_08180.isDeltaDerivation_fin_two_iff`,
    `Papers.arxiv_2303_08180.isDeltaDerivation_fin_two_iff_coords`,
    `Papers.arxiv_2303_08180.halfDeriv_submodule_fin_two`.
  - `\label{th}` — `Papers.arxiv_2303_08180.halfDeriv_classification`,
    `Papers.arxiv_2303_08180.halfDeriv_submodule_eq_span`,
    `Papers.arxiv_2303_08180.finrank_halfDerivSubmodule_of_ne_two`,
    `Papers.arxiv_2303_08180.finrank_halfDerivSubmodule_two`,
    `Papers.arxiv_2303_08180.finrank_halfDerivSubmodule`.
  - Main Theorem (unnumbered, lines 826–830) —
    `Papers.arxiv_2303_08180.transposedPoissonMul_eq_zero_of_ne_two`,
    `Papers.arxiv_2303_08180.not_isTransposedPoissonAlgebra_of_ne_two`,
    `Papers.arxiv_2303_08180.canonicalTransposedMul`,
    `Papers.arxiv_2303_08180.isTransposedPoissonAlgebra_canonicalTransposedMul`,
    `Papers.arxiv_2303_08180.isTransposedPoissonMul_fin_two_iff`,
    `Papers.arxiv_2303_08180.transposedPoissonEquiv_canonicalTransposedMul`,
    `Papers.arxiv_2303_08180.transposedPoissonEquiv_canonicalTransposedMul_complex`,
    `Papers.arxiv_2303_08180.isTransposedPoissonAlgebra_fin_two_iff_exists_equiv`,
    `Papers.arxiv_2303_08180.isTransposedPoissonAlgebra_fin_two_iff_exists_equiv_complex`,
    `Papers.arxiv_2303_08180.main_transposedPoisson_classification`,
    `Papers.arxiv_2303_08180.main_transposedPoisson_classification_complex`.
  - Hom-Lie Corollary (unnumbered, line 851) —
    `Papers.arxiv_2303_08180.isNontrivialHomLieStructure_smul_id_add_reMap`,
    `Papers.arxiv_2303_08180.exists_isNontrivialHomLieStructure_schrodinger_two_of_filippov`,
    `Papers.arxiv_2303_08180.exists_isNontrivialHomLieStructure_schrodinger_two`,
    `Papers.arxiv_2303_08180.exists_isNontrivialHomLieStructure_schrodinger_two_complex`.

## Formalization Notes

* Section 3, displayed Hom-Lie definition (line 841 of `main.tex`): the middle term is printed
  as `[\varphi(y),[z,y]]` rather than the standard cyclic term `[\varphi(y),[z,x]]`. Using
  `LieAlgebra.IsHomLieStructure` (`⁅φ x, ⁅y, z⁆⁆ + ⁅φ y, ⁅z, x⁆⁆ + ⁅φ z, ⁅x, y⁆⁆ = 0`) restores
  consistency with Filippov's theorem; `LiteralLine841HomLieCondition` captures the literal
  printed equation and `not_literalLine841HomLieCondition_smul_id_add_reMap` shows that
  `θ • LinearMap.id + β • reMap ℂ` (for `θ ≠ 0`, and `LinearMap.id` in particular) is a
  `2⁻¹`-derivation and a genuine `IsHomLieStructure` yet fails `LiteralLine841HomLieCondition` at
  `(0, eEl, fEl)`, whereas `reMap ℂ` satisfies both.
-/

public section

namespace Papers.arxiv_2303_08180

open LieAlgebra hiding Heisenberg
open LieAlgebra.Heisenberg

/-! ### 1. Classification of `1/2`-derivations -/

section HalfDerivClassification

/-- For `1 ≤ n` and `n ≠ 2`, every `2⁻¹`-derivation of `Schrodinger n K` over a
characteristic-zero field `K` is a scalar multiple of `LinearMap.id`. -/
theorem halfDeriv_eq_smul_id_of_ne_two {n : ℕ} (hn : 1 ≤ n) (hn2 : n ≠ 2)
    {K : Type*} [Field K] [CharZero K] {φ : Schrodinger n K →ₗ[K] Schrodinger n K}
    (hφ : IsDeltaDerivation ((2 : K)⁻¹) φ) :
    ∃ θ : K, φ = θ • LinearMap.id := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  obtain ⟨φ₀, φ₁, hφ₀, hφ₁, rfl⟩ :=
    hφ.exists_even_odd_decomp (schrodingerGrading n K)
      (exists_finset_lieSpan_eq_top_schrodinger n K)
  have h1 : φ₁ = 0 := odd_halfDeriv_eq_zero hn hφ₁
  rw [h1, add_zero]
  rcases eq_or_lt_of_le hn with h1n | hgt
  · subst h1n
    exact even_halfDeriv_fin_one hφ₀
  · have h3le : 3 ≤ n := by omega
    exact even_halfDeriv_eq_smul_id_of_three_le h3le hφ₀

/-- Equivalence form of `halfDeriv_eq_smul_id_of_ne_two`: for `1 ≤ n` and `n ≠ 2`, a linear map
on `Schrodinger n K` is a `2⁻¹`-derivation iff it is a scalar multiple of `LinearMap.id`. -/
theorem isDeltaDerivation_of_ne_two_iff {n : ℕ} (hn : 1 ≤ n) (hn2 : n ≠ 2)
    {K : Type*} [Field K] [CharZero K] {φ : Schrodinger n K →ₗ[K] Schrodinger n K} :
    IsDeltaDerivation ((2 : K)⁻¹) φ ↔ ∃ θ : K, φ = θ • LinearMap.id := by
  refine ⟨halfDeriv_eq_smul_id_of_ne_two hn hn2, ?_⟩
  rintro ⟨θ, rfl⟩
  exact IsDeltaDerivation.smul_id_of_two_mul_eq_one (mul_inv_cancel₀ two_ne_zero) θ

/-- For `1 ≤ n` and `n ≠ 2`, the `2⁻¹`-derivation submodule of `Schrodinger n K` is spanned by
`LinearMap.id`. -/
theorem halfDeriv_submodule_of_ne_two {n : ℕ} (hn : 1 ≤ n) (hn2 : n ≠ 2)
    (K : Type*) [Field K] [CharZero K] :
    deltaDerivationSubmodule K (Schrodinger n K) (2⁻¹) =
      Submodule.span K {(LinearMap.id : Schrodinger n K →ₗ[K] Schrodinger n K)} := by
  apply le_antisymm
  · intro φ hφ
    rw [mem_deltaDerivationSubmodule_iff] at hφ
    obtain ⟨θ, hθ⟩ := halfDeriv_eq_smul_id_of_ne_two hn hn2 hφ
    rw [hθ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
      mem_deltaDerivationSubmodule_iff]
    simpa only [one_smul] using
      IsDeltaDerivation.smul_id_of_two_mul_eq_one
        (L := Schrodinger n K) (mul_inv_cancel₀ (two_ne_zero' K)) 1

/-- A linear endomorphism `φ` of `Schrodinger 2 K` over a characteristic-zero field `K` is a
`2⁻¹`-derivation iff `φ = θ • LinearMap.id + β • reMap K` for some `θ, β : K`. -/
theorem isDeltaDerivation_fin_two_iff {K : Type*} [Field K] [CharZero K]
    {φ : Schrodinger 2 K →ₗ[K] Schrodinger 2 K} :
    IsDeltaDerivation ((2 : K)⁻¹) φ ↔
      ∃ θ β : K, φ = θ • LinearMap.id + β • reMap K := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  constructor
  · intro hφ
    obtain ⟨φ₀, φ₁, hφ₀, hφ₁, rfl⟩ :=
      hφ.exists_even_odd_decomp (schrodingerGrading 2 K)
        (exists_finset_lieSpan_eq_top_schrodinger 2 K)
    rw [odd_halfDeriv_eq_zero_two hφ₁, add_zero]
    exact even_halfDeriv_fin_two hφ₀
  · rintro ⟨θ, β, rfl⟩
    have hid : IsDeltaDerivation ((2 : K)⁻¹) (θ • (LinearMap.id : Schrodinger 2 K →ₗ[K] _)) :=
      IsDeltaDerivation.smul_id_of_two_mul_eq_one (mul_inv_cancel₀ two_ne_zero) θ
    have hre : IsDeltaDerivation ((2 : K)⁻¹) (β • reMap K) :=
      (isDeltaDerivation_reMap K ((2 : K)⁻¹)).smul β
    exact hid.add hre

/-- Coordinate characterization of `2⁻¹`-derivations on `Schrodinger 2 K` on the nine canonical
basis elements over a characteristic-zero field `K`. -/
theorem isDeltaDerivation_fin_two_iff_coords {K : Type*} [Field K] [CharZero K]
    {φ : Schrodinger 2 K →ₗ[K] Schrodinger 2 K} :
    IsDeltaDerivation ((2 : K)⁻¹) φ ↔
      ∃ θ β : K,
        φ eEl = θ • eEl ∧
        φ fEl = θ • fEl ∧
        φ hEl = θ • hEl ∧
        (∀ i : Fin 2, φ (xEl i) = θ • xEl i) ∧
        (∀ i : Fin 2, φ (yEl i) = θ • yEl i) ∧
        φ zEl = θ • zEl ∧
        φ (sEl 0 1) = θ • sEl 0 1 + β • zEl := by
  rw [isDeltaDerivation_fin_two_iff]
  constructor
  · rintro ⟨θ, β, rfl⟩
    refine ⟨θ, β, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · simp
    · intro i; simp
    · intro i; simp
    · simp
    · simp
  · rintro ⟨θ, β, he, hf, hh, hx, hy, hz, hs⟩
    let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
    refine ⟨θ, β, (schrodingerBasis 2 K).ext fun idx => ?_⟩
    cases idx with
    | e => simpa using he
    | f => simpa using hf
    | h => simpa using hh
    | z => simpa using hz
    | x i => simpa using hx i
    | y i => simpa using hy i
    | s p =>
      have hp0 : p.1.1 = 0 :=
        Fin.ext (by have hlt := p.2; change p.1.1.val < p.1.2.val at hlt; omega)
      have hp1 : p.1.2 = 1 :=
        Fin.ext (by have hlt := p.2; change p.1.1.val < p.1.2.val at hlt; omega)
      simpa [hp0, hp1] using hs

/-- The `2⁻¹`-derivation submodule of `Schrodinger 2 K` is spanned by `LinearMap.id` and
`reMap K`. -/
theorem halfDeriv_submodule_fin_two (K : Type*) [Field K] [CharZero K] :
    deltaDerivationSubmodule K (Schrodinger 2 K) (2⁻¹) =
      Submodule.span K
        {(LinearMap.id : Schrodinger 2 K →ₗ[K] Schrodinger 2 K), reMap K} := by
  apply le_antisymm
  · intro φ hφ
    rw [mem_deltaDerivationSubmodule_iff, isDeltaDerivation_fin_two_iff] at hφ
    obtain ⟨θ, β, hφ⟩ := hφ
    rw [hφ]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  · rw [Submodule.span_le]
    rintro φ (rfl | rfl)
    · rw [SetLike.mem_coe, mem_deltaDerivationSubmodule_iff, isDeltaDerivation_fin_two_iff]
      exact ⟨1, 0, by simp⟩
    · rw [SetLike.mem_coe, mem_deltaDerivationSubmodule_iff, isDeltaDerivation_fin_two_iff]
      exact ⟨0, 1, by simp⟩

/-- Unified classification of `2⁻¹`-derivations on `Schrodinger n K` for `1 ≤ n` over a
characteristic-zero field `K`: scalar multiples of `LinearMap.id` when `n ≠ 2`, and
`θ • LinearMap.id + β • reMap K` when `n = 2`. -/
theorem halfDeriv_classification {n : ℕ} (hn : 1 ≤ n) {K : Type*} [Field K] [CharZero K]
    (φ : Schrodinger n K →ₗ[K] Schrodinger n K) :
    IsDeltaDerivation ((2 : K)⁻¹) φ ↔
      if h2 : n = 2 then
        ∃ θ β : K, φ = θ • LinearMap.id +
          β • cast (congrArg (fun m => Schrodinger m K →ₗ[K] Schrodinger m K) h2.symm)
            (reMap K)
      else ∃ θ : K, φ = θ • LinearMap.id := by
  by_cases h2 : n = 2
  · subst h2
    simpa only [↓reduceDIte, cast_eq] using isDeltaDerivation_fin_two_iff
  · simpa only [h2, ↓reduceDIte] using isDeltaDerivation_of_ne_two_iff hn h2

/-- Unified span description of `deltaDerivationSubmodule K (Schrodinger n K) (2⁻¹)` for all
`1 ≤ n` over a characteristic-zero field `K`. -/
theorem halfDeriv_submodule_eq_span {n : ℕ} (hn : 1 ≤ n) (K : Type*) [Field K] [CharZero K] :
    deltaDerivationSubmodule K (Schrodinger n K) (2⁻¹) =
      if h2 : n = 2 then
        Submodule.span K
          {(LinearMap.id : Schrodinger n K →ₗ[K] Schrodinger n K),
           cast (congrArg (fun m => Schrodinger m K →ₗ[K] Schrodinger m K) h2.symm) (reMap K)}
      else Submodule.span K {(LinearMap.id : Schrodinger n K →ₗ[K] Schrodinger n K)} := by
  by_cases h2 : n = 2
  · subst h2
    simpa only [↓reduceDIte, cast_eq] using halfDeriv_submodule_fin_two K
  · simp only [h2, ↓reduceDIte]
    exact halfDeriv_submodule_of_ne_two hn h2 K

/-- Dimension of the `2⁻¹`-derivation space of `Schrodinger n K` (`1 ≤ n`, `n ≠ 2`) is `1`. -/
theorem finrank_halfDerivSubmodule_of_ne_two {n : ℕ} (hn : 1 ≤ n) (hn2 : n ≠ 2)
    (K : Type*) [Field K] [CharZero K] :
    Module.finrank K (deltaDerivationSubmodule K (Schrodinger n K) (2⁻¹)) = 1 := by
  rw [halfDeriv_submodule_of_ne_two hn hn2 K]
  refine finrank_span_singleton ?_
  intro h0
  have he := LinearMap.congr_fun h0 (eEl : Schrodinger n K)
  rw [LinearMap.id_apply, LinearMap.zero_apply] at he
  exact eEl_ne_zero he

/-- Dimension of the `2⁻¹`-derivation space of `Schrodinger 2 K` is `2`. -/
theorem finrank_halfDerivSubmodule_two (K : Type*) [Field K] [CharZero K] :
    Module.finrank K (deltaDerivationSubmodule K (Schrodinger 2 K) (2⁻¹)) = 2 := by
  rw [halfDeriv_submodule_fin_two K]
  let b : Fin 2 → (Schrodinger 2 K →ₗ[K] Schrodinger 2 K) := ![LinearMap.id, reMap K]
  have hrange : Set.range b =
      {(LinearMap.id : Schrodinger 2 K →ₗ[K] Schrodinger 2 K), reMap K} := by
    ext φ
    simp only [Set.mem_range, Fin.exists_fin_two, b, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hli : LinearIndependent K b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have he := congrArg (fun f : Schrodinger 2 K →ₗ[K] Schrodinger 2 K => eCoeff (f eEl)) hc
    simp only [Fin.sum_univ_two, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.zero_apply, map_add, map_smul, smul_eq_mul, map_zero, b,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      LinearMap.id_apply, eCoeff_eEl, mul_one, reMap_eEl, map_zero, mul_zero, add_zero] at he
    have hs := congrArg (fun f : Schrodinger 2 K →ₗ[K] Schrodinger 2 K => zCoeff (f (sEl 0 1))) hc
    simp only [Fin.sum_univ_two, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.zero_apply, map_add, map_smul, smul_eq_mul, map_zero, b,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      LinearMap.id_apply, zCoeff_sEl, mul_zero, zero_add, reMap_sEl_zero_one,
      zCoeff_zEl, mul_one, he] at hs
    fin_cases i
    · exact he
    · exact hs
  rw [← hrange]
  simpa using finrank_span_eq_card hli

/-- For all `1 ≤ n` over a characteristic-zero field `K`, the dimension of the `2⁻¹`-derivation
space of `Schrodinger n K` equals `2` if `n = 2` and `1` otherwise. -/
theorem finrank_halfDerivSubmodule {n : ℕ} (hn : 1 ≤ n) (K : Type*) [Field K] [CharZero K] :
    Module.finrank K (deltaDerivationSubmodule K (Schrodinger n K) (2⁻¹)) =
      if n = 2 then 2 else 1 := by
  by_cases h2 : n = 2
  · subst h2
    simpa only [↓reduceIte] using finrank_halfDerivSubmodule_two K
  · simp only [h2, ↓reduceIte]
    exact finrank_halfDerivSubmodule_of_ne_two hn h2 K

end HalfDerivClassification

/-! ### 2. Transposed Poisson structures on `Schrodinger n K` -/

section TransposedPoissonNeTwo

/-- For `1 ≤ n` and `n ≠ 2`, every transposed Poisson multiplication on `Schrodinger n K` over a
characteristic-zero field `K` is identically zero. -/
theorem transposedPoissonMul_eq_zero_of_ne_two {n : ℕ} (hn : 1 ≤ n) (hn2 : n ≠ 2)
    {K : Type*} [Field K] [CharZero K]
    {mul : Schrodinger n K →ₗ[K] Schrodinger n K →ₗ[K] Schrodinger n K}
    (hmul : IsTransposedPoissonMul mul) :
    mul = 0 :=
  hmul.eq_zero_of_nonabelian_of_forall_isDeltaDerivation_eq_smul_id two_ne_zero
    ⟨eEl, fEl, by rw [lie_eEl_fEl]; exact hEl_ne_zero⟩
    fun _ hφ => halfDeriv_eq_smul_id_of_ne_two hn hn2 hφ

/-- For `1 ≤ n` and `n ≠ 2`, `Schrodinger n K` admits no nontrivial transposed Poisson algebra
structure (`IsTransposedPoissonAlgebra`). -/
theorem not_isTransposedPoissonAlgebra_of_ne_two {n : ℕ} (hn : 1 ≤ n) (hn2 : n ≠ 2)
    {K : Type*} [Field K] [CharZero K]
    (mul : Schrodinger n K →ₗ[K] Schrodinger n K →ₗ[K] Schrodinger n K) :
    ¬ IsTransposedPoissonAlgebra mul :=
  fun h => h.mul_ne_zero (transposedPoissonMul_eq_zero_of_ne_two hn hn2 h.isTransposedPoissonMul)

end TransposedPoissonNeTwo

section CanonicalTransposedMul

/-- The canonical nontrivial transposed Poisson multiplication on `Schrodinger 2 R`, defined by
`(u, v) ↦ (u.right.2.val 0 1 * v.right.2.val 0 1) • zEl` (so `s_{01} · s_{01} = z` and all other
basis products vanish). -/
def canonicalTransposedMul (R : Type*) [CommRing R] :
    Schrodinger 2 R →ₗ[R] Schrodinger 2 R →ₗ[R] Schrodinger 2 R :=
  LinearMap.mk₂ R
    (fun u v => (u.right.2.val 0 1 * v.right.2.val 0 1) • zEl)
    (fun _ _ _ => by simp [add_mul, add_smul])
    (fun _ _ _ => by simp [mul_assoc, mul_smul])
    (fun _ _ _ => by simp [mul_add, add_smul])
    (fun _ _ _ => by simp [mul_left_comm, mul_smul])

/-- Definitional unfolding of `canonicalTransposedMul`. -/
theorem canonicalTransposedMul_def (R : Type*) [CommRing R] :
    canonicalTransposedMul R =
      LinearMap.mk₂ R
        (fun u v => (u.right.2.val 0 1 * v.right.2.val 0 1) • zEl)
        (fun _ _ _ => by simp [add_mul, add_smul])
        (fun _ _ _ => by simp [mul_assoc, mul_smul])
        (fun _ _ _ => by simp [mul_add, add_smul])
        (fun _ _ _ => by simp [mul_left_comm, mul_smul]) := by
  rfl

/-- Pointwise evaluation of `canonicalTransposedMul`. -/
theorem canonicalTransposedMul_apply (R : Type*) [CommRing R] (u v : Schrodinger 2 R) :
    canonicalTransposedMul R u v = (u.right.2.val 0 1 * v.right.2.val 0 1) • zEl := by
  rfl

/-- Coordinate formula for `canonicalTransposedMul` via `sCoeff 0 1`. -/
theorem canonicalTransposedMul_eq_sCoeff (R : Type*) [CommRing R] (u v : Schrodinger 2 R) :
    canonicalTransposedMul R u v = (sCoeff 0 1 u * sCoeff 0 1 v) • zEl := by
  rw [canonicalTransposedMul_apply, sCoeff_apply, sCoeff_apply]

section CanonicalEval

variable (R : Type*) [CommRing R]

@[simp] theorem canonicalTransposedMul_sEl_zero_one :
    canonicalTransposedMul R (sEl 0 1) (sEl 0 1) = zEl := by
  simp [canonicalTransposedMul_apply, sEl_def]

@[simp] theorem canonicalTransposedMul_sEl_one_zero :
    canonicalTransposedMul R (sEl 1 0) (sEl 1 0) = zEl := by
  simp [canonicalTransposedMul_apply, sEl_def]

@[simp] theorem canonicalTransposedMul_eEl_left (v : Schrodinger 2 R) :
    canonicalTransposedMul R eEl v = 0 := by simp [canonicalTransposedMul_apply, eEl_def]
@[simp] theorem canonicalTransposedMul_eEl_right (u : Schrodinger 2 R) :
    canonicalTransposedMul R u eEl = 0 := by simp [canonicalTransposedMul_apply, eEl_def]
@[simp] theorem canonicalTransposedMul_fEl_left (v : Schrodinger 2 R) :
    canonicalTransposedMul R fEl v = 0 := by simp [canonicalTransposedMul_apply, fEl_def]
@[simp] theorem canonicalTransposedMul_fEl_right (u : Schrodinger 2 R) :
    canonicalTransposedMul R u fEl = 0 := by simp [canonicalTransposedMul_apply, fEl_def]
@[simp] theorem canonicalTransposedMul_hEl_left (v : Schrodinger 2 R) :
    canonicalTransposedMul R hEl v = 0 := by simp [canonicalTransposedMul_apply, hEl_def]
@[simp] theorem canonicalTransposedMul_hEl_right (u : Schrodinger 2 R) :
    canonicalTransposedMul R u hEl = 0 := by simp [canonicalTransposedMul_apply, hEl_def]
@[simp] theorem canonicalTransposedMul_zEl_left (v : Schrodinger 2 R) :
    canonicalTransposedMul R zEl v = 0 := by simp [canonicalTransposedMul_apply, zEl_def]
@[simp] theorem canonicalTransposedMul_zEl_right (u : Schrodinger 2 R) :
    canonicalTransposedMul R u zEl = 0 := by simp [canonicalTransposedMul_apply, zEl_def]
@[simp] theorem canonicalTransposedMul_xEl_left (i : Fin 2) (v : Schrodinger 2 R) :
    canonicalTransposedMul R (xEl i) v = 0 := by simp [canonicalTransposedMul_apply, xEl_def]
@[simp] theorem canonicalTransposedMul_xEl_right (i : Fin 2) (u : Schrodinger 2 R) :
    canonicalTransposedMul R u (xEl i) = 0 := by simp [canonicalTransposedMul_apply, xEl_def]
@[simp] theorem canonicalTransposedMul_yEl_left (i : Fin 2) (v : Schrodinger 2 R) :
    canonicalTransposedMul R (yEl i) v = 0 := by simp [canonicalTransposedMul_apply, yEl_def]
@[simp] theorem canonicalTransposedMul_yEl_right (i : Fin 2) (u : Schrodinger 2 R) :
    canonicalTransposedMul R u (yEl i) = 0 := by simp [canonicalTransposedMul_apply, yEl_def]

end CanonicalEval

private lemma right_snd_lie_zero_one_eq_zero {R : Type*} [CommRing R] [Invertible (2 : R)]
    (u v : Schrodinger 2 R) : ⁅u, v⁆.right.2.val 0 1 = 0 := by
  have hdiag : ∀ C : Orthogonal.so (Fin 2) R, ∀ i : Fin 2, C.val i i = 0 := fun C i => by
    have hs := sCoeff_self_eq_zero i (SemiDirectSum.inr (schrodingerAction 2 R) (0, C))
    simpa [sCoeff_apply] using hs
  have hbr : (⁅u.right.2, v.right.2⁆ : Orthogonal.so (Fin 2) R).val =
      u.right.2.val * v.right.2.val - v.right.2.val * u.right.2.val := by rfl
  change ⁅u.right.2, v.right.2⁆.val 0 1 = 0
  rw [hbr, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.sum_univ_two, hdiag u.right.2 0, hdiag u.right.2 1, hdiag v.right.2 0,
    hdiag v.right.2 1]
  ring

/-- `canonicalTransposedMul R` satisfies `IsTransposedPoissonMul` over any commutative ring `R`
in which `2` is invertible. -/
theorem isTransposedPoissonMul_canonicalTransposedMul (R : Type*) [CommRing R]
    [Invertible (2 : R)] :
    IsTransposedPoissonMul (canonicalTransposedMul R) := by
  refine ⟨fun u v => ?_, fun u v w => ?_, fun u v w => ?_⟩
  · simp only [canonicalTransposedMul_apply, mul_comm]
  · simp only [canonicalTransposedMul_apply, SemiDirectSum.smul_eq_mk, Prod.smul_snd,
      SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, zEl_def, SemiDirectSum.inl_eq_mk,
      Prod.snd_zero, ZeroMemClass.coe_zero, Matrix.zero_apply, mul_zero, zero_mul, zero_smul]
  · simp only [canonicalTransposedMul_apply, right_snd_lie_zero_one_eq_zero, mul_zero,
      zero_smul, smul_lie, zEl_lie, lie_smul, lie_zEl, smul_zero, add_zero]

/-- `canonicalTransposedMul R` defines a nontrivial transposed Poisson algebra structure
(`IsTransposedPoissonAlgebra`) on `Schrodinger 2 R` whenever `R` is nontrivial and `2` is
invertible. -/
theorem isTransposedPoissonAlgebra_canonicalTransposedMul (R : Type*) [CommRing R]
    [Invertible (2 : R)] [Nontrivial R] :
    IsTransposedPoissonAlgebra (canonicalTransposedMul R) := by
  refine ⟨?_, ⟨eEl, fEl, by rw [lie_eEl_fEl]; exact hEl_ne_zero⟩,
    isTransposedPoissonMul_canonicalTransposedMul R⟩
  intro h0
  have hz := LinearMap.congr_fun (LinearMap.congr_fun h0 (sEl 0 1)) (sEl 0 1)
  simp only [canonicalTransposedMul_sEl_zero_one, LinearMap.zero_apply] at hz
  exact zEl_ne_zero hz

/-- Complex specialization of `isTransposedPoissonAlgebra_canonicalTransposedMul`. -/
theorem isTransposedPoissonAlgebra_canonicalTransposedMul_complex :
    IsTransposedPoissonAlgebra (canonicalTransposedMul ℂ) := by
  let : Invertible (2 : ℂ) := invertibleOfNonzero two_ne_zero
  exact isTransposedPoissonAlgebra_canonicalTransposedMul ℂ

/-- Over a characteristic-zero field `K`, a bilinear multiplication `mul` on `Schrodinger 2 K`
satisfies `IsTransposedPoissonMul` iff `mul = γ • canonicalTransposedMul K` for some `γ : K`. -/
theorem isTransposedPoissonMul_fin_two_iff {K : Type*} [Field K] [CharZero K]
    {mul : Schrodinger 2 K →ₗ[K] Schrodinger 2 K →ₗ[K] Schrodinger 2 K} :
    IsTransposedPoissonMul mul ↔ ∃ γ : K, mul = γ • canonicalTransposedMul K := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  constructor
  · intro hmul
    have hmul_deriv : ∀ u : Schrodinger 2 K, ∃ θ β : K,
        mul u = θ • LinearMap.id + β • reMap K := fun u =>
      isDeltaDerivation_fin_two_iff.mp
        (hmul.isDeltaDerivation_mulLeft (mul_inv_cancel₀ two_ne_zero) u)
    obtain ⟨θe, βe, he_eq⟩ := hmul_deriv eEl
    obtain ⟨θf, βf, hf_eq⟩ := hmul_deriv fEl
    have hcomm_ef := congrArg fCoeff (hmul.mul_comm eEl fEl)
    have hfe : mul fEl eEl = θf • eEl := by
      rw [hf_eq]
      simp
    have hef : mul eEl fEl = θe • fEl := by
      rw [he_eq]
      simp
    rw [hef, hfe] at hcomm_ef
    simp only [map_smul, fCoeff_fEl, fCoeff_eEl, smul_eq_mul, mul_one, mul_zero] at hcomm_ef
    have he_re : mul eEl = βe • reMap K := by
      rw [he_eq, hcomm_ef, zero_smul, zero_add]
    have hform : ∀ u : Schrodinger 2 K, ∃ β : K, mul u = β • reMap K := by
      intro u
      obtain ⟨θu, βu, hu_eq⟩ := hmul_deriv u
      have hu_e : mul u eEl = θu • eEl := by
        rw [hu_eq]
        simp
      have he_u : mul eEl u = (βe * u.right.2.val 0 1) • zEl := by
        rw [he_re, LinearMap.smul_apply, reMap_apply, smul_smul]
      have hcomm_ue := congrArg eCoeff (hmul.mul_comm u eEl)
      rw [hu_e, he_u] at hcomm_ue
      simp only [map_smul, eCoeff_eEl, eCoeff_zEl, smul_eq_mul, mul_one, mul_zero] at hcomm_ue
      exact ⟨βu, by rw [hu_eq, hcomm_ue, zero_smul, zero_add]⟩
    refine ⟨zCoeff (mul (sEl 0 1) (sEl 0 1)), ?_⟩
    refine (schrodingerBasis 2 K).ext fun idx₁ => (schrodingerBasis 2 K).ext fun idx₂ => ?_
    have hkill_left : ∀ u v : Schrodinger 2 K, reMap K u = 0 → mul u v = 0 := by
      intro u v hre
      obtain ⟨βv, hv_eq⟩ := hform v
      rw [hmul.mul_comm u v, hv_eq, LinearMap.smul_apply, hre, smul_zero]
    have hkill_right : ∀ u v : Schrodinger 2 K, reMap K v = 0 → mul u v = 0 := by
      intro u v hre
      obtain ⟨βu, hu_eq⟩ := hform u
      rw [hu_eq, LinearMap.smul_apply, hre, smul_zero]
    cases idx₁ with
    | e => simp [hkill_left eEl _ (reMap_eEl K)]
    | f => simp [hkill_left fEl _ (reMap_fEl K)]
    | h => simp [hkill_left hEl _ (reMap_hEl K)]
    | z => simp [hkill_left zEl _ (reMap_zEl K)]
    | x i => simp [hkill_left (xEl i) _ (reMap_xEl K i)]
    | y i => simp [hkill_left (yEl i) _ (reMap_yEl K i)]
    | s p₁ =>
      have hp10 : p₁.1.1 = 0 :=
        Fin.ext (by have hlt := p₁.2; change p₁.1.1.val < p₁.1.2.val at hlt; omega)
      have hp11 : p₁.1.2 = 1 :=
        Fin.ext (by have hlt := p₁.2; change p₁.1.1.val < p₁.1.2.val at hlt; omega)
      simp only [schrodingerBasis_s, hp10, hp11]
      cases idx₂ with
      | e => simp [hkill_right _ eEl (reMap_eEl K)]
      | f => simp [hkill_right _ fEl (reMap_fEl K)]
      | h => simp [hkill_right _ hEl (reMap_hEl K)]
      | z => simp [hkill_right _ zEl (reMap_zEl K)]
      | x i => simp [hkill_right _ (xEl i) (reMap_xEl K i)]
      | y i => simp [hkill_right _ (yEl i) (reMap_yEl K i)]
      | s p₂ =>
        have hp20 : p₂.1.1 = 0 :=
          Fin.ext (by have hlt := p₂.2; change p₂.1.1.val < p₂.1.2.val at hlt; omega)
        have hp21 : p₂.1.2 = 1 :=
          Fin.ext (by have hlt := p₂.2; change p₂.1.1.val < p₂.1.2.val at hlt; omega)
        simp only [schrodingerBasis_s, hp20, hp21, LinearMap.smul_apply,
          canonicalTransposedMul_sEl_zero_one]
        obtain ⟨βs, hs_eq⟩ := hform (sEl 0 1)
        have hss : mul (sEl 0 1) (sEl 0 1) = βs • zEl := by
          rw [hs_eq, LinearMap.smul_apply, reMap_sEl_zero_one]
        have hz : zCoeff (mul (sEl 0 1) (sEl 0 1)) = βs := by
          rw [hss, map_smul, zCoeff_zEl, smul_eq_mul, mul_one]
        rw [hz, hss]
  · rintro ⟨γ, rfl⟩
    exact (isTransposedPoissonMul_canonicalTransposedMul K).smul γ

end CanonicalTransposedMul

section RescalingAndUniqueness

private def heisenbergRescale {n : ℕ} {R : Type*} [CommRing R] (α : Rˣ)
    (X : Heisenberg n R) : Heisenberg n R :=
  LieAlgebra.Heisenberg.of
    ((α : R) • fun j => X.val (Sum.inl ()) (Sum.inr (Sum.inl j)))
    ((α : R) • fun i => X.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr ())))
    (((α : R) * (α : R)) * X.val (Sum.inl ()) (Sum.inr (Sum.inr ())))

private lemma heisenbergRescale_add {n : ℕ} {R : Type*} [CommRing R] (α : Rˣ)
    (X Y : Heisenberg n R) :
    heisenbergRescale α (X + Y) = heisenbergRescale α X + heisenbergRescale α Y := by
  refine LieAlgebra.Heisenberg.ext (fun j => ?_) (fun i => ?_) ?_
  · simp [heisenbergRescale, mul_add]
  · simp [heisenbergRescale, mul_add]
  · simp [heisenbergRescale, mul_add]

private lemma heisenbergRescale_sub {n : ℕ} {R : Type*} [CommRing R] (α : Rˣ)
    (X Y : Heisenberg n R) :
    heisenbergRescale α (X - Y) = heisenbergRescale α X - heisenbergRescale α Y := by
  refine LieAlgebra.Heisenberg.ext (fun j => ?_) (fun i => ?_) ?_
  · simp [heisenbergRescale, mul_sub]
  · simp [heisenbergRescale, mul_sub]
  · simp [heisenbergRescale, mul_sub]

private lemma heisenbergRescale_smul {n : ℕ} {R : Type*} [CommRing R] (α : Rˣ) (r : R)
    (X : Heisenberg n R) :
    heisenbergRescale α (r • X) = r • heisenbergRescale α X := by
  refine LieAlgebra.Heisenberg.ext (fun j => ?_) (fun i => ?_) ?_
  · simp [heisenbergRescale, mul_left_comm]
  · simp [heisenbergRescale, mul_left_comm]
  · simp [heisenbergRescale, mul_left_comm]

private lemma heisenbergRescale_mul_inv {n : ℕ} {R : Type*} [CommRing R] (α β : Rˣ)
    (hαβ : α * β = 1) (X : Heisenberg n R) :
    heisenbergRescale α (heisenbergRescale β X) = X := by
  have h1 : (α : R) * (β : R) = 1 := by simpa [Units.val_mul] using congrArg Units.val hαβ
  refine LieAlgebra.Heisenberg.ext (fun j => ?_) (fun i => ?_) ?_
  · simp only [heisenbergRescale, LieAlgebra.Heisenberg.val_of_inl_inr_inl, Pi.smul_apply,
      smul_eq_mul]
    rw [← mul_assoc, h1, one_mul]
  · simp only [heisenbergRescale, LieAlgebra.Heisenberg.val_of_inr_inl_inr_inr, Pi.smul_apply,
      smul_eq_mul]
    rw [← mul_assoc, h1, one_mul]
  · simp only [heisenbergRescale, LieAlgebra.Heisenberg.val_of_inl_inr_inr]
    calc ((α : R) * (α : R)) * (((β : R) * (β : R)) *
          X.val (Sum.inl ()) (Sum.inr (Sum.inr ())))
      _ = (((α : R) * (β : R)) * ((α : R) * (β : R))) *
            X.val (Sum.inl ()) (Sum.inr (Sum.inr ())) := by ring
      _ = X.val (Sum.inl ()) (Sum.inr (Sum.inr ())) := by rw [h1, one_mul, one_mul]

private lemma heisenbergRescale_lie {n : ℕ} {R : Type*} [CommRing R] (α : Rˣ)
    (X Y : Heisenberg n R) :
    heisenbergRescale α ⁅X, Y⁆ = ⁅heisenbergRescale α X, heisenbergRescale α Y⁆ := by
  conv_lhs =>
    rw [LieAlgebra.Heisenberg.eq_of X, LieAlgebra.Heisenberg.eq_of Y,
      LieAlgebra.Heisenberg.lie_of]
  conv_rhs =>
    rw [LieAlgebra.Heisenberg.eq_of X, LieAlgebra.Heisenberg.eq_of Y]
    simp only [heisenbergRescale, LieAlgebra.Heisenberg.val_of_inl_inr_inl,
      LieAlgebra.Heisenberg.val_of_inr_inl_inr_inr, LieAlgebra.Heisenberg.val_of_inl_inr_inr]
    rw [LieAlgebra.Heisenberg.lie_of]
  simp only [heisenbergRescale, LieAlgebra.Heisenberg.val_of_inl_inr_inl,
    LieAlgebra.Heisenberg.val_of_inr_inl_inr_inr, LieAlgebra.Heisenberg.val_of_inl_inr_inr,
    Pi.zero_apply]
  congr 1
  · ext j; simp
  · ext i; simp
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

private lemma heisenbergRescale_schrodingerAction {n : ℕ} {R : Type*} [CommRing R] (α : Rˣ)
    (p : SpecialLinear.sl (Fin 2) R × Orthogonal.so (Fin n) R) (X : Heisenberg n R) :
    heisenbergRescale α (schrodingerAction n R p X) =
      schrodingerAction n R p (heisenbergRescale α X) := by
  conv_lhs => rw [LieAlgebra.Heisenberg.eq_of X, schrodingerAction_apply_of]
  conv_rhs =>
    rw [LieAlgebra.Heisenberg.eq_of X]
    simp only [heisenbergRescale, LieAlgebra.Heisenberg.val_of_inl_inr_inl,
      LieAlgebra.Heisenberg.val_of_inr_inl_inr_inr, LieAlgebra.Heisenberg.val_of_inl_inr_inr]
    rw [schrodingerAction_apply_of]
  simp only [heisenbergRescale, LieAlgebra.Heisenberg.val_of_inl_inr_inl,
    LieAlgebra.Heisenberg.val_of_inr_inl_inr_inr, LieAlgebra.Heisenberg.val_of_inl_inr_inr,
    mul_zero]
  congr 1 <;>
  · simp only [smul_add, smul_comm (α : R), Matrix.mulVec_smul]

/-- The Lie algebra rescaling automorphism of `Schrodinger n R` attached to a unit `α : Rˣ`,
scaling `x_i ↦ α x_i`, `y_i ↦ α y_i`, `z ↦ α^2 z`, and fixing `sl₂ × soₙ` pointwise. -/
def rescaleAut {n : ℕ} {R : Type*} [CommRing R] (α : Rˣ) :
    Schrodinger n R ≃ₗ⁅R⁆ Schrodinger n R where
  toFun u :=
    ⟨LieAlgebra.Heisenberg.of
      ((α : R) • fun j => u.left.val (Sum.inl ()) (Sum.inr (Sum.inl j)))
      ((α : R) • fun i => u.left.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr ())))
      (((α : R) * (α : R)) * u.left.val (Sum.inl ()) (Sum.inr (Sum.inr ()))),
     u.right⟩
  map_add' u v := by
    apply SemiDirectSum.ext
    · exact heisenbergRescale_add α u.left v.left
    · rfl
  map_smul' r u := by
    apply SemiDirectSum.ext
    · exact heisenbergRescale_smul α r u.left
    · rfl
  map_lie' {u v} := by
    apply SemiDirectSum.ext
    · change heisenbergRescale α
          (⁅u.left, v.left⁆ + schrodingerAction n R u.right v.left -
            schrodingerAction n R v.right u.left) =
        ⁅heisenbergRescale α u.left, heisenbergRescale α v.left⁆ +
          schrodingerAction n R u.right (heisenbergRescale α v.left) -
          schrodingerAction n R v.right (heisenbergRescale α u.left)
      rw [heisenbergRescale_sub, heisenbergRescale_add, heisenbergRescale_lie,
        heisenbergRescale_schrodingerAction, heisenbergRescale_schrodingerAction]
    · rfl
  invFun u :=
    ⟨LieAlgebra.Heisenberg.of
      ((α⁻¹ : Rˣ) • fun j => u.left.val (Sum.inl ()) (Sum.inr (Sum.inl j)))
      ((α⁻¹ : Rˣ) • fun i => u.left.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr ())))
      ((((α⁻¹ : Rˣ) : R) * ((α⁻¹ : Rˣ) : R)) *
        u.left.val (Sum.inl ()) (Sum.inr (Sum.inr ()))),
     u.right⟩
  left_inv u := by
    apply SemiDirectSum.ext
    · exact heisenbergRescale_mul_inv α⁻¹ α (inv_mul_cancel α) u.left
    · rfl
  right_inv u := by
    apply SemiDirectSum.ext
    · exact heisenbergRescale_mul_inv α α⁻¹ (mul_inv_cancel α) u.left
    · rfl

/-- Left-factor projection of `rescaleAut α u`. -/
theorem rescaleAut_apply_left {n : ℕ} {R : Type*} [CommRing R] (α : Rˣ)
    (u : Schrodinger n R) :
    (rescaleAut α u).left =
      LieAlgebra.Heisenberg.of
        ((α : R) • fun j => u.left.val (Sum.inl ()) (Sum.inr (Sum.inl j)))
        ((α : R) • fun i => u.left.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr ())))
        (((α : R) * (α : R)) * u.left.val (Sum.inl ()) (Sum.inr (Sum.inr ()))) := by
  rfl

/-- Right-factor projection of `rescaleAut α u` onto the `sl₂ × soₙ` factor. -/
theorem rescaleAut_apply_right {n : ℕ} {R : Type*} [CommRing R] (α : Rˣ)
    (u : Schrodinger n R) : (rescaleAut α u).right = u.right := by
  rfl

/-- Coordinate effect of `rescaleAut α` on `zCoeff`. -/
@[simp]
theorem rescaleAut_zCoeff {n : ℕ} {R : Type*} [CommRing R] (α : Rˣ)
    (u : Schrodinger n R) :
    zCoeff (rescaleAut α u) = ((α : R) * (α : R)) * zCoeff u := by
  rw [zCoeff_apply, rescaleAut_apply_left, LieAlgebra.Heisenberg.val_of_inl_inr_inr, zCoeff_apply]

/-- Inverse of `rescaleAut α` is `rescaleAut α⁻¹`. -/
@[simp]
theorem rescaleAut_symm {n : ℕ} {R : Type*} [CommRing R] (α : Rˣ) :
    (rescaleAut (n := n) α).symm = rescaleAut α⁻¹ := by
  refine LieEquiv.ext fun _ => SemiDirectSum.ext (by rfl) (by rfl)

section RescaleAutEval

variable {n : ℕ} {R : Type*} [CommRing R] (α : Rˣ)

@[simp]
theorem rescaleAut_eEl : rescaleAut α (eEl : Schrodinger n R) = eEl := by
  apply SemiDirectSum.ext
  · rw [rescaleAut_apply_left]
    refine LieAlgebra.Heisenberg.ext (fun _ => ?_) (fun _ => ?_) ?_ <;> simp [eEl_def]
  · rw [rescaleAut_apply_right]

@[simp]
theorem rescaleAut_fEl : rescaleAut α (fEl : Schrodinger n R) = fEl := by
  apply SemiDirectSum.ext
  · rw [rescaleAut_apply_left]
    refine LieAlgebra.Heisenberg.ext (fun _ => ?_) (fun _ => ?_) ?_ <;> simp [fEl_def]
  · rw [rescaleAut_apply_right]

@[simp]
theorem rescaleAut_hEl : rescaleAut α (hEl : Schrodinger n R) = hEl := by
  apply SemiDirectSum.ext
  · rw [rescaleAut_apply_left]
    refine LieAlgebra.Heisenberg.ext (fun _ => ?_) (fun _ => ?_) ?_ <;> simp [hEl_def]
  · rw [rescaleAut_apply_right]

@[simp]
theorem rescaleAut_zEl : rescaleAut α (zEl : Schrodinger n R) = ((α : R) * (α : R)) • zEl := by
  apply SemiDirectSum.ext
  · rw [rescaleAut_apply_left]
    refine LieAlgebra.Heisenberg.ext (fun _ => ?_) (fun _ => ?_) ?_ <;>
      simp [zEl_def, zGen_def]
  · rw [rescaleAut_apply_right]; simp [zEl_def]

@[simp]
theorem rescaleAut_xEl (i : Fin n) : rescaleAut α (xEl i : Schrodinger n R) = (α : R) • xEl i := by
  apply SemiDirectSum.ext
  · rw [rescaleAut_apply_left]
    refine LieAlgebra.Heisenberg.ext (fun _ => ?_) (fun _ => ?_) ?_ <;>
      simp [xEl_def, xGen_def]
  · rw [rescaleAut_apply_right]; simp [xEl_def]

@[simp]
theorem rescaleAut_yEl (i : Fin n) : rescaleAut α (yEl i : Schrodinger n R) = (α : R) • yEl i := by
  apply SemiDirectSum.ext
  · rw [rescaleAut_apply_left]
    refine LieAlgebra.Heisenberg.ext (fun _ => ?_) (fun _ => ?_) ?_ <;>
      simp [yEl_def, yGen_def]
  · rw [rescaleAut_apply_right]; simp [yEl_def]

@[simp]
theorem rescaleAut_sEl (j k : Fin n) : rescaleAut α (sEl j k : Schrodinger n R) = sEl j k := by
  apply SemiDirectSum.ext
  · rw [rescaleAut_apply_left]
    refine LieAlgebra.Heisenberg.ext (fun _ => ?_) (fun _ => ?_) ?_ <;> simp [sEl_def]
  · rw [rescaleAut_apply_right]

end RescaleAutEval

private lemma complex_exists_mul_self (c : ℂ) : ∃ a : ℂ, a * a = c := by
  let r : ℝ := Real.sqrt (c.re * c.re + c.im * c.im)
  have hr_nonneg : 0 ≤ c.re * c.re + c.im * c.im :=
    add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hr_sq : r * r = c.re * c.re + c.im * c.im := Real.mul_self_sqrt hr_nonneg
  have hre_sq : c.re * c.re ≤ r * r := by
    rw [hr_sq]
    linarith [mul_self_nonneg c.im]
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have habs : |c.re| ≤ r := by
    rw [← sq_le_sq₀ (abs_nonneg c.re) hr0, sq_abs, sq, sq]
    exact hre_sq
  have hplus : 0 ≤ (r + c.re) / 2 := by linarith [(abs_le.mp habs).1]
  have hminus : 0 ≤ (r - c.re) / 2 := by linarith [(abs_le.mp habs).2]
  let u : ℝ := Real.sqrt ((r + c.re) / 2)
  let v : ℝ := Real.sqrt ((r - c.re) / 2)
  have hu2 : u * u = (r + c.re) / 2 := Real.mul_self_sqrt hplus
  have hv2 : v * v = (r - c.re) / 2 := Real.mul_self_sqrt hminus
  have huv_sq : (2 * (u * v)) * (2 * (u * v)) = c.im * c.im := by
    calc (2 * (u * v)) * (2 * (u * v)) = 4 * ((u * u) * (v * v)) := by ring
      _ = 4 * (((r + c.re) / 2) * ((r - c.re) / 2)) := by rw [hu2, hv2]
      _ = r * r - c.re * c.re := by ring
      _ = c.im * c.im := by rw [hr_sq]; ring
  have huv : 2 * (u * v) = |c.im| := by
    have hnonneg : 0 ≤ 2 * (u * v) :=
      mul_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [← sq_eq_sq₀ hnonneg (abs_nonneg c.im), sq_abs, sq, sq, huv_sq]
  refine ⟨⟨u, if 0 ≤ c.im then v else -v⟩, Complex.ext ?_ ?_⟩
  · simp only [Complex.mul_re]
    split_ifs <;> linarith [hu2, hv2]
  · simp only [Complex.mul_im]
    split_ifs with him
    · rw [abs_of_nonneg him] at huv
      linarith
    · rw [abs_of_neg (not_le.mp him)] at huv
      linarith

/-- Over any characteristic-zero field `K` closed under square roots, every nonzero transposed
Poisson multiplication on `Schrodinger 2 K` is isomorphic (`TransposedPoissonEquiv`) to
`canonicalTransposedMul K`. -/
theorem transposedPoissonEquiv_canonicalTransposedMul {K : Type*} [Field K] [CharZero K]
    (hsq : ∀ c : K, ∃ a : K, a * a = c)
    {mul : Schrodinger 2 K →ₗ[K] Schrodinger 2 K →ₗ[K] Schrodinger 2 K}
    (hmul : IsTransposedPoissonMul mul) (hne : mul ≠ 0) :
    Nonempty (TransposedPoissonEquiv mul (canonicalTransposedMul K)) := by
  obtain ⟨γ, rfl⟩ := isTransposedPoissonMul_fin_two_iff.mp hmul
  have hγ : γ ≠ 0 := by
    rintro rfl
    exact hne (zero_smul K (canonicalTransposedMul K))
  obtain ⟨a, ha⟩ := hsq γ
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [zero_mul] at ha
    exact hγ ha.symm
  let α : Kˣ := (Units.mk0 a ha0)⁻¹
  refine ⟨⟨rescaleAut α, fun x y => ?_⟩⟩
  have hcoeff : γ * ((α : K) * (α : K)) = 1 := by
    have hα : (α : K) = a⁻¹ := rfl
    rw [hα, ← ha]
    field_simp
  simp only [LinearMap.smul_apply, canonicalTransposedMul_apply, map_smul, rescaleAut_zEl,
    rescaleAut_apply_right, smul_smul]
  congr 1
  calc γ * (x.right.2.val 0 1 * y.right.2.val 0 1) * ((α : K) * (α : K))
    _ = (γ * ((α : K) * (α : K))) * (x.right.2.val 0 1 * y.right.2.val 0 1) := by ring
    _ = x.right.2.val 0 1 * y.right.2.val 0 1 := by rw [hcoeff, one_mul]

/-- Every `IsTransposedPoissonAlgebra` structure on `Schrodinger 2 K` (over a characteristic-zero
field closed under square roots) is isomorphic to `canonicalTransposedMul K`. -/
theorem transposedPoissonEquiv_canonicalTransposedMul_of_algebra {K : Type*} [Field K] [CharZero K]
    (hsq : ∀ c : K, ∃ a : K, a * a = c)
    {mul : Schrodinger 2 K →ₗ[K] Schrodinger 2 K →ₗ[K] Schrodinger 2 K}
    (hmul : IsTransposedPoissonAlgebra mul) :
    Nonempty (TransposedPoissonEquiv mul (canonicalTransposedMul K)) :=
  transposedPoissonEquiv_canonicalTransposedMul hsq hmul.isTransposedPoissonMul hmul.mul_ne_zero

/-- Over `ℂ`, every nonzero transposed Poisson multiplication on `Schrodinger 2 ℂ` is isomorphic
(`TransposedPoissonEquiv`) to `canonicalTransposedMul ℂ`. -/
theorem transposedPoissonEquiv_canonicalTransposedMul_complex
    {mul : Schrodinger 2 ℂ →ₗ[ℂ] Schrodinger 2 ℂ →ₗ[ℂ] Schrodinger 2 ℂ}
    (hmul : IsTransposedPoissonMul mul) (hne : mul ≠ 0) :
    Nonempty (TransposedPoissonEquiv mul (canonicalTransposedMul ℂ)) :=
  transposedPoissonEquiv_canonicalTransposedMul complex_exists_mul_self hmul hne

/-- Every `IsTransposedPoissonAlgebra` structure on `Schrodinger 2 ℂ` is isomorphic to
`canonicalTransposedMul ℂ`. -/
theorem transposedPoissonEquiv_canonicalTransposedMul_algebra_complex
    {mul : Schrodinger 2 ℂ →ₗ[ℂ] Schrodinger 2 ℂ →ₗ[ℂ] Schrodinger 2 ℂ}
    (hmul : IsTransposedPoissonAlgebra mul) :
    Nonempty (TransposedPoissonEquiv mul (canonicalTransposedMul ℂ)) :=
  transposedPoissonEquiv_canonicalTransposedMul_complex hmul.isTransposedPoissonMul hmul.mul_ne_zero

/-- Over any characteristic-zero field `K` closed under square roots, a bilinear multiplication
`mul` on `Schrodinger 2 K` defines a nontrivial transposed Poisson algebra structure iff it is
isomorphic (`TransposedPoissonEquiv`) to `canonicalTransposedMul K`. -/
theorem isTransposedPoissonAlgebra_fin_two_iff_exists_equiv {K : Type*} [Field K] [CharZero K]
    (hsq : ∀ c : K, ∃ a : K, a * a = c)
    {mul : Schrodinger 2 K →ₗ[K] Schrodinger 2 K →ₗ[K] Schrodinger 2 K} :
    IsTransposedPoissonAlgebra mul ↔
      Nonempty (TransposedPoissonEquiv mul (canonicalTransposedMul K)) := by
  refine ⟨transposedPoissonEquiv_canonicalTransposedMul_of_algebra hsq, ?_⟩
  rintro ⟨e⟩
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  exact e.isTransposedPoissonAlgebra_iff.mpr (isTransposedPoissonAlgebra_canonicalTransposedMul K)

/-- Over `ℂ`, a bilinear multiplication `mul` on `Schrodinger 2 ℂ` defines a nontrivial transposed
Poisson algebra structure iff it is isomorphic (`TransposedPoissonEquiv`) to
`canonicalTransposedMul ℂ`. -/
theorem isTransposedPoissonAlgebra_fin_two_iff_exists_equiv_complex
    {mul : Schrodinger 2 ℂ →ₗ[ℂ] Schrodinger 2 ℂ →ₗ[ℂ] Schrodinger 2 ℂ} :
    IsTransposedPoissonAlgebra mul ↔
      Nonempty (TransposedPoissonEquiv mul (canonicalTransposedMul ℂ)) :=
  isTransposedPoissonAlgebra_fin_two_iff_exists_equiv complex_exists_mul_self

/-- Unified Main Theorem of Section 3: for `1 ≤ n` over a characteristic-zero field `K` closed
under square roots, `Schrodinger n K` admits no nontrivial transposed Poisson algebra structure when
`n ≠ 2`, whereas for `n = 2` the nontrivial transposed Poisson algebra structures are precisely
those isomorphic (`TransposedPoissonEquiv`) to `canonicalTransposedMul K`. -/
theorem main_transposedPoisson_classification {n : ℕ} (hn : 1 ≤ n)
    {K : Type*} [Field K] [CharZero K] (hsq : ∀ c : K, ∃ a : K, a * a = c) :
    (n ≠ 2 → ∀ mul : Schrodinger n K →ₗ[K] Schrodinger n K →ₗ[K] Schrodinger n K,
      ¬ IsTransposedPoissonAlgebra mul) ∧
    (∀ mul : Schrodinger 2 K →ₗ[K] Schrodinger 2 K →ₗ[K] Schrodinger 2 K,
      IsTransposedPoissonAlgebra mul ↔
        Nonempty (TransposedPoissonEquiv mul (canonicalTransposedMul K))) :=
  ⟨fun hn2 => not_isTransposedPoissonAlgebra_of_ne_two hn hn2,
    fun _ => isTransposedPoissonAlgebra_fin_two_iff_exists_equiv hsq⟩

/-- Complex specialization of `main_transposedPoisson_classification`. -/
theorem main_transposedPoisson_classification_complex {n : ℕ} (hn : 1 ≤ n) :
    (n ≠ 2 → ∀ mul : Schrodinger n ℂ →ₗ[ℂ] Schrodinger n ℂ →ₗ[ℂ] Schrodinger n ℂ,
      ¬ IsTransposedPoissonAlgebra mul) ∧
    (∀ mul : Schrodinger 2 ℂ →ₗ[ℂ] Schrodinger 2 ℂ →ₗ[ℂ] Schrodinger 2 ℂ,
      IsTransposedPoissonAlgebra mul ↔
        Nonempty (TransposedPoissonEquiv mul (canonicalTransposedMul ℂ))) :=
  main_transposedPoisson_classification hn complex_exists_mul_self

end RescalingAndUniqueness

/-! ### 3. Hom-Lie corollary and literal non-cyclic Hom-Jacobi counterexample -/

section HomLieCorollary

/-- By `\eqref{dern=2}` (`isDeltaDerivation_fin_two_iff`) and Filippov's theorem
(`IsDeltaDerivation.isHomLieStructure`), every `2⁻¹`-derivation `θ • LinearMap.id + β • reMap K`
of `Schrodinger 2 K` over a characteristic-zero field `K` defines a Hom-Lie structure. -/
theorem isHomLieStructure_smul_id_add_reMap {K : Type*} [Field K] [CharZero K] (θ β : K) :
    IsHomLieStructure
      (θ • (LinearMap.id : Schrodinger 2 K →ₗ[K] Schrodinger 2 K) + β • reMap K) := by
  have hderiv := isDeltaDerivation_fin_two_iff.mpr ⟨θ, β, rfl⟩
  have hhalf0 : (2 : K)⁻¹ ≠ 0 := inv_ne_zero two_ne_zero
  have hhalf1 : (2 : K)⁻¹ ≠ 1 := by
    intro h
    rw [inv_eq_one, ← one_add_one_eq_two, add_eq_right] at h
    exact one_ne_zero h
  exact hderiv.isHomLieStructure hhalf0 hhalf1

/-- Whenever `β ≠ 0`, `θ • LinearMap.id + β • reMap K` is not a scalar multiple of `LinearMap.id`
and therefore defines a nontrivial Hom-Lie structure on `Schrodinger 2 K` via Filippov's theorem
(`IsDeltaDerivation.isNontrivialHomLieStructure`). -/
theorem isNontrivialHomLieStructure_smul_id_add_reMap {K : Type*} [Field K] [CharZero K]
    (θ : K) {β : K} (hβ : β ≠ 0) :
    IsNontrivialHomLieStructure
      (θ • (LinearMap.id : Schrodinger 2 K →ₗ[K] Schrodinger 2 K) + β • reMap K) := by
  have hderiv := isDeltaDerivation_fin_two_iff.mpr ⟨θ, β, rfl⟩
  have hhalf0 : (2 : K)⁻¹ ≠ 0 := inv_ne_zero two_ne_zero
  have hhalf1 : (2 : K)⁻¹ ≠ 1 := by
    intro h
    rw [inv_eq_one, ← one_add_one_eq_two, add_eq_right] at h
    exact one_ne_zero h
  refine hderiv.isNontrivialHomLieStructure hhalf0 hhalf1 ?_
  rintro ⟨c, hc⟩
  have hs := congrArg zCoeff (LinearMap.congr_fun hc (sEl 0 1))
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add, map_smul,
    reMap_sEl_zero_one, zCoeff_sEl, zCoeff_zEl, smul_eq_mul, mul_zero, mul_one, zero_add] at hs
  exact hβ hs

/-- Derivation of the Hom-Lie corollary on `Schrodinger 2 K` (`CharZero K`) directly from
`\eqref{dern=2}` and Filippov's theorem (`IsDeltaDerivation.isNontrivialHomLieStructure`). -/
theorem exists_isNontrivialHomLieStructure_schrodinger_two_of_filippov
    (K : Type*) [Field K] [CharZero K] :
    ∃ φ : Schrodinger 2 K →ₗ[K] Schrodinger 2 K, IsNontrivialHomLieStructure φ :=
  ⟨reMap K, by
    simpa only [zero_smul, one_smul, zero_add] using
      isNontrivialHomLieStructure_smul_id_add_reMap (0 : K) (one_ne_zero' K)⟩

/-- Over any nontrivial commutative ring `R`, `Schrodinger 2 R` admits a nontrivial Hom-Lie
structure (witnessed by `reMap R`). -/
theorem exists_isNontrivialHomLieStructure_schrodinger_two (R : Type*) [CommRing R]
    [Nontrivial R] :
    ∃ φ : Schrodinger 2 R →ₗ[R] Schrodinger 2 R, IsNontrivialHomLieStructure φ :=
  ⟨reMap R, isNontrivialHomLieStructure_reMap R⟩

/-- Complex specialization of `exists_isNontrivialHomLieStructure_schrodinger_two`. -/
theorem exists_isNontrivialHomLieStructure_schrodinger_two_complex :
    ∃ φ : Schrodinger 2 ℂ →ₗ[ℂ] Schrodinger 2 ℂ, IsNontrivialHomLieStructure φ :=
  exists_isNontrivialHomLieStructure_schrodinger_two ℂ

/-- Literal non-cyclic Hom-Jacobi condition with repeated second-entry bracket `⁅φ y, ⁅z, y⁆⁆`
instead of `⁅φ y, ⁅z, x⁆⁆`, modeling the typographic misprint in the source Hom-Jacobi display. -/
def LiteralLine841HomLieCondition {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (φ : L →ₗ[R] L) : Prop :=
  ∀ x y z : L, ⁅φ x, ⁅y, z⁆⁆ + ⁅φ y, ⁅z, y⁆⁆ + ⁅φ z, ⁅x, y⁆⁆ = 0

/-- Definitional unfolding of `LiteralLine841HomLieCondition`. -/
theorem literalLine841HomLieCondition_def {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (φ : L →ₗ[R] L) :
    LiteralLine841HomLieCondition φ =
      ∀ x y z : L, ⁅φ x, ⁅y, z⁆⁆ + ⁅φ y, ⁅z, y⁆⁆ + ⁅φ z, ⁅x, y⁆⁆ = 0 := by
  rfl

/-- Characterization of `LiteralLine841HomLieCondition`. -/
@[simp, grind =]
theorem literalLine841HomLieCondition_iff {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {φ : L →ₗ[R] L} :
    LiteralLine841HomLieCondition φ ↔
      ∀ x y z : L, ⁅φ x, ⁅y, z⁆⁆ + ⁅φ y, ⁅z, y⁆⁆ + ⁅φ z, ⁅x, y⁆⁆ = 0 := by
  rfl

/-- For any `θ, β : ℂ` with `θ ≠ 0`, `θ • LinearMap.id + β • reMap ℂ` is a `2⁻¹`-derivation and
a genuine `IsHomLieStructure` on `Schrodinger 2 ℂ`, yet fails `LiteralLine841HomLieCondition` on
`(0, eEl, fEl)`. -/
theorem not_literalLine841HomLieCondition_smul_id_add_reMap {θ β : ℂ} (hθ : θ ≠ 0) :
    IsDeltaDerivation ((2 : ℂ)⁻¹)
        (θ • (LinearMap.id : Schrodinger 2 ℂ →ₗ[ℂ] Schrodinger 2 ℂ) + β • reMap ℂ) ∧
      IsHomLieStructure
        (θ • (LinearMap.id : Schrodinger 2 ℂ →ₗ[ℂ] Schrodinger 2 ℂ) + β • reMap ℂ) ∧
      ¬ LiteralLine841HomLieCondition
        (θ • (LinearMap.id : Schrodinger 2 ℂ →ₗ[ℂ] Schrodinger 2 ℂ) + β • reMap ℂ) := by
  have hderiv : IsDeltaDerivation ((2 : ℂ)⁻¹)
      (θ • (LinearMap.id : Schrodinger 2 ℂ →ₗ[ℂ] Schrodinger 2 ℂ) + β • reMap ℂ) :=
    isDeltaDerivation_fin_two_iff.mpr ⟨θ, β, rfl⟩
  have hhom : IsHomLieStructure
      (θ • (LinearMap.id : Schrodinger 2 ℂ →ₗ[ℂ] Schrodinger 2 ℂ) + β • reMap ℂ) :=
    hderiv.isHomLieStructure (by norm_num) (by norm_num)
  refine ⟨hderiv, hhom, fun hlit => ?_⟩
  have h0ef := hlit 0 eEl fEl
  have he_term :
      (θ • (LinearMap.id : Schrodinger 2 ℂ →ₗ[ℂ] _) + β • reMap ℂ) eEl = θ • eEl := by
    simp
  have hf_term :
      (θ • (LinearMap.id : Schrodinger 2 ℂ →ₗ[ℂ] _) + β • reMap ℂ) fEl = θ • fEl := by
    simp
  rw [map_zero, zero_lie, zero_add, he_term, hf_term, lie_fEl_eEl, zero_lie, lie_zero,
    add_zero, lie_neg, smul_lie, lie_eEl_hEl, smul_neg, neg_neg, smul_smul] at h0ef
  have hc := congrArg eCoeff h0ef
  rw [map_smul, map_zero, eCoeff_eEl, smul_eq_mul, mul_one] at hc
  exact hθ ((mul_eq_zero.mp hc).resolve_right two_ne_zero)

/-- In particular, `LinearMap.id` on `Schrodinger 2 ℂ` fails `LiteralLine841HomLieCondition`. -/
theorem not_literalLine841HomLieCondition_id :
    ¬ LiteralLine841HomLieCondition (LinearMap.id : Schrodinger 2 ℂ →ₗ[ℂ] Schrodinger 2 ℂ) := by
  have h := (not_literalLine841HomLieCondition_smul_id_add_reMap (θ := (1 : ℂ)) (β := 0)
    one_ne_zero).2.2
  simpa using h

/-- By contrast, `reMap R` satisfies `LiteralLine841HomLieCondition` trivially because its image
lies in the center `R ∙ zEl`. -/
theorem literalLine841HomLieCondition_reMap (R : Type*) [CommRing R] :
    LiteralLine841HomLieCondition (reMap R) := by
  intro x y z
  simp only [reMap_apply, smul_lie, zEl_lie, smul_zero, add_zero]

end HomLieCorollary

/-! ### 4. Concrete sanity checks (`n = 1, 2, 3` over `ℂ`) -/

section SanityChecks

/-- Concrete `n = 1` check over `ℂ`: `2⁻¹`-derivations have dimension `1` and no nontrivial
transposed Poisson algebra structure exists on `Schrodinger 1 ℂ`. -/
theorem sanity_schrodinger_one_complex :
    Module.finrank ℂ (deltaDerivationSubmodule ℂ (Schrodinger 1 ℂ) (2⁻¹)) = 1 ∧
      (∀ mul : Schrodinger 1 ℂ →ₗ[ℂ] Schrodinger 1 ℂ →ₗ[ℂ] Schrodinger 1 ℂ,
        ¬ IsTransposedPoissonAlgebra mul) :=
  ⟨finrank_halfDerivSubmodule_of_ne_two le_rfl (by decide) ℂ,
    not_isTransposedPoissonAlgebra_of_ne_two le_rfl (by decide)⟩

/-- Concrete `n = 2` check over `ℂ`: `2⁻¹`-derivations have dimension `2`, `(2 : ℂ) •
canonicalTransposedMul ℂ` is isomorphic to `canonicalTransposedMul ℂ`, and `Schrodinger 2 ℂ`
admits a nontrivial Hom-Lie structure. -/
theorem sanity_schrodinger_two_complex :
    Module.finrank ℂ (deltaDerivationSubmodule ℂ (Schrodinger 2 ℂ) (2⁻¹)) = 2 ∧
      IsTransposedPoissonAlgebra ((2 : ℂ) • canonicalTransposedMul ℂ) ∧
      Nonempty (TransposedPoissonEquiv ((2 : ℂ) • canonicalTransposedMul ℂ)
        (canonicalTransposedMul ℂ)) ∧
      (∃ φ : Schrodinger 2 ℂ →ₗ[ℂ] Schrodinger 2 ℂ, IsNontrivialHomLieStructure φ) := by
  let : Invertible (2 : ℂ) := invertibleOfNonzero two_ne_zero
  have hmul : IsTransposedPoissonMul ((2 : ℂ) • canonicalTransposedMul ℂ) :=
    (isTransposedPoissonMul_canonicalTransposedMul ℂ).smul 2
  have hne : ((2 : ℂ) • canonicalTransposedMul ℂ) ≠ 0 := by
    intro h0
    have hz := LinearMap.congr_fun (LinearMap.congr_fun h0 (sEl 0 1)) (sEl 0 1)
    rw [LinearMap.smul_apply, LinearMap.smul_apply, canonicalTransposedMul_sEl_zero_one,
      LinearMap.zero_apply, LinearMap.zero_apply] at hz
    have hcoeff := congrArg zCoeff hz
    rw [map_smul, map_zero, zCoeff_zEl, smul_eq_mul, mul_one] at hcoeff
    norm_num at hcoeff
  exact ⟨finrank_halfDerivSubmodule_two ℂ,
    ⟨hne, ⟨eEl, fEl, by rw [lie_eEl_fEl]; exact hEl_ne_zero⟩, hmul⟩,
    transposedPoissonEquiv_canonicalTransposedMul_complex hmul hne,
    exists_isNontrivialHomLieStructure_schrodinger_two_complex⟩

/-- Concrete `n = 3` check over `ℂ`: `2⁻¹`-derivations have dimension `1` and no nontrivial
transposed Poisson algebra structure exists on `Schrodinger 3 ℂ`. -/
theorem sanity_schrodinger_three_complex :
    Module.finrank ℂ (deltaDerivationSubmodule ℂ (Schrodinger 3 ℂ) (2⁻¹)) = 1 ∧
      (∀ mul : Schrodinger 3 ℂ →ₗ[ℂ] Schrodinger 3 ℂ →ₗ[ℂ] Schrodinger 3 ℂ,
        ¬ IsTransposedPoissonAlgebra mul) :=
  ⟨finrank_halfDerivSubmodule_of_ne_two (by decide) (by decide) ℂ,
    not_isTransposedPoissonAlgebra_of_ne_two (by decide) (by decide)⟩

end SanityChecks

end Papers.arxiv_2303_08180
