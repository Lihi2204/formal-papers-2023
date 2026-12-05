/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sherwin Kouchekian, Boris Shektman, "On
   simultaneous similarity of families of commuting operators", arXiv:2305.01196 (v1),
   https://arxiv.org/abs/2305.01196v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01196.MatrixSyzygy

import Papers.arxiv_2305_01196.MainTheorem

/-!
# Finite-Dimensional Simultaneous Similarity via Polynomial Vanishing Sets

This module formalizes the finite-dimensional simultaneous similarity characterization from
Section 3 of Kouchekian and Shekhtman, *On simultaneous similarity of families of commuting
operators* (`arXiv:2305.01196v1`), both on arbitrary finite-dimensional complex normed spaces and
for $m$-tuples of commuting $N \times N$ complex matrices acting on Euclidean $\mathbb{C}^N$:

1. **Intertwining invariance of polynomial vanishing sets**
   (`Papers.arxiv_2305_01196.polyVanishingSet_map_continuousLinearEquiv`,
   `Papers.arxiv_2305_01196.IsCyclicTuple.map_continuousLinearEquiv_polyVanishingSet`, and
   `Papers.arxiv_2305_01196.MatrixTuple.*`): intertwining bounded linear equivalences and matrix
   unit conjugations transfer cyclic $k$-tuples while preserving polynomial vanishing sets, and
   simultaneously similar matrix tuples share $k$-cyclicity.
2. **Finite-dimensional TFAE simultaneous similarity criterion**
   (`Papers.arxiv_2305_01196.tfae_areSimultaneouslySimilar_of_finiteDimensional`): over any
   finite-dimensional complex normed space `X`, given a commuting $m$-tuple `A` with cyclic
   $k$-tuple `u` and a commuting $m$-tuple `B`, simultaneous similarity of `A` and `B`, two-sided
   polynomial-norm comparability with some cyclic $k$-tuple `v` for `B`, and equality of
   polynomial vanishing sets `polyVanishingSet hA u = polyVanishingSet hB v` for some cyclic
   $k$-tuple `v` for `B` are pairwise equivalent.
3. **$N \times N$ complex matrix TFAE simultaneous similarity criterion**
   (`Papers.arxiv_2305_01196.MatrixTuple.tfae_areSimultaneouslySimilar`): specialization on
   `EuclideanSpace ℂ (Fin N)` via `Matrix.toEuclideanCLM`, together with direct `(a) ↔ (b)`,
   `(a) ↔ (c)`, and algebraic range-equals-`⊤` corollaries.
4. **Non-degenerate joint matrix witness on $\mathbb{C}^3$**
   (`Papers.arxiv_2305_01196.MatrixTuple.exists_simultaneouslySimilar_matrix_pair_witness`):
   explicit pair of commuting $3 \times 3$ complex matrices (`m = 2`, `N = 3`) with a genuinely
   proper cyclic $2$-tuple `u` (non-spanning and not $1$-cyclic), conjugated by a non-diagonal
   invertible shear-swap matrix so that `A ≠ B`, `A 0 ≠ A 1`, and all three TFAE conditions hold
   simultaneously.

## Main declarations

* `Papers.arxiv_2305_01196.polyVanishingSet_map_continuousLinearEquiv`,
  `Papers.arxiv_2305_01196.IsCyclicTuple.map_continuousLinearEquiv_polyVanishingSet`: invariance
  of polynomial vanishing sets under intertwining bounded linear equivalences.
* `Papers.arxiv_2305_01196.tfae_areSimultaneouslySimilar_of_finiteDimensional`,
  `areSimultaneouslySimilar_iff_polyVanishingSet_eq_of_finiteDimensional`,
  `areSimultaneouslySimilar_iff_polyTupleSubmodule_eq_top_and_vanishing_eq`: three-way equivalence
  characterizing simultaneous similarity on finite-dimensional complex normed spaces via two-sided
  norm comparability and polynomial vanishing sets.
* `Papers.arxiv_2305_01196.MatrixTuple.IsCyclicTuple.map_units`,
  `Papers.arxiv_2305_01196.MatrixTuple.polyVanishingSet_map_units`,
  `Papers.arxiv_2305_01196.MatrixTuple.areSimultaneouslySimilar_isKCyclic_iff`: transfer of matrix
  cyclicity, $k$-cyclicity, and polynomial vanishing sets under matrix conjugation.
* `Papers.arxiv_2305_01196.MatrixTuple.tfae_areSimultaneouslySimilar`,
  `MatrixTuple.areSimultaneouslySimilar_iff_exists_isCyclicTuple_norm_le`,
  `MatrixTuple.areSimultaneouslySimilar_iff_exists_isCyclicTuple_polyVanishingSet_eq`,
  `MatrixTuple.areSimultaneouslySimilar_iff_polyTupleSubmodule_eq_top_and_vanishing_eq`: three-way
  equivalence characterizing simultaneous similarity for commuting $N \times N$ complex matrix
  $m$-tuples on `EuclideanSpace ℂ (Fin N)`.
* `Papers.arxiv_2305_01196.MatrixTuple.exists_simultaneouslySimilar_matrix_pair_witness`:
  intended-domain joint non-vacuity witness on `EuclideanSpace ℂ (Fin 3)` with `m = 2` and `k = 2`.

## Source correspondence

* `main.tex` (`arXiv:2305.01196v1`):
  - Section 3,  (lines 267–288):
    `tfae_areSimultaneouslySimilar_of_finiteDimensional`,
    `areSimultaneouslySimilar_iff_polyVanishingSet_eq_of_finiteDimensional`,
    `MatrixTuple.tfae_areSimultaneouslySimilar`,
    `MatrixTuple.areSimultaneouslySimilar_iff_exists_isCyclicTuple_polyVanishingSet_eq`.

## Formalization notes

None in Section 3 (see `Papers/arxiv_2305_01196/README.md`, `## Formalization Notes`, for
Section 4).
-/

public section

namespace Papers.arxiv_2305_01196

/-! ### 1. Finite-dimensional complex normed space simultaneous similarity TFAE -/

section VanishingTransfer

variable {m k : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- An intertwining bounded linear equivalence `S : X ≃L[ℂ] X` preserves the polynomial vanishing
set when transferring `u` to `fun j ↦ S (u j)`. -/
theorem polyVanishingSet_map_continuousLinearEquiv
    {A B : Fin m → (X →L[ℂ] X)} (hA : IsCommutingTuple A)
    (hB : IsCommutingTuple B) (S : X ≃L[ℂ] X)
    (hS : ∀ j, (B j).comp S.toContinuousLinearMap = S.toContinuousLinearMap.comp (A j))
    (u : Fin k → X) :
    polyVanishingSet hB (fun j ↦ S (u j)) = polyVanishingSet hA u := by
  ext p
  rw [mem_polyVanishingSet_iff, mem_polyVanishingSet_iff, ← polyTupleCombination_apply,
    ← polyTupleCombination_apply, ← continuousLinearEquiv_polyTupleCombination hA hB S hS u p,
    map_eq_zero_iff S S.injective]

/-- If `S : X ≃L[ℂ] X` intertwines commuting $m$-tuples `A` and `B` and `u` is a cyclic $k$-tuple
for `A`, then `fun j ↦ S (u j)` is a cyclic $k$-tuple for `B` with the same polynomial vanishing
set as `(A, u)`. -/
theorem IsCyclicTuple.map_continuousLinearEquiv_polyVanishingSet
    {A B : Fin m → (X →L[ℂ] X)} {hA : IsCommutingTuple A}
    {u : Fin k → X} (hu : IsCyclicTuple hA u)
    (hB : IsCommutingTuple B) (S : X ≃L[ℂ] X)
    (hS : ∀ j, (B j).comp S.toContinuousLinearMap = S.toContinuousLinearMap.comp (A j)) :
    IsCyclicTuple hB (fun j ↦ S (u j)) ∧
      polyVanishingSet hA u = polyVanishingSet hB (fun j ↦ S (u j)) :=
  ⟨hu.map_continuousLinearEquiv hB S hS,
    (polyVanishingSet_map_continuousLinearEquiv hA hB S hS u).symm⟩

end VanishingTransfer

section FiniteDimensionalTFAE

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
variable {m k : ℕ}

/-- **Finite-dimensional simultaneous similarity characterization**: on a finite-dimensional
complex normed space `X`, given a commuting $m$-tuple `A` with cyclic $k$-tuple `u` and a
commuting $m$-tuple `B`, the following are equivalent:
1. `A` and `B` are simultaneously similar;
2. `B` admits a cyclic $k$-tuple `v` and a constant `c > 0` such that
   `c⁻¹ * ‖∑ j, pⱼ(B) vⱼ‖ ≤ ‖∑ j, pⱼ(A) uⱼ‖ ≤ c * ‖∑ j, pⱼ(B) vⱼ‖` for all `p`;
3. `B` admits a cyclic $k$-tuple `v` with `polyVanishingSet hA u = polyVanishingSet hB v`. -/
theorem tfae_areSimultaneouslySimilar_of_finiteDimensional
    {A B : Fin m → (X →L[ℂ] X)} (hA : IsCommutingTuple A)
    {u : Fin k → X} (hu : IsCyclicTuple hA u) (hB : IsCommutingTuple B) :
    List.TFAE [
      AreSimultaneouslySimilar A B,
      ∃ v : Fin k → X, IsCyclicTuple hB v ∧
        ∃ c : ℝ, 0 < c ∧ ∀ p : Fin k → MvPolynomial (Fin m) ℂ,
          c⁻¹ * ‖polyTupleCombination hB v p‖ ≤ ‖polyTupleCombination hA u p‖ ∧
            ‖polyTupleCombination hA u p‖ ≤ c * ‖polyTupleCombination hB v p‖,
      ∃ v : Fin k → X, IsCyclicTuple hB v ∧ polyVanishingSet hA u = polyVanishingSet hB v
    ] := by
  have : CompleteSpace X := FiniteDimensional.completeSpace ℂ X
  tfae_have 1 ↔ 2 := areSimultaneouslySimilar_iff_exists_isCyclicTuple_norm_le hA hu hB
  tfae_have 2 ↔ 3 :=
    exists_congr fun v ↦
      and_congr_right' (exists_norm_polyTupleCombination_iff_polyVanishingSet_eq hA hB u v)
  tfae_finish

/-- On a finite-dimensional complex normed space `X`, a commuting $m$-tuple `B` is simultaneously
similar to a commuting $m$-tuple `A` with cyclic $k$-tuple `u` if and only if `B` admits a cyclic
$k$-tuple `v` having the same polynomial vanishing set `polyVanishingSet hA u = polyVanishingSet
hB v`. -/
theorem areSimultaneouslySimilar_iff_polyVanishingSet_eq_of_finiteDimensional
    {A B : Fin m → (X →L[ℂ] X)} (hA : IsCommutingTuple A)
    {u : Fin k → X} (hu : IsCyclicTuple hA u) (hB : IsCommutingTuple B) :
    AreSimultaneouslySimilar A B ↔
      ∃ v : Fin k → X, IsCyclicTuple hB v ∧ polyVanishingSet hA u = polyVanishingSet hB v :=
  (tfae_areSimultaneouslySimilar_of_finiteDimensional hA hu hB).out 1 3

/-- Purely algebraic finite-dimensional simultaneous similarity characterization: on a
finite-dimensional complex normed space `X`, `A` (with cyclic $k$-tuple `u`) and `B` are
simultaneously similar if and only if there exists `v : Fin k → X` generating `⊤` under `B` with
the same polynomial vanishing set as `(A, u)`. -/
theorem areSimultaneouslySimilar_iff_polyTupleSubmodule_eq_top_and_vanishing_eq
    {A B : Fin m → (X →L[ℂ] X)} (hA : IsCommutingTuple A)
    {u : Fin k → X} (hu : IsCyclicTuple hA u) (hB : IsCommutingTuple B) :
    AreSimultaneouslySimilar A B ↔
      ∃ v : Fin k → X,
        polyTupleSubmodule hB v = ⊤ ∧ polyVanishingSet hA u = polyVanishingSet hB v := by
  rw [areSimultaneouslySimilar_iff_polyVanishingSet_eq_of_finiteDimensional
    hA hu hB]
  exact exists_congr fun v ↦
    and_congr_left' (isCyclicTuple_iff_polyTupleSubmodule_eq_top hB v)

end FiniteDimensionalTFAE

/-! ### 2. Commuting $N \times N$ complex matrices on $\mathbb{C}^N$ -/

namespace MatrixTuple

section MatrixTransfer

variable {m k N : ℕ}

private lemma toEuclideanCLM_intertwine_of_units_conj
    {A B : Fin m → Matrix (Fin N) (Fin N) ℂ} (U : (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hU : ∀ j, B j = (U : Matrix (Fin N) (Fin N) ℂ) * A j * (↑U⁻¹ : Matrix (Fin N) (Fin N) ℂ))
    (j : Fin m) :
    (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) (B j)).comp
        (ContinuousLinearEquiv.ofUnit
          (Units.map
            (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)).toMonoidHom U)).toContinuousLinearMap =
      (ContinuousLinearEquiv.ofUnit
        (Units.map
          (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)).toMonoidHom U)).toContinuousLinearMap.comp
          (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) (A j)) := by
  change Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) (B j) *
      Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) (U : Matrix (Fin N) (Fin N) ℂ) =
    Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) (U : Matrix (Fin N) (Fin N) ℂ) *
      Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) (A j)
  rw [← map_mul, ← map_mul, hU j]
  simp [mul_assoc]

/-- Conjugation by an invertible $N \times N$ complex matrix `U` carries any cyclic $k$-tuple `u`
for `A` to a cyclic $k$-tuple `fun j ↦ Matrix.toEuclideanLin U (u j)` for `B = U A U⁻¹`. -/
theorem IsCyclicTuple.map_units
    {A B : Fin m → Matrix (Fin N) (Fin N) ℂ} {hA : IsCommutingTuple A}
    {u : Fin k → EuclideanSpace ℂ (Fin N)} (hu : IsCyclicTuple hA u)
    (hB : IsCommutingTuple B) (U : (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hU : ∀ j, B j = (U : Matrix (Fin N) (Fin N) ℂ) * A j * (↑U⁻¹ : Matrix (Fin N) (Fin N) ℂ)) :
    IsCyclicTuple hB (fun j ↦ Matrix.toEuclideanLin (U : Matrix (Fin N) (Fin N) ℂ) (u j)) := by
  let S : EuclideanSpace ℂ (Fin N) ≃L[ℂ] EuclideanSpace ℂ (Fin N) :=
    ContinuousLinearEquiv.ofUnit
      (Units.map (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)).toMonoidHom U)
  rw [isCyclicTuple_def] at hu ⊢
  exact Papers.arxiv_2305_01196.IsCyclicTuple.map_continuousLinearEquiv
    hu (isCommutingTuple_toEuclideanCLM_iff.mpr hB) S
    (toEuclideanCLM_intertwine_of_units_conj U hU)

/-- Conjugation by an invertible $N \times N$ complex matrix `U` preserves the matrix polynomial
vanishing set when transferring `u` to `fun j ↦ Matrix.toEuclideanLin U (u j)`. -/
theorem polyVanishingSet_map_units
    {A B : Fin m → Matrix (Fin N) (Fin N) ℂ} (hA : IsCommutingTuple A)
    (hB : IsCommutingTuple B) (U : (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hU : ∀ j, B j = (U : Matrix (Fin N) (Fin N) ℂ) * A j * (↑U⁻¹ : Matrix (Fin N) (Fin N) ℂ))
    (u : Fin k → EuclideanSpace ℂ (Fin N)) :
    polyVanishingSet hB (fun j ↦ Matrix.toEuclideanLin (U : Matrix (Fin N) (Fin N) ℂ) (u j)) =
      polyVanishingSet hA u := by
  let S : EuclideanSpace ℂ (Fin N) ≃L[ℂ] EuclideanSpace ℂ (Fin N) :=
    ContinuousLinearEquiv.ofUnit
      (Units.map (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)).toMonoidHom U)
  rw [polyVanishingSet_def, polyVanishingSet_def]
  exact Papers.arxiv_2305_01196.polyVanishingSet_map_continuousLinearEquiv
    (isCommutingTuple_toEuclideanCLM_iff.mpr hA)
    (isCommutingTuple_toEuclideanCLM_iff.mpr hB) S
    (toEuclideanCLM_intertwine_of_units_conj U hU) u

/-- Simultaneously similar commuting $m$-tuples of $N \times N$ complex matrices are $k$-cyclic
simultaneously. -/
theorem areSimultaneouslySimilar_isKCyclic_iff
    {A B : Fin m → Matrix (Fin N) (Fin N) ℂ} {hA : IsCommutingTuple A}
    {hB : IsCommutingTuple B}
    (hsim : AreSimultaneouslySimilar A B) :
    IsKCyclic k hA ↔ IsKCyclic k hB := by
  rw [isKCyclic_def, isKCyclic_def]
  exact (areSimultaneouslySimilar_toEuclideanCLM_iff.mpr hsim).isKCyclic_iff

end MatrixTransfer

section MatrixTFAE

variable {m k N : ℕ}

/-- **Simultaneous similarity characterization for commuting $N \times N$ complex matrices**:
given commuting $m$-tuples `A` and `B` of $N \times N$ complex matrices and a cyclic $k$-tuple
`u : Fin k → EuclideanSpace ℂ (Fin N)` for `A`, the following are equivalent:
1. `A` and `B` are simultaneously similar;
2. `B` admits a cyclic $k$-tuple `v` and a constant `c > 0` such that
   `c⁻¹ * ‖∑ j, pⱼ(B) vⱼ‖ ≤ ‖∑ j, pⱼ(A) uⱼ‖ ≤ c * ‖∑ j, pⱼ(B) vⱼ‖` for all `p`;
3. `B` admits a cyclic $k$-tuple `v` with `polyVanishingSet hA u = polyVanishingSet hB v`. -/
theorem tfae_areSimultaneouslySimilar
    {A B : Fin m → Matrix (Fin N) (Fin N) ℂ} (hA : IsCommutingTuple A)
    {u : Fin k → EuclideanSpace ℂ (Fin N)} (hu : IsCyclicTuple hA u)
    (hB : IsCommutingTuple B) :
    List.TFAE [
      AreSimultaneouslySimilar A B,
      ∃ v : Fin k → EuclideanSpace ℂ (Fin N), IsCyclicTuple hB v ∧
        ∃ c : ℝ, 0 < c ∧ ∀ p : Fin k → MvPolynomial (Fin m) ℂ,
          c⁻¹ * ‖polyTupleCombination hB v p‖ ≤ ‖polyTupleCombination hA u p‖ ∧
            ‖polyTupleCombination hA u p‖ ≤ c * ‖polyTupleCombination hB v p‖,
      ∃ v : Fin k → EuclideanSpace ℂ (Fin N), IsCyclicTuple hB v ∧
        polyVanishingSet hA u = polyVanishingSet hB v
    ] := by
  have htfae := Papers.arxiv_2305_01196.tfae_areSimultaneouslySimilar_of_finiteDimensional
    (isCommutingTuple_toEuclideanCLM_iff.mpr hA) (Eq.mp (isCyclicTuple_def hA u) hu)
    (isCommutingTuple_toEuclideanCLM_iff.mpr hB)
  tfae_have 1 ↔ 2 := by
    rw [← areSimultaneouslySimilar_toEuclideanCLM_iff]
    simpa only [isCyclicTuple_def, polyTupleCombination_def] using htfae.out 1 2
  tfae_have 2 ↔ 3 := by
    simpa only [isCyclicTuple_def, polyTupleCombination_def, polyVanishingSet_def] using
      htfae.out 2 3
  tfae_finish

/-- Two commuting $m$-tuples `A` and `B` of $N \times N$ complex matrices, with `u` cyclic for `A`,
are simultaneously similar if and only if `B` admits a cyclic $k$-tuple `v` satisfying symmetric
two-sided polynomial-combination norm comparability with `(A, u)`. -/
theorem areSimultaneouslySimilar_iff_exists_isCyclicTuple_norm_le
    {A B : Fin m → Matrix (Fin N) (Fin N) ℂ} (hA : IsCommutingTuple A)
    {u : Fin k → EuclideanSpace ℂ (Fin N)} (hu : IsCyclicTuple hA u)
    (hB : IsCommutingTuple B) :
    AreSimultaneouslySimilar A B ↔
      ∃ v : Fin k → EuclideanSpace ℂ (Fin N), IsCyclicTuple hB v ∧
        ∃ c : ℝ, 0 < c ∧ ∀ p : Fin k → MvPolynomial (Fin m) ℂ,
          c⁻¹ * ‖polyTupleCombination hB v p‖ ≤ ‖polyTupleCombination hA u p‖ ∧
            ‖polyTupleCombination hA u p‖ ≤ c * ‖polyTupleCombination hB v p‖ :=
  (tfae_areSimultaneouslySimilar hA hu hB).out 1 2

/-- Two commuting $m$-tuples `A` and `B` of $N \times N$ complex matrices, with `u` cyclic for `A`,
are simultaneously similar if and only if `B` admits a cyclic $k$-tuple `v` having the same
polynomial vanishing set `polyVanishingSet hA u = polyVanishingSet hB v`. -/
theorem areSimultaneouslySimilar_iff_exists_isCyclicTuple_polyVanishingSet_eq
    {A B : Fin m → Matrix (Fin N) (Fin N) ℂ} (hA : IsCommutingTuple A)
    {u : Fin k → EuclideanSpace ℂ (Fin N)} (hu : IsCyclicTuple hA u)
    (hB : IsCommutingTuple B) :
    AreSimultaneouslySimilar A B ↔
      ∃ v : Fin k → EuclideanSpace ℂ (Fin N), IsCyclicTuple hB v ∧
        polyVanishingSet hA u = polyVanishingSet hB v :=
  (tfae_areSimultaneouslySimilar hA hu hB).out 1 3

/-- Purely algebraic matrix simultaneous similarity characterization: commuting $m$-tuples `A`
(with cyclic $k$-tuple `u`) and `B` of $N \times N$ complex matrices are simultaneously similar if
and only if there exists `v : Fin k → EuclideanSpace ℂ (Fin N)` with `polyTupleSubmodule hB v = ⊤`
and `polyVanishingSet hA u = polyVanishingSet hB v`. -/
theorem areSimultaneouslySimilar_iff_polyTupleSubmodule_eq_top_and_vanishing_eq
    {A B : Fin m → Matrix (Fin N) (Fin N) ℂ} (hA : IsCommutingTuple A)
    {u : Fin k → EuclideanSpace ℂ (Fin N)} (hu : IsCyclicTuple hA u)
    (hB : IsCommutingTuple B) :
    AreSimultaneouslySimilar A B ↔
      ∃ v : Fin k → EuclideanSpace ℂ (Fin N),
        polyTupleSubmodule hB v = ⊤ ∧ polyVanishingSet hA u = polyVanishingSet hB v := by
  rw [areSimultaneouslySimilar_iff_exists_isCyclicTuple_polyVanishingSet_eq hA hu hB]
  exact exists_congr fun v ↦
    and_congr_left' (isCyclicTuple_iff_polyTupleSubmodule_eq_top hB v)

end MatrixTFAE

/-! ### 3. Intended-domain joint non-vacuity witness on $\mathbb{C}^3$ -/

section MatrixWitness

private def witnessTupleA : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ :=
  fun t ↦ Matrix.of fun i j ↦
    if t = 0 then (if i = 0 ∧ j = 1 then 1 else 0)
    else (if i = 0 ∧ j = 2 then 1 else 0)

private def witnessTupleB : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ :=
  fun t ↦ Matrix.of fun i j ↦
    if t = 0 then (if i = 1 ∧ j = 0 then 1 else 0)
    else (if i = 1 ∧ j = 2 then 1 else 0)

private def witnessUnitS : (Matrix (Fin 3) (Fin 3) ℂ)ˣ where
  val := Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then 1
    else if i = 1 ∧ (j = 0 ∨ j = 1) then 1
    else if i = 2 ∧ j = 2 then 1
    else 0
  inv := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then -1
    else if i = 0 ∧ j = 1 then 1
    else if i = 1 ∧ j = 0 then 1
    else if i = 2 ∧ j = 2 then 1
    else 0
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]

private lemma witnessTupleA_comm : IsCommutingTuple witnessTupleA := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact Commute.refl _
  · change witnessTupleA 0 * witnessTupleA 1 = witnessTupleA 1 * witnessTupleA 0
    ext r c
    fin_cases r <;> fin_cases c <;>
      norm_num [witnessTupleA, Matrix.mul_apply, Fin.sum_univ_three]
  · change witnessTupleA 1 * witnessTupleA 0 = witnessTupleA 0 * witnessTupleA 1
    ext r c
    fin_cases r <;> fin_cases c <;>
      norm_num [witnessTupleA, Matrix.mul_apply, Fin.sum_univ_three]
  · exact Commute.refl _

private lemma witnessTuple_sim :
    AreSimultaneouslySimilar witnessTupleA witnessTupleB := by
  rw [areSimultaneouslySimilar_iff]
  refine ⟨witnessUnitS, fun j ↦ ?_⟩
  fin_cases j <;>
    (ext r c; fin_cases r <;> fin_cases c <;>
      norm_num [witnessTupleA, witnessTupleB, witnessUnitS, Matrix.mul_apply, Fin.sum_univ_three])

private lemma witnessTupleB_comm : IsCommutingTuple witnessTupleB :=
  witnessTuple_sim.isCommutingTuple witnessTupleA_comm

private noncomputable def witnessVecU : Fin 2 → EuclideanSpace ℂ (Fin 3) :=
  fun j ↦ if j = 0 then EuclideanSpace.single (1 : Fin 3) (1 : ℂ)
    else EuclideanSpace.single (2 : Fin 3) (1 : ℂ)

private lemma witnessVecU_cyclic : IsCyclicTuple witnessTupleA_comm witnessVecU := by
  rw [isCyclicTuple_iff_polyTupleSubmodule_eq_top, eq_top_iff]
  have hspan : Submodule.span ℂ
      (Set.range fun j : Fin 3 ↦ EuclideanSpace.single j (1 : ℂ)) = ⊤ := by
    have hstd : (fun j : Fin 3 ↦ EuclideanSpace.single j (1 : ℂ)) =
        ⇑(EuclideanSpace.basisFun (Fin 3) ℂ).toBasis := by
      ext j i
      simp
    rw [hstd]
    exact (EuclideanSpace.basisFun (Fin 3) ℂ).toBasis.span_eq
  rw [← hspan, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · rw [SetLike.mem_coe, mem_polyTupleSubmodule_iff]
    refine ⟨fun j ↦ if j = 0 then MvPolynomial.X 0 else 0, ?_⟩
    rw [Fin.sum_univ_two]
    simp only [↓reduceIte, Fin.one_eq_zero_iff, MvPolynomial.aevalOfCommute_X, witnessTupleA,
      witnessVecU]
    ext r
    fin_cases r <;>
      norm_num [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        PiLp.ofLp_single]
  · rw [SetLike.mem_coe, polyTupleSubmodule_def]
    exact Papers.arxiv_2305_01196.generator_mem_polyTupleSubmodule
      (isCommutingTuple_toEuclideanCLM_iff.mpr witnessTupleA_comm) witnessVecU 0
  · rw [SetLike.mem_coe, polyTupleSubmodule_def]
    exact Papers.arxiv_2305_01196.generator_mem_polyTupleSubmodule
      (isCommutingTuple_toEuclideanCLM_iff.mpr witnessTupleA_comm) witnessVecU 1

private lemma witnessVecU_span_ne_top : Submodule.span ℂ (Set.range witnessVecU) ≠ ⊤ := by
  intro htop
  let ker0 : Submodule ℂ (EuclideanSpace ℂ (Fin 3)) :=
    { carrier := {x | x 0 = 0}
      add_mem' := fun {x y} hx hy ↦ by
        change x 0 + y 0 = 0
        rw [hx, hy, add_zero]
      zero_mem' := rfl
      smul_mem' := fun c {x} hx ↦ by
        change c * x 0 = 0
        rw [hx, mul_zero] }
  have hle : Submodule.span ℂ (Set.range witnessVecU) ≤ ker0 := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    fin_cases j <;>
      (change (witnessVecU _) 0 = 0; simp [witnessVecU])
  have he0 : (EuclideanSpace.single (0 : Fin 3) (1 : ℂ)) 0 = 0 :=
    hle (htop.symm ▸ Submodule.mem_top)
  simp at he0

private lemma aevalOfCommute_witnessTupleA_row_ne_zero (p : MvPolynomial (Fin 2) ℂ)
    (x : EuclideanSpace ℂ (Fin 3)) (r : Fin 3) (hr : r ≠ 0) :
    (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ)
        (MvPolynomial.aevalOfCommute (R := ℂ) witnessTupleA_comm p) x) r =
      MvPolynomial.constantCoeff p * x r := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aevalOfCommute_C, MvPolynomial.constantCoeff_C,
      Algebra.algebraMap_eq_smul_one, map_smul, map_one, smul_apply,
      one_apply_eq_self, PiLp.smul_apply, smul_eq_mul]
  | add p q ihp ihq =>
    rw [map_add, map_add, add_apply, PiLp.add_apply, ihp, ihq, map_add,
      add_mul]
  | mul_X p i _ =>
    rw [mul_comm, map_mul, MvPolynomial.aevalOfCommute_X, map_mul,
      mul_apply_eq_comp, map_mul, MvPolynomial.constantCoeff_X, zero_mul,
      zero_mul]
    set y : EuclideanSpace ℂ (Fin 3) :=
      Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ)
        (MvPolynomial.aevalOfCommute (R := ℂ) witnessTupleA_comm p) x
    fin_cases i <;> fin_cases r
    · exact absurd rfl hr
    · norm_num [witnessTupleA, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]
    · norm_num [witnessTupleA, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]
    · exact absurd rfl hr
    · norm_num [witnessTupleA, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]
    · norm_num [witnessTupleA, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]

private lemma witnessTupleA_not_one_cyclic : ¬ IsKCyclic 1 witnessTupleA_comm := by
  rw [isKCyclic_iff]
  rintro ⟨w, hw⟩
  have htop : polyTupleSubmodule witnessTupleA_comm w = ⊤ :=
    (isCyclicTuple_iff_polyTupleSubmodule_eq_top witnessTupleA_comm w).mp hw
  have hprop : ∀ y : EuclideanSpace ℂ (Fin 3),
      ∃ c : ℂ, y 1 = c * (w 0) 1 ∧ y 2 = c * (w 0) 2 := fun y ↦ by
    have hy : y ∈ polyTupleSubmodule witnessTupleA_comm w := htop.symm ▸ Submodule.mem_top
    rcases (mem_polyTupleSubmodule_iff.mp hy) with ⟨p, hp⟩
    rw [Fin.sum_univ_one] at hp
    refine ⟨MvPolynomial.constantCoeff (p 0), ?_, ?_⟩
    · rw [← hp]
      exact aevalOfCommute_witnessTupleA_row_ne_zero (p 0) (w 0) 1 (by decide)
    · rw [← hp]
      exact aevalOfCommute_witnessTupleA_row_ne_zero (p 0) (w 0) 2 (by decide)
  obtain ⟨c₁, h11, -⟩ := hprop (EuclideanSpace.single (1 : Fin 3) (1 : ℂ))
  obtain ⟨c₂, h21, h22⟩ := hprop (EuclideanSpace.single (2 : Fin 3) (1 : ℂ))
  have h11' : (1 : ℂ) = c₁ * (w 0) 1 := by simpa [PiLp.ofLp_single] using h11
  have h21' : (0 : ℂ) = c₂ * (w 0) 1 := by simpa [PiLp.ofLp_single] using h21
  have h22' : (1 : ℂ) = c₂ * (w 0) 2 := by simpa [PiLp.ofLp_single] using h22
  have hw1 : (w 0) 1 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h11'
    exact one_ne_zero h11'
  have hc₂ : c₂ = 0 := (mul_eq_zero.mp h21'.symm).resolve_right hw1
  rw [hc₂, zero_mul] at h22'
  exact one_ne_zero h22'

/-- Concrete non-degenerate joint witness on `EuclideanSpace ℂ (Fin 3)` with `m = 2` and `k = 2`:
the commuting $3 \times 3$ matrix pair `A = (E₀₁, E₀₂)` and its non-diagonal shear-swap conjugate
`B = S A S⁻¹ = (E₁₀, E₁₂)` satisfy `A ≠ B`, `A 0 ≠ A 1`, `u = (e₁, e₂)` is a genuinely proper
cyclic $2$-tuple for `A` (not spanning $\mathbb{C}^3$, and `A` is not $1$-cyclic), and all three
conditions of the finite-dimensional simultaneous similarity TFAE hold simultaneously. -/
theorem exists_simultaneouslySimilar_matrix_pair_witness :
    ∃ (A B : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ)
      (u : Fin 2 → EuclideanSpace ℂ (Fin 3))
      (hA : IsCommutingTuple A)
      (hB : IsCommutingTuple B),
      A ≠ B ∧
      A 0 ≠ A 1 ∧
      IsCyclicTuple hA u ∧
      Submodule.span ℂ (Set.range u) ≠ ⊤ ∧
      ¬ IsKCyclic 1 hA ∧
      AreSimultaneouslySimilar A B ∧
      (∃ v : Fin 2 → EuclideanSpace ℂ (Fin 3), IsCyclicTuple hB v ∧
        ∃ c : ℝ, 0 < c ∧ ∀ p : Fin 2 → MvPolynomial (Fin 2) ℂ,
          c⁻¹ * ‖polyTupleCombination hB v p‖ ≤ ‖polyTupleCombination hA u p‖ ∧
            ‖polyTupleCombination hA u p‖ ≤ c * ‖polyTupleCombination hB v p‖) ∧
      (∃ v : Fin 2 → EuclideanSpace ℂ (Fin 3), IsCyclicTuple hB v ∧
        polyVanishingSet hA u = polyVanishingSet hB v) := by
  have hAB : witnessTupleA ≠ witnessTupleB := by
    intro heq
    have h0 := congrArg (fun F : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ ↦ F 0 0 1) heq
    norm_num [witnessTupleA, witnessTupleB] at h0
  have hA01 : witnessTupleA 0 ≠ witnessTupleA 1 := by
    intro heq
    have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 0 1) heq
    norm_num [witnessTupleA] at h01
  have htfae := tfae_areSimultaneouslySimilar witnessTupleA_comm witnessVecU_cyclic
    witnessTupleB_comm
  exact ⟨witnessTupleA, witnessTupleB, witnessVecU, witnessTupleA_comm, witnessTupleB_comm,
    hAB, hA01, witnessVecU_cyclic, witnessVecU_span_ne_top, witnessTupleA_not_one_cyclic,
    witnessTuple_sim, (htfae.out 1 2).mp witnessTuple_sim, (htfae.out 1 3).mp witnessTuple_sim⟩

end MatrixWitness

end MatrixTuple

end Papers.arxiv_2305_01196
