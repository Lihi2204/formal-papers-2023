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

public import Papers.arxiv_2305_01196.HardyExample
public import Papers.arxiv_2305_01196.HolomorphicSpace
public import Papers.arxiv_2305_01196.MatrixSyzygy

import Papers.arxiv_2305_01196.FiniteDim
import Papers.arxiv_2305_01196.MainTheorem

/-!
# Applications: Holomorphic Coordinate Multiplication and Matrix Basis Similarity Criteria

This module formalizes the two applications in Section 4 of Kouchekian and Shekhtman,
*On simultaneous similarity of families of commuting operators* (`arXiv:2305.01196v1`), together
with concrete unconditional realizations on multivariate polydisc Hardy spaces, the classical
univariate disk Hardy space, and joint intended-domain non-vacuity witnesses:

1. **Simultaneous similarity to coordinate multiplication on holomorphic function spaces**
   (`Papers.arxiv_2305_01196.areSimultaneouslySimilar_coordMul_iff`,
   `Papers.arxiv_2305_01196.areSimultaneouslySimilar_coordMul_iff_exists_cyclic`,
   `Papers.arxiv_2305_01196.exists_coordMul_areSimultaneouslySimilar_iff_of_continuous_eval`):
   on a complex Banach holomorphic function space `X` over `Ω ⊆ ℂᵐ` admitting a bounded
   coordinate-multiplication tuple `M = (M_{z₁}, ..., M_{zₘ})`, a commuting $m$-tuple `A` on `X` is
   simultaneously similar to `M` if and only if `A` is $1$-cyclic and admits a cyclic vector
   `u ∈ X` with symmetric two-sided polynomial-norm bounds
   `c⁻¹ ‖p‖_X ≤ ‖p(A) u‖_X ≤ c ‖p‖_X` for all `p ∈ ℂ[z₁, ..., zₘ]`; under continuous point
   evaluations and algebraic invariance under coordinate multiplication, the Closed Graph Theorem
   produces a unique such bounded tuple `M`.
2. **Concrete Hardy-space specializations and bidisk witness**
   (`Papers.arxiv_2305_01196.PolydiscHardy.isCommutingTuple_coordShift`,
   `Papers.arxiv_2305_01196.PolydiscHardy.toHardyMultidiskEquiv_polyInSpace`,
   `Papers.arxiv_2305_01196.PolydiscHardy.isCyclicTuple_coordShift_constVec`,
   `Papers.arxiv_2305_01196.PolydiscHardy.areSimultaneouslySimilar_coordMul_iff`,
   `Papers.arxiv_2305_01196.PolydiscHardy.areSimultaneouslySimilar_coordShift_iff`,
   `Papers.arxiv_2305_01196.PolydiscHardy.exists_simultaneouslySimilar_coordMul_bidisk_witness`,
   `Papers.arxiv_2305_01196.DiskHardy.areSimultaneouslySimilar_mulZ_iff`):
   unconditional specializations to coordinate multiplication on the canonical polydisc Hardy space
   `Complex.PolydiscHardySpace m`, coordinate shifts on `HardyMultidisk.HardySpace (Fin m) ℂ`, and
   the multiplication-by-$z$ shift `Papers.arxiv_2305_01196.DiskHardy.mulZ` on $H^2(\mathbb{D})$,
   together with an explicit non-isometric conjugate witness on the infinite-dimensional bidisk
   Hardy space `Complex.PolydiscHardySpace 2`.
3. **Basis characterization of simultaneous similarity in finite dimensions and for matrices**
   (`Papers.arxiv_2305_01196.areSimultaneouslySimilar_iff_exists_basis_vanishing_eq`,
   `MatrixTuple.areSimultaneouslySimilar_iff_exists_basis_polyVanishingSet_eq`, and
   `MatrixTuple.exists_simultaneouslySimilar_basis_witness` in `Papers.arxiv_2305_01196`):
   two commuting $m$-tuples `A` and `B` on an $N$-dimensional complex normed space with fixed basis
   `e` (in particular, commuting $m$-tuples of $N \times N$ complex matrices with the standard basis
   of $\mathbb{C}^N$) are simultaneously similar if and only if there exists a basis `v` having the
   same polynomial vanishing syzygy set as `(A, e)`, accompanied by an explicit non-degenerate
   witness for $m = 2$, $N = 3$ with a genuinely non-standard intertwining basis.

## Main declarations

* `Papers.arxiv_2305_01196.areSimultaneouslySimilar_coordMul_iff`,
  `Papers.arxiv_2305_01196.areSimultaneouslySimilar_coordMul_iff_exists_cyclic`,
  `Papers.arxiv_2305_01196.exists_coordMul_areSimultaneouslySimilar_iff_of_continuous_eval`:
  characterization of simultaneous similarity to coordinate multiplication on Banach holomorphic
  function spaces.
* `Papers.arxiv_2305_01196.PolydiscHardy.isCommutingTuple_coordShift`,
  `Papers.arxiv_2305_01196.PolydiscHardy.toHardyMultidiskEquiv_polyInSpace`,
  `Papers.arxiv_2305_01196.PolydiscHardy.isCyclicTuple_coordShift_constVec`,
  `Papers.arxiv_2305_01196.PolydiscHardy.areSimultaneouslySimilar_coordMul_iff`,
  `Papers.arxiv_2305_01196.PolydiscHardy.areSimultaneouslySimilar_coordShift_iff`,
  `Papers.arxiv_2305_01196.PolydiscHardy.exists_simultaneouslySimilar_coordMul_bidisk_witness`,
  `Papers.arxiv_2305_01196.DiskHardy.areSimultaneouslySimilar_mulZ_iff`: unconditional
  Hardy-space realizations and infinite-dimensional bidisk witness.
* `Papers.arxiv_2305_01196.areSimultaneouslySimilar_iff_exists_basis_vanishing_eq`,
  `MatrixTuple.areSimultaneouslySimilar_iff_exists_basis_polyVanishingSet_eq`,
  `MatrixTuple.exists_simultaneouslySimilar_basis_witness` (in `Papers.arxiv_2305_01196`):
  finite-dimensional and $N \times N$ matrix basis-syzygy characterizations of simultaneous
  similarity and explicit $\mathbb{C}^3$ witness.

## Source correspondence

* `main.tex` (`arXiv:2305.01196v1`):
  - Section 4, first unlabelled Corollary (Corollary 4.1, lines 328–350):
    `Papers.arxiv_2305_01196.areSimultaneouslySimilar_coordMul_iff`,
    `Papers.arxiv_2305_01196.areSimultaneouslySimilar_coordMul_iff_exists_cyclic`,
    `Papers.arxiv_2305_01196.exists_coordMul_areSimultaneouslySimilar_iff_of_continuous_eval`,
    `Papers.arxiv_2305_01196.PolydiscHardy.areSimultaneouslySimilar_coordMul_iff`,
    `Papers.arxiv_2305_01196.PolydiscHardy.areSimultaneouslySimilar_coordShift_iff`,
    `Papers.arxiv_2305_01196.DiskHardy.areSimultaneouslySimilar_mulZ_iff`.
  - Section 4, second unlabelled Corollary (Corollary 4.2, lines 353–370):
    `Papers.arxiv_2305_01196.areSimultaneouslySimilar_iff_exists_basis_vanishing_eq`,
    `MatrixTuple.areSimultaneouslySimilar_iff_exists_basis_polyVanishingSet_eq`
    (in `Papers.arxiv_2305_01196`).

## Formalization notes

* In Section 4 (lines 328–350), the source assumes without explicit statement that coordinate
  multiplication $M_{z_j} : f \mapsto z_j f$ leaves $\mathcal{X}(\Omega)$ invariant and defines a
  bounded linear operator. As established in `Papers/arxiv_2305_01196/HolomorphicSpace.lean` and
  `Papers/arxiv_2305_01196/HolomorphicErrata.lean`, both properties are independent of the stated
  axioms; accordingly, `Papers.arxiv_2305_01196.areSimultaneouslySimilar_coordMul_iff` takes a
  bounded realization `M` explicitly, while
  `Papers.arxiv_2305_01196.exists_coordMul_areSimultaneouslySimilar_iff_of_continuous_eval`
  derives `M` uniquely from algebraic invariance and continuous point evaluations via the Closed
  Graph Theorem (see `Papers/arxiv_2305_01196/README.md`, `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2305_01196

open scoped InnerProductSpace

/-! ### Part 1: Simultaneous similarity to coordinate multiplication on holomorphic spaces -/

section CoordMulSimilarity

private theorem areSimultaneouslySimilar_iff_exists_cyclic_one
    {m : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {M A : Fin m → (X →L[ℂ] X)} (hM : IsCommutingTuple M) {u₀ : X}
    (hu₀ : IsCyclicTuple hM (fun _ : Fin 1 ↦ u₀)) (hA : IsCommutingTuple A) :
    AreSimultaneouslySimilar A M ↔
      ∃ u : X, IsCyclicTuple hA (fun _ : Fin 1 ↦ u) ∧
        ∃ c : ℝ, 0 < c ∧ ∀ p : MvPolynomial (Fin m) ℂ,
          c⁻¹ * ‖(MvPolynomial.aevalOfCommute (R := ℂ) hM p) u₀‖ ≤
            ‖(MvPolynomial.aevalOfCommute (R := ℂ) hA p) u‖ ∧
          ‖(MvPolynomial.aevalOfCommute (R := ℂ) hA p) u‖ ≤
            c * ‖(MvPolynomial.aevalOfCommute (R := ℂ) hM p) u₀‖ := by
  rw [areSimultaneouslySimilar_comm,
    areSimultaneouslySimilar_iff_exists_isCyclicTuple_norm_le hM hu₀ hA]
  constructor
  · rintro ⟨v, hv, hnorm⟩
    rw [exists_pos_inv_norm_le_comm] at hnorm
    rcases hnorm with ⟨c, hc, hp⟩
    have hv_eq : (fun _ : Fin 1 ↦ v 0) = v := funext fun i ↦ by fin_cases i; rfl
    refine ⟨v 0, by rwa [hv_eq], c, hc, fun p ↦ ?_⟩
    simpa only [polyTupleCombination_apply, Fin.sum_univ_one] using hp (fun _ : Fin 1 ↦ p)
  · rintro ⟨u, hu, c, hc, hp⟩
    refine ⟨fun _ : Fin 1 ↦ u, hu, ?_⟩
    rw [exists_pos_inv_norm_le_comm]
    refine ⟨c, hc, fun p ↦ ?_⟩
    simpa only [polyTupleCombination_apply, Fin.sum_univ_one] using hp (p 0)

private theorem areSimultaneouslySimilar_iff_isKCyclic_one
    {m : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {M A : Fin m → (X →L[ℂ] X)} (hM : IsCommutingTuple M) {u₀ : X}
    (hu₀ : IsCyclicTuple hM (fun _ : Fin 1 ↦ u₀)) (hA : IsCommutingTuple A) :
    AreSimultaneouslySimilar A M ↔
      IsKCyclic 1 hA ∧
        ∃ u : X, IsCyclicTuple hA (fun _ : Fin 1 ↦ u) ∧
          ∃ c : ℝ, 0 < c ∧ ∀ p : MvPolynomial (Fin m) ℂ,
            c⁻¹ * ‖(MvPolynomial.aevalOfCommute (R := ℂ) hM p) u₀‖ ≤
              ‖(MvPolynomial.aevalOfCommute (R := ℂ) hA p) u‖ ∧
            ‖(MvPolynomial.aevalOfCommute (R := ℂ) hA p) u‖ ≤
              c * ‖(MvPolynomial.aevalOfCommute (R := ℂ) hM p) u₀‖ := by
  rw [areSimultaneouslySimilar_iff_exists_cyclic_one hM hu₀ hA]
  exact ⟨fun ⟨u, hu, h⟩ ↦ ⟨hu.isKCyclic, u, hu, h⟩, fun ⟨_, h⟩ ↦ h⟩

variable {m : ℕ} {Ω : Set (Fin m → ℂ)} {X : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [FunLike X (Fin m → ℂ) ℂ] [IsHolomorphicFunctionSpace Ω X]

/-- **Simultaneous similarity to coordinate multiplication on a holomorphic Banach space**
(without the redundant `IsKCyclic 1 hA` conjunct): if `M` realizes bounded coordinate
multiplication on a complex Banach holomorphic function space `X` over `Ω`, then a commuting
$m$-tuple `A` on `X` is simultaneously similar to `M` if and only if there exist a cyclic vector
`u : X` for `A` and a constant `c > 0` such that
`c⁻¹ * ‖polyInSpace Ω X p‖ ≤ ‖p(A) u‖ ≤ c * ‖polyInSpace Ω X p‖` for every `p ∈ ℂ[z₁, ..., zₘ]`. -/
theorem areSimultaneouslySimilar_coordMul_iff_exists_cyclic
    {M A : Fin m → (X →L[ℂ] X)}
    (hM : ∀ (j : Fin m) (f : X) (z : Fin m → ℂ), z ∈ Ω → (M j f) z = z j * f z)
    (hA : IsCommutingTuple A) :
    AreSimultaneouslySimilar A M ↔
      ∃ u : X, IsCyclicTuple hA (fun _ : Fin 1 ↦ u) ∧
        ∃ c : ℝ, 0 < c ∧ ∀ p : MvPolynomial (Fin m) ℂ,
          c⁻¹ * ‖polyInSpace Ω X p‖ ≤ ‖(MvPolynomial.aevalOfCommute (R := ℂ) hA p) u‖ ∧
            ‖(MvPolynomial.aevalOfCommute (R := ℂ) hA p) u‖ ≤ c * ‖polyInSpace Ω X p‖ := by
  simpa only [aevalOfCommute_coordMul_one hM] using
    areSimultaneouslySimilar_iff_exists_cyclic_one
      (isCommutingTuple_of_coordMul hM) (isCyclicTuple_coordMul_one hM) hA

/-- **Simultaneous similarity to coordinate multiplication on a holomorphic Banach space**: if `M`
realizes bounded coordinate multiplication on a complex Banach holomorphic function space `X` over
`Ω`, then a commuting $m$-tuple `A` on `X` is simultaneously similar to `M` if and only if `A` is
$1$-cyclic and admits a cyclic vector `u : X` and a constant `c > 0` such that
`c⁻¹ * ‖polyInSpace Ω X p‖ ≤ ‖p(A) u‖ ≤ c * ‖polyInSpace Ω X p‖` for every `p ∈ ℂ[z₁, ..., zₘ]`. -/
theorem areSimultaneouslySimilar_coordMul_iff
    {M A : Fin m → (X →L[ℂ] X)}
    (hM : ∀ (j : Fin m) (f : X) (z : Fin m → ℂ), z ∈ Ω → (M j f) z = z j * f z)
    (hA : IsCommutingTuple A) :
    AreSimultaneouslySimilar A M ↔
      IsKCyclic 1 hA ∧
        ∃ u : X, IsCyclicTuple hA (fun _ : Fin 1 ↦ u) ∧
          ∃ c : ℝ, 0 < c ∧ ∀ p : MvPolynomial (Fin m) ℂ,
            c⁻¹ * ‖polyInSpace Ω X p‖ ≤ ‖(MvPolynomial.aevalOfCommute (R := ℂ) hA p) u‖ ∧
              ‖(MvPolynomial.aevalOfCommute (R := ℂ) hA p) u‖ ≤ c * ‖polyInSpace Ω X p‖ := by
  simpa only [aevalOfCommute_coordMul_one hM] using
    areSimultaneouslySimilar_iff_isKCyclic_one
      (isCommutingTuple_of_coordMul hM) (isCyclicTuple_coordMul_one hM) hA

/-- Under continuous point evaluations on `Ω` and algebraic invariance of `X` under every coordinate
multiplication `f ↦ z_j f`, there exists a unique bounded operator tuple `M : Fin m → (X →L[ℂ] X)`
realizing coordinate multiplication on `Ω`, and every commuting $m$-tuple `A` on `X` satisfies the
cyclic two-sided polynomial-norm characterization of simultaneous similarity to `M`. -/
theorem exists_coordMul_areSimultaneouslySimilar_iff_of_continuous_eval
    (heval : ∀ z ∈ Ω, Continuous fun f : X ↦ f z)
    (hinv : ∀ (j : Fin m) (f : X), ∃ g : X, ∀ z ∈ Ω, g z = z j * f z) :
    ∃! M : Fin m → (X →L[ℂ] X),
      (∀ (j : Fin m) (f : X) (z : Fin m → ℂ), z ∈ Ω → (M j f) z = z j * f z) ∧
        ∀ (A : Fin m → (X →L[ℂ] X)) (hA : IsCommutingTuple A),
          AreSimultaneouslySimilar A M ↔
            IsKCyclic 1 hA ∧
              ∃ u : X, IsCyclicTuple hA (fun _ : Fin 1 ↦ u) ∧
                ∃ c : ℝ, 0 < c ∧ ∀ p : MvPolynomial (Fin m) ℂ,
                  c⁻¹ * ‖polyInSpace Ω X p‖ ≤
                    ‖(MvPolynomial.aevalOfCommute (R := ℂ) hA p) u‖ ∧
                  ‖(MvPolynomial.aevalOfCommute (R := ℂ) hA p) u‖ ≤
                    c * ‖polyInSpace Ω X p‖ := by
  let M : Fin m → (X →L[ℂ] X) :=
    fun j ↦ (exists_bounded_coordMul_of_continuous_eval heval j (hinv j)).choose
  have hM : ∀ (j : Fin m) (f : X) (z : Fin m → ℂ), z ∈ Ω → (M j f) z = z j * f z :=
    fun j ↦ (exists_bounded_coordMul_of_continuous_eval heval j (hinv j)).choose_spec
  refine ⟨M, ⟨hM, fun A hA ↦ areSimultaneouslySimilar_coordMul_iff hM hA⟩, fun M' ⟨hM', _⟩ ↦ ?_⟩
  funext j
  ext f
  exact IsHolomorphicFunctionSpace.ext_on (Ω := Ω) fun z hz ↦
    (hM' j f z hz).trans (hM j f z hz).symm

end CoordMulSimilarity

/-! ### Part 2: Unconditional Hardy-space specializations and bidisk witness -/

namespace PolydiscHardy

open HardyMultidisk

/-- The coordinate shifts `coordShift (Fin m) ℂ` form a commuting $m$-tuple on
`HardySpace (Fin m) ℂ`. -/
theorem isCommutingTuple_coordShift (m : ℕ) :
    IsCommutingTuple (coordShift (Fin m) ℂ) :=
  fun i j ↦ coordShift_comm i j

private theorem toHardyMultidiskEquiv_aevalOfCommute_coordMul (m : ℕ)
    (p : MvPolynomial (Fin m) ℂ) (f : Complex.PolydiscHardySpace m) :
    Complex.PolydiscHardySpace.toHardyMultidiskEquiv m
        ((MvPolynomial.aevalOfCommute (R := ℂ)
          (isCommutingTuple_of_coordMul
            (Ω := unitPolydisc m)
            (fun j g _ hz ↦ coordMul_apply_of_mem m j g hz)) p) f) =
      (MvPolynomial.aevalOfCommute (R := ℂ) (isCommutingTuple_coordShift m) p)
        (Complex.PolydiscHardySpace.toHardyMultidiskEquiv m f) := by
  induction p using MvPolynomial.induction_on generalizing f with
  | C c =>
    rw [MvPolynomial.aevalOfCommute_C, MvPolynomial.aevalOfCommute_C,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      smul_apply, smul_apply, one_apply_eq_self, one_apply_eq_self, map_smul]
  | add p q ihp ihq =>
    rw [map_add, map_add, add_apply, add_apply, map_add, ihp f, ihq f]
  | mul_X p j ih =>
    rw [map_mul, map_mul, MvPolynomial.aevalOfCommute_X, MvPolynomial.aevalOfCommute_X,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ih (coordMul m j f), toHardyMultidiskEquiv_coordMul]

/-- Under the linear isometry `Complex.PolydiscHardySpace.toHardyMultidiskEquiv m`, the polynomial
embedding `polyInSpace` on `Complex.PolydiscHardySpace m` corresponds to evaluating
`MvPolynomial.aevalOfCommute` at `coordShift (Fin m) ℂ` on the constant vector
`constVec (Fin m) 1`. -/
theorem toHardyMultidiskEquiv_polyInSpace (m : ℕ) (p : MvPolynomial (Fin m) ℂ) :
    Complex.PolydiscHardySpace.toHardyMultidiskEquiv m
        (polyInSpace (unitPolydisc m) (Complex.PolydiscHardySpace m) p) =
      (MvPolynomial.aevalOfCommute (R := ℂ) (isCommutingTuple_coordShift m) p)
        (constVec (Fin m) (1 : ℂ)) := by
  rw [← aevalOfCommute_coordMul_one
      (Ω := unitPolydisc m) (fun j f _ hz ↦ coordMul_apply_of_mem m j f hz) p,
    toHardyMultidiskEquiv_aevalOfCommute_coordMul, toHardyMultidiskEquiv_polyInSpace_one]

/-- The constant vector `constVec (Fin m) 1` is a cyclic vector (`1`-tuple) for
`coordShift (Fin m) ℂ` on `HardySpace (Fin m) ℂ`. -/
theorem isCyclicTuple_coordShift_constVec (m : ℕ) :
    IsCyclicTuple (isCommutingTuple_coordShift m)
      (fun _ : Fin 1 ↦ constVec (Fin m) (1 : ℂ)) := by
  rw [isCyclicTuple_iff_denseRange]
  have hrange :
      Set.range (polyTupleCombination (isCommutingTuple_coordShift m)
        (fun _ : Fin 1 ↦ constVec (Fin m) (1 : ℂ))) =
        Set.range ((Complex.PolydiscHardySpace.toHardyMultidiskEquiv m) ∘
          polyInSpace (unitPolydisc m) (Complex.PolydiscHardySpace m)) := by
    ext g
    simp only [Set.mem_range, Function.comp_apply]
    refine ⟨fun ⟨p, hp⟩ ↦ ⟨p 0, ?_⟩, fun ⟨p, hp⟩ ↦ ⟨fun _ ↦ p, ?_⟩⟩
    · rw [toHardyMultidiskEquiv_polyInSpace]
      simpa only [polyTupleCombination_apply, Fin.sum_univ_one] using hp
    · rw [polyTupleCombination_apply, Fin.sum_univ_one,
        ← toHardyMultidiskEquiv_polyInSpace, hp]
  rw [DenseRange, hrange]
  exact (Complex.PolydiscHardySpace.toHardyMultidiskEquiv m).surjective.denseRange.comp
    (denseRange_polyInSpace (Ω := unitPolydisc m) (X := Complex.PolydiscHardySpace m))
    (Complex.PolydiscHardySpace.toHardyMultidiskEquiv m).continuous

/-- Unconditional characterization of simultaneous similarity to coordinate multiplication
`coordMul m` on the polydisc Hardy space `Complex.PolydiscHardySpace m`. -/
theorem areSimultaneouslySimilar_coordMul_iff {m : ℕ}
    {A : Fin m → (Complex.PolydiscHardySpace m →L[ℂ] Complex.PolydiscHardySpace m)}
    (hA : IsCommutingTuple A) :
    AreSimultaneouslySimilar A (coordMul m) ↔
      IsKCyclic 1 hA ∧
        ∃ u : Complex.PolydiscHardySpace m,
          IsCyclicTuple hA (fun _ : Fin 1 ↦ u) ∧
          ∃ c : ℝ, 0 < c ∧ ∀ p : MvPolynomial (Fin m) ℂ,
            c⁻¹ * ‖polyInSpace (unitPolydisc m) (Complex.PolydiscHardySpace m) p‖ ≤
              ‖(MvPolynomial.aevalOfCommute (R := ℂ) hA p) u‖ ∧
            ‖(MvPolynomial.aevalOfCommute (R := ℂ) hA p) u‖ ≤
              c * ‖polyInSpace (unitPolydisc m) (Complex.PolydiscHardySpace m) p‖ :=
  Papers.arxiv_2305_01196.areSimultaneouslySimilar_coordMul_iff
    (Ω := unitPolydisc m) (fun j f _ hz ↦ coordMul_apply_of_mem m j f hz) hA

/-- Unconditional characterization of simultaneous similarity to the coordinate-shift tuple
`coordShift (Fin m) ℂ` on `HardySpace (Fin m) ℂ`. -/
theorem areSimultaneouslySimilar_coordShift_iff {m : ℕ}
    {A : Fin m → (HardySpace (Fin m) ℂ →L[ℂ] HardySpace (Fin m) ℂ)}
    (hA : IsCommutingTuple A) :
    AreSimultaneouslySimilar A (coordShift (Fin m) ℂ) ↔
      IsKCyclic 1 hA ∧
        ∃ u : HardySpace (Fin m) ℂ,
          IsCyclicTuple hA (fun _ : Fin 1 ↦ u) ∧
          ∃ c : ℝ, 0 < c ∧ ∀ p : MvPolynomial (Fin m) ℂ,
            c⁻¹ * ‖(MvPolynomial.aevalOfCommute (R := ℂ)
                (isCommutingTuple_coordShift m) p) (constVec (Fin m) 1)‖ ≤
              ‖(MvPolynomial.aevalOfCommute (R := ℂ) hA p) u‖ ∧
            ‖(MvPolynomial.aevalOfCommute (R := ℂ) hA p) u‖ ≤
              c * ‖(MvPolynomial.aevalOfCommute (R := ℂ)
                (isCommutingTuple_coordShift m) p) (constVec (Fin m) 1)‖ :=
  areSimultaneouslySimilar_iff_isKCyclic_one
    (isCommutingTuple_coordShift m) (isCyclicTuple_coordShift_constVec m) hA

section BidiskWitness

private noncomputable def bidiskProjZero :
    HardySpace (Fin 2) ℂ →L[ℂ] HardySpace (Fin 2) ℂ :=
  (constVecCLM (Fin 2) ℂ).toContinuousLinearMap.comp
    (innerSL ℂ (constVec (Fin 2) (1 : ℂ)))

private lemma bidiskProjZero_apply (f : HardySpace (Fin 2) ℂ) :
    bidiskProjZero f = constVec (Fin 2) (f 0) := by
  change constVec (Fin 2) ⟪monomialVec (Fin 2) 0 (1 : ℂ), f⟫_ℂ = constVec (Fin 2) (f 0)
  rw [inner_monomialVec_left]
  simp

private lemma bidiskProjZero_idem (f : HardySpace (Fin 2) ℂ) :
    bidiskProjZero (bidiskProjZero f) = bidiskProjZero f := by
  rw [bidiskProjZero_apply, bidiskProjZero_apply, constVec_apply]
  simp

private noncomputable def bidiskHardyScaleFwd :
    HardySpace (Fin 2) ℂ →L[ℂ] HardySpace (Fin 2) ℂ :=
  ContinuousLinearMap.id ℂ (HardySpace (Fin 2) ℂ) + bidiskProjZero

private noncomputable def bidiskHardyScaleBwd :
    HardySpace (Fin 2) ℂ →L[ℂ] HardySpace (Fin 2) ℂ :=
  ContinuousLinearMap.id ℂ (HardySpace (Fin 2) ℂ) - (2⁻¹ : ℂ) • bidiskProjZero

private noncomputable def bidiskHardyScaleEquiv :
    HardySpace (Fin 2) ℂ ≃L[ℂ] HardySpace (Fin 2) ℂ :=
  ContinuousLinearEquiv.equivOfInverse bidiskHardyScaleFwd bidiskHardyScaleBwd
    (fun f ↦ by
      simp only [bidiskHardyScaleFwd, bidiskHardyScaleBwd, sub_apply, add_apply,
        ContinuousLinearMap.id_apply, smul_apply, map_add, bidiskProjZero_idem]
      module)
    (fun f ↦ by
      simp only [bidiskHardyScaleFwd, bidiskHardyScaleBwd, sub_apply, add_apply,
        ContinuousLinearMap.id_apply, smul_apply, map_sub, map_smul, bidiskProjZero_idem]
      module)

private noncomputable def bidiskScaleZeroEquiv :
    Complex.PolydiscHardySpace 2 ≃L[ℂ] Complex.PolydiscHardySpace 2 :=
  (Complex.PolydiscHardySpace.toHardyMultidiskEquiv 2).toContinuousLinearEquiv.trans
    (bidiskHardyScaleEquiv.trans
      (Complex.PolydiscHardySpace.toHardyMultidiskEquiv 2).symm.toContinuousLinearEquiv)

private lemma bidiskHardyScaleEquiv_symm_constVec :
    bidiskHardyScaleEquiv.symm (constVec (Fin 2) (1 : ℂ)) =
      (2⁻¹ : ℂ) • constVec (Fin 2) (1 : ℂ) := by
  change bidiskHardyScaleBwd (constVec (Fin 2) (1 : ℂ)) = _
  simp only [bidiskHardyScaleBwd, sub_apply, ContinuousLinearMap.id_apply, smul_apply,
    bidiskProjZero_apply, constVec_apply, ↓reduceIte]
  module

private lemma bidiskHardyScaleEquiv_monomialVec_of_ne_zero {α : Fin 2 →₀ ℕ} (hα : α ≠ 0) (c : ℂ) :
    bidiskHardyScaleEquiv (monomialVec (Fin 2) α c) = monomialVec (Fin 2) α c := by
  change bidiskHardyScaleFwd (monomialVec (Fin 2) α c) = _
  simp only [bidiskHardyScaleFwd, add_apply, ContinuousLinearMap.id_apply, bidiskProjZero_apply,
    monomialVec_apply_ne hα.symm, constVec_def, monomialVec_zero_right, add_zero]

/-- Concrete infinite-dimensional non-vacuity witness on the bidisk Hardy space
`Complex.PolydiscHardySpace 2`: `Complex.PolydiscHardySpace 2` is not finite-dimensional over `ℂ`,
point evaluations on `unitPolydisc 2` are continuous, and conjugating `coordMul 2` by the
non-isometric constant-mode scaling equivalence `bidiskScaleZeroEquiv` yields a commuting pair
`A ≠ coordMul 2` that is simultaneously similar to `coordMul 2` and satisfies the full cyclic
two-sided polynomial-norm characterization. -/
theorem exists_simultaneouslySimilar_coordMul_bidisk_witness :
    ¬ FiniteDimensional ℂ (Complex.PolydiscHardySpace 2) ∧
      (∀ z ∈ unitPolydisc 2, Continuous fun f : Complex.PolydiscHardySpace 2 ↦ f z) ∧
      ∃ (A : Fin 2 → (Complex.PolydiscHardySpace 2 →L[ℂ] Complex.PolydiscHardySpace 2))
        (hA : IsCommutingTuple A),
        A ≠ coordMul 2 ∧
          AreSimultaneouslySimilar A (coordMul 2) ∧
          IsKCyclic 1 hA ∧
          ∃ u : Complex.PolydiscHardySpace 2,
            IsCyclicTuple hA (fun _ : Fin 1 ↦ u) ∧
            ∃ c : ℝ, 0 < c ∧ ∀ p : MvPolynomial (Fin 2) ℂ,
              c⁻¹ * ‖polyInSpace (unitPolydisc 2) (Complex.PolydiscHardySpace 2) p‖ ≤
                ‖(MvPolynomial.aevalOfCommute (R := ℂ) hA p) u‖ ∧
              ‖(MvPolynomial.aevalOfCommute (R := ℂ) hA p) u‖ ≤
                c * ‖polyInSpace (unitPolydisc 2) (Complex.PolydiscHardySpace 2) p‖ := by
  refine ⟨not_finiteDimensional_polydiscHardySpace (by norm_num),
    fun _ hz ↦ continuous_eval 2 hz, ?_⟩
  let A : Fin 2 → (Complex.PolydiscHardySpace 2 →L[ℂ] Complex.PolydiscHardySpace 2) :=
    fun j ↦ bidiskScaleZeroEquiv.toContinuousLinearMap * coordMul 2 j *
      bidiskScaleZeroEquiv.symm.toContinuousLinearMap
  have hsim_fwd : AreSimultaneouslySimilar (coordMul 2) A :=
    areSimultaneouslySimilar_iff_continuousLinearEquiv.mpr
      ⟨bidiskScaleZeroEquiv, fun _ ↦ rfl⟩
  have hsim : AreSimultaneouslySimilar A (coordMul 2) := hsim_fwd.symm
  have hA : IsCommutingTuple A :=
    hsim_fwd.isCommutingTuple
      (isCommutingTuple_of_coordMul
        (Ω := unitPolydisc 2) (fun j f _ hz ↦ coordMul_apply_of_mem 2 j f hz))
  have hne : A ≠ coordMul 2 := by
    intro heq
    let f₀ : Complex.PolydiscHardySpace 2 :=
      (Complex.PolydiscHardySpace.toHardyMultidiskEquiv 2).symm (constVec (Fin 2) (1 : ℂ))
    let α₁ : Fin 2 →₀ ℕ := Finsupp.single (0 : Fin 2) 1
    have hα₁_ne : α₁ ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
    have h0 := congrArg
      (fun T : Fin 2 → (Complex.PolydiscHardySpace 2 →L[ℂ] Complex.PolydiscHardySpace 2) ↦
        (Complex.PolydiscHardySpace.toHardyMultidiskEquiv 2 (T 0 f₀)) α₁) heq
    have hf₀ : Complex.PolydiscHardySpace.toHardyMultidiskEquiv 2 f₀ =
        constVec (Fin 2) (1 : ℂ) :=
      (Complex.PolydiscHardySpace.toHardyMultidiskEquiv 2).apply_symm_apply _
    have hM0 : (Complex.PolydiscHardySpace.toHardyMultidiskEquiv 2 (coordMul 2 0 f₀)) α₁ = 1 := by
      rw [toHardyMultidiskEquiv_coordMul, hf₀, constVec_def, coordShift_monomialVec, zero_add]
      exact monomialVec_apply_self α₁ (1 : ℂ)
    have hA0 : (Complex.PolydiscHardySpace.toHardyMultidiskEquiv 2 (A 0 f₀)) α₁ = (2⁻¹ : ℂ) := by
      have hstep : Complex.PolydiscHardySpace.toHardyMultidiskEquiv 2 (A 0 f₀) =
          bidiskHardyScaleEquiv
            (coordShift (Fin 2) ℂ 0
              (bidiskHardyScaleEquiv.symm (constVec (Fin 2) (1 : ℂ)))) := by
        change Complex.PolydiscHardySpace.toHardyMultidiskEquiv 2
          ((Complex.PolydiscHardySpace.toHardyMultidiskEquiv 2).symm
            (bidiskHardyScaleEquiv
              (Complex.PolydiscHardySpace.toHardyMultidiskEquiv 2
                (coordMul 2 0
                  ((Complex.PolydiscHardySpace.toHardyMultidiskEquiv 2).symm
                    (bidiskHardyScaleEquiv.symm
                      (Complex.PolydiscHardySpace.toHardyMultidiskEquiv 2 f₀))))))) = _
        rw [(Complex.PolydiscHardySpace.toHardyMultidiskEquiv 2).apply_symm_apply,
          toHardyMultidiskEquiv_coordMul,
          (Complex.PolydiscHardySpace.toHardyMultidiskEquiv 2).apply_symm_apply, hf₀]
      rw [hstep, bidiskHardyScaleEquiv_symm_constVec, map_smul, constVec_def,
        coordShift_monomialVec, zero_add, map_smul,
        bidiskHardyScaleEquiv_monomialVec_of_ne_zero hα₁_ne]
      simp
    rw [hA0, hM0] at h0
    norm_num at h0
  exact ⟨A, hA, hne, hsim, (areSimultaneouslySimilar_coordMul_iff hA).mp hsim⟩

end BidiskWitness

end PolydiscHardy

namespace DiskHardy

open TauCeti TauCeti.HardySpace

/-- Unconditional characterization of simultaneous similarity to the unilateral coordinate-shift
operator `mulZ` on the disk Hardy space `TauCeti.HardySpace`. -/
theorem areSimultaneouslySimilar_mulZ_iff
    {A : Fin 1 → (HardySpace →L[ℂ] HardySpace)}
    (hA : IsCommutingTuple A) :
    AreSimultaneouslySimilar A (fun _ : Fin 1 ↦ mulZ) ↔
      IsKCyclic 1 hA ∧
        ∃ u : HardySpace,
          IsCyclicTuple hA (fun _ : Fin 1 ↦ u) ∧
          ∃ c : ℝ, 0 < c ∧ ∀ p : MvPolynomial (Fin 1) ℂ,
            c⁻¹ * ‖(MvPolynomial.aevalOfCommute (R := ℂ)
                (isCommutingTuple_of_subsingleton (fun _ : Fin 1 ↦ mulZ)) p)
                (hardyBasis 0)‖ ≤
              ‖(MvPolynomial.aevalOfCommute (R := ℂ) hA p) u‖ ∧
            ‖(MvPolynomial.aevalOfCommute (R := ℂ) hA p) u‖ ≤
              c * ‖(MvPolynomial.aevalOfCommute (R := ℂ)
                (isCommutingTuple_of_subsingleton (fun _ : Fin 1 ↦ mulZ)) p)
                (hardyBasis 0)‖ :=
  areSimultaneouslySimilar_iff_isKCyclic_one
    (isCommutingTuple_of_subsingleton (fun _ : Fin 1 ↦ mulZ))
    isCyclicTuple_mulZ_one hA

end DiskHardy

/-! ### Part 3: Basis characterization of simultaneous similarity in finite dimensions -/

/-- **Finite-dimensional basis characterization of simultaneous similarity**: on a
finite-dimensional complex normed space `X` with basis `e : Module.Basis (Fin N) ℂ X`, two
commuting $m$-tuples `A` and `B` of linear operators on `X` are simultaneously similar if and only
if there exists a basis `v : Module.Basis (Fin N) ℂ X` with the same polynomial vanishing syzygy
set `polyVanishingSet hA e = polyVanishingSet hB v`. -/
theorem areSimultaneouslySimilar_iff_exists_basis_vanishing_eq
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    {m N : ℕ} (e : Module.Basis (Fin N) ℂ X)
    {A B : Fin m → (X →L[ℂ] X)}
    (hA : IsCommutingTuple A) (hB : IsCommutingTuple B) :
    AreSimultaneouslySimilar A B ↔
      ∃ v : Module.Basis (Fin N) ℂ X, polyVanishingSet hA e = polyVanishingSet hB v := by
  refine ⟨fun hsim ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩
  · rcases areSimultaneouslySimilar_iff_intertwine.mp hsim with ⟨S, hS⟩
    refine ⟨e.map S.toLinearEquiv, ?_⟩
    have hmap : ⇑(e.map S.toLinearEquiv) = fun j : Fin N ↦ S (e j) := by
      funext j
      exact e.map_apply S.toLinearEquiv j
    rw [hmap]
    exact (polyVanishingSet_map_continuousLinearEquiv hA hB S hS e).symm
  · exact (areSimultaneouslySimilar_iff_polyVanishingSet_eq_of_finiteDimensional
      hA (isCyclicTuple_of_basis hA e) hB).mpr ⟨v, isCyclicTuple_of_basis hB v, hv⟩

namespace MatrixTuple

/-- **Basis characterization of simultaneous similarity for commuting matrices**: two $m$-tuples
`A` and `B` of commuting $N \times N$ complex matrices are simultaneously similar if and only if
there exists a $\mathbb{C}$-basis `v` of `EuclideanSpace ℂ (Fin N)` whose polynomial vanishing
syzygy set for `B` coincides with that of `A` at the standard basis of $\mathbb{C}^N$. -/
theorem areSimultaneouslySimilar_iff_exists_basis_polyVanishingSet_eq
    {m N : ℕ} {A B : Fin m → Matrix (Fin N) (Fin N) ℂ}
    (hA : IsCommutingTuple A) (hB : IsCommutingTuple B) :
    AreSimultaneouslySimilar A B ↔
      ∃ v : Module.Basis (Fin N) ℂ (EuclideanSpace ℂ (Fin N)),
        polyVanishingSet hA (fun j : Fin N ↦ EuclideanSpace.single j (1 : ℂ)) =
          polyVanishingSet hB v := by
  let e : Module.Basis (Fin N) ℂ (EuclideanSpace ℂ (Fin N)) :=
    (EuclideanSpace.basisFun (Fin N) ℂ).toBasis
  have hstd : (fun j : Fin N ↦ EuclideanSpace.single j (1 : ℂ)) = ⇑e := by
    ext j i
    simp [e]
  rw [← areSimultaneouslySimilar_toEuclideanCLM_iff, hstd, polyVanishingSet_def]
  simpa only [polyVanishingSet_def] using
    areSimultaneouslySimilar_iff_exists_basis_vanishing_eq e
      (isCommutingTuple_toEuclideanCLM_iff.mpr hA) (isCommutingTuple_toEuclideanCLM_iff.mpr hB)

private lemma eq_of_polyVanishingSet_standardBasis_eq
    {m N : ℕ} {A B : Fin m → Matrix (Fin N) (Fin N) ℂ}
    (hA : IsCommutingTuple A) (hB : IsCommutingTuple B)
    (hvan : polyVanishingSet hA (fun j : Fin N ↦ EuclideanSpace.single j (1 : ℂ)) =
      polyVanishingSet hB (fun j : Fin N ↦ EuclideanSpace.single j (1 : ℂ))) :
    A = B := by
  classical
  funext ℓ
  ext i j
  let p : Fin N → MvPolynomial (Fin m) ℂ :=
    fun k ↦ (if k = j then MvPolynomial.X ℓ else 0) - MvPolynomial.C (A ℓ k j)
  have heval_coord : ∀ {C : Fin m → Matrix (Fin N) (Fin N) ℂ}
      (hC : IsCommutingTuple C) (r : Fin N),
      (∑ k : Fin N, Matrix.toEuclideanLin (MvPolynomial.aevalOfCommute (R := ℂ) hC (p k))
        (EuclideanSpace.single k (1 : ℂ))) r = C ℓ r j - A ℓ r j := fun {C} hC r ↦ by
    have hterm : ∀ k : Fin N,
        (Matrix.toEuclideanLin (MvPolynomial.aevalOfCommute (R := ℂ) hC (p k))
          (EuclideanSpace.single k (1 : ℂ))) r =
          (if k = j then C ℓ r j else 0) - (if k = r then A ℓ r j else 0) := fun k ↦ by
      change (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)
        (MvPolynomial.aevalOfCommute (R := ℂ) hC (p k))
        (EuclideanSpace.single k (1 : ℂ))) r = _
      rw [map_sub, map_sub, sub_apply, PiLp.sub_apply,
        MvPolynomial.aevalOfCommute_C, Algebra.algebraMap_eq_smul_one, map_smul, map_one,
        smul_apply, one_apply_eq_self, PiLp.smul_apply, smul_eq_mul]
      have hX : (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)
          (MvPolynomial.aevalOfCommute (R := ℂ) hC (if k = j then MvPolynomial.X ℓ else 0))
          (EuclideanSpace.single k (1 : ℂ))) r = if k = j then C ℓ r j else 0 := by
        split_ifs with hkj
        · subst hkj
          rw [MvPolynomial.aevalOfCommute_X]
          change (Matrix.toEuclideanLin (C ℓ) (EuclideanSpace.single k (1 : ℂ))) r = C ℓ r k
          simp [Matrix.toLpLin_apply, PiLp.ofLp_single]
        · simp
      have hC_term : A ℓ k j * (EuclideanSpace.single k (1 : ℂ)) r =
          if k = r then A ℓ r j else 0 := by
        split_ifs with hkr
        · subst hkr
          simp
        · simp [Ne.symm hkr]
      rw [hX, hC_term]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, hterm, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hpA : p ∈ polyVanishingSet hA (fun k : Fin N ↦ EuclideanSpace.single k (1 : ℂ)) := by
    rw [mem_polyVanishingSet_iff]
    ext r
    rw [heval_coord hA r, sub_self]
    rfl
  have hpB : p ∈ polyVanishingSet hB (fun k : Fin N ↦ EuclideanSpace.single k (1 : ℂ)) :=
    hvan ▸ hpA
  rw [mem_polyVanishingSet_iff] at hpB
  have hi := congrArg (fun x : EuclideanSpace ℂ (Fin N) ↦ x i) hpB
  rw [heval_coord hB i] at hi
  exact (sub_eq_zero.mp hi).symm

/-- Concrete non-degenerate joint witness on `EuclideanSpace ℂ (Fin 3)` (`m = 2`, `N = 3`): there
exist commuting $3 \times 3$ complex matrix pairs `A` and `B` with `A ≠ B`, `A 0 ≠ A 1`,
`AreSimultaneouslySimilar A B`, and a genuinely non-standard basis `v` of
`EuclideanSpace ℂ (Fin 3)` whose polynomial vanishing syzygy set for `B` matches that of `A` at the
standard basis. -/
theorem exists_simultaneouslySimilar_basis_witness :
    ∃ (A B : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ)
      (hA : IsCommutingTuple A)
      (hB : IsCommutingTuple B)
      (v : Module.Basis (Fin 3) ℂ (EuclideanSpace ℂ (Fin 3))),
      A ≠ B ∧
      A 0 ≠ A 1 ∧
      AreSimultaneouslySimilar A B ∧
      ⇑v ≠ (fun j : Fin 3 ↦ EuclideanSpace.single j (1 : ℂ)) ∧
      polyVanishingSet hA (fun j : Fin 3 ↦ EuclideanSpace.single j (1 : ℂ)) =
        polyVanishingSet hB v := by
  obtain ⟨A, B, _, hA, hB, hAB, hA01, _, _, _, hsim, _, _⟩ :=
    exists_simultaneouslySimilar_matrix_pair_witness
  obtain ⟨v, hv⟩ := (areSimultaneouslySimilar_iff_exists_basis_polyVanishingSet_eq hA hB).mp hsim
  have hv_ne : ⇑v ≠ (fun j : Fin 3 ↦ EuclideanSpace.single j (1 : ℂ)) := by
    intro heq
    rw [heq] at hv
    exact hAB (eq_of_polyVanishingSet_standardBasis_eq hA hB hv)
  exact ⟨A, B, hA, hB, v, hAB, hA01, hsim, hv_ne, hv⟩

end MatrixTuple

end Papers.arxiv_2305_01196
