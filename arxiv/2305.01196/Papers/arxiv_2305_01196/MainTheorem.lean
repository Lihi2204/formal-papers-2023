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

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Papers.arxiv_2305_01196.Defs

import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Simultaneous Similarity of $k$-Cyclic Commuting Operator Families on Banach Spaces

This module formalizes Section 2 of Kouchekian and Shekhtman, *On simultaneous similarity of
families of commuting operators* (`arXiv:2305.01196v1`), characterizing simultaneous similarity of
$k$-cyclic commuting $m$-tuples of bounded linear operators on an arbitrary complex Banach space:

1. **Banach open-mapping similarity criterion**
   (`Papers.arxiv_2305_01196.areSimultaneouslySimilar_iff_bijective`): over a complex Banach
   space `X`, simultaneous similarity of operator families `A, B : ι → (X →L[ℂ] X)` is equivalent
   to the existence of a bijective bounded linear operator `S : X →L[ℂ] X` intertwining `A` and
   `B`.
2. **Intertwining transfer of multi-cyclic subspaces and $k$-cyclicity**
   (`Papers.arxiv_2305_01196.aevalOfCommute_apply_continuousLinearEquiv`,
   `Papers.arxiv_2305_01196.continuousLinearEquiv_polyTupleCombination`,
   `Papers.arxiv_2305_01196.continuousLinearEquiv_symm_polyTupleCombination`,
   `Papers.arxiv_2305_01196.map_polyTupleSubmodule_continuousLinearEquiv`,
   `Papers.arxiv_2305_01196.norm_polyTupleCombination_le_opNorm_symm_mul`,
   `Papers.arxiv_2305_01196.norm_polyTupleCombination_map_le_opNorm_mul`,
   `Papers.arxiv_2305_01196.IsCyclicTuple.map_continuousLinearEquiv`,
   `Papers.arxiv_2305_01196.IsCyclicTuple.map_continuousLinearEquiv_norm_le`,
   `Papers.arxiv_2305_01196.AreSimultaneouslySimilar.isKCyclic_iff`): equivariance of
   polynomial-tuple evaluations under intertwining continuous linear equivalences, image identity
   $S(\mathcal{L}_{\mathbf{A}}(\mathbf{u})) = \mathcal{L}_{\mathbf{B}}(S\mathbf{u})$, preservation
   of cyclic $k$-tuples with explicit two-sided operator-norm bounds, and invariance of
   `IsKCyclic` under simultaneous similarity.
3. **Norm-equivalence criterion for simultaneous similarity**
   (`Papers.arxiv_2305_01196.areSimultaneouslySimilar_iff_exists_isCyclicTuple_norm_le`,
   `Papers.arxiv_2305_01196.exists_pos_inv_norm_le_comm`,
   `Papers.arxiv_2305_01196.exists_pos_inv_norm_le_iff_exists_two_pos_constants`,
   `Papers.arxiv_2305_01196.areSimultaneouslySimilar_iff_exists_isCyclicTuple_two_constants`): a
   commuting $m$-tuple `B` on a complex Banach space `X` is simultaneously similar to a commuting
   $m$-tuple `A` with cyclic $k$-tuple `u` if and only if `B` admits a cyclic $k$-tuple `v` such
   that `‖∑ j, pⱼ(A) uⱼ‖` and `‖∑ j, pⱼ(B) vⱼ‖` are uniformly comparable across all polynomial
   tuples `p`, formulated equivalently with symmetric constants `(c⁻¹, c)` or arbitrary positive
   constants `(c₁, c₂)`.
4. **Infinite-dimensional Hilbert-space witness**
   (`Papers.arxiv_2305_01196.exists_simultaneouslySimilar_isCyclicTuple_lp_two`): concrete joint
   non-vacuity witness on infinite-dimensional $\ell^2(\mathbb{N}, \mathbb{C})$ with $(m, k) =
   (2, 1)$ built from the unilateral right shift and its square conjugated by a non-isometric
   coordinate-scaling automorphism so that `A ≠ B`.

## Main declarations

* `Papers.arxiv_2305_01196.areSimultaneouslySimilar_iff_bijective`: bijective bounded
  intertwining characterization of simultaneous similarity on a complex Banach space.
* `Papers.arxiv_2305_01196.continuousLinearEquiv_polyTupleCombination`,
  `Papers.arxiv_2305_01196.continuousLinearEquiv_symm_polyTupleCombination`,
  `Papers.arxiv_2305_01196.map_polyTupleSubmodule_continuousLinearEquiv`: equivariance of
  `polyTupleCombination` and `polyTupleSubmodule` under an intertwining `X ≃L[ℂ] X`.
* `Papers.arxiv_2305_01196.IsCyclicTuple.map_continuousLinearEquiv`,
  `Papers.arxiv_2305_01196.IsCyclicTuple.map_continuousLinearEquiv_norm_le`,
  `Papers.arxiv_2305_01196.AreSimultaneouslySimilar.isKCyclic_iff`: transfer of cyclic
  $k$-tuples, two-sided norm comparability, and invariance of $k$-cyclicity across simultaneous
  similarity.
* `Papers.arxiv_2305_01196.areSimultaneouslySimilar_iff_exists_isCyclicTuple_norm_le`: main
  characterization of simultaneous similarity for $k$-cyclic commuting $m$-tuples on a complex
  Banach space.
* `Papers.arxiv_2305_01196.exists_pos_inv_norm_le_comm`,
  `Papers.arxiv_2305_01196.exists_pos_inv_norm_le_iff_exists_two_pos_constants`,
  `Papers.arxiv_2305_01196.areSimultaneouslySimilar_iff_exists_isCyclicTuple_two_constants`:
  symmetry and two-constant reformulation of the polynomial-norm comparability condition.
* `Papers.arxiv_2305_01196.exists_simultaneouslySimilar_isCyclicTuple_lp_two`: intended-domain
  joint witness on infinite-dimensional `lp (fun _ : ℕ ↦ ℂ) 2`.

## Source correspondence

* `main.tex` (`arXiv:2305.01196v1`):
  - Section 2,  and  (lines 144–154), together with proof steps
    , , , and  (lines 180–223):
    `Papers.arxiv_2305_01196.areSimultaneouslySimilar_iff_exists_isCyclicTuple_norm_le`.
  - Section 2, open-mapping invertibility reduction (line 191):
    `Papers.arxiv_2305_01196.areSimultaneouslySimilar_iff_bijective`.
  - Section 2, necessity identities , ,  and cyclic
    transfer (lines 156–176, 226):
    `Papers.arxiv_2305_01196.continuousLinearEquiv_polyTupleCombination`,
    `Papers.arxiv_2305_01196.continuousLinearEquiv_symm_polyTupleCombination`,
    `Papers.arxiv_2305_01196.map_polyTupleSubmodule_continuousLinearEquiv`,
    `Papers.arxiv_2305_01196.norm_polyTupleCombination_le_opNorm_symm_mul`,
    `Papers.arxiv_2305_01196.norm_polyTupleCombination_map_le_opNorm_mul`,
    `Papers.arxiv_2305_01196.IsCyclicTuple.map_continuousLinearEquiv`,
    `Papers.arxiv_2305_01196.IsCyclicTuple.map_continuousLinearEquiv_norm_le`.
  - Section 2, post-proof observations on symmetric vs. two-constant norm bounds and invariance of
    $k$-cyclicity (line 226):
    `Papers.arxiv_2305_01196.exists_pos_inv_norm_le_comm`,
    `Papers.arxiv_2305_01196.exists_pos_inv_norm_le_iff_exists_two_pos_constants`,
    `Papers.arxiv_2305_01196.areSimultaneouslySimilar_iff_exists_isCyclicTuple_two_constants`,
    `Papers.arxiv_2305_01196.AreSimultaneouslySimilar.isKCyclic_iff`.

## Formalization notes

None in Section 2 (see `Papers/arxiv_2305_01196/README.md`, `## Formalization Notes`, for
Section 4).
-/

public section

namespace Papers.arxiv_2305_01196

/-! ### 1. Banach-space invertibility and intertwining similarity -/

section BanachIntertwine

variable {ι X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- Over a complex Banach space `X`, two indexed families `A, B : ι → (X →L[ℂ] X)` of bounded
linear operators are simultaneously similar if and only if there exists a bijective bounded linear
operator `S : X →L[ℂ] X` intertwining `A` and `B` (`(B j).comp S = S.comp (A j)` for every `j`). -/
theorem areSimultaneouslySimilar_iff_bijective {A B : ι → (X →L[ℂ] X)} :
    AreSimultaneouslySimilar A B ↔
      ∃ S : X →L[ℂ] X, Function.Bijective S ∧ ∀ j, (B j).comp S = S.comp (A j) := by
  rw [areSimultaneouslySimilar_iff_intertwine]
  refine ⟨fun ⟨S, hS⟩ ↦ ⟨S.toContinuousLinearMap, S.bijective, hS⟩, fun ⟨S, hbij, hS⟩ ↦ ?_⟩
  rcases S.isUnit_iff_bijective.mpr hbij with ⟨U, rfl⟩
  exact ⟨ContinuousLinearEquiv.ofUnit U, hS⟩

end BanachIntertwine

/-! ### 2. Similarity transfer of polynomial combinations and multi-cyclicity -/

section SimilarityTransfer

variable {m k : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- If `S : X ≃L[ℂ] X` intertwines commuting $m$-tuples `A` and `B` via
`(B j).comp S = S.comp (A j)`, then `S` intertwines `p(A)` and `p(B)` for every multivariate
polynomial `p ∈ ℂ[z₁, ..., zₘ]`. -/
theorem aevalOfCommute_apply_continuousLinearEquiv
    {A B : Fin m → (X →L[ℂ] X)} (hA : IsCommutingTuple A)
    (hB : IsCommutingTuple B) (S : X ≃L[ℂ] X)
    (hS : ∀ j, (B j).comp S.toContinuousLinearMap = S.toContinuousLinearMap.comp (A j))
    (p : MvPolynomial (Fin m) ℂ) (x : X) :
    S ((MvPolynomial.aevalOfCommute (R := ℂ) hA p) x) =
      (MvPolynomial.aevalOfCommute (R := ℂ) hB p) (S x) := by
  have hU : ∀ j, B j =
      (S.toUnit : X →L[ℂ] X) * A j * (↑S.toUnit⁻¹ : X →L[ℂ] X) := fun j ↦ by
    ext y
    change (B j) y = S ((A j) (S.symm y))
    simpa only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply] using DFunLike.congr_fun (hS j) (S.symm y)
  have hconj : MvPolynomial.aevalOfCommute (R := ℂ) hB p =
      S.toContinuousLinearMap * MvPolynomial.aevalOfCommute (R := ℂ) hA p *
        S.symm.toContinuousLinearMap :=
    aevalOfCommute_conj_units hA hB S.toUnit hU p
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def] at hconj
  have happ := DFunLike.congr_fun hconj (S x)
  simpa only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply] using happ.symm

/-- Applying an intertwining continuous linear equivalence `S : X ≃L[ℂ] X` to a polynomial-tuple
combination `∑ j, pⱼ(A) uⱼ` yields `∑ j, pⱼ(B) (S uⱼ)`. -/
theorem continuousLinearEquiv_polyTupleCombination
    {A B : Fin m → (X →L[ℂ] X)} (hA : IsCommutingTuple A)
    (hB : IsCommutingTuple B) (S : X ≃L[ℂ] X)
    (hS : ∀ j, (B j).comp S.toContinuousLinearMap = S.toContinuousLinearMap.comp (A j))
    (u : Fin k → X) (p : Fin k → MvPolynomial (Fin m) ℂ) :
    S (polyTupleCombination hA u p) = polyTupleCombination hB (fun j ↦ S (u j)) p := by
  rw [polyTupleCombination_apply, polyTupleCombination_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦
    aevalOfCommute_apply_continuousLinearEquiv hA hB S hS (p j) (u j)

/-- Inverse intertwining identity `S⁻¹ (∑ j, pⱼ(B) (S uⱼ)) = ∑ j, pⱼ(A) uⱼ` for commuting
$m$-tuples `A` and `B` intertwined by `S : X ≃L[ℂ] X`. -/
theorem continuousLinearEquiv_symm_polyTupleCombination
    {A B : Fin m → (X →L[ℂ] X)} (hA : IsCommutingTuple A)
    (hB : IsCommutingTuple B) (S : X ≃L[ℂ] X)
    (hS : ∀ j, (B j).comp S.toContinuousLinearMap = S.toContinuousLinearMap.comp (A j))
    (u : Fin k → X) (p : Fin k → MvPolynomial (Fin m) ℂ) :
    S.symm (polyTupleCombination hB (fun j ↦ S (u j)) p) = polyTupleCombination hA u p := by
  rw [← continuousLinearEquiv_polyTupleCombination hA hB S hS u p, S.symm_apply_apply]

/-- An intertwining continuous linear equivalence `S : X ≃L[ℂ] X` maps the polynomial subspace
$\mathcal{L}_{\mathbf{A}}(\mathbf{u})$ onto $\mathcal{L}_{\mathbf{B}}(S\mathbf{u})$. -/
theorem map_polyTupleSubmodule_continuousLinearEquiv
    {A B : Fin m → (X →L[ℂ] X)} (hA : IsCommutingTuple A)
    (hB : IsCommutingTuple B) (S : X ≃L[ℂ] X)
    (hS : ∀ j, (B j).comp S.toContinuousLinearMap = S.toContinuousLinearMap.comp (A j))
    (u : Fin k → X) :
    (polyTupleSubmodule hA u).map (S : X →ₗ[ℂ] X) =
      polyTupleSubmodule hB (fun j ↦ S (u j)) := by
  rw [polyTupleSubmodule_def, polyTupleSubmodule_def, ← LinearMap.range_comp]
  congr 1
  exact LinearMap.ext fun p ↦ continuousLinearEquiv_polyTupleCombination hA hB S hS u p

/-- Upper norm estimate `‖∑ j, pⱼ(A) uⱼ‖ ≤ ‖S⁻¹‖ * ‖∑ j, pⱼ(B) (S uⱼ)‖` under an intertwining
continuous linear equivalence `S : X ≃L[ℂ] X`. -/
theorem norm_polyTupleCombination_le_opNorm_symm_mul
    {A B : Fin m → (X →L[ℂ] X)} (hA : IsCommutingTuple A)
    (hB : IsCommutingTuple B) (S : X ≃L[ℂ] X)
    (hS : ∀ j, (B j).comp S.toContinuousLinearMap = S.toContinuousLinearMap.comp (A j))
    (u : Fin k → X) (p : Fin k → MvPolynomial (Fin m) ℂ) :
    ‖polyTupleCombination hA u p‖ ≤
      ‖(S.symm : X →L[ℂ] X)‖ * ‖polyTupleCombination hB (fun j ↦ S (u j)) p‖ := by
  rw [← continuousLinearEquiv_symm_polyTupleCombination hA hB S hS u p]
  exact (S.symm : X →L[ℂ] X).le_opNorm _

/-- Forward norm estimate `‖∑ j, pⱼ(B) (S uⱼ)‖ ≤ ‖S‖ * ‖∑ j, pⱼ(A) uⱼ‖` under an intertwining
continuous linear equivalence `S : X ≃L[ℂ] X`. -/
theorem norm_polyTupleCombination_map_le_opNorm_mul
    {A B : Fin m → (X →L[ℂ] X)} (hA : IsCommutingTuple A)
    (hB : IsCommutingTuple B) (S : X ≃L[ℂ] X)
    (hS : ∀ j, (B j).comp S.toContinuousLinearMap = S.toContinuousLinearMap.comp (A j))
    (u : Fin k → X) (p : Fin k → MvPolynomial (Fin m) ℂ) :
    ‖polyTupleCombination hB (fun j ↦ S (u j)) p‖ ≤
      ‖(S : X →L[ℂ] X)‖ * ‖polyTupleCombination hA u p‖ := by
  rw [← continuousLinearEquiv_polyTupleCombination hA hB S hS u p]
  exact (S : X →L[ℂ] X).le_opNorm _

/-- An intertwining continuous linear equivalence `S : X ≃L[ℂ] X` carries any cyclic $k$-tuple `u`
for `A` to a cyclic $k$-tuple `fun j ↦ S (u j)` for `B`. -/
theorem IsCyclicTuple.map_continuousLinearEquiv
    {A B : Fin m → (X →L[ℂ] X)} {hA : IsCommutingTuple A}
    {u : Fin k → X} (hu : IsCyclicTuple hA u)
    (hB : IsCommutingTuple B) (S : X ≃L[ℂ] X)
    (hS : ∀ j, (B j).comp S.toContinuousLinearMap = S.toContinuousLinearMap.comp (A j)) :
    IsCyclicTuple hB (fun j ↦ S (u j)) := by
  rw [isCyclicTuple_iff_denseRange] at hu ⊢
  have hcomp : (polyTupleCombination hB (fun j ↦ S (u j)) : _ → X) =
      S ∘ polyTupleCombination hA u := by
    ext p
    exact (continuousLinearEquiv_polyTupleCombination hA hB S hS u p).symm
  rw [hcomp]
  exact S.surjective.denseRange.comp hu S.continuous

/-- If `S : X ≃L[ℂ] X` intertwines commuting $m$-tuples `A` and `B` and `u` is a cyclic $k$-tuple
for `A`, then `fun j ↦ S (u j)` is a cyclic $k$-tuple for `B` satisfying the symmetric two-sided
norm estimate with positive constant `c = max 1 (max ‖S‖ ‖S⁻¹‖)`. -/
theorem IsCyclicTuple.map_continuousLinearEquiv_norm_le
    {A B : Fin m → (X →L[ℂ] X)} {hA : IsCommutingTuple A}
    {u : Fin k → X} (hu : IsCyclicTuple hA u)
    (hB : IsCommutingTuple B) (S : X ≃L[ℂ] X)
    (hS : ∀ j, (B j).comp S.toContinuousLinearMap = S.toContinuousLinearMap.comp (A j)) :
    IsCyclicTuple hB (fun j ↦ S (u j)) ∧
      let c : ℝ := max 1 (max ‖(S : X →L[ℂ] X)‖ ‖(S.symm : X →L[ℂ] X)‖)
      0 < c ∧ ∀ p : Fin k → MvPolynomial (Fin m) ℂ,
        c⁻¹ * ‖polyTupleCombination hB (fun j ↦ S (u j)) p‖ ≤
          ‖polyTupleCombination hA u p‖ ∧
        ‖polyTupleCombination hA u p‖ ≤
          c * ‖polyTupleCombination hB (fun j ↦ S (u j)) p‖ := by
  refine ⟨hu.map_continuousLinearEquiv hB S hS, ?_⟩
  set c : ℝ := max 1 (max ‖(S : X →L[ℂ] X)‖ ‖(S.symm : X →L[ℂ] X)‖)
  have hc : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hS_le : ‖(S : X →L[ℂ] X)‖ ≤ c :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hSinv_le : ‖(S.symm : X →L[ℂ] X)‖ ≤ c :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨hc, fun p ↦ ⟨?_, ?_⟩⟩
  · have hfwd : ‖polyTupleCombination hB (fun j ↦ S (u j)) p‖ ≤
        c * ‖polyTupleCombination hA u p‖ :=
      (norm_polyTupleCombination_map_le_opNorm_mul hA hB S hS u p).trans
        (mul_le_mul_of_nonneg_right hS_le (norm_nonneg _))
    calc
      c⁻¹ * ‖polyTupleCombination hB (fun j ↦ S (u j)) p‖
          ≤ c⁻¹ * (c * ‖polyTupleCombination hA u p‖) :=
            mul_le_mul_of_nonneg_left hfwd (inv_nonneg.mpr hc.le)
      _ = ‖polyTupleCombination hA u p‖ := inv_mul_cancel_left₀ hc.ne' _
  · exact (norm_polyTupleCombination_le_opNorm_symm_mul hA hB S hS u p).trans
      (mul_le_mul_of_nonneg_right hSinv_le (norm_nonneg _))

/-- Simultaneously similar commuting $m$-tuples on a normed complex space are $k$-cyclic
simultaneously. -/
theorem AreSimultaneouslySimilar.isKCyclic_iff
    {A B : Fin m → (X →L[ℂ] X)} {hA : IsCommutingTuple A}
    {hB : IsCommutingTuple B}
    (hsim : AreSimultaneouslySimilar A B) :
    IsKCyclic k hA ↔ IsKCyclic k hB := by
  rw [Papers.arxiv_2305_01196.isKCyclic_iff, Papers.arxiv_2305_01196.isKCyclic_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩
  · rcases areSimultaneouslySimilar_iff_intertwine.mp hsim with ⟨S, hS⟩
    exact ⟨fun j ↦ S (u j), hu.map_continuousLinearEquiv hB S hS⟩
  · rcases areSimultaneouslySimilar_iff_intertwine.mp hsim.symm with ⟨T, hT⟩
    exact ⟨fun j ↦ T (v j), hv.map_continuousLinearEquiv hA T hT⟩

end SimilarityTransfer

/-! ### 3. Main theorem: polynomial-norm comparability criterion on Banach spaces -/

section MainTheorem

/-- **Simultaneous similarity criterion for $k$-cyclic commuting operator tuples**: let `X` be a
complex Banach space, let `A` be a commuting $m$-tuple on `X` with cyclic $k$-tuple `u`, and let
`B` be a commuting $m$-tuple on `X`. Then `A` and `B` are simultaneously similar if and only if
there exist a cyclic $k$-tuple `v` for `B` and a real constant `c > 0` such that
`c⁻¹ * ‖∑ j, pⱼ(B) vⱼ‖ ≤ ‖∑ j, pⱼ(A) uⱼ‖ ≤ c * ‖∑ j, pⱼ(B) vⱼ‖` for every $k$-tuple `p` of
polynomials in `ℂ[z₁, ..., zₘ]`. -/
theorem areSimultaneouslySimilar_iff_exists_isCyclicTuple_norm_le
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {m k : ℕ} {A B : Fin m → (X →L[ℂ] X)}
    (hA : IsCommutingTuple A) {u : Fin k → X} (hu : IsCyclicTuple hA u)
    (hB : IsCommutingTuple B) :
    AreSimultaneouslySimilar A B ↔
      ∃ v : Fin k → X, IsCyclicTuple hB v ∧
        ∃ c : ℝ, 0 < c ∧ ∀ p : Fin k → MvPolynomial (Fin m) ℂ,
          c⁻¹ * ‖polyTupleCombination hB v p‖ ≤ ‖polyTupleCombination hA u p‖ ∧
            ‖polyTupleCombination hA u p‖ ≤ c * ‖polyTupleCombination hB v p‖ := by
  refine ⟨fun hsim ↦ ?_, fun ⟨v, hv, c, hc, hineq⟩ ↦ ?_⟩
  · rcases areSimultaneouslySimilar_iff_intertwine.mp hsim with ⟨S, hS⟩
    obtain ⟨hSu, hc_pos, hc_ineq⟩ := hu.map_continuousLinearEquiv_norm_le hB S hS
    exact ⟨fun j ↦ S (u j), hSu, _, hc_pos, hc_ineq⟩
  · set eA := polyTupleCombination hA u
    set eB := polyTupleCombination hB v
    have hdA : DenseRange eA := (isCyclicTuple_iff_denseRange hA u).mp hu
    have hdB : DenseRange eB := (isCyclicTuple_iff_denseRange hB v).mp hv
    have hle₁ : ∀ p, ‖eB p‖ ≤ c * ‖eA p‖ := fun p ↦ by
      calc
        ‖eB p‖ = c * (c⁻¹ * ‖eB p‖) := (mul_inv_cancel_left₀ hc.ne' _).symm
        _ ≤ c * ‖eA p‖ := mul_le_mul_of_nonneg_left (hineq p).1 hc.le
    have hle₂ : ∀ p, ‖eA p‖ ≤ c * ‖eB p‖ := fun p ↦ (hineq p).2
    let S : X →L[ℂ] X := eB.extendOfNorm eA
    let T : X →L[ℂ] X := eA.extendOfNorm eB
    have hS_eq : ∀ p, S (eA p) = eB p := LinearMap.extendOfNorm_eq hdA ⟨c, hle₁⟩
    have hT_eq : ∀ p, T (eB p) = eA p := LinearMap.extendOfNorm_eq hdB ⟨c, hle₂⟩
    have hTS : T.comp S = ContinuousLinearMap.id ℂ X := by
      apply DFunLike.coe_injective
      refine hdA.equalizer (T.comp S).continuous (ContinuousLinearMap.id ℂ X).continuous ?_
      funext p
      simp only [Function.comp_apply, ContinuousLinearMap.coe_comp,
        ContinuousLinearMap.id_apply, hS_eq, hT_eq]
    have hST : S.comp T = ContinuousLinearMap.id ℂ X := by
      apply DFunLike.coe_injective
      refine hdB.equalizer (S.comp T).continuous (ContinuousLinearMap.id ℂ X).continuous ?_
      funext p
      simp only [Function.comp_apply, ContinuousLinearMap.coe_comp,
        ContinuousLinearMap.id_apply, hT_eq, hS_eq]
    have hLeftInv : Function.LeftInverse T S := fun x ↦ DFunLike.congr_fun hTS x
    have hRightInv : Function.RightInverse T S := fun y ↦ DFunLike.congr_fun hST y
    have hintertwine : ∀ ℓ : Fin m, (B ℓ).comp S = S.comp (A ℓ) := fun ℓ ↦ by
      apply DFunLike.coe_injective
      refine hdA.equalizer ((B ℓ).comp S).continuous (S.comp (A ℓ)).continuous ?_
      funext p
      simp only [Function.comp_apply, ContinuousLinearMap.coe_comp]
      rw [hS_eq p, apply_polyTupleCombination hB v ℓ p, ← hS_eq,
        ← apply_polyTupleCombination hA u ℓ p]
    exact areSimultaneouslySimilar_iff_bijective.mpr
      ⟨S, ⟨hLeftInv.injective, hRightInv.surjective⟩, hintertwine⟩

end MainTheorem

/-! ### 4. Symmetry and two-constant equivalence of polynomial-norm bounds -/

section TwoConstants

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {m k : ℕ}

/-- The symmetric polynomial-norm comparability condition with constants `(c⁻¹, c)` is invariant
under swapping `(A, u)` and `(B, v)`. -/
theorem exists_pos_inv_norm_le_comm
    {A B : Fin m → (X →L[ℂ] X)}
    (hA : IsCommutingTuple A) (u : Fin k → X)
    (hB : IsCommutingTuple B) (v : Fin k → X) :
    (∃ c : ℝ, 0 < c ∧ ∀ p : Fin k → MvPolynomial (Fin m) ℂ,
      c⁻¹ * ‖polyTupleCombination hB v p‖ ≤ ‖polyTupleCombination hA u p‖ ∧
        ‖polyTupleCombination hA u p‖ ≤ c * ‖polyTupleCombination hB v p‖) ↔
    (∃ c : ℝ, 0 < c ∧ ∀ p : Fin k → MvPolynomial (Fin m) ℂ,
      c⁻¹ * ‖polyTupleCombination hA u p‖ ≤ ‖polyTupleCombination hB v p‖ ∧
        ‖polyTupleCombination hB v p‖ ≤ c * ‖polyTupleCombination hA u p‖) := by
  have hswap : ∀ {A' B' : Fin m → (X →L[ℂ] X)}
      (hA' : IsCommutingTuple A') (u' : Fin k → X)
      (hB' : IsCommutingTuple B') (v' : Fin k → X),
      (∃ c : ℝ, 0 < c ∧ ∀ p : Fin k → MvPolynomial (Fin m) ℂ,
        c⁻¹ * ‖polyTupleCombination hB' v' p‖ ≤ ‖polyTupleCombination hA' u' p‖ ∧
          ‖polyTupleCombination hA' u' p‖ ≤ c * ‖polyTupleCombination hB' v' p‖) →
      (∃ c : ℝ, 0 < c ∧ ∀ p : Fin k → MvPolynomial (Fin m) ℂ,
        c⁻¹ * ‖polyTupleCombination hA' u' p‖ ≤ ‖polyTupleCombination hB' v' p‖ ∧
          ‖polyTupleCombination hB' v' p‖ ≤ c * ‖polyTupleCombination hA' u' p‖) := by
    rintro A' B' hA' u' hB' v' ⟨c, hc, hp⟩
    refine ⟨c, hc, fun p ↦ ⟨?_, ?_⟩⟩
    · calc
        c⁻¹ * ‖polyTupleCombination hA' u' p‖
            ≤ c⁻¹ * (c * ‖polyTupleCombination hB' v' p‖) :=
              mul_le_mul_of_nonneg_left (hp p).2 (inv_nonneg.mpr hc.le)
        _ = ‖polyTupleCombination hB' v' p‖ := inv_mul_cancel_left₀ hc.ne' _
    · calc
        ‖polyTupleCombination hB' v' p‖
            = c * (c⁻¹ * ‖polyTupleCombination hB' v' p‖) :=
              (mul_inv_cancel_left₀ hc.ne' _).symm
        _ ≤ c * ‖polyTupleCombination hA' u' p‖ :=
            mul_le_mul_of_nonneg_left (hp p).1 hc.le
  exact ⟨hswap hA u hB v, hswap hB v hA u⟩

/-- Equivalence between the symmetric single-constant polynomial-norm inequality `(c⁻¹, c)` and the
two-constant inequality `(c₁, c₂)` with arbitrary positive real constants `0 < c₁` and `0 < c₂`. -/
theorem exists_pos_inv_norm_le_iff_exists_two_pos_constants
    {A B : Fin m → (X →L[ℂ] X)}
    (hA : IsCommutingTuple A) (u : Fin k → X)
    (hB : IsCommutingTuple B) (v : Fin k → X) :
    (∃ c : ℝ, 0 < c ∧ ∀ p : Fin k → MvPolynomial (Fin m) ℂ,
      c⁻¹ * ‖polyTupleCombination hB v p‖ ≤ ‖polyTupleCombination hA u p‖ ∧
        ‖polyTupleCombination hA u p‖ ≤ c * ‖polyTupleCombination hB v p‖) ↔
    (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ p : Fin k → MvPolynomial (Fin m) ℂ,
      c₁ * ‖polyTupleCombination hB v p‖ ≤ ‖polyTupleCombination hA u p‖ ∧
        ‖polyTupleCombination hA u p‖ ≤ c₂ * ‖polyTupleCombination hB v p‖) := by
  refine ⟨fun ⟨c, hc, hp⟩ ↦ ⟨c⁻¹, c, inv_pos.mpr hc, hc, hp⟩,
    fun ⟨c₁, c₂, hc₁, hc₂, hp⟩ ↦ ?_⟩
  refine ⟨max c₁⁻¹ c₂, lt_of_lt_of_le hc₂ (le_max_right _ _), fun p ↦ ⟨?_, ?_⟩⟩
  · have hinv : (max c₁⁻¹ c₂)⁻¹ ≤ c₁ := by
      simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hc₁) (le_max_left c₁⁻¹ c₂)
    exact (mul_le_mul_of_nonneg_right hinv (norm_nonneg _)).trans (hp p).1
  · exact (hp p).2.trans (mul_le_mul_of_nonneg_right (le_max_right c₁⁻¹ c₂) (norm_nonneg _))

end TwoConstants

/-- Two-constant reformulation of the simultaneous similarity criterion for $k$-cyclic commuting
$m$-tuples on a complex Banach space `X`. -/
theorem areSimultaneouslySimilar_iff_exists_isCyclicTuple_two_constants
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {m k : ℕ} {A B : Fin m → (X →L[ℂ] X)}
    (hA : IsCommutingTuple A) {u : Fin k → X} (hu : IsCyclicTuple hA u)
    (hB : IsCommutingTuple B) :
    AreSimultaneouslySimilar A B ↔
      ∃ v : Fin k → X, IsCyclicTuple hB v ∧
        ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ p : Fin k → MvPolynomial (Fin m) ℂ,
          c₁ * ‖polyTupleCombination hB v p‖ ≤ ‖polyTupleCombination hA u p‖ ∧
            ‖polyTupleCombination hA u p‖ ≤ c₂ * ‖polyTupleCombination hB v p‖ := by
  rw [areSimultaneouslySimilar_iff_exists_isCyclicTuple_norm_le hA hu hB]
  exact exists_congr fun v ↦ and_congr_right'
    (exists_pos_inv_norm_le_iff_exists_two_pos_constants hA u hB v)

/-! ### 5. Intended-domain joint non-vacuity witness on infinite-dimensional $\ell^2(\mathbb{N})$ -/

section LpTwoWitness

private def lpShiftSeq (x : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => x n

private lemma hasSum_lpShiftSeq_norm_sq (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    HasSum (fun n : ℕ ↦ ‖lpShiftSeq x n‖ ^ (2 : ℝ)) (‖x‖ ^ (2 : ℝ)) := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  have hx : HasSum (fun n : ℕ ↦ ‖lpShiftSeq x (n + 1)‖ ^ (2 : ℝ)) (‖x‖ ^ (2 : ℝ)) := by
    simpa [lpShiftSeq] using lp.hasSum_norm hp x
  have hsum := (hasSum_nat_add_iff (f := fun n : ℕ ↦ ‖lpShiftSeq x n‖ ^ (2 : ℝ)) 1).mp hx
  simpa [lpShiftSeq] using hsum

private lemma memℓp_lpShiftSeq (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    Memℓp (lpShiftSeq x) 2 := by
  refine memℓp_gen ?_
  simpa using (hasSum_lpShiftSeq_norm_sq x).summable

private noncomputable def lpRightShift :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨lpShiftSeq x, memℓp_lpShiftSeq x⟩
      map_add' := fun x y ↦ by
        apply lp.ext
        funext k
        cases k
        · exact (add_zero (0 : ℂ)).symm
        · rfl
      map_smul' := fun c x ↦ by
        apply lp.ext
        funext k
        cases k
        · exact (mul_zero c).symm
        · rfl }
    1
    (fun x ↦ by
      have hp : 0 < (2 : ENNReal).toReal := by norm_num
      let y : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨lpShiftSeq x, memℓp_lpShiftSeq x⟩
      have hpow : ‖y‖ ^ (2 : ℝ) = ‖x‖ ^ (2 : ℝ) := by
        have hy : HasSum (fun n : ℕ ↦ ‖y n‖ ^ (2 : ℝ)) (‖y‖ ^ (2 : ℝ)) := lp.hasSum_norm hp y
        simpa [y] using hy.unique (hasSum_lpShiftSeq_norm_sq x)
      have heq : ‖y‖ = ‖x‖ :=
        Real.rpow_left_injOn (by norm_num : (2 : ℝ) ≠ 0) (norm_nonneg y) (norm_nonneg x) hpow
      simp [y, heq])

private lemma lpRightShift_single (n : ℕ) (c : ℂ) :
    lpRightShift (lp.single 2 n c) = lp.single 2 (n + 1) c := by
  apply lp.ext
  funext k
  cases k with
  | zero => simp [lpRightShift, lpShiftSeq]
  | succ k => simp [lpRightShift, lpShiftSeq, lp.single_apply, Pi.single_apply]

private lemma lpRightShift_pow_single_zero (n : ℕ) :
    (lpRightShift ^ n) (lp.single 2 0 (1 : ℂ)) = lp.single 2 n (1 : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih,
      lpRightShift_single]

private noncomputable def lpProjZero :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  (lp.singleContinuousLinearMap ℂ (fun _ : ℕ ↦ ℂ) 2 0).comp
    (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 0)

private lemma lpProjZero_apply_zero (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    (lpProjZero x) 0 = x 0 := by
  simp [lpProjZero, lp.evalCLM]

private lemma lpProjZero_apply_succ (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    (lpProjZero x) (n + 1) = 0 := by
  simp [lpProjZero]

private noncomputable def lpScaleZeroFwd :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2) + lpProjZero

private noncomputable def lpScaleZeroBwd :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2) - (2⁻¹ : ℂ) • lpProjZero

private noncomputable def lpScaleZeroEquiv :
    lp (fun _ : ℕ ↦ ℂ) 2 ≃L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  ContinuousLinearEquiv.equivOfInverse lpScaleZeroFwd lpScaleZeroBwd
    (fun x ↦ by
      apply lp.ext
      funext k
      cases k with
      | zero =>
        simp only [lpScaleZeroFwd, lpScaleZeroBwd, sub_apply, add_apply,
          ContinuousLinearMap.id_apply, smul_apply, lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul,
          Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, lpProjZero_apply_zero]
        ring
      | succ n =>
        simp only [lpScaleZeroFwd, lpScaleZeroBwd, sub_apply, add_apply,
          ContinuousLinearMap.id_apply, smul_apply, lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul,
          Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, lpProjZero_apply_succ, add_zero,
          mul_zero, sub_zero])
    (fun x ↦ by
      apply lp.ext
      funext k
      cases k with
      | zero =>
        simp only [lpScaleZeroFwd, lpScaleZeroBwd, sub_apply, add_apply,
          ContinuousLinearMap.id_apply, smul_apply, lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul,
          Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, lpProjZero_apply_zero]
        ring
      | succ n =>
        simp only [lpScaleZeroFwd, lpScaleZeroBwd, sub_apply, add_apply,
          ContinuousLinearMap.id_apply, smul_apply, lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul,
          Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, lpProjZero_apply_succ, add_zero,
          mul_zero, sub_zero])

private lemma lpScaleZeroEquiv_apply_succ (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    (lpScaleZeroEquiv x) (n + 1) = x (n + 1) := by
  change (lpScaleZeroFwd x) (n + 1) = x (n + 1)
  simp only [lpScaleZeroFwd, add_apply, ContinuousLinearMap.id_apply, lp.coeFn_add, Pi.add_apply,
    lpProjZero_apply_succ, add_zero]

private lemma lpScaleZeroEquiv_symm_single_zero :
    lpScaleZeroEquiv.symm (lp.single 2 0 (1 : ℂ)) = lp.single 2 0 (2⁻¹ : ℂ) := by
  change lpScaleZeroBwd (lp.single 2 0 (1 : ℂ)) =
    lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (2⁻¹ : ℂ)
  apply lp.ext
  funext k
  cases k with
  | zero =>
    simp only [lpScaleZeroBwd, sub_apply, ContinuousLinearMap.id_apply, smul_apply, lp.coeFn_sub,
      lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, lpProjZero_apply_zero,
      lp.single_apply_self]
    ring
  | succ n =>
    simp only [lpScaleZeroBwd, sub_apply, ContinuousLinearMap.id_apply, smul_apply, lp.coeFn_sub,
      lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, lpProjZero_apply_succ, mul_zero,
      sub_zero, lp.single_apply, Pi.single_eq_of_ne (Nat.succ_ne_zero n)]

private lemma not_finiteDimensional_lp_nat_two :
    ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := by
  intro hfin
  have hli : LinearIndependent ℂ (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1) := by
    rw [linearIndependent_iff']
    intro s c hsum i hi
    have happ := congrArg (fun f : lp (fun _ : ℕ ↦ ℂ) 2 ↦ f i) hsum
    simp only [lp.coeFn_sum, lp.coeFn_smul, lp.coeFn_zero, Finset.sum_apply, Pi.smul_apply,
      Pi.zero_apply, lp.single_apply, smul_eq_mul] at happ
    rw [Finset.sum_eq_single i] at happ
    · simpa using happ
    · intro j _ hji
      simp [Pi.single_eq_of_ne (Ne.symm hji)]
    · exact fun hni ↦ absurd hi hni
  have hcard := hli.lt_aleph0_of_finiteDimensional
  simp at hcard

/-- Concrete infinite-dimensional non-vacuity witness on `lp (fun _ : ℕ ↦ ℂ) 2` (`m = 2`, `k = 1`):
`lp (fun _ : ℕ ↦ ℂ) 2` is not finite-dimensional over `ℂ`, and the commuting pair `A = (R, R²)`
generated by the unilateral right shift `R` together with its non-isometric coordinate-rescaled
conjugate `B = U A U⁻¹` and standard cyclic basis vector `u = (e₀)` satisfy all hypotheses and both
sides of the simultaneous similarity characterization with `A ≠ B`. -/
theorem exists_simultaneouslySimilar_isCyclicTuple_lp_two :
    ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) ∧
      ∃ (A B : Fin 2 → (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2))
        (u : Fin 1 → lp (fun _ : ℕ ↦ ℂ) 2)
        (hA : IsCommutingTuple A),
        IsCommutingTuple B ∧
          IsCyclicTuple hA u ∧
          AreSimultaneouslySimilar A B ∧
          A ≠ B := by
  refine ⟨not_finiteDimensional_lp_nat_two, ?_⟩
  let A : Fin 2 → (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) :=
    fun j ↦ if j = 0 then lpRightShift else lpRightShift ^ 2
  let U : lp (fun _ : ℕ ↦ ℂ) 2 ≃L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := lpScaleZeroEquiv
  let B : Fin 2 → (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) :=
    fun j ↦ U.toContinuousLinearMap * A j * U.symm.toContinuousLinearMap
  let u : Fin 1 → lp (fun _ : ℕ ↦ ℂ) 2 := fun _ ↦ lp.single 2 0 (1 : ℂ)
  have hA : IsCommutingTuple A := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hsim : AreSimultaneouslySimilar A B :=
    areSimultaneouslySimilar_iff_continuousLinearEquiv.mpr ⟨U, fun _ ↦ rfl⟩
  have hB : IsCommutingTuple B := hsim.isCommutingTuple hA
  have hu : IsCyclicTuple hA u := by
    rw [isCyclicTuple_iff]
    intro x
    have hsingle_mem : ∀ (n : ℕ) (c : ℂ),
        lp.single 2 n c ∈ polyTupleSubmodule hA u := fun n c ↦ by
      have h1 : lp.single 2 n (1 : ℂ) ∈ polyTupleSubmodule hA u := by
        rw [mem_polyTupleSubmodule_iff]
        refine ⟨fun _ ↦ MvPolynomial.X 0 ^ n, ?_⟩
        rw [Fin.sum_univ_one, map_pow, MvPolynomial.aevalOfCommute_X]
        simpa [A, u] using lpRightShift_pow_single_zero n
      have hsmul : c • lp.single 2 n (1 : ℂ) ∈ polyTupleSubmodule hA u :=
        (polyTupleSubmodule hA u).smul_mem c h1
      have hcs : lp.single (E := fun _ : ℕ ↦ ℂ) 2 n c = c • lp.single 2 n (1 : ℂ) := by
        rw [← lp.single_smul, smul_eq_mul, mul_one]
      rwa [hcs]
    have hhasSum : HasSum (fun i : ℕ ↦ lp.single 2 i (x i)) x :=
      lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) x
    refine mem_closure_of_tendsto hhasSum (Filter.Eventually.of_forall fun s ↦ ?_)
    exact (polyTupleSubmodule hA u).sum_mem fun i _ ↦ hsingle_mem i (x i)
  have hAB : A ≠ B := by
    intro heq
    have h0 : A 0 = B 0 := congrFun heq 0
    have happ := congrArg (fun T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 ↦
      (T (lp.single 2 0 (1 : ℂ))) 1) h0
    have hA0 : ((A 0) (lp.single 2 0 (1 : ℂ))) 1 = (1 : ℂ) := by
      simp [A, lpRightShift_single]
    have hB0 : ((B 0) (lp.single 2 0 (1 : ℂ))) 1 = (2⁻¹ : ℂ) := by
      have hstep : (B 0) (lp.single 2 0 (1 : ℂ)) =
          lpScaleZeroEquiv (lpRightShift (lpScaleZeroEquiv.symm (lp.single 2 0 (1 : ℂ)))) := by
        simp [B, U, A, ContinuousLinearMap.mul_def]
      rw [hstep, lpScaleZeroEquiv_symm_single_zero, lpRightShift_single,
        lpScaleZeroEquiv_apply_succ _ 0, lp.single_apply_self]
    rw [hA0, hB0] at happ
    norm_num at happ
  exact ⟨A, B, u, hA, hB, hu, hsim, hAB⟩

end LpTwoWitness

end Papers.arxiv_2305_01196
