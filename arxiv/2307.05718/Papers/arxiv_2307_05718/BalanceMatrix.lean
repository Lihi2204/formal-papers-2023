module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahul Hameed K, Ramakrishnan K O, Biju K,
   "Distance Matrices for Conjugate Skew Gain Graphs", arXiv:2307.05718,
   https://arxiv.org/abs/2307.05718v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ConjSkewGain.Cospectrality
public import PaperLib.Combinatorics.SimpleGraph.ConjSkewGain.Defs
public import PaperLib.Combinatorics.SimpleGraph.ConjSkewGain.Sachs
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2307_05718.DistanceCompatibility

import Mathlib.Analysis.Normed.Algebra.Spectrum
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Switching Invariance and Spectral Characterization of Balance via Distance Matrices

This module formalizes Section 4 of Shahul Hameed K, Ramakrishnan K O, and Biju K,
*Distance Matrices for Conjugate Skew Gain Graphs* (`arXiv:2307.05718v1`):

1. **Switching invariance of distance compatibility** (`Theorem 4.1`):
   vertex-potential switching `conjSkewSwitch φ ζ` preserves `AreArgDistCompat`,
   `AreModDistCompat`, `AreDistCompat`, `IsArgDistCompat`, `IsModDistCompat`, and `IsDistCompat`
   without requiring connectedness or finiteness.
2. **Distance-matrix unitary similarity under switching** (`Theorem 4.2`):
   `csgMaxDistMatrix G (conjSkewSwitch φ ζ) = csgMinDistMatrix G (conjSkewSwitch φ ζ)` holds if
   and only if `csgMaxDistMatrix G φ = csgMinDistMatrix G φ`, in which case
   `csgDistMatrix G (conjSkewSwitch φ ζ) = D_ζᴴ * csgDistMatrix G φ * D_ζ` for the unitary
   diagonal matrix `D_ζ = diagonal (fun v ↦ (ζ v : ℂ))`, preserving `.charpoly` and Hermitian
   `eigenvalues`. Also constructs a concrete counterexample on `K₂` witnessing the proof-step
   conjugate-transpose order discrepancy (`S * D * Sᴴ` vs `Sᴴ * D * S`) at line 237.
3. **Associated complete csg `K_n^{φ'}` and background results** (`Theorems 4.3, 4.4`, `Lemma 4.5`,
   `Theorem 4.6` / `\label{reduced1}`):
   constructs `Papers.arxiv_2307_05718.assocCompleteGain`, proves
   `(⊤ : SimpleGraph V).hermitianAdjMatrix (assocCompleteGain G φ) = csgDistMatrix G φ`, records
   Theorems 4.3, 4.4 (characteristic polynomial, Hermitian eigenvalues, and real spectrum forms),
   and Lemma 4.5, disproves the literal modulus-only formulation of `\label{reduced1}` on
   `cycleGraph 4` (`witnessModNotArgCycle4`), and proves the repaired equivalence assuming
   `IsDistCompat G φ` and `G.Connected`.
4. **Distance-matrix spectral characterization of balance** (`Theorem 4.7`):
   for a finite connected csg `(G, φ)`, `G.IsConjSkewBalanced φ ∧ IsModDistCompat G φ` holds if
   and only if `IsDistCompat G φ` (equivalently `csgMaxDistMatrix G φ = csgMinDistMatrix G φ`) and
   `csgDistMatrix G φ` has the same characteristic polynomial (and Hermitian eigenvalues) as
   `csgDistMatrix G (conjSkewAbs φ)`.

## Main declarations

* `Papers.arxiv_2307_05718.areArgDistCompat_conjSkewSwitch_iff`,
  `Papers.arxiv_2307_05718.areModDistCompat_conjSkewSwitch_iff`,
  `Papers.arxiv_2307_05718.areDistCompat_conjSkewSwitch_iff`,
  `Papers.arxiv_2307_05718.isArgDistCompat_conjSkewSwitch_iff`,
  `Papers.arxiv_2307_05718.isModDistCompat_conjSkewSwitch_iff`,
  `Papers.arxiv_2307_05718.isDistCompat_conjSkewSwitch_iff`,
  `Papers.arxiv_2307_05718.IsConjSkewSwitchingEquiv.areDistCompat_iff`,
  `Papers.arxiv_2307_05718.IsConjSkewSwitchingEquiv.isDistCompat_iff`
* `IsConjSkewGain.csgMaxDistMatrix_eq_csgMinDistMatrix_conjSkewSwitch_iff`,
  `Papers.arxiv_2307_05718.IsConjSkewGain.csgDistMatrix_conjSkewSwitch`,
  `Papers.arxiv_2307_05718.IsConjSkewGain.isConjSkewSwitchingEquiv_csgDistMatrix_unitary_conj`,
  `Papers.arxiv_2307_05718.IsConjSkewGain.charpoly_csgDistMatrix_conjSkewSwitch`,
  `Papers.arxiv_2307_05718.IsConjSkewGain.isHermitian_csgDistMatrix_of_eq`,
  `Papers.arxiv_2307_05718.IsConjSkewGain.isHermitian_csgDistMatrix`,
  `Papers.arxiv_2307_05718.IsConjSkewGain.eigenvalues_csgDistMatrix_conjSkewSwitch`,
  `Papers.arxiv_2307_05718.witnessPotFinTwo`,
  `Papers.arxiv_2307_05718.csgDistMatrix_conjSkewSwitch_ne_left_conj_right_conjTranspose`
* `Papers.arxiv_2307_05718.toTopHom`, `Papers.arxiv_2307_05718.assocCompleteGain`,
  `Papers.arxiv_2307_05718.assocCompleteGain_def`,
  `Papers.arxiv_2307_05718.assocCompleteGain_apply`,
  `Papers.arxiv_2307_05718.isConjSkewGain_assocCompleteGain`,
  `Papers.arxiv_2307_05718.hermitianAdjMatrix_top_assocCompleteGain`,
  `Papers.arxiv_2307_05718.conjSkewPullback_toTopHom_assocCompleteGain`,
  `Papers.arxiv_2307_05718.IsConjSkewGain.isDistCompat_conjSkewAbs_of_isModDistCompat`,
  `Papers.arxiv_2307_05718.IsConjSkewGain.assocCompleteGain_conjSkewAbs`
* `Papers.arxiv_2307_05718.csg_balanced_iff_switchingEquiv_abs`,
  `Papers.arxiv_2307_05718.csg_balanced_iff_hermitianAdjMatrix_cospectral_abs`,
  `Papers.arxiv_2307_05718.csg_balanced_iff_eigenvalues_hermitianAdjMatrix_eq_abs`,
  `Papers.arxiv_2307_05718.csg_balanced_iff_spectrum_real_hermitianAdjMatrix_eq_abs`,
  `Papers.arxiv_2307_05718.csg_charpoly_coeff_sachs`
* `Papers.arxiv_2307_05718.witnessModNotArgCycle4`,
  `Papers.arxiv_2307_05718.isConjSkewGain_witnessModNotArgCycle4`,
  `Papers.arxiv_2307_05718.isModDistCompat_witnessModNotArgCycle4`,
  `Papers.arxiv_2307_05718.not_isConjSkewBalanced_witnessModNotArgCycle4`,
  `Papers.arxiv_2307_05718.csgMaxDistMatrix_ne_csgMinDistMatrix_witnessModNotArgCycle4`,
  `Papers.arxiv_2307_05718.not_isConjSkewGain_assocCompleteGain_witnessModNotArgCycle4`,
  `Papers.arxiv_2307_05718.not_isHermitian_csgMaxDistMatrix_witnessModNotArgCycle4`
* `Papers.arxiv_2307_05718.IsConjSkewGain.isConjSkewBalanced_iff_top_assocCompleteGain`,
  `Papers.arxiv_2307_05718.IsConjSkewGain.isConjSkewBalanced_and_isModDistCompat_iff`,
  `IsConjSkewGain.isConjSkewBalanced_and_isModDistCompat_iff_csgMaxDistMatrix_eq`,
  `Papers.arxiv_2307_05718.IsConjSkewGain.eigenvalues_csgDistMatrix_eq_abs_of_balanced`

## Source correspondence

* `arXiv:2307.05718v1`, Section 4, Theorem 4.1:
  `areDistCompat_conjSkewSwitch_iff`, `isDistCompat_conjSkewSwitch_iff`,
  `IsConjSkewSwitchingEquiv.isDistCompat_iff`.
* `arXiv:2307.05718v1`, Section 4, Theorem 4.2:
  `IsConjSkewGain.csgMaxDistMatrix_eq_csgMinDistMatrix_conjSkewSwitch_iff`,
  `IsConjSkewGain.csgDistMatrix_conjSkewSwitch`,
  `IsConjSkewGain.charpoly_csgDistMatrix_conjSkewSwitch`,
  `IsConjSkewGain.eigenvalues_csgDistMatrix_conjSkewSwitch`.
* `arXiv:2307.05718v1`, Section 4, Associated Complete Csg & Theorems 4.3, 4.4, Lemma 4.5:
  `assocCompleteGain`, `hermitianAdjMatrix_top_assocCompleteGain`,
  `csg_balanced_iff_switchingEquiv_abs`, `csg_balanced_iff_hermitianAdjMatrix_cospectral_abs`,
  `csg_balanced_iff_eigenvalues_hermitianAdjMatrix_eq_abs`,
  `csg_balanced_iff_spectrum_real_hermitianAdjMatrix_eq_abs`, `csg_charpoly_coeff_sachs`.
* `arXiv:2307.05718v1`, Section 4, Theorem 4.6:
  repaired statement `IsConjSkewGain.isConjSkewBalanced_iff_top_assocCompleteGain` and
  counterexample `witnessModNotArgCycle4`.
* `arXiv:2307.05718v1`, Section 4, Theorem 4.7:
  `IsConjSkewGain.isConjSkewBalanced_and_isModDistCompat_iff`,
  `IsConjSkewGain.isConjSkewBalanced_and_isModDistCompat_iff_csgMaxDistMatrix_eq`,
  `IsConjSkewGain.eigenvalues_csgDistMatrix_eq_abs_of_balanced`.

## Formalization Notes

* Line 237 (proof of Theorem 4.2): writes `D(G^{φ^ζ}) = S D(G^φ) S^*` for `S = diag(ζ)`, whereas
  `φ^ζ(uv) = star (ζ u) * φ(uv) * ζ v` yields `S^* D(G^φ) S`
  (`Papers.arxiv_2307_05718.csgDistMatrix_conjSkewSwitch_ne_left_conj_right_conjTranspose`).
* Lines 260–262 (Theorem 4.6 / `\label{reduced1}`): assumes only modulus-wise distance
  compatibility, under which `K_n^{φ'}` fails to be defined (`D^{max} ≠ D^{min}`) and fails
  Hermitian conjugate symmetry (`Papers.arxiv_2307_05718.witnessModNotArgCycle4`); holds once full
  distance compatibility (`IsDistCompat`) and connectedness are assumed.
-/

@[expose] public section

open Matrix Polynomial SimpleGraph
open scoped Finset

namespace Papers.arxiv_2307_05718

/-! ### Switching Invariance of Distance Compatibility -/

section SwitchingCompatibility

variable {V : Type*}

private lemma walkGain_conjSkewUnit_conjSkewSwitch {G : SimpleGraph V} {φ : G.Dart → ℂ}
    (hφ : G.IsConjSkewGain φ) (ζ : V → Circle) {u v : V} (p : G.Walk u v) :
    walkGain (conjSkewUnit (conjSkewSwitch φ ζ)) p =
      star (ζ u : ℂ) * walkGain (conjSkewUnit φ) p * (ζ v : ℂ) := by
  have hnorm_sw : ‖walkGain (conjSkewSwitch φ ζ) p‖ = ‖walkGain φ p‖ := by
    rw [walkGain_conjSkewSwitch, norm_mul, norm_mul, norm_star, Circle.norm_coe,
      Circle.norm_coe, one_mul, mul_one]
  calc
    walkGain (conjSkewUnit (conjSkewSwitch φ ζ)) p
      = walkGain (conjSkewSwitch φ ζ) p / (‖walkGain (conjSkewSwitch φ ζ) p‖ : ℂ) :=
        (hφ.conjSkewSwitch ζ).walkGain_conjSkewUnit p
    _ = (star (ζ u : ℂ) * walkGain φ p * (ζ v : ℂ)) / (‖walkGain φ p‖ : ℂ) := by
        rw [hnorm_sw, walkGain_conjSkewSwitch]
    _ = star (ζ u : ℂ) * (walkGain φ p / (‖walkGain φ p‖ : ℂ)) * (ζ v : ℂ) := by ring
    _ = star (ζ u : ℂ) * walkGain (conjSkewUnit φ) p * (ζ v : ℂ) := by
        rw [hφ.walkGain_conjSkewUnit p]

/-- Switching preserves argument-wise distance compatibility between any pair of vertices `u, v`
(for arbitrary, not necessarily connected or finite, conjugate skew gain graphs). -/
theorem areArgDistCompat_conjSkewSwitch_iff {G : SimpleGraph V} {φ : G.Dart → ℂ}
    (hφ : G.IsConjSkewGain φ) (ζ : V → Circle) (u v : V) :
    AreArgDistCompat G (conjSkewSwitch φ ζ) u v ↔ AreArgDistCompat G φ u v := by
  rw [IsConjSkewGain.areArgDistCompat_iff_unit_eq (hφ.conjSkewSwitch ζ),
    IsConjSkewGain.areArgDistCompat_iff_unit_eq hφ]
  refine forall₄_congr fun p q _ _ ↦ ?_
  rw [walkGain_conjSkewUnit_conjSkewSwitch hφ ζ p, walkGain_conjSkewUnit_conjSkewSwitch hφ ζ q]
  have hu : star (ζ u : ℂ) ≠ 0 := star_ne_zero.mpr (Circle.coe_ne_zero _)
  have hv : (ζ v : ℂ) ≠ 0 := Circle.coe_ne_zero _
  constructor
  · intro heq
    have heq' :
        star (ζ u : ℂ) * (walkGain (conjSkewUnit φ) p * (ζ v : ℂ)) =
          star (ζ u : ℂ) * (walkGain (conjSkewUnit φ) q * (ζ v : ℂ)) := by
      linear_combination heq
    exact mul_right_cancel₀ hv (mul_left_cancel₀ hu heq')
  · intro heq
    rw [heq]

/-- Switching preserves modulus-wise distance compatibility between any pair of vertices `u, v`. -/
theorem areModDistCompat_conjSkewSwitch_iff {G : SimpleGraph V} (φ : G.Dart → ℂ)
    (ζ : V → Circle) (u v : V) :
    AreModDistCompat G (conjSkewSwitch φ ζ) u v ↔ AreModDistCompat G φ u v := by
  simp only [areModDistCompat_def, walkGain_conjSkewSwitch, norm_mul, norm_star, Circle.norm_coe,
    one_mul, mul_one]

/-- Switching preserves full distance compatibility between any pair of vertices `u, v`. -/
theorem areDistCompat_conjSkewSwitch_iff {G : SimpleGraph V} {φ : G.Dart → ℂ}
    (hφ : G.IsConjSkewGain φ) (ζ : V → Circle) (u v : V) :
    AreDistCompat G (conjSkewSwitch φ ζ) u v ↔ AreDistCompat G φ u v := by
  simp only [areDistCompat_def, areArgDistCompat_conjSkewSwitch_iff hφ,
    areModDistCompat_conjSkewSwitch_iff]

/-- Switching preserves global argument-wise distance compatibility. -/
theorem isArgDistCompat_conjSkewSwitch_iff {G : SimpleGraph V} {φ : G.Dart → ℂ}
    (hφ : G.IsConjSkewGain φ) (ζ : V → Circle) :
    IsArgDistCompat G (conjSkewSwitch φ ζ) ↔ IsArgDistCompat G φ := by
  simp only [isArgDistCompat_def, areArgDistCompat_conjSkewSwitch_iff hφ]

/-- Switching preserves global modulus-wise distance compatibility. -/
theorem isModDistCompat_conjSkewSwitch_iff {G : SimpleGraph V} (φ : G.Dart → ℂ)
    (ζ : V → Circle) :
    IsModDistCompat G (conjSkewSwitch φ ζ) ↔ IsModDistCompat G φ := by
  simp only [isModDistCompat_def, areModDistCompat_conjSkewSwitch_iff]

/-- Switching preserves global distance compatibility. -/
theorem isDistCompat_conjSkewSwitch_iff {G : SimpleGraph V} {φ : G.Dart → ℂ}
    (hφ : G.IsConjSkewGain φ) (ζ : V → Circle) :
    IsDistCompat G (conjSkewSwitch φ ζ) ↔ IsDistCompat G φ := by
  simp only [isDistCompat_def, areDistCompat_conjSkewSwitch_iff hφ]

/-- Switching-equivalent conjugate skew gains share the same distance-compatible vertex pairs. -/
theorem IsConjSkewSwitchingEquiv.areDistCompat_iff {G : SimpleGraph V} {φ ψ : G.Dart → ℂ}
    (hφ : G.IsConjSkewGain φ) (hsw : G.IsConjSkewSwitchingEquiv φ ψ) (u v : V) :
    AreDistCompat G ψ u v ↔ AreDistCompat G φ u v := by
  obtain ⟨ζ, rfl⟩ := isConjSkewSwitchingEquiv_iff.mp hsw
  exact areDistCompat_conjSkewSwitch_iff hφ ζ u v

/-- Switching-equivalent conjugate skew gains are simultaneously distance compatible. -/
theorem IsConjSkewSwitchingEquiv.isDistCompat_iff {G : SimpleGraph V} {φ ψ : G.Dart → ℂ}
    (hφ : G.IsConjSkewGain φ) (hsw : G.IsConjSkewSwitchingEquiv φ ψ) :
    IsDistCompat G ψ ↔ IsDistCompat G φ := by
  obtain ⟨ζ, rfl⟩ := isConjSkewSwitchingEquiv_iff.mp hsw
  exact isDistCompat_conjSkewSwitch_iff hφ ζ

end SwitchingCompatibility

/-! ### Unitary Similarity of Distance Matrices under Switching -/

section DistanceMatrixSwitching

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem IsConjSkewGain.areDistCompat_of_csgMaxDistMatrix_eq_csgMinDistMatrix_at
    {G : SimpleGraph V} {φ : G.Dart → ℂ} (hφ : G.IsConjSkewGain φ)
    (heq : csgMaxDistMatrix G φ = csgMinDistMatrix G φ) {u v : V} (huv : G.Reachable u v) :
    AreDistCompat G φ u v := by
  by_cases hne : u = v
  · subst hne
    exact areDistCompat_self G φ u
  · refine (IsConjSkewGain.areDistCompat_iff_walkGain_eq hφ).mpr fun p q hp hq ↦ ?_
    have hent := congrArg (fun M : Matrix V V ℂ ↦ M u v) heq
    simp only [csgMaxDistMatrix_apply, csgMinDistMatrix_apply] at hent
    have hdist_ne : (G.dist u v : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (huv.pos_dist_of_ne hne).ne'
    have hmax_min : maxShortestWalkGain G φ u v = minShortestWalkGain G φ u v :=
      mul_right_cancel₀ hdist_ne hent
    have hp_mem : walkGain φ p ∈ shortestWalkGains G φ u v :=
      mem_shortestWalkGains_iff.mpr ⟨p, hp, rfl⟩
    have hq_mem : walkGain φ q ∈ shortestWalkGains G φ u v :=
      mem_shortestWalkGains_iff.mpr ⟨q, hq, rfl⟩
    have hp_eq : walkGain φ p = minShortestWalkGain G φ u v :=
      complexLexLe_antisymm
        (hmax_min ▸ complexLexLe_maxShortestWalkGain hp_mem)
        (minShortestWalkGain_complexLexLe hp_mem)
    have hq_eq : walkGain φ q = minShortestWalkGain G φ u v :=
      complexLexLe_antisymm
        (hmax_min ▸ complexLexLe_maxShortestWalkGain hq_mem)
        (minShortestWalkGain_complexLexLe hq_mem)
    exact hp_eq.trans hq_eq.symm

private lemma csgMaxDistMatrix_eq_csgMinDistMatrix_conjSkewSwitch_of
    {G : SimpleGraph V} {φ : G.Dart → ℂ} (hφ : G.IsConjSkewGain φ) (ζ : V → Circle)
    (heq : csgMaxDistMatrix G φ = csgMinDistMatrix G φ) :
    csgMaxDistMatrix G (conjSkewSwitch φ ζ) = csgMinDistMatrix G (conjSkewSwitch φ ζ) := by
  ext u v
  simp only [csgMaxDistMatrix_apply, csgMinDistMatrix_apply]
  by_cases huv : G.Reachable u v
  · have hcompat : AreDistCompat G (conjSkewSwitch φ ζ) u v :=
      (areDistCompat_conjSkewSwitch_iff hφ ζ u v).mpr
        (IsConjSkewGain.areDistCompat_of_csgMaxDistMatrix_eq_csgMinDistMatrix_at hφ heq huv)
    rw [IsConjSkewGain.maxShortestWalkGain_eq_minShortestWalkGain
      (hφ.conjSkewSwitch ζ) hcompat huv]
  · simp [dist_eq_zero_of_not_reachable huv]

/-- For any finite conjugate skew gain graph, equality of `D^{max}` and `D^{min}` is preserved by
switching in both directions. -/
theorem IsConjSkewGain.csgMaxDistMatrix_eq_csgMinDistMatrix_conjSkewSwitch_iff
    {G : SimpleGraph V} {φ : G.Dart → ℂ} (hφ : G.IsConjSkewGain φ) (ζ : V → Circle) :
    csgMaxDistMatrix G (SimpleGraph.conjSkewSwitch φ ζ) =
        csgMinDistMatrix G (SimpleGraph.conjSkewSwitch φ ζ) ↔
      csgMaxDistMatrix G φ = csgMinDistMatrix G φ := by
  refine ⟨fun h ↦ ?_, csgMaxDistMatrix_eq_csgMinDistMatrix_conjSkewSwitch_of hφ ζ⟩
  have hsw := csgMaxDistMatrix_eq_csgMinDistMatrix_conjSkewSwitch_of (hφ.conjSkewSwitch ζ) ζ⁻¹ h
  rwa [conjSkewSwitch_mul, mul_inv_cancel, conjSkewSwitch_one] at hsw

/-- When `D^{max}(G^φ) = D^{min}(G^φ)`, switching `φ` by `ζ` conjugates `D(G^φ)` by the unitary
diagonal matrix `D_ζ = diagonal (fun v ↦ (ζ v : ℂ))`:
`D(G^{φ^ζ}) = D_ζᴴ * D(G^φ) * D_ζ`. -/
theorem IsConjSkewGain.csgDistMatrix_conjSkewSwitch
    {G : SimpleGraph V} {φ : G.Dart → ℂ} (hφ : G.IsConjSkewGain φ) (ζ : V → Circle)
    (heq : csgMaxDistMatrix G φ = csgMinDistMatrix G φ) :
    csgDistMatrix G (SimpleGraph.conjSkewSwitch φ ζ) =
      (diagonal fun v ↦ (ζ v : ℂ))ᴴ * csgDistMatrix G φ * diagonal fun v ↦ (ζ v : ℂ) := by
  ext u v
  rw [Matrix.mul_assoc, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal]
  simp only [csgDistMatrix_apply]
  by_cases huv : G.Reachable u v
  · obtain ⟨p, hp⟩ := huv.exists_path_of_dist
    have hcompat : AreDistCompat G φ u v :=
      IsConjSkewGain.areDistCompat_of_csgMaxDistMatrix_eq_csgMinDistMatrix_at hφ heq huv
    have hcompat_sw : AreDistCompat G (SimpleGraph.conjSkewSwitch φ ζ) u v :=
      (areDistCompat_conjSkewSwitch_iff hφ ζ u v).mpr hcompat
    rw [IsConjSkewGain.maxShortestWalkGain_eq_walkGain (hφ.conjSkewSwitch ζ) hcompat_sw hp,
      IsConjSkewGain.maxShortestWalkGain_eq_walkGain hφ hcompat hp, walkGain_conjSkewSwitch]
    simp only [Pi.star_apply]
    ring
  · simp [dist_eq_zero_of_not_reachable huv]

/-- When `D^{max}(G^φ) = D^{min}(G^φ)` and `φ` is switching-equivalent to `ψ`, `D(G^ψ)` is
unitarily conjugate to `D(G^φ)`. -/
theorem IsConjSkewGain.isConjSkewSwitchingEquiv_csgDistMatrix_unitary_conj
    {G : SimpleGraph V} {φ ψ : G.Dart → ℂ} (hφ : G.IsConjSkewGain φ)
    (hsw : G.IsConjSkewSwitchingEquiv φ ψ)
    (heq : csgMaxDistMatrix G φ = csgMinDistMatrix G φ) :
    ∃ U : Matrix.unitaryGroup V ℂ,
      csgDistMatrix G ψ = (U : Matrix V V ℂ)ᴴ * csgDistMatrix G φ * (U : Matrix V V ℂ) := by
  obtain ⟨ζ, rfl⟩ := isConjSkewSwitchingEquiv_iff.mp hsw
  let D : Matrix V V ℂ := diagonal fun v ↦ (ζ v : ℂ)
  have hD : D ∈ Matrix.unitaryGroup V ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    exact diagonal_circle_mul_conjTranspose ζ
  exact ⟨⟨D, hD⟩, IsConjSkewGain.csgDistMatrix_conjSkewSwitch hφ ζ heq⟩

/-- When `D^{max}(G^φ) = D^{min}(G^φ)`, switching preserves the characteristic polynomial of the
distance matrix `D(G^φ)`. -/
theorem IsConjSkewGain.charpoly_csgDistMatrix_conjSkewSwitch
    {G : SimpleGraph V} {φ : G.Dart → ℂ} (hφ : G.IsConjSkewGain φ) (ζ : V → Circle)
    (heq : csgMaxDistMatrix G φ = csgMinDistMatrix G φ) :
    (csgDistMatrix G (SimpleGraph.conjSkewSwitch φ ζ)).charpoly =
      (csgDistMatrix G φ).charpoly := by
  rw [IsConjSkewGain.csgDistMatrix_conjSkewSwitch hφ ζ heq]
  let D : Matrix V V ℂ := diagonal fun v ↦ (ζ v : ℂ)
  calc
    (Dᴴ * csgDistMatrix G φ * D).charpoly
      = (D * (Dᴴ * csgDistMatrix G φ)).charpoly := Matrix.charpoly_mul_comm _ _
    _ = ((D * Dᴴ) * csgDistMatrix G φ).charpoly := by rw [Matrix.mul_assoc]
    _ = (csgDistMatrix G φ).charpoly := by
          rw [diagonal_circle_mul_conjTranspose ζ, one_mul]

/-- When `D^{max}(G^φ) = D^{min}(G^φ)`, the distance matrix `D(G^φ)` is Hermitian. -/
theorem IsConjSkewGain.isHermitian_csgDistMatrix_of_eq
    {G : SimpleGraph V} {φ : G.Dart → ℂ} (hφ : G.IsConjSkewGain φ)
    (heq : csgMaxDistMatrix G φ = csgMinDistMatrix G φ) :
    (csgDistMatrix G φ).IsHermitian := by
  ext u v
  rw [Matrix.conjTranspose_apply, csgDistMatrix_apply, csgDistMatrix_apply,
    G.dist_comm (u := v) (v := u)]
  by_cases huv : G.Reachable u v
  · have hcompat : AreDistCompat G φ u v :=
      IsConjSkewGain.areDistCompat_of_csgMaxDistMatrix_eq_csgMinDistMatrix_at hφ heq huv
    rw [IsConjSkewGain.maxShortestWalkGain_symm hφ hcompat huv, star_mul, star_star,
      Complex.star_def, Complex.conj_natCast, mul_comm]
  · rw [dist_eq_zero_of_not_reachable huv, Nat.cast_zero, mul_zero, star_zero, mul_zero]

/-- For any finite distance-compatible conjugate skew gain graph, `D(G^φ)` is Hermitian. -/
theorem IsConjSkewGain.isHermitian_csgDistMatrix
    {G : SimpleGraph V} {φ : G.Dart → ℂ} (hφ : G.IsConjSkewGain φ) (hcomp : IsDistCompat G φ) :
    (csgDistMatrix G φ).IsHermitian := by
  apply IsConjSkewGain.isHermitian_csgDistMatrix_of_eq hφ
  ext u v
  simp only [csgMaxDistMatrix_apply, csgMinDistMatrix_apply]
  by_cases huv : G.Reachable u v
  · rw [IsConjSkewGain.maxShortestWalkGain_eq_minShortestWalkGain hφ (hcomp.areDistCompat u v) huv]
  · simp [dist_eq_zero_of_not_reachable huv]

/-- When `D^{max}(G^φ) = D^{min}(G^φ)`, switching preserves the real eigenvalues of `D(G^φ)`. -/
theorem IsConjSkewGain.eigenvalues_csgDistMatrix_conjSkewSwitch
    {G : SimpleGraph V} {φ : G.Dart → ℂ} (hφ : G.IsConjSkewGain φ) (ζ : V → Circle)
    (heq : csgMaxDistMatrix G φ = csgMinDistMatrix G φ) :
    (IsConjSkewGain.isHermitian_csgDistMatrix_of_eq (hφ.conjSkewSwitch ζ)
        ((IsConjSkewGain.csgMaxDistMatrix_eq_csgMinDistMatrix_conjSkewSwitch_iff
          hφ ζ).mpr heq)).eigenvalues =
      (IsConjSkewGain.isHermitian_csgDistMatrix_of_eq hφ heq).eigenvalues := by
  have hH₁ := IsConjSkewGain.isHermitian_csgDistMatrix_of_eq (hφ.conjSkewSwitch ζ)
    ((IsConjSkewGain.csgMaxDistMatrix_eq_csgMinDistMatrix_conjSkewSwitch_iff hφ ζ).mpr heq)
  have hH₂ := IsConjSkewGain.isHermitian_csgDistMatrix_of_eq hφ heq
  exact (Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff hH₁ hH₂).mpr
    (IsConjSkewGain.charpoly_csgDistMatrix_conjSkewSwitch hφ ζ heq)

/-- Vertex potential `0 ↦ 1`, `1 ↦ i` on `Fin 2`. -/
noncomputable def witnessPotFinTwo : Fin 2 → Circle
  | 0 => 1
  | 1 => witnessICircle

/-- Counterexample to the proof-step matrix order `D(G^{φ^ζ}) = S D(G^φ) S^*` (`line 237`):
on `K₂` with `witnessGainFinTwo` and `witnessPotFinTwo`, `D(G^{φ^ζ}) = S^* D(G^φ) S ≠ S D(G^φ) S^*`
for `S = diagonal (fun v ↦ (witnessPotFinTwo v : ℂ))`. -/
theorem csgDistMatrix_conjSkewSwitch_ne_left_conj_right_conjTranspose :
    let G := completeGraph (Fin 2)
    let φ := witnessGainFinTwo
    let ζ := witnessPotFinTwo
    let S : Matrix (Fin 2) (Fin 2) ℂ := diagonal fun v ↦ (ζ v : ℂ)
    csgDistMatrix G (conjSkewSwitch φ ζ) = Sᴴ * csgDistMatrix G φ * S ∧
      csgDistMatrix G (conjSkewSwitch φ ζ) ≠ S * csgDistMatrix G φ * Sᴴ := by
  intro G φ ζ S
  have hcompat : IsDistCompat G φ := by
    intro u v huv
    refine (IsConjSkewGain.areDistCompat_iff_walkGain_eq
      isConjSkewGain_witnessGainFinTwo).mpr fun p q hp hq ↦ ?_
    have hd : G.dist u v = 1 := dist_eq_one_iff_adj.mpr huv
    exact congrArg (walkGain φ) (Walk.eq_of_length_le_one (hp.2.trans hd).le (hq.2.trans hd).le)
  have heq : csgMaxDistMatrix G φ = csgMinDistMatrix G φ :=
    IsConjSkewGain.csgMaxDistMatrix_eq_csgMinDistMatrix
      isConjSkewGain_witnessGainFinTwo connected_top hcompat
  refine ⟨IsConjSkewGain.csgDistMatrix_conjSkewSwitch
    isConjSkewGain_witnessGainFinTwo ζ heq, fun hbad ↦ ?_⟩
  have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1)
    (IsConjSkewGain.csgDistMatrix_conjSkewSwitch isConjSkewGain_witnessGainFinTwo ζ heq)
  have h2 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hbad
  have hdiff := h1.symm.trans h2
  dsimp only [S] at hdiff
  rw [Matrix.mul_assoc, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal]
    at hdiff
  have hd01 : G.dist 0 1 = 1 := dist_eq_one_iff_adj.mpr (by decide : G.Adj 0 1)
  have h01 : csgDistMatrix (completeGraph (Fin 2)) witnessGainFinTwo 0 1 = 2 * Complex.I := by
    let p : (completeGraph (Fin 2)).Walk 0 1 := (by decide : G.Adj 0 1).toWalk
    have hp : IsShortestPath G p := ⟨by simp [p, Walk.isPath_def], by simp [p, hd01]⟩
    rw [IsConjSkewGain.csgDistMatrix_apply_of_isShortestPath
        isConjSkewGain_witnessGainFinTwo hcompat hp,
      walkGain_toWalk, hd01, Nat.cast_one, mul_one]
    have hlt : (⟨(0, 1), (by decide : G.Adj 0 1)⟩ : G.Dart).fst <
        (⟨(0, 1), (by decide : G.Adj 0 1)⟩ : G.Dart).snd := by decide
    change witnessGainFinTwo ⟨(0, 1), (by decide : G.Adj 0 1)⟩ = 2 * Complex.I
    exact ite_eq_left_iff.mpr fun hnot ↦ absurd hlt hnot
  have hζ0 : (ζ 0 : ℂ) = 1 := rfl
  have hζ1 : (ζ 1 : ℂ) = Complex.I := rfl
  dsimp only [G, φ] at hdiff
  simp only [h01, hζ0, hζ1, Pi.star_apply, map_one, Complex.star_def, Complex.conj_I] at hdiff
  have hcontra : (-2 : ℂ) = 2 := by
    calc
      (-2 : ℂ) = 1 * (2 * (Complex.I * Complex.I)) := by rw [Complex.I_mul_I]; ring
      _ = 1 * ((2 * Complex.I) * Complex.I) := by ring
      _ = 1 * ((2 * Complex.I) * -Complex.I) := hdiff
      _ = 1 * (-(2 * (Complex.I * Complex.I))) := by ring
      _ = 2 := by rw [Complex.I_mul_I]; ring
  have hre := congrArg Complex.re hcontra
  norm_num at hre

end DistanceMatrixSwitching

/-! ### Associated Complete Conjugate Skew Gain Graph and Theorems 4.3–4.7 -/

section AssocCompleteCsg

variable {V : Type*}

/-- Canonical spanning-subgraph homomorphism embedding `G : SimpleGraph V` into
`(⊤ : SimpleGraph V)`. -/
def toTopHom (G : SimpleGraph V) : G →g (⊤ : SimpleGraph V) where
  toFun := id
  map_rel' h := h.ne

@[simp]
lemma toTopHom_apply (G : SimpleGraph V) (v : V) : toTopHom G v = v :=
  rfl

/-- If `(G, φ)` is modulus-wise distance compatible, then its modulus gain `conjSkewAbs φ` is
distance compatible. -/
theorem IsConjSkewGain.isDistCompat_conjSkewAbs_of_isModDistCompat
    {G : SimpleGraph V} {φ : G.Dart → ℂ} (hφ : G.IsConjSkewGain φ)
    (hmod : IsModDistCompat G φ) :
    IsDistCompat G (SimpleGraph.conjSkewAbs φ) := by
  rw [isDistCompat_iff G]
  refine ⟨IsConjSkewGain.isArgDistCompat_of_isConjSkewBalanced
      hφ.conjSkewAbs hφ.isConjSkewBalanced_conjSkewAbs,
    fun u v huv p q hp hq ↦ ?_⟩
  rw [hφ.walkGain_conjSkewAbs p, hφ.walkGain_conjSkewAbs q, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (norm_nonneg _)]
  exact hmod u v huv p q hp hq

/-- The associated complete-graph gain `φ' : (⊤ : SimpleGraph V).Dart → ℂ` defined on `K_n` by
`φ' (u, v) = φ^{max}_{(u, v)} * d(u, v)`. -/
noncomputable def assocCompleteGain [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (φ : G.Dart → ℂ) : (⊤ : SimpleGraph V).Dart → ℂ :=
  fun d ↦ maxShortestWalkGain G φ d.fst d.snd * (G.dist d.fst d.snd : ℂ)

/-- Definitional unfolding of `Papers.arxiv_2307_05718.assocCompleteGain`. -/
theorem assocCompleteGain_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) (φ : G.Dart → ℂ) :
    assocCompleteGain G φ =
      fun d : (⊤ : SimpleGraph V).Dart ↦
        maxShortestWalkGain G φ d.fst d.snd * (G.dist d.fst d.snd : ℂ) :=
  rfl

/-- Evaluation of `Papers.arxiv_2307_05718.assocCompleteGain` on a dart of `⊤`. -/
@[simp]
theorem assocCompleteGain_apply [Fintype V] [DecidableEq V] (G : SimpleGraph V) (φ : G.Dart → ℂ)
    (d : (⊤ : SimpleGraph V).Dart) :
    assocCompleteGain G φ d = maxShortestWalkGain G φ d.fst d.snd * (G.dist d.fst d.snd : ℂ) :=
  rfl

section FiniteAssoc

variable [Fintype V] [DecidableEq V]

/-- For a finite connected distance-compatible csg `(G, φ)`, `assocCompleteGain G φ` is a
conjugate skew gain on the complete graph `⊤ : SimpleGraph V`. -/
theorem isConjSkewGain_assocCompleteGain {G : SimpleGraph V} {φ : G.Dart → ℂ}
    (hφ : G.IsConjSkewGain φ) (hconn : G.Connected) (hcomp : IsDistCompat G φ) :
    (⊤ : SimpleGraph V).IsConjSkewGain (assocCompleteGain G φ) := by
  refine ⟨fun d ↦ ?_, fun d ↦ ?_⟩
  · obtain ⟨p, hp⟩ := (hconn d.fst d.snd).exists_path_of_dist
    have hne : d.fst ≠ d.snd := d.adj
    have hd_pos : 0 < G.dist d.fst d.snd := (hconn d.fst d.snd).pos_dist_of_ne hne
    rw [assocCompleteGain_apply,
      IsConjSkewGain.maxShortestWalkGain_eq_walkGain hφ (hcomp.areDistCompat d.fst d.snd) hp]
    exact mul_ne_zero (hφ.walkGain_ne_zero p) (Nat.cast_ne_zero.mpr hd_pos.ne')
  · rw [assocCompleteGain_apply, assocCompleteGain_apply]
    change maxShortestWalkGain G φ d.snd d.fst * (G.dist d.snd d.fst : ℂ) =
      star (maxShortestWalkGain G φ d.fst d.snd * (G.dist d.fst d.snd : ℂ))
    rw [IsConjSkewGain.maxShortestWalkGain_symm
        hφ (hcomp.areDistCompat d.fst d.snd) (hconn d.fst d.snd),
      G.dist_comm (u := d.snd) (v := d.fst), star_mul, Complex.star_def, Complex.conj_natCast,
      ← Complex.star_def, mul_comm]

/-- The Hermitian adjacency matrix of `K_n^{φ'}` equals the distance matrix `D(G^φ)`. -/
theorem hermitianAdjMatrix_top_assocCompleteGain (G : SimpleGraph V) (φ : G.Dart → ℂ) :
    (⊤ : SimpleGraph V).hermitianAdjMatrix (assocCompleteGain G φ) = csgDistMatrix G φ := by
  ext u v
  by_cases huv : u = v
  · subst huv
    rw [diag_hermitianAdjMatrix, csgDistMatrix_apply, dist_self, Nat.cast_zero, mul_zero]
  · have hadj : (⊤ : SimpleGraph V).Adj u v := huv
    rw [hermitianAdjMatrix_apply_of_adj _ _ hadj, assocCompleteGain_apply, csgDistMatrix_apply]

/-- Restricting `assocCompleteGain G φ` back to `G` recovers `φ`. -/
theorem conjSkewPullback_toTopHom_assocCompleteGain (G : SimpleGraph V) (φ : G.Dart → ℂ) :
    conjSkewPullback (toTopHom G) (assocCompleteGain G φ) = φ := by
  ext d
  rcases d with ⟨⟨u, v⟩, hadj⟩
  rw [conjSkewPullback_apply, assocCompleteGain_apply]
  change maxShortestWalkGain G φ u v * (G.dist u v : ℂ) = φ ⟨(u, v), hadj⟩
  have hd : G.dist u v = 1 := dist_eq_one_iff_adj.mpr hadj
  have hmem : maxShortestWalkGain G φ u v ∈ shortestWalkGains G φ u v :=
    maxShortestWalkGain_mem φ hadj.reachable
  obtain ⟨p, hp, hpeq⟩ := mem_shortestWalkGains_iff.mp hmem
  have hp1 : p.length = 1 := hp.2.trans hd
  have hpeq_toWalk : p = hadj.toWalk := Walk.eq_of_length_le_one hp1.le (by simp)
  rw [hd, Nat.cast_one, mul_one, ← hpeq, hpeq_toWalk, walkGain_toWalk]

/-- Under modulus-wise distance compatibility, `assocCompleteGain G (conjSkewAbs φ)` agrees with
`conjSkewAbs (assocCompleteGain G φ)`. -/
theorem IsConjSkewGain.assocCompleteGain_conjSkewAbs
    {G : SimpleGraph V} {φ : G.Dart → ℂ} (hφ : G.IsConjSkewGain φ)
    (hmod : IsModDistCompat G φ) :
    assocCompleteGain G (SimpleGraph.conjSkewAbs φ) =
      SimpleGraph.conjSkewAbs (assocCompleteGain G φ) := by
  ext d
  rw [assocCompleteGain_apply, conjSkewAbs_apply, assocCompleteGain_apply]
  by_cases huv : G.Reachable d.fst d.snd
  · obtain ⟨p, hp, hpeq⟩ := mem_shortestWalkGains_iff.mp (maxShortestWalkGain_mem φ huv)
    obtain ⟨q, hq, hqeq⟩ := mem_shortestWalkGains_iff.mp
      (maxShortestWalkGain_mem (SimpleGraph.conjSkewAbs φ) huv)
    rw [← hqeq, hφ.walkGain_conjSkewAbs q, hmod.areModDistCompat d.fst d.snd q p hq hp,
      hpeq, norm_mul, Complex.norm_natCast, Complex.ofReal_mul, Complex.ofReal_natCast]
  · simp [dist_eq_zero_of_not_reachable huv]

/-- **Theorem 4.3**: a conjugate skew gain graph `(G, φ)` is balanced if
and only if `φ` is switching-equivalent to `conjSkewAbs φ`. -/
theorem csg_balanced_iff_switchingEquiv_abs {W : Type*} {G : SimpleGraph W} {φ : G.Dart → ℂ}
    (hφ : G.IsConjSkewGain φ) :
    G.IsConjSkewBalanced φ ↔ G.IsConjSkewSwitchingEquiv φ (SimpleGraph.conjSkewAbs φ) :=
  hφ.isConjSkewBalanced_iff_isConjSkewSwitchingEquiv_abs

/-- **Theorem 4.4**: a finite conjugate skew gain graph `(G, φ)` is balanced
if and only if `H(G, φ)` and `H(G, conjSkewAbs φ)` have the same characteristic polynomial. -/
theorem csg_balanced_iff_hermitianAdjMatrix_cospectral_abs {G : SimpleGraph V} {φ : G.Dart → ℂ}
    (hφ : G.IsConjSkewGain φ) :
    G.IsConjSkewBalanced φ ↔
      (G.hermitianAdjMatrix φ).charpoly =
        (G.hermitianAdjMatrix (SimpleGraph.conjSkewAbs φ)).charpoly :=
  hφ.charpoly_hermitianAdjMatrix_eq_abs_iff.symm

/-- **Theorem 4.4 (`\label{switchshk1}`, eigenvalues form)**: a finite conjugate skew gain graph
`(G, φ)` is balanced if and only if `H(G, φ)` and `H(G, conjSkewAbs φ)` have identical Hermitian
eigenvalue functions. -/
theorem csg_balanced_iff_eigenvalues_hermitianAdjMatrix_eq_abs {G : SimpleGraph V}
    {φ : G.Dart → ℂ} (hφ : G.IsConjSkewGain φ) :
    G.IsConjSkewBalanced φ ↔
      hφ.isHermitian_hermitianAdjMatrix.eigenvalues =
        hφ.conjSkewAbs.isHermitian_hermitianAdjMatrix.eigenvalues := by
  rw [csg_balanced_iff_hermitianAdjMatrix_cospectral_abs hφ,
    ← Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff
      hφ.isHermitian_hermitianAdjMatrix hφ.conjSkewAbs.isHermitian_hermitianAdjMatrix]

private lemma walkGain_neg_eq {W : Type*} {G : SimpleGraph W} (φ : G.Dart → ℂ) {u v : W}
    (p : G.Walk u v) : walkGain (-φ) p = (-1 : ℂ) ^ p.length * walkGain φ p := by
  induction p with
  | nil => simp
  | cons _ _ ih =>
    rw [walkGain_cons, walkGain_cons, Pi.neg_apply, ih, Walk.length_cons, pow_succ']
    ring

private lemma complex_eq_one_of_norm_eq_one_of_re_eq_one {z : ℂ} (hn : ‖z‖ = 1) (hre : z.re = 1) :
    z = 1 := by
  have hsq : z.re ^ 2 + z.im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, hn, sq] using Complex.normSq_eq_norm_sq z
  have him : z.im = 0 := by
    rw [hre, one_pow] at hsq
    nlinarith [sq_nonneg z.im]
  exact Complex.ext hre him

private lemma conjSkewSwitch_eq_neg_conjSkewAbs_of_neg {W : Type*} {G : SimpleGraph W}
    {φ : G.Dart → ℂ} {ζ : W → Circle}
    (hζ : SimpleGraph.conjSkewSwitch (-φ) ζ = SimpleGraph.conjSkewAbs (-φ)) :
    SimpleGraph.conjSkewSwitch φ ζ = -SimpleGraph.conjSkewAbs φ := by
  ext d
  have hd := congrFun hζ d
  rw [conjSkewSwitch_apply, Pi.neg_apply, conjSkewAbs_apply, Pi.neg_apply, norm_neg] at hd
  rw [Pi.neg_apply, conjSkewAbs_apply, conjSkewSwitch_apply]
  linear_combination -hd

private lemma hermitianAdjMatrix_neg_conjSkewAbs {W : Type*} (G : SimpleGraph W)
    (φ : G.Dart → ℂ) :
    G.hermitianAdjMatrix (-SimpleGraph.conjSkewAbs φ) =
      -((G.absAdjMatrix φ).map Complex.ofReal) := by
  ext u v
  by_cases h : G.Adj u v
  · simp [h]
  · simp [h]

/-- **Theorem 4.4 (`\label{switchshk1}`, real spectrum form on connected graphs)**: a finite
connected conjugate skew gain graph `(G, φ)` is balanced if and only if `H(G, φ)` and
`H(G, conjSkewAbs φ)` have the same real spectrum `spectrum ℝ`. -/
theorem csg_balanced_iff_spectrum_real_hermitianAdjMatrix_eq_abs {G : SimpleGraph V}
    {φ : G.Dart → ℂ} (hφ : G.IsConjSkewGain φ) (hconn : G.Connected) :
    G.IsConjSkewBalanced φ ↔
      spectrum ℝ (G.hermitianAdjMatrix φ) =
        spectrum ℝ (G.hermitianAdjMatrix (SimpleGraph.conjSkewAbs φ)) := by
  classical
  refine ⟨fun hbal ↦ ?_, fun hspec ↦ ?_⟩
  · have heig := (csg_balanced_iff_eigenvalues_hermitianAdjMatrix_eq_abs hφ).mp hbal
    rw [hφ.isHermitian_hermitianAdjMatrix.spectrum_real_eq_range_eigenvalues,
      hφ.conjSkewAbs.isHermitian_hermitianAdjMatrix.spectrum_real_eq_range_eigenvalues, heig]
  · have hH := hφ.isHermitian_hermitianAdjMatrix
    have hH_abs := hφ.conjSkewAbs.isHermitian_hermitianAdjMatrix
    have hspecC :
        spectrum ℂ (G.hermitianAdjMatrix φ) =
          spectrum ℂ (G.hermitianAdjMatrix (SimpleGraph.conjSkewAbs φ)) := by
      rw [hH.spectrum_eq_image_range, hH_abs.spectrum_eq_image_range,
        ← hH.spectrum_real_eq_range_eigenvalues, ← hH_abs.spectrum_real_eq_range_eigenvalues,
        hspec]
    have hρ :
        spectralRadius ℂ (G.hermitianAdjMatrix φ) =
          spectralRadius ℂ (G.hermitianAdjMatrix (SimpleGraph.conjSkewAbs φ)) := by
      simp only [spectralRadius_eq_of_unital, hspecC]
    rcases (hφ.spectralRadius_hermitianAdjMatrix_eq_abs_iff hconn).mp hρ with hbal | hneg_bal
    · exact hbal
    · rcases subsingleton_or_nontrivial V with _ | _
      · exact IsConjSkewBalanced.of_isAcyclic IsAcyclic.of_subsingleton φ
      · have : Nonempty V := hconn.nonempty
        have hA : (G.absAdjMatrix φ).IsIrreducible := hφ.isIrreducible_absAdjMatrix hconn
        obtain ⟨r, hr, v, hv, hAv⟩ := hA.exists_mulVec_eq_smul
        let vC : V → ℂ := fun i ↦ (v i : ℂ)
        have hvC : vC ≠ 0 := by
          obtain ⟨i₀⟩ := hconn.nonempty
          intro hzero
          have := congrFun hzero i₀
          simp only [vC, Pi.zero_apply, Complex.ofReal_eq_zero] at this
          exact (hv i₀).ne' this
        have hmul_abs :
            G.hermitianAdjMatrix (SimpleGraph.conjSkewAbs φ) *ᵥ vC = (r : ℂ) • vC := by
          rw [← G.map_absAdjMatrix φ]
          ext i
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, vC]
          have hi := congrFun hAv i
          simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi
          exact_mod_cast hi
        have hr_specC_abs :
            (r : ℂ) ∈ spectrum ℂ (G.hermitianAdjMatrix (SimpleGraph.conjSkewAbs φ)) :=
          Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨vC, hvC, hmul_abs⟩
        have hr_specR_abs :
            r ∈ spectrum ℝ (G.hermitianAdjMatrix (SimpleGraph.conjSkewAbs φ)) := by
          rw [hH_abs.spectrum_eq_image_range] at hr_specC_abs
          obtain ⟨μ, hμ, hμr⟩ := hr_specC_abs
          rw [hH_abs.spectrum_real_eq_range_eigenvalues, ← Complex.ofReal_injective hμr]
          exact hμ
        have hr_specR : r ∈ spectrum ℝ (G.hermitianAdjMatrix φ) := hspec ▸ hr_specR_abs
        rw [hH.spectrum_real_eq_range_eigenvalues] at hr_specR
        obtain ⟨i₀, hi₀⟩ := hr_specR
        let u₀ : V → ℂ := ⇑(hH.eigenvectorBasis i₀)
        have hu₀_ne : u₀ ≠ 0 :=
          (WithLp.ofLp_eq_zero 2).ne.mpr (hH.eigenvectorBasis.orthonormal.ne_zero i₀)
        have hHu₀ : G.hermitianAdjMatrix φ *ᵥ u₀ = (r : ℂ) • u₀ := by
          have heig := hH.mulVec_eigenvectorBasis i₀
          rw [RCLike.real_smul_eq_coe_smul (K := ℂ), hi₀] at heig
          exact heig
        obtain ⟨ζ, hζ⟩ := hφ.neg.isConjSkewBalanced_iff_isConjSkewSwitchingEquiv_abs.mp hneg_bal
        have hsw_eq := conjSkewSwitch_eq_neg_conjSkewAbs_of_neg hζ.symm
        let D : Matrix V V ℂ := diagonal fun i ↦ (ζ i : ℂ)
        let z : V → ℂ := Dᴴ *ᵥ u₀
        have hz_ne : z ≠ 0 := by
          intro hz0
          apply hu₀_ne
          calc
            u₀ = (1 : Matrix V V ℂ) *ᵥ u₀ := (Matrix.one_mulVec u₀).symm
            _ = (D * Dᴴ) *ᵥ u₀ := by rw [diagonal_circle_mul_conjTranspose ζ]
            _ = D *ᵥ (Dᴴ *ᵥ u₀) := (Matrix.mulVec_mulVec u₀ D Dᴴ).symm
            _ = 0 := by simp [z, hz0]
        have hAz : (G.absAdjMatrix φ).map Complex.ofReal *ᵥ z = (-r : ℂ) • z := by
          have hHsw := G.hermitianAdjMatrix_conjSkewSwitch φ ζ
          rw [hsw_eq, hermitianAdjMatrix_neg_conjSkewAbs] at hHsw
          have hnegAz : -((G.absAdjMatrix φ).map Complex.ofReal *ᵥ z) = (r : ℂ) • z := by
            calc
              -((G.absAdjMatrix φ).map Complex.ofReal *ᵥ z)
                = (-((G.absAdjMatrix φ).map Complex.ofReal)) *ᵥ z := by rw [Matrix.neg_mulVec]
              _ = (Dᴴ * G.hermitianAdjMatrix φ * D) *ᵥ (Dᴴ *ᵥ u₀) := by rw [← hHsw]
              _ = Dᴴ *ᵥ (G.hermitianAdjMatrix φ *ᵥ ((D * Dᴴ) *ᵥ u₀)) := by
                    simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
              _ = Dᴴ *ᵥ (G.hermitianAdjMatrix φ *ᵥ u₀) := by
                    rw [diagonal_circle_mul_conjTranspose ζ, Matrix.one_mulVec]
              _ = Dᴴ *ᵥ ((r : ℂ) • u₀) := by rw [hHu₀]
              _ = (r : ℂ) • z := by rw [Matrix.mulVec_smul]
          calc
            (G.absAdjMatrix φ).map Complex.ofReal *ᵥ z
              = -(-((G.absAdjMatrix φ).map Complex.ofReal *ᵥ z)) := by simp
            _ = -((r : ℂ) • z) := by rw [hnegAz]
            _ = (-r : ℂ) • z := by rw [neg_smul]
        let y : V → ℝ := fun i ↦ ‖z i‖
        have hy_nonneg : 0 ≤ y := fun _ ↦ norm_nonneg _
        have hy_ne : y ≠ 0 := fun h ↦ hz_ne (funext fun i ↦ norm_eq_zero.mp (congrFun h i))
        have hle_ray : r • y ≤ G.absAdjMatrix φ *ᵥ y := fun i ↦ by
          have hrow := congrFun hAz i
          calc
            (r • y) i = ‖(-r : ℂ) * z i‖ := by
                rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_neg, Complex.norm_real,
                  Real.norm_of_nonneg hr.le]
            _ = ‖((G.absAdjMatrix φ).map Complex.ofReal *ᵥ z) i‖ := by rw [hrow]; simp
            _ = ‖∑ j : V, ((G.absAdjMatrix φ i j : ℝ) : ℂ) * z j‖ := rfl
            _ ≤ ∑ j : V, ‖((G.absAdjMatrix φ i j : ℝ) : ℂ) * z j‖ := norm_sum_le _ _
            _ = (G.absAdjMatrix φ *ᵥ y) i := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [norm_mul, Complex.norm_real,
                  Real.norm_of_nonneg (G.absAdjMatrix_nonneg φ i j)]
        have hAy : G.absAdjMatrix φ *ᵥ y = r • y :=
          hA.mulVec_eq_smul_of_smul_le_mulVec hv hAv hle_ray
        have hy_pos : ∀ i, 0 < y i := fun i ↦ hA.pos_of_mulVec_eq_smul hy_nonneg hy_ne hAy i
        let w : V → ℂ := fun i ↦ z i / (y i : ℂ)
        have hw_norm : ∀ i, ‖w i‖ = 1 := fun i ↦ by
          dsimp [w]
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hy_pos i).le,
            div_self (hy_pos i).ne']
        have hw_mul : ∀ i, (y i : ℂ) * w i = z i := fun i ↦
          mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hy_pos i).ne')
        have hw_star_self : ∀ i, star (w i) * w i = 1 := fun i ↦ by
          rw [Complex.star_def, Complex.conj_mul', hw_norm i, Complex.ofReal_one, one_pow]
        have hw_adj : ∀ {u a : V}, G.Adj u a → w a = -w u := fun {u a} hua ↦ by
          have hrowC :
              ∑ k : V, (G.absAdjMatrix φ u k : ℂ) * (-(star (w u) * w k)) * (y k : ℂ) =
                ((r * y u : ℝ) : ℂ) := by
            have hrowAz := congrFun hAz u
            simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply,
              smul_eq_mul] at hrowAz
            calc
              ∑ k : V, (G.absAdjMatrix φ u k : ℂ) * (-(star (w u) * w k)) * (y k : ℂ)
                = -(star (w u)) * ∑ k : V, (G.absAdjMatrix φ u k : ℂ) * ((y k : ℂ) * w k) := by
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun k _ ↦ ?_
                    ring
              _ = -(star (w u)) * ∑ k : V, (G.absAdjMatrix φ u k : ℂ) * z k := by
                    congr 1
                    exact Finset.sum_congr rfl fun k _ ↦ by rw [hw_mul k]
              _ = -(star (w u)) * (((-r : ℂ) * ((y u : ℂ) * w u))) := by
                    rw [hrowAz, hw_mul u]
              _ = (r : ℂ) * (y u : ℂ) * (star (w u) * w u) := by ring
              _ = ((r * y u : ℝ) : ℂ) := by
                    rw [hw_star_self u, mul_one, Complex.ofReal_mul]
          have hrowR :
              ∑ k : V, G.absAdjMatrix φ u k * (-(star (w u) * w k)).re * y k = r * y u := by
            have h := congrArg Complex.re hrowC
            rw [Complex.re_sum, Complex.ofReal_re] at h
            rw [← h]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp
            ring
          have hAy_u : ∑ k : V, G.absAdjMatrix φ u k * y k = r * y u := by
            simpa [Matrix.mulVec, dotProduct] using congrFun hAy u
          have hle_term : ∀ k ∈ (Finset.univ : Finset V),
              G.absAdjMatrix φ u k * (-(star (w u) * w k)).re * y k ≤
                G.absAdjMatrix φ u k * y k := fun k _ ↦ by
            have hnorm_one : ‖-(star (w u) * w k)‖ = 1 := by
              rw [norm_neg, norm_mul, norm_star, hw_norm u, hw_norm k, mul_one]
            have hre_le : (-(star (w u) * w k)).re ≤ 1 := hnorm_one ▸ Complex.re_le_norm _
            have h1 := mul_le_mul_of_nonneg_left hre_le (G.absAdjMatrix_nonneg φ u k)
            rw [mul_one] at h1
            exact mul_le_mul_of_nonneg_right h1 (hy_pos k).le
          have ha_eq :
              G.absAdjMatrix φ u a * (-(star (w u) * w a)).re * y a = G.absAdjMatrix φ u a * y a :=
            (Finset.sum_eq_sum_iff_of_le hle_term).mp (hrowR.trans hAy_u.symm) a
              (Finset.mem_univ a)
          have hAua_pos : 0 < G.absAdjMatrix φ u a := by
            rw [G.absAdjMatrix_apply_of_adj φ hua]
            exact hφ.norm_pos _
          have hre_one : (-(star (w u) * w a)).re = 1 := by
            have hmul_eq : G.absAdjMatrix φ u a * (-(star (w u) * w a)).re =
                G.absAdjMatrix φ u a * 1 := by
              have h1 := mul_right_cancel₀ (hy_pos a).ne' ha_eq
              simpa [mul_one] using h1
            exact mul_left_cancel₀ hAua_pos.ne' hmul_eq
          have hnorm_one : ‖-(star (w u) * w a)‖ = 1 := by
            rw [norm_neg, norm_mul, norm_star, hw_norm u, hw_norm a, mul_one]
          have hneg_one := complex_eq_one_of_norm_eq_one_of_re_eq_one hnorm_one hre_one
          have hw_prod : star (w u) * w a = -1 := neg_eq_iff_eq_neg.mp hneg_one
          calc
            w a = (w u * star (w u)) * w a := by
                rw [mul_comm (w u) (star (w u)), hw_star_self u, one_mul]
            _ = w u * (star (w u) * w a) := by ring
            _ = -w u := by rw [hw_prod, mul_neg_one]
        have hw_walk : ∀ {a b : V} (p : G.Walk a b), w b = (-1 : ℂ) ^ p.length * w a := by
          intro a b p
          induction p with
          | nil => simp
          | @cons _ x _ hadj q ih =>
            rw [ih, hw_adj hadj, Walk.length_cons, pow_succ']
            ring
        intro u c hc
        have hc_eq : w u = (-1 : ℂ) ^ c.length * w u := hw_walk c
        have hw_ne : w u ≠ 0 := by
          intro h0
          have := hw_norm u
          rw [h0, norm_zero] at this
          norm_num at this
        have hpow_one : (-1 : ℂ) ^ c.length = 1 := by
          have : (-1 : ℂ) ^ c.length * w u = 1 * w u := by simpa using hc_eq.symm
          exact mul_right_cancel₀ hw_ne this
        have hneg_c := hneg_bal u c hc
        rw [walkGain_neg_eq, hpow_one, one_mul] at hneg_c
        exact hneg_c

/-- **Lemma 4.5**: Sachs coefficient formula for the
characteristic polynomial `det (X I - H(G, φ))` of a finite conjugate skew gain graph. -/
theorem csg_charpoly_coeff_sachs {G : SimpleGraph V} {φ : G.Dart → ℂ} (hφ : G.IsConjSkewGain φ)
    (k : ℕ) :
    Matrix.skewCharpolyCoeff (G.hermitianAdjMatrix φ) k =
      ∑ U ∈ G.conjSkewElemSubgraphs k,
        (-1 : ℂ) ^ (#U.edges + U.cycleCount) * (2 : ℂ) ^ U.cycleCount *
          (∏ e ∈ U.edges, (G.edgeGainNormSq φ e : ℂ)) *
          (∏ C ∈ U.cycles, (G.cycleGainRe φ C : ℂ)) :=
  hφ.skewCharpolyCoeff_hermitianAdjMatrix k

/-! ### Counterexample to Literal Theorem 4.6 and Repaired Version -/

/-- Modulus-wise (not argument-wise) distance-compatible conjugate skew gain on `cycleGraph 4`
assigning `0 → 1 : 1`, `1 → 2 : i`, `2 → 3 : i`, `3 → 0 : 1` (and conjugates on reverse darts). -/
def witnessModNotArgCycle4 : (cycleGraph 4).Dart → ℂ := fun d ↦
  match d.fst, d.snd with
  | 1, 2 => Complex.I
  | 2, 1 => -Complex.I
  | 2, 3 => Complex.I
  | 3, 2 => -Complex.I
  | _, _ => 1

/-- `witnessModNotArgCycle4` is a conjugate skew gain on `cycleGraph 4`. -/
theorem isConjSkewGain_witnessModNotArgCycle4 :
    (cycleGraph 4).IsConjSkewGain witnessModNotArgCycle4 := by
  refine ⟨fun d ↦ ?_, fun d ↦ ?_⟩
  · rcases d with ⟨⟨u, v⟩, _⟩
    fin_cases u <;> fin_cases v <;> simp [witnessModNotArgCycle4, Complex.I_ne_zero]
  · rcases d with ⟨⟨u, v⟩, _⟩
    fin_cases u <;> fin_cases v <;> simp [witnessModNotArgCycle4]

/-- Every dart of `witnessModNotArgCycle4` has norm `1`, so `witnessModNotArgCycle4` is trivially
modulus-wise distance compatible. -/
theorem isModDistCompat_witnessModNotArgCycle4 :
    IsModDistCompat (cycleGraph 4) witnessModNotArgCycle4 := by
  have hnorm_d : ∀ d : (cycleGraph 4).Dart, ‖witnessModNotArgCycle4 d‖ = 1 := fun d ↦ by
    rcases d with ⟨⟨u, v⟩, _⟩
    fin_cases u <;> fin_cases v <;> simp [witnessModNotArgCycle4]
  intro u v _ p q _ _
  rw [isConjSkewGain_witnessModNotArgCycle4.norm_walkGain p,
    isConjSkewGain_witnessModNotArgCycle4.norm_walkGain q]
  have hprod : ∀ {a b : Fin 4} (r : (cycleGraph 4).Walk a b),
      (r.darts.map fun d ↦ ‖witnessModNotArgCycle4 d‖).prod = 1 := fun r ↦ by
    induction r with
    | nil => simp
    | cons _ _ _ => simp [hnorm_d]
  rw [hprod p, hprod q]

/-- `witnessModNotArgCycle4` is not balanced (the 4-cycle `0 → 1 → 2 → 3 → 0` has gain `-1`). -/
theorem not_isConjSkewBalanced_witnessModNotArgCycle4 :
    ¬ (cycleGraph 4).IsConjSkewBalanced witnessModNotArgCycle4 := by
  intro hbal
  let c : (cycleGraph 4).Walk 0 0 :=
    Walk.cons (by decide : (cycleGraph 4).Adj 0 1)
      (Walk.cons (by decide : (cycleGraph 4).Adj 1 2)
        (Walk.cons (by decide : (cycleGraph 4).Adj 2 3)
          (Walk.cons (by decide : (cycleGraph 4).Adj 3 0) Walk.nil)))
  have hc : c.IsCycle := by
    simp [c, Walk.isCycle_def, Walk.isTrail_def]
  have hgain : walkGain witnessModNotArgCycle4 c = -1 := by
    simp [c, walkGain_cons, witnessModNotArgCycle4]
  have h := hbal 0 c hc
  rw [hgain] at h
  norm_num at h

private lemma dist_cycle4_zero_two : (cycleGraph 4).dist 0 2 = 2 := by
  have hconn := (connected_cycleGraph_add_one (n := 3)) 0 2
  have hle : (cycleGraph 4).dist 0 2 ≤ 2 :=
    (dist_le (Walk.cons (by decide : (cycleGraph 4).Adj 0 1)
      (Walk.cons (by decide : (cycleGraph 4).Adj 1 2) Walk.nil))).trans_eq rfl
  have hne0 : (cycleGraph 4).dist 0 2 ≠ 0 := (hconn.pos_dist_of_ne (by decide)).ne'
  have hne1 : (cycleGraph 4).dist 0 2 ≠ 1 := by
    intro h1
    have hadj : (cycleGraph 4).Adj 0 2 := dist_eq_one_iff_adj.mp h1
    revert hadj; decide
  omega

/-- On `witnessModNotArgCycle4`, `D^{max} ≠ D^{min}`, so `D(G^φ)` and `φ_{(u,v)}` fail to exist
despite modulus-wise distance compatibility. -/
theorem csgMaxDistMatrix_ne_csgMinDistMatrix_witnessModNotArgCycle4 :
    csgMaxDistMatrix (cycleGraph 4) witnessModNotArgCycle4 ≠
      csgMinDistMatrix (cycleGraph 4) witnessModNotArgCycle4 := by
  intro heq
  have hcompat := (IsConjSkewGain.csgMaxDistMatrix_eq_csgMinDistMatrix_iff
    isConjSkewGain_witnessModNotArgCycle4 connected_cycleGraph_add_one).mp heq
  let p : (cycleGraph 4).Walk 0 2 :=
    Walk.cons (by decide : (cycleGraph 4).Adj 0 1)
      (Walk.cons (by decide : (cycleGraph 4).Adj 1 2) Walk.nil)
  let q : (cycleGraph 4).Walk 0 2 :=
    Walk.cons (by decide : (cycleGraph 4).Adj 0 3)
      (Walk.cons (by decide : (cycleGraph 4).Adj 3 2) Walk.nil)
  have hp : IsShortestPath (cycleGraph 4) p :=
    ⟨by simp [p, Walk.isPath_def], by simp [p, dist_cycle4_zero_two]⟩
  have hq : IsShortestPath (cycleGraph 4) q :=
    ⟨by simp [q, Walk.isPath_def], by simp [q, dist_cycle4_zero_two]⟩
  have heq_gain := (IsConjSkewGain.areDistCompat_iff_walkGain_eq
      isConjSkewGain_witnessModNotArgCycle4).mp
    (hcompat.areDistCompat 0 2) p q hp hq
  have hp_gain : walkGain witnessModNotArgCycle4 p = Complex.I := by
    simp [p, walkGain_cons, witnessModNotArgCycle4]
  have hq_gain : walkGain witnessModNotArgCycle4 q = -Complex.I := by
    simp [q, walkGain_cons, witnessModNotArgCycle4]
  rw [hp_gain, hq_gain] at heq_gain
  have him := congrArg Complex.im heq_gain
  norm_num at him

private lemma maxShortestWalkGain_witnessModNotArgCycle4_02 :
    maxShortestWalkGain (cycleGraph 4) witnessModNotArgCycle4 0 2 = Complex.I := by
  let p : (cycleGraph 4).Walk 0 2 :=
    Walk.cons (by decide : (cycleGraph 4).Adj 0 1)
      (Walk.cons (by decide : (cycleGraph 4).Adj 1 2) Walk.nil)
  have hmem : maxShortestWalkGain (cycleGraph 4) witnessModNotArgCycle4 0 2 ∈
      shortestWalkGains (cycleGraph 4) witnessModNotArgCycle4 0 2 :=
    maxShortestWalkGain_mem witnessModNotArgCycle4 (connected_cycleGraph_add_one 0 2)
  obtain ⟨r, hr, hreq⟩ := mem_shortestWalkGains_iff.mp hmem
  have hrlen : r.length = 2 := hr.2.trans dist_cycle4_zero_two
  have hp_mem : Complex.I ∈ shortestWalkGains (cycleGraph 4) witnessModNotArgCycle4 0 2 := by
    refine mem_shortestWalkGains_iff.mpr ⟨p, ⟨by simp [p, Walk.isPath_def],
      by simp [p, dist_cycle4_zero_two]⟩, ?_⟩
    simp [p, walkGain_cons, witnessModNotArgCycle4]
  have hle_I := complexLexLe_maxShortestWalkGain hp_mem
  have hcases : walkGain witnessModNotArgCycle4 r = Complex.I ∨
      walkGain witnessModNotArgCycle4 r = -Complex.I := by
    cases r with
    | cons h1 r1 =>
      cases r1 with
      | nil => simp at hrlen
      | cons h2 r2 =>
        cases r2 with
        | nil =>
          rename_i mid
          fin_cases mid
          · exact absurd h1 (by decide)
          · left; simp [walkGain_cons, witnessModNotArgCycle4]
          · exact absurd h2 (by decide)
          · right; simp [walkGain_cons, witnessModNotArgCycle4]
        | cons _ _ => simp at hrlen
  rw [hreq] at hcases
  rcases hcases with hI | hnI
  · exact hI
  · rw [hnI, complexLexLe_iff_toLex] at hle_I
    simp [Prod.Lex.toLex_le_toLex] at hle_I
    norm_num at hle_I

private lemma maxShortestWalkGain_witnessModNotArgCycle4_20 :
    maxShortestWalkGain (cycleGraph 4) witnessModNotArgCycle4 2 0 = Complex.I := by
  let p : (cycleGraph 4).Walk 2 0 :=
    Walk.cons (by decide : (cycleGraph 4).Adj 2 3)
      (Walk.cons (by decide : (cycleGraph 4).Adj 3 0) Walk.nil)
  have hmem : maxShortestWalkGain (cycleGraph 4) witnessModNotArgCycle4 2 0 ∈
      shortestWalkGains (cycleGraph 4) witnessModNotArgCycle4 2 0 :=
    maxShortestWalkGain_mem witnessModNotArgCycle4 (connected_cycleGraph_add_one 2 0)
  obtain ⟨r, hr, hreq⟩ := mem_shortestWalkGains_iff.mp hmem
  have hrlen : r.length = 2 := hr.2.trans (dist_comm.trans dist_cycle4_zero_two)
  have hp_mem : Complex.I ∈ shortestWalkGains (cycleGraph 4) witnessModNotArgCycle4 2 0 := by
    refine mem_shortestWalkGains_iff.mpr ⟨p, ⟨by simp [p, Walk.isPath_def],
      by simp [p, dist_comm, dist_cycle4_zero_two]⟩, ?_⟩
    simp [p, walkGain_cons, witnessModNotArgCycle4]
  have hle_I := complexLexLe_maxShortestWalkGain hp_mem
  have hcases : walkGain witnessModNotArgCycle4 r = Complex.I ∨
      walkGain witnessModNotArgCycle4 r = -Complex.I := by
    cases r with
    | cons h1 r1 =>
      cases r1 with
      | nil => simp at hrlen
      | cons h2 r2 =>
        cases r2 with
        | nil =>
          rename_i mid
          fin_cases mid
          · exact absurd h2 (by decide)
          · right; simp [walkGain_cons, witnessModNotArgCycle4]
          · exact absurd h1 (by decide)
          · left; simp [walkGain_cons, witnessModNotArgCycle4]
        | cons _ _ => simp at hrlen
  rw [hreq] at hcases
  rcases hcases with hI | hnI
  · exact hI
  · rw [hnI, complexLexLe_iff_toLex] at hle_I
    simp [Prod.Lex.toLex_le_toLex] at hle_I
    norm_num at hle_I

/-- Counterexample to the literal modulus-only hypothesis of `\label{reduced1}`: for
`witnessModNotArgCycle4`, `assocCompleteGain` fails Hermitian symmetry on `K₄` (`φ'(0, 2) = 2i`
while `φ'(2, 0) = 2i ≠ -2i`), so `K_4^{φ'}` is not a conjugate skew gain graph. -/
theorem not_isConjSkewGain_assocCompleteGain_witnessModNotArgCycle4 :
    ¬ (⊤ : SimpleGraph (Fin 4)).IsConjSkewGain
        (assocCompleteGain (cycleGraph 4) witnessModNotArgCycle4) := by
  intro htop
  let d : (⊤ : SimpleGraph (Fin 4)).Dart := ⟨(0, 2), by decide⟩
  have hsymm := htop.2 d
  change maxShortestWalkGain (cycleGraph 4) witnessModNotArgCycle4 2 0 *
        ((cycleGraph 4).dist 2 0 : ℂ) =
      star (maxShortestWalkGain (cycleGraph 4) witnessModNotArgCycle4 0 2 *
        ((cycleGraph 4).dist 0 2 : ℂ)) at hsymm
  rw [dist_comm (u := 2) (v := 0), dist_cycle4_zero_two,
    maxShortestWalkGain_witnessModNotArgCycle4_20,
    maxShortestWalkGain_witnessModNotArgCycle4_02] at hsymm
  have him := congrArg Complex.im hsymm
  norm_num at him

/-- Moreover, `D^{max}` of `witnessModNotArgCycle4` is not Hermitian. -/
theorem not_isHermitian_csgMaxDistMatrix_witnessModNotArgCycle4 :
    ¬ (csgMaxDistMatrix (cycleGraph 4) witnessModNotArgCycle4).IsHermitian := by
  intro hH
  apply not_isConjSkewGain_assocCompleteGain_witnessModNotArgCycle4
  refine ⟨fun d ↦ ?_, fun d ↦ ?_⟩
  · have hmem := maxShortestWalkGain_mem (G := cycleGraph 4) witnessModNotArgCycle4
      (connected_cycleGraph_add_one d.fst d.snd)
    obtain ⟨p, _, hp⟩ := mem_shortestWalkGains_iff.mp hmem
    have hd_pos : 0 < (cycleGraph 4).dist d.fst d.snd :=
      (connected_cycleGraph_add_one d.fst d.snd).pos_dist_of_ne d.adj
    rw [assocCompleteGain_apply, ← hp]
    exact mul_ne_zero (isConjSkewGain_witnessModNotArgCycle4.walkGain_ne_zero p)
      (Nat.cast_ne_zero.mpr hd_pos.ne')
  · rcases d with ⟨⟨u, v⟩, hadj⟩
    have hent := hH.apply v u
    rw [csgMaxDistMatrix_apply, csgMaxDistMatrix_apply] at hent
    change maxShortestWalkGain (cycleGraph 4) witnessModNotArgCycle4 v u *
          ((cycleGraph 4).dist v u : ℂ) =
        star (maxShortestWalkGain (cycleGraph 4) witnessModNotArgCycle4 u v *
          ((cycleGraph 4).dist u v : ℂ))
    exact hent.symm

/-- Repaired characterization of balance in `K_n^{φ'}`: for any finite connected distance-compatible
conjugate skew gain graph `(G, φ)`, `G` is balanced for `φ` if and only if the associated complete
csg `(⊤, assocCompleteGain G φ)` is balanced. -/
theorem IsConjSkewGain.isConjSkewBalanced_iff_top_assocCompleteGain
    {G : SimpleGraph V} {φ : G.Dart → ℂ} (hφ : G.IsConjSkewGain φ)
    (hconn : G.Connected) (hcomp : IsDistCompat G φ) :
    G.IsConjSkewBalanced φ ↔ (⊤ : SimpleGraph V).IsConjSkewBalanced (assocCompleteGain G φ) := by
  have htop : (⊤ : SimpleGraph V).IsConjSkewGain (assocCompleteGain G φ) :=
    isConjSkewGain_assocCompleteGain hφ hconn hcomp
  refine ⟨fun hbal ↦ ?_, fun htop_bal ↦ ?_⟩
  · rw [htop.isConjSkewBalanced_iff_isConjSkewSwitchingEquiv_abs]
    obtain ⟨ζ, hζ⟩ := hφ.isConjSkewBalanced_iff_isConjSkewSwitchingEquiv_abs.mp hbal
    refine ⟨ζ, ?_⟩
    have hmod : IsModDistCompat G φ := (isDistCompat_iff G φ).mp hcomp |>.2
    rw [← IsConjSkewGain.assocCompleteGain_conjSkewAbs hφ hmod]
    ext d
    rw [conjSkewSwitch_apply, assocCompleteGain_apply, assocCompleteGain_apply]
    obtain ⟨p, hp⟩ := (hconn d.fst d.snd).exists_path_of_dist
    have hcompat_abs : AreDistCompat G (SimpleGraph.conjSkewAbs φ) d.fst d.snd :=
      (IsConjSkewGain.isDistCompat_conjSkewAbs_of_isModDistCompat
        hφ hmod).areDistCompat d.fst d.snd
    rw [IsConjSkewGain.maxShortestWalkGain_eq_walkGain hφ.conjSkewAbs hcompat_abs hp,
      IsConjSkewGain.maxShortestWalkGain_eq_walkGain hφ (hcomp.areDistCompat d.fst d.snd) hp,
      hζ, walkGain_conjSkewSwitch]
    ring
  · have hpb := htop_bal.pullback htop (toTopHom G)
    rwa [conjSkewPullback_toTopHom_assocCompleteGain] at hpb

/-- **Theorem 4.7**: a finite connected conjugate skew gain graph `(G, φ)` is
balanced and modulus-wise distance compatible if and only if `G` is distance compatible (so
`D(G^φ)` exists) and `D(G^φ)` is cospectral with `D(G^{|φ|})`. -/
theorem IsConjSkewGain.isConjSkewBalanced_and_isModDistCompat_iff
    {G : SimpleGraph V} {φ : G.Dart → ℂ} (hφ : G.IsConjSkewGain φ) (hconn : G.Connected) :
    (G.IsConjSkewBalanced φ ∧ IsModDistCompat G φ) ↔
      (IsDistCompat G φ ∧
        (csgDistMatrix G φ).charpoly =
          (csgDistMatrix G (SimpleGraph.conjSkewAbs φ)).charpoly) := by
  refine ⟨fun ⟨hbal, hmod⟩ ↦ ?_, fun ⟨hcomp, hchar⟩ ↦ ?_⟩
  · have harg : IsArgDistCompat G φ := IsConjSkewGain.isArgDistCompat_of_isConjSkewBalanced hφ hbal
    have hcomp : IsDistCompat G φ := (isDistCompat_iff G φ).mpr ⟨harg, hmod⟩
    refine ⟨hcomp, ?_⟩
    have htop := isConjSkewGain_assocCompleteGain hφ hconn hcomp
    have htop_bal :=
      (IsConjSkewGain.isConjSkewBalanced_iff_top_assocCompleteGain hφ hconn hcomp).mp hbal
    have hchar_top := htop.charpoly_hermitianAdjMatrix_eq_abs_iff.mpr htop_bal
    rwa [hermitianAdjMatrix_top_assocCompleteGain,
      ← IsConjSkewGain.assocCompleteGain_conjSkewAbs hφ hmod,
      hermitianAdjMatrix_top_assocCompleteGain] at hchar_top
  · have hmod : IsModDistCompat G φ := (isDistCompat_iff G φ).mp hcomp |>.2
    refine ⟨?_, hmod⟩
    rw [IsConjSkewGain.isConjSkewBalanced_iff_top_assocCompleteGain hφ hconn hcomp]
    have htop := isConjSkewGain_assocCompleteGain hφ hconn hcomp
    rw [← htop.charpoly_hermitianAdjMatrix_eq_abs_iff, hermitianAdjMatrix_top_assocCompleteGain,
      ← IsConjSkewGain.assocCompleteGain_conjSkewAbs hφ hmod,
      hermitianAdjMatrix_top_assocCompleteGain]
    exact hchar

/-- Equivalent form of Theorem 4.7 expressed via equality of `D^{max}(G^φ)` and `D^{min}(G^φ)`. -/
theorem IsConjSkewGain.isConjSkewBalanced_and_isModDistCompat_iff_csgMaxDistMatrix_eq
    {G : SimpleGraph V} {φ : G.Dart → ℂ} (hφ : G.IsConjSkewGain φ) (hconn : G.Connected) :
    (G.IsConjSkewBalanced φ ∧ IsModDistCompat G φ) ↔
      (csgMaxDistMatrix G φ = csgMinDistMatrix G φ ∧
        (csgDistMatrix G φ).charpoly =
          (csgDistMatrix G (SimpleGraph.conjSkewAbs φ)).charpoly) := by
  rw [IsConjSkewGain.isConjSkewBalanced_and_isModDistCompat_iff hφ hconn,
    IsConjSkewGain.csgMaxDistMatrix_eq_csgMinDistMatrix_iff hφ hconn]

/-- When `(G, φ)` is connected, balanced, and modulus-wise distance compatible, the Hermitian
distance matrices `D(G^φ)` and `D(G^{|φ|})` share the same real eigenvalue spectrum. -/
theorem IsConjSkewGain.eigenvalues_csgDistMatrix_eq_abs_of_balanced
    {G : SimpleGraph V} {φ : G.Dart → ℂ} (hφ : G.IsConjSkewGain φ) (hconn : G.Connected)
    (hbal : G.IsConjSkewBalanced φ) (hmod : IsModDistCompat G φ) :
    let hcomp : IsDistCompat G φ :=
      (isDistCompat_iff G φ).mpr
        ⟨IsConjSkewGain.isArgDistCompat_of_isConjSkewBalanced hφ hbal, hmod⟩
    let hcomp_abs : IsDistCompat G (SimpleGraph.conjSkewAbs φ) :=
      IsConjSkewGain.isDistCompat_conjSkewAbs_of_isModDistCompat hφ hmod
    (IsConjSkewGain.isHermitian_csgDistMatrix hφ hcomp).eigenvalues =
      (IsConjSkewGain.isHermitian_csgDistMatrix hφ.conjSkewAbs hcomp_abs).eigenvalues := by
  intro hcomp hcomp_abs
  exact (Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff _ _).mpr
    ((IsConjSkewGain.isConjSkewBalanced_and_isModDistCompat_iff hφ hconn).mp ⟨hbal, hmod⟩).2

end FiniteAssoc

end AssocCompleteCsg

end Papers.arxiv_2307_05718
