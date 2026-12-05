module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Mizell, James Oxley, "Matroids
   Arising From Nested Sequences of Flats In Projective And Affine Geometries",
   arXiv:2307.02423, https://arxiv.org/abs/2307.02423, DOI: https://doi.org/10.37236/12183.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2307_02423.ProjectivePreliminaries
import PaperLib.Combinatorics.MatroidRelaxation.Whirl
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases

/-!
# Colored Hyperplane Sublemmas and Double-Counting for Projective Targets (arXiv:2307.02423)

This module formalizes the subspace cardinality prerequisites, forward necessities, minimal
non-target rank lower bound, colored hyperplane sublemmas, and bipartite incidence double-counting
inequalities from the first part of Section 3 of Matthew Mizell and James Oxley
(`arXiv:2307.02423`) under standard Lean axioms.

## Main declarations

- **Projective subspace geometry and flat cardinalities**:
  `Papers.«arxiv-2307.02423».projGeom_set_finite`,
  `Papers.«arxiv-2307.02423».projGeom_flat_ncard`,
  `qBinom_two_one`,
  `Papers.«arxiv-2307.02423».projGeom_line_ncard`,
  `Papers.«arxiv-2307.02423».projGeom_hyperplane_ncard`,
  `Papers.«arxiv-2307.02423».projGeom_ncard_hyperplanes`,
  `Papers.«arxiv-2307.02423».projGeom_ncard_hyperplanes_superset`,
  `Papers.«arxiv-2307.02423».projGeom_ncard_corank_two_subset_hyperplane`,
  `Papers.«arxiv-2307.02423».projGeom_restrict_flat_isIso`,
  `Papers.«arxiv-2307.02423».hyperplane_inter_eq_of_ne`,
  `Papers.«arxiv-2307.02423».line_inter_hyperplane_nonempty`,
  `Papers.«arxiv-2307.02423».projGeom_closure_sdiff_eq_of_ssubset`.
- **Forward necessities**:
  `Papers.«arxiv-2307.02423».binaryProjTarget_not_hasInducedRestriction_claw`,
  `Papers.«arxiv-2307.02423».binaryProjTarget_not_hasInducedRestriction_anticlaw`,
  `Papers.«arxiv-2307.02423».qaryProjTarget_not_hasInducedRestriction`.
- **Base rank bound for binary minimal non-targets**:
  `Papers.«arxiv-2307.02423».projMinimalNonTarget_four_le_r_of_binary_claw_anticlaw_free`.
- **Colored hyperplane sublemmas and bipartite double-counting**:
  `Papers.«arxiv-2307.02423».projMinimalNonTarget_proper_flat_dichotomy`,
  `Papers.«arxiv-2307.02423».green_hyperplane_sdiff_red_corank_two_subset_green`,
  `Papers.«arxiv-2307.02423».not_two_green_two_red_on_line`,
  `Papers.«arxiv-2307.02423».projMinimalNonTarget_green_hyperplane_at_most_one_red_corank_two`,
  `Papers.«arxiv-2307.02423».projMinimalNonTarget_binary_at_most_two_green_hyperplanes`,
  `Papers.«arxiv-2307.02423».projMinimalNonTarget_qary_two_le_red_hyperplanes`,
  `Papers.«arxiv-2307.02423».projMinimalNonTarget_qary_at_most_one_green_hyperplane`,
  `Papers.«arxiv-2307.02423».projMinimalNonTarget_green_red_hyperplane_ineq`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.02423`), lines 183–215:
- Line 184 (Section 3, forward necessities): Fano-complement duality between the claw $U_{3, 3}$
  and anti-claw $U_{2, 3} \oplus U_{1, 1}$, `binaryProjTarget_not_hasInducedRestriction_claw`,
  `binaryProjTarget_not_hasInducedRestriction_anticlaw`, and
  `qaryProjTarget_not_hasInducedRestriction`.
- Line 186 (Section 3, rank lower bounds):
  `projMinimalNonTarget_four_le_r_of_binary_claw_anticlaw_free` (paired with
  `projMinimalNonTarget_three_le_r_of_no_unif_two` from `ProjectivePreliminaries`).
- Lines 188–206 (Section 3, Sublemmas 3.2–3.5):
  `\label{binaryflat}` (`projMinimalNonTarget_green_hyperplane_at_most_one_red_corank_two`),
  `\label{binaryhyperplane}` (`projMinimalNonTarget_binary_at_most_two_green_hyperplanes`),
  `\label{2redhyperplanes}` (`projMinimalNonTarget_qary_two_le_red_hyperplanes`), and
  `\label{BadLineHP}` (`projMinimalNonTarget_qary_at_most_one_green_hyperplane`).
- Lines 208–215 (Section 3, equations `(1)` and `(2)`):
  `projMinimalNonTarget_green_red_hyperplane_ineq`.

-/

public section

namespace Papers.arxiv_2307_02423

open Set Matroid
open scoped LinearAlgebra.Projectivization

/-! ### 1. Projective Subspace Geometry and Flat Cardinalities -/

section SubspaceFlats

private def flatOfSubmodule {K : Type*} [DivisionRing K] {r : ℕ}
    (U : Submodule K (Fin r → K)) : Set (ℙ K (Fin r → K)) :=
  {x : ℙ K (Fin r → K) | x.rep ∈ U}

private lemma isFlat_flatOfSubmodule {K : Type*} [DivisionRing K] {r : ℕ}
    (U : Submodule K (Fin r → K)) : (projGeom K r).IsFlat (flatOfSubmodule U) := by
  rw [projGeom_def]
  exact projGeomMatroid_isFlat_iff.mpr ⟨U, rfl⟩

private lemma rk_flatOfSubmodule {K : Type*} [DivisionRing K] {r : ℕ}
    (U : Submodule K (Fin r → K)) :
    (projGeom K r).rk (flatOfSubmodule U) = Module.finrank K U := by
  rw [projGeom_def, projGeomMatroid_rk_eq_finrank]
  change Module.finrank K ↥(Submodule.span K (Projectivization.rep '' {x | x.rep ∈ U})) = _
  rw [projGeomMatroid_span_rep_setOf_mem]

private lemma flatOfSubmodule_inj {K : Type*} [DivisionRing K] {r : ℕ} :
    Function.Injective (flatOfSubmodule (K := K) (r := r)) := fun U₁ U₂ h ↦ by
  rw [← projGeomMatroid_span_rep_setOf_mem U₁, ← projGeomMatroid_span_rep_setOf_mem U₂]
  exact congrArg (fun S ↦ Submodule.span K (Projectivization.rep '' S)) h

private lemma flatOfSubmodule_le_iff {K : Type*} [DivisionRing K] {r : ℕ}
    {U₁ U₂ : Submodule K (Fin r → K)} :
    flatOfSubmodule U₁ ⊆ flatOfSubmodule U₂ ↔ U₁ ≤ U₂ := by
  refine ⟨fun h ↦ ?_, fun h _ hx ↦ h hx⟩
  rw [← projGeomMatroid_span_rep_setOf_mem U₁, ← projGeomMatroid_span_rep_setOf_mem U₂]
  exact Submodule.span_mono (image_mono h)

private lemma flatOfSubmodule_inf {K : Type*} [DivisionRing K] {r : ℕ}
    (U₁ U₂ : Submodule K (Fin r → K)) :
    flatOfSubmodule (U₁ ⊓ U₂) = flatOfSubmodule U₁ ∩ flatOfSubmodule U₂ := rfl

private lemma exists_submodule_of_isFlat {K : Type*} [DivisionRing K] {r : ℕ}
    {F : Set (ℙ K (Fin r → K))} (hF : (projGeom K r).IsFlat F) :
    ∃ U : Submodule K (Fin r → K), F = flatOfSubmodule U ∧
      Module.finrank K U = (projGeom K r).rk F := by
  rw [projGeom_def] at hF
  obtain ⟨U, rfl⟩ := projGeomMatroid_isFlat_iff.mp hF
  exact ⟨U, rfl, (rk_flatOfSubmodule U).symm⟩

private lemma isHyperplane_flatOfSubmodule_iff {K : Type*} [DivisionRing K] {r : ℕ}
    {U : Submodule K (Fin r → K)} :
    (projGeom K r).IsHyperplane (flatOfSubmodule U) ↔ Module.finrank K U + 1 = r := by
  rw [isHyperplane_iff_rk_add_one_eq_rank, and_iff_right (isFlat_flatOfSubmodule U),
    rk_flatOfSubmodule, projGeom_rank]

private lemma mk_mem_flatOfSubmodule_iff {K : Type*} [DivisionRing K] {r : ℕ}
    {U : Submodule K (Fin r → K)} {v : Fin r → K} (hv : v ≠ 0) :
    Projectivization.mk K v hv ∈ flatOfSubmodule U ↔ v ∈ U := by
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K v hv
  change (Projectivization.mk K v hv).rep ∈ U ↔ v ∈ U
  refine ⟨fun h ↦ ?_, fun h ↦ hc ▸ U.smul_mem c.1 h⟩
  rw [show v = (c⁻¹ : Kˣ) • (Projectivization.mk K v hv).rep by rw [← hc, inv_smul_smul]]
  exact U.smul_mem (c⁻¹ : Kˣ).1 h

private lemma ncard_flatOfSubmodule {K : Type*} [Field K] [Fintype K] {r : ℕ}
    (U : Submodule K (Fin r → K)) :
    (flatOfSubmodule U).ncard = qBinom (Fintype.card K) (Module.finrank K U) 1 := by
  have hrange : Set.range (Projectivization.map U.subtype U.injective_subtype) =
      flatOfSubmodule U := by
    ext x; refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨p, rfl⟩
      induction p using Projectivization.ind with | h u _ =>
        exact (mk_mem_flatOfSubmodule_iff _).mpr u.2
    · exact ⟨Projectivization.mk K ⟨x.rep, hx⟩ (fun h0 ↦ x.rep_ne_zero (congrArg Subtype.val h0)),
        Projectivization.mk_rep x⟩
  rw [← hrange, ← image_univ,
    ncard_image_of_injective _ (Projectivization.map_injective U.subtype U.injective_subtype),
    ← projGeomMatroid_ground K U, projGeomMatroid_ncard_ground]

/-- Every projective flat `F` of `projGeom K r` over a finite field `K` has cardinality
`qBinom (Fintype.card K) ((projGeom K r).rk F) 1`. -/
theorem projGeom_flat_ncard {K : Type*} [Field K] [Fintype K] {r : ℕ}
    {F : Set (ℙ K (Fin r → K))} (hF : (projGeom K r).IsFlat F) :
    F.ncard = qBinom (Fintype.card K) ((projGeom K r).rk F) 1 := by
  obtain ⟨U, rfl, hrk⟩ := exists_submodule_of_isFlat hF
  rw [← hrk, ncard_flatOfSubmodule]

/-- Every subset of `projGeom K r` over a finite division ring `K` is finite. -/
theorem projGeom_set_finite {K : Type*} [DivisionRing K] [Finite K] {r : ℕ}
    (S : Set (ℙ K (Fin r → K))) : S.Finite :=
  (projGeom K r).ground_finite.subset (subset_univ S)

/-- Evaluation of the Gaussian binomial coefficient `qBinom q 2 1 = q + 1`. -/
theorem qBinom_two_one (q : ℕ) : qBinom q 2 1 = q + 1 := by
  rw [qBinom_one_right, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, add_comm]

/-- Every projective line (rank-`2` flat) of `projGeom K r` over a finite field `K` has
`Fintype.card K + 1` points. -/
theorem projGeom_line_ncard {K : Type*} [Field K] [Fintype K] {r : ℕ}
    {L : Set (ℙ K (Fin r → K))} (hL : (projGeom K r).IsFlat L)
    (hrk : (projGeom K r).rk L = 2) : L.ncard = Fintype.card K + 1 := by
  rw [projGeom_flat_ncard hL, hrk, qBinom_two_one]

/-- Every projective hyperplane of `projGeom K r` over a finite field `K` has cardinality
`qBinom (Fintype.card K) (r - 1) 1`. -/
theorem projGeom_hyperplane_ncard {K : Type*} [Field K] [Fintype K] {r : ℕ}
    {H : Set (ℙ K (Fin r → K))} (hH : (projGeom K r).IsHyperplane H) :
    H.ncard = qBinom (Fintype.card K) (r - 1) 1 := by
  have hrk := (isHyperplane_iff_rk_add_one_eq_rank.mp hH).2
  rw [projGeom_rank] at hrk
  rw [projGeom_flat_ncard hH.isFlat, show (projGeom K r).rk H = r - 1 by omega]

/-- Restricting `projGeom K r` over a finite field `K` to any projective flat `F` yields a matroid
isomorphic to `projGeom K ((projGeom K r).rk F)`. -/
theorem projGeom_restrict_flat_isIso {K : Type*} [Field K] [Finite K] {r : ℕ}
    {F : Set (ℙ K (Fin r → K))} (hF : (projGeom K r).IsFlat F) :
    ((projGeom K r) ↾ F).IsIso (projGeom K ((projGeom K r).rk F)) := by
  let _ : Fintype K := Fintype.ofFinite K
  set d := (projGeom K r).rk F
  let M := (projGeom K r) ↾ F
  have hSimple : M.Simple := ⟨fun I hIE hI ↦ by
    have hIF : I ⊆ F := by rwa [restrict_ground_eq] at hIE
    exact restrict_indep_iff.mpr ⟨(projGeom K r).indep_of_encard_le_two (subset_univ I) hI, hIF⟩⟩
  have hRkFin : M.RankFinite :=
    (restrict_isRestriction (projGeom K r) F (subset_univ F)).rankFinite
  have hRep : M.IsRepresentableOver K := by
    have hEq : M = vectorMatroid K Projectivization.rep F := by
      change (projGeom K r) ↾ F = _
      rw [projGeom_def, projGeomMatroid_def,
        vectorMatroid_restrict (K := K) Projectivization.rep (subset_univ F)]
    exact hEq ▸ vectorMatroid_isRepresentableOver K Projectivization.rep F
  have hrkM : M.rank ≤ d := by
    rw [← rk_ground, restrict_ground_eq, restrict_rk_eq (projGeom K r) Subset.rfl]
  obtain ⟨N, hNle, hIso⟩ := exists_isRestriction_iso_projGeomMatroid_of_simple hRep hSimple hrkM
  obtain ⟨S, hSE, rfl⟩ := hNle.exists_eq_restrict
  have hcard : S.ncard = (projGeomMatroid K (Fin d → K)).E.ncard := by
    obtain ⟨e⟩ := hIso
    have h1 : M.E.ncard = ((projGeomMatroid K (Fin d → K)) ↾ S).E.ncard := by
      rw [← e.image_ground]; exact (e.ncard_image Subset.rfl).symm
    rw [restrict_ground_eq, restrict_ground_eq] at h1
    rw [← h1, projGeom_flat_ncard hF, projGeomMatroid_ncard_ground, Module.finrank_fin_fun]
  have hSeq : S = (projGeomMatroid K (Fin d → K)).E :=
    eq_of_subset_of_ncard_le hSE hcard.ge (projGeomMatroid K (Fin d → K)).ground_finite
  rw [hSeq, restrict_ground_eq_self, ← projGeom_def] at hIso
  exact hIso

/-- For `1 ≤ r`, the number of projective hyperplanes of `projGeom K r` over a finite field `K` is
`qBinom (Fintype.card K) r (r - 1)`. -/
theorem projGeom_ncard_hyperplanes {K : Type*} [Field K] [Fintype K] {r : ℕ}
    (hr : 1 ≤ r) :
    {H : Set (ℙ K (Fin r → K)) | (projGeom K r).IsHyperplane H}.ncard =
      qBinom (Fintype.card K) r (r - 1) := by
  classical
  let S : Finset (Submodule K (Fin r → K)) :=
    Finset.univ.filter fun U ↦ Module.finrank K U = r - 1
  have himg : {H | (projGeom K r).IsHyperplane H} = flatOfSubmodule '' (S : Set _) := by
    ext H; simp only [mem_ofPred_eq, mem_image, Finset.mem_coe, S, Finset.mem_filter,
      Finset.mem_univ, true_and]
    refine ⟨fun hH ↦ ?_, fun ⟨U, hU, hEq⟩ ↦ hEq ▸ isHyperplane_flatOfSubmodule_iff.mpr (by omega)⟩
    obtain ⟨U, rfl, _⟩ := exists_submodule_of_isFlat hH.isFlat
    have h1 := (isHyperplane_flatOfSubmodule_iff (U := U)).mp hH
    exact ⟨U, by omega, rfl⟩
  rw [himg, ncard_image_of_injective _ flatOfSubmodule_inj, ncard_coe_finset]
  simpa [S, Module.finrank_fin_fun] using
    Submodule.card_finrank_eq (F := K) (V := Fin r → K) (r - 1)

/-- For `2 ≤ r`, every rank-`(r - 2)` projective flat `F` of `projGeom K r` over a finite field `K`
is contained in exactly `Fintype.card K + 1` projective hyperplanes. -/
theorem projGeom_ncard_hyperplanes_superset {K : Type*} [Field K] [Fintype K] {r : ℕ}
    (hr : 2 ≤ r) {F : Set (ℙ K (Fin r → K))} (hF : (projGeom K r).IsFlat F)
    (hrk : (projGeom K r).rk F = r - 2) :
    {H : Set (ℙ K (Fin r → K)) | (projGeom K r).IsHyperplane H ∧ F ⊆ H}.ncard =
      Fintype.card K + 1 := by
  classical
  obtain ⟨W, rfl, hW⟩ := exists_submodule_of_isFlat hF
  rw [hrk] at hW
  let S : Finset (Submodule K (Fin r → K)) := Finset.univ.filter
    fun U ↦ W ≤ U ∧ U ≤ ⊤ ∧ Module.finrank K U = Module.finrank K W + 1
  have himg : {H | (projGeom K r).IsHyperplane H ∧ flatOfSubmodule W ⊆ H} =
      flatOfSubmodule '' (S : Set _) := by
    ext H; simp only [mem_ofPred_eq, mem_image, Finset.mem_coe, S, Finset.mem_filter,
      Finset.mem_univ, true_and]
    refine ⟨fun ⟨hH, hsub⟩ ↦ ?_, fun ⟨U, ⟨hWU, _, hdim⟩, hEq⟩ ↦
      hEq ▸ ⟨isHyperplane_flatOfSubmodule_iff.mpr (by omega), flatOfSubmodule_le_iff.mpr hWU⟩⟩
    obtain ⟨U, rfl, _⟩ := exists_submodule_of_isFlat hH.isFlat
    have h1 := (isHyperplane_flatOfSubmodule_iff (U := U)).mp hH
    exact ⟨U, ⟨flatOfSubmodule_le_iff.mp hsub, le_top, by omega⟩, rfl⟩
  rw [himg, ncard_image_of_injective _ flatOfSubmodule_inj, ncard_coe_finset]
  have hcard := Submodule.card_le_and_le_and_finrank_eq (u := W)
    (a := (⊤ : Submodule K (Fin r → K))) le_top 1
  simpa [S, finrank_top, Module.finrank_fin_fun, hW, show r - (r - 2) = 2 by omega,
    qBinom_two_one] using hcard

/-- For `2 ≤ r`, every projective hyperplane `H` of `projGeom K r` over a finite field `K` contains
`qBinom (Fintype.card K) (r - 1) (r - 2)` projective flats of rank `r - 2`. -/
theorem projGeom_ncard_corank_two_subset_hyperplane {K : Type*} [Field K] [Fintype K]
    {r : ℕ} (hr : 2 ≤ r) {H : Set (ℙ K (Fin r → K))} (hH : (projGeom K r).IsHyperplane H) :
    {Y : Set (ℙ K (Fin r → K)) |
        (projGeom K r).IsFlat Y ∧ Y ⊆ H ∧ (projGeom K r).rk Y = r - 2}.ncard =
      qBinom (Fintype.card K) (r - 1) (r - 2) := by
  classical
  obtain ⟨U, rfl, _⟩ := exists_submodule_of_isFlat hH.isFlat
  have hU : Module.finrank K U = r - 1 := by
    have h1 := (isHyperplane_flatOfSubmodule_iff (U := U)).mp hH; omega
  let S : Finset (Submodule K (Fin r → K)) := Finset.univ.filter
    fun Y ↦ Y ≤ U ∧ Module.finrank K Y = r - 2
  have himg :
      {Y | (projGeom K r).IsFlat Y ∧ Y ⊆ flatOfSubmodule U ∧ (projGeom K r).rk Y = r - 2} =
        flatOfSubmodule '' (S : Set _) := by
    ext Y; simp only [mem_ofPred_eq, mem_image, Finset.mem_coe, S, Finset.mem_filter,
      Finset.mem_univ, true_and]
    refine ⟨fun ⟨hY, hsub, hrk⟩ ↦ ?_, fun ⟨W, ⟨hWU, hdim⟩, hEq⟩ ↦
      hEq ▸ ⟨isFlat_flatOfSubmodule W, flatOfSubmodule_le_iff.mpr hWU,
        (rk_flatOfSubmodule W).trans hdim⟩⟩
    obtain ⟨W, rfl, hW⟩ := exists_submodule_of_isFlat hY
    exact ⟨W, ⟨flatOfSubmodule_le_iff.mp hsub, hW.trans hrk⟩, rfl⟩
  rw [himg, ncard_image_of_injective _ flatOfSubmodule_inj, ncard_coe_finset]
  simpa [S, hU] using Submodule.card_le_and_finrank_eq U (r - 2)

/-- Adjoining any point `x ∉ F` to a rank-`(r - 2)` projective flat `F` (`2 ≤ r`) spans a
projective hyperplane. -/
theorem closure_insert_isHyperplane_of_corank_two {K : Type*} [Field K] {r : ℕ}
    (hr : 2 ≤ r) {F : Set (ℙ K (Fin r → K))} (hF : (projGeom K r).IsFlat F)
    (hrk : (projGeom K r).rk F = r - 2) {x : ℙ K (Fin r → K)} (hx : x ∉ F) :
    (projGeom K r).IsHyperplane ((projGeom K r).closure (insert x F)) := by
  rw [isHyperplane_iff_rk_add_one_eq_rank]
  refine ⟨(projGeom K r).isFlat_closure _, ?_⟩
  rw [(projGeom K r).rk_closure_eq, projGeom_rank]
  have hnotcl : x ∉ (projGeom K r).closure F := by rwa [hF.closure]
  have hne : (projGeom K r).rk (insert x F) ≠ (projGeom K r).rk F := fun heq ↦
    hnotcl (((projGeom K r).mem_closure_iff_rk_insert_eq
      ((projGeom K r).isRkFinite_set F) (mem_univ x)).mpr heq)
  have hle := (projGeom K r).rk_insert_le ((projGeom K r).isRkFinite_set F) x
  have hge := (projGeom K r).rk_mono (subset_insert x F)
  omega

/-- Any two distinct projective hyperplanes of `projGeom K r` (`2 ≤ r`) intersect in a projective
flat of rank `r - 2`. -/
theorem hyperplane_inter_eq_of_ne {K : Type*} [Field K] {r : ℕ} (hr : 2 ≤ r)
    {H₁ H₂ : Set (ℙ K (Fin r → K))} (hH₁ : (projGeom K r).IsHyperplane H₁)
    (hH₂ : (projGeom K r).IsHyperplane H₂) (hne : H₁ ≠ H₂) :
    (projGeom K r).IsFlat (H₁ ∩ H₂) ∧ (projGeom K r).rk (H₁ ∩ H₂) = r - 2 := by
  obtain ⟨U₁, rfl, _⟩ := exists_submodule_of_isFlat hH₁.isFlat
  obtain ⟨U₂, rfl, _⟩ := exists_submodule_of_isFlat hH₂.isFlat
  have hd₁ := (isHyperplane_flatOfSubmodule_iff (U := U₁)).mp hH₁
  have hd₂ := (isHyperplane_flatOfSubmodule_iff (U := U₂)).mp hH₂
  refine ⟨hH₁.isFlat.inter hH₂.isFlat, ?_⟩
  rw [← flatOfSubmodule_inf, rk_flatOfSubmodule]
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq U₁ U₂
  have hle : Module.finrank K ↥(U₁ ⊔ U₂) ≤ r := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le (U₁ ⊔ U₂)
  have hlt : U₁ < U₁ ⊔ U₂ := lt_of_le_of_ne le_sup_left fun hEq ↦ hne <| by
    have h21 : U₂ ≤ U₁ := le_sup_right.trans hEq.symm.le
    exact congrArg flatOfSubmodule (Submodule.eq_of_le_of_finrank_eq h21 (by omega)).symm
  have hgt := Submodule.finrank_lt_finrank_of_lt hlt
  omega

/-- A projective flat `A` contained in a set `B` of equal rank in `projGeom K r` equals `B`. -/
theorem eq_of_isFlat_subset_of_rk_eq {K : Type*} [DivisionRing K] {r : ℕ}
    {A B : Set (ℙ K (Fin r → K))} (hA : (projGeom K r).IsFlat A) (hAB : A ⊆ B)
    (hrk : (projGeom K r).rk B = (projGeom K r).rk A) : B = A := by
  refine Subset.antisymm (fun x hxB ↦ ?_) hAB
  rw [← hA.closure]
  exact ((projGeom K r).mem_closure_iff_rk_insert_eq ((projGeom K r).isRkFinite_set A)
    (mem_univ x)).mpr <| le_antisymm
      (hrk ▸ (projGeom K r).rk_mono (insert_subset hxB hAB))
      ((projGeom K r).rk_mono (subset_insert x A))

/-- Any subset `S` of a projective flat `F` with `(projGeom K r).rk S = (projGeom K r).rk F` has
projective closure `F`. -/
theorem closure_eq_of_subset_isFlat_rk_eq {K : Type*} [DivisionRing K] {r : ℕ}
    {S F : Set (ℙ K (Fin r → K))} (hF : (projGeom K r).IsFlat F) (hSF : S ⊆ F)
    (hrk : (projGeom K r).rk S = (projGeom K r).rk F) : (projGeom K r).closure S = F :=
  (eq_of_isFlat_subset_of_rk_eq ((projGeom K r).isFlat_closure S)
    (((projGeom K r).closure_subset_closure hSF).trans hF.closure.subset)
    (hrk.symm.trans ((projGeom K r).rk_closure_eq S).symm)).symm

/-- Every restriction of `projGeom K r` is a simple matroid. -/
theorem simple_restrict_projGeom {K : Type*} [DivisionRing K] {r : ℕ}
    (S : Set (ℙ K (Fin r → K))) : ((projGeom K r) ↾ S).Simple :=
  ⟨fun I hIE hI ↦ by
    have hIS : I ⊆ S := by rwa [restrict_ground_eq] at hIE
    exact restrict_indep_iff.mpr ⟨(projGeom K r).indep_of_encard_le_two (subset_univ I) hI, hIS⟩⟩

/-- A finite-rank matroid whose ground set is independent equals `unifOn M.E M.rank`. -/
theorem indep_ground_eq_unifOn {α : Type*} (M : Matroid α) [RankFinite M]
    (h : M.Indep M.E) : M = unifOn M.E M.rank :=
  ext_indep rfl fun I hIE ↦ by
    rw [unifOn_indep_iff, and_iff_right hIE]
    exact ⟨fun hI ↦ hI.eRk_eq_encard ▸ (M.eRk_le_eRank I).trans (by rw [← M.cast_rank_eq]),
      fun _ ↦ h.subset hIE⟩

/-- Every simple rank-`2` matroid equals `unifOn M.E 2`. -/
theorem simple_rank_two_eq_unifOn {α : Type*} (M : Matroid α) [M.Simple] [RankFinite M]
    (hrk : M.rank = 2) : M = unifOn M.E 2 :=
  ext_indep rfl fun I hIE ↦ by
    rw [unifOn_indep_iff, and_iff_right hIE]
    exact ⟨fun hI ↦ hI.eRk_eq_encard ▸ (M.eRk_le_eRank I).trans (by rw [← M.cast_rank_eq, hrk]),
      fun hle ↦ M.indep_of_encard_le_two hIE hle⟩

/-- For any finite set `E`, the uniform matroid `unifOn E k` is isomorphic to `unif k E.ncard`. -/
theorem unifOn_isIso_unif {α : Type*} {E : Set α} (hE : E.Finite) (k : ℕ) :
    (unifOn E k).IsIso (unif k E.ncard) := by
  let _ : Fintype E := hE.fintype
  have hcard : Fintype.card E = E.ncard := by rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
  let f : (unifOn E k).E ≃ (unif k E.ncard).E :=
    (Fintype.equivFinOfCardEq hcard).trans (Equiv.Set.univ (Fin E.ncard)).symm
  refine ⟨Iso.ofForallIndep f fun I ↦ ?_⟩
  have hIE : ((↑) '' I : Set α) ⊆ E := by rintro _ ⟨x, _, rfl⟩; exact x.2
  rw [unifOn_indep_iff, unif_indep_iff, and_iff_right hIE,
    Subtype.val_injective.encard_image I, Subtype.val_injective.encard_image (f '' I),
    f.injective.encard_image I]

end SubspaceFlats

/-! ### 2. Fano Plane Complement Duality and Forward Necessities -/

section ForwardNecessities

private lemma fano_ground_ncard :
    (Set.univ : Set (ℙ (ZMod 2) (Fin 3 → ZMod 2))).ncard = 7 := by
  rw [← projGeomMatroid_ground (ZMod 2) (Fin 3 → ZMod 2), projGeomMatroid_ncard_ground,
    Module.finrank_fin_fun, show Fintype.card (ZMod 2) = 2 by decide, qBinom_two_three_one]

private lemma zmod_two_rep_eq_of_mk {n : ℕ} {v : Fin n → ZMod 2} (hv : v ≠ 0) :
    (Projectivization.mk (ZMod 2) v hv).rep = v := by
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep (ZMod 2) v hv
  have hc1 : c = 1 := by fin_cases c; rfl
  simpa [hc1] using hc.symm

private lemma fano_basis_compl_isIso_anticlaw
    {B : Set (ℙ (ZMod 2) (Fin 3 → ZMod 2))} (hBc : B.ncard = 3)
    (hrkB : (projGeom (ZMod 2) 3).rk B = 3) :
    ((projGeom (ZMod 2) 3) ↾ B).IsIso (unif 3 3) ∧
      (projGeom (ZMod 2) 3).rk (Set.univ \ B) = 3 ∧
      ((projGeom (ZMod 2) 3) ↾ (Set.univ \ B)).IsIso ((unif 2 3).sum (unif 1 1)) := by
  have hBfin := projGeom_set_finite B
  have hBind : (projGeom (ZMod 2) 3).Indep B := by
    rw [← nullity_eq_zero_iff_indep (subset_univ B) hBfin]
    have h := (projGeom (ZMod 2) 3).rk_add_nullity (by simpa using hBfin)
    rw [projGeom_ground, inter_univ] at h; omega
  have hIsoB : ((projGeom (ZMod 2) 3) ↾ B).IsIso (unif 3 3) := by
    have : RankFinite ((projGeom (ZMod 2) 3) ↾ B) :=
      (restrict_isRestriction (projGeom (ZMod 2) 3) B (subset_univ B)).rankFinite
    have hrB : ((projGeom (ZMod 2) 3) ↾ B).rank = 3 := by
      rw [← rk_ground, restrict_ground_eq, restrict_rk_eq (projGeom (ZMod 2) 3) Subset.rfl, hrkB]
    have hindE : ((projGeom (ZMod 2) 3) ↾ B).Indep ((projGeom (ZMod 2) 3) ↾ B).E :=
      restrict_indep_iff.mpr ⟨by simpa [restrict_ground_eq] using hBind, by simp⟩
    rw [indep_ground_eq_unifOn _ hindE, restrict_ground_eq, hrB]
    have hIsoU := unifOn_isIso_unif hBfin 3
    rwa [hBc] at hIsoU
  obtain ⟨b₀, b₁, b₂, h01, h02, h12, rfl⟩ := ncard_eq_three.mp hBc
  let pVec : Fin 3 → (Fin 3 → ZMod 2) := ![b₀.rep, b₁.rep, b₂.rep]
  have hp_li : LinearIndependent (ZMod 2) pVec := by
    classical
    rw [projGeom_def, projGeomMatroid_indep_iff] at hBind
    let f : Fin 3 ≃ ({b₀, b₁, b₂} : Set (ℙ (ZMod 2) (Fin 3 → ZMod 2))) :=
      { toFun := fun i ↦ match i with
          | 0 => ⟨b₀, mem_insert _ _⟩
          | 1 => ⟨b₁, mem_insert_of_mem _ (mem_insert _ _)⟩
          | 2 => ⟨b₂, mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _))⟩
        invFun := fun x ↦ if x.1 = b₀ then 0 else if x.1 = b₁ then 1 else 2
        left_inv := fun i ↦ by
          fin_cases i
          · simp
          · simp [h01.symm]
          · simp [h02.symm, h12.symm]
        right_inv := fun ⟨x, hx⟩ ↦ by
          rcases hx with rfl | rfl | h2
          · simp
          · simp [h01.symm]
          · obtain rfl := mem_singleton_iff.mp h2
            simp [h02.symm, h12.symm] }
    convert hBind.comp f f.injective using 1
    ext i; fin_cases i <;> rfl
  let bas : Module.Basis (Fin 3) (ZMod 2) (Fin 3 → ZMod 2) :=
    basisOfLinearIndependentOfCardEqFinrank hp_li (by simp)
  have hb0 : b₀.rep = bas 0 :=
    (congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hp_li _) 0).symm
  have hb1 : b₁.rep = bas 1 :=
    (congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hp_li _) 1).symm
  have hb2 : b₂.rep = bas 2 :=
    (congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hp_li _) 2).symm
  let U₀ : Submodule (ZMod 2) (Fin 3 → ZMod 2) :=
    Submodule.span (ZMod 2) {b₀.rep + b₁.rep, b₀.rep + b₂.rep}
  have h10_ne : b₀.rep + b₁.rep ≠ b₀.rep + b₂.rep := fun h ↦ by
    have hrep := add_left_cancel h
    exact h12 (by rw [← Projectivization.mk_rep b₁, ← Projectivization.mk_rep b₂]; simp [hrep])
  have h01_ne0 : b₀.rep + b₁.rep ≠ 0 := fun h ↦ by
    have hcoord := congrArg (fun v ↦ bas.repr v 0) h
    rw [hb0, hb1] at hcoord; simp at hcoord
  have h02_ne0 : b₀.rep + b₂.rep ≠ 0 := fun h ↦ by
    have hcoord := congrArg (fun v ↦ bas.repr v 0) h
    rw [hb0, hb2] at hcoord; simp at hcoord
  have hsum_ne0 : b₀.rep + b₁.rep + b₂.rep ≠ 0 := fun h ↦ by
    have hcoord := congrArg (fun v ↦ bas.repr v 0) h
    rw [hb0, hb1, hb2] at hcoord; simp at hcoord
  have hnot_mem_U₀ {v : Fin 3 → ZMod 2}
      (hodd : bas.repr v 0 + bas.repr v 1 + bas.repr v 2 = 1) : v ∉ U₀ := fun hv ↦ by
    rw [Submodule.mem_span_pair] at hv
    obtain ⟨c₁, c₂, rfl⟩ := hv
    rw [hb0, hb1, hb2] at hodd
    simp only [map_add, map_smul, Module.Basis.repr_self, Finsupp.add_apply,
      Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul] at hodd
    revert c₁ c₂ hodd; decide
  have hdimU₀ : Module.finrank (ZMod 2) U₀ = 2 := by
    have hli2 : LinearIndepOn (ZMod 2) id {b₀.rep + b₁.rep, b₀.rep + b₂.rep} := by
      rw [linearIndepOn_insert (mem_singleton_iff.not.mpr h10_ne), image_singleton, id_eq]
      refine ⟨LinearIndepOn.singleton h02_ne0, fun hm ↦ ?_⟩
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
      have hc' : c • (b₀.rep + b₂.rep) = b₀.rep + b₁.rep := hc
      rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) c with rfl | rfl
      · exact h01_ne0 (by simpa using hc'.symm)
      · exact h10_ne (by simpa using hc'.symm)
    rw [finrank_span_set_eq_card hli2, Set.toFinset_insert, Set.toFinset_singleton,
      Finset.card_insert_of_notMem (by simpa using h10_ne), Finset.card_singleton]
  let L₀ : Set (ℙ (ZMod 2) (Fin 3 → ZMod 2)) := flatOfSubmodule U₀
  have hL₀_sub : L₀ ⊆ Set.univ \ {b₀, b₁, b₂} := by
    intro x hx; refine ⟨mem_univ x, ?_⟩
    rintro (rfl | rfl | rfl)
    · exact hnot_mem_U₀ (by rw [hb0]; simp) hx
    · exact hnot_mem_U₀ (by rw [hb1]; simp) hx
    · exact hnot_mem_U₀ (by rw [hb2]; simp) hx
  let qpt : ℙ (ZMod 2) (Fin 3 → ZMod 2) := Projectivization.mk (ZMod 2) _ hsum_ne0
  have hq_rep : qpt.rep = b₀.rep + b₁.rep + b₂.rep := zmod_two_rep_eq_of_mk hsum_ne0
  have hq_mem : qpt ∈ (Set.univ \ {b₀, b₁, b₂}) \ L₀ := by
    refine ⟨⟨mem_univ _, ?_⟩, ?_⟩
    · rintro (h | h | h)
      · have hc := congrArg (fun p ↦ bas.repr p.rep 1) h
        rw [hq_rep, hb0, hb1, hb2] at hc; simp at hc
      · have hc := congrArg (fun p ↦ bas.repr p.rep 0) h
        rw [hq_rep, hb0, hb1, hb2] at hc; simp at hc
      · have hc := congrArg (fun p ↦ bas.repr p.rep 0) (mem_singleton_iff.mp h)
        rw [hq_rep, hb0, hb1, hb2] at hc; simp at hc
    · change qpt.rep ∉ U₀; rw [hq_rep]
      exact hnot_mem_U₀ (by rw [hb0, hb1, hb2]; simp +decide)
  have hrkL₀ : (projGeom (ZMod 2) 3).rk L₀ = 2 := (rk_flatOfSubmodule U₀).trans hdimU₀
  have hrkCompl : (projGeom (ZMod 2) 3).rk (Set.univ \ {b₀, b₁, b₂}) = 3 := by
    have hnotcl : qpt ∉ (projGeom (ZMod 2) 3).closure L₀ := by
      rw [(isFlat_flatOfSubmodule U₀).closure]; exact hq_mem.2
    have hne : (projGeom (ZMod 2) 3).rk (insert qpt L₀) ≠ (projGeom (ZMod 2) 3).rk L₀ :=
      fun heq ↦ hnotcl (((projGeom (ZMod 2) 3).mem_closure_iff_rk_insert_eq
        ((projGeom (ZMod 2) 3).isRkFinite_set L₀) (mem_univ qpt)).mpr heq)
    have hle1 := (projGeom (ZMod 2) 3).rk_mono (subset_insert qpt L₀)
    have hle2 := (projGeom (ZMod 2) 3).rk_mono (insert_subset hq_mem.1 hL₀_sub)
    have hle3 : (projGeom (ZMod 2) 3).rk (Set.univ \ {b₀, b₁, b₂}) ≤ 3 := by
      simpa [projGeom_rank] using (projGeom (ZMod 2) 3).rk_le_rank _
    omega
  refine ⟨hIsoB, hrkCompl, ?_⟩
  let A := Set.univ \ ({b₀, b₁, b₂} : Set (ℙ (ZMod 2) (Fin 3 → ZMod 2)))
  let M := (projGeom (ZMod 2) 3) ↾ A
  have : M.Simple := simple_restrict_projGeom A
  have : M.Finite := ⟨projGeom_set_finite A⟩
  have hMrank : M.rank = 3 := by
    rw [← rk_ground, restrict_ground_eq, restrict_rk_eq (projGeom (ZMod 2) 3) Subset.rfl, hrkCompl]
  have hAc : A.ncard = 4 := by
    have h := ncard_union_eq (s := {b₀, b₁, b₂}) (t := A) disjoint_sdiff_right
      hBfin (projGeom_set_finite A)
    rw [union_sdiff_cancel (subset_univ _), fano_ground_ncard, hBc] at h; omega
  have hL₀_c : L₀.ncard = 3 := by
    rw [ncard_flatOfSubmodule, hdimU₀, show Fintype.card (ZMod 2) = 2 by decide, qBinom_two_one]
  refine isIso_unif_two_three_sum_unif_one_one_of_unique_three_dep hMrank
    (by rwa [restrict_ground_eq]) ⟨L₀, by rwa [restrict_ground_eq], hL₀_c, fun T hTE hTc ↦ ?_⟩
  have hTA : T ⊆ A := by rwa [restrict_ground_eq] at hTE
  have hTfin := projGeom_set_finite T
  rw [dep_iff, and_iff_left hTE, restrict_indep_iff, and_iff_left hTA, not_iff_comm]
  refine ⟨fun hneL₀ ↦ ?_, fun hind hEq ↦ by subst hEq; have := hind.rk_eq_ncard; omega⟩
  by_contra hni
  have hrkT_lt : (projGeom (ZMod 2) 3).rk T < 3 := by
    by_contra hge
    have hrk3 : (projGeom (ZMod 2) 3).rk T = 3 :=
      le_antisymm (((projGeom (ZMod 2) 3).rk_le_ncard hTfin).trans hTc.le) (by omega)
    apply hni; rw [← nullity_eq_zero_iff_indep (subset_univ T) hTfin]
    have h := (projGeom (ZMod 2) 3).rk_add_nullity (by simpa using hTfin)
    rw [projGeom_ground, inter_univ] at h; omega
  obtain ⟨t₀, t₁, t₂, ht01, _, _, hTeq⟩ := ncard_eq_three.mp hTc
  have hind2 : (projGeom (ZMod 2) 3).Indep {t₀, t₁} :=
    (projGeom (ZMod 2) 3).indep_of_encard_le_two (subset_univ _) (encard_pair ht01).le
  have hrkT_ge : 2 ≤ (projGeom (ZMod 2) 3).rk T := by
    have := (projGeom (ZMod 2) 3).rk_mono (show {t₀, t₁} ⊆ T by
      rw [hTeq]; rintro x (rfl | rfl) <;> simp)
    rwa [hind2.rk_eq_ncard, ncard_pair ht01] at this
  have hrkT2 : (projGeom (ZMod 2) 3).rk T = 2 := by omega
  let H := (projGeom (ZMod 2) 3).closure T
  have hH_flat : (projGeom (ZMod 2) 3).IsFlat H := (projGeom (ZMod 2) 3).isFlat_closure T
  have hHc : H.ncard = 3 := projGeom_line_ncard hH_flat
    (((projGeom (ZMod 2) 3).rk_closure_eq T).trans hrkT2)
  have hTH : T = H := eq_of_subset_of_ncard_le
    ((projGeom (ZMod 2) 3).subset_closure T (subset_univ T)) (by omega) (projGeom_set_finite H)
  obtain ⟨U, hHU, hUdim⟩ := exists_submodule_of_isFlat hH_flat
  rw [((projGeom (ZMod 2) 3).rk_closure_eq T).trans hrkT2] at hUdim
  have hnotU (b : ℙ (ZMod 2) (Fin 3 → ZMod 2)) (hb : b ∈ ({b₀, b₁, b₂} : Set _)) :
      b.rep ∉ U := fun hm ↦ (hTA (hTH.symm ▸ hHU.symm ▸ hm)).2 hb
  have hU_co : IsCoatom U := ⟨fun htop ↦ by
      rw [htop, finrank_top, Module.finrank_fin_fun] at hUdim; omega,
    fun U' hUU' ↦ Submodule.eq_top_of_finrank_eq <| by
      have h1 := Submodule.finrank_lt_finrank_of_lt hUU'
      have h2 := Submodule.finrank_le U'; rw [Module.finrank_fin_fun] at h2 ⊢; omega⟩
  have hadd_in {x y : Fin 3 → ZMod 2} (hx : x ∉ U) (hy : y ∉ U) : x + y ∈ U := by
    have hsup : U ⊔ Submodule.span (ZMod 2) {x} = ⊤ := hU_co.2 _ (lt_of_le_of_ne le_sup_left
      fun hEq ↦ hx (hEq ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)))
    obtain ⟨u, hu, z, hz, huz⟩ := Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top : y ∈ _)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
    rcases (show ∀ k : ZMod 2, k = 0 ∨ k = 1 by decide) c with rfl | rfl
    · rw [zero_smul, add_zero] at huz; exact (hy (huz ▸ hu)).elim
    · rw [one_smul] at huz
      have hxy : x + y = u := by
        rw [← huz]; ext i
        have : ∀ a b : ZMod 2, a + (b + a) = b := by decide
        exact this (x i) (u i)
      exact hxy ▸ hu
  have hU₀_le : U₀ ≤ U := Submodule.span_le.mpr <| by
    rintro _ (rfl | rfl)
    · exact hadd_in (hnotU b₀ (by simp)) (hnotU b₁ (by simp))
    · exact hadd_in (hnotU b₀ (by simp)) (hnotU b₂ (by simp))
  have hUeq : U₀ = U := Submodule.eq_of_le_of_finrank_eq hU₀_le (hdimU₀.trans hUdim.symm)
  exact hneL₀ (by rw [hTH, hHU, ← hUeq])

private lemma anticlaw_rank_and_card :
    ((unif 2 3).sum (unif 1 1)).rank = 3 ∧ ((unif 2 3).sum (unif 1 1)).E.ncard = 4 ∧
      ∃ D ⊆ ((unif 2 3).sum (unif 1 1)).E,
        D.ncard = 3 ∧ ((unif 2 3).sum (unif 1 1)).Dep D := by
  let P := (unif 2 3).sum (unif 1 1)
  have hPE : P.E = Set.univ := by ext x; cases x <;> simp [P, sum_ground]
  have hPc : P.E.ncard = 4 := by rw [hPE, ncard_univ, Nat.card_eq_fintype_card]; decide
  let B₀ : Set (Fin 3 ⊕ Fin 1) := {Sum.inl 0, Sum.inl 1, Sum.inr 0}
  have hB₀_base : P.IsBase B₀ := by
    rw [sum_isBase_iff]
    refine ⟨?_, ?_⟩
    · rw [unif_isBase_iff (by omega), show Sum.inl ⁻¹' B₀ = ({0, 1} : Set (Fin 3)) by
        ext i; fin_cases i <;> simp [B₀]]
      exact (Set.toFinite _).cast_ncard_eq.symm.trans (by simp)
    · rw [unif_isBase_iff (by omega), show Sum.inr ⁻¹' B₀ = ({0} : Set (Fin 1)) by
        ext i; fin_cases i; simp [B₀]]
      exact (Set.toFinite _).cast_ncard_eq.symm.trans (by simp)
  have hPrank : P.rank = 3 := by
    rw [← hB₀_base.ncard_eq_rank]
    have hEq : B₀ = (({Sum.inl 0, Sum.inl 1, Sum.inr 0} : Finset (Fin 3 ⊕ Fin 1)) : Set _) := by
      simp [B₀]
    rw [hEq, ncard_coe_finset]; decide
  let D : Set (Fin 3 ⊕ Fin 1) := Sum.inl '' Set.univ
  have hDc : D.ncard = 3 := by
    rw [ncard_image_of_injective _ Sum.inl_injective, ncard_univ,
      Nat.card_eq_fintype_card]; decide
  have hDdep : P.Dep D := by
    rw [dep_iff, and_iff_left (hPE ▸ subset_univ D), sum_indep_iff, unif_indep_iff]
    rintro ⟨hle, _⟩
    have h3 : (Sum.inl ⁻¹' D).encard = ((3 : ℕ) : ℕ∞) := by
      rw [preimage_image_eq _ Sum.inl_injective, ← (Set.toFinite _).cast_ncard_eq]
      congr 1
      rw [ncard_univ, Nat.card_eq_fintype_card]; decide
    have hle' : ((3 : ℕ) : ℕ∞) ≤ ((2 : ℕ) : ℕ∞) := h3 ▸ hle
    exact absurd (Nat.cast_le.mp hle') (by omega)
  exact ⟨hPrank, hPc, D, hPE ▸ subset_univ D, hDc, hDdep⟩

private lemma fano_anticlaw_compl_isIso_claw
    {A : Set (ℙ (ZMod 2) (Fin 3 → ZMod 2))}
    (hIso : ((projGeom (ZMod 2) 3) ↾ A).IsIso ((unif 2 3).sum (unif 1 1))) :
    (projGeom (ZMod 2) 3).rk A = 3 ∧
      (projGeom (ZMod 2) 3).rk (Set.univ \ A) = 3 ∧
      ((projGeom (ZMod 2) 3) ↾ (Set.univ \ A)).IsIso (unif 3 3) := by
  obtain ⟨hPrk, hPc, D, hDE, hDc, hDdep⟩ := anticlaw_rank_and_card
  obtain ⟨e⟩ := hIso
  have hAc : A.ncard = 4 := by
    have h1 : ((projGeom (ZMod 2) 3) ↾ A).E.ncard = ((unif 2 3).sum (unif 1 1)).E.ncard := by
      rw [← e.image_ground]; exact (e.ncard_image Subset.rfl).symm
    rwa [restrict_ground_eq, hPc] at h1
  have hrkA : (projGeom (ZMod 2) 3).rk A = 3 := by
    have h1 : ((projGeom (ZMod 2) 3) ↾ A).rank = 3 := e.rank_eq.trans hPrk
    rwa [← rk_ground, restrict_ground_eq, restrict_rk_eq (projGeom (ZMod 2) 3) Subset.rfl] at h1
  let B := Set.univ \ A
  have hBc : B.ncard = 3 := by
    have h := ncard_union_eq (s := A) (t := B) disjoint_sdiff_right
      (projGeom_set_finite A) (projGeom_set_finite B)
    rw [union_sdiff_cancel (subset_univ A), fano_ground_ncard, hAc] at h; omega
  have hrkB : (projGeom (ZMod 2) 3).rk B = 3 := by
    obtain ⟨b₀, b₁, b₂, h01, _, _, hBeq⟩ := ncard_eq_three.mp hBc
    have hind2 : (projGeom (ZMod 2) 3).Indep {b₀, b₁} :=
      (projGeom (ZMod 2) 3).indep_of_encard_le_two (subset_univ _) (encard_pair h01).le
    have hge2 : 2 ≤ (projGeom (ZMod 2) 3).rk B := by
      have := (projGeom (ZMod 2) 3).rk_mono (show {b₀, b₁} ⊆ B by
        rw [hBeq]; rintro x (rfl | rfl) <;> simp)
      rwa [hind2.rk_eq_ncard, ncard_pair h01] at this
    have hle3 : (projGeom (ZMod 2) 3).rk B ≤ 3 :=
      ((projGeom (ZMod 2) 3).rk_le_ncard (projGeom_set_finite B)).trans hBc.le
    by_contra hne3
    have hrk2 : (projGeom (ZMod 2) 3).rk B = 2 := by omega
    have hH : (projGeom (ZMod 2) 3).IsHyperplane ((projGeom (ZMod 2) 3).closure B) := by
      rw [isHyperplane_iff_rk_add_one_eq_rank]
      exact ⟨(projGeom (ZMod 2) 3).isFlat_closure B, by
        rw [(projGeom (ZMod 2) 3).rk_closure_eq, hrk2, projGeom_rank]⟩
    have hHc : ((projGeom (ZMod 2) 3).closure B).ncard = 3 :=
      projGeom_line_ncard hH.isFlat (((projGeom (ZMod 2) 3).rk_closure_eq B).trans hrk2)
    have hBflat : B = (projGeom (ZMod 2) 3).closure B :=
      eq_of_subset_of_ncard_le ((projGeom (ZMod 2) 3).subset_closure B (subset_univ B))
        (by omega) (projGeom_set_finite _)
    rw [← hBflat] at hH
    let T := e.symm.image D
    have hTA : T ⊆ A := by simpa [restrict_ground_eq] using e.symm.image_subset_ground D
    have hTc : T.ncard = 3 := (e.symm.ncard_image hDE).trans hDc
    have hTdepA : ((projGeom (ZMod 2) 3) ↾ A).Dep T :=
      (e.symm.dep_image_iff hDE).mpr hDdep
    have hTnotIndep : ¬ (projGeom (ZMod 2) 3).Indep T := fun hind ↦
      hTdepA.not_indep (restrict_indep_iff.mpr ⟨hind, hTA⟩)
    have hrkT_lt : (projGeom (ZMod 2) 3).rk T < 3 := by
      by_contra hge
      have hTfin := projGeom_set_finite T
      have hrk3 : (projGeom (ZMod 2) 3).rk T = 3 :=
        le_antisymm (((projGeom (ZMod 2) 3).rk_le_ncard hTfin).trans hTc.le) (by omega)
      apply hTnotIndep; rw [← nullity_eq_zero_iff_indep (subset_univ T) hTfin]
      have h := (projGeom (ZMod 2) 3).rk_add_nullity (by simpa using hTfin)
      rw [projGeom_ground, inter_univ] at h; omega
    obtain ⟨t₀, t₁, t₂, ht01, _, _, hTeq⟩ := ncard_eq_three.mp hTc
    have hindT2 : (projGeom (ZMod 2) 3).Indep {t₀, t₁} :=
      (projGeom (ZMod 2) 3).indep_of_encard_le_two (subset_univ _) (encard_pair ht01).le
    have hrkT_ge : 2 ≤ (projGeom (ZMod 2) 3).rk T := by
      have := (projGeom (ZMod 2) 3).rk_mono (show {t₀, t₁} ⊆ T by
        rw [hTeq]; rintro x (rfl | rfl) <;> simp)
      rwa [hindT2.rk_eq_ncard, ncard_pair ht01] at this
    have hrkT2 : (projGeom (ZMod 2) 3).rk T = 2 := by omega
    have hHT : (projGeom (ZMod 2) 3).IsHyperplane ((projGeom (ZMod 2) 3).closure T) := by
      rw [isHyperplane_iff_rk_add_one_eq_rank]
      exact ⟨(projGeom (ZMod 2) 3).isFlat_closure T, by
        rw [(projGeom (ZMod 2) 3).rk_closure_eq, hrkT2, projGeom_rank]⟩
    have hHTc : ((projGeom (ZMod 2) 3).closure T).ncard = 3 :=
      projGeom_line_ncard hHT.isFlat (((projGeom (ZMod 2) 3).rk_closure_eq T).trans hrkT2)
    have hTflat : T = (projGeom (ZMod 2) 3).closure T :=
      eq_of_subset_of_ncard_le ((projGeom (ZMod 2) 3).subset_closure T (subset_univ T))
        (by omega) (projGeom_set_finite _)
    rw [← hTflat] at hHT
    have hBT_ne : B ≠ T := fun hEq ↦ by
      have ht₀B : t₀ ∈ B := hEq ▸ hTeq ▸ mem_insert _ _
      have ht₀A : t₀ ∈ A := hTA (hTeq ▸ mem_insert _ _)
      exact ht₀B.2 ht₀A
    obtain ⟨hIntF, hIntRk⟩ := hyperplane_inter_eq_of_ne (r := 3) (by omega) hH hHT hBT_ne
    have hIntC : (B ∩ T).ncard = 1 := by
      rw [projGeom_flat_ncard hIntF, hIntRk, show 3 - 2 = 1 from rfl, qBinom_self]
    obtain ⟨p, hpB, hpT⟩ := nonempty_of_ncard_ne_zero (by omega : (B ∩ T).ncard ≠ 0)
    exact hpB.2 (hTA hpT)
  exact ⟨hrkA, hrkB, (fano_basis_compl_isIso_anticlaw hBc hrkB).1⟩

/-- If `G` is a projective target of `projGeom (ZMod 2) r`, then `(projGeom (ZMod 2) r) ↾ G` does
not have the claw `unif 3 3` as an induced restriction. -/
theorem binaryProjTarget_not_hasInducedRestriction_claw {r : ℕ}
    {G R : Set (ℙ (ZMod 2) (Fin r → ZMod 2))} (hc : TwoColoring (projGeom (ZMod 2) r) G R)
    (hG : IsFlatTarget (projGeom (ZMod 2) r) G) :
    ¬ ((projGeom (ZMod 2) r) ↾ G).HasInducedRestriction (unif 3 3) := by
  intro hIR
  obtain ⟨F, hF, hIso⟩ := (hasInducedRestriction_restrict_iff (subset_univ G)).mp hIR
  let F' := (projGeom (ZMod 2) r).closure (G ∩ F)
  have hF' : (projGeom (ZMod 2) r).IsFlat F' := (projGeom (ZMod 2) r).isFlat_closure _
  have hF'sub : F' ⊆ F :=
    ((projGeom (ZMod 2) r).closure_subset_closure inter_subset_right).trans hF.closure.subset
  have hGF' : G ∩ F' = G ∩ F := Subset.antisymm (inter_subset_inter_right G hF'sub)
    fun x hx ↦ ⟨hx.1, (projGeom (ZMod 2) r).subset_closure _ (subset_univ _) hx⟩
  rw [← hGF'] at hIso
  obtain ⟨eU⟩ := hIso
  have hrkGF' : (projGeom (ZMod 2) r).rk (G ∩ F') = 3 := by
    have h1 : ((projGeom (ZMod 2) r) ↾ (G ∩ F')).rank = 3 :=
      eU.rank_eq.trans (by simp)
    rwa [← rk_ground, restrict_ground_eq, restrict_rk_eq (projGeom (ZMod 2) r) Subset.rfl] at h1
  have hrkF' : (projGeom (ZMod 2) r).rk F' = 3 :=
    ((projGeom (ZMod 2) r).rk_closure_eq (G ∩ F)).trans (hGF' ▸ hrkGF')
  obtain ⟨eF⟩ := hrkF' ▸ projGeom_restrict_flat_isIso hF'
  let G' := eF.image (G ∩ F')
  have hG'c : G'.ncard = 3 := by
    have h1 : (G ∩ F').ncard = 3 := by
      have h := (eU.ncard_image Subset.rfl).symm
      rw [eU.image_ground, restrict_ground_eq, unif_ground, ncard_univ,
        Nat.card_eq_fintype_card, Fintype.card_fin] at h
      exact h
    exact (eF.ncard_image (by rw [restrict_ground_eq]; exact inter_subset_right)).trans h1
  have hrkG' : (projGeom (ZMod 2) 3).rk G' = 3 := by
    have h := eF.rk_image (X := G ∩ F') (by rw [restrict_ground_eq]; exact inter_subset_right)
    rwa [restrict_rk_eq (projGeom (ZMod 2) r) inter_subset_right, hrkGF'] at h
  obtain ⟨_, hrkCompl, _⟩ := fano_basis_compl_isIso_anticlaw hG'c hrkG'
  have hR'eq : eF.image (R ∩ F') = Set.univ \ G' := by
    have hcF := hc.restrict_flat (subset_univ F')
    rw [hcF.compl_left, eF.image_sdiff, eF.image_ground, projGeom_ground]
  have hrkRF' : (projGeom (ZMod 2) r).rk (R ∩ F') = 3 := by
    have h := eF.rk_image (X := R ∩ F') (by rw [restrict_ground_eq]; exact inter_subset_right)
    rw [hR'eq, hrkCompl, restrict_rk_eq (projGeom (ZMod 2) r) inter_subset_right] at h
    exact h.symm
  have hF'ne : F'.Nonempty := nonempty_of_ncard_ne_zero <| by
    rw [projGeom_flat_ncard hF', hrkF', show Fintype.card (ZMod 2) = 2 by decide,
      qBinom_two_three_one]; omega
  exact hc.not_isGreenFlat_and_isRedFlat hG hF'ne
    ⟨isGreenFlat_iff.mpr ⟨hF', hrkGF'.trans hrkF'.symm⟩,
     isRedFlat_iff.mpr ⟨hF', hrkRF'.trans hrkF'.symm⟩⟩

/-- If `G` is a projective target of `projGeom (ZMod 2) r`, then `(projGeom (ZMod 2) r) ↾ G` does
not have the anti-claw `(unif 2 3).sum (unif 1 1)` as an induced restriction. -/
theorem binaryProjTarget_not_hasInducedRestriction_anticlaw {r : ℕ}
    {G R : Set (ℙ (ZMod 2) (Fin r → ZMod 2))} (hc : TwoColoring (projGeom (ZMod 2) r) G R)
    (hG : IsFlatTarget (projGeom (ZMod 2) r) G) :
    ¬ ((projGeom (ZMod 2) r) ↾ G).HasInducedRestriction ((unif 2 3).sum (unif 1 1)) := by
  intro hIR
  obtain ⟨F, hF, hIso⟩ := (hasInducedRestriction_restrict_iff (subset_univ G)).mp hIR
  let F' := (projGeom (ZMod 2) r).closure (G ∩ F)
  have hF' : (projGeom (ZMod 2) r).IsFlat F' := (projGeom (ZMod 2) r).isFlat_closure _
  have hF'sub : F' ⊆ F :=
    ((projGeom (ZMod 2) r).closure_subset_closure inter_subset_right).trans hF.closure.subset
  have hGF' : G ∩ F' = G ∩ F := Subset.antisymm (inter_subset_inter_right G hF'sub)
    fun x hx ↦ ⟨hx.1, (projGeom (ZMod 2) r).subset_closure _ (subset_univ _) hx⟩
  rw [← hGF'] at hIso
  obtain ⟨hPrk, _, _⟩ := anticlaw_rank_and_card
  have hIso' := hIso
  obtain ⟨eP⟩ := hIso
  have hrkGF' : (projGeom (ZMod 2) r).rk (G ∩ F') = 3 := by
    have h1 : ((projGeom (ZMod 2) r) ↾ (G ∩ F')).rank = 3 := eP.rank_eq.trans hPrk
    rwa [← rk_ground, restrict_ground_eq, restrict_rk_eq (projGeom (ZMod 2) r) Subset.rfl] at h1
  have hrkF' : (projGeom (ZMod 2) r).rk F' = 3 :=
    ((projGeom (ZMod 2) r).rk_closure_eq (G ∩ F)).trans (hGF' ▸ hrkGF')
  obtain ⟨eF⟩ := hrkF' ▸ projGeom_restrict_flat_isIso hF'
  let G' := eF.image (G ∩ F')
  have hIsoG' : ((projGeom (ZMod 2) 3) ↾ G').IsIso ((unif 2 3).sum (unif 1 1)) := by
    have hsub : G ∩ F' ⊆ ((projGeom (ZMod 2) r) ↾ F').E := by
      rw [restrict_ground_eq]; exact inter_subset_right
    have hres : ((projGeom (ZMod 2) r) ↾ F') ↾ (G ∩ F') = (projGeom (ZMod 2) r) ↾ (G ∩ F') :=
      restrict_restrict_eq (projGeom (ZMod 2) r) inter_subset_right
    exact IsIso.trans ⟨(eF.restrict hsub).symm⟩ (hres.symm ▸ hIso')
  obtain ⟨_, hrkCompl, _⟩ := fano_anticlaw_compl_isIso_claw hIsoG'
  have hR'eq : eF.image (R ∩ F') = Set.univ \ G' := by
    have hcF := hc.restrict_flat (subset_univ F')
    rw [hcF.compl_left, eF.image_sdiff, eF.image_ground, projGeom_ground]
  have hrkRF' : (projGeom (ZMod 2) r).rk (R ∩ F') = 3 := by
    have h := eF.rk_image (X := R ∩ F') (by rw [restrict_ground_eq]; exact inter_subset_right)
    rw [hR'eq, hrkCompl, restrict_rk_eq (projGeom (ZMod 2) r) inter_subset_right] at h
    exact h.symm
  have hF'ne : F'.Nonempty := nonempty_of_ncard_ne_zero <| by
    rw [projGeom_flat_ncard hF', hrkF', show Fintype.card (ZMod 2) = 2 by decide,
      qBinom_two_three_one]; omega
  exact hc.not_isGreenFlat_and_isRedFlat hG hF'ne
    ⟨isGreenFlat_iff.mpr ⟨hF', hrkGF'.trans hrkF'.symm⟩,
     isRedFlat_iff.mpr ⟨hF', hrkRF'.trans hrkF'.symm⟩⟩

/-- Over a finite field `K`, if `G` is a projective target of `projGeom K r`, then
`(projGeom K r) ↾ G` has no `unif 2 m` (`2 ≤ m`, `m + 1 ≤ Fintype.card K`) as an induced
restriction. -/
theorem qaryProjTarget_not_hasInducedRestriction {K : Type*} [Field K] [Fintype K]
    {r m : ℕ} {G R : Set (ℙ K (Fin r → K))}
    (hc : TwoColoring (projGeom K r) G R) (hG : IsFlatTarget (projGeom K r) G)
    (hm2 : 2 ≤ m) (hmq : m + 1 ≤ Fintype.card K) :
    ¬ ((projGeom K r) ↾ G).HasInducedRestriction (unif 2 m) := by
  intro hIR
  obtain ⟨F, hF, hIso⟩ := (hasInducedRestriction_restrict_iff (subset_univ G)).mp hIR
  let F' := (projGeom K r).closure (G ∩ F)
  have hF' : (projGeom K r).IsFlat F' := (projGeom K r).isFlat_closure _
  have hF'sub : F' ⊆ F :=
    ((projGeom K r).closure_subset_closure inter_subset_right).trans hF.closure.subset
  have hGF' : G ∩ F' = G ∩ F := Subset.antisymm (inter_subset_inter_right G hF'sub)
    fun x hx ↦ ⟨hx.1, (projGeom K r).subset_closure _ (subset_univ _) hx⟩
  rw [← hGF'] at hIso
  obtain ⟨eU⟩ := hIso
  have hrkGF' : (projGeom K r).rk (G ∩ F') = 2 := by
    have h1 : ((projGeom K r) ↾ (G ∩ F')).rank = 2 :=
      eU.rank_eq.trans ((unif_rank_eq 2 m).trans (Nat.min_eq_right hm2))
    rwa [← rk_ground, restrict_ground_eq, restrict_rk_eq (projGeom K r) Subset.rfl] at h1
  have hrkF' : (projGeom K r).rk F' = 2 :=
    ((projGeom K r).rk_closure_eq (G ∩ F)).trans (hGF' ▸ hrkGF')
  have hF'c : F'.ncard = Fintype.card K + 1 := projGeom_line_ncard hF' hrkF'
  have hGF'c : (G ∩ F').ncard = m := by
    have h := (eU.ncard_image Subset.rfl).symm
    rwa [eU.image_ground, restrict_ground_eq, unif_ground, ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin] at h
  have hpart : (G ∩ F').ncard + (R ∩ F').ncard = F'.ncard := by
    rw [← ncard_union_eq (hc.disjoint.mono inter_subset_left inter_subset_left)
      (projGeom_set_finite _) (projGeom_set_finite _), ← union_inter_distrib_right,
      hc.union_eq, projGeom_ground, univ_inter]
  have hRF'1 : 1 < (R ∩ F').ncard := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := (one_lt_ncard (projGeom_set_finite _)).mp hRF'1
  have hind2 : (projGeom K r).Indep {a, b} :=
    (projGeom K r).indep_of_encard_le_two (subset_univ _) (encard_pair hab).le
  have hrkRF' : (projGeom K r).rk (R ∩ F') = 2 := le_antisymm
    (hrkF' ▸ (projGeom K r).rk_mono inter_subset_right)
    (by have := (projGeom K r).rk_mono (pair_subset ha hb)
        rwa [hind2.rk_eq_ncard, ncard_pair hab] at this)
  have hF'ne : F'.Nonempty := ⟨a, ha.2⟩
  exact hc.not_isGreenFlat_and_isRedFlat hG hF'ne
    ⟨isGreenFlat_iff.mpr ⟨hF', hrkGF'.trans hrkF'.symm⟩,
     isRedFlat_iff.mpr ⟨hF', hrkRF'.trans hrkF'.symm⟩⟩

/-- Any minimal non-target `G` of `projGeom (ZMod 2) r` avoiding both `unif 3 3` and
`(unif 2 3).sum (unif 1 1)` as induced restrictions satisfies `4 ≤ r`. -/
theorem projMinimalNonTarget_four_le_r_of_binary_claw_anticlaw_free {r : ℕ}
    {G R : Set (ℙ (ZMod 2) (Fin r → ZMod 2))} (hc : TwoColoring (projGeom (ZMod 2) r) G R)
    (hG : IsMinimalNonTarget (projGeom (ZMod 2) r) G)
    (hno_claw : ¬ ((projGeom (ZMod 2) r) ↾ G).HasInducedRestriction (unif 3 3))
    (hno_anticlaw :
      ¬ ((projGeom (ZMod 2) r) ↾ G).HasInducedRestriction ((unif 2 3).sum (unif 1 1))) :
    4 ≤ r := by
  have hr3 := projMinimalNonTarget_three_le_r_of_card_two (by decide) hG
  by_contra hlt
  obtain rfl : r = 3 := by omega
  have hrkG : (projGeom (ZMod 2) 3).rk G = 3 := projMinimalNonTarget_rk_eq hG
  have hrkR : (projGeom (ZMod 2) 3).rk R = 3 := projMinimalNonTarget_rk_compl_eq hc hG
  have hGc_ge : 3 ≤ G.ncard := by
    have := (projGeom (ZMod 2) 3).rk_le_ncard (projGeom_set_finite G); omega
  have hRc_ge : 3 ≤ R.ncard := by
    have := (projGeom (ZMod 2) 3).rk_le_ncard (projGeom_set_finite R); omega
  have hsum : G.ncard + R.ncard = 7 := by
    rw [← ncard_union_eq hc.disjoint (projGeom_set_finite G) (projGeom_set_finite R),
      hc.union_eq, projGeom_ground, fano_ground_ncard]
  rcases (show G.ncard = 3 ∨ R.ncard = 3 by omega) with hG3 | hR3
  · exact hno_claw (fano_basis_compl_isIso_anticlaw hG3 hrkG).1.hasInducedRestriction
  · obtain ⟨_, _, hIso⟩ := fano_basis_compl_isIso_anticlaw hR3 hrkR
    rw [← projGeom_ground (ZMod 2) 3, ← hc.compl_right] at hIso
    exact hno_anticlaw hIso.hasInducedRestriction

end ForwardNecessities

/-! ### 3. Colored Hyperplane Sublemmas and Bipartite Double-Counting -/

section SublemmasAndDoubleCounting

/-- Every family of point sets in `projGeom K r` over a finite division ring `K` is finite. -/
theorem finite_set_projGeom_subsets {K : Type*} [DivisionRing K] [Finite K] {r : ℕ}
    (S : Set (Set (ℙ K (Fin r → K)))) : S.Finite := by
  let _ : Finite (ℙ K (Fin r → K)) :=
    finite_univ_iff.mp ((projGeom_ground K r) ▸ (projGeom K r).ground_finite)
  exact Set.toFinite S

private lemma finite_set_projGeom_pairs {K : Type*} [DivisionRing K] [Finite K] {r : ℕ}
    (S : Set (Set (ℙ K (Fin r → K)) × Set (ℙ K (Fin r → K)))) : S.Finite := by
  let _ : Finite (ℙ K (Fin r → K)) :=
    finite_univ_iff.mp ((projGeom_ground K r) ▸ (projGeom K r).ground_finite)
  exact Set.toFinite S

/-- Removing any proper projective flat `H ⊂ F` from a projective flat `F` of `projGeom K r` leaves
a set whose projective closure is `F`. -/
theorem projGeom_closure_sdiff_eq_of_ssubset {K : Type*} [DivisionRing K] {r : ℕ}
    {H F : Set (ℙ K (Fin r → K))} (hH : (projGeom K r).IsFlat H)
    (hF : (projGeom K r).IsFlat F) (hss : H ⊂ F) : (projGeom K r).closure (F \ H) = F := by
  obtain ⟨U, rfl, _⟩ := exists_submodule_of_isFlat hF
  obtain ⟨W, rfl, _⟩ := exists_submodule_of_isFlat hH
  obtain ⟨p₀, hp₀U, hp₀W⟩ := exists_of_ssubset hss
  have hp₀U' : p₀.rep ∈ U := hp₀U
  have hp₀W' : p₀.rep ∉ W := hp₀W
  let S : Set (ℙ K (Fin r → K)) := flatOfSubmodule U \ flatOfSubmodule W
  have hspan : Submodule.span K (Projectivization.rep '' S) = U := by
    refine le_antisymm (Submodule.span_le.mpr fun _ ⟨_, hx, h⟩ ↦ h ▸ hx.1) fun u hu ↦ ?_
    have hmem_of (v : Fin r → K) (hvU : v ∈ U) (hvW : v ∉ W) :
        v ∈ Submodule.span K (Projectivization.rep '' S) := by
      have hv0 : v ≠ 0 := fun h0 ↦ hvW (h0 ▸ W.zero_mem)
      obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K v hv0
      have hmk : Projectivization.mk K v hv0 ∈ S :=
        ⟨mk_mem_flatOfSubmodule_iff hv0 |>.mpr hvU,
         fun hm ↦ hvW ((mk_mem_flatOfSubmodule_iff hv0).mp hm)⟩
      rw [show v = (c⁻¹ : Kˣ) • (Projectivization.mk K v hv0).rep by rw [← hc, inv_smul_smul]]
      exact Submodule.smul_mem _ (c⁻¹ : Kˣ).1 (Submodule.subset_span ⟨_, hmk, rfl⟩)
    by_cases huW : u ∈ W
    · simpa using Submodule.sub_mem _ (hmem_of (u + p₀.rep) (U.add_mem hu hp₀U')
        fun hm ↦ hp₀W' (by simpa using W.sub_mem hm huW)) (hmem_of p₀.rep hp₀U' hp₀W')
    · exact hmem_of u hu huW
  change (projGeom K r).closure S = _
  rw [projGeom_def, projGeomMatroid_closure_eq, hspan]
  rfl

/-- Strict inclusion `H ⊂ F` above a projective flat `H` implies strict rank inequality in
`projGeom K r`. -/
theorem projGeom_rk_lt_of_isFlat_ssubset {K : Type*} [DivisionRing K] {r : ℕ}
    {H F : Set (ℙ K (Fin r → K))} (hH : (projGeom K r).IsFlat H) (hss : H ⊂ F) :
    (projGeom K r).rk H < (projGeom K r).rk F := by
  obtain ⟨e, heF, heH⟩ := exists_of_ssubset hss
  have hnotcl : e ∉ (projGeom K r).closure H := by rwa [hH.closure]
  have hne : (projGeom K r).rk (insert e H) ≠ (projGeom K r).rk H := fun heq ↦
    hnotcl (((projGeom K r).mem_closure_iff_rk_insert_eq
      ((projGeom K r).isRkFinite_set H) (mem_univ e)).mpr heq)
  exact lt_of_lt_of_le (lt_of_le_of_ne ((projGeom K r).rk_mono (subset_insert e H)) hne.symm)
    ((projGeom K r).rk_mono (insert_subset heF hss.subset))

/-- Every nonempty proper projective flat `F` in a minimal non-target `2`-coloring `(G, R)` of
`projGeom K r` is exclusively either green (with a proper flat `E₀ ⊂ F` containing `R ∩ F` whose
complement in `F` is green) or red. -/
theorem projMinimalNonTarget_proper_flat_dichotomy {K : Type*} [DivisionRing K] {r : ℕ}
    {G R F : Set (ℙ K (Fin r → K))} (hc : TwoColoring (projGeom K r) G R)
    (hG : IsMinimalNonTarget (projGeom K r) G) (hF : (projGeom K r).IsFlat F)
    (hFss : F ⊂ (projGeom K r).E) (hFne : F.Nonempty) :
    (IsGreenFlat (projGeom K r) G F ∧ ¬ IsRedFlat (projGeom K r) R F ∧
        ∃ E₀, (projGeom K r).IsFlat E₀ ∧ E₀ ⊂ F ∧ F \ E₀ ⊆ G ∧ R ∩ F ⊆ E₀) ∨
      (IsRedFlat (projGeom K r) R F ∧ ¬ IsGreenFlat (projGeom K r) G F) := by
  obtain ⟨k, E, hE, hGF⟩ := (hG.inter_flat hF hFss).exists_canonical
  have hEnes := hE.isNestedFlatSeq
  have hFne' : ((projGeom K r) ↾ F).E.Nonempty := by rwa [restrict_ground_eq]
  have hk1 : 1 ≤ k := hEnes.pos_of_nonempty hFne'
  have hss : E (k - 1) ⊂ F := by simpa [restrict_ground_eq] using hE.pred_ssubset_ground hFne'
  have hEm_flat : (projGeom K r).IsFlat (E (k - 1)) :=
    hF.of_isFlat_restrict (hEnes.isFlat (by omega))
  have hrk_lt := projGeom_rk_lt_of_isFlat_ssubset hEm_flat hss
  have hrk_sdiff : (projGeom K r).rk (F \ E (k - 1)) = (projGeom K r).rk F := by
    rw [← (projGeom K r).rk_closure_eq (F \ E (k - 1)),
      projGeom_closure_sdiff_eq_of_ssubset hEm_flat hF hss]
  have hEk : E k = F := by simpa [restrict_ground_eq] using hEnes.last_eq
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hss hEm_flat hrk_lt hrk_sdiff
  by_cases hm : Even m
  · left
    have hsdiff_sub : F \ E m ⊆ G ∩ F := by
      rw [hGF, ← hEk]; exact sdiff_subset_nestedUnion_of_even (Nat.lt_succ_self m) hm
    have hRF_sub : R ∩ F ⊆ E m := fun _ ⟨hxR, hxF⟩ ↦
      by_contra fun hxEm ↦ disjoint_left.mp hc.disjoint (hsdiff_sub ⟨hxF, hxEm⟩).1 hxR
    exact ⟨isGreenFlat_iff.mpr ⟨hF, le_antisymm ((projGeom K r).rk_mono inter_subset_right)
      (hrk_sdiff ▸ (projGeom K r).rk_mono hsdiff_sub)⟩,
      fun hR ↦ (lt_of_le_of_lt ((projGeom K r).rk_mono hRF_sub) hrk_lt).ne hR.rk_inter_eq,
      E m, hEm_flat, hss, hsdiff_sub.trans inter_subset_left, hRF_sub⟩
  · right
    have hGF_sub : G ∩ F ⊆ E m := by
      rw [hGF, nestedUnion_succ, ite_eq_right_iff.mpr fun h ↦ (hm h).elim]
      exact nestedUnion_subset fun _ hi ↦ hEnes.mono hi (Nat.le_succ m)
    have hsdiff_sub : F \ E m ⊆ R ∩ F := fun x ⟨hxF, hxEm⟩ ↦
      (hc.mem_or_mem (mem_univ x)).elim (fun hxG ↦ (hxEm (hGF_sub ⟨hxG, hxF⟩)).elim)
        fun hxR ↦ ⟨hxR, hxF⟩
    exact ⟨isRedFlat_iff.mpr ⟨hF, le_antisymm ((projGeom K r).rk_mono inter_subset_right)
      (hrk_sdiff ▸ (projGeom K r).rk_mono hsdiff_sub)⟩,
      fun hGr ↦ (lt_of_le_of_lt ((projGeom K r).rk_mono hGF_sub) hrk_lt).ne hGr.rk_inter_eq⟩

/-- Any subset of `projGeom K r` of positive matroid rank is nonempty. -/
theorem isFlat_nonempty_of_rk_pos {K : Type*} [DivisionRing K] {r : ℕ}
    {F : Set (ℙ K (Fin r → K))} (hrk : 0 < (projGeom K r).rk F) : F.Nonempty :=
  nonempty_iff_ne_empty.mpr fun h0 ↦ by simp [h0] at hrk

/-- In a minimal non-target `2`-coloring `(G, R)` of `projGeom K r`, if a green projective
hyperplane `H` contains a red rank-`(r - 2)` flat `F`, then every point of `H \ F` is green. -/
theorem green_hyperplane_sdiff_red_corank_two_subset_green {K : Type*} [DivisionRing K]
    {r : ℕ} {G R H F : Set (ℙ K (Fin r → K))} (hc : TwoColoring (projGeom K r) G R)
    (hG : IsMinimalNonTarget (projGeom K r) G) (hH : (projGeom K r).IsHyperplane H)
    (hHG : IsGreenFlat (projGeom K r) G H) (hFR : IsRedFlat (projGeom K r) R F)
    (hrkF : (projGeom K r).rk F = r - 2) (hFH : F ⊆ H) : H \ F ⊆ G := by
  have hr2 : 2 ≤ r := projMinimalNonTarget_two_le_r hG
  have hHr : (projGeom K r).rk H = r - 1 := by
    have := (isHyperplane_iff_rk_add_one_eq_rank.mp hH).2
    rw [projGeom_rank] at this; omega
  have hHne : H.Nonempty := isFlat_nonempty_of_rk_pos (by omega)
  have hnotRed : ¬ IsRedFlat (projGeom K r) R H := by
    rcases projMinimalNonTarget_proper_flat_dichotomy hc hG hH.isFlat hH.ssubset_ground hHne with
      ⟨_, hnr, _⟩ | ⟨_, hng⟩
    · exact hnr
    · exact (hng hHG).elim
  intro x ⟨hxH, hxF⟩
  rcases hc.mem_or_mem (mem_univ x) with hxG | hxR
  · exact hxG
  · exfalso; apply hnotRed
    have hclRF : (projGeom K r).closure (R ∩ F) = F :=
      closure_eq_of_subset_isFlat_rk_eq hFR.isFlat inter_subset_right hFR.rk_inter_eq
    have hx_notcl : x ∉ (projGeom K r).closure (R ∩ F) := by rwa [hclRF]
    have hne : (projGeom K r).rk (insert x (R ∩ F)) ≠ (projGeom K r).rk (R ∩ F) :=
      fun heq ↦ hx_notcl (((projGeom K r).mem_closure_iff_rk_insert_eq
        ((projGeom K r).isRkFinite_set _) (mem_univ x)).mpr heq)
    have hle1 := (projGeom K r).rk_mono (subset_insert x (R ∩ F))
    have hle2 := (projGeom K r).rk_mono
      (insert_subset (show x ∈ R ∩ H from ⟨hxR, hxH⟩) (inter_subset_inter_right R hFH))
    have hle3 := (projGeom K r).rk_mono (inter_subset_right (s := R) (t := H))
    have hrkRF : (projGeom K r).rk (R ∩ F) = r - 2 := hFR.rk_inter_eq.trans hrkF
    exact isRedFlat_iff.mpr ⟨hH.isFlat, by omega⟩

/-- In a minimal non-target `2`-coloring `(G, R)` of `projGeom K r`, every green projective
hyperplane `H` contains at most one red projective flat of rank `r - 2`. -/
theorem projMinimalNonTarget_green_hyperplane_at_most_one_red_corank_two
    {K : Type*} [DivisionRing K] {r : ℕ} {G R H F₁ F₂ : Set (ℙ K (Fin r → K))}
    (hc : TwoColoring (projGeom K r) G R) (hG : IsMinimalNonTarget (projGeom K r) G)
    (hH : (projGeom K r).IsHyperplane H) (hHG : IsGreenFlat (projGeom K r) G H)
    (hF₁ : IsRedFlat (projGeom K r) R F₁) (hrk₁ : (projGeom K r).rk F₁ = r - 2) (h₁H : F₁ ⊆ H)
    (hF₂ : IsRedFlat (projGeom K r) R F₂) (hrk₂ : (projGeom K r).rk F₂ = r - 2) (h₂H : F₂ ⊆ H) :
    F₁ = F₂ := by
  have hsdiff := green_hyperplane_sdiff_red_corank_two_subset_green hc hG hH hHG hF₁ hrk₁ h₁H
  have hRF₂_sub : R ∩ F₂ ⊆ F₁ := fun x ⟨hxR, hxF₂⟩ ↦
    by_contra fun hxF₁ ↦ disjoint_left.mp hc.disjoint (hsdiff ⟨h₂H hxF₂, hxF₁⟩) hxR
  have hcl₂ : (projGeom K r).closure (R ∩ F₂) = F₂ :=
    closure_eq_of_subset_isFlat_rk_eq hF₂.isFlat inter_subset_right hF₂.rk_inter_eq
  have hsub₂₁ : F₂ ⊆ F₁ := hcl₂ ▸
    ((projGeom K r).closure_subset_closure hRF₂_sub).trans hF₁.isFlat.closure.subset
  exact eq_of_isFlat_subset_of_rk_eq hF₂.isFlat hsub₂₁ (hrk₁.trans hrk₂.symm)

/-- In a minimal non-target `2`-coloring `(G, R)` of `projGeom (ZMod 2) r`, at most two projective
hyperplanes containing any red rank-`(r - 2)` flat `F` are green. -/
theorem projMinimalNonTarget_binary_at_most_two_green_hyperplanes {r : ℕ}
    {G R F : Set (ℙ (ZMod 2) (Fin r → ZMod 2))}
    (hc : TwoColoring (projGeom (ZMod 2) r) G R)
    (hG : IsMinimalNonTarget (projGeom (ZMod 2) r) G)
    (hFR : IsRedFlat (projGeom (ZMod 2) r) R F)
    (hrkF : (projGeom (ZMod 2) r).rk F = r - 2) :
    {H | (projGeom (ZMod 2) r).IsHyperplane H ∧
        IsGreenFlat (projGeom (ZMod 2) r) G H ∧ F ⊆ H}.ncard ≤ 2 := by
  have hr3 := projMinimalNonTarget_three_le_r_of_card_two (by decide) hG
  set AllH := {H | (projGeom (ZMod 2) r).IsHyperplane H ∧ F ⊆ H}
  set GrH := {H | (projGeom (ZMod 2) r).IsHyperplane H ∧
    IsGreenFlat (projGeom (ZMod 2) r) G H ∧ F ⊆ H}
  have hsub : GrH ⊆ AllH := fun _ ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩
  have hAll_fin : AllH.Finite := finite_set_projGeom_subsets AllH
  have hAll_c : AllH.ncard = 3 := by
    simpa [AllH, show Fintype.card (ZMod 2) = 2 by decide] using
      projGeom_ncard_hyperplanes_superset (by omega) hFR.isFlat hrkF
  have hle3 : GrH.ncard ≤ 3 := hAll_c ▸ ncard_le_ncard hsub hAll_fin
  by_contra hgt
  have hEq : GrH = AllH := eq_of_subset_of_ncard_le hsub (by omega) hAll_fin
  have hR_sub_F : R ⊆ F := fun x hxR ↦ by_contra fun hxF ↦ by
    let Hx := (projGeom (ZMod 2) r).closure (insert x F)
    have hHx_hyp : (projGeom (ZMod 2) r).IsHyperplane Hx :=
      closure_insert_isHyperplane_of_corank_two (by omega) hFR.isFlat hrkF hxF
    have hF_Hx : F ⊆ Hx := ((projGeom (ZMod 2) r).subset_closure _ (subset_univ _)).trans'
      (subset_insert x F)
    have hHx_gr : Hx ∈ GrH := hEq.symm ▸ ⟨hHx_hyp, hF_Hx⟩
    have hxHx : x ∈ Hx :=
      (projGeom (ZMod 2) r).subset_closure _ (subset_univ _) (mem_insert x F)
    have hxG := green_hyperplane_sdiff_red_corank_two_subset_green hc hG hHx_gr.1 hHx_gr.2.1
      hFR hrkF hF_Hx ⟨hxHx, hxF⟩
    exact disjoint_left.mp hc.disjoint hxG hxR
  have hrkR := projMinimalNonTarget_rk_compl_eq hc hG
  have hle := (projGeom (ZMod 2) r).rk_mono hR_sub_F
  omega

/-- Over a finite field `K`, in any minimal non-target `2`-coloring `(G, R)` of `projGeom K r`
(`3 ≤ r`), every red rank-`(r - 2)` flat `F` is contained in at least two red projective
hyperplanes. -/
theorem projMinimalNonTarget_qary_two_le_red_hyperplanes {K : Type*} [Field K] [Finite K]
    {r : ℕ} (hr : 3 ≤ r) {G R F : Set (ℙ K (Fin r → K))}
    (hc : TwoColoring (projGeom K r) G R) (hG : IsMinimalNonTarget (projGeom K r) G)
    (hFR : IsRedFlat (projGeom K r) R F) (hrkF : (projGeom K r).rk F = r - 2) :
    2 ≤ {H | (projGeom K r).IsHyperplane H ∧ IsRedFlat (projGeom K r) R H ∧ F ⊆ H}.ncard := by
  set RdH := {H | (projGeom K r).IsHyperplane H ∧ IsRedFlat (projGeom K r) R H ∧ F ⊆ H}
  have hrkR : (projGeom K r).rk R = r := projMinimalNonTarget_rk_compl_eq hc hG
  have hmem_RdH {x : ℙ K (Fin r → K)} (hxR : x ∈ R) (hxF : x ∉ F) :
      (projGeom K r).closure (insert x F) ∈ RdH := by
    let Hx := (projGeom K r).closure (insert x F)
    have hHx : (projGeom K r).IsHyperplane Hx :=
      closure_insert_isHyperplane_of_corank_two (by omega) hFR.isFlat hrkF hxF
    have hF_Hx : F ⊆ Hx := (subset_insert x F).trans
      ((projGeom K r).subset_closure _ (subset_univ _))
    have hxHx : x ∈ Hx :=
      (projGeom K r).subset_closure _ (subset_univ _) (mem_insert x F)
    have hHr : (projGeom K r).rk Hx = r - 1 := by
      have := (isHyperplane_iff_rk_add_one_eq_rank.mp hHx).2
      rw [projGeom_rank] at this; omega
    have hHxne : Hx.Nonempty := isFlat_nonempty_of_rk_pos (by omega)
    rcases projMinimalNonTarget_proper_flat_dichotomy hc hG hHx.isFlat hHx.ssubset_ground hHxne
      with ⟨hGr, _, _⟩ | ⟨hRd, _⟩
    · exfalso
      have hxG := green_hyperplane_sdiff_red_corank_two_subset_green hc hG hHx hGr hFR hrkF hF_Hx
        ⟨hxHx, hxF⟩
      exact disjoint_left.mp hc.disjoint hxG hxR
    · exact ⟨hHx, hRd, hF_Hx⟩
  by_contra hlt
  have hnotRF : ¬ R ⊆ F := fun hsub ↦ by
    have := (projGeom K r).rk_mono hsub; omega
  obtain ⟨x₁, hx₁R, hx₁F⟩ := not_subset.mp hnotRF
  let H₁ := (projGeom K r).closure (insert x₁ F)
  have hH₁_mem : H₁ ∈ RdH := hmem_RdH hx₁R hx₁F
  have hRd_fin : RdH.Finite := finite_set_projGeom_subsets RdH
  have hH₁_rk : (projGeom K r).rk H₁ = r - 1 := by
    have := (isHyperplane_iff_rk_add_one_eq_rank.mp hH₁_mem.1).2
    rw [projGeom_rank] at this; omega
  have hnotRH₁ : ¬ R ⊆ H₁ := fun hsub ↦ by
    have := (projGeom K r).rk_mono hsub; omega
  obtain ⟨x₂, hx₂R, hx₂H₁⟩ := not_subset.mp hnotRH₁
  have hx₂F : x₂ ∉ F := fun hm ↦ hx₂H₁ (hH₁_mem.2.2 hm)
  let H₂ := (projGeom K r).closure (insert x₂ F)
  have hH₂_mem : H₂ ∈ RdH := hmem_RdH hx₂R hx₂F
  have hne12 : H₁ ≠ H₂ := fun hEq ↦
    hx₂H₁ (hEq ▸ (projGeom K r).subset_closure _ (subset_univ _) (mem_insert x₂ F))
  have h2le := ncard_le_ncard (pair_subset hH₁_mem hH₂_mem) hRd_fin
  rw [ncard_pair hne12] at h2le; omega

/-- Every projective line `L` (`rk L = 2`) meets every projective hyperplane `H` in `projGeom K r`
nonemptily. -/
theorem line_inter_hyperplane_nonempty {K : Type*} [Field K] {r : ℕ}
    {L H : Set (ℙ K (Fin r → K))} (hL : (projGeom K r).IsFlat L)
    (hrkL : (projGeom K r).rk L = 2) (hH : (projGeom K r).IsHyperplane H) :
    (L ∩ H).Nonempty := by
  obtain ⟨U_L, rfl, hdL⟩ := exists_submodule_of_isFlat hL
  obtain ⟨U_H, rfl, _⟩ := exists_submodule_of_isFlat hH.isFlat
  have hdH := (isHyperplane_flatOfSubmodule_iff (U := U_H)).mp hH
  rw [hrkL] at hdL
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq U_L U_H
  have hle : Module.finrank K ↥(U_L ⊔ U_H) ≤ r := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le (U_L ⊔ U_H)
  have hpos : 0 < (projGeom K r).rk (flatOfSubmodule U_L ∩ flatOfSubmodule U_H) := by
    rw [← flatOfSubmodule_inf, rk_flatOfSubmodule]; omega
  exact isFlat_nonempty_of_rk_pos hpos

/-- In a `2`-coloring `(G, R)` of `projGeom K r` where `(projGeom K r) ↾ G` avoids `unif 2 m` for
`2 ≤ m ≤ Fintype.card K - 1`, no projective line contains at least two green points and at least
two red points. -/
theorem not_two_green_two_red_on_line {K : Type*} [Field K] [Fintype K] {r : ℕ}
    {G R L : Set (ℙ K (Fin r → K))} (hc : TwoColoring (projGeom K r) G R)
    (hno : ∀ m, 2 ≤ m → m + 1 ≤ Fintype.card K →
      ¬ ((projGeom K r) ↾ G).HasInducedRestriction (unif 2 m))
    (hL : (projGeom K r).IsFlat L) (hrkL : (projGeom K r).rk L = 2)
    (hG2 : 2 ≤ (G ∩ L).ncard) (hR2 : 2 ≤ (R ∩ L).ncard) : False := by
  have hLc : L.ncard = Fintype.card K + 1 := projGeom_line_ncard hL hrkL
  have hpart : (G ∩ L).ncard + (R ∩ L).ncard = L.ncard := by
    rw [← ncard_union_eq (hc.disjoint.mono inter_subset_left inter_subset_left)
      (projGeom_set_finite _) (projGeom_set_finite _), ← union_inter_distrib_right,
      hc.union_eq, projGeom_ground, univ_inter]
  let m := (G ∩ L).ncard
  have hm_ub : m + 1 ≤ Fintype.card K := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := (one_lt_ncard (projGeom_set_finite _)).mp (by omega : 1 < m)
  have hind2 : (projGeom K r).Indep {a, b} :=
    (projGeom K r).indep_of_encard_le_two (subset_univ _) (encard_pair hab).le
  have hrkGL : (projGeom K r).rk (G ∩ L) = 2 := le_antisymm
    (hrkL ▸ (projGeom K r).rk_mono inter_subset_right)
    (by have := (projGeom K r).rk_mono (pair_subset ha hb)
        rwa [hind2.rk_eq_ncard, ncard_pair hab] at this)
  have : ((projGeom K r) ↾ (G ∩ L)).Simple := simple_restrict_projGeom (G ∩ L)
  have : RankFinite ((projGeom K r) ↾ (G ∩ L)) :=
    (restrict_isRestriction (projGeom K r) (G ∩ L) (subset_univ _)).rankFinite
  have hrkM : ((projGeom K r) ↾ (G ∩ L)).rank = 2 := by
    rw [← rk_ground, restrict_ground_eq, restrict_rk_eq (projGeom K r) Subset.rfl, hrkGL]
  have hunif : (projGeom K r) ↾ (G ∩ L) = unifOn (G ∩ L) 2 := by
    simpa [restrict_ground_eq] using simple_rank_two_eq_unifOn ((projGeom K r) ↾ (G ∩ L)) hrkM
  have hIR : ((projGeom K r) ↾ G).HasInducedRestriction (unif 2 m) :=
    (hasInducedRestriction_restrict_iff (subset_univ G)).mpr
      ⟨L, hL, hunif ▸ unifOn_isIso_unif (projGeom_set_finite _) 2⟩
  exact hno m hG2 hm_ub hIR

/-- Over a finite field `K`, in any minimal non-target `2`-coloring `(G, R)` of `projGeom K r`
avoiding `unif 2 m` (`2 ≤ m ≤ Fintype.card K - 1`) as an induced restriction, every red
rank-`(r - 2)` flat `F` is contained in at most one green projective hyperplane. -/
theorem projMinimalNonTarget_qary_at_most_one_green_hyperplane {K : Type*} [Field K] [Fintype K]
    {r : ℕ} {G R F : Set (ℙ K (Fin r → K))}
    (hc : TwoColoring (projGeom K r) G R) (hG : IsMinimalNonTarget (projGeom K r) G)
    (hno : ∀ m, 2 ≤ m → m + 1 ≤ Fintype.card K →
      ¬ ((projGeom K r) ↾ G).HasInducedRestriction (unif 2 m))
    (hFR : IsRedFlat (projGeom K r) R F) (hrkF : (projGeom K r).rk F = r - 2) :
    {H | (projGeom K r).IsHyperplane H ∧ IsGreenFlat (projGeom K r) G H ∧ F ⊆ H}.ncard ≤ 1 := by
  have hr3 : 3 ≤ r := projMinimalNonTarget_three_le_r_of_no_unif_two hG hno
  set GrH := {H | (projGeom K r).IsHyperplane H ∧ IsGreenFlat (projGeom K r) G H ∧ F ⊆ H}
  set RdH := {H | (projGeom K r).IsHyperplane H ∧ IsRedFlat (projGeom K r) R H ∧ F ⊆ H}
  by_contra hgt
  obtain ⟨HG₁, hHG₁, HG₂, hHG₂, hG12⟩ :=
    (one_lt_ncard (finite_set_projGeom_subsets GrH)).mp (by omega : 1 < GrH.ncard)
  have hRd2 : 2 ≤ RdH.ncard :=
    projMinimalNonTarget_qary_two_le_red_hyperplanes hr3 hc hG hFR hrkF
  obtain ⟨HR₁, hHR₁, HR₂, hHR₂, hR12⟩ :=
    (one_lt_ncard (finite_set_projGeom_subsets RdH)).mp (by omega : 1 < RdH.ncard)
  have hex_red {HR : Set (ℙ K (Fin r → K))}
      (hHR : (projGeom K r).IsHyperplane HR ∧ IsRedFlat (projGeom K r) R HR ∧ F ⊆ HR) :
      ∃ x ∈ R, x ∈ HR ∧ x ∉ F := by
    have hHR_rk : (projGeom K r).rk HR = r - 1 := by
      have := (isHyperplane_iff_rk_add_one_eq_rank.mp hHR.1).2
      rw [projGeom_rank] at this; omega
    have hnsub : ¬ R ∩ HR ⊆ F := fun hsub ↦ by
      have := (projGeom K r).rk_mono hsub
      rw [hHR.2.1.rk_inter_eq] at this; omega
    obtain ⟨x, ⟨hxR, hxHR⟩, hxF⟩ := not_subset.mp hnsub
    exact ⟨x, hxR, hxHR, hxF⟩
  obtain ⟨x, hxR, hxHR₁, hxF⟩ := hex_red hHR₁
  obtain ⟨y, hyR, hyHR₂, hyF⟩ := hex_red hHR₂
  have hR_inter : HR₁ ∩ HR₂ = F := by
    obtain ⟨hIntF, hIntRk⟩ := hyperplane_inter_eq_of_ne (by omega) hHR₁.1 hHR₂.1 hR12
    exact eq_of_isFlat_subset_of_rk_eq hFR.isFlat (subset_inter hHR₁.2.2 hHR₂.2.2)
      (hIntRk.trans hrkF.symm)
  have hG_inter : HG₁ ∩ HG₂ = F := by
    obtain ⟨hIntF, hIntRk⟩ := hyperplane_inter_eq_of_ne (by omega) hHG₁.1 hHG₂.1 hG12
    exact eq_of_isFlat_subset_of_rk_eq hFR.isFlat (subset_inter hHG₁.2.2 hHG₂.2.2)
      (hIntRk.trans hrkF.symm)
  have hxy : x ≠ y := fun hEq ↦ hxF (hR_inter ▸ ⟨hxHR₁, hEq ▸ hyHR₂⟩)
  let L := (projGeom K r).closure {x, y}
  have hL_flat : (projGeom K r).IsFlat L := (projGeom K r).isFlat_closure _
  have hind_xy : (projGeom K r).Indep {x, y} :=
    (projGeom K r).indep_of_encard_le_two (subset_univ _) (encard_pair hxy).le
  have hrkL : (projGeom K r).rk L = 2 :=
    ((projGeom K r).rk_closure_eq {x, y}).trans (hind_xy.rk_eq_ncard.trans (ncard_pair hxy))
  have hxL : x ∈ L := (projGeom K r).subset_closure _ (subset_univ _) (mem_insert x {y})
  have hyL : y ∈ L :=
    (projGeom K r).subset_closure _ (subset_univ _) (mem_insert_of_mem x (mem_singleton y))
  have hLF_disj : ∀ p ∈ L, p ∉ F := fun p hpL hpF ↦ by
    have hpx : p ≠ x := fun hEq ↦ hxF (hEq ▸ hpF)
    have hind_px : (projGeom K r).Indep {p, x} :=
      (projGeom K r).indep_of_encard_le_two (subset_univ _) (encard_pair hpx).le
    have hcl_px : (projGeom K r).closure {p, x} = L :=
      closure_eq_of_subset_isFlat_rk_eq hL_flat (pair_subset hpL hxL)
        (hind_px.rk_eq_ncard.trans ((ncard_pair hpx).trans hrkL.symm))
    have hL_sub : L ⊆ HR₁ := hcl_px ▸
      ((projGeom K r).closure_subset_closure (pair_subset (hHR₁.2.2 hpF) hxHR₁)).trans
        hHR₁.1.isFlat.closure.subset
    exact hyF (hR_inter ▸ ⟨hL_sub hyL, hyHR₂⟩)
  obtain ⟨g₁, hg₁L, hg₁H⟩ := line_inter_hyperplane_nonempty hL_flat hrkL hHG₁.1
  obtain ⟨g₂, hg₂L, hg₂H⟩ := line_inter_hyperplane_nonempty hL_flat hrkL hHG₂.1
  have hg₁F : g₁ ∉ F := hLF_disj g₁ hg₁L
  have hg₂F : g₂ ∉ F := hLF_disj g₂ hg₂L
  have hg₁G : g₁ ∈ G := green_hyperplane_sdiff_red_corank_two_subset_green hc hG hHG₁.1 hHG₁.2.1
    hFR hrkF hHG₁.2.2 ⟨hg₁H, hg₁F⟩
  have hg₂G : g₂ ∈ G := green_hyperplane_sdiff_red_corank_two_subset_green hc hG hHG₂.1 hHG₂.2.1
    hFR hrkF hHG₂.2.2 ⟨hg₂H, hg₂F⟩
  have hg12 : g₁ ≠ g₂ := fun hEq ↦ hg₁F (hG_inter ▸ ⟨hg₁H, hEq ▸ hg₂H⟩)
  have hG2 : 2 ≤ (G ∩ L).ncard := by
    have hsub : {g₁, g₂} ⊆ G ∩ L := pair_subset ⟨hg₁G, hg₁L⟩ ⟨hg₂G, hg₂L⟩
    have := ncard_le_ncard hsub (projGeom_set_finite _)
    rwa [ncard_pair hg12] at this
  have hR2 : 2 ≤ (R ∩ L).ncard := by
    have hsub : {x, y} ⊆ R ∩ L := pair_subset ⟨hxR, hxL⟩ ⟨hyR, hyL⟩
    have := ncard_le_ncard hsub (projGeom_set_finite _)
    rwa [ncard_pair hxy] at this
  exact not_two_green_two_red_on_line hc hno hL_flat hrkL hG2 hR2

/-- Bipartite incidence double-counting inequalities between the sets `G₁` and `R₁` of green and
red projective hyperplanes in a minimal non-target `2`-coloring `(G, R)` of `projGeom K r`
(`3 ≤ r`): `|G₁| * |R₁| ≤ |K| * (|G₁| + |R₁|)` and `min |G₁| |R₁| ≤ 2 * |K|`. -/
theorem projMinimalNonTarget_green_red_hyperplane_ineq {K : Type*} [Field K] [Fintype K]
    {r : ℕ} (hr : 3 ≤ r) {G R : Set (ℙ K (Fin r → K))}
    (hc : TwoColoring (projGeom K r) G R) (hG : IsMinimalNonTarget (projGeom K r) G) :
    let G₁ := {H | (projGeom K r).IsHyperplane H ∧ IsGreenFlat (projGeom K r) G H}
    let R₁ := {H | (projGeom K r).IsHyperplane H ∧ IsRedFlat (projGeom K r) R H}
    G₁.ncard * R₁.ncard ≤ Fintype.card K * (G₁.ncard + R₁.ncard) ∧
      min G₁.ncard R₁.ncard ≤ 2 * Fintype.card K := by
  classical
  dsimp only
  set G₁ := {H | (projGeom K r).IsHyperplane H ∧ IsGreenFlat (projGeom K r) G H}
  set R₁ := {H | (projGeom K r).IsHyperplane H ∧ IsRedFlat (projGeom K r) R H}
  let G₂ := {F | (projGeom K r).IsFlat F ∧ (projGeom K r).rk F = r - 2 ∧
    IsGreenFlat (projGeom K r) G F}
  let R₂ := {F | (projGeom K r).IsFlat F ∧ (projGeom K r).rk F = r - 2 ∧
    IsRedFlat (projGeom K r) R F}
  have hR_min : IsMinimalNonTarget (projGeom K r) R := hc.isMinimalNonTarget_iff.mp hG
  have hdisj1 : Disjoint G₁ R₁ := disjoint_left.mpr fun H hHG hHR ↦ by
    have hHr : (projGeom K r).rk H = r - 1 := by
      have := (isHyperplane_iff_rk_add_one_eq_rank.mp hHG.1).2
      rw [projGeom_rank] at this; omega
    rcases projMinimalNonTarget_proper_flat_dichotomy hc hG hHG.1.isFlat hHG.1.ssubset_ground
      (isFlat_nonempty_of_rk_pos (by omega)) with ⟨_, hnr, _⟩ | ⟨_, hng⟩
    · exact hnr hHR.2
    · exact hng hHG.2
  let E₁ : Set (Set (ℙ K (Fin r → K)) × Set (ℙ K (Fin r → K))) :=
    {p | p.1 ∈ R₂ ∧ p.2 ∈ G₁ ∧ p.1 ⊆ p.2}
  let E₂ : Set (Set (ℙ K (Fin r → K)) × Set (ℙ K (Fin r → K))) :=
    {p | p.1 ∈ G₂ ∧ p.2 ∈ R₁ ∧ p.1 ⊆ p.2}
  have hE₁_inj : InjOn Prod.snd E₁ := fun ⟨F₁, H₁⟩ h₁ ⟨F₂, H₂⟩ h₂ hEq ↦ by
    dsimp only at hEq; subst hEq
    exact Prod.ext (projMinimalNonTarget_green_hyperplane_at_most_one_red_corank_two
      hc hG h₁.2.1.1 h₁.2.1.2 h₁.1.2.2 h₁.1.2.1 h₁.2.2 h₂.1.2.2 h₂.1.2.1 h₂.2.2) rfl
  have hE₂_inj : InjOn Prod.snd E₂ := fun ⟨F₁, H₁⟩ h₁ ⟨F₂, H₂⟩ h₂ hEq ↦ by
    dsimp only at hEq; subst hEq
    exact Prod.ext (projMinimalNonTarget_green_hyperplane_at_most_one_red_corank_two
      hc.symm hR_min h₁.2.1.1 (isRedFlat_iff_isGreenFlat.mp h₁.2.1.2)
      (isRedFlat_iff_isGreenFlat.mpr h₁.1.2.2) h₁.1.2.1 h₁.2.2
      (isRedFlat_iff_isGreenFlat.mpr h₂.1.2.2) h₂.1.2.1 h₂.2.2) rfl
  have hE₁_le : E₁.ncard ≤ G₁.ncard := by
    rw [← hE₁_inj.ncard_image]
    exact ncard_le_ncard (by rintro _ ⟨p, hp, rfl⟩; exact hp.2.1) (finite_set_projGeom_subsets G₁)
  have hE₂_le : E₂.ncard ≤ R₁.ncard := by
    rw [← hE₂_inj.ncard_image]
    exact ncard_le_ncard (by rintro _ ⟨p, hp, rfl⟩; exact hp.2.1) (finite_set_projGeom_subsets R₁)
  have hE_disj : Disjoint E₁ E₂ := disjoint_left.mpr fun p hp₁ hp₂ ↦
    disjoint_left.mp hdisj1 hp₁.2.1 hp₂.2.1
  have hE_card_le : (E₁ ∪ E₂).ncard ≤ G₁.ncard + R₁.ncard := by
    rw [ncard_union_eq hE_disj (finite_set_projGeom_pairs E₁) (finite_set_projGeom_pairs E₂)]
    exact add_le_add hE₁_le hE₂_le
  let π : Set (ℙ K (Fin r → K)) × Set (ℙ K (Fin r → K)) →
      Set (ℙ K (Fin r → K)) × Set (ℙ K (Fin r → K)) :=
    fun p ↦ if IsRedFlat (projGeom K r) R (p.1 ∩ p.2) then (p.1 ∩ p.2, p.1) else (p.1 ∩ p.2, p.2)
  let P_fin : Finset (Set (ℙ K (Fin r → K)) × Set (ℙ K (Fin r → K))) :=
    (finite_set_projGeom_subsets G₁).toFinset ×ˢ (finite_set_projGeom_subsets R₁).toFinset
  have hπ_mem : ∀ p ∈ P_fin, π p ∈ (finite_set_projGeom_pairs (E₁ ∪ E₂)).toFinset := by
    rintro ⟨HG, HR⟩ hp
    rw [Finset.mem_product, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at hp
    have hne : HG ≠ HR := fun hEq ↦ disjoint_left.mp hdisj1 hp.1 (hEq ▸ hp.2)
    obtain ⟨hIntF, hIntRk⟩ := hyperplane_inter_eq_of_ne (by omega) hp.1.1 hp.2.1 hne
    have hInt_ss : HG ∩ HR ⊂ (projGeom K r).E :=
      lt_of_le_of_lt inter_subset_left hp.1.1.ssubset_ground
    rw [Set.Finite.mem_toFinset]
    dsimp only [π]
    split_ifs with hRed
    · exact Or.inl ⟨⟨hIntF, hIntRk, hRed⟩, hp.1, inter_subset_left⟩
    · rcases projMinimalNonTarget_proper_flat_dichotomy hc hG hIntF hInt_ss
        (isFlat_nonempty_of_rk_pos (by omega)) with ⟨hGr, _, _⟩ | ⟨hRd, _⟩
      · exact Or.inr ⟨⟨hIntF, hIntRk, hGr⟩, hp.2, inter_subset_right⟩
      · exact (hRed hRd).elim
  have hfiber : ∀ e ∈ P_fin.image π, (P_fin.filter (fun p ↦ π p = e)).card ≤ Fintype.card K := by
    intro e he
    have he_mem : e ∈ E₁ ∪ E₂ := by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
      exact (Set.Finite.mem_toFinset _).mp (hπ_mem p hp)
    rw [← ncard_coe_finset]
    rcases he_mem with he₁ | he₂
    · rcases e with ⟨F, HG⟩
      let Fib : Set (Set (ℙ K (Fin r → K)) × Set (ℙ K (Fin r → K))) :=
        ↑(P_fin.filter (fun p ↦ π p = (F, HG)))
      have hInj : InjOn Prod.snd Fib := by
        rintro ⟨A₁, B₁⟩ h₁ ⟨A₂, B₂⟩ h₂ hB
        dsimp only at hB; subst hB
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Set.Finite.mem_toFinset,
          Set.Finite.mem_toFinset] at h₁ h₂
        have hA₁ : A₁ = HG := by
          have := h₁.2; dsimp only [π] at this
          split_ifs at this with hR1
          · exact (Prod.mk.inj this).2
          · exfalso; exact disjoint_left.mp hdisj1 he₁.2.1 ((Prod.mk.inj this).2 ▸ h₁.1.2)
        have hA₂ : A₂ = HG := by
          have := h₂.2; dsimp only [π] at this
          split_ifs at this with hR2
          · exact (Prod.mk.inj this).2
          · exfalso; exact disjoint_left.mp hdisj1 he₁.2.1 ((Prod.mk.inj this).2 ▸ h₂.1.2)
        exact Prod.ext (hA₁.trans hA₂.symm) rfl
      change Fib.ncard ≤ Fintype.card K
      rw [← hInj.ncard_image]
      let SupF := {H | (projGeom K r).IsHyperplane H ∧ F ⊆ H}
      have himg_sub : Prod.snd '' Fib ⊆ SupF \ {HG} := by
        rintro _ ⟨⟨A, B⟩, hAB, rfl⟩
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Set.Finite.mem_toFinset,
          Set.Finite.mem_toFinset] at hAB
        have hπAB := hAB.2; dsimp only [π] at hπAB
        split_ifs at hπAB with hR_AB
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hπAB
          exact ⟨⟨hAB.1.2.1, inter_subset_right⟩,
            fun hEq ↦ disjoint_left.mp hdisj1 hAB.1.1 (mem_singleton_iff.mp hEq ▸ hAB.1.2)⟩
        · exfalso; exact disjoint_left.mp hdisj1 he₁.2.1 ((Prod.mk.inj hπAB).2 ▸ hAB.1.2)
      have hSup_c : (SupF \ {HG}).ncard = Fintype.card K := by
        have h := ncard_union_eq disjoint_sdiff_right (finite_singleton HG)
          (finite_set_projGeom_subsets (SupF \ {HG}))
        have hHG_mem : {HG} ⊆ SupF := singleton_subset_iff.mpr ⟨he₁.2.1.1, he₁.2.2⟩
        rw [union_sdiff_cancel hHG_mem, ncard_singleton,
          projGeom_ncard_hyperplanes_superset (by omega) he₁.1.1 he₁.1.2.1] at h; omega
      exact hSup_c ▸ ncard_le_ncard himg_sub (finite_set_projGeom_subsets _)
    · rcases e with ⟨F, HR⟩
      let Fib : Set (Set (ℙ K (Fin r → K)) × Set (ℙ K (Fin r → K))) :=
        ↑(P_fin.filter (fun p ↦ π p = (F, HR)))
      have hInj : InjOn Prod.fst Fib := by
        rintro ⟨A₁, B₁⟩ h₁ ⟨A₂, B₂⟩ h₂ hA
        dsimp only at hA; subst hA
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Set.Finite.mem_toFinset,
          Set.Finite.mem_toFinset] at h₁ h₂
        have hB₁ : B₁ = HR := by
          have := h₁.2; dsimp only [π] at this
          split_ifs at this with hR1
          · exfalso; exact disjoint_left.mp hdisj1 h₁.1.1 ((Prod.mk.inj this).2.symm ▸ he₂.2.1)
          · exact (Prod.mk.inj this).2
        have hB₂ : B₂ = HR := by
          have := h₂.2; dsimp only [π] at this
          split_ifs at this with hR2
          · exfalso; exact disjoint_left.mp hdisj1 h₂.1.1 ((Prod.mk.inj this).2.symm ▸ he₂.2.1)
          · exact (Prod.mk.inj this).2
        exact Prod.ext rfl (hB₁.trans hB₂.symm)
      change Fib.ncard ≤ Fintype.card K
      rw [← hInj.ncard_image]
      let SupF := {H | (projGeom K r).IsHyperplane H ∧ F ⊆ H}
      have himg_sub : Prod.fst '' Fib ⊆ SupF \ {HR} := by
        rintro _ ⟨⟨A, B⟩, hAB, rfl⟩
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Set.Finite.mem_toFinset,
          Set.Finite.mem_toFinset] at hAB
        have hπAB := hAB.2; dsimp only [π] at hπAB
        split_ifs at hπAB with hR_AB
        · exfalso; exact disjoint_left.mp hdisj1 hAB.1.1 ((Prod.mk.inj hπAB).2.symm ▸ he₂.2.1)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hπAB
          exact ⟨⟨hAB.1.1.1, inter_subset_left⟩,
            fun hEq ↦ disjoint_left.mp hdisj1 (mem_singleton_iff.mp hEq ▸ hAB.1.1) hAB.1.2⟩
      have hSup_c : (SupF \ {HR}).ncard = Fintype.card K := by
        have h := ncard_union_eq disjoint_sdiff_right (finite_singleton HR)
          (finite_set_projGeom_subsets (SupF \ {HR}))
        have hHR_mem : {HR} ⊆ SupF := singleton_subset_iff.mpr ⟨he₂.2.1.1, he₂.2.2⟩
        rw [union_sdiff_cancel hHR_mem, ncard_singleton,
          projGeom_ncard_hyperplanes_superset (by omega) he₂.1.1 he₂.1.2.1] at h; omega
      exact hSup_c ▸ ncard_le_ncard himg_sub (finite_set_projGeom_subsets _)
  have hprod_le : P_fin.card ≤ Fintype.card K * (P_fin.image π).card :=
    Finset.card_le_mul_card_image P_fin (Fintype.card K) hfiber
  have himg_le : (P_fin.image π).card ≤ (E₁ ∪ E₂).ncard := by
    rw [ncard_eq_toFinset_card (E₁ ∪ E₂) (finite_set_projGeom_pairs (E₁ ∪ E₂))]
    exact Finset.card_le_card (Finset.image_subset_iff.mpr hπ_mem)
  have hP_card : P_fin.card = G₁.ncard * R₁.ncard := by
    rw [Finset.card_product, ncard_eq_toFinset_card G₁ (finite_set_projGeom_subsets G₁),
      ncard_eq_toFinset_card R₁ (finite_set_projGeom_subsets R₁)]
  have hineq1 : G₁.ncard * R₁.ncard ≤ Fintype.card K * (G₁.ncard + R₁.ncard) := by
    calc G₁.ncard * R₁.ncard = P_fin.card := hP_card.symm
      _ ≤ Fintype.card K * (P_fin.image π).card := hprod_le
      _ ≤ Fintype.card K * (E₁ ∪ E₂).ncard := Nat.mul_le_mul_left _ himg_le
      _ ≤ Fintype.card K * (G₁.ncard + R₁.ncard) := Nat.mul_le_mul_left _ hE_card_le
  refine ⟨hineq1, ?_⟩
  rcases le_total G₁.ncard R₁.ncard with hle | hle
  · rw [Nat.min_eq_left hle]
    rcases eq_or_lt_of_le (Nat.zero_le R₁.ncard) with h0 | hpos
    · omega
    · exact Nat.le_of_mul_le_mul_right (hineq1.trans (by
        calc Fintype.card K * (G₁.ncard + R₁.ncard)
            ≤ Fintype.card K * (R₁.ncard + R₁.ncard) :=
              Nat.mul_le_mul_left _ (Nat.add_le_add_right hle _)
          _ = 2 * Fintype.card K * R₁.ncard := by ring)) hpos
  · rw [Nat.min_eq_right hle]
    rcases eq_or_lt_of_le (Nat.zero_le G₁.ncard) with h0 | hpos
    · omega
    · have hineq1' : R₁.ncard * G₁.ncard ≤ 2 * Fintype.card K * G₁.ncard := by
        calc R₁.ncard * G₁.ncard = G₁.ncard * R₁.ncard := mul_comm _ _
          _ ≤ Fintype.card K * (G₁.ncard + R₁.ncard) := hineq1
          _ ≤ Fintype.card K * (G₁.ncard + G₁.ncard) :=
              Nat.mul_le_mul_left _ (Nat.add_le_add_left hle _)
          _ = 2 * Fintype.card K * G₁.ncard := by ring
      exact Nat.le_of_mul_le_mul_right hineq1' hpos

end SublemmasAndDoubleCounting

end Papers.arxiv_2307_02423
