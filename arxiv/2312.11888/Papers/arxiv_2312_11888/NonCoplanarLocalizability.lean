module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Fang, Xiaolei Li, Lihua Xie,
   "Angle-Displacement Rigidity Theory with Application to Distributed Network Localization",
   arXiv:2312.11888 (v1), https://arxiv.org/abs/2312.11888, DOI:
   https://doi.org/10.1109/TAC.2020.3012630. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Papers.arxiv_2312_11888.Localizability

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Non-Coplanar Topological Localizability and Plane Reflection

This module formalizes coplanar and non-coplanar point configurations in $\mathbb{R}^3$,
affine-plane orthogonal reflection, the five-case plane-reflection invariance proof of Appendix A,
Lemma 5 (non-localizability when anchors are coplanar or at most three), Theorem 6 (sufficient
topological condition for 3-D network localizability), and the 5-node witness of Remark 7 in Lean
with standard Lean axioms.

## Main declarations

- **Coplanar and non-coplanar configurations**: `IsCoplanarSet`, `isCoplanarSet_iff_coplanar`,
  `isCoplanarSet_iff_finrank_vectorSpan_le_two`, `exists_affinePlane_of_card_le_three`,
  `exists_not_collinear_of_not_isCoplanar`, `IsNoncoplanarNetwork`, `IsCoplanarNetwork`.
- **Plane reflection and Lemma 5**: `planeProj`, `planeReflect`,
  `planeReflect_eq_submodule_reflection`, `case1_planeReflect`–`case5_planeReflect`,
  `isDispConstraint_planeReflect`, `dispFun_planeReflect_eq_zero`,
  `not_isLocalizable_of_anchors_in_affinePlane`, `not_isLocalizable_of_coplanar_anchors`,
  `not_isLocalizable_of_le_three_anchors`,
  `not_isCoplanar_and_four_le_anchors_of_isLocalizable`.
- **Theorem 6 and Remark 7**: `trivialMotionSubspace_eq_zero_on_anchors_of_not_collinear`,
  `trivialMotionSubspace_eq_zero_on_anchors_of_not_coplanar`,
  `isLocalizable_of_noncoplanar_four_anchors`, `remark7Graph`, `remark7Anchors`, `remark7Points`,
  `remark7_localizable_not_infinitesimallyRigid`.

## Source correspondence

Formalized from `bare_jrnl.tex` (`arXiv:2312.11888v1`):
- Section IV.A: non-coplanar/coplanar networks, Lemma 5, Theorem 6 (using the anchor-angle
  convention of Section III.C), and Remark 10 (`remark7_localizable_not_infinitesimallyRigid`).
- Appendix A: five-case plane reflection invariance proof of Lemma 5.

## Formalization notes

Assumption 2's non-collocation and degree bounds imply existence of displacement constraints in
`Localizability.lean`; once `(w, μ)` satisfies `IsInfinitesimallyAnchorAngleDispRigid`, Theorem 6
holds without extra unused hypotheses. Because Eq. (9) (`angleTriples`) emits only one row per
ordered anchor triangle, `IsInfinitesimallyAnchorAngleDispRigid` is vacuously false for `n_a = 4`
(proved by `sim8_not_isInfinitesimallyAnchorAngleDispRigid` in `GenericSimulation.lean`) and is
non-vacuously witnessed for `n_a ≥ 5` in `DistributedProtocol.lean` and `GenericSimulation.lean`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2312_11888

/-! ### Coplanar and Non-Coplanar Sets and Networks -/

section CoplanarConfigs

/-- A subset of $\mathbb{R}^3$ is coplanar if it is contained in an affine plane
`affinePlane b c` with nonzero normal vector $b \ne 0$. -/
def IsCoplanarSet (S : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∃ b : EuclideanSpace ℝ (Fin 3), b ≠ 0 ∧ ∃ c : ℝ, S ⊆ affinePlane b c

/-- Definitional unfolding of `IsCoplanarSet`. -/
theorem isCoplanarSet_def (S : Set (EuclideanSpace ℝ (Fin 3))) :
    IsCoplanarSet S ↔ ∃ b : EuclideanSpace ℝ (Fin 3), b ≠ 0 ∧ ∃ c : ℝ, S ⊆ affinePlane b c :=
  Iff.rfl

/-- Characterization of `IsCoplanarSet` by `Module.finrank ℝ (vectorSpan ℝ S) ≤ 2`. -/
theorem isCoplanarSet_iff_finrank_vectorSpan_le_two (S : Set (EuclideanSpace ℝ (Fin 3))) :
    IsCoplanarSet S ↔ Module.finrank ℝ (vectorSpan ℝ S) ≤ 2 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  constructor
  · rintro ⟨b, hb, c, hS⟩
    have hle : vectorSpan ℝ S ≤ (ℝ ∙ b)ᗮ := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro v ⟨x, hx, y, hy, rfl⟩
      simp only [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left, vsub_eq_sub,
        inner_sub_left, (mem_affinePlane b c x).mp (hS hx), (mem_affinePlane b c y).mp (hS hy),
        sub_self]
    exact (Submodule.finrank_mono hle).trans (Submodule.finrank_orthogonal_span_singleton hb).le
  · intro hle
    have hsum := (vectorSpan ℝ S).finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace_fin] at hsum
    have hne : (vectorSpan ℝ S)ᗮ ≠ ⊥ := fun hbot => by
      rw [hbot, finrank_bot, add_zero] at hsum
      omega
    obtain ⟨b, hb_mem, hb_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    rcases S.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
    · exact ⟨b, hb_ne, 0, Set.empty_subset _⟩
    · refine ⟨b, hb_ne, ⟪p₀, b⟫_ℝ, fun x hx => ?_⟩
      rw [mem_affinePlane]
      have hsub : x -ᵥ p₀ ∈ vectorSpan ℝ S := vsub_mem_vectorSpan ℝ hx hp₀
      have h0 : ⟪x -ᵥ p₀, b⟫_ℝ = 0 := (Submodule.mem_orthogonal _ _).mp hb_mem (x -ᵥ p₀) hsub
      rw [vsub_eq_sub, inner_sub_left, sub_eq_zero] at h0
      exact h0

/-- Equivalence between `IsCoplanarSet` and Mathlib's `Coplanar ℝ`. -/
theorem isCoplanarSet_iff_coplanar (S : Set (EuclideanSpace ℝ (Fin 3))) :
    IsCoplanarSet S ↔ Coplanar ℝ S := by
  rw [isCoplanarSet_iff_finrank_vectorSpan_le_two, coplanar_iff_finrank_le_two]

/-- Subsets of coplanar sets are coplanar. -/
theorem IsCoplanarSet.subset {S₁ S₂ : Set (EuclideanSpace ℝ (Fin 3))}
    (hsub : S₁ ⊆ S₂) (h : IsCoplanarSet S₂) : IsCoplanarSet S₁ :=
  (isCoplanarSet_iff_coplanar S₁).mpr (((isCoplanarSet_iff_coplanar S₂).mp h).subset hsub)

/-- Collinear sets in $\mathbb{R}^3$ are coplanar. -/
theorem isCoplanarSet_of_collinear {S : Set (EuclideanSpace ℝ (Fin 3))} (h : Collinear ℝ S) :
    IsCoplanarSet S :=
  (isCoplanarSet_iff_coplanar S).mpr h.coplanar

/-- Any finite set of at most three points in $\mathbb{R}^3$ lies in an affine plane. -/
theorem exists_affinePlane_of_card_le_three (S : Finset (EuclideanSpace ℝ (Fin 3)))
    (hcard : S.card ≤ 3) :
    ∃ b : EuclideanSpace ℝ (Fin 3), b ≠ 0 ∧ ∃ c : ℝ,
      (S : Set (EuclideanSpace ℝ (Fin 3))) ⊆ affinePlane b c := by
  rw [← isCoplanarSet_def, isCoplanarSet_iff_finrank_vectorSpan_le_two]
  rcases S.eq_empty_or_nonempty with rfl | hne
  · rw [Finset.coe_empty, vectorSpan_empty ℝ (EuclideanSpace ℝ (Fin 3)), finrank_bot]
    omega
  · have hpos : 1 ≤ S.card := Finset.card_pos.mpr hne
    have hle := finrank_vectorSpan_image_finset_le ℝ id S (n := S.card - 1) (by omega)
    rw [Finset.coe_image, Set.image_id] at hle
    exact hle.trans (by omega)

/-- Any indexed family of at most three points in $\mathbb{R}^3$ has coplanar range. -/
theorem isCoplanarSet_of_fintype_card_le_three {ι : Type*} [Fintype ι]
    (hcard : Fintype.card ι ≤ 3) (p : ι → EuclideanSpace ℝ (Fin 3)) :
    IsCoplanarSet (Set.range p) := by
  classical
  have hle : (Finset.univ.image p).card ≤ 3 := Finset.card_image_le.trans (by simpa using hcard)
  have h := exists_affinePlane_of_card_le_three (Finset.univ.image p) hle
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ] at h
  exact h

/-- Every non-collinear subset of $\mathbb{R}^3$ contains three non-collinear points. -/
theorem exists_not_collinear_of_not_collinear {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hnc : ¬ Collinear ℝ S) :
    ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, ¬ Collinear ℝ ({x, y, z} : Set (EuclideanSpace ℝ (Fin 3))) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact absurd (collinear_empty ℝ (EuclideanSpace ℝ (Fin 3))) hnc
  · have hex_y : ∃ y ∈ S, y ≠ x := by
      by_contra hall
      push Not at hall
      apply hnc
      exact (collinear_singleton ℝ x).subset fun w hw => by simp [hall w hw]
    obtain ⟨y, hy, hyx⟩ := hex_y
    by_contra hcol
    push Not at hcol
    apply hnc
    have hle : vectorSpan ℝ S ≤ vectorSpan ℝ ({x, y} : Set (EuclideanSpace ℝ (Fin 3))) := by
      rw [vectorSpan_eq_span_vsub_set_right ℝ hx, Submodule.span_le]
      rintro v ⟨z, hz, rfl⟩
      have hz_line := (hcol x hx y hy z hz).mem_affineSpan_of_mem_of_ne
        (p₁ := x) (p₂ := y) (p₃ := z) (by simp) (by simp) (by simp) hyx.symm
      rw [← AffineSubspace.vsub_right_mem_direction_iff_mem
        (mem_affineSpan ℝ (p := x) (by simp)) z, direction_affineSpan] at hz_line
      exact hz_line
    rw [collinear_iff_finrank_le_one]
    exact (Submodule.finrank_mono hle).trans (collinear_pair ℝ x y).finrank_le_one

/-- Every non-coplanar subset of $\mathbb{R}^3$ contains three non-collinear points. -/
theorem exists_not_collinear_of_not_isCoplanar {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hnc : ¬ IsCoplanarSet S) :
    ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, ¬ Collinear ℝ ({x, y, z} : Set (EuclideanSpace ℝ (Fin 3))) :=
  exists_not_collinear_of_not_collinear fun hcol => hnc (isCoplanarSet_of_collinear hcol)

/-- Non-coplanar network in $\mathbb{R}^3$: vertex positions do not lie in any affine plane. -/
def IsNoncoplanarNetwork {V : Type*} (p : V → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ¬ IsCoplanarSet (Set.range p)

/-- Definitional unfolding of `IsNoncoplanarNetwork`. -/
theorem isNoncoplanarNetwork_def {V : Type*} (p : V → EuclideanSpace ℝ (Fin 3)) :
    IsNoncoplanarNetwork p ↔ ¬ IsCoplanarSet (Set.range p) :=
  Iff.rfl

/-- Characterization of `IsNoncoplanarNetwork`. -/
@[simp, grind =]
theorem isNoncoplanarNetwork_iff {V : Type*} (p : V → EuclideanSpace ℝ (Fin 3)) :
    IsNoncoplanarNetwork p ↔ ¬ IsCoplanarSet (Set.range p) :=
  Iff.rfl

/-- Any finite non-coplanar network has at least four vertices. -/
theorem four_le_card_of_isNoncoplanarNetwork {V : Type*} [Fintype V]
    {p : V → EuclideanSpace ℝ (Fin 3)} (h : IsNoncoplanarNetwork p) : 4 ≤ Fintype.card V := by
  by_contra hlt
  push Not at hlt
  exact h (isCoplanarSet_of_fintype_card_le_three (by omega) p)

/-- Coplanar network in $\mathbb{R}^3$: vertex positions lie in an affine plane and are
non-collinear. -/
def IsCoplanarNetwork {V : Type*} (p : V → EuclideanSpace ℝ (Fin 3)) : Prop :=
  IsCoplanarSet (Set.range p) ∧ ¬ Collinear ℝ (Set.range p)

/-- Definitional unfolding of `IsCoplanarNetwork`. -/
theorem isCoplanarNetwork_def {V : Type*} (p : V → EuclideanSpace ℝ (Fin 3)) :
    IsCoplanarNetwork p ↔ IsCoplanarSet (Set.range p) ∧ ¬ Collinear ℝ (Set.range p) :=
  Iff.rfl

/-- Characterization of `IsCoplanarNetwork`. -/
@[simp, grind =]
theorem isCoplanarNetwork_iff {V : Type*} (p : V → EuclideanSpace ℝ (Fin 3)) :
    IsCoplanarNetwork p ↔ IsCoplanarSet (Set.range p) ∧ ¬ Collinear ℝ (Set.range p) :=
  Iff.rfl

/-- Any finite coplanar non-collinear network has at least three vertices. -/
theorem three_le_card_of_isCoplanarNetwork {V : Type*} [Fintype V]
    {p : V → EuclideanSpace ℝ (Fin 3)} (h : IsCoplanarNetwork p) : 3 ≤ Fintype.card V := by
  classical
  by_contra hlt
  push Not at hlt
  apply h.2
  have hcard : (Finset.univ.image p).card ≤ 2 :=
    Finset.card_image_le.trans (by rw [Finset.card_univ]; omega)
  have hcol : Collinear ℝ ((Finset.univ.image p : Finset (EuclideanSpace ℝ (Fin 3))) :
      Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [collinear_iff_finrank_le_one]
    rcases (Finset.univ.image p).eq_empty_or_nonempty with h0 | hne
    · rw [h0, Finset.coe_empty, vectorSpan_empty ℝ (EuclideanSpace ℝ (Fin 3)), finrank_bot]
      omega
    · have hpos : 1 ≤ (Finset.univ.image p).card := Finset.card_pos.mpr hne
      have hle := finrank_vectorSpan_image_finset_le ℝ id (Finset.univ.image p)
        (n := (Finset.univ.image p).card - 1) (by omega)
      rw [Finset.coe_image, Set.image_id] at hle
      exact hle.trans (by omega)
  simpa using hcol

end CoplanarConfigs

/-! ### Plane Reflection, Five-Case Invariance (Appendix A), and Lemma 5 -/

section PlaneReflectionAndLemma5

/-- Orthogonal projection onto the affine plane `affinePlane b c`. -/
noncomputable def planeProj (b : EuclideanSpace ℝ (Fin 3)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  x - ((⟪x, b⟫_ℝ - c) / ‖b‖ ^ 2) • b

/-- Definitional unfolding of `planeProj`. -/
theorem planeProj_def (b : EuclideanSpace ℝ (Fin 3)) (c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    planeProj b c x = x - ((⟪x, b⟫_ℝ - c) / ‖b‖ ^ 2) • b :=
  rfl

/-- `planeProj b c x` lies on `affinePlane b c` whenever `b ≠ 0`. -/
theorem planeProj_mem_affinePlane {b : EuclideanSpace ℝ (Fin 3)} (hb : b ≠ 0) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : planeProj b c x ∈ affinePlane b c := by
  have hbn : ‖b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hb)
  rw [mem_affinePlane, planeProj_def, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hbn]
  ring

private lemma planeProj_sub_ne_zero_of_not_mem {b : EuclideanSpace ℝ (Fin 3)} (hb : b ≠ 0) {c : ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∉ affinePlane b c) :
    planeProj b c x - x ≠ 0 := fun h0 => hx <| by
  have : planeProj b c x = x := sub_eq_zero.mp h0
  rw [← this]
  exact planeProj_mem_affinePlane hb c x

/-- `planeProj b c x - x` is orthogonal to `y - planeProj b c x` for every
`y ∈ affinePlane b c` when `b ≠ 0`. -/
theorem inner_planeProj_sub_eq_zero {b : EuclideanSpace ℝ (Fin 3)} (hb : b ≠ 0) {c : ℝ}
    (x : EuclideanSpace ℝ (Fin 3)) {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ affinePlane b c) :
    ⟪planeProj b c x - x, y - planeProj b c x⟫_ℝ = 0 := by
  have hy_eq : ⟪y, b⟫_ℝ = c := (mem_affinePlane b c y).mp hy
  have hproj_eq : ⟪planeProj b c x, b⟫_ℝ = c :=
    (mem_affinePlane b c _).mp (planeProj_mem_affinePlane hb c x)
  have hsub : planeProj b c x - x = -(((⟪x, b⟫_ℝ - c) / ‖b‖ ^ 2) • b) := by
    rw [planeProj_def]
    abel
  rw [hsub, inner_neg_left, real_inner_smul_left, inner_sub_right, real_inner_comm y b,
    real_inner_comm (planeProj b c x) b, hy_eq, hproj_eq, sub_self, mul_zero, neg_zero]

/-- Reflection across the affine plane `affinePlane b c`. -/
noncomputable def planeReflect (b : EuclideanSpace ℝ (Fin 3)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  x - (2 * (⟪x, b⟫_ℝ - c) / ‖b‖ ^ 2) • b

/-- Definitional unfolding of `planeReflect`. -/
theorem planeReflect_def (b : EuclideanSpace ℝ (Fin 3)) (c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    planeReflect b c x = x - (2 * (⟪x, b⟫_ℝ - c) / ‖b‖ ^ 2) • b :=
  rfl

/-- `planeReflect b c x = 2 • planeProj b c x - x`. -/
theorem planeReflect_eq_two_smul_planeProj_sub (b : EuclideanSpace ℝ (Fin 3)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    planeReflect b c x = 2 • planeProj b c x - x := by
  rw [planeReflect_def, planeProj_def, two_smul]
  module

/-- Agreement of `planeReflect b c` with Mathlib's `(ℝ ∙ b)ᗮ.reflection` translated by any
basepoint `q₀ ∈ affinePlane b c`. -/
theorem planeReflect_eq_submodule_reflection (b : EuclideanSpace ℝ (Fin 3)) (c : ℝ)
    {q₀ : EuclideanSpace ℝ (Fin 3)} (hq₀ : q₀ ∈ affinePlane b c)
    (x : EuclideanSpace ℝ (Fin 3)) :
    planeReflect b c x = (ℝ ∙ b)ᗮ.reflection (x - q₀) + q₀ := by
  have hq : ⟪q₀, b⟫_ℝ = c := (mem_affinePlane b c q₀).mp hq₀
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
    planeReflect_def, real_inner_comm (x - q₀) b, inner_sub_left, hq]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  module

/-- `planeReflect b c` is involutive. -/
@[simp]
theorem planeReflect_planeReflect (b : EuclideanSpace ℝ (Fin 3)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    planeReflect b c (planeReflect b c x) = x := by
  by_cases hb : b = 0
  · simp [hb, planeReflect_def]
  · have hq₀ := planeProj_mem_affinePlane hb c x
    rw [planeReflect_eq_submodule_reflection b c hq₀,
      planeReflect_eq_submodule_reflection b c hq₀]
    simp

/-- `planeReflect b c` fixes every point on `affinePlane b c`. -/
theorem planeReflect_eq_self_of_mem {b : EuclideanSpace ℝ (Fin 3)} {c : ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ affinePlane b c) :
    planeReflect b c x = x := by
  rw [planeReflect_def, (mem_affinePlane b c x).mp hx, sub_self, mul_zero, zero_div, zero_smul,
    sub_zero]

/-- For `b ≠ 0`, `planeReflect b c x = x` if and only if `x ∈ affinePlane b c`. -/
theorem planeReflect_eq_self_iff {b : EuclideanSpace ℝ (Fin 3)} (hb : b ≠ 0) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    planeReflect b c x = x ↔ x ∈ affinePlane b c := by
  refine ⟨fun h => ?_, planeReflect_eq_self_of_mem⟩
  rw [planeReflect_eq_submodule_reflection b c (planeProj_mem_affinePlane hb c x)] at h
  have href : (ℝ ∙ b)ᗮ.reflection (x - planeProj b c x) = x - planeProj b c x := by
    rw [eq_sub_iff_add_eq]
    exact h
  have hmem := (Submodule.reflection_eq_self_iff _).mp href
  have hproj := (mem_affinePlane b c _).mp (planeProj_mem_affinePlane hb c x)
  have h0 : ⟪x - planeProj b c x, b⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal_singleton_iff_inner_left).mp hmem
  rw [inner_sub_left, hproj, sub_eq_zero] at h0
  exact h0

/-- Difference under `planeReflect b c` acts by the linear reflection `(ℝ ∙ b)ᗮ.reflection`. -/
theorem planeReflect_sub_eq_reflection (b : EuclideanSpace ℝ (Fin 3)) (c : ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) :
    planeReflect b c y - planeReflect b c x = (ℝ ∙ b)ᗮ.reflection (y - x) := by
  rw [planeReflect_def, planeReflect_def, Submodule.reflection_orthogonal_apply,
    Submodule.reflection_singleton_apply, real_inner_comm (y - x) b, inner_sub_left]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  have hcoeff : (2 * (⟪y, b⟫_ℝ - c) / ‖b‖ ^ 2) - (2 * (⟪x, b⟫_ℝ - c) / ‖b‖ ^ 2) =
      2 * (⟪y, b⟫_ℝ - ⟪x, b⟫_ℝ) / ‖b‖ ^ 2 := by ring
  rw [sub_sub_sub_comm, ← sub_smul, hcoeff]
  module

private lemma planeReflect_ratio_eq {b : EuclideanSpace ℝ (Fin 3)} (hb : b ≠ 0) {c : ℝ}
    {x y : EuclideanSpace ℝ (Fin 3)} (hx : x ∉ affinePlane b c) :
    ∃ lam : ℝ, y - planeProj b c y = lam • (planeProj b c x - x) := by
  have hxc : ⟪x, b⟫_ℝ - c ≠ 0 := sub_ne_zero.mpr (mt (mem_affinePlane b c x).mpr hx)
  have hbn : ‖b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hb)
  refine ⟨-((⟪y, b⟫_ℝ - c) / (⟪x, b⟫_ℝ - c)), ?_⟩
  rw [planeProj_def, planeProj_def]
  have h1 : y - (y - ((⟪y, b⟫_ℝ - c) / ‖b‖ ^ 2) • b) = ((⟪y, b⟫_ℝ - c) / ‖b‖ ^ 2) • b := by
    module
  have h2 : (x - ((⟪x, b⟫_ℝ - c) / ‖b‖ ^ 2) • b) - x =
      (-((⟪x, b⟫_ℝ - c) / ‖b‖ ^ 2)) • b := by
    module
  rw [h1, h2, smul_smul]
  congr 1
  field_simp

private lemma planeReflect_coeff_zero_of_orth {e_iI v₀ v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 3)}
    (he : e_iI ≠ 0) (hv₀ : ⟪e_iI, v₀⟫_ℝ = 0) (hv₁ : ⟪e_iI, v₁⟫_ℝ = 0)
    (hv₂ : ⟪e_iI, v₂⟫_ℝ = 0) (hv₃ : ⟪e_iI, v₃⟫_ℝ = 0)
    {a b₀ b₁ b₂ b₃ : ℝ} (hsum : a • e_iI + b₀ • v₀ + b₁ • v₁ + b₂ • v₂ + b₃ • v₃ = 0) :
    a = 0 ∧ (-a) • e_iI + b₀ • v₀ + b₁ • v₁ + b₂ • v₂ + b₃ • v₃ = 0 := by
  have h0 := congrArg (fun z => ⟪e_iI, z⟫_ℝ) hsum
  simp only [inner_zero_right, inner_add_right, real_inner_smul_right, hv₀, hv₁, hv₂, hv₃,
    mul_zero, add_zero, real_inner_self_eq_norm_sq] at h0
  have ha : a = 0 := (mul_eq_zero.mp h0).resolve_right
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr he))
  refine ⟨ha, ?_⟩
  simpa [ha] using hsum

/-- Configuration obtained by reflecting every node across `affinePlane b c`. -/
noncomputable def planeReflectConfig {V : Type*} (b : EuclideanSpace ℝ (Fin 3)) (c : ℝ)
    (p : V → EuclideanSpace ℝ (Fin 3)) : V → EuclideanSpace ℝ (Fin 3) :=
  fun v => planeReflect b c (p v)

/-- Evaluation of `planeReflectConfig`. -/
@[simp, grind =]
theorem planeReflectConfig_apply {V : Type*} (b : EuclideanSpace ℝ (Fin 3)) (c : ℝ)
    (p : V → EuclideanSpace ℝ (Fin 3)) (v : V) :
    planeReflectConfig b c p v = planeReflect b c (p v) :=
  rfl

section AppendixACases

variable {V : Type*} {b : EuclideanSpace ℝ (Fin 3)} {c : ℝ}

/-- Appendix A Case (i): one free node `i` off `affinePlane b c` and four anchor nodes
`j, k, h, l` on `affinePlane b c`. Proves `e_{iI}` orthogonality, `μ₀ + μ₁ + μ₂ + μ₃ = 0`,
and invariance of `IsDispConstraint` under plane reflection. -/
theorem case1_planeReflect (hb : b ≠ 0) {p : V → EuclideanSpace ℝ (Fin 3)} {i j k h l : V}
    {μ : Fin 4 → ℝ} (hi : p i ∉ affinePlane b c) (hj : p j ∈ affinePlane b c)
    (hk : p k ∈ affinePlane b c) (hh : p h ∈ affinePlane b c) (hl : p l ∈ affinePlane b c)
    (hdisp : IsDispConstraint p i j k h l μ) :
    let e_iI := planeProj b c (p i) - p i
    e_iI ≠ 0 ∧ ⟪e_iI, p j - planeProj b c (p i)⟫_ℝ = 0 ∧
      ⟪e_iI, p k - planeProj b c (p i)⟫_ℝ = 0 ∧ ⟪e_iI, p h - planeProj b c (p i)⟫_ℝ = 0 ∧
      ⟪e_iI, p l - planeProj b c (p i)⟫_ℝ = 0 ∧ μ 0 + μ 1 + μ 2 + μ 3 = 0 ∧
      IsDispConstraint (planeReflectConfig b c p) i j k h l μ := by
  intro e_iI
  have he : e_iI ≠ 0 := planeProj_sub_ne_zero_of_not_mem hb hi
  have hoj := inner_planeProj_sub_eq_zero hb (p i) hj
  have hok := inner_planeProj_sub_eq_zero hb (p i) hk
  have hoh := inner_planeProj_sub_eq_zero hb (p i) hh
  have hol := inner_planeProj_sub_eq_zero hb (p i) hl
  have hdecomp : (μ 0 + μ 1 + μ 2 + μ 3) • e_iI +
      μ 0 • (p j - planeProj b c (p i)) + μ 1 • (p k - planeProj b c (p i)) +
      μ 2 • (p h - planeProj b c (p i)) + μ 3 • (p l - planeProj b c (p i)) = 0 := by
    calc
      _ = μ 0 • (p j - p i) + μ 1 • (p k - p i) + μ 2 • (p h - p i) + μ 3 • (p l - p i) := by
          simp only [e_iI]
          module
      _ = 0 := hdisp.1
  obtain ⟨hμsum, hneg⟩ := planeReflect_coeff_zero_of_orth he hoj hok hoh hol hdecomp
  refine ⟨he, hoj, hok, hoh, hol, hμsum, ?_, hdisp.2⟩
  calc
    μ 0 • (planeReflectConfig b c p j - planeReflectConfig b c p i) +
        μ 1 • (planeReflectConfig b c p k - planeReflectConfig b c p i) +
        μ 2 • (planeReflectConfig b c p h - planeReflectConfig b c p i) +
        μ 3 • (planeReflectConfig b c p l - planeReflectConfig b c p i)
      = -(μ 0 + μ 1 + μ 2 + μ 3) • e_iI + μ 0 • (p j - planeProj b c (p i)) +
          μ 1 • (p k - planeProj b c (p i)) + μ 2 • (p h - planeProj b c (p i)) +
          μ 3 • (p l - planeProj b c (p i)) := by
          simp only [planeReflectConfig_apply, planeReflect_eq_self_of_mem hj,
            planeReflect_eq_self_of_mem hk, planeReflect_eq_self_of_mem hh,
            planeReflect_eq_self_of_mem hl, planeReflect_eq_two_smul_planeProj_sub, e_iI]
          module
    _ = 0 := hneg

/-- Appendix A Case (ii): two free nodes `i, m` (with `i` off `affinePlane b c`) and three
anchor nodes `j, k, h` on `affinePlane b c`. Proves `e_{Mm} = λ e_{iI}`,
`μ₀ + μ₁ + μ₂ + (1 + λ) μ₃ = 0`, and invariance of `IsDispConstraint`. -/
theorem case2_planeReflect (hb : b ≠ 0) {p : V → EuclideanSpace ℝ (Fin 3)} {i j k h m : V}
    {μ : Fin 4 → ℝ} (hi : p i ∉ affinePlane b c) (hj : p j ∈ affinePlane b c)
    (hk : p k ∈ affinePlane b c) (hh : p h ∈ affinePlane b c)
    (hdisp : IsDispConstraint p i j k h m μ) :
    let e_iI := planeProj b c (p i) - p i
    ∃ lam : ℝ, p m - planeProj b c (p m) = lam • e_iI ∧
      μ 0 + μ 1 + μ 2 + (1 + lam) * μ 3 = 0 ∧
      IsDispConstraint (planeReflectConfig b c p) i j k h m μ := by
  intro e_iI
  have he : e_iI ≠ 0 := planeProj_sub_ne_zero_of_not_mem hb hi
  obtain ⟨lam, hlam⟩ := planeReflect_ratio_eq hb (y := p m) hi
  have hdecomp : (μ 0 + μ 1 + μ 2 + (1 + lam) * μ 3) • e_iI +
      μ 0 • (p j - planeProj b c (p i)) + μ 1 • (p k - planeProj b c (p i)) +
      μ 2 • (p h - planeProj b c (p i)) +
      μ 3 • (planeProj b c (p m) - planeProj b c (p i)) = 0 := by
    calc
      _ = μ 0 • (p j - p i) + μ 1 • (p k - p i) + μ 2 • (p h - p i) +
            μ 3 • (e_iI + (planeProj b c (p m) - planeProj b c (p i)) + lam • e_iI) := by
          module
      _ = μ 0 • (p j - p i) + μ 1 • (p k - p i) + μ 2 • (p h - p i) + μ 3 • (p m - p i) := by
          rw [← hlam]
          simp only [e_iI]
          module
      _ = 0 := hdisp.1
  obtain ⟨hμsum, hneg⟩ := planeReflect_coeff_zero_of_orth he
    (inner_planeProj_sub_eq_zero hb (p i) hj) (inner_planeProj_sub_eq_zero hb (p i) hk)
    (inner_planeProj_sub_eq_zero hb (p i) hh)
    (inner_planeProj_sub_eq_zero hb (p i) (planeProj_mem_affinePlane hb c (p m))) hdecomp
  refine ⟨lam, hlam, hμsum, ?_, hdisp.2⟩
  calc
    μ 0 • (planeReflectConfig b c p j - planeReflectConfig b c p i) +
        μ 1 • (planeReflectConfig b c p k - planeReflectConfig b c p i) +
        μ 2 • (planeReflectConfig b c p h - planeReflectConfig b c p i) +
        μ 3 • (planeReflectConfig b c p m - planeReflectConfig b c p i)
      = -(μ 0 + μ 1 + μ 2 + (1 + lam) * μ 3) • e_iI +
          μ 0 • (p j - planeProj b c (p i)) + μ 1 • (p k - planeProj b c (p i)) +
          μ 2 • (p h - planeProj b c (p i)) +
          μ 3 • (planeProj b c (p m) - planeProj b c (p i)) := by
          simp only [planeReflectConfig_apply, planeReflect_eq_self_of_mem hj,
            planeReflect_eq_self_of_mem hk, planeReflect_eq_self_of_mem hh,
            planeReflect_eq_two_smul_planeProj_sub]
          have hpm : 2 • planeProj b c (p m) - p m - (2 • planeProj b c (p i) - p i) =
              -e_iI + (planeProj b c (p m) - planeProj b c (p i)) - lam • e_iI := by
            rw [← hlam]
            simp only [e_iI]
            module
          rw [hpm]
          simp only [e_iI]
          module
    _ = 0 := hneg

/-- Appendix A Case (iii): three free nodes `i, m, n` (`p i ∉ affinePlane b c`) and two anchor
nodes `j, k ∈ affinePlane b c`. -/
theorem case3_planeReflect (hb : b ≠ 0) {p : V → EuclideanSpace ℝ (Fin 3)} {i j k m n : V}
    {μ : Fin 4 → ℝ} (hi : p i ∉ affinePlane b c) (hj : p j ∈ affinePlane b c)
    (hk : p k ∈ affinePlane b c) (hdisp : IsDispConstraint p i j k m n μ) :
    let e_iI := planeProj b c (p i) - p i
    ∃ lam_m lam_n : ℝ,
      p m - planeProj b c (p m) = lam_m • e_iI ∧
      p n - planeProj b c (p n) = lam_n • e_iI ∧
      μ 0 + μ 1 + (1 + lam_m) * μ 2 + (1 + lam_n) * μ 3 = 0 ∧
      IsDispConstraint (planeReflectConfig b c p) i j k m n μ := by
  intro e_iI
  have he : e_iI ≠ 0 := planeProj_sub_ne_zero_of_not_mem hb hi
  obtain ⟨lam_m, hm⟩ := planeReflect_ratio_eq hb (y := p m) hi
  obtain ⟨lam_n, hn⟩ := planeReflect_ratio_eq hb (y := p n) hi
  have hdecomp : (μ 0 + μ 1 + (1 + lam_m) * μ 2 + (1 + lam_n) * μ 3) • e_iI +
      μ 0 • (p j - planeProj b c (p i)) + μ 1 • (p k - planeProj b c (p i)) +
      μ 2 • (planeProj b c (p m) - planeProj b c (p i)) +
      μ 3 • (planeProj b c (p n) - planeProj b c (p i)) = 0 := by
    calc
      _ = μ 0 • (p j - p i) + μ 1 • (p k - p i) +
            μ 2 • (e_iI + (planeProj b c (p m) - planeProj b c (p i)) + lam_m • e_iI) +
            μ 3 • (e_iI + (planeProj b c (p n) - planeProj b c (p i)) + lam_n • e_iI) := by
          module
      _ = μ 0 • (p j - p i) + μ 1 • (p k - p i) + μ 2 • (p m - p i) + μ 3 • (p n - p i) := by
          rw [← hm, ← hn]
          simp only [e_iI]
          module
      _ = 0 := hdisp.1
  obtain ⟨hμsum, hneg⟩ := planeReflect_coeff_zero_of_orth he
    (inner_planeProj_sub_eq_zero hb (p i) hj) (inner_planeProj_sub_eq_zero hb (p i) hk)
    (inner_planeProj_sub_eq_zero hb (p i) (planeProj_mem_affinePlane hb c (p m)))
    (inner_planeProj_sub_eq_zero hb (p i) (planeProj_mem_affinePlane hb c (p n))) hdecomp
  refine ⟨lam_m, lam_n, hm, hn, hμsum, ?_, hdisp.2⟩
  calc
    μ 0 • (planeReflectConfig b c p j - planeReflectConfig b c p i) +
        μ 1 • (planeReflectConfig b c p k - planeReflectConfig b c p i) +
        μ 2 • (planeReflectConfig b c p m - planeReflectConfig b c p i) +
        μ 3 • (planeReflectConfig b c p n - planeReflectConfig b c p i)
      = -(μ 0 + μ 1 + (1 + lam_m) * μ 2 + (1 + lam_n) * μ 3) • e_iI +
          μ 0 • (p j - planeProj b c (p i)) + μ 1 • (p k - planeProj b c (p i)) +
          μ 2 • (planeProj b c (p m) - planeProj b c (p i)) +
          μ 3 • (planeProj b c (p n) - planeProj b c (p i)) := by
          simp only [planeReflectConfig_apply, planeReflect_eq_self_of_mem hj,
            planeReflect_eq_self_of_mem hk, planeReflect_eq_two_smul_planeProj_sub]
          have hpm : 2 • planeProj b c (p m) - p m - (2 • planeProj b c (p i) - p i) =
              -e_iI + (planeProj b c (p m) - planeProj b c (p i)) - lam_m • e_iI := by
            rw [← hm]
            simp only [e_iI]
            module
          have hpn : 2 • planeProj b c (p n) - p n - (2 • planeProj b c (p i) - p i) =
              -e_iI + (planeProj b c (p n) - planeProj b c (p i)) - lam_n • e_iI := by
            rw [← hn]
            simp only [e_iI]
            module
          rw [hpm, hpn]
          simp only [e_iI]
          module
    _ = 0 := hneg

/-- Appendix A Case (iv): four free nodes `i, m, n, r` (`p i ∉ affinePlane b c`) and one anchor
node `j ∈ affinePlane b c`. -/
theorem case4_planeReflect (hb : b ≠ 0) {p : V → EuclideanSpace ℝ (Fin 3)} {i j m n r : V}
    {μ : Fin 4 → ℝ} (hi : p i ∉ affinePlane b c) (hj : p j ∈ affinePlane b c)
    (hdisp : IsDispConstraint p i j m n r μ) :
    let e_iI := planeProj b c (p i) - p i
    ∃ lam_m lam_n lam_r : ℝ,
      p m - planeProj b c (p m) = lam_m • e_iI ∧
      p n - planeProj b c (p n) = lam_n • e_iI ∧
      p r - planeProj b c (p r) = lam_r • e_iI ∧
      μ 0 + (1 + lam_m) * μ 1 + (1 + lam_n) * μ 2 + (1 + lam_r) * μ 3 = 0 ∧
      IsDispConstraint (planeReflectConfig b c p) i j m n r μ := by
  intro e_iI
  have he : e_iI ≠ 0 := planeProj_sub_ne_zero_of_not_mem hb hi
  obtain ⟨lam_m, hm⟩ := planeReflect_ratio_eq hb (y := p m) hi
  obtain ⟨lam_n, hn⟩ := planeReflect_ratio_eq hb (y := p n) hi
  obtain ⟨lam_r, hr⟩ := planeReflect_ratio_eq hb (y := p r) hi
  have hdecomp : (μ 0 + (1 + lam_m) * μ 1 + (1 + lam_n) * μ 2 + (1 + lam_r) * μ 3) • e_iI +
      μ 0 • (p j - planeProj b c (p i)) +
      μ 1 • (planeProj b c (p m) - planeProj b c (p i)) +
      μ 2 • (planeProj b c (p n) - planeProj b c (p i)) +
      μ 3 • (planeProj b c (p r) - planeProj b c (p i)) = 0 := by
    calc
      _ = μ 0 • (p j - p i) +
            μ 1 • (e_iI + (planeProj b c (p m) - planeProj b c (p i)) + lam_m • e_iI) +
            μ 2 • (e_iI + (planeProj b c (p n) - planeProj b c (p i)) + lam_n • e_iI) +
            μ 3 • (e_iI + (planeProj b c (p r) - planeProj b c (p i)) + lam_r • e_iI) := by
          module
      _ = μ 0 • (p j - p i) + μ 1 • (p m - p i) + μ 2 • (p n - p i) + μ 3 • (p r - p i) := by
          rw [← hm, ← hn, ← hr]
          simp only [e_iI]
          module
      _ = 0 := hdisp.1
  obtain ⟨hμsum, hneg⟩ := planeReflect_coeff_zero_of_orth he
    (inner_planeProj_sub_eq_zero hb (p i) hj)
    (inner_planeProj_sub_eq_zero hb (p i) (planeProj_mem_affinePlane hb c (p m)))
    (inner_planeProj_sub_eq_zero hb (p i) (planeProj_mem_affinePlane hb c (p n)))
    (inner_planeProj_sub_eq_zero hb (p i) (planeProj_mem_affinePlane hb c (p r))) hdecomp
  refine ⟨lam_m, lam_n, lam_r, hm, hn, hr, hμsum, ?_, hdisp.2⟩
  calc
    μ 0 • (planeReflectConfig b c p j - planeReflectConfig b c p i) +
        μ 1 • (planeReflectConfig b c p m - planeReflectConfig b c p i) +
        μ 2 • (planeReflectConfig b c p n - planeReflectConfig b c p i) +
        μ 3 • (planeReflectConfig b c p r - planeReflectConfig b c p i)
      = -(μ 0 + (1 + lam_m) * μ 1 + (1 + lam_n) * μ 2 + (1 + lam_r) * μ 3) • e_iI +
          μ 0 • (p j - planeProj b c (p i)) +
          μ 1 • (planeProj b c (p m) - planeProj b c (p i)) +
          μ 2 • (planeProj b c (p n) - planeProj b c (p i)) +
          μ 3 • (planeProj b c (p r) - planeProj b c (p i)) := by
          simp only [planeReflectConfig_apply, planeReflect_eq_self_of_mem hj,
            planeReflect_eq_two_smul_planeProj_sub]
          have hpm : 2 • planeProj b c (p m) - p m - (2 • planeProj b c (p i) - p i) =
              -e_iI + (planeProj b c (p m) - planeProj b c (p i)) - lam_m • e_iI := by
            rw [← hm]; simp only [e_iI]; module
          have hpn : 2 • planeProj b c (p n) - p n - (2 • planeProj b c (p i) - p i) =
              -e_iI + (planeProj b c (p n) - planeProj b c (p i)) - lam_n • e_iI := by
            rw [← hn]; simp only [e_iI]; module
          have hpr : 2 • planeProj b c (p r) - p r - (2 • planeProj b c (p i) - p i) =
              -e_iI + (planeProj b c (p r) - planeProj b c (p i)) - lam_r • e_iI := by
            rw [← hr]; simp only [e_iI]; module
          rw [hpm, hpn, hpr]
          simp only [e_iI]
          module
    _ = 0 := hneg

/-- Appendix A Case (v): five free nodes `i, m, n, r, s` (`p i ∉ affinePlane b c`). -/
theorem case5_planeReflect (hb : b ≠ 0) {p : V → EuclideanSpace ℝ (Fin 3)} {i m n r s : V}
    {μ : Fin 4 → ℝ} (hi : p i ∉ affinePlane b c) (hdisp : IsDispConstraint p i m n r s μ) :
    let e_iI := planeProj b c (p i) - p i
    ∃ lam_m lam_n lam_r lam_s : ℝ,
      p m - planeProj b c (p m) = lam_m • e_iI ∧
      p n - planeProj b c (p n) = lam_n • e_iI ∧
      p r - planeProj b c (p r) = lam_r • e_iI ∧
      p s - planeProj b c (p s) = lam_s • e_iI ∧
      (1 + lam_m) * μ 0 + (1 + lam_n) * μ 1 + (1 + lam_r) * μ 2 + (1 + lam_s) * μ 3 = 0 ∧
      IsDispConstraint (planeReflectConfig b c p) i m n r s μ := by
  intro e_iI
  have he : e_iI ≠ 0 := planeProj_sub_ne_zero_of_not_mem hb hi
  obtain ⟨lam_m, hm⟩ := planeReflect_ratio_eq hb (y := p m) hi
  obtain ⟨lam_n, hn⟩ := planeReflect_ratio_eq hb (y := p n) hi
  obtain ⟨lam_r, hr⟩ := planeReflect_ratio_eq hb (y := p r) hi
  obtain ⟨lam_s, hs⟩ := planeReflect_ratio_eq hb (y := p s) hi
  have hdecomp : ((1 + lam_m) * μ 0 + (1 + lam_n) * μ 1 + (1 + lam_r) * μ 2 +
        (1 + lam_s) * μ 3) • e_iI +
      μ 0 • (planeProj b c (p m) - planeProj b c (p i)) +
      μ 1 • (planeProj b c (p n) - planeProj b c (p i)) +
      μ 2 • (planeProj b c (p r) - planeProj b c (p i)) +
      μ 3 • (planeProj b c (p s) - planeProj b c (p i)) = 0 := by
    calc
      _ = μ 0 • (e_iI + (planeProj b c (p m) - planeProj b c (p i)) + lam_m • e_iI) +
            μ 1 • (e_iI + (planeProj b c (p n) - planeProj b c (p i)) + lam_n • e_iI) +
            μ 2 • (e_iI + (planeProj b c (p r) - planeProj b c (p i)) + lam_r • e_iI) +
            μ 3 • (e_iI + (planeProj b c (p s) - planeProj b c (p i)) + lam_s • e_iI) := by
          module
      _ = μ 0 • (p m - p i) + μ 1 • (p n - p i) + μ 2 • (p r - p i) + μ 3 • (p s - p i) := by
          rw [← hm, ← hn, ← hr, ← hs]
          simp only [e_iI]
          module
      _ = 0 := hdisp.1
  obtain ⟨hμsum, hneg⟩ := planeReflect_coeff_zero_of_orth he
    (inner_planeProj_sub_eq_zero hb (p i) (planeProj_mem_affinePlane hb c (p m)))
    (inner_planeProj_sub_eq_zero hb (p i) (planeProj_mem_affinePlane hb c (p n)))
    (inner_planeProj_sub_eq_zero hb (p i) (planeProj_mem_affinePlane hb c (p r)))
    (inner_planeProj_sub_eq_zero hb (p i) (planeProj_mem_affinePlane hb c (p s))) hdecomp
  refine ⟨lam_m, lam_n, lam_r, lam_s, hm, hn, hr, hs, hμsum, ?_, hdisp.2⟩
  calc
    μ 0 • (planeReflectConfig b c p m - planeReflectConfig b c p i) +
        μ 1 • (planeReflectConfig b c p n - planeReflectConfig b c p i) +
        μ 2 • (planeReflectConfig b c p r - planeReflectConfig b c p i) +
        μ 3 • (planeReflectConfig b c p s - planeReflectConfig b c p i)
      = -((1 + lam_m) * μ 0 + (1 + lam_n) * μ 1 + (1 + lam_r) * μ 2 +
          (1 + lam_s) * μ 3) • e_iI +
          μ 0 • (planeProj b c (p m) - planeProj b c (p i)) +
          μ 1 • (planeProj b c (p n) - planeProj b c (p i)) +
          μ 2 • (planeProj b c (p r) - planeProj b c (p i)) +
          μ 3 • (planeProj b c (p s) - planeProj b c (p i)) := by
          simp only [planeReflectConfig_apply, planeReflect_eq_two_smul_planeProj_sub]
          have hpm : 2 • planeProj b c (p m) - p m - (2 • planeProj b c (p i) - p i) =
              -e_iI + (planeProj b c (p m) - planeProj b c (p i)) - lam_m • e_iI := by
            rw [← hm]; simp only [e_iI]; module
          have hpn : 2 • planeProj b c (p n) - p n - (2 • planeProj b c (p i) - p i) =
              -e_iI + (planeProj b c (p n) - planeProj b c (p i)) - lam_n • e_iI := by
            rw [← hn]; simp only [e_iI]; module
          have hpr : 2 • planeProj b c (p r) - p r - (2 • planeProj b c (p i) - p i) =
              -e_iI + (planeProj b c (p r) - planeProj b c (p i)) - lam_r • e_iI := by
            rw [← hr]; simp only [e_iI]; module
          have hps : 2 • planeProj b c (p s) - p s - (2 • planeProj b c (p i) - p i) =
              -e_iI + (planeProj b c (p s) - planeProj b c (p i)) - lam_s • e_iI := by
            rw [← hs]; simp only [e_iI]; module
          rw [hpm, hpn, hpr, hps]
          simp only [e_iI]
          module
    _ = 0 := hneg

end AppendixACases

/-- `dispVecEval` commutes with `planeReflectConfig b c`. -/
theorem dispVecEval_planeReflectConfig {V : Type*} (b : EuclideanSpace ℝ (Fin 3)) (c : ℝ)
    (μ : Fin 4 → ℝ) (p : V → EuclideanSpace ℝ (Fin 3)) (t : V × V × V × V × V) :
    dispVecEval μ (planeReflectConfig b c p) t =
      (ℝ ∙ b)ᗮ.reflection (dispVecEval μ p t) := by
  simp only [dispVecEval_def, planeReflectConfig_apply, planeReflect_sub_eq_reflection,
    map_add, map_smul]

/-- Every 3-D displacement constraint is preserved under `planeReflectConfig b c`. -/
theorem isDispConstraint_planeReflect {V : Type*} (b : EuclideanSpace ℝ (Fin 3)) (c : ℝ)
    {p : V → EuclideanSpace ℝ (Fin 3)} {i j k h l : V} {μ : Fin 4 → ℝ}
    (hp : IsDispConstraint p i j k h l μ) :
    IsDispConstraint (planeReflectConfig b c p) i j k h l μ := by
  rw [isDispConstraint_iff] at hp ⊢
  refine ⟨?_, hp.2⟩
  change dispVecEval μ (planeReflectConfig b c p) (i, j, k, h, l) = 0
  rw [dispVecEval_planeReflectConfig, show dispVecEval μ p (i, j, k, h, l) = 0 from hp.1,
    map_zero]

/-- Plane reflection preserves the zero set of `dispFun G μ`. -/
theorem dispFun_planeReflect_eq_zero {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (μ : V × V × V × V × V → Fin 4 → ℝ)
    (b : EuclideanSpace ℝ (Fin 3)) (c : ℝ) {p : V → EuclideanSpace ℝ (Fin 3)}
    (hp : dispFun G μ p = 0) :
    dispFun G μ (planeReflectConfig b c p) = 0 := by
  rw [dispFun_def, dispFunOn_eq_zero_iff] at hp ⊢
  intro t ht
  rw [dispVecEval_planeReflectConfig, hp t ht, map_zero]

/-- If all anchors lie in `affinePlane b c` and `dispFun G μ p = 0`, then
`planeReflectConfig b c p - p` lies in `ker (anchorRigidityMap G w μ isAnchor p)` and vanishes on
all anchors. -/
theorem mem_ker_anchorRigidityMap_planeReflect_sub {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V × V × V → ℝ × ℝ)
    (μ : V × V × V × V × V → Fin 4 → ℝ) (isAnchor : V → Prop) [DecidablePred isAnchor]
    (b : EuclideanSpace ℝ (Fin 3)) (c : ℝ) {p : V → EuclideanSpace ℝ (Fin 3)}
    (hanc : ∀ v, isAnchor v → p v ∈ affinePlane b c) (hp : dispFun G μ p = 0) :
    planeReflectConfig b c p - p ∈ LinearMap.ker (anchorRigidityMap G w μ isAnchor p) ∧
      ∀ v, isAnchor v → (planeReflectConfig b c p - p) v = 0 := by
  have hanc_zero : ∀ v, isAnchor v → (planeReflectConfig b c p - p) v = 0 := fun v hv => by
    simp [planeReflectConfig_apply, planeReflect_eq_self_of_mem (hanc v hv)]
  refine ⟨LinearMap.mem_ker.mpr ?_, hanc_zero⟩
  have hp' := dispFun_planeReflect_eq_zero G μ b c hp
  ext row
  rcases row with t | ⟨t, a⟩
  · exact anchorRigidityMap_inl_eq_zero_of_anchor_zero G w μ isAnchor p _ hanc_zero t
  · change (dispVecEval (μ t.1) (planeReflectConfig b c p - p) t.1).ofLp a = 0
    have h1 := congrArg (· (t, a)) hp'
    have h2 := congrArg (· (t, a)) hp
    simp only [dispFun_def, dispFunOn_apply, dispVecEval_def, PiLp.zero_apply,
      Pi.sub_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1 h2 ⊢
    linarith

/-- If all anchors lie in `affinePlane b c` (`b ≠ 0`), some vertex lies off `affinePlane b c`,
and `dispFun G μ p = 0`, then `(G, p)` is not localizable. -/
theorem not_isLocalizable_of_anchors_in_affinePlane {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (μ : V × V × V × V × V → Fin 4 → ℝ)
    (isAnchor : V → Prop) {b : EuclideanSpace ℝ (Fin 3)} (hb : b ≠ 0)
    (c : ℝ) {p : V → EuclideanSpace ℝ (Fin 3)} (hanc : ∀ v, isAnchor v → p v ∈ affinePlane b c)
    (hoff : ∃ v, p v ∉ affinePlane b c) (hp : dispFun G μ p = 0) :
    ¬ IsLocalizable G μ isAnchor p := by
  classical
  let w : V × V × V → ℝ × ℝ := fun _ => (0, 0)
  obtain ⟨v₀, hv₀⟩ := hoff
  have ⟨hker, hanc0⟩ := mem_ker_anchorRigidityMap_planeReflect_sub G w μ isAnchor b c hanc hp
  have hne : planeReflectConfig b c p - p ≠ 0 := fun h0 => hv₀ <| by
    have hv := congrArg (fun f => f v₀) h0
    simp only [Pi.sub_apply, planeReflectConfig_apply, Pi.zero_apply, sub_eq_zero] at hv
    exact (planeReflect_eq_self_iff hb c (p v₀)).mp hv
  rw [isLocalizable_iff_forall_anchor_ne_zero_rigidityMap G w μ isAnchor hp]
  push Not
  exact ⟨planeReflectConfig b c p - p, hker, hne, hanc0⟩

/-- Non-localizability with coplanar anchor nodes (including four coplanar anchors): a
non-coplanar network whose anchor positions are coplanar and `dispFun G μ p = 0` is not
localizable. -/
theorem not_isLocalizable_of_coplanar_anchors {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (μ : V × V × V × V × V → Fin 4 → ℝ)
    (isAnchor : V → Prop) {p : V → EuclideanSpace ℝ (Fin 3)}
    (hnoncopl : IsNoncoplanarNetwork p) (hanc_copl : IsCoplanarSet (p '' {v | isAnchor v}))
    (hp : dispFun G μ p = 0) :
    ¬ IsLocalizable G μ isAnchor p := by
  obtain ⟨b, hb, c, hsub⟩ := hanc_copl
  have hoff : ∃ v, p v ∉ affinePlane b c := by
    by_contra h
    push Not at h
    exact hnoncopl ⟨b, hb, c, by rintro _ ⟨v, rfl⟩; exact h v⟩
  exact not_isLocalizable_of_anchors_in_affinePlane G μ isAnchor hb c
    (fun v hv => hsub ⟨v, hv, rfl⟩) hoff hp

/-- Non-localizability with at most three anchor nodes: any non-coplanar network with at most
three anchor nodes and `dispFun G μ p = 0` is not localizable. -/
theorem not_isLocalizable_of_le_three_anchors {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (μ : V × V × V × V × V → Fin 4 → ℝ)
    (isAnchor : V → Prop) [DecidablePred isAnchor] {p : V → EuclideanSpace ℝ (Fin 3)}
    (hnoncopl : IsNoncoplanarNetwork p) (hcard : Fintype.card {v : V // isAnchor v} ≤ 3)
    (hp : dispFun G μ p = 0) :
    ¬ IsLocalizable G μ isAnchor p := by
  have hcopl : IsCoplanarSet (p '' {v | isAnchor v}) := by
    rw [Set.image_eq_range]
    exact isCoplanarSet_of_fintype_card_le_three hcard (fun v : {v : V // isAnchor v} => p v.1)
  exact not_isLocalizable_of_coplanar_anchors G μ isAnchor hnoncopl hcopl hp

/-- Any localizable non-coplanar network with `dispFun G μ p = 0` has at least four
non-coplanar anchor nodes. -/
theorem not_isCoplanar_and_four_le_anchors_of_isLocalizable {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (μ : V × V × V × V × V → Fin 4 → ℝ)
    (isAnchor : V → Prop) [DecidablePred isAnchor] {p : V → EuclideanSpace ℝ (Fin 3)}
    (hnoncopl : IsNoncoplanarNetwork p) (hp : dispFun G μ p = 0)
    (hloc : IsLocalizable G μ isAnchor p) :
    ¬ IsCoplanarSet (p '' {v | isAnchor v}) ∧ 4 ≤ Fintype.card {v : V // isAnchor v} :=
  ⟨fun hcopl => not_isLocalizable_of_coplanar_anchors G μ isAnchor hnoncopl hcopl hp hloc,
   by_contra fun hle =>
     not_isLocalizable_of_le_three_anchors G μ isAnchor hnoncopl (by omega) hp hloc⟩

end PlaneReflectionAndLemma5

/-! ### 3-D Topological Localizability Condition and Counterexample Witness -/

section ThreeDimTopologicalLocalizability

/-- Any trivial infinitesimal motion `δp ∈ trivialMotionSubspace p` vanishing on a non-collinear
subset `S ⊆ {v | isAnchor v}` is identically zero. -/
theorem trivialMotionSubspace_eq_zero_on_anchors_of_not_collinear {V : Type*}
    {isAnchor : V → Prop} {p δp : V → EuclideanSpace ℝ (Fin 3)}
    {S : Set V} (hS : S ⊆ {v | isAnchor v}) (hnc : ¬ Collinear ℝ (p '' S))
    (hmem : δp ∈ trivialMotionSubspace p) (hanc : ∀ v, isAnchor v → δp v = 0) :
    δp = 0 := by
  obtain ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, _, ⟨k, hk, rfl⟩, hnc3⟩ :=
    exists_not_collinear_of_not_collinear hnc
  obtain ⟨s, A, t, hA, hδp⟩ := (mem_trivialMotionSubspace_iff p δp).mp hmem
  have hi0 := hδp i
  have hj0 := hδp j
  have hk0 := hδp k
  rw [hanc i (hS hi)] at hi0
  rw [hanc j (hS hj)] at hj0
  rw [hanc k (hS hk)] at hk0
  have hdiff : ∀ x ∈ ({j, k} : Set V),
      s • (p x - p i) + A.toEuclideanLin (p x - p i) = 0 := fun x hx => by
    have hx0 : s • p x + A.toEuclideanLin (p x) + t = 0 := by
      rcases hx with rfl | rfl <;> [exact hj0.symm; exact hk0.symm]
    rw [smul_sub, map_sub]
    calc
      s • p x - s • p i + (A.toEuclideanLin (p x) - A.toEuclideanLin (p i))
        = (s • p x + A.toEuclideanLin (p x) + t) - (s • p i + A.toEuclideanLin (p i) + t) := by
          abel
      _ = 0 := by rw [hx0, ← hi0, sub_zero]
  have hs0 : s = 0 := by
    have hj_in := congrArg (fun z => ⟪z, p j - p i⟫_ℝ) (hdiff j (by simp))
    have hsk := inner_skewAdjoint_left_add_right hA (p j - p i) (p j - p i)
    have hsk' : ⟪p j - p i, A.toEuclideanLin (p j - p i)⟫_ℝ =
        ⟪A.toEuclideanLin (p j - p i), p j - p i⟫_ℝ := real_inner_comm _ _
    have hsk0 : ⟪A.toEuclideanLin (p j - p i), p j - p i⟫_ℝ = 0 := by linarith
    rw [inner_zero_left, inner_add_left, real_inner_smul_left, hsk0, add_zero,
      real_inner_self_eq_norm_sq] at hj_in
    exact (mul_eq_zero.mp hj_in).resolve_right
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (ne₁₂_of_not_collinear hnc3).symm)))
  have hAj : A.toEuclideanLin (p j - p i) = 0 := by
    have := hdiff j (by simp)
    simpa [hs0] using this
  have hAk : A.toEuclideanLin (p k - p i) = 0 := by
    have := hdiff k (by simp)
    simpa [hs0] using this
  have hlin : LinearIndependent ℝ ![p j - p i, p k - p i] := by
    have haff := (affineIndependent_iff_linearIndependent_vsub ℝ ![p i, p j, p k] 0).mp
      (affineIndependent_iff_not_collinear_set.mpr hnc3)
    convert haff.comp (fun m : Fin 2 => (⟨m.succ, Fin.succ_ne_zero m⟩ : {x : Fin 3 // x ≠ 0}))
      (fun _ _ h => Fin.succ_inj.mp (congrArg Subtype.val h)) using 1
    ext m
    fin_cases m <;> rfl
  have hA0 := skewAdjoint_eq_zero_of_apply_two_noncollinear hA hlin hAj hAk
  have ht0 : t = 0 := by
    simpa [hs0, hA0] using hi0.symm
  ext v a
  simp [hδp v, hs0, hA0, ht0]

/-- Any trivial infinitesimal motion `δp ∈ trivialMotionSubspace p` vanishing on a non-coplanar
anchor subset `S ⊆ {v | isAnchor v}` is identically zero. -/
theorem trivialMotionSubspace_eq_zero_on_anchors_of_not_coplanar {V : Type*}
    {isAnchor : V → Prop} {p δp : V → EuclideanSpace ℝ (Fin 3)}
    {S : Set V} (hS : S ⊆ {v | isAnchor v}) (hnoncopl : ¬ IsCoplanarSet (p '' S))
    (hmem : δp ∈ trivialMotionSubspace p) (hanc : ∀ v, isAnchor v → δp v = 0) :
    δp = 0 :=
  trivialMotionSubspace_eq_zero_on_anchors_of_not_collinear hS
    (fun hcol => hnoncopl (isCoplanarSet_of_collinear hcol)) hmem hanc

/-- Topological condition for 3-D network localizability: if the anchor nodes are non-coplanar
and `(G, p)` is infinitesimally anchor-angle-displacement rigid (the Section III.C anchor-angle
convention for `R(p)`), then `(G, p)` is localizable and `infoFF` is nonsingular and positive
definite. -/
theorem isLocalizable_of_noncoplanar_four_anchors {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V × V × V → ℝ × ℝ)
    (μ : V × V × V × V × V → Fin 4 → ℝ) (isAnchor : V → Prop) [DecidablePred isAnchor]
    {p : V → EuclideanSpace ℝ (Fin 3)} (hnoncopl : ¬ IsCoplanarSet (p '' {v | isAnchor v}))
    (hrig : IsInfinitesimallyAnchorAngleDispRigid G w μ isAnchor p) :
    IsLocalizable G μ isAnchor p ∧ IsUnit (infoFF G w μ isAnchor p) ∧
      (infoFF G w μ isAnchor p).PosDef := by
  have hp_anch := anchorAngleDispFun_eq_zero_of_isInfinitesimallyAnchorAngleDispRigid G hrig
  rw [anchorAngleDispFun_def, angleDispFunOn_eq_zero_iff] at hp_anch
  have hp_disp : dispFun G μ p = 0 := hp_anch.2
  have hloc : IsLocalizable G μ isAnchor p := by
    rw [isLocalizable_iff_forall_anchor_ne_zero_rigidityMap G w μ isAnchor hp_disp]
    intro δp hker hne
    by_contra hanc
    push Not at hanc
    rw [hrig.1] at hker
    exact hne (trivialMotionSubspace_eq_zero_on_anchors_of_not_coplanar (Set.Subset.refl _)
      hnoncopl hker hanc)
  have hunit := (isLocalizable_iff_isUnit_infoFF G w μ isAnchor hp_disp).mp hloc
  exact ⟨hloc, hunit, infoFF_posDef_of_isUnit G w μ isAnchor p hunit⟩

/-- Boolean adjacency predicate for the 5-node Remark 7 witness graph. -/
def remark7GraphAdj (u v : Fin 5) : Bool :=
  u != v &&
  ((u == 4 || v == 4) ||
   (u == 0 && (v == 1 || v == 3)) || (v == 0 && (u == 1 || u == 3)) ||
   (u == 1 && v == 2) || (v == 1 && u == 2) ||
   (u == 2 && v == 3) || (v == 2 && u == 3))

/-- Five-node graph witnessing Remark 7: anchors `{0, 1, 2, 3}` form a 4-cycle and free node
`4` is adjacent to all four anchors. -/
def remark7Graph : SimpleGraph (Fin 5) where
  Adj u v := remark7GraphAdj u v = true
  symm := ⟨fun u v h => by revert u v h; decide⟩
  loopless := ⟨fun u h => by revert u h; decide⟩

/-- Decidability of adjacency in `remark7Graph`. -/
instance instDecidableRelRemark7GraphAdj : DecidableRel remark7Graph.Adj :=
  fun u v => inferInstanceAs (Decidable (remark7GraphAdj u v = true))

/-- Anchor predicate for the Remark 7 witness (`{0, 1, 2, 3}` anchors, `4` free). -/
def remark7Anchors (v : Fin 5) : Prop :=
  v.val < 4

/-- Decidability of `remark7Anchors`. -/
instance instDecidablePredRemark7Anchors : DecidablePred remark7Anchors :=
  fun v => inferInstanceAs (Decidable (v.val < 4))

/-- Five-node configuration for the Remark 7 witness: non-coplanar tetrahedron anchors and
barycenter free node. -/
noncomputable def remark7Points : Fin 5 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![0, 0, 0]
  | 1 => WithLp.toLp 2 ![4, 0, 0]
  | 2 => WithLp.toLp 2 ![0, 4, 0]
  | 3 => WithLp.toLp 2 ![0, 0, 4]
  | 4 => WithLp.toLp 2 ![1, 1, 1]

private lemma two_le_card_of_mem_of_ne {α : Type*} {s : Finset α} {a b : α}
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) : 2 ≤ s.card := by
  classical
  have hsub : ({a, b} : Finset α) ⊆ s :=
    Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
  simpa [Finset.card_pair hab] using Finset.card_le_card hsub

private lemma four_le_card_of_mem {α : Type*} {s : Finset α} {a b c d : α}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    4 ≤ s.card := by
  classical
  have hsub : ({a, b, c, d} : Finset α) ⊆ s := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hcard : ({a, b, c, d} : Finset α).card = 4 := by
    simp [Finset.card_insert_of_notMem, hab, hac, had, hbc, hbd, hcd]
  exact hcard ▸ Finset.card_le_card hsub

/-- Remark 7 witness: a 5-node 3-D network satisfying `IsThreeDimLocNetworkAssump`, with four
non-coplanar anchors and `dispFun = 0`, that is `IsLocalizable` (and `infoFF` is `PosDef`) yet
not `IsInfinitesimallyAnchorAngleDispRigid`. -/
theorem remark7_localizable_not_infinitesimallyRigid :
    let w : Fin 5 × Fin 5 × Fin 5 → ℝ × ℝ := fun _ => (0, 0)
    let μ : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5 → Fin 4 → ℝ := fun _ => ![1, 1, 1, 1]
    IsThreeDimLocNetworkAssump remark7Graph remark7Anchors remark7Points ∧
      ¬ IsCoplanarSet (remark7Points '' {v | remark7Anchors v}) ∧
      dispFun remark7Graph μ remark7Points = 0 ∧
      IsLocalizable remark7Graph μ remark7Anchors remark7Points ∧
      ¬ IsInfinitesimallyAnchorAngleDispRigid remark7Graph w μ remark7Anchors remark7Points := by
  intro w μ
  have hassump : IsThreeDimLocNetworkAssump remark7Graph remark7Anchors remark7Points := by
    refine ⟨fun u v h => ?_, ?_, ?_⟩
    · have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
      have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h
      have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
      fin_cases u <;> fin_cases v <;>
        simp only [remark7Points, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] at h0 h1 h2 <;>
        first | rfl | (norm_num at h0; done) | (norm_num at h1; done) | norm_num at h2
    · intro i hi
      fin_cases i
      · exact two_le_card_of_mem_of_ne (a := 1) (b := 3)
          (Finset.mem_filter.mpr ⟨(remark7Graph.mem_neighborFinset 0 1).mpr (by decide), by decide⟩)
          (Finset.mem_filter.mpr ⟨(remark7Graph.mem_neighborFinset 0 3).mpr (by decide), by decide⟩)
          (by decide)
      · exact two_le_card_of_mem_of_ne (a := 0) (b := 2)
          (Finset.mem_filter.mpr ⟨(remark7Graph.mem_neighborFinset 1 0).mpr (by decide), by decide⟩)
          (Finset.mem_filter.mpr ⟨(remark7Graph.mem_neighborFinset 1 2).mpr (by decide), by decide⟩)
          (by decide)
      · exact two_le_card_of_mem_of_ne (a := 1) (b := 3)
          (Finset.mem_filter.mpr ⟨(remark7Graph.mem_neighborFinset 2 1).mpr (by decide), by decide⟩)
          (Finset.mem_filter.mpr ⟨(remark7Graph.mem_neighborFinset 2 3).mpr (by decide), by decide⟩)
          (by decide)
      · exact two_le_card_of_mem_of_ne (a := 0) (b := 2)
          (Finset.mem_filter.mpr ⟨(remark7Graph.mem_neighborFinset 3 0).mpr (by decide), by decide⟩)
          (Finset.mem_filter.mpr ⟨(remark7Graph.mem_neighborFinset 3 2).mpr (by decide), by decide⟩)
          (by decide)
      · exact absurd hi (by decide)
    · intro i hi
      fin_cases i
      · exact absurd (by decide : remark7Anchors 0) hi
      · exact absurd (by decide : remark7Anchors 1) hi
      · exact absurd (by decide : remark7Anchors 2) hi
      · exact absurd (by decide : remark7Anchors 3) hi
      · rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact four_le_card_of_mem (a := 0) (b := 1) (c := 2) (d := 3)
          ((remark7Graph.mem_neighborFinset 4 0).mpr (by decide))
          ((remark7Graph.mem_neighborFinset 4 1).mpr (by decide))
          ((remark7Graph.mem_neighborFinset 4 2).mpr (by decide))
          ((remark7Graph.mem_neighborFinset 4 3).mpr (by decide))
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hnoncopl : ¬ IsCoplanarSet (remark7Points '' {v | remark7Anchors v}) := by
    rintro ⟨b, hb, c, hsub⟩
    have hm : ∀ v : Fin 4, remark7Points v.castSucc ∈ affinePlane b c := fun v =>
      hsub ⟨v.castSucc, by fin_cases v <;> simp [remark7Anchors], rfl⟩
    have h0 : ⟪remark7Points 0, b⟫_ℝ = c := (mem_affinePlane b c _).mp (hm 0)
    have h1 : ⟪remark7Points 1, b⟫_ℝ = c := (mem_affinePlane b c _).mp (hm 1)
    have h2 : ⟪remark7Points 2, b⟫_ℝ = c := (mem_affinePlane b c _).mp (hm 2)
    have h3 : ⟪remark7Points 3, b⟫_ℝ = c := (mem_affinePlane b c _).mp (hm 3)
    simp only [remark7Points, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      at h0 h1 h2 h3
    apply hb
    ext idx
    fin_cases idx <;> simp <;> linarith
  have hdisp_tuples : dispTupleFinset remark7Graph = {(4, 0, 1, 2, 3)} := by
    ext ⟨i, j, k, h, l⟩
    simp only [mem_dispTupleFinset, Finset.mem_singleton, Prod.mk.injEq]
    decide +revert
  have hdisp0 : dispFun remark7Graph μ remark7Points = 0 := by
    rw [dispFun_def, dispFunOn_eq_zero_iff, hdisp_tuples]
    intro t ht
    rw [Finset.mem_singleton] at ht
    subst ht
    ext a
    fin_cases a <;> simp [dispVecEval_def, μ, remark7Points] <;> norm_num
  have hloc : IsLocalizable remark7Graph μ remark7Anchors remark7Points := by
    rw [isLocalizable_iff_eq_of_sol _ _ hdisp0]
    intro pHat ⟨hp_disp, hp_anc⟩
    rw [dispFun_def, dispFunOn_eq_zero_iff, hdisp_tuples] at hp_disp
    have h4 := hp_disp (4, 0, 1, 2, 3) (Finset.mem_singleton.mpr rfl)
    have ha0 := hp_anc 0 (by simp [remark7Anchors])
    have ha1 := hp_anc 1 (by simp [remark7Anchors])
    have ha2 := hp_anc 2 (by simp [remark7Anchors])
    have ha3 := hp_anc 3 (by simp [remark7Anchors])
    ext v a
    fin_cases v
    · exact congrArg (· a) ha0
    · exact congrArg (· a) ha1
    · exact congrArg (· a) ha2
    · exact congrArg (· a) ha3
    · have hc := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x a) h4
      simp only [dispVecEval_def, μ, ha0, ha1, ha2, ha3, PiLp.add_apply, PiLp.smul_apply,
        PiLp.sub_apply, smul_eq_mul, PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at hc
      fin_cases a <;> simp [remark7Points, WithLp.ofLp_toLp] at hc ⊢ <;> linarith
  have hnotrig :
      ¬ IsInfinitesimallyAnchorAngleDispRigid remark7Graph w μ remark7Anchors remark7Points := by
    intro ⟨_, hdim7⟩
    have hang_empty : anchorAngleTripleFinset remark7Graph remark7Anchors = ∅ := by
      ext ⟨i, j, k⟩
      simp only [mem_anchorAngleTripleFinset, mem_angleTripleFinset, Finset.notMem_empty,
        iff_false]
      decide +revert
    have hrk := LinearMap.finrank_range_add_finrank_ker
      (anchorRigidityMap remark7Graph w μ remark7Anchors remark7Points)
    have hcodom : Module.finrank ℝ (EuclideanSpace ℝ (↥(anchorAngleTripleFinset remark7Graph
        remark7Anchors) ⊕ ↥(dispTupleFinset remark7Graph) × Fin 3)) ≤ 3 := by
      rw [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
        hang_empty, hdisp_tuples]
      simp
    have hrange := (Submodule.finrank_le
      (LinearMap.range (anchorRigidityMap remark7Graph w μ remark7Anchors remark7Points))).trans
      hcodom
    rw [finrank_configSpace, Fintype.card_fin, hdim7] at hrk
    omega
  exact ⟨hassump, hnoncopl, hdisp0, hloc, hnotrig⟩

end ThreeDimTopologicalLocalizability

end Papers.arxiv_2312_11888
