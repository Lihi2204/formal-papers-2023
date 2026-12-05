module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Efe A. Ok, "Monotonic Extensions of
   Lipschitz Maps", arXiv:2305.00511 (v1), https://arxiv.org/abs/2305.00511v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.AtsujiSpace
public import Papers.arxiv_2305_00511.Defs

import Mathlib.Topology.UrysohnsLemma
import Papers.arxiv_2305_00511.LipschitzExtension
import Papers.arxiv_2305_00511.Nachbin
import Papers.arxiv_2305_00511.UniformExtension

/-!
# The Monotone Uniform Extension Property and UC-Spaces (Atsuji Spaces)

This module formalizes Section 5.2 and Footnote 3 of `arXiv:2305.00511v1`: the monotone uniform
extension property, its validity on radial and finite metric posets, a three-point witness
separating it from the monotone Lipschitz extension property (including a compact increasing subset
blocking monotone `1`-Lipschitz extension), UC-spaces (Atsuji spaces, reusing
`Metric.IsAtsujiSpace`) together with their Lebesgue-number and disjoint-closed-separation
characterizations, a non-compact normally ordered UC metric poset counterexample to global
closed-subset monotone uniform extension, and sharp repaired extension theorems under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2305_00511.HasMonotoneUniformExtensionProperty`,
  `Papers.arxiv_2305_00511.IsRadial.hasMonotoneUniformExtensionProperty`,
  `Papers.arxiv_2305_00511.hasMonotoneUniformExtensionProperty_of_finite`,
  `Papers.arxiv_2305_00511.FiniteNonRadialPoset`,
  `Papers.arxiv_2305_00511.hasMonotoneUniformExtensionProperty_finiteNonRadialPoset`,
  `not_hasMonotoneLipschitzExtensionProperty_finiteNonRadialPoset`,
  `exists_isCompact_isIncreasingSet_no_monotone_one_lipschitz_extension_finiteNonRadialPoset`:
  the monotone uniform extension property and a finite metric poset witness separating it from the
  monotone Lipschitz extension property.
* `Papers.arxiv_2305_00511.IsUCSpace`,
  `Papers.arxiv_2305_00511.isUCSpace_of_compactSpace`,
  `Papers.arxiv_2305_00511.HasLebesgueNumberForOpenCovers`,
  `Papers.arxiv_2305_00511.IsUCSpace.pos_infDist_of_disjoint_isClosed`,
  `Papers.arxiv_2305_00511.isUCSpace_iff_disjoint_isClosed_separated`,
  `Papers.arxiv_2305_00511.hasLebesgueNumberForOpenCovers_iff_disjoint_isClosed_separated`,
  `Papers.arxiv_2305_00511.isUCSpace_iff_hasLebesgueNumberForOpenCovers`,
  `Papers.arxiv_2305_00511.isUCSpace_tfae`:
  UC-spaces (reusing `Metric.IsAtsujiSpace`) and their three-way characterization via open-cover
  Lebesgue numbers and positive uniform distance between nonempty disjoint closed subsets.
* `Papers.arxiv_2305_00511.ucCounterexampleSet`,
  `Papers.arxiv_2305_00511.UCCounterexamplePoset`,
  `Papers.arxiv_2305_00511.isMetricPoset_ucCounterexamplePoset`,
  `Papers.arxiv_2305_00511.isUCSpace_ucCounterexamplePoset`,
  `Papers.arxiv_2305_00511.isNormallyOrderedSpace_ucCounterexamplePoset`,
  `Papers.arxiv_2305_00511.isNormallyOrderedPoset_ucCounterexamplePoset`,
  `Papers.arxiv_2305_00511.not_hasMonotoneUniformExtensionProperty_ucCounterexamplePoset`:
  non-compact normally ordered UC metric poset counterexample to global closed-subset monotone
  uniform extension.
* `Papers.arxiv_2305_00511.exists_monotone_uniformContinuous_extension_of_isUCSpace_isCompact`,
  `Papers.arxiv_2305_00511.hasMonotoneUniformExtensionProperty_of_isUCSpace_closed_closures`,
  `Papers.arxiv_2305_00511.hasMonotoneUniformExtensionProperty_of_compactSpace`,
  `Papers.arxiv_2305_00511.hasMonotoneUniformExtensionProperty_of_discreteTopology_isUCSpace`:
  sharp monotone uniform extension results on normally ordered UC-spaces.

## Source correspondence

* `arXiv:2305.00511v1`, Section 3 (lines 453–459):
  `exists_isCompact_isIncreasingSet_no_monotone_one_lipschitz_extension_finiteNonRadialPoset`.
* `arXiv:2305.00511v1`, Section 5.2 and Footnote 3 (lines 1046–1083):
  `HasMonotoneUniformExtensionProperty`, `IsRadial.hasMonotoneUniformExtensionProperty`,
  `hasMonotoneUniformExtensionProperty_of_finite`, `FiniteNonRadialPoset`, `IsUCSpace`,
  `HasLebesgueNumberForOpenCovers`, `isUCSpace_iff_disjoint_isClosed_separated`,
  `hasLebesgueNumberForOpenCovers_iff_disjoint_isClosed_separated`,
  `isUCSpace_iff_hasLebesgueNumberForOpenCovers`, `isUCSpace_tfae`, `UCCounterexamplePoset`,
  `not_hasMonotoneUniformExtensionProperty_ucCounterexamplePoset`,
  `exists_monotone_uniformContinuous_extension_of_isUCSpace_isCompact`,
  `hasMonotoneUniformExtensionProperty_of_isUCSpace_closed_closures`.

## Formalization Notes

* In `arXiv:2305.00511v1`, Section 5.2 (lines 1060–1076), it is stated as an immediate application
  of Nachbin's extension theorem that any metric poset `(X, d, ≽)` whose underlying metric space is
  a UC-space has the monotone uniform extension property whenever it is normally ordered. Nachbin's
  extension theorem applies to compact subsets `S ⊆ X`, whereas the monotone uniform extension
  property (`HasMonotoneUniformExtensionProperty`) quantifies over all closed subsets `S ⊆ X`. A
  non-compact UC-space can contain an infinite uniformly discrete closed subset whose decreasing or
  increasing closure fails to be closed in `X`, preventing even a continuous monotone extension.
  Concretely, `UCCounterexamplePoset` (`{0} ∪ {1 / (n + 1) : n ∈ ℕ} ∪ {n + 2 : n ∈ ℕ} ⊆ ℝ` with
  Euclidean metric and order `1 / (n + 1) ≤ n + 2`) is a normally ordered metric poset
  (`isNormallyOrderedPoset_ucCounterexamplePoset`) and a UC-space
  (`isUCSpace_ucCounterexamplePoset`), yet on the closed subset `S = {0} ∪ {n + 2 : n ∈ ℕ}` the
  `{0, 1}`-valued `1`-Lipschitz monotone map sending `0 ↦ 1` and `n + 2 ↦ 0` admits no continuous
  monotone extension to `X` (`not_hasMonotoneUniformExtensionProperty_ucCounterexamplePoset`),
  since any monotone extension satisfies `F(1 / (n + 1)) ≤ F(n + 2) = 0` while continuity at `0`
  requires `F(1 / (n + 1)) → F(0) = 1`. The conclusion holds for compact subsets `S`
  (`exists_monotone_uniformContinuous_extension_of_isUCSpace_isCompact`) and holds for all closed
  subsets `S` whenever decreasing and increasing closures of closed sets in `X` are closed
  (`hasMonotoneUniformExtensionProperty_of_isUCSpace_closed_closures`), in particular on compact or
  discrete normally ordered UC metric posets.
-/

public section

namespace Papers.arxiv_2305_00511

open scoped NNReal ENNReal

/-! ### 1. The Monotone Uniform Extension Property and Finite Metric Posets -/

section MonotoneUniformExtensionProperty

/-- A partially ordered metric space `X` has the monotone uniform extension property if for every
closed subset `S ⊆ X` and every monotone, bounded, uniformly continuous map `f : S → ℝ`, there
exists a monotone uniformly continuous map `F : X → ℝ` extending `f`. -/
def HasMonotoneUniformExtensionProperty (X : Type*) [MetricSpace X] [PartialOrder X] : Prop :=
  ∀ (S : Set X), IsClosed S → ∀ f : S → ℝ,
    Monotone f → Bornology.IsBounded (Set.range f) → UniformContinuous f →
      ∃ F : X → ℝ, Monotone F ∧ UniformContinuous F ∧ ∀ s : S, F s = f s

/-- Unfolding characterization of `HasMonotoneUniformExtensionProperty`. -/
theorem hasMonotoneUniformExtensionProperty_def (X : Type*) [MetricSpace X] [PartialOrder X] :
    HasMonotoneUniformExtensionProperty X ↔
      ∀ (S : Set X), IsClosed S → ∀ f : S → ℝ,
        Monotone f → Bornology.IsBounded (Set.range f) → UniformContinuous f →
          ∃ F : X → ℝ, Monotone F ∧ UniformContinuous F ∧ ∀ s : S, F s = f s :=
  Iff.rfl

/-- Every radial partially ordered metric space has the monotone uniform extension property. -/
theorem IsRadial.hasMonotoneUniformExtensionProperty {X : Type*} [MetricSpace X] [PartialOrder X]
    (hX : IsRadial X) : HasMonotoneUniformExtensionProperty X :=
  fun _ _ _ hf_mono hf_bdd hf_uc ↦
    exists_monotone_uniformContinuous_extension_of_isBounded hX hf_mono hf_bdd hf_uc

private theorem exists_monotone_bounded_extension_preorder {X : Type*} [Preorder X] {S : Set X}
    {f : S → ℝ} (hf_mono : Monotone f) (hf_bdd : Bornology.IsBounded (Set.range f)) :
    ∃ F : X → ℝ, Monotone F ∧ ∀ s : S, F s = f s := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨_, _⟩
  · exact ⟨fun _ ↦ 0, monotone_const, fun s ↦ s.2.elim⟩
  · let m : ℝ := sInf (Set.range f)
    let L : X → Set S := fun x ↦ {s : S | (s : X) ≤ x}
    let F : X → ℝ := fun x ↦ if (L x).Nonempty then sSup (f '' L x) else m
    have hL_bdd : ∀ x : X, BddAbove (f '' L x) :=
      fun x ↦ hf_bdd.bddAbove.mono (Set.image_subset_range f (L x))
    have hm_le : ∀ s : S, m ≤ f s := fun s ↦ csInf_le hf_bdd.bddBelow ⟨s, rfl⟩
    refine ⟨F, ?_, ?_⟩
    · intro x y hxy
      have hSub : L x ⊆ L y := fun s hs ↦ hs.trans hxy
      by_cases hx : (L x).Nonempty
      · have hy : (L y).Nonempty := hx.mono hSub
        dsimp [F]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h, ite_eq_left_iff.mpr fun h ↦ absurd hy h]
        exact csSup_le_csSup (hL_bdd y) (hx.image f) (Set.image_mono hSub)
      · dsimp [F]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx]
        by_cases hy : (L y).Nonempty
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h]
          obtain ⟨s, hs⟩ := hy
          exact (hm_le s).trans (le_csSup (hL_bdd y) ⟨s, hs, rfl⟩)
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy]
    · intro s
      have hsL : s ∈ L s := le_rfl
      have hne : (L s).Nonempty := ⟨s, hsL⟩
      dsimp [F]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hne h]
      refine le_antisymm ?_ (le_csSup (hL_bdd s) ⟨s, hsL, rfl⟩)
      refine csSup_le (hne.image f) ?_
      rintro _ ⟨z, hz, rfl⟩
      exact hf_mono hz

private theorem discreteTopology_of_finite (X : Type*) [MetricSpace X] [Finite X] :
    DiscreteTopology X :=
  discreteTopology_iff_forall_isOpen.mpr fun A ↦
    compl_compl A ▸ (Set.toFinite Aᶜ).isClosed.isOpen_compl

/-- Every finite partially ordered metric space has the monotone uniform extension property. -/
theorem hasMonotoneUniformExtensionProperty_of_finite (X : Type*) [MetricSpace X] [PartialOrder X]
    [Finite X] : HasMonotoneUniformExtensionProperty X := by
  intro _ _ _ hf_mono hf_bdd _
  obtain ⟨F, hF_mono, hF_eq⟩ := exists_monotone_bounded_extension_preorder hf_mono hf_bdd
  have : DiscreteTopology X := discreteTopology_of_finite X
  have : CompactSpace X := Finite.compactSpace
  exact ⟨F, hF_mono, CompactSpace.uniformContinuous_of_continuous continuous_of_discreteTopology,
    hF_eq⟩

/-- Three-element carrier `{(0, 2), (1, 1), (0, 1)}` inside `EuclideanPlanePoset`. -/
noncomputable def finiteNonRadialSet : Set EuclideanPlanePoset :=
  {EuclideanPlanePoset.mk2 0 2, EuclideanPlanePoset.mk2 1 1, EuclideanPlanePoset.mk2 0 1}

/-- Finite three-point metric poset `{(0, 2), (1, 1), (0, 1)} ⊆ ℝ²` with Euclidean `L²` distance
and coordinatewise order, exhibiting the monotone uniform extension property without radiality. -/
@[ext]
structure FiniteNonRadialPoset where
  /-- Wrap a point of `finiteNonRadialSet` in `FiniteNonRadialPoset`. -/
  ofSubtype ::
  /-- Underlying point in `finiteNonRadialSet`. -/
  toSubtype : finiteNonRadialSet

/-- `FiniteNonRadialPoset` is nonempty. -/
instance instNonemptyFiniteNonRadialPoset : Nonempty FiniteNonRadialPoset :=
  ⟨⟨⟨EuclideanPlanePoset.mk2 0 2, Set.mem_insert _ _⟩⟩⟩

/-- `FiniteNonRadialPoset` is finite. -/
instance instFiniteFiniteNonRadialPoset : Finite FiniteNonRadialPoset := by
  have hFin : finiteNonRadialSet.Finite := ((Set.finite_singleton _).insert _).insert _
  have : Finite finiteNonRadialSet := hFin.to_subtype
  exact Finite.of_injective FiniteNonRadialPoset.toSubtype fun _ _ ↦ FiniteNonRadialPoset.ext

/-- Induced Euclidean metric structure on `FiniteNonRadialPoset`. -/
noncomputable instance instMetricSpaceFiniteNonRadialPoset : MetricSpace FiniteNonRadialPoset :=
  MetricSpace.induced FiniteNonRadialPoset.toSubtype
    (fun _ _ ↦ FiniteNonRadialPoset.ext) inferInstance

/-- Induced coordinatewise partial order on `FiniteNonRadialPoset`. -/
instance instPartialOrderFiniteNonRadialPoset : PartialOrder FiniteNonRadialPoset where
  le u v := (u.toSubtype : EuclideanPlanePoset) ≤ v.toSubtype
  lt u v := (u.toSubtype : EuclideanPlanePoset) < v.toSubtype
  le_refl u := le_refl (u.toSubtype : EuclideanPlanePoset)
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge u v :=
    lt_iff_le_not_ge (a := (u.toSubtype : EuclideanPlanePoset))
      (b := (v.toSubtype : EuclideanPlanePoset))
  le_antisymm _ _ huv hvu := FiniteNonRadialPoset.ext (Subtype.ext (le_antisymm huv hvu))

/-- `FiniteNonRadialPoset` is a metric poset. -/
theorem isMetricPoset_finiteNonRadialPoset : IsMetricPoset FiniteNonRadialPoset := by
  have : DiscreteTopology FiniteNonRadialPoset := discreteTopology_of_finite FiniteNonRadialPoset
  exact isClosed_discrete _

/-- `FiniteNonRadialPoset` satisfies the monotone uniform extension property. -/
theorem hasMonotoneUniformExtensionProperty_finiteNonRadialPoset :
    HasMonotoneUniformExtensionProperty FiniteNonRadialPoset :=
  hasMonotoneUniformExtensionProperty_of_finite FiniteNonRadialPoset

/-- `FiniteNonRadialPoset` is not radial. -/
theorem not_isRadial_finiteNonRadialPoset : ¬ IsRadial FiniteNonRadialPoset := by
  intro hRad
  let x : FiniteNonRadialPoset := ⟨⟨EuclideanPlanePoset.mk2 0 2, Set.mem_insert _ _⟩⟩
  let y : FiniteNonRadialPoset :=
    ⟨⟨EuclideanPlanePoset.mk2 1 1, Set.mem_insert_of_mem _ (Set.mem_insert _ _)⟩⟩
  let z : FiniteNonRadialPoset :=
    ⟨⟨EuclideanPlanePoset.mk2 0 1,
      Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩⟩
  have hxy : BulletRel x y := by
    rw [bulletRel_iff]
    intro hle
    have h1 := EuclideanPlanePoset.le_iff.mp hle 1
    simp [x, y] at h1
  have hzy : z < y := by
    change (z.toSubtype : EuclideanPlanePoset) < y.toSubtype
    rw [lt_iff_le_not_ge, EuclideanPlanePoset.le_iff, EuclideanPlanePoset.le_iff]
    refine ⟨fun i ↦ ?_, fun hle ↦ ?_⟩
    · fin_cases i <;> simp [y, z]
    · have h0 := hle 0
      simp [y, z] at h0
      linarith
  have hsq : dist (x.toSubtype : EuclideanPlanePoset) y.toSubtype ^ 2 ≤
      dist (x.toSubtype : EuclideanPlanePoset) z.toSubtype ^ 2 :=
    (sq_le_sq₀ dist_nonneg dist_nonneg).mpr (hRad.condition1 hxy hzy)
  rw [EuclideanPlanePoset.dist_sq_eq, EuclideanPlanePoset.dist_sq_eq] at hsq
  simp [x, y, z] at hsq
  norm_num at hsq

/-- `FiniteNonRadialPoset` fails to have the monotone Lipschitz extension property, separating
`HasMonotoneUniformExtensionProperty` from `HasMonotoneLipschitzExtensionProperty` even among
three-element metric posets. -/
theorem not_hasMonotoneLipschitzExtensionProperty_finiteNonRadialPoset :
    ¬ HasMonotoneLipschitzExtensionProperty FiniteNonRadialPoset :=
  mt hasMonotoneLipschitzExtensionProperty_iff_isRadial.mp not_isRadial_finiteNonRadialPoset

/-- On the compact increasing subset `{(0, 2), (1, 1)}` of `FiniteNonRadialPoset`, there exists a
monotone `1`-Lipschitz real-valued map admitting no monotone `1`-Lipschitz extension to
`FiniteNonRadialPoset`. -/
theorem exists_isCompact_isIncreasingSet_no_monotone_one_lipschitz_extension_finiteNonRadialPoset :
    ∃ (S : Set FiniteNonRadialPoset) (f : S → ℝ),
      S.Nonempty ∧ IsCompact S ∧ IsIncreasingSet S ∧ IsMonotoneKLipschitz 1 f ∧
      ¬ ∃ F : FiniteNonRadialPoset → ℝ, IsMonotoneKLipschitz 1 F ∧ ∀ s : S, F s = f s := by
  classical
  let x : FiniteNonRadialPoset := ⟨⟨EuclideanPlanePoset.mk2 0 2, Set.mem_insert _ _⟩⟩
  let y : FiniteNonRadialPoset :=
    ⟨⟨EuclideanPlanePoset.mk2 1 1, Set.mem_insert_of_mem _ (Set.mem_insert _ _)⟩⟩
  let z : FiniteNonRadialPoset :=
    ⟨⟨EuclideanPlanePoset.mk2 0 1,
      Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩⟩
  have hxy_ne : x ≠ y := by
    intro hEq
    have h0 := congrArg (fun u : FiniteNonRadialPoset ↦ (u.toSubtype : EuclideanPlanePoset) 0) hEq
    simp [x, y] at h0
  have hnot_xy : ¬ x ≤ y := by
    intro hle
    have h1 := EuclideanPlanePoset.le_iff.mp hle 1
    simp [x, y] at h1
  have hnot_yx : ¬ y ≤ x := by
    intro hle
    have h0 := EuclideanPlanePoset.le_iff.mp hle 0
    simp [x, y] at h0
    linarith
  have hzx : z ≤ x := by
    change (z.toSubtype : EuclideanPlanePoset) ≤ x.toSubtype
    rw [EuclideanPlanePoset.le_iff]
    intro i
    fin_cases i <;> simp [x, z]
  let S : Set FiniteNonRadialPoset := {x, y}
  let f : S → ℝ := fun s ↦ if (s : FiniteNonRadialPoset) = y then dist x y else 0
  have hS_inc : IsIncreasingSet S := by
    rw [isIncreasingSet_iff_isUpperSet]
    intro a b hab ha
    rcases b.toSubtype.2 with hbx | hby | hbz
    · exact Or.inl (FiniteNonRadialPoset.ext (Subtype.ext hbx))
    · exact Or.inr (FiniteNonRadialPoset.ext (Subtype.ext hby))
    · exfalso
      have hb_eq : b = z := FiniteNonRadialPoset.ext (Subtype.ext hbz)
      subst hb_eq
      rcases ha with rfl | rfl
      · have h1 := EuclideanPlanePoset.le_iff.mp hab 1
        simp [x, z] at h1
      · have h0 := EuclideanPlanePoset.le_iff.mp hab 0
        simp [y, z] at h0
        linarith
  have hf_mono : Monotone f := by
    intro a b hab
    rcases a.2 with ha | ha <;> rcases b.2 with hb | hb
    · have : a = b := Subtype.ext (ha.trans hb.symm)
      rw [this]
    · rw [Set.mem_singleton_iff] at hb
      exact (hnot_xy (ha ▸ hb ▸ hab)).elim
    · rw [Set.mem_singleton_iff] at ha
      exact (hnot_yx (ha ▸ hb ▸ hab)).elim
    · rw [Set.mem_singleton_iff] at ha hb
      have : a = b := Subtype.ext (ha.trans hb.symm)
      rw [this]
  have hf_lip : IsKLipschitz 1 f := by
    rw [isKLipschitz_def]
    intro a b
    rw [one_mul, Real.dist_eq, Subtype.dist_eq]
    rcases a.2 with ha | ha <;> rcases b.2 with hb | hb
    · simp only [f, ha, hb, ↓reduceIte, hxy_ne, sub_self, abs_zero, dist_self, le_refl]
    · rw [Set.mem_singleton_iff] at hb
      simp only [f, ha, hb, ↓reduceIte, hxy_ne, zero_sub, abs_neg, abs_dist, le_refl]
    · rw [Set.mem_singleton_iff] at ha
      simp only [f, ha, hb, ↓reduceIte, hxy_ne, sub_zero, abs_dist, dist_comm, le_refl]
    · rw [Set.mem_singleton_iff] at ha hb
      simp only [f, ha, hb, ↓reduceIte, sub_self, abs_zero, dist_self, le_refl]
  refine ⟨S, f, ⟨x, Set.mem_insert x {y}⟩, ((Set.finite_singleton y).insert x).isCompact,
    hS_inc, isMonotoneKLipschitz_iff.mpr ⟨hf_mono, hf_lip⟩, ?_⟩
  rintro ⟨F, hF, hFeq⟩
  obtain ⟨hF_mono, hF_lip⟩ := isMonotoneKLipschitz_iff.mp hF
  have hFx : F x = 0 := by
    simpa [f, hxy_ne] using hFeq ⟨x, Set.mem_insert x {y}⟩
  have hFy : F y = dist x y := by
    simpa [f] using hFeq ⟨y, Set.mem_insert_of_mem x (Set.mem_singleton y)⟩
  have hFz_le : F z ≤ 0 := hFx ▸ hF_mono hzx
  have hlip_yz : dist (F y) (F z) ≤ 1 * dist y z := (isKLipschitz_def 1 F).mp hF_lip y z
  rw [one_mul, Real.dist_eq, hFy] at hlip_yz
  have hdist_le : dist x y ≤ dist y z := by
    linarith [le_abs_self (dist x y - F z)]
  have hsq : dist (x.toSubtype : EuclideanPlanePoset) y.toSubtype ^ 2 ≤
      dist (y.toSubtype : EuclideanPlanePoset) z.toSubtype ^ 2 :=
    (sq_le_sq₀ dist_nonneg dist_nonneg).mpr hdist_le
  rw [EuclideanPlanePoset.dist_sq_eq, EuclideanPlanePoset.dist_sq_eq] at hsq
  simp [x, y, z] at hsq
  norm_num at hsq

end MonotoneUniformExtensionProperty

/-! ### 2. UC-Spaces (Atsuji Spaces), Lebesgue Numbers, and Disjoint Closed Separation -/

section UCSpaces

private theorem one_div_nat_add_one_lt {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 1 / δ < (n : ℝ)) :
    1 / ((n : ℝ) + 1) < δ := by
  rw [div_lt_iff₀ (by positivity)]
  have := (div_lt_iff₀ hδ).mp hn
  linarith

/-- A metric space `X` is a UC-space (or Atsuji space) if every continuous real-valued function on
`X` is uniformly continuous, reusing `Metric.IsAtsujiSpace`. -/
abbrev IsUCSpace (X : Type*) [MetricSpace X] : Prop :=
  Metric.IsAtsujiSpace X

/-- Unfolding characterization of `IsUCSpace`. -/
theorem isUCSpace_def (X : Type*) [MetricSpace X] :
    IsUCSpace X ↔ ∀ g : X → ℝ, Continuous g → UniformContinuous g :=
  Metric.isAtsujiSpace_iff

/-- Every compact metric space is a UC-space. -/
theorem isUCSpace_of_compactSpace (X : Type*) [MetricSpace X] [CompactSpace X] : IsUCSpace X :=
  CompactSpace.isAtsujiSpace

/-- A metric space `X` has the Lebesgue-number property for open covers if every open cover `𝒰`
of `X` admits a radius `δ > 0` such that every open ball `Metric.ball x δ` is contained in some
member of `𝒰`. -/
def HasLebesgueNumberForOpenCovers (X : Type*) [MetricSpace X] : Prop :=
  ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = Set.univ →
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : X, ∃ U ∈ 𝒰, Metric.ball x δ ⊆ U

/-- Unfolding characterization of `HasLebesgueNumberForOpenCovers`. -/
theorem hasLebesgueNumberForOpenCovers_def (X : Type*) [MetricSpace X] :
    HasLebesgueNumberForOpenCovers X ↔
      ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = Set.univ →
        ∃ δ : ℝ, 0 < δ ∧ ∀ x : X, ∃ U ∈ 𝒰, Metric.ball x δ ⊆ U :=
  Iff.rfl

/-- Simp characterization of `HasLebesgueNumberForOpenCovers`. -/
@[simp, grind =]
theorem hasLebesgueNumberForOpenCovers_iff (X : Type*) [MetricSpace X] :
    HasLebesgueNumberForOpenCovers X ↔
      ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = Set.univ →
        ∃ δ : ℝ, 0 < δ ∧ ∀ x : X, ∃ U ∈ 𝒰, Metric.ball x δ ⊆ U :=
  Iff.rfl

/-- In any UC-space, disjoint closed subsets lie at a uniformly positive distance from one
another. -/
theorem IsUCSpace.exists_pos_le_dist_of_disjoint_isClosed {X : Type*} [MetricSpace X]
    (hUC : IsUCSpace X) {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) (hDisj : Disjoint A B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ A, ∀ b ∈ B, δ ≤ dist a b := by
  obtain ⟨g, hgA, hgB, _⟩ := exists_continuous_zero_one_of_isClosed hA hB hDisj
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.uniformContinuous_iff.mp ((isUCSpace_def X).mp hUC g g.continuous) 1 zero_lt_one
  refine ⟨δ, hδ_pos, fun a ha b hb ↦ ?_⟩
  by_contra! hlt
  have hlt_g : dist (g a) (g b) < 1 := hδ hlt
  rw [hgA ha, hgB hb, Real.dist_eq] at hlt_g
  norm_num at hlt_g

/-- In any UC-space, the infimum of pairwise distances between nonempty disjoint closed subsets is
strictly positive. -/
theorem IsUCSpace.pos_infDist_of_disjoint_isClosed {X : Type*} [MetricSpace X] (hUC : IsUCSpace X)
    {A B : Set X} (hAne : A.Nonempty) (hBne : B.Nonempty) (hA : IsClosed A) (hB : IsClosed B)
    (hDisj : Disjoint A B) :
    0 < sInf {r : ℝ | ∃ a ∈ A, ∃ b ∈ B, r = dist a b} := by
  obtain ⟨δ, hδ_pos, hδ⟩ := hUC.exists_pos_le_dist_of_disjoint_isClosed hA hB hDisj
  obtain ⟨a₀, ha₀⟩ := hAne
  obtain ⟨b₀, hb₀⟩ := hBne
  refine hδ_pos.trans_le (le_csInf ⟨dist a₀ b₀, a₀, ha₀, b₀, hb₀, rfl⟩ ?_)
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact hδ a ha b hb

private def HasSubseqLim {X : Type*} [MetricSpace X] (u : ℕ → X) (z : X) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ dist (u n) z < r

private theorem isClosed_image_of_not_hasSubseqLim {X : Type*} [MetricSpace X] {u : ℕ → X}
    (hNoLim : ∀ z : X, ¬ HasSubseqLim u z) (S : Set ℕ) :
    IsClosed (u '' S) := by
  classical
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro z hz
  have hNot := hNoLim z
  dsimp [HasSubseqLim] at hNot
  push Not at hNot
  obtain ⟨r₀, hr₀, N, hN⟩ := hNot
  let F : Finset ℕ := (Finset.range N).filter fun n ↦ n ∈ S
  have hF_pos : ∀ n ∈ F, 0 < dist (u n) z := fun n hn ↦
    dist_pos.mpr fun hEq ↦ hz ⟨n, (Finset.mem_filter.mp hn).2, hEq⟩
  by_cases hFne : F.Nonempty
  · let r₁ : ℝ := F.inf' hFne fun n ↦ dist (u n) z
    have hr₁ : 0 < r₁ := (Finset.lt_inf'_iff hFne).mpr hF_pos
    refine ⟨min r₀ r₁, lt_min hr₀ hr₁, fun w hw ⟨n, hnS, hwn⟩ ↦ ?_⟩
    rw [Metric.mem_ball, ← hwn] at hw
    by_cases hnN : n < N
    · have hnF : n ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hnN, hnS⟩
      linarith [Finset.inf'_le (fun k ↦ dist (u k) z) hnF, min_le_right r₀ r₁]
    · linarith [hN n (le_of_not_gt hnN), min_le_left r₀ r₁]
  · refine ⟨r₀, hr₀, fun w hw ⟨n, hnS, hwn⟩ ↦ ?_⟩
    rw [Metric.mem_ball, ← hwn] at hw
    by_cases hnN : n < N
    · exact hFne ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hnN, hnS⟩⟩
    · linarith [hN n (le_of_not_gt hnN)]

private theorem eventually_ne_of_not_hasSubseqLim {X : Type*} [MetricSpace X] {u : ℕ → X}
    (hNoLim : ∀ z : X, ¬ HasSubseqLim u z) (w : X) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → u n ≠ w := by
  have hNot := hNoLim w
  dsimp [HasSubseqLim] at hNot
  push Not at hNot
  obtain ⟨r, hr, N, hN⟩ := hNot
  refine ⟨N, fun n hn hEq ↦ ?_⟩
  have hle := hN n hn
  rw [hEq, dist_self] at hle
  linarith

private theorem not_hasSubseqLim_of_close_pairs {X : Type*} [MetricSpace X] {x y : ℕ → X}
    (hDist : ∀ n : ℕ, dist (x n) (y n) < 1 / ((n : ℝ) + 1))
    (hNoLimX : ∀ z : X, ¬ HasSubseqLim x z) :
    ∀ z : X, ¬ HasSubseqLim y z := by
  intro z hLim
  refine hNoLimX z fun r hr N ↦ ?_
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / (r / 2))
  have h1M : 1 / ((M : ℝ) + 1) < r / 2 := one_div_nat_add_one_lt (half_pos hr) hM
  obtain ⟨n, hn, hyn⟩ := hLim (r / 2) (half_pos hr) (max N M)
  have hd_xy : dist (x n) (y n) < r / 2 :=
    (hDist n).trans ((one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right ((le_max_right N M).trans hn) 1)).trans_lt h1M)
  exact ⟨n, (le_max_left N M).trans hn,
    (dist_triangle _ _ _).trans_lt ((add_lt_add hd_xy hyn).trans_eq (add_halves r))⟩

private theorem exists_disjoint_isClosed_not_separated_of_close_pairs {X : Type*} [MetricSpace X]
    {x y : ℕ → X} (hDist : ∀ n : ℕ, dist (x n) (y n) < 1 / ((n : ℝ) + 1))
    (hNe : ∀ n : ℕ, x n ≠ y n) (hNoLimX : ∀ z : X, ¬ HasSubseqLim x z)
    (hNoLimY : ∀ z : X, ¬ HasSubseqLim y z) :
    ∃ A B : Set X, A.Nonempty ∧ B.Nonempty ∧ IsClosed A ∧ IsClosed B ∧ Disjoint A B ∧
      ∀ δ : ℝ, 0 < δ → ∃ a ∈ A, ∃ b ∈ B, dist a b < δ := by
  classical
  choose Nx hNx using eventually_ne_of_not_hasSubseqLim hNoLimX
  choose Ny hNy using eventually_ne_of_not_hasSubseqLim hNoLimY
  let nextIdx : ℕ → Finset X → ℕ := fun prev F ↦ prev + 1 + F.sup fun w ↦ Nx w + Ny w
  let state : ℕ → ℕ × Finset X := fun m ↦
    Nat.recOn m (0, {x 0, y 0}) fun _ st ↦
      let idx := nextIdx st.1 st.2
      (idx, insert (x idx) (insert (y idx) st.2))
  let k : ℕ → ℕ := fun m ↦ (state m).1
  have hmem_state : ∀ (m : ℕ) {i : ℕ}, i ≤ m → x (k i) ∈ (state m).2 ∧ y (k i) ∈ (state m).2 := by
    intro m
    induction m with
    | zero =>
      intro i hi
      have hi0 : i = 0 := Nat.le_zero.mp hi
      subst hi0
      exact ⟨Finset.mem_insert_self _ _,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    | succ m ihm =>
      intro i hi
      rcases Nat.of_le_succ hi with him | rfl
      · obtain ⟨hx_m, hy_m⟩ := ihm him
        exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx_m),
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hy_m)⟩
      · exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
  have hk_avoid : ∀ {i j : ℕ}, i < j → x (k j) ≠ y (k i) ∧ y (k j) ≠ x (k i) := by
    intro i j hij
    cases j with
    | zero => omega
    | succ m =>
      have him : i ≤ m := Nat.lt_succ_iff.mp hij
      obtain ⟨hx_m, hy_m⟩ := hmem_state m him
      have hsup_y : Nx (y (k i)) + Ny (y (k i)) ≤ (state m).2.sup fun w ↦ Nx w + Ny w :=
        Finset.le_sup (f := fun w ↦ Nx w + Ny w) hy_m
      have hsup_x : Nx (x (k i)) + Ny (x (k i)) ≤ (state m).2.sup fun w ↦ Nx w + Ny w :=
        Finset.le_sup (f := fun w ↦ Nx w + Ny w) hx_m
      have hkj : k (m + 1) = (state m).1 + 1 + (state m).2.sup (fun w ↦ Nx w + Ny w) := rfl
      exact ⟨hNx (y (k i)) (k (m + 1)) (by omega), hNy (x (k i)) (k (m + 1)) (by omega)⟩
  have hk_mono : ∀ m : ℕ, m ≤ k m := by
    intro m
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ihm =>
      have hstep : k m + 1 ≤ k (m + 1) :=
        Nat.le_add_right (k m + 1) ((state m).2.sup fun w ↦ Nx w + Ny w)
      omega
  let S_idx : Set ℕ := Set.range k
  let A : Set X := x '' S_idx
  let B : Set X := y '' S_idx
  have hDisj : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩ ⟨_, ⟨j, rfl⟩, hEq⟩
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact (hk_avoid hij).2 hEq
    · exact hNe (k i) hEq.symm
    · exact (hk_avoid hji).1 hEq.symm
  refine ⟨A, B, ⟨x (k 0), ⟨k 0, ⟨0, rfl⟩, rfl⟩⟩, ⟨y (k 0), ⟨k 0, ⟨0, rfl⟩, rfl⟩⟩,
    isClosed_image_of_not_hasSubseqLim hNoLimX S_idx,
    isClosed_image_of_not_hasSubseqLim hNoLimY S_idx, hDisj, fun δ hδ_pos ↦ ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
  have hkm : m ≤ k m := hk_mono m
  refine ⟨x (k m), ⟨k m, ⟨m, rfl⟩, rfl⟩, y (k m), ⟨k m, ⟨m, rfl⟩, rfl⟩, ?_⟩
  exact (hDist (k m)).trans ((one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.add_le_add_right hkm 1)).trans_lt (one_div_nat_add_one_lt hδ_pos hm))

/-- Atsuji's characterization: a metric space `X` is a UC-space if and only if every pair of
nonempty disjoint closed subsets `A, B ⊆ X` is separated by a strictly positive uniform distance
`δ > 0`. -/
theorem isUCSpace_iff_disjoint_isClosed_separated (X : Type*) [MetricSpace X] :
    IsUCSpace X ↔
      ∀ A B : Set X, A.Nonempty → B.Nonempty → IsClosed A → IsClosed B → Disjoint A B →
        ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ A, ∀ b ∈ B, δ ≤ dist a b := by
  constructor
  · intro hUC A B _ _ hA hB hDisj
    exact hUC.exists_pos_le_dist_of_disjoint_isClosed hA hB hDisj
  · intro hSep
    rw [isUCSpace_def]
    intro g hg_cont
    by_contra hNotUC
    rw [Metric.uniformContinuous_iff] at hNotUC
    push Not at hNotUC
    obtain ⟨ε, hε, hBad⟩ := hNotUC
    have hPair : ∀ n : ℕ, ∃ p : X × X,
        dist p.1 p.2 < 1 / ((n : ℝ) + 1) ∧ ε ≤ dist (g p.1) (g p.2) := by
      intro n
      obtain ⟨x, y, hxy, hgxy⟩ := hBad (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨(x, y), hxy, hgxy⟩
    choose p hp_dist hp_gap using hPair
    let x : ℕ → X := fun n ↦ (p n).1
    let y : ℕ → X := fun n ↦ (p n).2
    have hxy_ne : ∀ n : ℕ, x n ≠ y n := fun n hEq ↦ by
      have hgap : ε ≤ dist (g (x n)) (g (y n)) := hp_gap n
      rw [hEq, dist_self] at hgap
      linarith
    have hNoLimX : ∀ z : X, ¬ HasSubseqLim x z := by
      intro z hLim
      obtain ⟨r, hr, hcont⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt (ε / 2) (half_pos hε)
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / (r / 2))
      have h1N : 1 / ((N : ℝ) + 1) < r / 2 := one_div_nat_add_one_lt (half_pos hr) hN
      obtain ⟨n, hnN, hxn⟩ := hLim (r / 2) (half_pos hr) N
      have hd_xy : dist (x n) (y n) < r / 2 :=
        (hp_dist n).trans ((one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hnN 1)).trans_lt h1N)
      have hyn : dist (y n) z < r := by
        rw [dist_comm (x n) (y n)] at hd_xy
        exact (dist_triangle _ _ _).trans_lt ((add_lt_add hd_xy hxn).trans_eq (add_halves r))
      have hgx : dist (g (x n)) (g z) < ε / 2 := hcont (hxn.trans (half_lt_self hr))
      have hgy : dist (g z) (g (y n)) < ε / 2 := dist_comm (g (y n)) (g z) ▸ hcont hyn
      have htri : dist (g (x n)) (g (y n)) < ε :=
        (dist_triangle _ _ _).trans_lt ((add_lt_add hgx hgy).trans_eq (add_halves ε))
      linarith [hp_gap n]
    have hNoLimY : ∀ z : X, ¬ HasSubseqLim y z :=
      not_hasSubseqLim_of_close_pairs hp_dist hNoLimX
    obtain ⟨A, B, hAne, hBne, hAcl, hBcl, hDisj, hNotSep⟩ :=
      exists_disjoint_isClosed_not_separated_of_close_pairs hp_dist hxy_ne hNoLimX hNoLimY
    obtain ⟨δ, hδ_pos, hδ⟩ := hSep A B hAne hBne hAcl hBcl hDisj
    obtain ⟨a, ha, b, hb, hlt⟩ := hNotSep δ hδ_pos
    linarith [hδ a ha b hb]

/-- A metric space has the Lebesgue-number property for all open covers if and only if every pair
of nonempty disjoint closed subsets lies at a strictly positive uniform distance. -/
theorem hasLebesgueNumberForOpenCovers_iff_disjoint_isClosed_separated (X : Type*)
    [MetricSpace X] :
    HasLebesgueNumberForOpenCovers X ↔
      ∀ A B : Set X, A.Nonempty → B.Nonempty → IsClosed A → IsClosed B → Disjoint A B →
        ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ A, ∀ b ∈ B, δ ≤ dist a b := by
  constructor
  · intro hLeb A B _ _ hA hB hDisj
    let 𝒰 : Set (Set X) := {Aᶜ, Bᶜ}
    have hOpen : ∀ U ∈ 𝒰, IsOpen U := by
      rintro U (rfl | rfl)
      · exact hA.isOpen_compl
      · exact hB.isOpen_compl
    have hCov : ⋃₀ 𝒰 = Set.univ := by
      ext z
      simp only [𝒰, Set.mem_sUnion, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ,
        iff_true]
      by_cases hz : z ∈ A
      · exact ⟨Bᶜ, Or.inr rfl, Set.disjoint_left.mp hDisj hz⟩
      · exact ⟨Aᶜ, Or.inl rfl, hz⟩
    obtain ⟨δ, hδ_pos, hδ⟩ := (hasLebesgueNumberForOpenCovers_def X).mp hLeb 𝒰 hOpen hCov
    refine ⟨δ, hδ_pos, fun a ha b hb ↦ ?_⟩
    obtain ⟨U, hU, hBall⟩ := hδ a
    rcases hU with rfl | rfl
    · exact (hBall (Metric.mem_ball_self hδ_pos) ha).elim
    · by_contra! hlt
      have hb_ball : b ∈ Metric.ball a δ := by
        rw [Metric.mem_ball, dist_comm]
        exact hlt
      exact hBall hb_ball hb
  · intro hSep
    by_contra hNotLeb
    rw [hasLebesgueNumberForOpenCovers_def] at hNotLeb
    push Not at hNotLeb
    obtain ⟨𝒰, hOpen, hCov, hNoDelta⟩ := hNotLeb
    have hBadX : ∀ n : ℕ, ∃ x : X, ∀ U ∈ 𝒰, ¬ Metric.ball x (1 / ((n : ℝ) + 1)) ⊆ U := by
      intro n
      exact hNoDelta (1 / ((n : ℝ) + 1)) (by positivity)
    choose x hx_bad using hBadX
    have hMemU : ∀ n : ℕ, ∃ U ∈ 𝒰, x n ∈ U := by
      intro n
      have hx_univ : x n ∈ ⋃₀ 𝒰 := hCov.symm ▸ Set.mem_univ (x n)
      exact Set.mem_sUnion.mp hx_univ
    choose U hU_mem hx_in_U using hMemU
    have hBadY : ∀ n : ℕ, ∃ y : X, y ∈ Metric.ball (x n) (1 / ((n : ℝ) + 1)) ∧ y ∉ U n := by
      intro n
      exact Set.not_subset.mp (hx_bad n (U n) (hU_mem n))
    choose y hy_ball hy_not_U using hBadY
    have hDist : ∀ n : ℕ, dist (x n) (y n) < 1 / ((n : ℝ) + 1) := fun n ↦ by
      rw [dist_comm]
      exact Metric.mem_ball.mp (hy_ball n)
    have hNe : ∀ n : ℕ, x n ≠ y n := fun n hEq ↦ hy_not_U n (hEq ▸ hx_in_U n)
    have hNoLimX : ∀ z : X, ¬ HasSubseqLim x z := by
      intro z hLim
      have hz_univ : z ∈ ⋃₀ 𝒰 := hCov.symm ▸ Set.mem_univ z
      obtain ⟨V, hV_mem, hzV⟩ := Set.mem_sUnion.mp hz_univ
      obtain ⟨r, hr, hBallV⟩ := Metric.isOpen_iff.mp (hOpen V hV_mem) z hzV
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / (r / 2))
      have h1N : 1 / ((N : ℝ) + 1) < r / 2 := one_div_nat_add_one_lt (half_pos hr) hN
      obtain ⟨n, hnN, hxn⟩ := hLim (r / 2) (half_pos hr) N
      refine hx_bad n V hV_mem fun w hw ↦ hBallV ?_
      rw [Metric.mem_ball] at hw ⊢
      have h1n : 1 / ((n : ℝ) + 1) < r / 2 :=
        (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hnN 1)).trans_lt h1N
      exact (dist_triangle w (x n) z).trans_lt
        ((add_lt_add (hw.trans h1n) hxn).trans_eq (add_halves r))
    have hNoLimY : ∀ z : X, ¬ HasSubseqLim y z :=
      not_hasSubseqLim_of_close_pairs hDist hNoLimX
    obtain ⟨A, B, hAne, hBne, hAcl, hBcl, hDisj, hNotSep⟩ :=
      exists_disjoint_isClosed_not_separated_of_close_pairs hDist hNe hNoLimX hNoLimY
    obtain ⟨δ, hδ_pos, hδ⟩ := hSep A B hAne hBne hAcl hBcl hDisj
    obtain ⟨a, ha, b, hb, hlt⟩ := hNotSep δ hδ_pos
    linarith [hδ a ha b hb]

/-- A metric space is a UC-space if and only if every open cover of it admits a Lebesgue
number. -/
theorem isUCSpace_iff_hasLebesgueNumberForOpenCovers (X : Type*) [MetricSpace X] :
    IsUCSpace X ↔ HasLebesgueNumberForOpenCovers X :=
  (isUCSpace_iff_disjoint_isClosed_separated X).trans
    (hasLebesgueNumberForOpenCovers_iff_disjoint_isClosed_separated X).symm

/-- Atsuji's three-way equivalence: a metric space `X` is a UC-space if and only if every open
cover has a Lebesgue number, if and only if every pair of nonempty disjoint closed subsets lies at
a strictly positive uniform distance. -/
theorem isUCSpace_tfae (X : Type*) [MetricSpace X] :
    List.TFAE
      [IsUCSpace X,
       HasLebesgueNumberForOpenCovers X,
       ∀ A B : Set X, A.Nonempty → B.Nonempty → IsClosed A → IsClosed B → Disjoint A B →
         ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ A, ∀ b ∈ B, δ ≤ dist a b] := by
  tfae_have 1 ↔ 3 := isUCSpace_iff_disjoint_isClosed_separated X
  tfae_have 2 ↔ 3 := hasLebesgueNumberForOpenCovers_iff_disjoint_isClosed_separated X
  tfae_finish

end UCSpaces

/-! ### 3. Non-Compact UC Metric Poset Counterexample and Repaired Theorems -/

section UCCounterexampleAndRepairs

private theorem inv_add_one_lt_add_two (m n : ℕ) :
    1 / ((m : ℝ) + 1) < (n : ℝ) + 2 := by
  have h1 : 1 / ((m : ℝ) + 1) ≤ 1 :=
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- The subset `{0} ∪ {1 / (n + 1) : n ∈ ℕ} ∪ {n + 2 : n ∈ ℕ}` of `ℝ`. -/
def ucCounterexampleSet : Set ℝ :=
  {0} ∪ {x : ℝ | ∃ n : ℕ, x = 1 / ((n : ℝ) + 1)} ∪ {x : ℝ | ∃ n : ℕ, x = (n : ℝ) + 2}

/-- Non-compact UC metric poset built on `ucCounterexampleSet` with the Euclidean metric of `ℝ` and
the partial order generated by `1 / (n + 1) ≤ n + 2` for each `n : ℕ`. -/
@[ext]
structure UCCounterexamplePoset where
  /-- Underlying real coordinate. -/
  val : ℝ
  /-- Proof that `val` belongs to `ucCounterexampleSet`. -/
  property : val ∈ ucCounterexampleSet

/-- Coercion from `UCCounterexamplePoset` to `ℝ`. -/
instance instCoeUCCounterexamplePoset : CoeOut UCCounterexamplePoset ℝ where
  coe := UCCounterexamplePoset.val

/-- The origin `0` in `UCCounterexamplePoset`. -/
def UCCounterexamplePoset.zeroPt : UCCounterexamplePoset :=
  ⟨0, Or.inl (Or.inl rfl)⟩

/-- The convergent point `1 / (n + 1)` in `UCCounterexamplePoset`. -/
noncomputable def UCCounterexamplePoset.invSuccPt (n : ℕ) : UCCounterexamplePoset :=
  ⟨1 / ((n : ℝ) + 1), Or.inl (Or.inr ⟨n, rfl⟩)⟩

/-- The isolated tail point `n + 2` in `UCCounterexamplePoset`. -/
noncomputable def UCCounterexamplePoset.tailPt (n : ℕ) : UCCounterexamplePoset :=
  ⟨(n : ℝ) + 2, Or.inr ⟨n, rfl⟩⟩

/-- `UCCounterexamplePoset` is nonempty. -/
instance instNonemptyUCCounterexamplePoset : Nonempty UCCounterexamplePoset :=
  ⟨UCCounterexamplePoset.zeroPt⟩

/-- Induced Euclidean metric structure on `UCCounterexamplePoset`. -/
noncomputable instance instMetricSpaceUCCounterexamplePoset :
    MetricSpace UCCounterexamplePoset :=
  MetricSpace.induced UCCounterexamplePoset.val
    (fun _ _ ↦ UCCounterexamplePoset.ext) inferInstance

/-- Distance on `UCCounterexamplePoset` is Euclidean distance `|(u : ℝ) - (v : ℝ)|`. -/
@[simp, grind =]
theorem UCCounterexamplePoset.dist_eq (u v : UCCounterexamplePoset) :
    dist u v = |(u : ℝ) - (v : ℝ)| :=
  Real.dist_eq u.val v.val

private theorem ucCounterexample_cases (u : UCCounterexamplePoset) :
    u = UCCounterexamplePoset.zeroPt ∨
      (∃ n : ℕ, u = UCCounterexamplePoset.invSuccPt n) ∨
      (∃ n : ℕ, u = UCCounterexamplePoset.tailPt n) := by
  rcases u.property with (h0 | ⟨n, hn⟩) | ⟨n, hn⟩
  · exact Or.inl (UCCounterexamplePoset.ext h0)
  · exact Or.inr (Or.inl ⟨n, UCCounterexamplePoset.ext hn⟩)
  · exact Or.inr (Or.inr ⟨n, UCCounterexamplePoset.ext hn⟩)

/-- Partial order on `UCCounterexamplePoset`: `u ≤ v` iff `u = v` or `u = 1 / (n + 1)` and
`v = n + 2` for some `n : ℕ`. -/
instance instPartialOrderUCCounterexamplePoset : PartialOrder UCCounterexamplePoset where
  le u v := u = v ∨ ∃ n : ℕ, (u : ℝ) = 1 / ((n : ℝ) + 1) ∧ (v : ℝ) = (n : ℝ) + 2
  le_refl _ := Or.inl rfl
  le_trans u v w huv hvw := by
    rcases huv with rfl | ⟨n, hun, hvn⟩
    · exact hvw
    · rcases hvw with rfl | ⟨m, hvm, _⟩
      · exact Or.inr ⟨n, hun, hvn⟩
      · linarith [inv_add_one_lt_add_two m n]
  le_antisymm u v huv hvu := by
    rcases huv with rfl | ⟨n, _, hvn⟩
    · rfl
    · rcases hvu with rfl | ⟨m, hvm, _⟩
      · rfl
      · linarith [inv_add_one_lt_add_two m n]

/-- Characterization of `≤` on `UCCounterexamplePoset`. -/
@[simp, grind =]
theorem UCCounterexamplePoset.le_iff {u v : UCCounterexamplePoset} :
    u ≤ v ↔ u = v ∨ ∃ n : ℕ, (u : ℝ) = 1 / ((n : ℝ) + 1) ∧ (v : ℝ) = (n : ℝ) + 2 :=
  Iff.rfl

private theorem dist_tailPt_ge_one (n : ℕ) {v : UCCounterexamplePoset}
    (hv : v ≠ UCCounterexamplePoset.tailPt n) :
    1 ≤ dist (UCCounterexamplePoset.tailPt n) v := by
  rw [UCCounterexamplePoset.dist_eq]
  rcases ucCounterexample_cases v with rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩
  · change 1 ≤ |((n : ℝ) + 2) - 0|
    rw [sub_zero, abs_of_nonneg (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · change 1 ≤ |((n : ℝ) + 2) - 1 / ((m : ℝ) + 1)|
    have hm1 : 1 / ((m : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)
    have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have hmn : m ≠ n := fun hEq ↦ hv (hEq ▸ rfl)
    change 1 ≤ |((n : ℝ) + 2) - ((m : ℝ) + 2)|
    have hsub : ((n : ℝ) + 2) - ((m : ℝ) + 2) = (n : ℝ) - (m : ℝ) := by ring
    rw [hsub]
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · have hle : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have hle : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith

private theorem dist_invSuccPt_ge (n : ℕ) {v : UCCounterexamplePoset}
    (hv : v ≠ UCCounterexamplePoset.invSuccPt n) :
    1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) ≤ dist (UCCounterexamplePoset.invSuccPt n) v := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hprod_ge_two : (2 : ℝ) ≤ ((n : ℝ) + 1) * ((n : ℝ) + 2) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hr_le_one : 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) ≤ 1 :=
    div_le_one_of_le₀ (by linarith) (by positivity)
  rcases ucCounterexample_cases v with rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [UCCounterexamplePoset.dist_eq]
    change 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) ≤ |1 / ((n : ℝ) + 1) - 0|
    rw [sub_zero, abs_of_pos (by positivity)]
    exact one_div_le_one_div_of_le hn1 (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  · have hmn : m ≠ n := fun hEq ↦ hv (hEq ▸ rfl)
    rw [UCCounterexamplePoset.dist_eq]
    change 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) ≤ |1 / ((n : ℝ) + 1) - 1 / ((m : ℝ) + 1)|
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · have hm_succ : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hm1_pos hm_succ
      have h1m : 1 / (n : ℝ) ≤ 1 / ((m : ℝ) + 1) := one_div_le_one_div_of_le hm1_pos hm_succ
      have hdiff_eq : 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) = 1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
        field_simp; ring
      have hle_prod : 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) ≤ 1 / ((n : ℝ) * ((n : ℝ) + 1)) :=
        one_div_le_one_div_of_le (mul_pos hn_pos hn1) (by nlinarith)
      have hle_n1 : 1 / ((n : ℝ) + 1) ≤ 1 / (n : ℝ) :=
        one_div_le_one_div_of_le hn_pos (by linarith)
      have hnonneg : 0 ≤ 1 / ((m : ℝ) + 1) - 1 / ((n : ℝ) + 1) := by linarith
      rw [abs_sub_comm, abs_of_nonneg hnonneg]
      linarith
    · have hn_succ : (n : ℝ) + 2 ≤ (m : ℝ) + 1 := by
        have : n + 1 ≤ m := Nat.succ_le_of_lt hgt
        exact_mod_cast Nat.add_le_add_right this 1
      have h1m : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 2) := one_div_le_one_div_of_le hn2 hn_succ
      have hdiff_eq :
          1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) = 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
        field_simp; ring
      have hle_n : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le hn1 (by linarith)
      have hnonneg : 0 ≤ 1 / ((n : ℝ) + 1) - 1 / ((m : ℝ) + 1) := by linarith
      rw [abs_of_nonneg hnonneg]
      linarith
  · refine hr_le_one.trans ?_
    rw [dist_comm]
    exact dist_tailPt_ge_one m fun hEq ↦ by
      have hval : 1 / ((n : ℝ) + 1) = (m : ℝ) + 2 := congrArg UCCounterexamplePoset.val hEq
      linarith [inv_add_one_lt_add_two n m]

private theorem isOpen_singleton_of_ne_zeroPt {u : UCCounterexamplePoset}
    (hu : u ≠ UCCounterexamplePoset.zeroPt) : IsOpen ({u} : Set UCCounterexamplePoset) := by
  rw [Metric.isOpen_iff]
  intro w hw
  rw [Set.mem_singleton_iff.mp hw]
  rcases ucCounterexample_cases u with rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩
  · exact (hu rfl).elim
  · refine ⟨1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)), by positivity, fun v hv ↦ ?_⟩
    rw [Metric.mem_ball, dist_comm] at hv
    by_contra hne
    linarith [dist_invSuccPt_ge n hne]
  · refine ⟨1, zero_lt_one, fun v hv ↦ ?_⟩
    rw [Metric.mem_ball, dist_comm] at hv
    by_contra hne
    linarith [dist_tailPt_ge_one n hne]

private theorem isOpen_of_zeroPt_notMem {U : Set UCCounterexamplePoset}
    (hU : UCCounterexamplePoset.zeroPt ∉ U) : IsOpen U := by
  rw [isOpen_iff_forall_mem_open]
  intro u hu
  have hu0 : u ≠ UCCounterexamplePoset.zeroPt := fun hEq ↦ hU (hEq ▸ hu)
  exact ⟨{u}, Set.singleton_subset_iff.mpr hu, isOpen_singleton_of_ne_zeroPt hu0, rfl⟩

private theorem isClosed_of_zeroPt_mem {C : Set UCCounterexamplePoset}
    (hC : UCCounterexamplePoset.zeroPt ∈ C) : IsClosed C :=
  isOpen_compl_iff.mp (isOpen_of_zeroPt_notMem (Set.notMem_compl_iff.mpr hC))

/-- `UCCounterexamplePoset` is a metric poset (its partial order is closed in the product
topology). -/
theorem isMetricPoset_ucCounterexamplePoset : IsMetricPoset UCCounterexamplePoset := by
  rw [isMetricPoset_iff_orderClosedTopology]
  refine ⟨?_⟩
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  rintro ⟨u, v⟩ huv
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at huv
  have huv_ne : u ≠ v := fun hEq ↦ huv (hEq ▸ le_rfl)
  rcases ucCounterexample_cases v with rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩
  · let r : ℝ := min (dist u UCCounterexamplePoset.zeroPt / 2) (1 / 2)
    have hr : 0 < r := lt_min (half_pos (dist_pos.mpr huv_ne)) (by norm_num)
    refine ⟨Metric.ball u r ×ˢ Metric.ball UCCounterexamplePoset.zeroPt r, ?_,
      Metric.isOpen_ball.prod Metric.isOpen_ball,
      ⟨Metric.mem_ball_self hr, Metric.mem_ball_self hr⟩⟩
    rintro ⟨u', v'⟩ ⟨hu' : u' ∈ Metric.ball u r, hv' : v' ∈ Metric.ball _ r⟩ (hle : u' ≤ v')
    rcases UCCounterexamplePoset.le_iff.mp hle with rfl | ⟨k, _, hv'k⟩
    · have htri : dist u UCCounterexamplePoset.zeroPt < 2 * r := by
        rw [Metric.mem_ball, dist_comm] at hu'
        exact (dist_triangle u u' _).trans_lt ((add_lt_add hu' hv').trans_eq (two_mul r).symm)
      linarith [min_le_left (dist u UCCounterexamplePoset.zeroPt / 2) (1 / 2)]
    · have hball : dist v' UCCounterexamplePoset.zeroPt < r := hv'
      rw [UCCounterexamplePoset.dist_eq] at hball
      change |(v' : ℝ) - 0| < r at hball
      have hv'_lt : |(v' : ℝ)| < 1 / 2 := (sub_zero (v' : ℝ) ▸ hball).trans_le (min_le_right _ _)
      rw [hv'k, abs_of_nonneg (by positivity)] at hv'_lt
      linarith [Nat.cast_nonneg (α := ℝ) k]
  · refine ⟨({UCCounterexamplePoset.invSuccPt m} : Set UCCounterexamplePoset)ᶜ ×ˢ
        {UCCounterexamplePoset.invSuccPt m}, ?_,
      isClosed_singleton.isOpen_compl.prod
        (isOpen_singleton_of_ne_zeroPt fun hEq ↦ by
          have hval : (1 : ℝ) / ((m : ℝ) + 1) = 0 := congrArg UCCounterexamplePoset.val hEq
          have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
          linarith),
      ⟨huv_ne, rfl⟩⟩
    rintro ⟨u', v'⟩ ⟨hu' : u' ≠ _, hv' : v' = _⟩ (hle : u' ≤ v')
    subst hv'
    rcases UCCounterexamplePoset.le_iff.mp hle with rfl | ⟨k, _, hvk⟩
    · exact hu' rfl
    · change (1 : ℝ) / ((m : ℝ) + 1) = (k : ℝ) + 2 at hvk
      linarith [inv_add_one_lt_add_two m k]
  · let F : Set UCCounterexamplePoset :=
      {UCCounterexamplePoset.tailPt m, UCCounterexamplePoset.invSuccPt m}
    have hF_cl : IsClosed F := ((Set.finite_singleton _).insert _).isClosed
    have huF : u ∉ F := by
      rintro (rfl | rfl)
      · exact huv_ne rfl
      · exact huv (UCCounterexamplePoset.le_iff.mpr (Or.inr ⟨m, rfl, rfl⟩))
    have htail_ne : UCCounterexamplePoset.tailPt m ≠ UCCounterexamplePoset.zeroPt := fun hEq ↦ by
      have hval : (m : ℝ) + 2 = 0 := congrArg UCCounterexamplePoset.val hEq
      linarith [Nat.cast_nonneg (α := ℝ) m]
    refine ⟨Fᶜ ×ˢ {UCCounterexamplePoset.tailPt m}, ?_,
      hF_cl.isOpen_compl.prod (isOpen_singleton_of_ne_zeroPt htail_ne), ⟨huF, rfl⟩⟩
    rintro ⟨u', v'⟩ ⟨hu' : u' ∉ F, hv' : v' = _⟩ (hle : u' ≤ v')
    subst hv'
    rcases UCCounterexamplePoset.le_iff.mp hle with rfl | ⟨k, hu'k, hmk⟩
    · exact hu' (Set.mem_insert _ _)
    · change (m : ℝ) + 2 = (k : ℝ) + 2 at hmk
      have hkm : k = m := by exact_mod_cast (by linarith : (k : ℝ) = (m : ℝ))
      subst hkm
      have hu'_eq : u' = UCCounterexamplePoset.invSuccPt k := UCCounterexamplePoset.ext hu'k
      exact hu' (Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr hu'_eq))

/-- `UCCounterexamplePoset` is a UC-space (every continuous real-valued function on it is uniformly
continuous). -/
theorem isUCSpace_ucCounterexamplePoset : IsUCSpace UCCounterexamplePoset := by
  rw [isUCSpace_def]
  intro g hg
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨δ₀, hδ₀, hcont⟩ := Metric.continuousAt_iff.mp hg.continuousAt (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (δ₀ / 2))
  have h1N : 1 / ((N : ℝ) + 1) < δ₀ / 2 := one_div_nat_add_one_lt (half_pos hδ₀) hN
  let rN : ℝ := 1 / (((N : ℝ) + 1) * ((N : ℝ) + 2))
  let δ : ℝ := min 1 (min (δ₀ / 2) rN)
  refine ⟨δ, lt_min zero_lt_one (lt_min (half_pos hδ₀) (by positivity)), fun {u v} huv ↦ ?_⟩
  by_cases hEq : u = v
  · rw [hEq, dist_self]
    exact hε
  · have hu_near : dist u UCCounterexamplePoset.zeroPt < δ₀ / 2 := by
      rcases ucCounterexample_cases u with rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩
      · rw [dist_self]
        exact half_pos hδ₀
      · by_cases hnN : N ≤ n
        · rw [UCCounterexamplePoset.dist_eq]
          change |1 / ((n : ℝ) + 1) - 0| < δ₀ / 2
          rw [sub_zero, abs_of_pos (by positivity)]
          exact (one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast Nat.add_le_add_right hnN 1)).trans_lt h1N
        · exfalso
          have hn_le : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast (lt_of_not_ge hnN).le
          have hrN_le : rN ≤ 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) :=
            one_div_le_one_div_of_le (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
          have hδ_le : δ ≤ rN := (min_le_right _ _).trans (min_le_right _ _)
          linarith [dist_invSuccPt_ge n (Ne.symm hEq)]
      · exfalso
        linarith [dist_tailPt_ge_one n (Ne.symm hEq), min_le_left 1 (min (δ₀ / 2) rN)]
    have hv_near : dist v UCCounterexamplePoset.zeroPt < δ₀ := by
      calc dist v UCCounterexamplePoset.zeroPt ≤
            dist v u + dist u UCCounterexamplePoset.zeroPt := dist_triangle _ _ _
        _ = dist u v + dist u UCCounterexamplePoset.zeroPt := by rw [dist_comm v u]
        _ < δ + δ₀ / 2 := add_lt_add huv hu_near
        _ ≤ δ₀ / 2 + δ₀ / 2 :=
            add_le_add_left ((min_le_right _ _).trans (min_le_left _ _)) (δ₀ / 2)
        _ = δ₀ := add_halves δ₀
    have hgu : dist (g u) (g UCCounterexamplePoset.zeroPt) < ε / 2 :=
      hcont (hu_near.trans (half_lt_self hδ₀))
    have hgv : dist (g v) (g UCCounterexamplePoset.zeroPt) < ε / 2 := hcont hv_near
    calc dist (g u) (g v) ≤
          dist (g u) (g UCCounterexamplePoset.zeroPt) +
            dist (g UCCounterexamplePoset.zeroPt) (g v) := dist_triangle _ _ _
      _ = dist (g u) (g UCCounterexamplePoset.zeroPt) +
            dist (g v) (g UCCounterexamplePoset.zeroPt) := by rw [dist_comm _ (g v)]
      _ < ε / 2 + ε / 2 := add_lt_add hgu hgv
      _ = ε := add_halves ε

/-- `UCCounterexamplePoset` satisfies `Order.IsNormallyOrderedSpace`. -/
theorem isNormallyOrderedSpace_ucCounterexamplePoset :
    Order.IsNormallyOrderedSpace UCCounterexamplePoset := by
  rw [Order.isNormallyOrderedSpace_iff]
  intro A B hACl hALow hBCl hBUp hDisj
  by_cases h0A : UCCounterexamplePoset.zeroPt ∈ A
  · have h0B : UCCounterexamplePoset.zeroPt ∉ B := Set.disjoint_left.mp hDisj h0A
    exact ⟨Bᶜ, B, hBCl.isOpen_compl, hBUp.compl, isOpen_of_zeroPt_notMem h0B, hBUp,
      hDisj.subset_compl_right, Set.Subset.rfl, disjoint_compl_left⟩
  · exact ⟨A, Aᶜ, isOpen_of_zeroPt_notMem h0A, hALow, hACl.isOpen_compl, hALow.compl,
      Set.Subset.rfl, hDisj.subset_compl_left, disjoint_compl_right⟩

/-- `UCCounterexamplePoset` is a normally ordered topological poset. -/
theorem isNormallyOrderedPoset_ucCounterexamplePoset :
    IsNormallyOrderedPoset UCCounterexamplePoset :=
  (isNormallyOrderedPoset_def UCCounterexamplePoset).mpr
    ⟨isNormallyOrderedSpace_ucCounterexamplePoset,
      (isMetricPoset_def UCCounterexamplePoset).mp isMetricPoset_ucCounterexamplePoset⟩

/-- `UCCounterexamplePoset` fails to have the monotone uniform extension property: on the closed
subset `{0} ∪ {n + 2 : n ∈ ℕ}`, the bounded `1`-Lipschitz monotone map sending `0 ↦ 1` and
`n + 2 ↦ 0` admits no continuous (hence no uniformly continuous) monotone extension. -/
theorem not_hasMonotoneUniformExtensionProperty_ucCounterexamplePoset :
    ¬ HasMonotoneUniformExtensionProperty UCCounterexamplePoset := by
  classical
  intro hExt
  let S : Set UCCounterexamplePoset :=
    {u | u = UCCounterexamplePoset.zeroPt ∨ ∃ n : ℕ, u = UCCounterexamplePoset.tailPt n}
  have hS_cl : IsClosed S := isClosed_of_zeroPt_mem (Or.inl rfl)
  let f : S → ℝ := fun s ↦
    if (s : UCCounterexamplePoset) = UCCounterexamplePoset.zeroPt then 1 else 0
  have hf_mono : Monotone f := by
    intro a b hab
    rcases UCCounterexamplePoset.le_iff.mp hab with hEq | ⟨n, han, _⟩
    · rw [Subtype.ext hEq]
    · exfalso
      rcases a.2 with ha0 | ⟨m, ham⟩
      · have hval : (0 : ℝ) = 1 / ((n : ℝ) + 1) :=
          (congrArg UCCounterexamplePoset.val ha0).symm.trans han
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      · have hval : (m : ℝ) + 2 = 1 / ((n : ℝ) + 1) :=
          (congrArg UCCounterexamplePoset.val ham).symm.trans han
        linarith [inv_add_one_lt_add_two n m]
  have hf_bdd : Bornology.IsBounded (Set.range f) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩
    rintro _ ⟨s, rfl⟩
    dsimp [f]
    split_ifs <;> norm_num
  have hf_uc : UniformContinuous f := by
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    refine ⟨1, zero_lt_one, fun {a b} hab ↦ ?_⟩
    have hEq : a = b := by
      by_contra hne
      have hne_val : (a : UCCounterexamplePoset) ≠ (b : UCCounterexamplePoset) :=
        fun h ↦ hne (Subtype.ext h)
      rcases a.2 with ha0 | ⟨n, han⟩
      · rcases b.2 with hb0 | ⟨m, hbm⟩
        · exact hne_val (ha0.trans hb0.symm)
        · have hge : 1 ≤ dist (b : UCCounterexamplePoset) a := by
            rw [hbm]
            exact dist_tailPt_ge_one m (hbm ▸ hne_val)
          rw [Subtype.dist_eq, dist_comm] at hab
          linarith
      · have hge : 1 ≤ dist (a : UCCounterexamplePoset) b := by
          rw [han]
          exact dist_tailPt_ge_one n (han ▸ hne_val.symm)
        rw [Subtype.dist_eq] at hab
        linarith
    rw [hEq, dist_self]
    exact hε
  obtain ⟨F, hF_mono, hF_uc, hF_eq⟩ := hExt S hS_cl f hf_mono hf_bdd hf_uc
  have hF0 : F UCCounterexamplePoset.zeroPt = 1 := by
    simpa [f] using hF_eq ⟨UCCounterexamplePoset.zeroPt, Or.inl rfl⟩
  have hF_tail : ∀ n : ℕ, F (UCCounterexamplePoset.tailPt n) = 0 := by
    intro n
    have hne : UCCounterexamplePoset.tailPt n ≠ UCCounterexamplePoset.zeroPt := fun hEq ↦ by
      have hval : (n : ℝ) + 2 = 0 := congrArg UCCounterexamplePoset.val hEq
      linarith [Nat.cast_nonneg (α := ℝ) n]
    simpa [f, hne] using hF_eq ⟨UCCounterexamplePoset.tailPt n, Or.inr ⟨n, rfl⟩⟩
  obtain ⟨δ, hδ, hcont⟩ :=
    Metric.continuousAt_iff.mp hF_uc.continuous.continuousAt (1 / 2) (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  have hdist_n : dist (UCCounterexamplePoset.invSuccPt n) UCCounterexamplePoset.zeroPt < δ := by
    rw [UCCounterexamplePoset.dist_eq]
    change |1 / ((n : ℝ) + 1) - 0| < δ
    rw [sub_zero, abs_of_pos (by positivity)]
    exact one_div_nat_add_one_lt hδ hn
  have hnear := hcont hdist_n
  rw [hF0, Real.dist_eq] at hnear
  have hle_zero : F (UCCounterexamplePoset.invSuccPt n) ≤ 0 := by
    rw [← hF_tail n]
    exact hF_mono (UCCounterexamplePoset.le_iff.mpr (Or.inr ⟨n, rfl, rfl⟩))
  linarith [(abs_lt.mp hnear).1]

/-- Sharp compact-domain theorem on normally ordered UC metric posets: every continuous monotone
real-valued map on a compact subset `S ⊆ X` extends to a monotone uniformly continuous map on
`X`. -/
theorem exists_monotone_uniformContinuous_extension_of_isUCSpace_isCompact {X : Type*}
    [MetricSpace X] [PartialOrder X] (hPoset : IsNormallyOrderedPoset X) (hUC : IsUCSpace X)
    {S : Set X} (hS : IsCompact S) {f : S → ℝ} (hf_mono : Monotone f) (hf_cont : Continuous f) :
    ∃ F : X → ℝ, Monotone F ∧ UniformContinuous F ∧ ∀ s : S, F s = f s := by
  obtain ⟨F, hF_cont, hF_mono, hF_eq⟩ := nachbin_extension hPoset hS hf_cont hf_mono
  exact ⟨F, hF_mono, (isUCSpace_def X).mp hUC F hF_cont, hF_eq⟩

/-- Sharp closed-closure criterion for `HasMonotoneUniformExtensionProperty` on normally ordered
UC-spaces: if decreasing and increasing closures of closed subsets of `X` are closed, then `X` has
the monotone uniform extension property. -/
theorem hasMonotoneUniformExtensionProperty_of_isUCSpace_closed_closures {X : Type*}
    [MetricSpace X] [PartialOrder X] [Order.IsNormallyOrderedSpace X] (hUC : IsUCSpace X)
    (hClos : ∀ A : Set X, IsClosed A →
      IsClosed (decreasingClosure A) ∧ IsClosed (increasingClosure A)) :
    HasMonotoneUniformExtensionProperty X := by
  intro S hS_cl f hf_mono hf_bdd hf_uc
  have hClosS : ∀ E : Set S, IsClosed E →
      IsClosed (decreasingClosure ((Subtype.val : S → X) '' E)) ∧
      IsClosed (increasingClosure ((Subtype.val : S → X) '' E)) := by
    intro E hE
    rcases isClosed_induced_iff.mp hE with ⟨C, hC_cl, rfl⟩
    have hImgEq : (Subtype.val : S → X) '' (Subtype.val ⁻¹' C) = S ∩ C := by
      ext x
      simp
    rw [hImgEq]
    exact hClos (S ∩ C) (hS_cl.inter hC_cl)
  obtain ⟨F, hF_cont, hF_mono, _, hF_eq⟩ :=
    exists_continuous_monotone_extension_of_closed_closures hClosS
      hf_uc.continuous hf_mono hf_bdd.bddBelow hf_bdd.bddAbove
  exact ⟨F, hF_mono, (isUCSpace_def X).mp hUC F hF_cont, hF_eq⟩

/-- Every compact normally ordered metric poset has the monotone uniform extension property. -/
theorem hasMonotoneUniformExtensionProperty_of_compactSpace {X : Type*} [MetricSpace X]
    [PartialOrder X] [CompactSpace X] (hPoset : IsNormallyOrderedPoset X) :
    HasMonotoneUniformExtensionProperty X := by
  obtain ⟨hNorm, _⟩ := (isNormallyOrderedPoset_iff X).mp hPoset
  exact @hasMonotoneUniformExtensionProperty_of_isUCSpace_closed_closures X _ _ hNorm
    (isUCSpace_of_compactSpace X) fun _ hA ↦
      ⟨by simpa [decreasingClosure_eq_lowerClosure] using hA.isCompact.isClosed_lowerClosure,
        by simpa [increasingClosure_eq_upperClosure] using hA.isCompact.isClosed_upperClosure⟩

/-- Every discrete UC metric poset has the monotone uniform extension property. -/
theorem hasMonotoneUniformExtensionProperty_of_discreteTopology_isUCSpace {X : Type*}
    [MetricSpace X] [PartialOrder X] [DiscreteTopology X] (hUC : IsUCSpace X) :
    HasMonotoneUniformExtensionProperty X := by
  have hNorm : Order.IsNormallyOrderedSpace X := by
    rw [Order.isNormallyOrderedSpace_iff]
    intro A B _ hALow _ hBUp hDisj
    exact ⟨A, B, isOpen_discrete A, hALow, isOpen_discrete B, hBUp,
      Set.Subset.rfl, Set.Subset.rfl, hDisj⟩
  exact @hasMonotoneUniformExtensionProperty_of_isUCSpace_closed_closures X _ _ hNorm hUC
    fun A _ ↦ ⟨isClosed_discrete (decreasingClosure A), isClosed_discrete (increasingClosure A)⟩

end UCCounterexampleAndRepairs

end Papers.arxiv_2305_00511
