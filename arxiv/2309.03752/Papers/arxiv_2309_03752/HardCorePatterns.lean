module

/- Source paper attribution (adapted work):
M. N. M. van Lieshout, "Optimal decision rules for marked point process models",
arXiv:2309.03752 (v1, 2023-09-07), https://arxiv.org/abs/2309.03752.
Copyright © 2023 M. N. M. van Lieshout.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Sec. 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the author or licensor is implied. See README.md. -/

public import Papers.arxiv_2309_03752.Patterns

import Mathlib.Topology.MetricSpace.CoveringNumbers

/-!
# Hard-Core Marked Point Patterns `𝒳_K` and Uniform Packing Bounds

This module formalizes the hard-core marked point pattern state space `𝒳_K`
(`HardCorePattern W K`), its standard Borel measurability, its measurable embedding into
`SimpleMarkedPattern W K`, measurable finite-action argmax selection, the stationary mark-sum
reward `hardCoreMarkReward`, the closed-ball exclusion union `U_K(a)` (`unionBall`), and the
uniform cardinality and reward packing bounds for `arXiv:2309.03752v1` (Section 3.1).

## Main declarations

- `Papers.arxiv_2309_03752.IsHardCoreMarkedSet`,
  `Papers.arxiv_2309_03752.HardCorePattern`: state space `𝒳_K` of finite marked
  point patterns on `W ⊆ ℝ²` with marks in `[0, K]` and pairwise spatial distance `> K`.
- `Papers.arxiv_2309_03752.measurableSet_isHardCoreMarkedSet`,
  `Papers.arxiv_2309_03752.standardBorelSpace_hardCorePattern`,
  `Papers.arxiv_2309_03752.HardCorePattern.measurableEmbedding_toSimple`: Borel and
  standard Borel structure on `HardCorePattern W K`.
- `Papers.arxiv_2309_03752.HardCorePattern.actions`,
  `Papers.arxiv_2309_03752.HardCorePattern.subOfMask`,
  `Papers.arxiv_2309_03752.HardCorePattern.exists_measurable_argmax_actions`,
  `Papers.arxiv_2309_03752.HardCorePattern.exists_measurable_argmax_actions_real`:
  finite action space `A(x)` and measurable finite-action argmax selection on `𝒳_K`.
- `Papers.arxiv_2309_03752.hardCoreMarkReward`,
  `Papers.arxiv_2309_03752.unionBall`,
  `Papers.arxiv_2309_03752.volume_inter_unionBall_le`,
  `Papers.arxiv_2309_03752.exists_card_le_hardCorePattern`,
  `Papers.arxiv_2309_03752.exists_hardCoreMarkReward_le`: mark-sum reward, exclusion
  union `U_K(a)`, volume subadditivity, and uniform cardinality and reward bounds on compact `W`.

## Source correspondence

- `mdp-arxiv.tex` (`arXiv:2309.03752v1`), Section 3.1
  (lines 528–539, 564–576, 683, 690–697): `IsHardCoreMarkedSet`,
  `HardCorePattern`, `standardBorelSpace_hardCorePattern`, `HardCorePattern.actions`,
  `HardCorePattern.exists_measurable_argmax_actions`,
  `HardCorePattern.exists_measurable_argmax_actions_real`, `hardCoreMarkReward`, `unionBall`,
  `volume_inter_unionBall_le`, `exists_card_le_hardCorePattern`, `exists_hardCoreMarkReward_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_03752

open Bornology Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology


/-! ### 1. Hard-core marked sets and state space `𝒳_K` (`HardCorePattern W K`) -/

/-- A subset `s ⊆ Plane × Mark K` is a hard-core marked set on `W` if all spatial locations lie in
`W` and every pair of distinct marked points has spatial Euclidean distance strictly greater than
`K`. -/
@[expose]
def IsHardCoreMarkedSet (W : Set Plane) (K : ℝ) (s : Set (Plane × Mark K)) : Prop :=
  s ⊆ W ×ˢ Set.univ ∧ ∀ ⦃p₁⦄, p₁ ∈ s → ∀ ⦃p₂⦄, p₂ ∈ s → p₁ ≠ p₂ → K < dist p₁.1 p₂.1

/-- Defining equation for `IsHardCoreMarkedSet`. -/
theorem isHardCoreMarkedSet_def (W : Set Plane) (K : ℝ) (s : Set (Plane × Mark K)) :
    IsHardCoreMarkedSet W K s =
      (s ⊆ W ×ˢ Set.univ ∧
        ∀ ⦃p₁⦄, p₁ ∈ s → ∀ ⦃p₂⦄, p₂ ∈ s → p₁ ≠ p₂ → K < dist p₁.1 p₂.1) := (rfl)

@[grind =]
theorem isHardCoreMarkedSet_iff {W : Set Plane} {K : ℝ} {s : Set (Plane × Mark K)} :
    IsHardCoreMarkedSet W K s ↔
      s ⊆ W ×ˢ Set.univ ∧ ∀ ⦃p₁⦄, p₁ ∈ s → ∀ ⦃p₂⦄, p₂ ∈ s → p₁ ≠ p₂ → K < dist p₁.1 p₂.1 :=
  Iff.rfl

/-- Subset heredity of `IsHardCoreMarkedSet`. -/
theorem IsHardCoreMarkedSet.subset {W : Set Plane} {K : ℝ} {s₁ s₂ : Set (Plane × Mark K)}
    (h : IsHardCoreMarkedSet W K s₂) (hsub : s₁ ⊆ s₂) : IsHardCoreMarkedSet W K s₁ :=
  ⟨hsub.trans h.1, fun _ hp₁ _ hp₂ hne ↦ h.2 (hsub hp₁) (hsub hp₂) hne⟩

/-- When `0 ≤ K`, every hard-core marked set is a simple marked set. -/
theorem IsHardCoreMarkedSet.isSimpleMarkedSet {W : Set Plane} {K : ℝ} (hK : 0 ≤ K)
    {s : Set (Plane × Mark K)} (hs : IsHardCoreMarkedSet W K s) : IsSimpleMarkedSet W K s :=
  ⟨hs.1, fun p₁ hp₁ p₂ hp₂ heq ↦ by_contra fun hne ↦ by
    have hlt := hs.2 hp₁ hp₂ hne; rw [heq, dist_self] at hlt; linarith⟩

/-- Empty set is hard-core marked on any window `W`. -/
theorem isHardCoreMarkedSet_empty (W : Set Plane) (K : ℝ) : IsHardCoreMarkedSet W K ∅ :=
  ⟨empty_subset _, fun _ hp ↦ False.elim hp⟩

/-- Characterization of singleton hard-core marked sets `{p}`. -/
@[grind =]
theorem isHardCoreMarkedSet_singleton_iff {W : Set Plane} {K : ℝ} {p : Plane × Mark K} :
    IsHardCoreMarkedSet W K {p} ↔ p.1 ∈ W := by
  simp [IsHardCoreMarkedSet]

/-- Measurability of `{ω | IsHardCoreMarkedSet W K ω.pts}` in `PointConfig (Plane × Mark K)` for
compact spatial windows `W`. -/
theorem measurableSet_isHardCoreMarkedSet {W : Set Plane} (hW : IsCompact W) (K : ℝ) :
    MeasurableSet {ω : PointConfig (Plane × Mark K) | IsHardCoreMarkedSet W K ω.pts} := by
  have hdist_m : MeasurableSet {q : (Plane × Mark K) × (Plane × Mark K) |
      dist q.1.1 q.2.1 ≤ K} :=
    measurableSet_le (Continuous.measurable (continuous_fst.fst.dist continuous_snd.fst))
      measurable_const
  convert measurableSet_pts_subset_and_pairwise hW K hdist_m using 1
  ext ω; simp [IsHardCoreMarkedSet, not_le]

/-- Hard-core marked point pattern state space `𝒳_K` on `W ⊆ ℝ²` with marks in `[0, K]`. -/
@[ext]
structure HardCorePattern (W : Set Plane) (K : ℝ) where
  /-- Underlying point configuration in `Plane × Mark K`. -/
  cfg : PointConfig (Plane × Mark K)
  /-- Window containment and strict hard-core separation `dist p₁.1 p₂.1 > K`. -/
  isHardCoreMarked : IsHardCoreMarkedSet W K cfg.pts

/-- Induced `σ`-algebra on `HardCorePattern W K` pulled back from `PointConfig`. -/
instance instMeasurableSpaceHardCorePattern (W : Set Plane) (K : ℝ) :
    MeasurableSpace (HardCorePattern W K) :=
  MeasurableSpace.comap HardCorePattern.cfg inferInstance

namespace HardCorePattern

@[simp]
theorem cfg_mk {W : Set Plane} {K : ℝ} (ω : PointConfig (Plane × Mark K))
    (hω : IsHardCoreMarkedSet W K ω.pts) : (mk ω hω).cfg = ω := (rfl)

/-- Injectivity of `HardCorePattern.cfg`. -/
theorem cfg_injective {W : Set Plane} {K : ℝ} :
    Function.Injective (cfg (W := W) (K := K)) :=
  fun _ _ h ↦ HardCorePattern.ext h

/-- Set-level extensionality for `HardCorePattern`. -/
theorem ext_pts {W : Set Plane} {K : ℝ} {x y : HardCorePattern W K}
    (h : x.cfg.pts = y.cfg.pts) : x = y :=
  HardCorePattern.ext (PointConfig.ext h)

/-- Measurability of `HardCorePattern.cfg`. -/
@[fun_prop]
theorem measurable_cfg {W : Set Plane} {K : ℝ} :
    Measurable (cfg (W := W) (K := K)) :=
  Measurable.of_comap_le le_rfl

/-- Characterization of measurable maps into `HardCorePattern W K`. -/
theorem measurable_to_iff {α : Type*} [MeasurableSpace α] {W : Set Plane} {K : ℝ}
    {f : α → HardCorePattern W K} :
    Measurable f ↔ Measurable fun a ↦ (f a).cfg := by
  rw [instMeasurableSpaceHardCorePattern, measurable_iff_comap_le, MeasurableSpace.comap_comp]
  exact ⟨Measurable.of_comap_le, fun h ↦ h.comap_le⟩

/-- Canonical measurable equivalence with `{ω : PointConfig _ // IsHardCoreMarkedSet W K ω.pts}`. -/
def measurableEquivSubtype (W : Set Plane) (K : ℝ) :
    HardCorePattern W K ≃ᵐ
      {ω : PointConfig (Plane × Mark K) // IsHardCoreMarkedSet W K ω.pts} where
  toFun x := ⟨x.cfg, x.isHardCoreMarked⟩
  invFun ω := ⟨ω.1, ω.2⟩
  left_inv _ := (rfl)
  right_inv _ := (rfl)
  measurable_toFun := Measurable.subtype_mk measurable_cfg
  measurable_invFun := measurable_to_iff.mpr measurable_subtype_coe

/-- Measurable embedding of `HardCorePattern W K` into `PointConfig (Plane × Mark K)` for
compact `W`. -/
theorem measurableEmbedding_cfg {W : Set Plane} (hW : IsCompact W) (K : ℝ) :
    MeasurableEmbedding (cfg (W := W) (K := K)) :=
  (MeasurableEmbedding.subtype_coe (measurableSet_isHardCoreMarkedSet hW K)).comp
    (measurableEquivSubtype W K).measurableEmbedding

end HardCorePattern

/-- `HardCorePattern W K` is countably separated. -/
instance instCountablySeparatedHardCorePattern (W : Set Plane) (K : ℝ) :
    MeasurableSpace.CountablySeparated (HardCorePattern W K) :=
  countablySeparated_of_measurable_injective HardCorePattern.measurable_cfg
    HardCorePattern.cfg_injective

/-- Singletons in `HardCorePattern W K` are measurable. -/
instance instMeasurableSingletonClassHardCorePattern (W : Set Plane) (K : ℝ) :
    MeasurableSingletonClass (HardCorePattern W K) :=
  measurableSingletonClass_of_measurable_injective HardCorePattern.measurable_cfg
    HardCorePattern.cfg_injective

/-- For any compact window `W ⊆ ℝ²`, `HardCorePattern W K` is a standard Borel space. -/
theorem standardBorelSpace_hardCorePattern {W : Set Plane} (hW : IsCompact W) (K : ℝ) :
    StandardBorelSpace (HardCorePattern W K) := by
  have : StandardBorelSpace {ω : PointConfig (Plane × Mark K) // IsHardCoreMarkedSet W K ω.pts} :=
    (measurableSet_isHardCoreMarkedSet hW K).standardBorel
  exact standardBorelSpace_of_measurableEquiv (HardCorePattern.measurableEquivSubtype W K).symm

/-- Typeclass wrapper equipping `HardCorePattern W K` with `StandardBorelSpace` under
`[Fact (IsCompact W)]`. -/
instance instStandardBorelSpaceHardCorePattern (W : Set Plane) [Fact (IsCompact W)] (K : ℝ) :
    StandardBorelSpace (HardCorePattern W K) :=
  standardBorelSpace_hardCorePattern Fact.out K

namespace HardCorePattern

/-- Inclusion of `HardCorePattern W K` into `SimpleMarkedPattern W K` when `0 ≤ K`. -/
@[expose]
def toSimple {W : Set Plane} {K : ℝ} (hK : 0 ≤ K) (x : HardCorePattern W K) :
    SimpleMarkedPattern W K :=
  ⟨x.cfg, x.isHardCoreMarked.isSimpleMarkedSet hK⟩

/-- Defining equation for `HardCorePattern.toSimple`. -/
theorem toSimple_def {W : Set Plane} {K : ℝ} (hK : 0 ≤ K) (x : HardCorePattern W K) :
    x.toSimple hK = ⟨x.cfg, x.isHardCoreMarked.isSimpleMarkedSet hK⟩ := rfl

@[simp, grind =]
theorem cfg_toSimple {W : Set Plane} {K : ℝ} (hK : 0 ≤ K) (x : HardCorePattern W K) :
    (x.toSimple hK).cfg = x.cfg := rfl

/-- Injectivity of `HardCorePattern.toSimple`. -/
theorem toSimple_injective {W : Set Plane} {K : ℝ} (hK : 0 ≤ K) :
    Function.Injective (toSimple (W := W) (K := K) hK) :=
  fun _ _ h ↦ HardCorePattern.ext (congrArg SimpleMarkedPattern.cfg h)

/-- Measurability of `HardCorePattern.toSimple`. -/
@[fun_prop]
theorem measurable_toSimple {W : Set Plane} {K : ℝ} (hK : 0 ≤ K) :
    Measurable (toSimple (W := W) (K := K) hK) :=
  SimpleMarkedPattern.measurable_to_iff.mpr measurable_cfg

/-- `HardCorePattern.toSimple` is a measurable embedding for compact `W` and `0 ≤ K`. -/
theorem measurableEmbedding_toSimple {W : Set Plane} {K : ℝ} (hW : IsCompact W) (hK : 0 ≤ K) :
    MeasurableEmbedding (toSimple (W := W) (K := K) hK) := by
  have : StandardBorelSpace (HardCorePattern W K) := standardBorelSpace_hardCorePattern hW K
  have : StandardBorelSpace (SimpleMarkedPattern W K) := standardBorelSpace_simpleMarkedPattern hW K
  exact (measurable_toSimple hK).measurableEmbedding (toSimple_injective hK)

/-- Finiteness of `x.cfg.pts` for `x : HardCorePattern W K` when `W` is compact. -/
theorem finite_pts {W : Set Plane} {K : ℝ} (hW : IsCompact W) (x : HardCorePattern W K) :
    x.cfg.pts.Finite :=
  (x.cfg.finite_inter (isBounded_windowProd hW K)).subset
    (subset_inter Subset.rfl x.isHardCoreMarked.1)

/-- Conversion of a hard-core pattern on compact `W` to a `Finset (Plane × Mark K)`. -/
@[expose]
def toFinset {W : Set Plane} {K : ℝ} (hW : IsCompact W) (x : HardCorePattern W K) :
    Finset (Plane × Mark K) :=
  (x.finite_pts hW).toFinset

/-- Defining equation for `HardCorePattern.toFinset`. -/
theorem toFinset_def {W : Set Plane} {K : ℝ} (hW : IsCompact W) (x : HardCorePattern W K) :
    x.toFinset hW = (x.finite_pts hW).toFinset := rfl

@[simp, grind =]
theorem mem_toFinset {W : Set Plane} {K : ℝ} (hW : IsCompact W) (x : HardCorePattern W K)
    {p : Plane × Mark K} : p ∈ x.toFinset hW ↔ p ∈ x.cfg.pts :=
  (x.finite_pts hW).mem_toFinset

@[simp, grind =]
theorem coe_toFinset {W : Set Plane} {K : ℝ} (hW : IsCompact W) (x : HardCorePattern W K) :
    (x.toFinset hW : Set (Plane × Mark K)) = x.cfg.pts :=
  (x.finite_pts hW).coe_toFinset

@[simp, grind =]
theorem toFinset_toSimple {W : Set Plane} {K : ℝ} (hW : IsCompact W) (hK : 0 ≤ K)
    (x : HardCorePattern W K) : (x.toSimple hK).toFinset hW = x.toFinset hW := by
  ext p; rw [SimpleMarkedPattern.mem_toFinset, mem_toFinset (x := x)]; rfl

/-- Construction of a `HardCorePattern W K` from a finite set satisfying `IsHardCoreMarkedSet`. -/
@[expose]
def ofFinset {W : Set Plane} {K : ℝ} (s : Finset (Plane × Mark K))
    (hs : IsHardCoreMarkedSet W K (s : Set (Plane × Mark K))) : HardCorePattern W K :=
  ⟨⟨(s : Set (Plane × Mark K)), IsLocallyFiniteSet.of_finite s.finite_toSet⟩, hs⟩

/-- Defining equation for `HardCorePattern.ofFinset`. -/
theorem ofFinset_def {W : Set Plane} {K : ℝ} (s : Finset (Plane × Mark K))
    (hs : IsHardCoreMarkedSet W K (s : Set (Plane × Mark K))) :
    ofFinset s hs =
      ⟨⟨(s : Set (Plane × Mark K)), IsLocallyFiniteSet.of_finite s.finite_toSet⟩, hs⟩ := rfl

@[simp, grind =]
theorem pts_ofFinset {W : Set Plane} {K : ℝ} (s : Finset (Plane × Mark K))
    (hs : IsHardCoreMarkedSet W K (s : Set (Plane × Mark K))) :
    (ofFinset s hs).cfg.pts = (s : Set (Plane × Mark K)) := rfl

@[simp, grind =]
theorem toFinset_ofFinset {W : Set Plane} {K : ℝ} (hW : IsCompact W)
    (s : Finset (Plane × Mark K)) (hs : IsHardCoreMarkedSet W K (s : Set (Plane × Mark K))) :
    (ofFinset s hs).toFinset hW = s := by
  ext p; simp

/-- Point count `n(x) = x.cfg.pts.ncard` of a hard-core pattern. -/
@[expose]
def card {W : Set Plane} {K : ℝ} (x : HardCorePattern W K) : ℕ :=
  x.cfg.pts.ncard

/-- Defining equation for `HardCorePattern.card`. -/
theorem card_def {W : Set Plane} {K : ℝ} (x : HardCorePattern W K) :
    x.card = x.cfg.pts.ncard := rfl

@[simp, grind =]
theorem card_toFinset {W : Set Plane} {K : ℝ} (hW : IsCompact W) (x : HardCorePattern W K) :
    (x.toFinset hW).card = x.card := by
  rw [← Set.ncard_coe_finset, coe_toFinset hW x, card_def x]

@[simp, grind =]
theorem card_toSimple {W : Set Plane} {K : ℝ} (hK : 0 ≤ K) (x : HardCorePattern W K) :
    (x.toSimple hK).card = x.card := rfl

/-- Measurability of `HardCorePattern.card`. -/
@[fun_prop]
theorem measurable_card {W : Set Plane} {K : ℝ} :
    Measurable (card (W := W) (K := K)) := by
  have heq : (card : HardCorePattern W K → ℕ) = fun x ↦ (x.cfg.pts ∩ Set.univ).ncard := by
    ext x; simp [card_def]
  rw [heq]
  exact (measurable_ncard_inter_pointConfig MeasurableSet.univ).comp measurable_cfg

/-- Empty hard-core pattern `∅ ∈ 𝒳_K`. -/
@[expose]
def empty {W : Set Plane} {K : ℝ} : HardCorePattern W K :=
  ⟨PointConfig.empty, by simp [isHardCoreMarkedSet_iff]⟩

/-- Defining equation for `HardCorePattern.empty`. -/
theorem empty_def {W : Set Plane} {K : ℝ} :
    (HardCorePattern.empty : HardCorePattern W K) =
      ⟨PointConfig.empty, by simp [isHardCoreMarkedSet_iff]⟩ := rfl

@[simp, grind =]
theorem cfg_empty {W : Set Plane} {K : ℝ} :
    (HardCorePattern.empty : HardCorePattern W K).cfg = PointConfig.empty := rfl

@[simp, grind =]
theorem toFinset_empty {W : Set Plane} {K : ℝ} (hW : IsCompact W) :
    (HardCorePattern.empty : HardCorePattern W K).toFinset hW = ∅ := by
  ext p; simp

@[simp, grind =]
theorem card_empty {W : Set Plane} {K : ℝ} :
    (HardCorePattern.empty : HardCorePattern W K).card = 0 := by
  simp [card_def]

@[simp, grind =]
theorem toSimple_empty {W : Set Plane} {K : ℝ} (hK : 0 ≤ K) :
    (HardCorePattern.empty : HardCorePattern W K).toSimple hK = SimpleMarkedPattern.empty := rfl

/-- `HardCorePattern W K` is inhabited by `empty`. -/
instance instInhabited (W : Set Plane) (K : ℝ) : Inhabited (HardCorePattern W K) := ⟨empty⟩

/-- Subset partial order `x ≤ y ↔ x.cfg.pts ⊆ y.cfg.pts` on `HardCorePattern W K`. -/
instance instPartialOrder (W : Set Plane) (K : ℝ) : PartialOrder (HardCorePattern W K) where
  le x y := x.cfg.pts ⊆ y.cfg.pts
  le_refl _ := Subset.rfl
  le_trans _ _ _ := Subset.trans
  le_antisymm _ _ h₁ h₂ := ext_pts (Subset.antisymm h₁ h₂)

@[simp, grind =]
theorem le_iff_subset {W : Set Plane} {K : ℝ} {x y : HardCorePattern W K} :
    x ≤ y ↔ x.cfg.pts ⊆ y.cfg.pts :=
  Iff.rfl

theorem toFinset_subset_iff_le {W : Set Plane} {K : ℝ} (hW : IsCompact W)
    {x y : HardCorePattern W K} :
    x.toFinset hW ⊆ y.toFinset hW ↔ x ≤ y := by
  rw [← Finset.coe_subset, coe_toFinset, coe_toFinset, le_iff_subset]

theorem empty_le {W : Set Plane} {K : ℝ} (x : HardCorePattern W K) : empty ≤ x := by
  rw [le_iff_subset (y := x)]; simp

/-- Finite action space `A(x) = {y ∈ 𝒳_K | y ⊆ x}` of all sub-patterns of `x ∈ 𝒳_K`. -/
@[expose]
def actions {W : Set Plane} {K : ℝ} (hW : IsCompact W) (x : HardCorePattern W K) :
    Finset (HardCorePattern W K) :=
  (x.toFinset hW).powerset.attach.map
    ⟨fun t ↦ ofFinset t.1 (x.isHardCoreMarked.subset
      ((Finset.coe_subset.mpr (Finset.mem_powerset.mp t.2)).trans (coe_toFinset hW x).le)),
     fun _ _ h ↦ Subtype.ext (Finset.coe_injective (congrArg (fun z ↦ z.cfg.pts) h))⟩

/-- Defining equation for `HardCorePattern.actions`. -/
theorem actions_def {W : Set Plane} {K : ℝ} (hW : IsCompact W) (x : HardCorePattern W K) :
    x.actions hW = (x.toFinset hW).powerset.attach.map
      ⟨fun t ↦ ofFinset t.1 (x.isHardCoreMarked.subset
        ((Finset.coe_subset.mpr (Finset.mem_powerset.mp t.2)).trans (coe_toFinset hW x).le)),
       fun _ _ h ↦ Subtype.ext (Finset.coe_injective (congrArg (fun z ↦ z.cfg.pts) h))⟩ := rfl

@[simp, grind =]
theorem mem_actions_iff {W : Set Plane} {K : ℝ} (hW : IsCompact W)
    {x a : HardCorePattern W K} :
    a ∈ x.actions hW ↔ a ≤ x := by
  rw [actions_def, Finset.mem_map]
  refine ⟨fun ⟨t, _, hta⟩ ↦ ?_,
    fun ha ↦ ⟨⟨a.toFinset hW, Finset.mem_powerset.mpr ((toFinset_subset_iff_le hW).mpr ha)⟩,
      Finset.mem_attach _ _, ext_pts (coe_toFinset hW a)⟩⟩
  rw [← hta]; change (t.1 : Set (Plane × Mark K)) ⊆ x.cfg.pts; rw [← coe_toFinset hW x]
  exact Finset.coe_subset.mpr (Finset.mem_powerset.mp t.2)

theorem empty_mem_actions {W : Set Plane} {K : ℝ} (hW : IsCompact W)
    (x : HardCorePattern W K) : empty ∈ x.actions hW :=
  (mem_actions_iff hW).mpr (empty_le x)

theorem self_mem_actions {W : Set Plane} {K : ℝ} (hW : IsCompact W)
    (x : HardCorePattern W K) : x ∈ x.actions hW :=
  (mem_actions_iff hW (x := x) (a := x)).mpr le_rfl

/-- Nonemptiness of the finite action set `A(x)` in `𝒳_K`. -/
theorem actions_nonempty {W : Set Plane} {K : ℝ} (hW : IsCompact W)
    (x : HardCorePattern W K) : (x.actions hW).Nonempty :=
  ⟨x, self_mem_actions hW x⟩

/-! ### 2. Measurable finite-action argmax selection on `HardCorePattern W K` -/

/-- Sub-pattern of `x : HardCorePattern W K` selected by `mask : Fin m → Bool` along the
strictly sorted enumeration of `x` when `x.cfg` has `m` points (returning `empty` otherwise). -/
@[expose]
def subOfMask {W : Set Plane} {K : ℝ} (m : ℕ) (mask : Fin m → Bool)
    (x : HardCorePattern W K) : HardCorePattern W K :=
  let _ := Classical.propDecidable
  if hx : x.cfg ∈ range (SortedTuple.toPointConfig (K := K) (m := m)) then
    ⟨⟨{p | ∃ i : Fin m, mask i = true ∧ decodeSortedRange m ⟨x.cfg, hx⟩ i = p},
      IsLocallyFiniteSet.of_finite ((finite_range (decodeSortedRange m ⟨x.cfg, hx⟩)).subset
        fun _ ⟨i, _, hi⟩ ↦ ⟨i, hi⟩)⟩,
     x.isHardCoreMarked.subset (by
      rintro _ ⟨i, _, rfl⟩
      rw [← range_decodeSortedRange m ⟨x.cfg, hx⟩]; exact ⟨i, rfl⟩)⟩
  else
    empty

/-- Defining equation for `HardCorePattern.subOfMask`. -/
theorem subOfMask_def {W : Set Plane} {K : ℝ} (m : ℕ) (mask : Fin m → Bool)
    (x : HardCorePattern W K) :
    x.subOfMask m mask =
      let _ := Classical.propDecidable
      if hx : x.cfg ∈ range (SortedTuple.toPointConfig (K := K) (m := m)) then
        ⟨⟨{p | ∃ i : Fin m, mask i = true ∧ decodeSortedRange m ⟨x.cfg, hx⟩ i = p},
          IsLocallyFiniteSet.of_finite ((finite_range (decodeSortedRange m ⟨x.cfg, hx⟩)).subset
            fun _ ⟨i, _, hi⟩ ↦ ⟨i, hi⟩)⟩,
         x.isHardCoreMarked.subset (by
          rintro _ ⟨i, _, rfl⟩
          rw [← range_decodeSortedRange m ⟨x.cfg, hx⟩]; exact ⟨i, rfl⟩)⟩
      else
        empty := (rfl)

/-- Measurability of `HardCorePattern.subOfMask`. -/
@[fun_prop]
theorem measurable_subOfMask {W : Set Plane} {K : ℝ} (m : ℕ)
    (mask : Fin m → Bool) :
    Measurable (subOfMask (W := W) (K := K) m mask) := by
  rw [measurable_to_iff]
  convert measurable_subOfMask_aux K m mask cfg measurable_cfg using 1
  ext x; dsimp only [subOfMask]; split_ifs <;> rfl

/-- `x.subOfMask m mask` is always a sub-pattern of `x`. -/
theorem subOfMask_le {W : Set Plane} {K : ℝ} (m : ℕ) (mask : Fin m → Bool)
    (x : HardCorePattern W K) : x.subOfMask m mask ≤ x := by
  rw [le_iff_subset]; dsimp only [subOfMask]; split_ifs with hx
  · rintro _ ⟨i, _, rfl⟩; rw [← range_decodeSortedRange m ⟨x.cfg, hx⟩]; exact ⟨i, rfl⟩
  · simp

/-- `x.subOfMask m mask` belongs to `x.actions hW`. -/
theorem subOfMask_mem_actions {W : Set Plane} {K : ℝ} (hW : IsCompact W) (m : ℕ)
    (mask : Fin m → Bool) (x : HardCorePattern W K) :
    x.subOfMask m mask ∈ x.actions hW :=
  (mem_actions_iff hW).mpr (subOfMask_le m mask x)

/-- When `x.card = m`, `mask ↦ x.subOfMask m mask` enumerates `(x.actions hW : Set _)`. -/
theorem range_subOfMask_eq_actions {W : Set Plane} {K : ℝ} (hW : IsCompact W) {m : ℕ}
    {x : HardCorePattern W K} (hx : x.card = m) :
    range (fun mask : Fin m → Bool ↦ x.subOfMask m mask) =
      (x.actions hW : Set (HardCorePattern W K)) := by
  classical
  have hmem : x.cfg ∈ range (SortedTuple.toPointConfig (K := K) (m := m)) := by
    rw [SortedTuple.range_toPointConfig]; exact ⟨x.finite_pts hW, hx⟩
  refine Subset.antisymm (by rintro _ ⟨mask, rfl⟩; exact subOfMask_mem_actions hW m mask x) ?_
  intro a ha
  have hsub : a.cfg.pts ⊆ x.cfg.pts := (mem_actions_iff hW).mp ha
  let u := decodeSortedRange m ⟨x.cfg, hmem⟩
  have hrange : range u = x.cfg.pts := range_decodeSortedRange m ⟨x.cfg, hmem⟩
  refine ⟨fun i ↦ decide (u i ∈ a.cfg.pts), ext_pts ?_⟩
  dsimp only [subOfMask]; rw [dite_eq_left hmem]
  ext p; simp only [mem_ofPred_eq, decide_eq_true_eq]
  refine ⟨fun ⟨i, hi, hip⟩ ↦ hip ▸ hi, fun hp ↦ ?_⟩
  obtain ⟨i, rfl⟩ := hrange.symm ▸ hsub hp
  exact ⟨i, hp, rfl⟩

/-- **Measurable finite-action argmax selection** on `HardCorePattern W K` (`ℝ≥0∞`-valued):
for compact `W` and jointly measurable
`Q : HardCorePattern W K × HardCorePattern W K → ℝ≥0∞`,
there exists a measurable selector `π` choosing an `actions hW x`-maximizer at every state `x`. -/
theorem exists_measurable_argmax_actions {W : Set Plane} {K : ℝ} (hW : IsCompact W)
    {Q : HardCorePattern W K × HardCorePattern W K → ℝ≥0∞} (hQ : Measurable Q) :
    ∃ π : HardCorePattern W K → HardCorePattern W K,
      Measurable π ∧ (∀ x, π x ∈ x.actions hW) ∧
        ∀ x, Q (x, π x) = (x.actions hW).sup' (x.actions_nonempty hW) (fun a ↦ Q (x, a)) :=
  exists_measurable_argmax_of_mask measurable_card (actions_nonempty hW) measurable_subOfMask
    (subOfMask_mem_actions hW) (range_subOfMask_eq_actions hW) hQ

/-- **Measurable finite-action argmax selection** on `HardCorePattern W K` (`ℝ`-valued):
for compact `W` and jointly measurable `Q : HardCorePattern W K × HardCorePattern W K → ℝ`,
there exists a measurable selector `π` choosing an `actions hW x`-maximizer at every state `x`. -/
theorem exists_measurable_argmax_actions_real {W : Set Plane} {K : ℝ} (hW : IsCompact W)
    {Q : HardCorePattern W K × HardCorePattern W K → ℝ} (hQ : Measurable Q) :
    ∃ π : HardCorePattern W K → HardCorePattern W K,
      Measurable π ∧ (∀ x, π x ∈ x.actions hW) ∧
        ∀ x, Q (x, π x) = (x.actions hW).sup' (x.actions_nonempty hW) (fun a ↦ Q (x, a)) :=
  exists_measurable_argmax_of_mask measurable_card (actions_nonempty hW) measurable_subOfMask
    (subOfMask_mem_actions hW) (range_subOfMask_eq_actions hW) hQ

end HardCorePattern

/-! ### 3. Hard-core reward, exclusion union `U_K(a)`, and uniform packing bounds -/

/-- Stationary mark-sum reward `r(x, a)` on `HardCorePattern W K`. -/
@[expose]
def hardCoreMarkReward {W : Set Plane} {K : ℝ} (hW : IsCompact W) (R : ℝ)
    (x a : HardCorePattern W K) : ℝ := by
  classical
  exact R * ∑ p ∈ x.toFinset hW \ a.toFinset hW, (p.2 : ℝ)

/-- Defining equation for `hardCoreMarkReward`. -/
theorem hardCoreMarkReward_def {W : Set Plane} {K : ℝ} (hW : IsCompact W) (R : ℝ)
    (x a : HardCorePattern W K) :
    hardCoreMarkReward hW R x a = by
      classical
      exact R * ∑ p ∈ x.toFinset hW \ a.toFinset hW, (p.2 : ℝ) := (rfl)

/-- Compatibility of `hardCoreMarkReward` with `markReward` along `HardCorePattern.toSimple`. -/
@[simp, grind =]
theorem hardCoreMarkReward_eq_markReward_toSimple {W : Set Plane} {K : ℝ} (hW : IsCompact W)
    (hK : 0 ≤ K) (R : ℝ) (x a : HardCorePattern W K) :
    hardCoreMarkReward hW R x a = markReward hW R (x.toSimple hK) (a.toSimple hK) := by
  classical
  simp only [hardCoreMarkReward_def, markReward_def, HardCorePattern.toFinset_toSimple]

@[simp, grind =]
theorem hardCoreMarkReward_self {W : Set Plane} {K : ℝ} (hW : IsCompact W) (R : ℝ)
    (x : HardCorePattern W K) : hardCoreMarkReward hW R x x = 0 := by
  rw [hardCoreMarkReward_def hW R x x]; simp

@[simp, grind =]
theorem hardCoreMarkReward_empty_right {W : Set Plane} {K : ℝ} (hW : IsCompact W) (R : ℝ)
    (x : HardCorePattern W K) :
    hardCoreMarkReward hW R x HardCorePattern.empty = R * ∑ p ∈ x.toFinset hW, (p.2 : ℝ) := by
  rw [hardCoreMarkReward_def hW R x]; simp

/-- Nonnegativity of `hardCoreMarkReward` when `0 ≤ R`. -/
theorem hardCoreMarkReward_nonneg {W : Set Plane} {K : ℝ} (hW : IsCompact W) {R : ℝ}
    (hR : 0 ≤ R) (x a : HardCorePattern W K) : 0 ≤ hardCoreMarkReward hW R x a := by
  rw [hardCoreMarkReward_def]
  exact mul_nonneg hR (Finset.sum_nonneg fun p _ ↦ p.2.2.1)

/-- Joint measurability of `(x, a) ↦ hardCoreMarkReward hW R x a` when `0 ≤ K`. -/
@[fun_prop]
theorem measurable_hardCoreMarkReward {W : Set Plane} {K : ℝ} (hW : IsCompact W) (hK : 0 ≤ K)
    (R : ℝ) : Measurable (Function.uncurry (hardCoreMarkReward (W := W) (K := K) hW R)) := by
  have heq : Function.uncurry (hardCoreMarkReward (W := W) (K := K) hW R) =
      Function.uncurry (markReward hW R) ∘
        Prod.map (HardCorePattern.toSimple hK) (HardCorePattern.toSimple hK) := by
    ext ⟨x, a⟩
    exact hardCoreMarkReward_eq_markReward_toSimple hW hK R x a
  rw [heq]
  exact (measurable_markReward hW R).comp
    ((HardCorePattern.measurable_toSimple hK).prodMap (HardCorePattern.measurable_toSimple hK))

/-- Closed-ball exclusion union `U_K(a) = ⋃_{p ∈ a} closedBall p.1 K` around the retained points
of `a : HardCorePattern W K`. -/
@[expose]
def unionBall {W : Set Plane} (hW : IsCompact W) (K : ℝ) (a : HardCorePattern W K) : Set Plane :=
  ⋃ p ∈ a.toFinset hW, Metric.closedBall p.1 K

/-- Defining equation for `unionBall`. -/
theorem unionBall_def {W : Set Plane} (hW : IsCompact W) (K : ℝ) (a : HardCorePattern W K) :
    unionBall hW K a = ⋃ p ∈ a.toFinset hW, Metric.closedBall p.1 K := rfl

@[grind =]
theorem mem_unionBall_iff {W : Set Plane} (hW : IsCompact W) {K : ℝ} {a : HardCorePattern W K}
    {w : Plane} : w ∈ unionBall hW K a ↔ ∃ p ∈ a.cfg.pts, dist w p.1 ≤ K := by
  simp [unionBall_def, Metric.mem_closedBall]

@[simp, grind =]
theorem unionBall_empty {W : Set Plane} (hW : IsCompact W) (K : ℝ) :
    unionBall hW K (HardCorePattern.empty : HardCorePattern W K) = ∅ := by
  simp [unionBall_def]

/-- Compactness of `unionBall hW K a`. -/
theorem isCompact_unionBall {W : Set Plane} (hW : IsCompact W) (K : ℝ)
    (a : HardCorePattern W K) : IsCompact (unionBall hW K a) :=
  (a.toFinset hW).finite_toSet.isCompact_biUnion fun p _ ↦ isCompact_closedBall p.1 K

/-- Borel measurability of `unionBall hW K a`. -/
theorem measurableSet_unionBall {W : Set Plane} (hW : IsCompact W) (K : ℝ)
    (a : HardCorePattern W K) : MeasurableSet (unionBall hW K a) :=
  (isCompact_unionBall hW K a).isClosed.measurableSet

/-- Finite subadditivity of `volume (W ∩ unionBall hW K a)` across the points of `a`. -/
theorem volume_inter_unionBall_le {W : Set Plane} (hW : IsCompact W) (K : ℝ)
    (a : HardCorePattern W K) :
    volume (W ∩ unionBall hW K a) ≤
      ∑ p ∈ a.toFinset hW, volume (W ∩ Metric.closedBall p.1 K) := by
  rw [unionBall_def, inter_iUnion₂]
  exact measure_biUnion_finset_le (a.toFinset hW) fun p ↦ W ∩ Metric.closedBall p.1 K

/-- **Uniform cardinality bound on `HardCorePattern W K`**: on any compact spatial window `W ⊆ ℝ²`
with hard-core distance `K > 0`, there is a finite uniform upper bound `N` on `x.card` across all
`x : HardCorePattern W K`. -/
theorem exists_card_le_hardCorePattern {W : Set Plane} (hW : IsCompact W) {K : ℝ} (hK : 0 < K) :
    ∃ N : ℕ, ∀ x : HardCorePattern W K, x.card ≤ N := by
  let r : ℝ≥0 := ⟨K / 2, by positivity⟩
  have hr_ne : r ≠ 0 := by
    intro h0
    have hr0 : (r : ℝ) = 0 := congrArg NNReal.toReal h0
    have hK2 : K / 2 = 0 := hr0
    linarith
  obtain ⟨C, _, hCfin, hCcov⟩ := Metric.exists_finite_isCover_of_isCompact hr_ne hW
  refine ⟨C.ncard, fun x ↦ ?_⟩
  have hinj_fst : Set.InjOn Prod.fst x.cfg.pts :=
    (x.isHardCoreMarked.isSimpleMarkedSet hK.le).injOn_fst
  have hsub : Prod.fst '' x.cfg.pts ⊆ W := by
    rintro _ ⟨p, hp, rfl⟩; exact (x.isHardCoreMarked.1 hp).1
  have hsep : Metric.IsSeparated (2 * r) (Prod.fst '' x.cfg.pts) := by
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ hne
    have hgt : K < dist p₁.1 p₂.1 := x.isHardCoreMarked.2 hp₁ hp₂ fun h ↦ hne (congrArg Prod.fst h)
    rw [edist_dist]
    have h2r : (2 * (r : ℝ≥0∞)) = ENNReal.ofReal K := by
      rw [show (r : ℝ≥0∞) = ENNReal.ofReal (r : ℝ) from (ENNReal.ofReal_coe_nnreal).symm]
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      change (2 : ℝ) * (K / 2) = K
      ring
    rw [h2r]
    exact (ENNReal.ofReal_lt_ofReal_iff (hK.trans hgt)).mpr hgt
  have henc : (Prod.fst '' x.cfg.pts).encard ≤ C.encard :=
    ((hsep.encard_le_packingNumber hsub).trans
      (Metric.packingNumber_two_mul_le_externalCoveringNumber r W)).trans
      hCcov.externalCoveringNumber_le_encard
  rw [hinj_fst.encard_image, ← (x.finite_pts hW).cast_ncard_eq, ← hCfin.cast_ncard_eq,
    Nat.cast_le] at henc
  exact henc

/-- **Uniform reward bound on `HardCorePattern W K`**: on any compact spatial window `W ⊆ ℝ²`
with `0 ≤ R` and `0 < K`, `hardCoreMarkReward hW R` is uniformly bounded above across all pairs
`(x, a)`. -/
theorem exists_hardCoreMarkReward_le {W : Set Plane} (hW : IsCompact W) {R K : ℝ}
    (hR : 0 ≤ R) (hK : 0 < K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x a : HardCorePattern W K, hardCoreMarkReward hW R x a ≤ B := by
  obtain ⟨N, hN⟩ := exists_card_le_hardCorePattern hW hK
  refine ⟨R * K * N, by positivity, fun x a ↦ ?_⟩
  rw [hardCoreMarkReward_eq_markReward_toSimple hW hK.le]
  calc markReward hW R (x.toSimple hK.le) (a.toSimple hK.le)
      ≤ R * K * (x.toSimple hK.le).card := markReward_le_mul_card hW hR _ _
    _ = R * K * x.card := by rw [HardCorePattern.card_toSimple]
    _ ≤ R * K * N :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hN x)) (mul_nonneg hR hK.le)

end Papers.arxiv_2309_03752
