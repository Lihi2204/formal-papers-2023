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

public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Papers.arxiv_2305_00511.Defs

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Papers.arxiv_2305_00511.LipschitzExtension

/-!
# Functional Representations of Radial Orders

This module formalizes multi-utility and single-function representations of radial partial orders,
radially convex linear orders, and closed total preorders on metric spaces under standard Lean
axioms.

Throughout the formalization, the source order `(X, ≽)` is represented using Mathlib's standard `≤`
convention so that `x ≽ y` corresponds to `y ≤ x` (and `x ≻ y` corresponds to `y < x`).

## Main declarations

* `Papers.arxiv_2305_00511.RepresentsOrder`,
  `Papers.arxiv_2305_00511.representsOrder_def`,
  `Papers.arxiv_2305_00511.representsOrder_iff`,
  `Papers.arxiv_2305_00511.refl_forall_mem_le`,
  `Papers.arxiv_2305_00511.trans_forall_mem_le`,
  `Papers.arxiv_2305_00511.isPreorder_forall_mem_le`,
  `Papers.arxiv_2305_00511.inducedPreorder`,
  `Papers.arxiv_2305_00511.exists_indicator_family_representsOrder`:
  representation of a preorder by a family of real-valued functions, the induced preorder of an
  arbitrary function family, and representation of every preorder by principal-filter indicators.
* `Papers.arxiv_2305_00511.exists_monotone_one_lipschitz_representation`,
  `Papers.arxiv_2305_00511.exists_lipschitzWith_one_monotone_representation`,
  `Papers.arxiv_2305_00511.exists_isCompact_monotone_one_lipschitz_representation`:
  representation of any radial partial order on a metric space by order-preserving `1`-Lipschitz
  functions, and compact uniformly bounded representation in `X →ᵇ ℝ` when `X` is compact.
* `Papers.arxiv_2305_00511.IsRadial.isClosed_succRel`,
  `Papers.arxiv_2305_00511.IsRadial.isTopologicalPoset`,
  `Papers.arxiv_2305_00511.IsRadial.isMetricPoset`,
  `Papers.arxiv_2305_00511.IsRadial.orderClosedTopology`,
  `Papers.arxiv_2305_00511.isRadial_and_isMetricPoset_iff_isRadial`:
  closedness of every radial partial order in `X × X` and identity of radial partially ordered
  metric spaces with radial metric posets.
* `Papers.arxiv_2305_00511.exists_strictMonoOn_compact_monotone_one_lipschitz`,
  `Papers.arxiv_2305_00511.exists_strictMonoOn_compact_monotone_one_lipschitz_fun`:
  existence of a globally order-preserving `1`-Lipschitz bounded function bounded by `Metric.diam S`
  that is strictly monotone on a given compact subset `S`.
* `Papers.arxiv_2305_00511.exists_strictMono_lipschitz_of_sigmaCompact`,
  `Papers.arxiv_2305_00511.exists_strictMono_lipschitzWith_of_sigmaCompact`:
  existence of a strictly monotone Lipschitz real-valued function on any `σ`-compact radial
  partially ordered metric space.
* `Papers.arxiv_2305_00511.exists_lipschitz_order_iff_of_sigmaCompact`,
  `Papers.arxiv_2305_00511.exists_lipschitzWith_order_iff_of_sigmaCompact`:
  Lipschitz utility representation of radially convex linear orders on `σ`-compact metric spaces.
* `Papers.arxiv_2305_00511.exists_continuous_utility_of_compact_totalPreorder`,
  `Papers.arxiv_2305_00511.exists_continuous_utility_of_closed_total_preorder_rel`:
  continuous utility representation of closed total preorders on compact metric spaces.

## Source correspondence

* `arXiv:2305.00511v1`, Section 4 opening paragraph and Footnote 1 (lines 669–678):
  `RepresentsOrder`, `refl_forall_mem_le`, `trans_forall_mem_le`, `isPreorder_forall_mem_le`,
  `inducedPreorder`, `representsOrder_principalFilter_indicators`, and
  `exists_indicator_family_representsOrder`.
* `arXiv:2305.00511v1`, Section 4, Proposition 5 (lines 689–724):
  `exists_monotone_one_lipschitz_representation`,
  `exists_lipschitzWith_one_monotone_representation`, and
  `exists_isCompact_monotone_one_lipschitz_representation`.
* `arXiv:2305.00511v1`, Section 4, Corollary 6 (lines 734–743):
  `IsRadial.isClosed_succRel`, `IsRadial.isTopologicalPoset`, `IsRadial.isMetricPoset`,
  `IsRadial.orderClosedTopology`, and `isRadial_and_isMetricPoset_iff_isRadial`.
* `arXiv:2305.00511v1`, Section 4, Lemma 7 (lines 752–775):
  `exists_strictMonoOn_compact_monotone_one_lipschitz` and
  `exists_strictMonoOn_compact_monotone_one_lipschitz_fun`.
* `arXiv:2305.00511v1`, Section 4, Theorem 8 (lines 779–804):
  `exists_strictMono_lipschitz_of_sigmaCompact` and
  `exists_strictMono_lipschitzWith_of_sigmaCompact`.
* `arXiv:2305.00511v1`, Section 4, Corollary 9 (lines 808–816):
  `exists_lipschitz_order_iff_of_sigmaCompact` and
  `exists_lipschitzWith_order_iff_of_sigmaCompact`.
* `arXiv:2305.00511v1`, Section 4, Corollary 10 (lines 826–852):
  `exists_continuous_utility_of_compact_totalPreorder` and
  `exists_continuous_utility_of_closed_total_preorder_rel`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_00511

open scoped NNReal BoundedContinuousFunction

/-! ### 1. Multi-Utility Family Representations of Preorders -/

section PreorderRepresentation

variable {X : Type*}

/-- A family `ℱ : Set (X → ℝ)` of real-valued functions represents the preorder on `X` if
`y ≤ x ↔ ∀ f ∈ ℱ, f y ≤ f x` for all `x y : X`. -/
def RepresentsOrder [Preorder X] (ℱ : Set (X → ℝ)) : Prop :=
  ∀ x y : X, y ≤ x ↔ ∀ f ∈ ℱ, f y ≤ f x

/-- Unfolding characterization of `RepresentsOrder`. -/
theorem representsOrder_def [Preorder X] (ℱ : Set (X → ℝ)) :
    RepresentsOrder ℱ ↔ ∀ x y : X, y ≤ x ↔ ∀ f ∈ ℱ, f y ≤ f x :=
  Iff.rfl

/-- Simp characterization of `RepresentsOrder`. -/
@[simp, grind =]
theorem representsOrder_iff [Preorder X] {ℱ : Set (X → ℝ)} :
    RepresentsOrder ℱ ↔ ∀ x y : X, y ≤ x ↔ ∀ f ∈ ℱ, f y ≤ f x :=
  Iff.rfl

/-- Characterization of `RepresentsOrder` for a singleton family `{u}`. -/
theorem representsOrder_singleton_iff [Preorder X] {u : X → ℝ} :
    RepresentsOrder ({u} : Set (X → ℝ)) ↔ ∀ x y : X, y ≤ x ↔ u y ≤ u x := by
  simp [representsOrder_iff]

/-- Pointwise dominance `fun y x ↦ ∀ f ∈ ℱ, f y ≤ f x` by an arbitrary family `ℱ : Set (X → ℝ)` is
reflexive. -/
theorem refl_forall_mem_le (ℱ : Set (X → ℝ)) :
    Std.Refl (fun y x : X ↦ ∀ f ∈ ℱ, f y ≤ f x) :=
  ⟨fun _ _ _ ↦ le_rfl⟩

/-- Pointwise dominance `fun y x ↦ ∀ f ∈ ℱ, f y ≤ f x` by an arbitrary family `ℱ : Set (X → ℝ)` is
transitive. -/
theorem trans_forall_mem_le (ℱ : Set (X → ℝ)) :
    IsTrans X (fun y x : X ↦ ∀ f ∈ ℱ, f y ≤ f x) :=
  ⟨fun _ _ _ hab hbc f hf ↦ (hab f hf).trans (hbc f hf)⟩

/-- Pointwise dominance `fun y x ↦ ∀ f ∈ ℱ, f y ≤ f x` by an arbitrary family `ℱ : Set (X → ℝ)` is
a preorder relation (`IsPreorder`). -/
theorem isPreorder_forall_mem_le (ℱ : Set (X → ℝ)) :
    IsPreorder X (fun y x : X ↦ ∀ f ∈ ℱ, f y ≤ f x) :=
  { toRefl := refl_forall_mem_le ℱ
    toIsTrans := trans_forall_mem_le ℱ }

/-- The preorder on `X` induced by pointwise dominance with respect to a family
`ℱ : Set (X → ℝ)`. -/
@[instance_reducible]
def inducedPreorder (ℱ : Set (X → ℝ)) : Preorder X where
  le y x := ∀ f ∈ ℱ, f y ≤ f x
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ hab hbc f hf := (hab f hf).trans (hbc f hf)

/-- Order relation in `inducedPreorder ℱ`. -/
theorem inducedPreorder_le_iff (ℱ : Set (X → ℝ)) {x y : X} :
    @LE.le X (inducedPreorder ℱ).toLE y x ↔ ∀ f ∈ ℱ, f y ≤ f x :=
  Iff.rfl

/-- Any family `ℱ : Set (X → ℝ)` tautologically represents its own `inducedPreorder ℱ`. -/
theorem representsOrder_inducedPreorder (ℱ : Set (X → ℝ)) :
    @RepresentsOrder X (inducedPreorder ℱ) ℱ :=
  fun _ _ ↦ Iff.rfl

/-- Every principal filter `principalFilter x` in a preordered space is an increasing set. -/
theorem isIncreasingSet_principalFilter [Preorder X] (x : X) :
    IsIncreasingSet (principalFilter x) := by
  rw [isIncreasingSet_iff_isUpperSet, principalFilter_eq_Ici]
  exact IsUpperSet.Ici x

/-- For any preordered space `X`, the family of `{0, 1}`-valued indicator functions of principal
filters `{z : X | x ≤ z}` represents the preorder on `X`. -/
theorem representsOrder_principalFilter_indicators [Preorder X] :
    RepresentsOrder {Set.indicator (principalFilter z) (fun _ : X ↦ (1 : ℝ)) | z : X} := by
  rw [representsOrder_iff]
  intro x y
  constructor
  · intro hyx f hf
    rcases hf with ⟨z, rfl⟩
    exact monotone_indicator_of_isIncreasingSet (isIncreasingSet_principalFilter z) hyx
  · intro hAll
    have hyMem : y ∈ principalFilter y := mem_principalFilter_iff.mpr le_rfl
    have hle := hAll (Set.indicator (principalFilter y) (fun _ : X ↦ (1 : ℝ))) ⟨y, rfl⟩
    rw [Set.indicator_of_mem hyMem] at hle
    by_contra hNotMem
    have hxNot : x ∉ principalFilter y := fun hx ↦ hNotMem (mem_principalFilter_iff.mp hx)
    rw [Set.indicator_of_notMem hxNot] at hle
    linarith

/-- Every preorder on `X` is represented by the family of `{0, 1}`-valued indicator functions of
all principal filters, each of which is monotone. -/
theorem exists_indicator_family_representsOrder (X : Type*) [Preorder X] :
    ∃ ℱ : Set (X → ℝ),
      ℱ = {Set.indicator (principalFilter z) (fun _ : X ↦ (1 : ℝ)) | z : X} ∧
      (∀ f ∈ ℱ, Monotone f) ∧
      RepresentsOrder ℱ := by
  refine ⟨{Set.indicator (principalFilter z) (fun _ : X ↦ (1 : ℝ)) | z : X}, rfl, ?_,
    representsOrder_principalFilter_indicators⟩
  rintro f ⟨z, rfl⟩
  exact monotone_indicator_of_isIncreasingSet (isIncreasingSet_principalFilter z)

end PreorderRepresentation

/-! ### 2. Monotone `1`-Lipschitz Multi-Utility Representations (Proposition 5) -/

section Proposition5

private theorem twoPoint_sep_isMonotoneOneLipschitz {X : Type*} [PseudoMetricSpace X]
    [PartialOrder X] {y x : X} (hyx : BulletRel y x) :
    let S : Set X := {y, x}
    let f : S → ℝ := fun s ↦ @ite ℝ ((s : X) = y) (Classical.propDecidable _) (dist y x) 0
    IsMonotoneKLipschitz 1 f := by
  classical
  have hyx_ne : y ≠ x := fun hEq ↦ (bulletRel_iff.mp hyx) (hEq ▸ le_rfl)
  rw [isMonotoneKLipschitz_iff]
  refine ⟨?_, (isKLipschitz_def 1 _).mpr ?_⟩
  · rintro ⟨a, rfl | ha⟩ ⟨b, rfl | hb⟩ hab
    · exact le_rfl
    · have habX : a ≤ b := hab
      exact False.elim ((bulletRel_iff.mp hyx) (habX.trans_eq (Set.mem_singleton_iff.mp hb)))
    · simp [Set.mem_singleton_iff.mp ha, hyx_ne.symm, dist_nonneg]
    · simp [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb, hyx_ne.symm]
  · rintro ⟨a, rfl | ha⟩ ⟨b, rfl | hb⟩
    · simp
    · simp [Set.mem_singleton_iff.mp hb, hyx_ne.symm, Subtype.dist_eq]
    · simp [Set.mem_singleton_iff.mp ha, hyx_ne.symm, Subtype.dist_eq, dist_comm]
    · simp [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb]

/-- Every radial partial order on a metric space `X` is represented by a family of order-preserving
`1`-Lipschitz real-valued functions. -/
theorem exists_monotone_one_lipschitz_representation {X : Type*} [MetricSpace X] [PartialOrder X]
    (hX : IsRadial X) :
    ∃ ℱ : Set (X → ℝ), (∀ F ∈ ℱ, IsMonotoneKLipschitz 1 F) ∧ RepresentsOrder ℱ := by
  classical
  have hExtPair : ∀ (y x : X), BulletRel y x →
      ∃ F : X → ℝ, IsMonotoneKLipschitz 1 F ∧ F y = dist y x ∧ F x = 0 := by
    intro y x hyx
    have hyx_ne : y ≠ x := fun hEq ↦ (bulletRel_iff.mp hyx) (hEq ▸ le_rfl)
    let S : Set X := {y, x}
    let f : S → ℝ := fun s ↦ if (s : X) = y then dist y x else 0
    have hf : IsMonotoneKLipschitz 1 f := by
      simpa [S, f] using twoPoint_sep_isMonotoneOneLipschitz hyx
    obtain ⟨F, hF, hFeq⟩ := hX.exists_monotone_lipschitz_extension zero_le_one hf
    have hFy : F y = dist y x := by
      simpa [f] using hFeq ⟨y, Set.mem_insert y {x}⟩
    have hFx : F x = 0 := by
      simpa [f, hyx_ne.symm] using hFeq ⟨x, Set.mem_insert_of_mem y rfl⟩
    exact ⟨F, hF, hFy, hFx⟩
  choose F_pair hF_pair using fun p : {q : X × X // BulletRel q.1 q.2} ↦ hExtPair p.1.1 p.1.2 p.2
  let ℱ : Set (X → ℝ) := Set.range F_pair
  refine ⟨ℱ, ?_, (representsOrder_iff).mpr ?_⟩
  · rintro F ⟨p, rfl⟩
    exact (hF_pair p).1
  · intro x y
    constructor
    · rintro hyx F ⟨p, rfl⟩
      exact (isMonotoneKLipschitz_iff.mp (hF_pair p).1).1 hyx
    · intro hAll
      by_contra hNotLe
      have hBul : BulletRel y x := bulletRel_iff.mpr hNotLe
      let p : {q : X × X // BulletRel q.1 q.2} := ⟨(y, x), hBul⟩
      have hle : F_pair p y ≤ F_pair p x := hAll (F_pair p) ⟨p, rfl⟩
      rw [(hF_pair p).2.1, (hF_pair p).2.2] at hle
      have hyx_ne : y ≠ x := fun hEq ↦ hNotLe (hEq ▸ le_rfl)
      have hpos : 0 < dist y x := dist_pos.mpr hyx_ne
      linarith

/-- `LipschitzWith 1` formulation of multi-utility representation for radial partially ordered
metric spaces. -/
theorem exists_lipschitzWith_one_monotone_representation {X : Type*} [MetricSpace X]
    [PartialOrder X] (hX : IsRadial X) :
    ∃ ℱ : Set (X → ℝ), (∀ F ∈ ℱ, LipschitzWith 1 F ∧ Monotone F) ∧ RepresentsOrder ℱ := by
  obtain ⟨ℱ, hℱ_lip, hℱ_rep⟩ := exists_monotone_one_lipschitz_representation hX
  refine ⟨ℱ, fun F hF ↦ ?_, hℱ_rep⟩
  rcases isMonotoneKLipschitz_iff.mp (hℱ_lip F hF) with ⟨hMono, hKLip⟩
  exact ⟨lipschitzWith_iff_isKLipschitz.mpr (by simpa using hKLip), hMono⟩

/-- On a compact radial partially ordered metric space `X`, there exists a nonempty compact family
`ℱ : Set (X →ᵇ ℝ)` of bounded continuous functions (with the uniform metric) whose elements are
order-preserving, `1`-Lipschitz, and bounded in supremum norm by `Metric.diam (Set.univ : Set X)`,
and which represents the partial order on `X`. -/
theorem exists_isCompact_monotone_one_lipschitz_representation {X : Type*} [MetricSpace X]
    [PartialOrder X] [CompactSpace X] (hX : IsRadial X) :
    ∃ ℱ : Set (X →ᵇ ℝ),
      ℱ.Nonempty ∧
      IsCompact ℱ ∧
      (∀ F ∈ ℱ, IsMonotoneKLipschitz 1 (F : X → ℝ) ∧ ‖F‖ ≤ Metric.diam (Set.univ : Set X)) ∧
      (⨆ F ∈ ℱ, ‖F‖) ≤ Metric.diam (Set.univ : Set X) ∧
      RepresentsOrder ((fun F : X →ᵇ ℝ ↦ (F : X → ℝ)) '' ℱ) := by
  rcases isEmpty_or_nonempty X with hEmpty | ⟨⟨e⟩⟩
  · let ℱ : Set (X →ᵇ ℝ) := {0}
    have hD : 0 ≤ Metric.diam (Set.univ : Set X) := Metric.diam_nonneg
    have hMem : ∀ F ∈ ℱ,
        IsMonotoneKLipschitz 1 (F : X → ℝ) ∧ ‖F‖ ≤ Metric.diam (Set.univ : Set X) := by
      rintro F rfl
      refine ⟨isMonotoneKLipschitz_iff.mpr ⟨monotone_const, (isKLipschitz_def 1 _).mpr ?_⟩, ?_⟩
      · intro x _
        exact hEmpty.elim x
      · simp [hD]
    refine ⟨ℱ, Set.singleton_nonempty 0, isCompact_singleton, hMem,
      Real.iSup_le (fun F ↦ Real.iSup_le (fun hF ↦ (hMem F hF).2) hD) hD,
      representsOrder_iff.mpr fun x _ ↦ hEmpty.elim x⟩
  · obtain ⟨ℱ₀, hℱ₀_lip, hℱ₀_rep⟩ := exists_monotone_one_lipschitz_representation hX
    let ℱ₁ : Set (X → ℝ) := insert (fun _ : X ↦ (0 : ℝ)) ℱ₀
    have hZeroLip : IsMonotoneKLipschitz 1 (fun _ : X ↦ (0 : ℝ)) :=
      isMonotoneKLipschitz_iff.mpr
        ⟨monotone_const, (isKLipschitz_def 1 _).mpr fun _ _ ↦ by simp [dist_nonneg]⟩
    have hℱ₁_lip : ∀ F ∈ ℱ₁, IsMonotoneKLipschitz 1 F := by
      rintro F (rfl | hF)
      · exact hZeroLip
      · exact hℱ₀_lip F hF
    let D : ℝ := Metric.diam (Set.univ : Set X)
    have hD_nonneg : 0 ≤ D := Metric.diam_nonneg
    have hUnivBdd : Bornology.IsBounded (Set.univ : Set X) := isCompact_univ.isBounded
    let mkShift : ∀ F : {G : X → ℝ // G ∈ ℱ₁}, X →ᵇ ℝ := fun F ↦
      have hPair := isMonotoneKLipschitz_iff.mp (hℱ₁_lip F.1 F.2)
      have hLipW : LipschitzWith 1 F.1 :=
        lipschitzWith_iff_isKLipschitz.mpr (by simpa using hPair.2)
      have hSubCont : Continuous (fun w : X ↦ F.1 w - F.1 e) :=
        hLipW.continuous.sub continuous_const
      BoundedContinuousFunction.ofNormedAddCommGroup (fun w : X ↦ F.1 w - F.1 e) hSubCont D
        fun w ↦ by
          have hd1 : dist (F.1 w) (F.1 e) ≤ 1 * dist w e := (isKLipschitz_def 1 F.1).mp hPair.2 w e
          have hd2 : dist w e ≤ D :=
            Metric.dist_le_diam_of_mem hUnivBdd (Set.mem_univ w) (Set.mem_univ e)
          rw [Real.norm_eq_abs, ← Real.dist_eq]
          linarith
    let ℋ₀ : Set (X →ᵇ ℝ) := Set.range mkShift
    have hℋ₀_ne : ℋ₀.Nonempty :=
      ⟨mkShift ⟨fun _ ↦ 0, Set.mem_insert _ _⟩, ⟨⟨fun _ ↦ 0, Set.mem_insert _ _⟩, rfl⟩⟩
    have hℋ₀_mono : ∀ H ∈ ℋ₀, Monotone (H : X → ℝ) := by
      rintro _ ⟨F, rfl⟩ a b hab
      have hMono := (isMonotoneKLipschitz_iff.mp (hℱ₁_lip F.1 F.2)).1
      exact sub_le_sub_right (hMono hab) (F.1 e)
    have hℋ₀_klip : ∀ H ∈ ℋ₀, IsKLipschitz 1 (H : X → ℝ) := by
      rintro _ ⟨F, rfl⟩ a b
      have hKLip := (isMonotoneKLipschitz_iff.mp (hℱ₁_lip F.1 F.2)).2
      change |(F.1 a - F.1 e) - (F.1 b - F.1 e)| ≤ 1 * dist a b
      have hEq : (F.1 a - F.1 e) - (F.1 b - F.1 e) = F.1 a - F.1 b := by ring
      rw [hEq, ← Real.dist_eq]
      exact (isKLipschitz_def 1 F.1).mp hKLip a b
    have hℋ₀_norm : ∀ H ∈ ℋ₀, ‖H‖ ≤ D := by
      rintro _ ⟨F, rfl⟩
      exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hD_nonneg _
    have hℋ₀_in_Icc : ∀ (H : X →ᵇ ℝ) (x : X), H ∈ ℋ₀ → H x ∈ Set.Icc (-D) D := by
      intro H x hH
      refine abs_le.mp ?_
      calc
        |H x| = ‖H x‖ := (Real.norm_eq_abs (H x)).symm
        _ ≤ ‖H‖ := BoundedContinuousFunction.norm_coe_le_norm H x
        _ ≤ D := hℋ₀_norm H hH
    have hEqui : Equicontinuous ((↑) : ℋ₀ → X → ℝ) := by
      intro x₀
      rw [Metric.equicontinuousAt_iff]
      intro ε hε
      refine ⟨ε, hε, fun x hx H ↦ ?_⟩
      have hle : dist (H.1 x) (H.1 x₀) ≤ 1 * dist x x₀ :=
        (isKLipschitz_def 1 (H.1 : X → ℝ)).mp (hℋ₀_klip H.1 H.2) x x₀
      rw [dist_comm] at hle
      linarith
    let ℱ : Set (X →ᵇ ℝ) := closure ℋ₀
    have hℱ_comp : IsCompact ℱ :=
      BoundedContinuousFunction.arzela_ascoli (Set.Icc (-D) D) isCompact_Icc ℋ₀ hℋ₀_in_Icc hEqui
    have hℱ_mem : ∀ F ∈ ℱ, IsMonotoneKLipschitz 1 (F : X → ℝ) ∧ ‖F‖ ≤ D := by
      intro F hF
      refine ⟨isMonotoneKLipschitz_iff.mpr ⟨?_, (isKLipschitz_def 1 _).mpr ?_⟩, ?_⟩
      · intro a b hab
        have hCl : IsClosed {P : X →ᵇ ℝ | P a ≤ P b} :=
          isClosed_le (BoundedContinuousFunction.lipschitz_eval_const a).continuous
            (BoundedContinuousFunction.lipschitz_eval_const b).continuous
        exact hCl.closure_subset_iff.mpr (fun H hH ↦ hℋ₀_mono H hH hab) hF
      · intro a b
        have hCl : IsClosed {P : X →ᵇ ℝ | dist (P a) (P b) ≤ 1 * dist a b} :=
          isClosed_le
            ((BoundedContinuousFunction.lipschitz_eval_const a).continuous.dist
              (BoundedContinuousFunction.lipschitz_eval_const b).continuous)
            continuous_const
        exact hCl.closure_subset_iff.mpr
          (fun H hH ↦ (isKLipschitz_def 1 (H : X → ℝ)).mp (hℋ₀_klip H hH) a b) hF
      · have hCl : IsClosed {P : X →ᵇ ℝ | ‖P‖ ≤ D} :=
          isClosed_le continuous_norm continuous_const
        exact hCl.closure_subset_iff.mpr hℋ₀_norm hF
    have hℱ_sup : (⨆ F ∈ ℱ, ‖F‖) ≤ D :=
      Real.iSup_le (fun F ↦ Real.iSup_le (fun hF ↦ (hℱ_mem F hF).2) hD_nonneg) hD_nonneg
    have hℱ_rep : RepresentsOrder ((fun F : X →ᵇ ℝ ↦ (F : X → ℝ)) '' ℱ) := by
      rw [representsOrder_iff]
      intro x y
      constructor
      · rintro hyx _ ⟨G, hG, rfl⟩
        exact (isMonotoneKLipschitz_iff.mp (hℱ_mem G hG).1).1 hyx
      · intro hAll
        refine (representsOrder_iff.mp hℱ₀_rep x y).mpr fun F hF₀ ↦ ?_
        let G : X →ᵇ ℝ := mkShift ⟨F, Set.mem_insert_of_mem _ hF₀⟩
        have hGℱ : G ∈ ℱ := subset_closure ⟨⟨F, Set.mem_insert_of_mem _ hF₀⟩, rfl⟩
        have hGyx : G y ≤ G x := hAll (G : X → ℝ) ⟨G, hGℱ, rfl⟩
        change F y - F e ≤ F x - F e at hGyx
        linarith
    exact ⟨ℱ, hℋ₀_ne.closure, hℱ_comp, hℱ_mem, hℱ_sup, hℱ_rep⟩

end Proposition5

/-! ### 3. Closedness of Radial Partial Orders (Corollary 6) -/

section Corollary6

/-- Every radial partial order on a metric space `X` is a closed subset `{p : X × X | p.2 ≤ p.1}`
of `X × X`. -/
theorem IsRadial.isClosed_succRel {X : Type*} [MetricSpace X] [PartialOrder X] (hX : IsRadial X) :
    IsClosed {p : X × X | p.2 ≤ p.1} := by
  obtain ⟨ℱ, hℱ_lip, hℱ_rep⟩ := exists_monotone_one_lipschitz_representation hX
  have hEq : {p : X × X | p.2 ≤ p.1} = ⋂ F ∈ ℱ, {p : X × X | F p.2 ≤ F p.1} := by
    ext ⟨x, y⟩
    simp [representsOrder_iff.mp hℱ_rep x y]
  rw [hEq]
  refine isClosed_biInter fun F hF ↦ ?_
  have hKLip := (isMonotoneKLipschitz_iff.mp (hℱ_lip F hF)).2
  have hLipW : LipschitzWith 1 F :=
    lipschitzWith_iff_isKLipschitz.mpr (by simpa using hKLip)
  exact isClosed_le (hLipW.continuous.comp continuous_snd) (hLipW.continuous.comp continuous_fst)

/-- Every radial partially ordered metric space is a topological poset. -/
theorem IsRadial.isTopologicalPoset {X : Type*} [MetricSpace X] [PartialOrder X]
    (hX : IsRadial X) : IsTopologicalPoset X :=
  (isTopologicalPoset_def X).mpr hX.isClosed_succRel

/-- Every radial partially ordered metric space is automatically a metric poset. -/
theorem IsRadial.isMetricPoset {X : Type*} [MetricSpace X] [PartialOrder X] (hX : IsRadial X) :
    IsMetricPoset X :=
  (isMetricPoset_def X).mpr hX.isTopologicalPoset

/-- Every radial partially ordered metric space has an `OrderClosedTopology`. -/
theorem IsRadial.orderClosedTopology {X : Type*} [MetricSpace X] [PartialOrder X]
    (hX : IsRadial X) : OrderClosedTopology X :=
  (isMetricPoset_iff_orderClosedTopology X).mp hX.isMetricPoset

/-- The notions of radial metric poset and radial partially ordered metric space coincide. -/
theorem isRadial_and_isMetricPoset_iff_isRadial {X : Type*} [MetricSpace X] [PartialOrder X] :
    IsRadial X ∧ IsMetricPoset X ↔ IsRadial X :=
  ⟨And.left, fun hX ↦ ⟨hX, hX.isMetricPoset⟩⟩

end Corollary6

/-! ### 4. Strictly Monotone Extensions from Compact Subsets and `σ`-Compact Spaces -/

section SigmaCompactRepresentation

private theorem hasSum_half_pow_succ : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) 1 := by
  have h := hasSum_geometric_two.mul_left (1 / 2 : ℝ)
  simpa [pow_succ'] using h

private theorem summable_half_pow_succ : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) :=
  hasSum_half_pow_succ.summable

private theorem tsum_half_pow_succ : (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)) = 1 :=
  hasSum_half_pow_succ.tsum_eq

private theorem half_pow_succ_pos (n : ℕ) : 0 < (1 / 2 : ℝ) ^ (n + 1) := by
  positivity

/-- For any radial partially ordered metric space `X` and any compact subset `S ⊆ X`, there exists
`G : X →ᵇ ℝ` that is globally order-preserving and `1`-Lipschitz, satisfies
`‖G‖ ≤ Metric.diam S`, and is strictly monotone on `S` (`y < x → G y < G x` for `x, y ∈ S`). -/
theorem exists_strictMonoOn_compact_monotone_one_lipschitz {X : Type*} [MetricSpace X]
    [PartialOrder X] (hX : IsRadial X) {S : Set X} (hS : IsCompact S) :
    ∃ G : X →ᵇ ℝ,
      IsMonotoneKLipschitz 1 (G : X → ℝ) ∧
      ‖G‖ ≤ Metric.diam S ∧
      ∀ ⦃x : X⦄, x ∈ S → ∀ ⦃y : X⦄, y ∈ S → y < x → G y < G x := by
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hDiamEq : Metric.diam (Set.univ : Set S) = Metric.diam S := by
    have hIso : Isometry (Subtype.val : S → X) := isometry_subtype_coe
    simpa [Subtype.range_coe] using hIso.diam_range.symm
  let D : ℝ := Metric.diam S
  have hD_nonneg : 0 ≤ D := Metric.diam_nonneg
  obtain ⟨ℱ, hℱ_ne, hℱ_comp, hℱ_mem, _, hℱ_rep⟩ :=
    exists_isCompact_monotone_one_lipschitz_representation (hX.subtype S)
  have : CompactSpace ℱ := isCompact_iff_compactSpace.mp hℱ_comp
  have : Nonempty ℱ := hℱ_ne.to_subtype
  obtain ⟨F_seq, hF_dense⟩ := TopologicalSpace.exists_dense_seq ℱ
  let Fn : ℕ → S →ᵇ ℝ := fun n ↦ (F_seq n).1
  have hFn_mono : ∀ n : ℕ, Monotone (Fn n : S → ℝ) :=
    fun n ↦ (isMonotoneKLipschitz_iff.mp (hℱ_mem (Fn n) (F_seq n).2).1).1
  have hFn_klip : ∀ n : ℕ, IsKLipschitz 1 (Fn n : S → ℝ) :=
    fun n ↦ (isMonotoneKLipschitz_iff.mp (hℱ_mem (Fn n) (F_seq n).2).1).2
  have hFn_abs : ∀ (n : ℕ) (s : S), |Fn n s| ≤ D := by
    intro n s
    calc
      |Fn n s| = ‖Fn n s‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖Fn n‖ := BoundedContinuousFunction.norm_coe_le_norm (Fn n) s
      _ ≤ Metric.diam (Set.univ : Set S) := (hℱ_mem (Fn n) (F_seq n).2).2
      _ = D := hDiamEq
  let term : ℕ → S → ℝ := fun n s ↦ (1 / 2 : ℝ) ^ (n + 1) * Fn n s
  have hTermNorm : ∀ (n : ℕ) (s : S), ‖term n s‖ ≤ (1 / 2 : ℝ) ^ (n + 1) * D := by
    intro n s
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (half_pow_succ_pos n)]
    exact mul_le_mul_of_nonneg_left (hFn_abs n s) (half_pow_succ_pos n).le
  have hSumDom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * D) :=
    summable_half_pow_succ.mul_right D
  have hSum : ∀ s : S, Summable (fun n : ℕ ↦ term n s) :=
    fun s ↦ Summable.of_norm_bounded hSumDom (fun n ↦ hTermNorm n s)
  let g : S → ℝ := fun s ↦ ∑' n : ℕ, term n s
  have hg_abs : ∀ s : S, |g s| ≤ D := by
    intro s
    calc
      |g s| = ‖∑' n : ℕ, term n s‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' n : ℕ, ‖term n s‖ := norm_tsum_le_tsum_norm (hSum s).norm
      _ ≤ ∑' n : ℕ, ((1 / 2 : ℝ) ^ (n + 1) * D) :=
        (hSum s).norm.tsum_le_tsum (fun n ↦ hTermNorm n s) hSumDom
      _ = (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)) * D := tsum_mul_right
      _ = D := by rw [tsum_half_pow_succ, one_mul]
  have hg_mono : Monotone g := by
    intro s₁ s₂ hs
    exact (hSum s₁).tsum_le_tsum
      (fun n ↦ mul_le_mul_of_nonneg_left (hFn_mono n hs) (half_pow_succ_pos n).le) (hSum s₂)
  have hg_klip : IsKLipschitz 1 g := by
    rw [isKLipschitz_def]
    intro s₁ s₂
    have hDiffSum : Summable (fun n : ℕ ↦ term n s₁ - term n s₂) := (hSum s₁).sub (hSum s₂)
    have hLipDom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * (1 * dist s₁ s₂)) :=
      summable_half_pow_succ.mul_right (1 * dist s₁ s₂)
    have hTermDiff : ∀ n : ℕ,
        ‖term n s₁ - term n s₂‖ ≤ (1 / 2 : ℝ) ^ (n + 1) * (1 * dist s₁ s₂) := by
      intro n
      have hSub : term n s₁ - term n s₂ = (1 / 2 : ℝ) ^ (n + 1) * (Fn n s₁ - Fn n s₂) := by ring
      rw [hSub, Real.norm_eq_abs, abs_mul, abs_of_pos (half_pow_succ_pos n), ← Real.dist_eq]
      exact mul_le_mul_of_nonneg_left
        ((isKLipschitz_def 1 (Fn n : S → ℝ)).mp (hFn_klip n) s₁ s₂) (half_pow_succ_pos n).le
    rw [Real.dist_eq]
    calc
      |g s₁ - g s₂| = ‖∑' n : ℕ, (term n s₁ - term n s₂)‖ := by
        rw [Real.norm_eq_abs, (hSum s₁).tsum_sub (hSum s₂)]
      _ ≤ ∑' n : ℕ, ‖term n s₁ - term n s₂‖ := norm_tsum_le_tsum_norm hDiffSum.norm
      _ ≤ ∑' n : ℕ, ((1 / 2 : ℝ) ^ (n + 1) * (1 * dist s₁ s₂)) :=
        hDiffSum.norm.tsum_le_tsum hTermDiff hLipDom
      _ = (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)) * (1 * dist s₁ s₂) := tsum_mul_right
      _ = 1 * dist s₁ s₂ := by rw [tsum_half_pow_succ, one_mul]
  have hg_strict : ∀ s₁ s₂ : S, s₁ < s₂ → g s₁ < g s₂ := by
    intro s₁ s₂ hlt
    have hNotLe : ¬ (s₂ ≤ s₁) := not_le_of_gt hlt
    have hEx : ∃ F₀ ∈ ℱ, F₀ s₁ < F₀ s₂ := by
      by_contra! hAllLe
      have hLe : s₂ ≤ s₁ := (representsOrder_iff.mp hℱ_rep s₁ s₂).mpr fun f hf ↦ by
        rcases hf with ⟨F₀, hF₀, rfl⟩
        exact hAllLe F₀ hF₀
      exact hNotLe hLe
    rcases hEx with ⟨F₀, hF₀, hF₀_lt⟩
    let ε : ℝ := (F₀ s₂ - F₀ s₁) / 2
    have hε_pos : 0 < ε := by
      dsimp [ε]
      linarith
    obtain ⟨n₀, hn₀⟩ := DenseRange.exists_dist_lt hF_dense ⟨F₀, hF₀⟩ hε_pos
    have hDistF : dist (Fn n₀) F₀ < ε := by
      simpa [Subtype.dist_eq, dist_comm] using hn₀
    have hPt₁ : |Fn n₀ s₁ - F₀ s₁| < ε := by
      calc
        |Fn n₀ s₁ - F₀ s₁| = dist (Fn n₀ s₁) (F₀ s₁) := (Real.dist_eq _ _).symm
        _ ≤ dist (Fn n₀) F₀ := BoundedContinuousFunction.dist_coe_le_dist s₁
        _ < ε := hDistF
    have hPt₂ : |Fn n₀ s₂ - F₀ s₂| < ε := by
      calc
        |Fn n₀ s₂ - F₀ s₂| = dist (Fn n₀ s₂) (F₀ s₂) := (Real.dist_eq _ _).symm
        _ ≤ dist (Fn n₀) F₀ := BoundedContinuousFunction.dist_coe_le_dist s₂
        _ < ε := hDistF
    have hFn₀_lt : Fn n₀ s₁ < Fn n₀ s₂ := by
      rw [abs_lt] at hPt₁ hPt₂
      dsimp [ε] at hPt₁ hPt₂
      linarith
    have hTermLe : ∀ n : ℕ, term n s₁ ≤ term n s₂ :=
      fun n ↦ mul_le_mul_of_nonneg_left (hFn_mono n hlt.le) (half_pow_succ_pos n).le
    have hTermLt : term n₀ s₁ < term n₀ s₂ :=
      mul_lt_mul_of_pos_left hFn₀_lt (half_pow_succ_pos n₀)
    exact (hSum s₁).tsum_lt_tsum hTermLe hTermLt (hSum s₂)
  obtain ⟨G₀, hG₀, hG₀_eq⟩ :=
    hX.exists_monotone_lipschitz_extension zero_le_one
      (isMonotoneKLipschitz_iff.mpr ⟨hg_mono, hg_klip⟩)
  rcases isMonotoneKLipschitz_iff.mp hG₀ with ⟨hG₀_mono, hG₀_klip⟩
  have hG₀_lipW : LipschitzWith 1 G₀ :=
    lipschitzWith_iff_isKLipschitz.mpr (by simpa using hG₀_klip)
  have hG₀_on_S : ∀ x ∈ S, |G₀ x| ≤ D := by
    intro x hx
    rw [hG₀_eq ⟨x, hx⟩]
    exact hg_abs ⟨x, hx⟩
  rcases clampRange_neg_spec hD_nonneg hG₀_mono hG₀_lipW hG₀_on_S with
    ⟨hCl_mono, hCl_lipW, hCl_eqOn, hCl_abs⟩
  let G : X →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (clampRange (-D) D G₀) hCl_lipW.continuous D
      fun x ↦ by simpa [Real.norm_eq_abs] using hCl_abs x
  have hG_klip : IsKLipschitz 1 (G : X → ℝ) := by
    have h := lipschitzWith_iff_isKLipschitz.mp hCl_lipW
    simpa [G] using h
  refine ⟨G, isMonotoneKLipschitz_iff.mpr ⟨hCl_mono, hG_klip⟩,
    BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hD_nonneg _, ?_⟩
  intro x hx y hy hyx
  have hGx : G x = g ⟨x, hx⟩ := (hCl_eqOn hx).trans (hG₀_eq ⟨x, hx⟩)
  have hGy : G y = g ⟨y, hy⟩ := (hCl_eqOn hy).trans (hG₀_eq ⟨y, hy⟩)
  rw [hGy, hGx]
  exact hg_strict ⟨y, hy⟩ ⟨x, hx⟩ hyx

/-- Unbundled function version of compact-subset strict-monotonicity extension: for any radial
partially ordered metric space `X` and compact `S ⊆ X`, there exists `G : X → ℝ` satisfying
`IsMonotoneKLipschitz 1 G`, `∀ x, |G x| ≤ Metric.diam S`, and `y < x → G y < G x` on `S`. -/
theorem exists_strictMonoOn_compact_monotone_one_lipschitz_fun {X : Type*} [MetricSpace X]
    [PartialOrder X] (hX : IsRadial X) {S : Set X} (hS : IsCompact S) :
    ∃ G : X → ℝ,
      IsMonotoneKLipschitz 1 G ∧
      (∀ x : X, |G x| ≤ Metric.diam S) ∧
      ∀ ⦃x : X⦄, x ∈ S → ∀ ⦃y : X⦄, y ∈ S → y < x → G y < G x := by
  obtain ⟨G, hG_lip, hG_norm, hG_strict⟩ :=
    exists_strictMonoOn_compact_monotone_one_lipschitz hX hS
  refine ⟨G, hG_lip, fun x ↦ ?_, hG_strict⟩
  calc
    |G x| = ‖G x‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖G‖ := BoundedContinuousFunction.norm_coe_le_norm G x
    _ ≤ Metric.diam S := hG_norm

/-- On any `σ`-compact radial partially ordered metric space `X`, there exists a Lipschitz
real-valued function `F : X → ℝ` (with positive Lipschitz constant `K > 0`) that is strictly
monotone (`y < x → F y < F x` for all `x, y : X`). -/
theorem exists_strictMono_lipschitz_of_sigmaCompact {X : Type*} [MetricSpace X] [PartialOrder X]
    [SigmaCompactSpace X] (hX : IsRadial X) :
    ∃ K : ℝ, 0 < K ∧ ∃ F : X → ℝ, IsKLipschitz K F ∧ StrictMono F := by
  rcases subsingleton_or_nontrivial X with hSub | hNontriv
  · refine ⟨1, zero_lt_one, fun _ ↦ 0,
      (isKLipschitz_def 1 _).mpr fun _ _ ↦ by simp [dist_nonneg],
      fun x y hxy ↦ False.elim (ne_of_lt hxy (Subsingleton.elim x y))⟩
  · obtain ⟨a, b, hab⟩ := exists_pair_ne X
    let S : ℕ → Set X := fun n ↦ ({a} ∪ {b}) ∪ compactCovering X n
    have hS_comp : ∀ n : ℕ, IsCompact (S n) :=
      fun n ↦ (isCompact_singleton.union isCompact_singleton).union (isCompact_compactCovering X n)
    have hS_mono : ∀ ⦃m n : ℕ⦄, m ≤ n → S m ⊆ S n := by
      intro m n hmn w hw
      rcases hw with hwab | hwc
      · exact Or.inl hwab
      · exact Or.inr (compactCovering_subset X hmn hwc)
    have hS_cover : ∀ w : X, ∃ n : ℕ, w ∈ S n := by
      intro w
      obtain ⟨n, hn⟩ := exists_mem_compactCovering w
      exact ⟨n, Or.inr hn⟩
    let Kn : ℕ → ℝ := fun n ↦ Metric.diam (S n)
    have ha0 : a ∈ S 0 := Or.inl (Or.inl rfl)
    have hb0 : b ∈ S 0 := Or.inl (Or.inr rfl)
    have hK0_pos : 0 < Kn 0 :=
      lt_of_lt_of_le (dist_pos.mpr hab)
        (Metric.dist_le_diam_of_mem (hS_comp 0).isBounded ha0 hb0)
    have hK0_le : ∀ n : ℕ, Kn 0 ≤ Kn n :=
      fun n ↦ Metric.diam_mono (hS_mono (Nat.zero_le n)) (hS_comp n).isBounded
    have hKn_pos : ∀ n : ℕ, 0 < Kn n := fun n ↦ lt_of_lt_of_le hK0_pos (hK0_le n)
    have hKn_inv_le : ∀ n : ℕ, (Kn n)⁻¹ ≤ (Kn 0)⁻¹ :=
      fun n ↦ inv_anti₀ hK0_pos (hK0_le n)
    choose G hG_lip hG_abs hG_strict using
      fun n : ℕ ↦ exists_strictMonoOn_compact_monotone_one_lipschitz_fun hX (hS_comp n)
    let term : ℕ → X → ℝ := fun n w ↦ (1 / 2 : ℝ) ^ (n + 1) * (Kn n)⁻¹ * G n w
    have hTermNorm : ∀ (n : ℕ) (w : X), ‖term n w‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := by
      intro n w
      have hc_pos : 0 < (1 / 2 : ℝ) ^ (n + 1) * (Kn n)⁻¹ :=
        mul_pos (half_pow_succ_pos n) (inv_pos.mpr (hKn_pos n))
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hc_pos]
      calc
        (1 / 2 : ℝ) ^ (n + 1) * (Kn n)⁻¹ * |G n w|
            ≤ (1 / 2 : ℝ) ^ (n + 1) * (Kn n)⁻¹ * Kn n :=
          mul_le_mul_of_nonneg_left (hG_abs n w) hc_pos.le
        _ = (1 / 2 : ℝ) ^ (n + 1) * ((Kn n)⁻¹ * Kn n) := by ring
        _ = (1 / 2 : ℝ) ^ (n + 1) := by rw [inv_mul_cancel₀ (hKn_pos n).ne', mul_one]
    have hSum : ∀ w : X, Summable (fun n : ℕ ↦ term n w) :=
      fun w ↦ Summable.of_norm_bounded summable_half_pow_succ (fun n ↦ hTermNorm n w)
    let F : X → ℝ := fun w ↦ ∑' n : ℕ, term n w
    have hFLip : IsKLipschitz (Kn 0)⁻¹ F := by
      rw [isKLipschitz_def]
      intro x y
      have hSubSum : Summable (fun n : ℕ ↦ term n x - term n y) := (hSum x).sub (hSum y)
      have hDomLip : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * ((Kn 0)⁻¹ * dist x y)) :=
        summable_half_pow_succ.mul_right ((Kn 0)⁻¹ * dist x y)
      have hDiffBound : ∀ n : ℕ,
          ‖term n x - term n y‖ ≤ (1 / 2 : ℝ) ^ (n + 1) * ((Kn 0)⁻¹ * dist x y) := by
        intro n
        have hc_pos : 0 < (1 / 2 : ℝ) ^ (n + 1) * (Kn n)⁻¹ :=
          mul_pos (half_pow_succ_pos n) (inv_pos.mpr (hKn_pos n))
        have hSub : term n x - term n y =
            (1 / 2 : ℝ) ^ (n + 1) * (Kn n)⁻¹ * (G n x - G n y) := by ring
        have hGn_lip : dist (G n x) (G n y) ≤ 1 * dist x y :=
          (isKLipschitz_def 1 (G n)).mp (isMonotoneKLipschitz_iff.mp (hG_lip n)).2 x y
        rw [hSub, Real.norm_eq_abs, abs_mul, abs_of_pos hc_pos, ← Real.dist_eq]
        calc
          (1 / 2 : ℝ) ^ (n + 1) * (Kn n)⁻¹ * dist (G n x) (G n y)
              ≤ (1 / 2 : ℝ) ^ (n + 1) * (Kn n)⁻¹ * (1 * dist x y) :=
            mul_le_mul_of_nonneg_left hGn_lip hc_pos.le
          _ = (1 / 2 : ℝ) ^ (n + 1) * ((Kn n)⁻¹ * dist x y) := by ring
          _ ≤ (1 / 2 : ℝ) ^ (n + 1) * ((Kn 0)⁻¹ * dist x y) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hKn_inv_le n) dist_nonneg) (half_pow_succ_pos n).le
      rw [Real.dist_eq]
      calc
        |F x - F y| = ‖∑' n : ℕ, (term n x - term n y)‖ := by
          rw [Real.norm_eq_abs, (hSum x).tsum_sub (hSum y)]
        _ ≤ ∑' n : ℕ, ‖term n x - term n y‖ := norm_tsum_le_tsum_norm hSubSum.norm
        _ ≤ ∑' n : ℕ, ((1 / 2 : ℝ) ^ (n + 1) * ((Kn 0)⁻¹ * dist x y)) :=
          hSubSum.norm.tsum_le_tsum hDiffBound hDomLip
        _ = (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)) * ((Kn 0)⁻¹ * dist x y) := tsum_mul_right
        _ = (Kn 0)⁻¹ * dist x y := by rw [tsum_half_pow_succ, one_mul]
    have hFStrict : StrictMono F := by
      intro y x hyx
      obtain ⟨n₁, hy₁⟩ := hS_cover y
      obtain ⟨n₂, hx₂⟩ := hS_cover x
      let N : ℕ := max n₁ n₂
      have hyN : y ∈ S N := hS_mono (le_max_left n₁ n₂) hy₁
      have hxN : x ∈ S N := hS_mono (le_max_right n₁ n₂) hx₂
      have hTermLe : ∀ n : ℕ, term n y ≤ term n x := by
        intro n
        have hc_nonneg : 0 ≤ (1 / 2 : ℝ) ^ (n + 1) * (Kn n)⁻¹ :=
          mul_nonneg (half_pow_succ_pos n).le (inv_nonneg.mpr (hKn_pos n).le)
        have hGn_mono : Monotone (G n) := (isMonotoneKLipschitz_iff.mp (hG_lip n)).1
        exact mul_le_mul_of_nonneg_left (hGn_mono hyx.le) hc_nonneg
      have hTermLt : term N y < term N x := by
        have hc_pos : 0 < (1 / 2 : ℝ) ^ (N + 1) * (Kn N)⁻¹ :=
          mul_pos (half_pow_succ_pos N) (inv_pos.mpr (hKn_pos N))
        exact mul_lt_mul_of_pos_left (hG_strict N hxN hyN hyx) hc_pos
      exact (hSum y).tsum_lt_tsum hTermLe hTermLt (hSum x)
    exact ⟨(Kn 0)⁻¹, inv_pos.mpr hK0_pos, F, hFLip, hFStrict⟩

/-- `LipschitzWith` formulation of strictly monotone Lipschitz representation on `σ`-compact radial
partially ordered metric spaces. -/
theorem exists_strictMono_lipschitzWith_of_sigmaCompact {X : Type*} [MetricSpace X]
    [PartialOrder X] [SigmaCompactSpace X] (hX : IsRadial X) :
    ∃ K : ℝ≥0, ∃ F : X → ℝ, LipschitzWith K F ∧ StrictMono F := by
  obtain ⟨K, hK, F, hFLip, hFStrict⟩ := exists_strictMono_lipschitz_of_sigmaCompact hX
  exact ⟨Real.toNNReal K, F, (isKLipschitz_iff_lipschitzWith hK.le).mp hFLip, hFStrict⟩

/-! ### 5. Lipschitz Utility Representation of Radially Convex Linear Orders (Corollary 9) -/

/-- On any `σ`-compact radially convex linearly ordered metric space `X`, there exists a Lipschitz
function `F : X → ℝ` (with `K > 0`) representing the order via `y ≤ x ↔ F y ≤ F x`. -/
theorem exists_lipschitz_order_iff_of_sigmaCompact {X : Type*} [MetricSpace X] [LinearOrder X]
    [SigmaCompactSpace X] (hX : IsRadiallyConvex X) :
    ∃ K : ℝ, 0 < K ∧ ∃ F : X → ℝ, IsKLipschitz K F ∧ ∀ x y : X, y ≤ x ↔ F y ≤ F x := by
  obtain ⟨K, hK, F, hFLip, hFStrict⟩ :=
    exists_strictMono_lipschitz_of_sigmaCompact (isRadial_iff_isRadiallyConvex.mpr hX)
  exact ⟨K, hK, F, hFLip, fun x y ↦ hFStrict.le_iff_le.symm⟩

/-- `LipschitzWith` companion for Lipschitz utility representation on `σ`-compact radially convex
linearly ordered metric spaces. -/
theorem exists_lipschitzWith_order_iff_of_sigmaCompact {X : Type*} [MetricSpace X] [LinearOrder X]
    [SigmaCompactSpace X] (hX : IsRadiallyConvex X) :
    ∃ K : ℝ≥0, ∃ F : X → ℝ, LipschitzWith K F ∧ ∀ x y : X, y ≤ x ↔ F y ≤ F x := by
  obtain ⟨K, hK, F, hFLip, hFiff⟩ := exists_lipschitz_order_iff_of_sigmaCompact hX
  exact ⟨Real.toNNReal K, F, (isKLipschitz_iff_lipschitzWith hK.le).mp hFLip, hFiff⟩

/-- Non-degenerate compact radial witness on `[0, 1]`: there exists a nonempty compact family of
order-preserving `1`-Lipschitz bounded continuous functions representing the order on
`Set.Icc (0 : ℝ) 1`. -/
theorem exists_isCompact_monotone_one_lipschitz_representation_unitInterval :
    ∃ ℱ : Set (Set.Icc (0 : ℝ) 1 →ᵇ ℝ),
      ℱ.Nonempty ∧
      IsCompact ℱ ∧
      (∀ F ∈ ℱ, IsMonotoneKLipschitz 1 (F : Set.Icc (0 : ℝ) 1 → ℝ) ∧
        ‖F‖ ≤ Metric.diam (Set.univ : Set (Set.Icc (0 : ℝ) 1))) ∧
      (⨆ F ∈ ℱ, ‖F‖) ≤ Metric.diam (Set.univ : Set (Set.Icc (0 : ℝ) 1)) ∧
      RepresentsOrder ((fun F : Set.Icc (0 : ℝ) 1 →ᵇ ℝ ↦ (F : Set.Icc (0 : ℝ) 1 → ℝ)) '' ℱ) :=
  exists_isCompact_monotone_one_lipschitz_representation (isRadial_real.subtype (Set.Icc 0 1))

/-- Non-degenerate `σ`-compact non-compact radial witness on `ℝ`: there exists a strictly monotone
Lipschitz real-valued function on `ℝ` with positive Lipschitz constant. -/
theorem exists_strictMono_lipschitz_real :
    ∃ K : ℝ, 0 < K ∧ ∃ F : ℝ → ℝ, IsKLipschitz K F ∧ StrictMono F :=
  exists_strictMono_lipschitz_of_sigmaCompact isRadial_real

end SigmaCompactRepresentation

/-! ### 6. Continuous Utility Representation of Closed Total Preorders (Corollary 10) -/

section ContinuousUtility

/-- Every closed total preorder on a compact metric space `X` admits a continuous utility function
`u : X → ℝ` satisfying `y ≤ x ↔ u y ≤ u x` for all `x, y : X`. -/
theorem exists_continuous_utility_of_compact_totalPreorder {X : Type*} [MetricSpace X]
    [CompactSpace X] [Preorder X] [hTot : Std.Total (α := X) (· ≤ ·)] [OrderClosedTopology X] :
    ∃ u : X → ℝ, Continuous u ∧ ∀ x y : X, y ≤ x ↔ u y ≤ u x := by
  let U_lt : Set (X × X) := {p : X × X | ¬ p.1 ≤ p.2}
  rcases U_lt.eq_empty_or_nonempty with hEmpty | hNe
  · refine ⟨fun _ ↦ 0, continuous_const, fun x y ↦ ⟨fun _ ↦ le_rfl, fun _ ↦ ?_⟩⟩
    by_contra hNotLe
    have hMem : (y, x) ∈ U_lt := hNotLe
    rw [hEmpty] at hMem
    exact hMem.elim
  · have hSep : ∀ p : U_lt, ∃ g : X → ℝ,
        Continuous g ∧ Monotone g ∧ (∀ w : X, g w ∈ Set.Icc 0 1) ∧ g p.1.2 < g p.1.1 := by
      intro p
      let y : X := p.1.1
      let x : X := p.1.2
      have hNotLe : ¬ (y ≤ x) := p.2
      have hDisj : Disjoint (Set.Iic x) (Set.Ici y) := by
        rw [Set.disjoint_left]
        intro w hwx hyw
        exact hNotLe (hyw.trans hwx)
      obtain ⟨g, hg_cont, hg_mono, hg_Icc, hg_A, hg_B⟩ :=
        Order.IsNormallyOrderedSpace.exists_continuous_monotone_Icc
          isClosed_Iic (IsLowerSet.Iic x) isClosed_Ici (IsUpperSet.Ici y) hDisj
      have hgx : g x = 0 := hg_A x le_rfl
      have hgy : g y = 1 := hg_B y le_rfl
      refine ⟨g, hg_cont, hg_mono, hg_Icc, ?_⟩
      change g x < g y
      linarith
    choose g hg_cont hg_mono hg_Icc hg_lt using hSep
    let V : U_lt → Set (X × X) := fun p ↦ {q : X × X | g p q.2 < g p q.1}
    have hV_open : ∀ p : U_lt, IsOpen (V p) :=
      fun p ↦ isOpen_lt ((hg_cont p).comp continuous_snd) ((hg_cont p).comp continuous_fst)
    have hV_union : (⋃ p : U_lt, V p) = U_lt := by
      apply Set.Subset.antisymm
      · refine Set.iUnion_subset fun p q hq ↦ ?_
        intro hle
        exact not_le_of_gt hq (hg_mono p hle)
      · intro q hq
        exact Set.mem_iUnion.mpr ⟨⟨q, hq⟩, hg_lt ⟨q, hq⟩⟩
    obtain ⟨T, hT_count, hT_eq⟩ := TopologicalSpace.isOpen_iUnion_countable V hV_open
    have hT_union : (⋃ p ∈ T, V p) = U_lt := hT_eq.trans hV_union
    have hT_ne : T.Nonempty := by
      rcases hNe with ⟨q₀, hq₀⟩
      rw [← hT_union] at hq₀
      rcases Set.mem_iUnion₂.mp hq₀ with ⟨p, hpT, _⟩
      exact ⟨p, hpT⟩
    obtain ⟨seq, rfl⟩ := hT_count.exists_eq_range hT_ne
    let fn : ℕ → X → ℝ := fun n ↦ g (seq n)
    let term : ℕ → X → ℝ := fun n w ↦ (1 / 2 : ℝ) ^ (n + 1) * fn n w
    have hTermNorm : ∀ (n : ℕ) (w : X), ‖term n w‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := by
      intro n w
      have hIcc := hg_Icc (seq n) w
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (half_pow_succ_pos n), abs_of_nonneg hIcc.1]
      exact mul_le_of_le_one_right (half_pow_succ_pos n).le hIcc.2
    have hSum : ∀ w : X, Summable (fun n : ℕ ↦ term n w) :=
      fun w ↦ Summable.of_norm_bounded summable_half_pow_succ (fun n ↦ hTermNorm n w)
    let u : X → ℝ := fun w ↦ ∑' n : ℕ, term n w
    have hu_cont : Continuous u :=
      continuous_tsum (fun n ↦ continuous_const.mul (hg_cont (seq n)))
        summable_half_pow_succ hTermNorm
    refine ⟨u, hu_cont, fun x y ↦ ?_⟩
    constructor
    · intro hyx
      exact (hSum y).tsum_le_tsum
        (fun n ↦ mul_le_mul_of_nonneg_left (hg_mono (seq n) hyx) (half_pow_succ_pos n).le)
        (hSum x)
    · intro huyx
      by_contra hNotLe
      have hMemU : (y, x) ∈ U_lt := hNotLe
      rw [← hT_union] at hMemU
      rcases Set.mem_iUnion₂.mp hMemU with ⟨_, ⟨n₀, rfl⟩, hn₀⟩
      have hxy : x ≤ y := (hTot.total y x).resolve_left hNotLe
      have hTermLe : ∀ n : ℕ, term n x ≤ term n y :=
        fun n ↦ mul_le_mul_of_nonneg_left (hg_mono (seq n) hxy) (half_pow_succ_pos n).le
      have hTermLt : term n₀ x < term n₀ y :=
        mul_lt_mul_of_pos_left hn₀ (half_pow_succ_pos n₀)
      have hux_lt : u x < u y := (hSum x).tsum_lt_tsum hTermLe hTermLt (hSum y)
      linarith

private structure ClosedRelWrap (X : Type*) (R : X → X → Prop) where
  ofWrap : X

private instance instMetricSpaceClosedRelWrap {X : Type*} [MetricSpace X] (R : X → X → Prop) :
    MetricSpace (ClosedRelWrap X R) :=
  MetricSpace.induced ClosedRelWrap.ofWrap
    (fun a b h ↦ by cases a; cases b; cases h; rfl) inferInstance

private instance instPreorderClosedRelWrap {X : Type*} (R : X → X → Prop)
    [hRefl : Std.Refl R] [hTrans : IsTrans X R] : Preorder (ClosedRelWrap X R) where
  le a b := R b.ofWrap a.ofWrap
  le_refl a := hRefl.refl a.ofWrap
  le_trans a b c hab hbc := hTrans.trans c.ofWrap b.ofWrap a.ofWrap hbc hab

private instance instTotalClosedRelWrap {X : Type*} (R : X → X → Prop)
    [Std.Refl R] [IsTrans X R] [hTot : Std.Total R] :
    Std.Total (α := ClosedRelWrap X R) (· ≤ ·) :=
  ⟨fun a b ↦ (hTot.total b.ofWrap a.ofWrap).elim Or.inl Or.inr⟩

/-- Relation-parametric continuous utility representation: for any closed total preorder relation
`R` on a compact metric space `X`, there exists a continuous map `u : X → ℝ` such that
`R x y ↔ u y ≤ u x` for all `x, y : X`. -/
theorem exists_continuous_utility_of_closed_total_preorder_rel {X : Type*} [MetricSpace X]
    [CompactSpace X] (R : X → X → Prop) [Std.Refl R] [IsTrans X R]
    [Std.Total R] (hClosed : IsClosed {p : X × X | R p.1 p.2}) :
    ∃ u : X → ℝ, Continuous u ∧ ∀ x y : X, R x y ↔ u y ≤ u x := by
  have hContMk : Continuous (ClosedRelWrap.mk (R := R) : X → ClosedRelWrap X R) :=
    continuous_induced_rng.mpr continuous_id
  have hContOfWrap : Continuous (ClosedRelWrap.ofWrap : ClosedRelWrap X R → X) :=
    continuous_induced_dom
  have hRange : Set.range (ClosedRelWrap.mk (R := R) : X → ClosedRelWrap X R) = Set.univ :=
    Set.range_eq_univ.mpr fun w ↦ ⟨w.ofWrap, rfl⟩
  have : CompactSpace (ClosedRelWrap X R) := by
    refine isCompact_univ_iff.mp ?_
    rw [← hRange, ← Set.image_univ]
    exact isCompact_univ.image hContMk
  have : OrderClosedTopology (ClosedRelWrap X R) :=
    ⟨by
      have hPre : {q : ClosedRelWrap X R × ClosedRelWrap X R | q.1 ≤ q.2} =
          (fun q : ClosedRelWrap X R × ClosedRelWrap X R ↦ (q.2.ofWrap, q.1.ofWrap)) ⁻¹'
            {p : X × X | R p.1 p.2} := rfl
      rw [hPre]
      exact hClosed.preimage
        ((hContOfWrap.comp continuous_snd).prodMk (hContOfWrap.comp continuous_fst))⟩
  obtain ⟨uW, huW_cont, huW_iff⟩ :=
    exists_continuous_utility_of_compact_totalPreorder (X := ClosedRelWrap X R)
  exact ⟨fun x ↦ uW ⟨x⟩, huW_cont.comp hContMk, fun x y ↦ huW_iff ⟨x⟩ ⟨y⟩⟩

end ContinuousUtility

end Papers.arxiv_2305_00511
