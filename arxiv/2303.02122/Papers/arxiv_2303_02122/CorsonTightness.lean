module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo Martínez-Cervantes, Alejandro
   Poveda, "On the property (C) of Corson and other sequential properties of Banach spaces",
   arXiv:2303.02122v1, https://arxiv.org/abs/2303.02122v1, DOI:
   https://doi.org/10.1016/j.jmaa.2023.127441. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Topology.Cardinal.BaloghMooreMrowka
public import Papers.arxiv_2303_02122.Defs
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Compactness.CountablyCompact
import Papers.arxiv_2303_02122.PropertyEPrime
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# From Corson's Property (C) to Countable Tightness under the Proper Forcing Axiom

This module formalizes Section 3 of Gonzalo Martínez-Cervantes and
Alejandro Poveda, *"On the property (C) of Corson and other sequential properties of Banach
spaces"* (`arXiv:2303.02122v1`), establishing under the Proper Forcing Axiom
(`Forcing.ProperForcingAxiom`) that every Banach space with Corson's property `(C)` has weak-star
countably tight dual unit ball, and hence weak-star sequential dual ball and property `ℰ'`.

## Main results

All declarations reside in `namespace Papers.arxiv_2303_02122`:

- `balogh_exists_increasingOmegaOneSeq`: Zoltán Balogh's increasing `ω₁`-sequence theorem on a
  noncompact countably compact regular Hausdorff space carrying a free closed filter under
  `Forcing.ProperForcingAxiom`.
- `hasCountablyTightDualBall_of_hasCorsonProperty_of_pfa`: under `Forcing.ProperForcingAxiom`,
  every real Banach space `X` with Corson's property `(C)` has weak-star countably tight dual unit
  ball (`HasCountablyTightDualBall X`), proved via Hahn–Banach weak-star half-space separation,
  the convex-neighborhood closed filter on a non-closed countably closed subset `S ⊆ B_{X*}`,
  Balogh's increasing `ω₁`-sequence theorem, and Pol's characterization applied to the increasing
  union `⋃ β < ω₁, closure (convexHull ℝ {x_α : α < β})`.
- `hasWeakStarSequentialDualBall_of_hasCountablyTightDualBall_of_pfa`: under
  `Forcing.ProperForcingAxiom`, countable tightness of `(B_{X*}, w*)` implies weak-star
  sequentiality (`HasWeakStarSequentialDualBall X`) by Balogh's resolution of the Moore–Mrówka
  problem.
- `hasCorsonProperty_iff_hasCountablyTightDualBall_of_pfa`,
  `hasWeakStarSequentialDualBall_iff_hasCountablyTightDualBall_of_pfa`,
  `hasWeakStarSequentialDualBall_iff_hasCorsonProperty_of_pfa`,
  `hasPropertyEPrime_of_hasCorsonProperty_of_pfa`, and
  `hasCountablyTightDualBall_of_lindelofSpace_weakSpace_of_pfa`: equivalences and consequences
  among Corson's property `(C)`, weak-star countable tightness, weak-star sequentiality, property
  `ℰ'`, and weak-Lindelöf Banach spaces under `Forcing.ProperForcingAxiom`.
- `infinite_dimensional_ulift_lp_two_witness`: universe-polymorphic infinite-dimensional real
  Banach space `lp (fun _ : ULift.{u} ℕ ↦ ℝ) 2` simultaneously satisfying `CompleteSpace`,
  `HasPropertyEPrime`, `HasWeakStarSequentialDualBall`, `NormedSpace.HasCorsonProperty`, and
  `HasCountablyTightDualBall`.

## Source correspondence

- `arXiv:2303.02122v1`, Section 3 (`main.tex:558–567`): Definitions 7 and 8 (increasing
  `ω₁`-sequences for a pair of reflexive relations `⟨L, R⟩`, closed filters, `ℱ`-small subsets,
  and `ℱ`-small-valued relations) correspond canonically to
  `TopologicalSpace.IsIncreasingOmegaOneSeq`, `TopologicalSpace.IsClosedFilter`,
  `TopologicalSpace.IsFreeClosedFilter`, `TopologicalSpace.IsFilterSmall`, and
  `TopologicalSpace.IsFilterSmallValued` from `PaperLib.Topology.Cardinal.ClosedFilter`.
- `arXiv:2303.02122v1`, Theorem 9 (, `main.tex:580–586`):
  `balogh_exists_increasingOmegaOneSeq` (specializing
  `TopologicalSpace.balogh_exists_increasingOmegaOneSeq_of_pfa`).
- `arXiv:2303.02122v1`, Lemma 6 (, `main.tex:552–555, 589–608`, including
  equation (3)  at `main.tex:601–604`):
  `hasCountablyTightDualBall_of_hasCorsonProperty_of_pfa`.
- `arXiv:2303.02122v1`, Section 1 (`main.tex:389–406`) and Section 3 (`main.tex:610–619`):
  `hasWeakStarSequentialDualBall_of_hasCountablyTightDualBall_of_pfa`,
  `hasCorsonProperty_iff_hasCountablyTightDualBall_of_pfa`,
  `hasWeakStarSequentialDualBall_iff_hasCorsonProperty_of_pfa`,
  `hasPropertyEPrime_of_hasCorsonProperty_of_pfa`, and
  `hasCountablyTightDualBall_of_lindelofSpace_weakSpace_of_pfa`.

All proofs in this module rely on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) together with Zoltán Balogh's two published theorems under
`Forcing.ProperForcingAxiom` (`TopologicalSpace.balogh_exists_increasingOmegaOneSeq_of_pfa` and
`TopologicalSpace.balogh_sequentialSpace_of_isCountablyTight_of_pfa`).
-/

public section

namespace Papers.arxiv_2303_02122

open Filter Set
open scoped Topology

universe u

/-! ### Balogh's increasing `ω₁`-sequence theorem -/

/-- Let `T` be a noncompact countably compact regular Hausdorff topological space carrying a free
closed filter `ℱ`, and let `L, R ⊆ T × T` be reflexive binary relations such that `L` is
`ℱ`-small-valued and for every `x : T` the slice `L(x)` is closed and the slice `R(x)` is open.
Under `Forcing.ProperForcingAxiom.{u}`, there exists an increasing `ω₁`-sequence in `T` for the
pair `(L, R)` (Zoltán Balogh, 1988, *Proc. Amer. Math. Soc.* 105, 755–764). -/
theorem balogh_exists_increasingOmegaOneSeq
    (hpfa : Forcing.ProperForcingAxiom.{u})
    (T : Type u) [TopologicalSpace T] [CountablyCompactSpace T] [RegularSpace T] [T2Space T]
    (hnc : ¬ CompactSpace T)
    {ℱ : Set (Set T)} (hℱ : TopologicalSpace.IsFreeClosedFilter ℱ)
    {L R : Set (T × T)}
    (hL_refl : ∀ x : T, (x, x) ∈ L) (hR_refl : ∀ x : T, (x, x) ∈ R)
    (hL_small : TopologicalSpace.IsFilterSmallValued ℱ L)
    (hL_closed : ∀ x : T, IsClosed (TopologicalSpace.relSlice L x))
    (hR_open : ∀ x : T, IsOpen (TopologicalSpace.relSlice R x)) :
    ∃ x : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → T,
      TopologicalSpace.IsIncreasingOmegaOneSeq L R x :=
  TopologicalSpace.balogh_exists_increasingOmegaOneSeq_of_pfa
    hpfa T hnc hℱ hL_refl hR_refl hL_small hL_closed hR_open

/-! ### Weak-star half-space separation and closed-filter base on `S ⊆ B_{X*}` -/

/-- Closed-filter base on a subspace `↥S` of `↥(dualUnitBall X)` around a boundary point
`xStar ∈ closure S \ S`, consisting of sets `(Subtype.val : ↥S → ↥(dualUnitBall X)) ⁻¹' closure U`
(`closure U ∩ S`) as `U` ranges over weak-star open neighborhoods of `xStar` in
`↥(dualUnitBall X)` whose ambient image in `WeakDual ℝ X` is convex. -/
private def convexNhdsClosedBase {X : Type u} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (S : Set ↥(dualUnitBall X)) (xStar : ↥(dualUnitBall X)) : Set (Set ↥S) :=
  {F : Set ↥S | ∃ U : Set ↥(dualUnitBall X),
    IsOpen U ∧ Convex ℝ ((Subtype.val : ↥(dualUnitBall X) → WeakDual ℝ X) '' U) ∧
      xStar ∈ U ∧ F = (Subtype.val : ↥S → ↥(dualUnitBall X)) ⁻¹' closure U}

/-- For `xStar ∈ closure S`, the family `convexNhdsClosedBase S xStar` forms a closed-filter base
on `↥S`. -/
private lemma isClosedFilterBase_convexNhdsClosedBase {X : Type u} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] {S : Set ↥(dualUnitBall X)} {xStar : ↥(dualUnitBall X)}
    (hxStar_cl : xStar ∈ closure S) :
    TopologicalSpace.IsClosedFilterBase (convexNhdsClosedBase S xStar) := by
  refine TopologicalSpace.isClosedFilterBase_iff.mpr ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨(Subtype.val : ↥S → ↥(dualUnitBall X)) ⁻¹' closure Set.univ,
      Set.univ, isOpen_univ, ?_, mem_univ xStar, rfl⟩
    rw [Subtype.coe_image_univ]
    exact convex_dualUnitBall X
  · rintro ⟨U, hU_open, -, hxStar_U, hemp⟩
    obtain ⟨z, hzU, hzS⟩ := mem_closure_iff.mp hxStar_cl U hU_open hxStar_U
    have hz_mem : (⟨z, hzS⟩ : ↥S) ∈
        (Subtype.val : ↥S → ↥(dualUnitBall X)) ⁻¹' closure U := subset_closure hzU
    rw [← hemp] at hz_mem
    exact hz_mem
  · rintro _ ⟨U, -, -, -, rfl⟩
    exact isClosed_closure.preimage continuous_subtype_val
  · rintro _ ⟨U₁, hU₁_open, hU₁_conv, hx₁, rfl⟩ _ ⟨U₂, hU₂_open, hU₂_conv, hx₂, rfl⟩
    refine ⟨(Subtype.val : ↥S → ↥(dualUnitBall X)) ⁻¹' closure (U₁ ∩ U₂),
      ⟨U₁ ∩ U₂, hU₁_open.inter hU₂_open, ?_, ⟨hx₁, hx₂⟩, rfl⟩, ?_⟩
    · rw [Set.image_inter Subtype.coe_injective]
      exact hU₁_conv.inter hU₂_conv
    · exact preimage_mono (subset_inter (closure_mono inter_subset_left)
        (closure_mono inter_subset_right))

/-- Distinct elements `y ≠ xStar` in `↥(dualUnitBall X)` are strictly separated by evaluation at
some vector `v : X`. -/
private lemma exists_eval_lt_of_ne {X : Type u} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {y xStar : ↥(dualUnitBall X)} (hne : y ≠ xStar) :
    ∃ v : X, (y : WeakDual ℝ X) v < (xStar : WeakDual ℝ X) v := by
  have hval : (y : WeakDual ℝ X) ≠ (xStar : WeakDual ℝ X) := Subtype.coe_ne_coe.mpr hne
  obtain ⟨v₀, hv₀⟩ := DFunLike.ne_iff.mp hval
  rcases lt_or_gt_of_ne hv₀ with hlt | hgt
  · exact ⟨v₀, hlt⟩
  · refine ⟨-v₀, ?_⟩
    simp only [map_neg, neg_lt_neg_iff]
    exact hgt

/-- Hahn–Banach weak-star half-space separation around a point `y ∈ S` relative to
`xStar ∈ closure S \ S`: for every `y : ↥S`, there exist weak-star open convex neighborhoods `U`
and `G` of `y.1` in `↥(dualUnitBall X)` such that `closure U ⊆ G` and
`(Subtype.val : ↥S → ↥(dualUnitBall X)) ⁻¹' closure G` is small for
`convexNhdsClosedBase S xStar`. -/
private lemma exists_weakStar_halfspace_separation {X : Type u} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] {S : Set ↥(dualUnitBall X)} {xStar : ↥(dualUnitBall X)}
    (hxStar_not : xStar ∉ S) (y : ↥S) :
    ∃ U G : Set ↥(dualUnitBall X),
      IsOpen U ∧ IsOpen G ∧
      Convex ℝ ((Subtype.val : ↥(dualUnitBall X) → WeakDual ℝ X) '' U) ∧
      Convex ℝ ((Subtype.val : ↥(dualUnitBall X) → WeakDual ℝ X) '' G) ∧
      y.1 ∈ U ∧ closure U ⊆ G ∧
      TopologicalSpace.IsFilterSmall (convexNhdsClosedBase S xStar)
        ((Subtype.val : ↥S → ↥(dualUnitBall X)) ⁻¹' closure G) := by
  have hy_ne : y.1 ≠ xStar := fun heq ↦ hxStar_not (heq ▸ y.2)
  obtain ⟨v, hv⟩ := exists_eval_lt_of_ne hy_ne
  let ev : WeakDual ℝ X →L[ℝ] ℝ := WeakBilin.eval (topDualPairing ℝ X) v
  have hev : ∀ z : WeakDual ℝ X, ev z = z v := fun _ ↦ rfl
  let c : ℝ := (y.1 : WeakDual ℝ X) v
  let δ : ℝ := ((xStar : WeakDual ℝ X) v - c) / 4
  have hδ : 0 < δ := by
    dsimp only [δ, c]
    linarith
  let U : Set ↥(dualUnitBall X) := Subtype.val ⁻¹' (ev ⁻¹' Set.Iio (c + δ))
  let G : Set ↥(dualUnitBall X) := Subtype.val ⁻¹' (ev ⁻¹' Set.Iio (c + 2 * δ))
  let W : Set ↥(dualUnitBall X) := Subtype.val ⁻¹' (ev ⁻¹' Set.Ioi (c + 3 * δ))
  have hU_open : IsOpen U := (isOpen_Iio.preimage ev.continuous).preimage continuous_subtype_val
  have hG_open : IsOpen G := (isOpen_Iio.preimage ev.continuous).preimage continuous_subtype_val
  have hW_open : IsOpen W := (isOpen_Ioi.preimage ev.continuous).preimage continuous_subtype_val
  have hU_conv : Convex ℝ ((Subtype.val : ↥(dualUnitBall X) → WeakDual ℝ X) '' U) := by
    rw [Set.image_preimage_eq_inter_range, Subtype.range_coe]
    exact ((convex_Iio (c + δ)).linear_preimage ev.toLinearMap).inter (convex_dualUnitBall X)
  have hG_conv : Convex ℝ ((Subtype.val : ↥(dualUnitBall X) → WeakDual ℝ X) '' G) := by
    rw [Set.image_preimage_eq_inter_range, Subtype.range_coe]
    exact ((convex_Iio (c + 2 * δ)).linear_preimage ev.toLinearMap).inter (convex_dualUnitBall X)
  have hW_conv : Convex ℝ ((Subtype.val : ↥(dualUnitBall X) → WeakDual ℝ X) '' W) := by
    rw [Set.image_preimage_eq_inter_range, Subtype.range_coe]
    exact ((convex_Ioi (c + 3 * δ)).linear_preimage ev.toLinearMap).inter (convex_dualUnitBall X)
  have hyU : y.1 ∈ U := by
    change ev y.1 < c + δ
    rw [hev]
    dsimp only [c]
    linarith
  have hclU_sub : closure U ⊆ Subtype.val ⁻¹' (ev ⁻¹' Set.Iic (c + δ)) :=
    closure_minimal (preimage_mono (preimage_mono Iio_subset_Iic_self))
      ((isClosed_Iic.preimage ev.continuous).preimage continuous_subtype_val)
  have hclU_sub_G : closure U ⊆ G := by
    intro z hz
    have hzK : ev z ≤ c + δ := hclU_sub hz
    change ev z < c + 2 * δ
    linarith
  have hclG_sub : closure G ⊆ Subtype.val ⁻¹' (ev ⁻¹' Set.Iic (c + 2 * δ)) :=
    closure_minimal (preimage_mono (preimage_mono Iio_subset_Iic_self))
      ((isClosed_Iic.preimage ev.continuous).preimage continuous_subtype_val)
  have hclW_sub : closure W ⊆ Subtype.val ⁻¹' (ev ⁻¹' Set.Ici (c + 3 * δ)) :=
    closure_minimal (preimage_mono (preimage_mono Ioi_subset_Ici_self))
      ((isClosed_Ici.preimage ev.continuous).preimage continuous_subtype_val)
  have hxStar_W : xStar ∈ W := by
    change c + 3 * δ < ev xStar
    rw [hev]
    dsimp only [δ, c]
    linarith
  have hsmall : TopologicalSpace.IsFilterSmall (convexNhdsClosedBase S xStar)
      ((Subtype.val : ↥S → ↥(dualUnitBall X)) ⁻¹' closure G) := by
    refine TopologicalSpace.isFilterSmall_iff.mpr
      ⟨(Subtype.val : ↥S → ↥(dualUnitBall X)) ⁻¹' closure W,
        ⟨W, hW_open, hW_conv, hxStar_W, rfl⟩, ?_⟩
    refine eq_empty_iff_forall_notMem.mpr fun z ⟨hzG, hzW⟩ ↦ ?_
    have h1 : ev z.1.1 ≤ c + 2 * δ := hclG_sub hzG
    have h2 : c + 3 * δ ≤ ev z.1.1 := hclW_sub hzW
    linarith
  exact ⟨U, G, hU_open, hG_open, hU_conv, hG_conv, hyU, hclU_sub_G, hsmall⟩

/-- Initial-segment closure and convex-hull closure separation along an increasing `ω₁`-sequence
`x` for the pair `(L_rel, R_rel)`: for every `β < ω₁`,
`closure {x_α : α ≤ β} ⊆ closure (R(x_β)) ⊆ G(x_β) ⊆ B_{X*} \ {x_α : α > β}`,
`convexHull ℝ {x_α : α ≤ β} ⊆ Subtype.val '' G(x_β)`, and
`closure (convexHull ℝ {x_α : α < β}) ⊆ Subtype.val '' G(x_β)`. -/
private lemma omegaOneSeq_closure_and_convexHull_relations {X : Type u}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] {S : Set ↥(dualUnitBall X)}
    {U G : ↥S → Set ↥(dualUnitBall X)}
    (hU_conv : ∀ y, Convex ℝ ((Subtype.val : ↥(dualUnitBall X) → WeakDual ℝ X) '' U y))
    (hG_conv : ∀ y, Convex ℝ ((Subtype.val : ↥(dualUnitBall X) → WeakDual ℝ X) '' G y))
    (hclU_sub_G : ∀ y, closure (U y) ⊆ G y)
    {x : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → ↥S}
    (hx : TopologicalSpace.IsIncreasingOmegaOneSeq
      {p : ↥S × ↥S | p.2.1 ∈ closure (G p.1)} {p : ↥S × ↥S | p.2.1 ∈ U p.1} x)
    (β : Set.Iio (Ordinal.omega 1 : Ordinal.{u})) :
    closure ((fun α ↦ (x α).1) '' Set.Iic β) ⊆
        closure ((Subtype.val : ↥S → ↥(dualUnitBall X)) ''
          TopologicalSpace.relSlice {p : ↥S × ↥S | p.2.1 ∈ U p.1} (x β)) ∧
      closure ((Subtype.val : ↥S → ↥(dualUnitBall X)) ''
          TopologicalSpace.relSlice {p : ↥S × ↥S | p.2.1 ∈ U p.1} (x β)) ⊆ G (x β) ∧
      (∀ ⦃α⦄, β < α → (x α).1 ∉ G (x β)) ∧
      convexHull ℝ ((fun α ↦ ((x α).1 : WeakDual ℝ X)) '' Set.Iic β) ⊆
        (Subtype.val : ↥(dualUnitBall X) → WeakDual ℝ X) '' G (x β) ∧
      closure (convexHull ℝ ((fun α ↦ ((x α).1 : WeakDual ℝ X)) '' Set.Iio β)) ⊆
        (Subtype.val : ↥(dualUnitBall X) → WeakDual ℝ X) '' G (x β) := by
  have hIic_sub_R : (fun α ↦ (x α).1) '' Set.Iic β ⊆
      (Subtype.val : ↥S → ↥(dualUnitBall X)) ''
        TopologicalSpace.relSlice {p : ↥S × ↥S | p.2.1 ∈ U p.1} (x β) := by
    rintro _ ⟨α, hαβ, rfl⟩
    exact ⟨x α, hx.mem_relSlice_right_of_le hαβ, rfl⟩
  have hR_sub_U : (Subtype.val : ↥S → ↥(dualUnitBall X)) ''
      TopologicalSpace.relSlice {p : ↥S × ↥S | p.2.1 ∈ U p.1} (x β) ⊆ U (x β) := by
    rintro _ ⟨z, hz, rfl⟩
    exact TopologicalSpace.mem_relSlice_iff.mp hz
  have hclR_sub_G : closure ((Subtype.val : ↥S → ↥(dualUnitBall X)) ''
      TopologicalSpace.relSlice {p : ↥S × ↥S | p.2.1 ∈ U p.1} (x β)) ⊆ G (x β) :=
    (closure_mono hR_sub_U).trans (hclU_sub_G (x β))
  have h_gt : ∀ ⦃α⦄, β < α → (x α).1 ∉ G (x β) := by
    intro α hβα hmem
    exact hx.not_mem_relSlice_left_of_gt hβα
      (TopologicalSpace.mem_relSlice_iff.mpr (subset_closure hmem))
  have hIic_sub_G : (fun α ↦ ((x α).1 : WeakDual ℝ X)) '' Set.Iic β ⊆
      (Subtype.val : ↥(dualUnitBall X) → WeakDual ℝ X) '' G (x β) := by
    rintro _ ⟨α, hαβ, rfl⟩
    exact mem_image_of_mem Subtype.val
      (hclR_sub_G (closure_mono hIic_sub_R (subset_closure ⟨α, hαβ, rfl⟩)))
  have hconv_Iic : convexHull ℝ ((fun α ↦ ((x α).1 : WeakDual ℝ X)) '' Set.Iic β) ⊆
      (Subtype.val : ↥(dualUnitBall X) → WeakDual ℝ X) '' G (x β) :=
    convexHull_min hIic_sub_G (hG_conv (x β))
  let K : Set (WeakDual ℝ X) :=
    closure ((Subtype.val : ↥(dualUnitBall X) → WeakDual ℝ X) '' U (x β))
  have hIio_sub_K : (fun α ↦ ((x α).1 : WeakDual ℝ X)) '' Set.Iio β ⊆ K := by
    rintro _ ⟨α, hαβ, rfl⟩
    have hmemR : x α ∈ TopologicalSpace.relSlice {p : ↥S × ↥S | p.2.1 ∈ U p.1} (x β) :=
      hx.mem_relSlice_right_of_le (le_of_lt hαβ)
    exact subset_closure ⟨(x α).1, TopologicalSpace.mem_relSlice_iff.mp hmemR, rfl⟩
  have hK_sub_G : K ⊆ (Subtype.val : ↥(dualUnitBall X) → WeakDual ℝ X) '' G (x β) := by
    dsimp only [K]
    rw [closure_image_val_dualUnitBall]
    exact image_mono (hclU_sub_G (x β))
  have hconv_sub_G : closure (convexHull ℝ ((fun α ↦ ((x α).1 : WeakDual ℝ X)) '' Set.Iio β)) ⊆
      (Subtype.val : ↥(dualUnitBall X) → WeakDual ℝ X) '' G (x β) :=
    (closure_minimal (convexHull_min hIio_sub_K (hU_conv (x β)).closure) isClosed_closure).trans
      hK_sub_G
  exact ⟨closure_mono hIic_sub_R, hclR_sub_G, h_gt, hconv_Iic, hconv_sub_G⟩

/-! ### From Corson's property `(C)` to countable tightness and sequentiality under `PFA` -/

/-- Under `Forcing.ProperForcingAxiom.{u}`, if a real Banach space `X` has Corson's property
`(C)`, then its closed dual unit ball `(B_{X*}, w*)` has countable tightness. -/
theorem hasCountablyTightDualBall_of_hasCorsonProperty_of_pfa
    (hpfa : Forcing.ProperForcingAxiom.{u})
    (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hC : NormedSpace.HasCorsonProperty X) :
    HasCountablyTightDualBall X := by
  rw [hasCountablyTightDualBall_iff]
  by_contra hnot_tight
  rw [TopologicalSpace.isCountablyTight_iff_forall_isClosed_of_countable_closure_subset]
    at hnot_tight
  push Not at hnot_tight
  obtain ⟨S, hS_cnt_cl, hS_not_closed⟩ := hnot_tight
  have : CountablyCompactSpace ↥S :=
    TopologicalSpace.countablyCompactSpace_subtype_of_countable_closure_subset hS_cnt_cl
  have hnc : ¬ CompactSpace ↥S := fun hcomp ↦
    hS_not_closed (isCompact_iff_compactSpace.mpr hcomp).isClosed
  have hnot_sub : ¬ closure S ⊆ S := fun hsub ↦
    hS_not_closed (isClosed_of_closure_subset hsub)
  obtain ⟨xStar, hxStar_cl, hxStar_not⟩ := not_subset.mp hnot_sub
  let ℬ : Set (Set ↥S) := convexNhdsClosedBase S xStar
  have hℬ : TopologicalSpace.IsClosedFilterBase ℬ :=
    isClosedFilterBase_convexNhdsClosedBase hxStar_cl
  have hℬ_closed : ∀ B ∈ ℬ, IsClosed B := (TopologicalSpace.isClosedFilterBase_iff.mp hℬ).2.2.1
  classical
  choose U G hU_open hG_open hU_conv hG_conv hyU hclU_sub_G hG_small using
    fun y : ↥S ↦ exists_weakStar_halfspace_separation hxStar_not y
  have hfree : ⋂₀ ℬ = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_
    obtain ⟨F, hFℬ, hdisj⟩ := TopologicalSpace.isFilterSmall_iff.mp (hG_small y)
    have hyG : y ∈ (Subtype.val : ↥S → ↥(dualUnitBall X)) ⁻¹' closure (G y) :=
      subset_closure (hclU_sub_G y (subset_closure (hyU y)))
    have hyF : y ∈ F := hy F hFℬ
    have hmem : y ∈ ((Subtype.val : ↥S → ↥(dualUnitBall X)) ⁻¹' closure (G y)) ∩ F :=
      ⟨hyG, hyF⟩
    rw [hdisj] at hmem
    exact hmem
  let ℱ : Set (Set ↥S) := TopologicalSpace.closedFilterOfBase ℬ
  have hℱ : TopologicalSpace.IsFreeClosedFilter ℱ :=
    hℬ.isFreeClosedFilter_closedFilterOfBase hfree
  let L_rel : Set (↥S × ↥S) := {p | p.2.1 ∈ closure (G p.1)}
  let R_rel : Set (↥S × ↥S) := {p | p.2.1 ∈ U p.1}
  have hL_slice : ∀ y : ↥S, TopologicalSpace.relSlice L_rel y =
      (Subtype.val : ↥S → ↥(dualUnitBall X)) ⁻¹' closure (G y) :=
    fun y ↦ TopologicalSpace.relSlice_def L_rel y
  have hR_slice : ∀ y : ↥S, TopologicalSpace.relSlice R_rel y =
      (Subtype.val : ↥S → ↥(dualUnitBall X)) ⁻¹' U y :=
    fun y ↦ TopologicalSpace.relSlice_def R_rel y
  have hL_refl : ∀ y : ↥S, (y, y) ∈ L_rel := fun y ↦
    subset_closure (hclU_sub_G y (subset_closure (hyU y)))
  have hR_refl : ∀ y : ↥S, (y, y) ∈ R_rel := fun y ↦ hyU y
  have hL_small : TopologicalSpace.IsFilterSmallValued ℱ L_rel := by
    refine TopologicalSpace.isFilterSmallValued_iff.mpr fun y ↦ ?_
    rw [TopologicalSpace.isFilterSmall_closedFilterOfBase_iff hℬ_closed, hL_slice y]
    exact hG_small y
  have hL_closed : ∀ y : ↥S, IsClosed (TopologicalSpace.relSlice L_rel y) := fun y ↦ by
    rw [hL_slice y]
    exact isClosed_closure.preimage continuous_subtype_val
  have hR_open : ∀ y : ↥S, IsOpen (TopologicalSpace.relSlice R_rel y) := fun y ↦ by
    rw [hR_slice y]
    exact (hU_open y).preimage continuous_subtype_val
  obtain ⟨x, hx⟩ := balogh_exists_increasingOmegaOneSeq hpfa ↥S hnc hℱ
    hL_refl hR_refl hL_small hL_closed hR_open
  have hrel := omegaOneSeq_closure_and_convexHull_relations hU_conv hG_conv hclU_sub_G hx
  let C_init : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → Set (WeakDual ℝ X) :=
    fun β ↦ closure (convexHull ℝ ((fun α ↦ ((x α).1 : WeakDual ℝ X)) '' Set.Iio β))
  have hC_init_mono : ∀ ⦃β₁ β₂⦄, β₁ ≤ β₂ → C_init β₁ ⊆ C_init β₂ := fun β₁ β₂ hle ↦
    closure_mono (convexHull_mono (image_mono (Iio_subset_Iio hle)))
  have hC_init_sub_ball : ∀ β, C_init β ⊆ dualUnitBall X := fun β ↦
    ((hrel β).2.2.2.2).trans (Subtype.coe_image_subset (dualUnitBall X) (G (x β)))
  have hC_init_conv : ∀ β, Convex ℝ (C_init β) := fun β ↦
    (convex_convexHull ℝ _).closure
  let L_set : Set (WeakDual ℝ X) := ⋃ β : Set.Iio (Ordinal.omega 1 : Ordinal.{u}), C_init β
  have hL_sub_ball : L_set ⊆ dualUnitBall X := iUnion_subset hC_init_sub_ball
  have hL_conv : Convex ℝ L_set := by
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    obtain ⟨β₁, hz₁β⟩ := mem_iUnion.mp hz₁
    obtain ⟨β₂, hz₂β⟩ := mem_iUnion.mp hz₂
    refine mem_iUnion.mpr ⟨max β₁ β₂, ?_⟩
    exact hC_init_conv (max β₁ β₂)
      (hC_init_mono (le_max_left β₁ β₂) hz₁β)
      (hC_init_mono (le_max_right β₁ β₂) hz₂β) ha hb hab
  have hL_cnt_cl : ∀ D : Set (WeakDual ℝ X), D ⊆ L_set → D.Countable → closure D ⊆ L_set := by
    intro D hDL hDcnt
    choose idx hidx using fun d : ↥D ↦ mem_iUnion.mp (hDL d.2)
    have : Countable ↥D := hDcnt.to_subtype
    obtain ⟨β₀, hβ₀⟩ :=
      TopologicalSpace.exists_upperBound_omega_one_of_countable (countable_range idx)
    have hD_sub : D ⊆ C_init β₀ := fun d hd ↦
      hC_init_mono (hβ₀ (idx ⟨d, hd⟩) (mem_range_self (⟨d, hd⟩ : ↥D))) (hidx ⟨d, hd⟩)
    exact (closure_minimal hD_sub isClosed_closure).trans (subset_iUnion C_init β₀)
  have hPol := (hasCorsonProperty_iff_dualUnitBall_countable_closure X).mp hC
    L_set hL_sub_ball hL_conv
  have hL_closed_set : IsClosed L_set := by
    refine isClosed_of_closure_subset fun f₀ hf₀ ↦ ?_
    obtain ⟨D, hDL, hDcnt, hf₀D⟩ := hPol f₀ hf₀
    exact hL_cnt_cl D hDL hDcnt hf₀D
  let L_sub : Set ↥(dualUnitBall X) :=
    (Subtype.val : ↥(dualUnitBall X) → WeakDual ℝ X) ⁻¹' L_set
  have hL_sub_compact : IsCompact L_sub :=
    (hL_closed_set.preimage continuous_subtype_val).isCompact
  have hL_sub_cover : L_sub ⊆ ⋃ β : Set.Iio (Ordinal.omega 1 : Ordinal.{u}), G (x β) := by
    intro z hz
    obtain ⟨β, hzβ⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨β, (Subtype.coe_injective.mem_set_image).mp ((hrel β).2.2.2.2 hzβ)⟩
  obtain ⟨s, hs_cover⟩ := hL_sub_compact.elim_finite_subcover
    (fun β ↦ G (x β)) (fun β ↦ hG_open (x β)) hL_sub_cover
  let β_zero : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) := ⟨0, Ordinal.omega_pos 1⟩
  let s' : Finset (Set.Iio (Ordinal.omega 1 : Ordinal.{u})) := insert β_zero s
  let m : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) := s'.max' (Finset.insert_nonempty β_zero s)
  let γ : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) :=
    ⟨Order.succ m.1, TopologicalSpace.succ_lt_omega_one m⟩
  have hγ_gt : ∀ β ∈ s, β < γ := by
    intro β hβs
    have hle : β.1 ≤ m.1 := s'.le_max' β (Finset.mem_insert_of_mem hβs)
    exact Subtype.mk_lt_mk.mpr (hle.trans_lt (Order.lt_succ m.1))
  let γ_succ : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) :=
    ⟨Order.succ γ.1, TopologicalSpace.succ_lt_omega_one γ⟩
  have hγ_lt_succ : γ < γ_succ := Subtype.mk_lt_mk.mpr (Order.lt_succ γ.1)
  have hxγ_mem_L : (x γ).1 ∈ L_sub :=
    mem_iUnion.mpr ⟨γ_succ, subset_closure (subset_convexHull ℝ _ ⟨γ, hγ_lt_succ, rfl⟩)⟩
  have hxγ_cov := hs_cover hxγ_mem_L
  simp only [mem_iUnion] at hxγ_cov
  obtain ⟨β, hβs, hxγ_G⟩ := hxγ_cov
  exact (hrel β).2.2.1 (hγ_gt β hβs) hxγ_G

/-- Under `Forcing.ProperForcingAxiom.{u}`, if the dual unit ball `(B_{X*}, w*)` of a real
seminormed space `X` has countable tightness, then `X` has weak-star sequential dual ball (by
Balogh's resolution of the Moore–Mrówka problem). -/
theorem hasWeakStarSequentialDualBall_of_hasCountablyTightDualBall_of_pfa
    (hpfa : Forcing.ProperForcingAxiom.{u})
    (X : Type u) [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (htight : HasCountablyTightDualBall X) :
    HasWeakStarSequentialDualBall X := by
  rw [hasCountablyTightDualBall_iff] at htight
  rw [hasWeakStarSequentialDualBall_iff]
  exact TopologicalSpace.balogh_sequentialSpace_of_isCountablyTight_of_pfa
    hpfa ↥(dualUnitBall X) htight

/-- Under `Forcing.ProperForcingAxiom.{u}`, a real Banach space `X` has Corson's property `(C)`
if and only if `(B_{X*}, w*)` has countable tightness. -/
theorem hasCorsonProperty_iff_hasCountablyTightDualBall_of_pfa
    (hpfa : Forcing.ProperForcingAxiom.{u})
    (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] :
    NormedSpace.HasCorsonProperty X ↔ HasCountablyTightDualBall X :=
  ⟨hasCountablyTightDualBall_of_hasCorsonProperty_of_pfa hpfa X,
    hasCorsonProperty_of_hasCountablyTightDualBall⟩

/-- Under `Forcing.ProperForcingAxiom.{u}`, a real seminormed space `X` has weak-star sequential
dual ball if and only if `(B_{X*}, w*)` has countable tightness. -/
theorem hasWeakStarSequentialDualBall_iff_hasCountablyTightDualBall_of_pfa
    (hpfa : Forcing.ProperForcingAxiom.{u})
    (X : Type u) [SeminormedAddCommGroup X] [NormedSpace ℝ X] :
    HasWeakStarSequentialDualBall X ↔ HasCountablyTightDualBall X :=
  ⟨hasCountablyTightDualBall_of_hasWeakStarSequentialDualBall,
    hasWeakStarSequentialDualBall_of_hasCountablyTightDualBall_of_pfa hpfa X⟩

/-- Under `Forcing.ProperForcingAxiom.{u}`, a real Banach space `X` has weak-star sequential dual
ball if and only if `X` has Corson's property `(C)`. -/
theorem hasWeakStarSequentialDualBall_iff_hasCorsonProperty_of_pfa
    (hpfa : Forcing.ProperForcingAxiom.{u})
    (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] :
    HasWeakStarSequentialDualBall X ↔ NormedSpace.HasCorsonProperty X :=
  (hasWeakStarSequentialDualBall_iff_hasCountablyTightDualBall_of_pfa hpfa X).trans
    (hasCorsonProperty_iff_hasCountablyTightDualBall_of_pfa hpfa X).symm

/-- Under `Forcing.ProperForcingAxiom.{u}`, every real Banach space `X` with Corson's property
`(C)` satisfies property `ℰ'`. -/
theorem hasPropertyEPrime_of_hasCorsonProperty_of_pfa
    (hpfa : Forcing.ProperForcingAxiom.{u})
    (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hC : NormedSpace.HasCorsonProperty X) :
    HasPropertyEPrime X :=
  hasPropertyEPrime_of_hasWeakStarSequentialDualBall
    (hasWeakStarSequentialDualBall_of_hasCountablyTightDualBall_of_pfa hpfa X
      (hasCountablyTightDualBall_of_hasCorsonProperty_of_pfa hpfa X hC))

/-- Under `Forcing.ProperForcingAxiom.{u}`, a real Banach space `X` has property `ℰ'` if and only
if `X` has Corson's property `(C)`. -/
theorem hasPropertyEPrime_iff_hasCorsonProperty_of_pfa
    (hpfa : Forcing.ProperForcingAxiom.{u})
    (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] :
    HasPropertyEPrime X ↔ NormedSpace.HasCorsonProperty X :=
  ⟨hasCorsonProperty_of_hasPropertyEPrime X, hasPropertyEPrime_of_hasCorsonProperty_of_pfa hpfa X⟩

/-- Under `Forcing.ProperForcingAxiom.{u}`, a real Banach space `X` has property `ℰ'` if and only
if `(B_{X*}, w*)` has countable tightness. -/
theorem hasPropertyEPrime_iff_hasCountablyTightDualBall_of_pfa
    (hpfa : Forcing.ProperForcingAxiom.{u})
    (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] :
    HasPropertyEPrime X ↔ HasCountablyTightDualBall X :=
  (hasPropertyEPrime_iff_hasCorsonProperty_of_pfa hpfa X).trans
    (hasCorsonProperty_iff_hasCountablyTightDualBall_of_pfa hpfa X)

/-- Under `Forcing.ProperForcingAxiom.{u}`, a real Banach space `X` has property `ℰ'` if and only
if `X` has weak-star sequential dual ball. -/
theorem hasPropertyEPrime_iff_hasWeakStarSequentialDualBall_of_pfa
    (hpfa : Forcing.ProperForcingAxiom.{u})
    (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] :
    HasPropertyEPrime X ↔ HasWeakStarSequentialDualBall X :=
  (hasPropertyEPrime_iff_hasCountablyTightDualBall_of_pfa hpfa X).trans
    (hasWeakStarSequentialDualBall_iff_hasCountablyTightDualBall_of_pfa hpfa X).symm

/-- **Main Four-Way Equivalence under `PFA`**: under `Forcing.ProperForcingAxiom.{u}`, for every
real Banach space `X`, the following four conditions are equivalent:
1. `X` has property `ℰ'` (`HasPropertyEPrime X`);
2. `X` has weak-star sequential dual ball (`HasWeakStarSequentialDualBall X`);
3. `X` has Corson's property `(C)` (`NormedSpace.HasCorsonProperty X`);
4. `(B_{X*}, w*)` has countable tightness (`HasCountablyTightDualBall X`). -/
theorem tfae_propertyEPrime_sequential_corson_countablyTight_of_pfa
    (hpfa : Forcing.ProperForcingAxiom.{u})
    (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] :
    [HasPropertyEPrime X,
      HasWeakStarSequentialDualBall X,
      NormedSpace.HasCorsonProperty X,
      HasCountablyTightDualBall X].TFAE := by
  have h13 : HasPropertyEPrime X → NormedSpace.HasCorsonProperty X :=
    hasCorsonProperty_of_hasPropertyEPrime X
  have h34 : NormedSpace.HasCorsonProperty X → HasCountablyTightDualBall X :=
    hasCountablyTightDualBall_of_hasCorsonProperty_of_pfa hpfa X
  have h42 : HasCountablyTightDualBall X → HasWeakStarSequentialDualBall X :=
    hasWeakStarSequentialDualBall_of_hasCountablyTightDualBall_of_pfa hpfa X
  have h21 : HasWeakStarSequentialDualBall X → HasPropertyEPrime X :=
    hasPropertyEPrime_of_hasWeakStarSequentialDualBall
  have h12 : HasPropertyEPrime X ↔ HasWeakStarSequentialDualBall X :=
    ⟨fun h ↦ h42 (h34 (h13 h)), h21⟩
  have h13' : HasPropertyEPrime X ↔ NormedSpace.HasCorsonProperty X :=
    ⟨h13, fun h ↦ h21 (h42 (h34 h))⟩
  have h14 : HasPropertyEPrime X ↔ HasCountablyTightDualBall X :=
    ⟨fun h ↦ h34 (h13 h), fun h ↦ h21 (h42 h)⟩
  simp only [List.TFAE, List.mem_cons, List.not_mem_nil, or_false]
  rintro p (rfl | rfl | rfl | rfl) q (rfl | rfl | rfl | rfl)
  · exact Iff.rfl
  · exact h12
  · exact h13'
  · exact h14
  · exact h12.symm
  · exact Iff.rfl
  · exact h12.symm.trans h13'
  · exact h12.symm.trans h14
  · exact h13'.symm
  · exact h13'.symm.trans h12
  · exact Iff.rfl
  · exact h13'.symm.trans h14
  · exact h14.symm
  · exact h14.symm.trans h12
  · exact h14.symm.trans h13'
  · exact Iff.rfl

/-- Under `Forcing.ProperForcingAxiom.{u}`, if a real Banach space `X` is Lindelöf in its weak
topology `WeakSpace ℝ X`, then `(B_{X*}, w*)` has countable tightness. -/
theorem hasCountablyTightDualBall_of_lindelofSpace_weakSpace_of_pfa
    (hpfa : Forcing.ProperForcingAxiom.{u})
    (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [LindelofSpace (WeakSpace ℝ X)] :
    HasCountablyTightDualBall X :=
  hasCountablyTightDualBall_of_hasCorsonProperty_of_pfa hpfa X
    (hasCorsonProperty_of_lindelofSpace_weakSpace X)

/-! ### Universe-polymorphic infinite-dimensional Banach-space witness -/

/-- Universe-polymorphic infinite-dimensional witness in `Type u`: the separable Hilbert space
`lp (fun _ : ULift.{u} ℕ ↦ ℝ) 2` is an infinite-dimensional complete real normed space that
simultaneously satisfies `HasPropertyEPrime`, `HasWeakStarSequentialDualBall`,
`NormedSpace.HasCorsonProperty`, and `HasCountablyTightDualBall`. -/
theorem infinite_dimensional_ulift_lp_two_witness :
    ¬ FiniteDimensional ℝ (lp (fun _ : ULift.{u} ℕ ↦ ℝ) 2) ∧
      CompleteSpace (lp (fun _ : ULift.{u} ℕ ↦ ℝ) 2) ∧
      HasPropertyEPrime (lp (fun _ : ULift.{u} ℕ ↦ ℝ) 2) ∧
      HasWeakStarSequentialDualBall (lp (fun _ : ULift.{u} ℕ ↦ ℝ) 2) ∧
      NormedSpace.HasCorsonProperty (lp (fun _ : ULift.{u} ℕ ↦ ℝ) 2) ∧
      HasCountablyTightDualBall (lp (fun _ : ULift.{u} ℕ ↦ ℝ) 2) := by
  let E := lp (fun _ : ULift.{u} ℕ ↦ ℝ) 2
  have hnot_fin : ¬ FiniteDimensional ℝ E := by
    intro hfin
    have hli : LinearIndependent ℝ (fun i : ULift.{u} ℕ ↦ lp.single 2 i (1 : ℝ)) :=
      lp.linearIndependent_single_one
    have : Finite (ULift.{u} ℕ) := hli.finite
    exact not_finite (ULift.{u} ℕ)
  have hsep : TopologicalSpace.SeparableSpace E := lp.separableSpace (by norm_num)
  have hang : HasWeakStarAngelicDual E := hasWeakStarAngelicDual_of_separableSpace E
  have hseq : HasWeakStarSequentialDualBall E :=
    hasWeakStarSequentialDualBall_of_hasWeakStarAngelicDual hang
  have hct : HasCountablyTightDualBall E :=
    hasCountablyTightDualBall_of_hasWeakStarSequentialDualBall hseq
  have hEp : HasPropertyEPrime E := hasPropertyEPrime_of_hasWeakStarSequentialDualBall hseq
  have hC : NormedSpace.HasCorsonProperty E :=
    hasCorsonProperty_of_hasCountablyTightDualBall hct
  exact ⟨hnot_fin, inferInstance, hEp, hseq, hC, hct⟩

end Papers.arxiv_2303_02122
