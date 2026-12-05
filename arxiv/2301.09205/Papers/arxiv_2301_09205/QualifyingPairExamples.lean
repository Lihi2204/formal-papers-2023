module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suddhasattwa Das, "The categorical basis of
   dynamical entropy", arXiv:2301.09205, https://arxiv.org/abs/2301.09205, DOI:
   https://doi.org/10.1007/s10485-024-09763-2. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09205.QualifyingPair
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.Data.Fintype.Order

import Mathlib.CategoryTheory.Limits.Preorder

/-!
# Qualifying Pair Counterexamples and Sup-Closed Benchmark

This module constructs concrete sharpness counterexamples and benchmarks for the Kan-extension
qualifying-pair criteria in Theorem 2 of `arXiv:2301.09205` (Sections 3
and 7):

- On `Set (Set.Icc (0 : ℝ) 1)` along `UnitSegmentSubcat`, `unitIntervalDiam` and `unitIntervalLeb`
  admit `unitIntervalDiam ⟶ unitIntervalLeb`, yet fail `IsQualifyingPair` at `[0, 1/2]` and
  `[0, 1/2)`.
- Restricting to `SupClosedUnitSet` yields `IsOrderedQualifyingPair`
  (`isOrderedQualifyingPair_supClosedUnitLeb_diam`), while `D({0, 1}) = 0 < 1 = L({0, 1})` refutes
  `IsPaperQualifyingPair` (`not_isPaperQualifyingPair_supClosedUnitLeb_diam`).
- Without `[Quiver.IsThin E]` (Theorem 2(i)), the conjunction monoid category
  `E₀ = SingleObj BoolAnd` admits a retraction `Gr₀ ⋙ G₀ = 𝟭 E₀`, `counit₀ : G₀ ⋙ Gr₀ ⟶ 𝟭 X₀`,
  and `G₀.IsLeftKanExtension (𝟙 G₀)`, yet no `η` makes `G₀.IsLeftKanExtension η` along
  `Gr₀ ⋙ 𝟭 X₀` (`not_isLeftKanExtension_of_nonthin_e`).
- Without fullness of `Gr ⋙ ι` (Theorem 2(ii)), the faithful object-injective non-full functor
  `boolIndiscreteIncl : Bool ⥤ BoolIndiscrete` gives `D = true` and `L = false` everywhere, refuting
  `Nonempty (D ⟶ L)` (`not_nonempty_natTrans_boolIndiscreteLeftKan_to_rightKan`).
- Without `[Preorder X]` (Theorem 2(iii)), the two-object non-thin category `NonThinPairCat` with
  `E = Discrete Unit` satisfies fullness of `Gr ⋙ ι`, `Nonempty (D ⟶ L)`, and attained Kan bounds,
  yet refutes `IsQualifyingPair L D` (`not_isQualifyingPair_nonThinPair`).

## Main declarations

- `UnitSegmentSubcat`, `unitIntervalIncl`, `unitIntervalGrain`, `unitIntervalFree`,
  `unitIntervalDiam`, `unitIntervalLeb`, `unitIntervalDiamIsPointwiseLeftKan`,
  `nonempty_natTrans_unitIntervalDiam_to_leb`, `exists_unitIntervalLeb_eq_diam_not_le`,
  `not_isQualifyingPair_unitIntervalLeb_diam`, `exists_unitIntervalDiam_lt_leb`,
  `not_nonempty_natTrans_unitIntervalLeb_to_diam`: `[0, 1]` boundary and separation examples.
- `SupClosedUnitSet`, `supClosedUnitFree`, `supClosedUnitDiam`, `supClosedUnitLeb`,
  `isOrderedQualifyingPair_supClosedUnitLeb_diam`,
  `not_isPaperQualifyingPair_supClosedUnitLeb_diam`: sup-closed ordered-qualifying-pair benchmark
  and refutation of `IsPaperQualifyingPair`.
- `BoolAnd`, `E₀`, `X₀`, `G₀`, `Gr₀`, `gr0_comp_g0`, `counit₀`, `g0_isLeftKanExtension`,
  `not_isLeftKanExtension_of_nonthin_e`: non-thin `E` counterexample to Theorem 2(i).
- `BoolIndiscrete`, `boolIndiscreteIncl`, `boolIndiscreteIncl_obj_injective`,
  `not_full_boolIndiscreteIncl`, `boolIndiscreteLeftKan`, `boolIndiscreteRightKan`,
  `not_nonempty_natTrans_boolIndiscreteLeftKan_to_rightKan`: non-full `ι` counterexample to
  Theorem 2(ii).
- `NonThinPairCat`, `NonThinPairHom`, `nonThinPairG`, `nonThinPairGr`, `nonThinPairGr_comp_g`,
  `nonThinPairCounit`, `nonThinPairLeftKan`, `nonThinPairRightKan`,
  `nonempty_natTrans_nonThinPairLeftKan_to_rightKan`, `nonThinPair_kan_bounds_attained`,
  `not_isQualifyingPair_nonThinPair`: non-thin `X` counterexample to Theorem 2(iii).

## Source correspondence

Corresponds to `2023_09_24_ec.tex`:

- Section 3 (`\label{sec:qualify}`, lines 247–308) and Theorem 2 (`\label{thm:qualify}`,
  lines 296–303, 726–775): sharpness of attainment, thinness (`E`, `X`), and fullness (`ι`)
  hypotheses, and strict separation between left and right Kan extensions.
-/

@[expose] public section

namespace Papers.arxiv_2301_09205

open CategoryTheory Category Limits Functor
open scoped Papers.arxiv_2301_09205

section UnitIntervalCounterexample

/-- Standing witness `(0 : ℝ) ≤ 1` activating `CompleteLinearOrder (Set.Icc (0 : ℝ) 1)`. -/
local instance instFactZeroLeOneReal : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩

/-- Full subcategory of subsets of `Set.Icc (0 : ℝ) 1` given by principal initial segments
`Set.Iic e`. -/
abbrev UnitSegmentSubcat : Type :=
  { S : Set (Set.Icc (0 : ℝ) 1) // ∃ e : Set.Icc (0 : ℝ) 1, S = Set.Iic e }

/-- Inclusion functor `UnitSegmentSubcat ⥤ Set (Set.Icc (0 : ℝ) 1)`. -/
def unitIntervalIncl : UnitSegmentSubcat ⥤ Set (Set.Icc (0 : ℝ) 1) :=
  Monotone.functor (f := Subtype.val) fun _ _ h ↦ h

/-- Supremum functor `UnitSegmentSubcat ⥤ Set.Icc (0 : ℝ) 1` sending `Set.Iic e` to `e`. -/
noncomputable def unitIntervalGrain : UnitSegmentSubcat ⥤ Set.Icc (0 : ℝ) 1 :=
  Monotone.functor (f := fun S ↦ sSup S.1) fun _ _ h ↦ sSup_le_sSup h

/-- Principal-segment functor `Set.Icc (0 : ℝ) 1 ⥤ UnitSegmentSubcat` sending `e` to `Set.Iic e`. -/
def unitIntervalFree : Set.Icc (0 : ℝ) 1 ⥤ UnitSegmentSubcat :=
  Monotone.functor (f := fun e ↦ ⟨Set.Iic e, e, rfl⟩) fun _ _ h ↦ Set.Iic_subset_Iic.mpr h

/-- `unitIntervalIncl` is full, realizing `UnitSegmentSubcat` as a full subcategory. -/
instance instFullUnitIntervalIncl : unitIntervalIncl.Full where
  map_surjective h := ⟨homOfLE h.le, rfl⟩

/-- `unitIntervalIncl` is injective on objects. -/
theorem unitIntervalIncl_obj_injective : Function.Injective unitIntervalIncl.obj :=
  Subtype.val_injective

/-- Strict retraction identity `unitIntervalFree ⋙ unitIntervalGrain = 𝟭 (Set.Icc (0 : ℝ) 1)`. -/
theorem unitIntervalFree_comp_grain :
    unitIntervalFree ⋙ unitIntervalGrain = 𝟭 (Set.Icc (0 : ℝ) 1) :=
  CategoryTheory.Functor.ext (fun _ ↦ csSup_Iic) (fun _ _ _ ↦ Subsingleton.elim _ _)

/-- Strict section identity `unitIntervalGrain ⋙ unitIntervalFree = 𝟭 UnitSegmentSubcat`. -/
theorem unitIntervalGrain_comp_free :
    unitIntervalGrain ⋙ unitIntervalFree = 𝟭 UnitSegmentSubcat := by
  refine CategoryTheory.Functor.ext (fun S ↦ Subtype.ext ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  rcases S with ⟨_, ⟨e, rfl⟩⟩
  change Set.Iic (sSup (Set.Iic e)) = Set.Iic e
  rw [csSup_Iic]

/-- The composite `unitIntervalFree ⋙ unitIntervalIncl` is full. -/
instance instFullUnitIntervalFreeCompIncl : (unitIntervalFree ⋙ unitIntervalIncl).Full :=
  full_comp_of_retraction_iso unitIntervalIncl (eqToIso unitIntervalFree_comp_grain)

/-- Pointwise left Kan extension `D` of `unitIntervalGrain` along `unitIntervalIncl`. -/
noncomputable abbrev unitIntervalDiam : Set (Set.Icc (0 : ℝ) 1) ⥤ Set.Icc (0 : ℝ) 1 :=
  Functor.pointwiseLeftKanExtension unitIntervalIncl unitIntervalGrain

/-- Pointwise right Kan extension `L` of `𝟭 (Set.Icc (0 : ℝ) 1)` along
`unitIntervalFree ⋙ unitIntervalIncl`. -/
noncomputable abbrev unitIntervalLeb : Set (Set.Icc (0 : ℝ) 1) ⥤ Set.Icc (0 : ℝ) 1 :=
  Functor.pointwiseRightKanExtension (unitIntervalFree ⋙ unitIntervalIncl)
    (𝟭 (Set.Icc (0 : ℝ) 1))

/-- By `isLeftKanExtension_of_retraction`, `unitIntervalDiam` is also a pointwise left Kan
extension of `𝟭 (Set.Icc (0 : ℝ) 1)` along `unitIntervalFree ⋙ unitIntervalIncl`. -/
noncomputable def unitIntervalDiamIsPointwiseLeftKan :
    (Functor.LeftExtension.mk unitIntervalDiam
      (retractionLeftKanUnit unitIntervalIncl (eqToIso unitIntervalFree_comp_grain)
        (Functor.pointwiseLeftKanExtensionUnit unitIntervalIncl
          unitIntervalGrain))).IsPointwiseLeftKanExtension := by
  have := isLeftKanExtension_of_retraction unitIntervalIncl unitIntervalFree_comp_grain
    (eqToHom unitIntervalGrain_comp_free) unitIntervalDiam
    (Functor.pointwiseLeftKanExtensionUnit unitIntervalIncl unitIntervalGrain)
  exact Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension unitIntervalDiam _

/-- Natural transformation `unitIntervalDiam ⟶ unitIntervalLeb` holds globally. -/
theorem nonempty_natTrans_unitIntervalDiam_to_leb :
    Nonempty (unitIntervalDiam ⟶ unitIntervalLeb) :=
  nonempty_natTrans_retraction_pointwiseLeftKan_to_pointwiseRightKan unitIntervalIncl
    unitIntervalFree unitIntervalDiamIsPointwiseLeftKan
    (Functor.pointwiseRightKanExtensionIsPointwiseRightKanExtension
      (unitIntervalFree ⋙ unitIntervalIncl) (𝟭 (Set.Icc (0 : ℝ) 1)))

private lemma unitIntervalDiam_obj_eq (S : Set (Set.Icc (0 : ℝ) 1)) :
    unitIntervalDiam.obj S = sSup { e : Set.Icc (0 : ℝ) 1 | Set.Iic e ⊆ S } := by
  have hLUB := Preorder.isLUB_of_isColimit _ (unitIntervalDiamIsPointwiseLeftKan S)
  simp only [Functor.LeftExtension.coconeAt_pt, Functor.LeftExtension.mk_right] at hLUB
  have hset : Set.range (CostructuredArrow.proj (unitIntervalFree ⋙ unitIntervalIncl) S ⋙
      𝟭 (Set.Icc (0 : ℝ) 1)).obj = { e : Set.Icc (0 : ℝ) 1 | Set.Iic e ⊆ S } := by
    ext e; refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun he ↦ ⟨CostructuredArrow.mk (S := unitIntervalFree ⋙
      unitIntervalIncl) (T := S) (homOfLE he), rfl⟩⟩
    rcases hg with rfl; exact g.hom.le
  exact hLUB.unique (hset ▸ isLUB_sSup _)

private lemma unitIntervalLeb_obj_eq (S : Set (Set.Icc (0 : ℝ) 1)) :
    unitIntervalLeb.obj S = sInf { e : Set.Icc (0 : ℝ) 1 | S ⊆ Set.Iic e } := by
  have hGLB := Preorder.isGLB_of_isLimit _
    (Functor.pointwiseRightKanExtensionIsPointwiseRightKanExtension
      (unitIntervalFree ⋙ unitIntervalIncl) (𝟭 (Set.Icc (0 : ℝ) 1)) S)
  simp only [Functor.RightExtension.coneAt_pt, Functor.RightExtension.mk_left] at hGLB
  have hset : Set.range (StructuredArrow.proj S (unitIntervalFree ⋙ unitIntervalIncl) ⋙
      𝟭 (Set.Icc (0 : ℝ) 1)).obj = { e : Set.Icc (0 : ℝ) 1 | S ⊆ Set.Iic e } := by
    ext e; refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun he ↦ ⟨StructuredArrow.mk (T := unitIntervalFree ⋙
      unitIntervalIncl) (Y := e) (homOfLE he), rfl⟩⟩
    rcases hg with rfl; exact g.hom.le
  exact hGLB.unique (hset ▸ isGLB_sInf _)

/-- Unattained-equality witness on `Set.Icc (0 : ℝ) 1`: for `y = [0, 1/2]` and `x = [0, 1/2)`,
`L(y) = D(x) = 1/2` while `¬ y ≤ x`. -/
theorem exists_unitIntervalLeb_eq_diam_not_le :
    ∃ y x : Set (Set.Icc (0 : ℝ) 1),
      unitIntervalLeb.obj y = unitIntervalDiam.obj x ∧
        (unitIntervalLeb.obj y : ℝ) = 1 / 2 ∧ ¬ y ≤ x := by
  let half : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  have hLy : unitIntervalLeb.obj (Set.Iic half) = half := by
    rw [unitIntervalLeb_obj_eq]
    have hset : { e : Set.Icc (0 : ℝ) 1 | Set.Iic half ⊆ Set.Iic e } = Set.Ici half := by
      ext e
      exact Set.Iic_subset_Iic
    rw [hset, csInf_Ici]
  have hDx : unitIntervalDiam.obj (Set.Iio half) = half := by
    rw [unitIntervalDiam_obj_eq]
    refine le_antisymm (sSup_le fun e he ↦ (he le_rfl).le) ?_
    by_contra hnot
    set s := sSup { e : Set.Icc (0 : ℝ) 1 | Set.Iic e ⊆ Set.Iio half }
    have hs_lt : (s : ℝ) < 1 / 2 := Subtype.coe_lt_coe.mp (lt_of_not_ge hnot)
    let mid : Set.Icc (0 : ℝ) 1 :=
      ⟨((s : ℝ) + 1 / 2) / 2, by linarith [s.2.1], by linarith [s.2.2]⟩
    have hmid_lt : mid < half :=
      Subtype.coe_lt_coe.mp (by change ((s : ℝ) + 1 / 2) / 2 < 1 / 2; linarith)
    have hmid_le : mid ≤ s := le_sSup (fun t ht ↦ lt_of_le_of_lt ht hmid_lt)
    have hmid_val : ((s : ℝ) + 1 / 2) / 2 ≤ (s : ℝ) := Subtype.coe_le_coe.mp hmid_le
    linarith
  exact ⟨Set.Iic half, Set.Iio half, hLy.trans hDx.symm, by rw [hLy],
    fun hsub ↦ lt_irrefl half (hsub le_rfl)⟩

/-- `(unitIntervalLeb, unitIntervalDiam)` is not a qualifying pair on `Set (Set.Icc (0 : ℝ) 1)`. -/
theorem not_isQualifyingPair_unitIntervalLeb_diam :
    ¬ IsQualifyingPair unitIntervalLeb unitIntervalDiam := by
  rw [isQualifyingPair_iff_forall_le]
  push Not
  obtain ⟨y, x, heq, -, hnot⟩ := exists_unitIntervalLeb_eq_diam_not_le
  exact ⟨y, x, heq.le, hnot⟩

/-- Strict separation witness `D(z) < L(z)` on `Set (Set.Icc (0 : ℝ) 1)`: at `z = {1}`,
`unitIntervalDiam.obj z = 0 < 1 = unitIntervalLeb.obj z`. -/
theorem exists_unitIntervalDiam_lt_leb :
    ∃ z : Set (Set.Icc (0 : ℝ) 1), unitIntervalDiam.obj z < unitIntervalLeb.obj z := by
  let z1 : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  refine ⟨{z1}, ?_⟩
  have hDz : unitIntervalDiam.obj {z1} = ⊥ := by
    rw [unitIntervalDiam_obj_eq]
    refine le_bot_iff.mp (sSup_le fun e he ↦ False.elim ?_)
    have h01 : (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1) = z1 :=
      he (Set.mem_Iic.mpr bot_le)
    have : (0 : ℝ) = 1 := congrArg Subtype.val h01
    norm_num at this
  have hLz : z1 ≤ unitIntervalLeb.obj {z1} := by
    rw [unitIntervalLeb_obj_eq]
    exact le_sInf fun e he ↦ Set.mem_Iic.mp (he rfl)
  exact lt_of_le_of_lt hDz.le (lt_of_lt_of_le
    (Subtype.coe_lt_coe.mp (by change (0 : ℝ) < 1; norm_num)) hLz)

/-- No natural transformation `unitIntervalLeb ⟶ unitIntervalDiam` exists on
`Set (Set.Icc (0 : ℝ) 1)`. -/
theorem not_nonempty_natTrans_unitIntervalLeb_to_diam :
    ¬ Nonempty (unitIntervalLeb ⟶ unitIntervalDiam) := by
  rw [nonempty_natTrans_iff_forall_le]
  push Not
  exact exists_unitIntervalDiam_lt_leb

/-- Poset of subsets of `Set.Icc (0 : ℝ) 1` containing `⊥` and closed under nonempty suprema. -/
abbrev SupClosedUnitSet : Type :=
  { S : Set (Set.Icc (0 : ℝ) 1) //
    (⊥ : Set.Icc (0 : ℝ) 1) ∈ S ∧ ∀ A ⊆ S, A.Nonempty → sSup A ∈ S }

/-- Principal-segment embedding `Set.Icc (0 : ℝ) 1 ⥤ SupClosedUnitSet` sending `e` to
`Set.Iic e`. -/
def supClosedUnitFree : Set.Icc (0 : ℝ) 1 ⥤ SupClosedUnitSet :=
  Monotone.functor
    (f := fun e ↦ ⟨Set.Iic e, Set.mem_Iic.mpr bot_le, fun _ hA _ ↦ sSup_le fun _ ha ↦ hA ha⟩)
    fun _ _ h ↦ Subtype.coe_le_coe.mp (Set.Iic_subset_Iic.mpr h)

/-- `supClosedUnitFree` is full. -/
instance instFullSupClosedUnitFree : supClosedUnitFree.Full where
  map_surjective h := by
    have hsub : Set.Iic _ ⊆ Set.Iic _ := Subtype.coe_le_coe.mpr h.le
    exact ⟨homOfLE (Set.Iic_subset_Iic.mp hsub), rfl⟩

/-- Pointwise left Kan extension `D` of `𝟭 (Set.Icc (0 : ℝ) 1)` along `supClosedUnitFree`. -/
noncomputable abbrev supClosedUnitDiam : SupClosedUnitSet ⥤ Set.Icc (0 : ℝ) 1 :=
  Functor.pointwiseLeftKanExtension supClosedUnitFree (𝟭 (Set.Icc (0 : ℝ) 1))

/-- Pointwise right Kan extension `L` of `𝟭 (Set.Icc (0 : ℝ) 1)` along `supClosedUnitFree`. -/
noncomputable abbrev supClosedUnitLeb : SupClosedUnitSet ⥤ Set.Icc (0 : ℝ) 1 :=
  Functor.pointwiseRightKanExtension supClosedUnitFree (𝟭 (Set.Icc (0 : ℝ) 1))

/-- On `SupClosedUnitSet`, `(supClosedUnitLeb, supClosedUnitDiam)` is a genuine ordered qualifying
pair (`supClosedUnitDiam ⟶ supClosedUnitLeb` and
`IsQualifyingPair supClosedUnitLeb supClosedUnitDiam`). -/
theorem isOrderedQualifyingPair_supClosedUnitLeb_diam :
    IsOrderedQualifyingPair supClosedUnitLeb supClosedUnitDiam := by
  have hD := Functor.pointwiseLeftKanExtensionIsPointwiseLeftKanExtension
    supClosedUnitFree (𝟭 (Set.Icc (0 : ℝ) 1))
  have hL := Functor.pointwiseRightKanExtensionIsPointwiseRightKanExtension
    supClosedUnitFree (𝟭 (Set.Icc (0 : ℝ) 1))
  refine ⟨(nonempty_natTrans_iff_forall_le supClosedUnitDiam supClosedUnitLeb).mpr
    (pointwiseLeftKan_le_pointwiseRightKan_of_full supClosedUnitFree
      (Functor.id_comp _) hD hL), ?_⟩
  rw [isQualifyingPair_iff_forall_le]
  intro y x hle
  refine Subtype.coe_le_coe.mp fun t ht ↦ ?_
  have hGLB := Preorder.isGLB_of_isLimit _ (hL y)
  simp only [Functor.RightExtension.coneAt_pt, Functor.RightExtension.mk_left] at hGLB
  have hty : t ≤ supClosedUnitLeb.obj y := by
    refine hGLB.2 fun e he ↦ ?_
    rcases he with ⟨g, rfl⟩
    have hg : y.1 ⊆ Set.Iic g.right := Subtype.coe_le_coe.mpr g.hom.le
    exact Set.mem_Iic.mp (hg ht)
  have htx : t ≤ supClosedUnitDiam.obj x := hty.trans hle
  have hLUB := Preorder.isLUB_of_isColimit _ (hD x)
  simp only [Functor.LeftExtension.coconeAt_pt, Functor.LeftExtension.mk_right] at hLUB
  have hset : Set.range (CostructuredArrow.proj supClosedUnitFree x ⋙
      𝟭 (Set.Icc (0 : ℝ) 1)).obj = { e : Set.Icc (0 : ℝ) 1 | Set.Iic e ⊆ x.1 } := by
    ext e
    constructor
    · rintro ⟨g, rfl⟩
      exact Subtype.coe_le_coe.mpr g.hom.le
    · intro he
      exact ⟨CostructuredArrow.mk (S := supClosedUnitFree) (T := x)
        (homOfLE (Subtype.coe_le_coe.mp he)), rfl⟩
  have hd : supClosedUnitDiam.obj x = sSup { e : Set.Icc (0 : ℝ) 1 | Set.Iic e ⊆ x.1 } :=
    hLUB.unique (hset ▸ isLUB_sSup _)
  rw [hd] at htx
  let A : Set (Set.Icc (0 : ℝ) 1) := { e : Set.Icc (0 : ℝ) 1 | Set.Iic e ⊆ x.1 }
  have hbot : (⊥ : Set.Icc (0 : ℝ) 1) ∈ A :=
    fun u hu ↦ le_bot_iff.mp (Set.mem_Iic.mp hu) ▸ x.2.1
  have hd_mem : sSup A ∈ x.1 := x.2.2 A (fun e he ↦ he le_rfl) ⟨⊥, hbot⟩
  rcases htx.lt_or_eq with hlt | rfl
  · obtain ⟨e, heA, hte⟩ := lt_sSup_iff.mp hlt
    exact heA hte.le
  · exact hd_mem

/-- Even on `SupClosedUnitSet` where `(supClosedUnitLeb, supClosedUnitDiam)` is an ordered
qualifying pair, `D({0, 1}) = 0 < 1 = L({0, 1})`, refuting `IsPaperQualifyingPair`. -/
theorem not_isPaperQualifyingPair_supClosedUnitLeb_diam :
    ¬ IsPaperQualifyingPair supClosedUnitLeb supClosedUnitDiam := by
  rw [isPaperQualifyingPair_iff, nonempty_natTrans_iff_forall_le]
  rintro ⟨hLD, -⟩
  let z0 : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let z1 : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  have hz0_bot : z0 = ⊥ := rfl
  have hz1_top : z1 = ⊤ := rfl
  let z : SupClosedUnitSet := ⟨{z0, z1}, Or.inl hz0_bot.symm, fun A hA _ ↦ by
    by_cases h1 : z1 ∈ A
    · exact Or.inr (hz1_top ▸ top_le_iff.mp (le_sSup h1))
    · refine Or.inl (hz0_bot ▸ le_bot_iff.mp (sSup_le fun b hb ↦ ?_))
      rcases hA hb with rfl | rfl
      · exact bot_le
      · exact False.elim (h1 hb)⟩
  have hDz : supClosedUnitDiam.obj z ≤ z0 := by
    have hD := Functor.pointwiseLeftKanExtensionIsPointwiseLeftKanExtension
      supClosedUnitFree (𝟭 (Set.Icc (0 : ℝ) 1))
    have hLUB := Preorder.isLUB_of_isColimit _ (hD z)
    simp only [Functor.LeftExtension.coconeAt_pt, Functor.LeftExtension.mk_right] at hLUB
    refine hLUB.2 fun e he ↦ ?_
    rcases he with ⟨g, rfl⟩
    change g.left ≤ z0
    by_contra hgt
    have hlt : z0 < g.left := lt_of_not_ge hgt
    have hpos : (0 : ℝ) < (g.left : ℝ) := Subtype.coe_lt_coe.mpr hlt
    let mid : Set.Icc (0 : ℝ) 1 := ⟨(g.left : ℝ) / 2, by linarith, by linarith [g.left.2.2]⟩
    have hmid_le : mid ≤ g.left :=
      Subtype.coe_le_coe.mp (by change (g.left : ℝ) / 2 ≤ _; linarith)
    have hsub : Set.Iic g.left ⊆ ({z0, z1} : Set (Set.Icc (0 : ℝ) 1)) :=
      Subtype.coe_le_coe.mpr g.hom.le
    rcases hsub (Set.mem_Iic.mpr hmid_le) with h0 | h1
    · have : (g.left : ℝ) / 2 = 0 := congrArg Subtype.val h0
      linarith
    · have : (g.left : ℝ) / 2 = 1 := congrArg Subtype.val h1
      linarith [g.left.2.2]
  have hLz : z1 ≤ supClosedUnitLeb.obj z := by
    have hL := Functor.pointwiseRightKanExtensionIsPointwiseRightKanExtension
      supClosedUnitFree (𝟭 (Set.Icc (0 : ℝ) 1))
    have hGLB := Preorder.isGLB_of_isLimit _ (hL z)
    simp only [Functor.RightExtension.coneAt_pt, Functor.RightExtension.mk_left] at hGLB
    refine hGLB.2 fun e he ↦ ?_
    rcases he with ⟨g, rfl⟩
    have hsub : ({z0, z1} : Set (Set.Icc (0 : ℝ) 1)) ⊆ Set.Iic g.right :=
      Subtype.coe_le_coe.mpr g.hom.le
    exact Set.mem_Iic.mp (hsub (Or.inr rfl))
  have h10 : (1 : ℝ) ≤ 0 := Subtype.coe_le_coe.mpr (hLz.trans ((hLD z).trans hDz))
  linarith

end UnitIntervalCounterexample

section NonThinECounterexample

/-- `Bool` equipped with the conjunction monoid (`1 = true`, `mul = and`). -/
def BoolAnd : Type := Bool

instance instMonoidBoolAnd : Monoid BoolAnd where
  one := (true : Bool)
  mul := Bool.and
  mul_assoc := Bool.and_assoc
  one_mul := Bool.true_and
  mul_one := Bool.and_true

/-- Non-thin single-object monoid category `E₀` for conjunction on `Bool`. -/
abbrev E₀ : Type := SingleObj BoolAnd

/-- Non-thin single-object product category `X₀` for `BoolAnd × BoolAnd`. -/
abbrev X₀ : Type := SingleObj (BoolAnd × BoolAnd)

/-- `E₀` is not thin, having distinct endomorphisms `false ≠ true`. -/
theorem not_isThin_e0 : ¬ Quiver.IsThin E₀ := fun h ↦
  Bool.false_ne_true
    (@Subsingleton.elim (SingleObj.star BoolAnd ⟶ SingleObj.star BoolAnd) (h _ _) false true)

/-- Projection functor `X₀ ⥤ E₀` induced by `Prod.fst`. -/
def G₀ : X₀ ⥤ E₀ where
  obj _ := SingleObj.star BoolAnd
  map f := f.1
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Diagonal section functor `E₀ ⥤ X₀` induced by `x ↦ (x, x)`. -/
def Gr₀ : E₀ ⥤ X₀ where
  obj _ := SingleObj.star (BoolAnd × BoolAnd)
  map x := (x, x)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Strict retraction identity `Gr₀ ⋙ G₀ = 𝟭 E₀`. -/
theorem gr0_comp_g0 : Gr₀ ⋙ G₀ = 𝟭 E₀ := rfl

/-- Natural transformation `G₀ ⋙ Gr₀ ⟶ 𝟭 X₀` with constant component `(true, false)`. -/
def counit₀ : G₀ ⋙ Gr₀ ⟶ 𝟭 X₀ where
  app _ := ((true : Bool), (false : Bool))
  naturality {x y} f := by
    rcases x; rcases y
    exact Prod.ext ((Bool.true_and f.1).trans (Bool.and_true f.1).symm)
      ((Bool.false_and f.1).trans (Bool.and_false f.2).symm)

/-- `G₀` is its own left Kan extension along `ι = 𝟭 X₀` with unit `(Functor.leftUnitor G₀).inv`. -/
theorem g0_isLeftKanExtension : G₀.IsLeftKanExtension (Functor.leftUnitor G₀).inv where
  nonempty_isUniversal := ⟨IsInitial.ofUniqueHom
    (fun s ↦ StructuredArrow.homMk (s.hom ≫ (Functor.leftUnitor s.right).hom) (by ext; simp))
    (fun s m ↦ StructuredArrow.hom_ext _ _ (by
      ext x; simpa using congr_app (StructuredArrow.w m) x))⟩

private def f0Snd : X₀ ⥤ E₀ where
  obj _ := SingleObj.star BoolAnd
  map f := f.2
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Without `[Quiver.IsThin E]` (and triangle identities), no unit `η` makes `G₀` a left Kan
extension of `𝟭 E₀` along `Gr₀ ⋙ 𝟭 X₀`. -/
theorem not_isLeftKanExtension_of_nonthin_e :
    ∀ η : 𝟭 E₀ ⟶ (Gr₀ ⋙ 𝟭 X₀) ⋙ G₀, ¬ G₀.IsLeftKanExtension η := by
  intro η hKan
  let β : 𝟭 E₀ ⟶ (Gr₀ ⋙ 𝟭 X₀) ⋙ f0Snd :=
    { app _ := (true : Bool)
      naturality := fun {x y} f ↦ by
        rcases x; rcases y; exact (Bool.true_and f).trans (Bool.and_true f).symm }
  let γ : G₀ ⟶ f0Snd := G₀.descOfIsLeftKanExtension η f0Snd β
  let η0 : Bool := η.app (SingleObj.star BoolAnd)
  let γ0 : Bool := γ.app (SingleObj.star (BoolAnd × BoolAnd))
  have hfac : Bool.and γ0 η0 = true :=
    G₀.descOfIsLeftKanExtension_fac_app η f0Snd β (SingleObj.star BoolAnd)
  have hγ : γ0 = true := by by_contra h; simp [Bool.eq_false_iff.mpr h] at hfac
  have hnat : Bool.and γ0 true = Bool.and false γ0 :=
    γ.naturality (X := SingleObj.star (BoolAnd × BoolAnd))
      (Y := SingleObj.star (BoolAnd × BoolAnd)) ((true : Bool), (false : Bool))
  rw [hγ, Bool.true_and, Bool.false_and] at hnat
  exact Bool.false_ne_true hnat.symm

end NonThinECounterexample

section NonFullCounterexample

/-- `Bool` equipped with the indiscrete preorder (`∀ a b, a ≤ b`). -/
def BoolIndiscrete : Type := Bool

instance instPreorderBoolIndiscrete : Preorder BoolIndiscrete where
  le _ _ := True
  le_refl _ := trivial
  le_trans _ _ _ _ _ := trivial

/-- Identity-on-objects inclusion functor from the linear order `Bool` into `BoolIndiscrete`. -/
def boolIndiscreteIncl : Bool ⥤ BoolIndiscrete :=
  Monotone.functor (f := fun b : Bool ↦ (b : BoolIndiscrete)) fun _ _ _ ↦ trivial

/-- `boolIndiscreteIncl` is faithful. -/
instance instFaithfulBoolIndiscreteIncl : boolIndiscreteIncl.Faithful where
  map_injective _ := Subsingleton.elim _ _

/-- `boolIndiscreteIncl` is injective on objects. -/
theorem boolIndiscreteIncl_obj_injective : Function.Injective boolIndiscreteIncl.obj :=
  fun _ _ h ↦ h

/-- `boolIndiscreteIncl` is not full: `true ⟶ false` exists in `BoolIndiscrete` but not `Bool`. -/
theorem not_full_boolIndiscreteIncl : ¬ boolIndiscreteIncl.Full := fun h ↦ by
  obtain ⟨f, -⟩ := h.map_surjective (X := true) (Y := false) (homOfLE trivial)
  exact absurd f.le (by decide)

/-- Pointwise left Kan extension `D` of `𝟭 Bool` along `𝟭 Bool ⋙ boolIndiscreteIncl`. -/
noncomputable def boolIndiscreteLeftKan : BoolIndiscrete ⥤ Bool :=
  Functor.pointwiseLeftKanExtension (𝟭 Bool ⋙ boolIndiscreteIncl) (𝟭 Bool)

/-- Pointwise right Kan extension `L` of `𝟭 Bool` along `𝟭 Bool ⋙ boolIndiscreteIncl`. -/
noncomputable def boolIndiscreteRightKan : BoolIndiscrete ⥤ Bool :=
  Functor.pointwiseRightKanExtension (𝟭 Bool ⋙ boolIndiscreteIncl) (𝟭 Bool)

/-- `boolIndiscreteLeftKan` evaluates to `true` everywhere on `BoolIndiscrete`. -/
theorem boolIndiscreteLeftKan_obj_eq_true (x : BoolIndiscrete) :
    boolIndiscreteLeftKan.obj x = true := by
  have hLUB := Preorder.isLUB_of_isColimit _
    (Functor.pointwiseLeftKanExtensionIsPointwiseLeftKanExtension
      (𝟭 Bool ⋙ boolIndiscreteIncl) (𝟭 Bool) x)
  have hle : true ≤ boolIndiscreteLeftKan.obj x :=
    hLUB.1 ⟨CostructuredArrow.mk (S := 𝟭 Bool ⋙ boolIndiscreteIncl) (Y := true) (T := x)
      (homOfLE trivial), rfl⟩
  cases h : boolIndiscreteLeftKan.obj x <;> first | exact absurd (h ▸ hle) (by decide) | rfl

/-- `boolIndiscreteRightKan` evaluates to `false` everywhere on `BoolIndiscrete`. -/
theorem boolIndiscreteRightKan_obj_eq_false (x : BoolIndiscrete) :
    boolIndiscreteRightKan.obj x = false := by
  have hGLB := Preorder.isGLB_of_isLimit _
    (Functor.pointwiseRightKanExtensionIsPointwiseRightKanExtension
      (𝟭 Bool ⋙ boolIndiscreteIncl) (𝟭 Bool) x)
  have hle : boolIndiscreteRightKan.obj x ≤ false :=
    hGLB.1 ⟨StructuredArrow.mk (T := 𝟭 Bool ⋙ boolIndiscreteIncl) (Y := false)
      (homOfLE (trivial : x ≤ _)), rfl⟩
  cases h : boolIndiscreteRightKan.obj x <;> first | rfl | exact absurd (h ▸ hle) (by decide)

/-- Without fullness of `Gr ⋙ ι` (Theorem 2(ii)), `D = true` and `L = false` everywhere, so no
natural transformation `D ⟶ L` exists. -/
theorem not_nonempty_natTrans_boolIndiscreteLeftKan_to_rightKan :
    ¬ Nonempty (boolIndiscreteLeftKan ⟶ boolIndiscreteRightKan) := by
  rintro ⟨η⟩
  have hle := (η.app (false : BoolIndiscrete)).le
  have h1 := boolIndiscreteLeftKan_obj_eq_true (false : BoolIndiscrete)
  have h2 := boolIndiscreteRightKan_obj_eq_false (false : BoolIndiscrete)
  rw [h1, h2] at hle
  exact absurd hle (by decide)

end NonFullCounterexample

section NonThinXCounterexample

/-- Two-object non-thin category `NonThinPairCat` with objects `zero` and `one`. -/
inductive NonThinPairCat : Type | zero | one deriving DecidableEq

/-- Morphism family on `NonThinPairCat`: `End(zero) = {id0}`, `Hom(zero, one) = {u}`,
`Hom(one, zero) = {w false, w true}`, `End(one) = {id1, e false, e true}`. -/
inductive NonThinPairHom : NonThinPairCat → NonThinPairCat → Type
  | id0 : NonThinPairHom .zero .zero
  | u : NonThinPairHom .zero .one
  | w (i : Bool) : NonThinPairHom .one .zero
  | id1 : NonThinPairHom .one .one
  | e (i : Bool) : NonThinPairHom .one .one
  deriving DecidableEq

/-- Composition operation for `NonThinPairCat`. -/
def nonThinPairComp :
    {a b c : NonThinPairCat} → NonThinPairHom a b → NonThinPairHom b c → NonThinPairHom a c
  | _, _, _, .id0, g => g
  | _, _, _, f, .id0 => f
  | _, _, _, .id1, g => g
  | _, _, _, f, .id1 => f
  | _, _, _, .u, .w _ => .id0
  | _, _, _, .u, .e _ => .u
  | _, _, _, .w i, .u => .e i
  | _, _, _, .e i, .w _ => .w i
  | _, _, _, .e i, .e _ => .e i

instance instSmallCategoryNonThinPairCat : SmallCategory NonThinPairCat where
  Hom := NonThinPairHom
  id | .zero => .id0 | .one => .id1
  comp := nonThinPairComp
  id_comp f := by cases f <;> rfl
  comp_id f := by cases f <;> rfl
  assoc f g h := by cases f <;> cases g <;> cases h <;> rfl

/-- `NonThinPairCat` is not thin, since `w false ≠ w true`. -/
theorem nonThinPair_not_isThin : ¬ Quiver.IsThin NonThinPairCat := fun h ↦ by
  have heq : NonThinPairHom.w false = NonThinPairHom.w true :=
    @Subsingleton.elim (NonThinPairCat.one ⟶ NonThinPairCat.zero) (h _ _) _ _
  cases heq

scoped instance instHasLimitsDiscreteUnit : HasLimits (Discrete Unit) where
  has_limits_of_shape _ := ⟨fun _ ↦ HasLimit.mk
    { cone := { pt := ⟨()⟩, π := { app := fun _ ↦ eqToHom (Subsingleton.elim _ _) } }
      isLimit := { lift := fun _ ↦ eqToHom (Subsingleton.elim _ _) } }⟩

scoped instance instHasColimitsDiscreteUnit : HasColimits (Discrete Unit) where
  has_colimits_of_shape _ := ⟨fun _ ↦ HasColimit.mk
    { cocone := { pt := ⟨()⟩, ι := { app := fun _ ↦ eqToHom (Subsingleton.elim _ _) } }
      isColimit := { desc := fun _ ↦ eqToHom (Subsingleton.elim _ _) } }⟩

/-- Constant functor `NonThinPairCat ⥤ Discrete Unit`. -/
def nonThinPairG : NonThinPairCat ⥤ Discrete Unit := (Functor.const NonThinPairCat).obj ⟨()⟩

/-- Constant section functor `Discrete Unit ⥤ NonThinPairCat` picking object `zero`. -/
def nonThinPairGr : Discrete Unit ⥤ NonThinPairCat := (Functor.const (Discrete Unit)).obj .zero

/-- Retraction identity `nonThinPairGr ⋙ nonThinPairG = 𝟭 (Discrete Unit)`. -/
theorem nonThinPairGr_comp_g : nonThinPairGr ⋙ nonThinPairG = 𝟭 (Discrete Unit) :=
  CategoryTheory.Functor.ext (fun _ ↦ Subsingleton.elim _ _) (fun _ _ _ ↦ Subsingleton.elim _ _)

/-- Natural transformation `nonThinPairG ⋙ nonThinPairGr ⟶ 𝟭 NonThinPairCat` (`0 ↦ id0`,
`1 ↦ u`). -/
def nonThinPairCounit : nonThinPairG ⋙ nonThinPairGr ⟶ 𝟭 NonThinPairCat where
  app | .zero => .id0 | .one => .u
  naturality {x y} f := by cases f <;> rfl

/-- `nonThinPairGr ⋙ 𝟭 NonThinPairCat` is full since `End(zero) = {id0}`. -/
instance instFullNonThinPairGrCompId : (nonThinPairGr ⋙ 𝟭 NonThinPairCat).Full where
  map_surjective {x y} f := by
    cases f
    refine ⟨eqToHom (Subsingleton.elim x y), ?_⟩
    have hxy : x = y := Subsingleton.elim x y
    subst hxy; rfl

/-- Pointwise left Kan extension `D` along `nonThinPairGr ⋙ 𝟭 NonThinPairCat`. -/
noncomputable def nonThinPairLeftKan : NonThinPairCat ⥤ Discrete Unit :=
  Functor.pointwiseLeftKanExtension (nonThinPairGr ⋙ 𝟭 NonThinPairCat) (𝟭 (Discrete Unit))

/-- Pointwise right Kan extension `L` along `nonThinPairGr ⋙ 𝟭 NonThinPairCat`. -/
noncomputable def nonThinPairRightKan : NonThinPairCat ⥤ Discrete Unit :=
  Functor.pointwiseRightKanExtension (nonThinPairGr ⋙ 𝟭 NonThinPairCat) (𝟭 (Discrete Unit))

/-- Natural transformation `D ⟶ L` exists since `Discrete Unit` is thin with a single object. -/
theorem nonempty_natTrans_nonThinPairLeftKan_to_rightKan :
    Nonempty (nonThinPairLeftKan ⟶ nonThinPairRightKan) :=
  ⟨{ app := fun _ ↦ eqToHom (Subsingleton.elim _ _)
     naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }⟩

/-- Both Kan bounds are pointwise attained on `NonThinPairCat`. -/
theorem nonThinPair_kan_bounds_attained :
    (∀ y : NonThinPairCat,
      Nonempty (y ⟶ (nonThinPairGr ⋙ 𝟭 NonThinPairCat).obj (nonThinPairRightKan.obj y))) ∧
    (∀ x : NonThinPairCat,
      Nonempty ((nonThinPairGr ⋙ 𝟭 NonThinPairCat).obj (nonThinPairLeftKan.obj x) ⟶ x)) :=
  ⟨fun | .zero => ⟨.id0⟩ | .one => ⟨.w false⟩, fun | .zero => ⟨.id0⟩ | .one => ⟨.u⟩⟩

/-- Without `[Preorder X]` (Theorem 2(iii)), `(nonThinPairRightKan, nonThinPairLeftKan)` is not a
qualifying pair: any `q : CommaQualifier L D` maps `𝟙 ⟨()⟩ : L.obj one ⟶ D.obj zero` to `w i`,
contradicting naturality against `e (!i)`. -/
theorem not_isQualifyingPair_nonThinPair :
    ¬ IsQualifyingPair nonThinPairRightKan nonThinPairLeftKan := by
  rintro ⟨q⟩
  let φ : nonThinPairRightKan.obj .one ⟶ nonThinPairLeftKan.obj .zero :=
    eqToHom (Subsingleton.elim _ _)
  have hnat (f : NonThinPairCat.one ⟶ NonThinPairCat.one) :
      f ≫ q.qualify φ = q.qualify φ ≫ 𝟙 NonThinPairCat.zero :=
    q.naturality f (𝟙 NonThinPairCat.zero) φ φ (Subsingleton.elim _ _)
  cases hq : q.qualify φ with
  | w i =>
    have h := hnat (.e (!i))
    rw [hq] at h
    cases i <;> cases h

end NonThinXCounterexample

end Papers.arxiv_2301_09205
