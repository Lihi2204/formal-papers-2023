module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaotong Guo, Baichuan Mo, Qingyi Wang,
   "Amazon Last-Mile Delivery Trajectory Prediction Using Hierarchical TSP with Customized Cost
   Matrix", arXiv:2302.02102, https://arxiv.org/abs/2302.02102. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Delivery Zone IDs, First-Appearance Sequences, and Delivery Instance Carriers

Formalization of Section 3.1 and the core route/delivery instance carriers
of Xiaotong Guo, Baichuan Mo, and Qingyi Wang, *Amazon Last-Mile Delivery Trajectory Prediction
Using Hierarchical TSP with Customized Cost Matrix* (`arXiv:2302.02102`,
`main.tex`).

## Main declarations

* **Zone ID model**:
  - `Papers.arxiv_2302_02102.MajorZone`, `Papers.arxiv_2302_02102.MajorZone.code`,
    `Papers.arxiv_2302_02102.HasMajorDiffOne`, `Papers.arxiv_2302_02102.hasMajorDiffOne_def`,
    `Papers.arxiv_2302_02102.hasMajorDiffOne_iff`,
    `Papers.arxiv_2302_02102.HasMajorDiffOne.symm`,
    `Papers.arxiv_2302_02102.HasMajorDiffOne.irrefl`.
  - `Papers.arxiv_2302_02102.InnerZone`, `Papers.arxiv_2302_02102.InnerZone.code`,
    `Papers.arxiv_2302_02102.innerZoneDist`, `Papers.arxiv_2302_02102.innerZoneDist_def`,
    `Papers.arxiv_2302_02102.innerZoneDist_self`,
    `Papers.arxiv_2302_02102.eq_of_innerZoneDist_eq_zero`,
    `Papers.arxiv_2302_02102.innerZoneDist_comm`,
    `Papers.arxiv_2302_02102.innerZoneDist_triangle`,
    `Papers.arxiv_2302_02102.HasInnerDiffOne`, `Papers.arxiv_2302_02102.hasInnerDiffOne_def`,
    `Papers.arxiv_2302_02102.hasInnerDiffOne_iff`,
    `Papers.arxiv_2302_02102.hasInnerDiffOne_iff_cases`,
    `Papers.arxiv_2302_02102.HasInnerDiffOne.symm`,
    `Papers.arxiv_2302_02102.HasInnerDiffOne.irrefl`.
  - `Papers.arxiv_2302_02102.ZoneId`, `Papers.arxiv_2302_02102.ZoneId.code`,
    `Papers.arxiv_2302_02102.IsSameMajorZone`, `Papers.arxiv_2302_02102.IsInnerAdjacent`,
    `Papers.arxiv_2302_02102.IsMajorAdjacent`, `Papers.arxiv_2302_02102.SatisfiesAdjacentRule`
    (with `_def`, `_iff`,
    symmetry, and irreflexivity lemmas).
  - Source examples: `Papers.arxiv_2302_02102.innerZone1A`,
    `Papers.arxiv_2302_02102.innerZone1B`,
    `Papers.arxiv_2302_02102.innerZone2A`, `Papers.arxiv_2302_02102.innerZone2B`,
    `Papers.arxiv_2302_02102.zoneA2Dot2A`, `Papers.arxiv_2302_02102.zoneA2Dot1A`,
    `Papers.arxiv_2302_02102.zoneA1Dot1A`, `Papers.arxiv_2302_02102.zoneP13Dot1A`,
    `Papers.arxiv_2302_02102.hasInnerDiffOne_1A_1B`,
    `Papers.arxiv_2302_02102.hasInnerDiffOne_1A_2A`,
    `Papers.arxiv_2302_02102.not_hasInnerDiffOne_1A_2B`,
    `Papers.arxiv_2302_02102.isInnerAdjacent_A2_2A_A2_1A`,
    `Papers.arxiv_2302_02102.isMajorAdjacent_A2_1A_A1_1A`,
    `Papers.arxiv_2302_02102.not_satisfiesAdjacentRule_A1_1A_P13_1A`.
* **First-appearance zone sequence and missing zone ID completion**:
  - `Papers.arxiv_2302_02102.firstAppearanceZones`,
    `Papers.arxiv_2302_02102.firstAppearanceZones_nodup`,
    `Papers.arxiv_2302_02102.mem_firstAppearanceZones_iff`,
    `Papers.arxiv_2302_02102.firstAppearanceZones_eq_self_of_nodup`,
    `Papers.arxiv_2302_02102.firstAppearanceZones_idempotent`,
    `Papers.arxiv_2302_02102.idxOf_lt_idxOf_of_firstAppearance`,
    `Papers.arxiv_2302_02102.firstAppearanceZones_fig1_witness`,
    `Papers.arxiv_2302_02102.firstAppearanceZones_ne_dedup_witness`.
  - `Papers.arxiv_2302_02102.nearestLabeledStop`,
    `Papers.arxiv_2302_02102.nearestLabeledStop_mem`,
    `Papers.arxiv_2302_02102.nearestLabeledStop_min`,
    `Papers.arxiv_2302_02102.fillMissingZoneId`,
    `Papers.arxiv_2302_02102.fillMissingZoneId_of_some`,
    `Papers.arxiv_2302_02102.fillMissingZoneId_mem_labeledRange`,
    `Papers.arxiv_2302_02102.fillMissingZoneId_min_travelTime`.
* **Delivery instance carrier**:
  - `Papers.arxiv_2302_02102.DeliveryInstance`,
    `Papers.arxiv_2302_02102.DeliveryInstance.zoneStopSet`,
    `Papers.arxiv_2302_02102.DeliveryInstance.zoneCentroid`,
    `Papers.arxiv_2302_02102.DeliveryInstance.IsNonemptyZones`,
    `Papers.arxiv_2302_02102.DeliveryInstance.mem_zoneStopSet_iff`,
    `Papers.arxiv_2302_02102.DeliveryInstance.zero_notMem_zoneStopSet`,
    `Papers.arxiv_2302_02102.DeliveryInstance.pairwise_disjoint_zoneStopSet`,
    `Papers.arxiv_2302_02102.DeliveryInstance.biUnion_zoneStopSet_eq_erase_zero`, and the concrete
    3-zone, 6-stop witness `Papers.arxiv_2302_02102.sampleDeliveryInstance` with
    `Papers.arxiv_2302_02102.isNonemptyZones_sampleDeliveryInstance`.

## Source correspondence

* `main.tex` (Section 3.1, lines 105–137):
  - First-appearance zone ordering and nearest-stop missing-ID imputation (line 109):
    `Papers.arxiv_2302_02102.firstAppearanceZones`,
    `Papers.arxiv_2302_02102.nearestLabeledStop`,
    `Papers.arxiv_2302_02102.fillMissingZoneId`.
  - Major zone, inner zone, Equation (1), and adjacent-zone properties (lines 111–120, 130):
    `Papers.arxiv_2302_02102.MajorZone`, `Papers.arxiv_2302_02102.HasMajorDiffOne`,
    `Papers.arxiv_2302_02102.InnerZone`, `Papers.arxiv_2302_02102.innerZoneDist`,
    `Papers.arxiv_2302_02102.HasInnerDiffOne`, `Papers.arxiv_2302_02102.ZoneId`,
    `Papers.arxiv_2302_02102.IsSameMajorZone`, `Papers.arxiv_2302_02102.IsInnerAdjacent`,
    `Papers.arxiv_2302_02102.IsMajorAdjacent`, `Papers.arxiv_2302_02102.SatisfiesAdjacentRule`.
  - Figure 1 (lines 123–128) and Section 3.2/3.3 instance data
    (lines 132, 149–152, 256): `Papers.arxiv_2302_02102.DeliveryInstance`.

## Formalization Notes

Section 3.1 leaves tie-breaking among equidistant labeled stops unspecified when filling missing
zone IDs; `Papers.arxiv_2302_02102.nearestLabeledStop` chooses an arbitrary travel-time minimizer
over the nonempty finite reference set.
-/

public section

namespace Papers.arxiv_2302_02102

/-! ### Zone ID Model -/

/-- A delivery major zone identifier consisting of an area prefix and an integer index, written
`"{area}-{index}"` before the dot in a zone ID. -/
@[ext]
structure MajorZone where
  /-- Area letter or prefix before the hyphen (e.g. `"A"` or `"P"`). -/
  area : String
  /-- Integer major-zone index after the hyphen (e.g. `2` in `"A-2"`). -/
  index : ℤ
  deriving Repr

instance instDecidableEqMajorZone : DecidableEq MajorZone := fun a b ↦
  if h1 : a.area = b.area then
    if h2 : a.index = b.index then isTrue (MajorZone.ext h1 h2)
    else isFalse fun h ↦ h2 (congrArg MajorZone.index h)
  else isFalse fun h ↦ h1 (congrArg MajorZone.area h)

namespace MajorZone

/-- Canonical string code `"{area}-{index}"` of a `MajorZone`. -/
@[expose]
def code (m : MajorZone) : String :=
  s!"{m.area}-{m.index}"

/-- Definitional equality for `MajorZone.code`. -/
lemma code_def (m : MajorZone) : m.code = s!"{m.area}-{m.index}" :=
  rfl

@[simp]
lemma code_mk (area : String) (index : ℤ) :
    (MajorZone.mk area index).code = s!"{area}-{index}" :=
  rfl

end MajorZone

/-- Two major zones have a "difference of one" when they lie in the same area and their integer
indices differ by `1`. -/
@[expose]
def HasMajorDiffOne (m₁ m₂ : MajorZone) : Prop :=
  m₁.area = m₂.area ∧ Int.natAbs (m₁.index - m₂.index) = 1

/-- Definitional equality for `HasMajorDiffOne`. -/
lemma hasMajorDiffOne_def (m₁ m₂ : MajorZone) :
    HasMajorDiffOne m₁ m₂ = (m₁.area = m₂.area ∧ Int.natAbs (m₁.index - m₂.index) = 1) :=
  rfl

/-- Characterization of `HasMajorDiffOne`. -/
@[simp, grind =]
lemma hasMajorDiffOne_iff (m₁ m₂ : MajorZone) :
    HasMajorDiffOne m₁ m₂ ↔ m₁.area = m₂.area ∧ Int.natAbs (m₁.index - m₂.index) = 1 :=
  Iff.rfl

instance instDecidableHasMajorDiffOne (m₁ m₂ : MajorZone) :
    Decidable (HasMajorDiffOne m₁ m₂) :=
  decidable_of_iff' _ (hasMajorDiffOne_iff m₁ m₂)

/-- `HasMajorDiffOne` is symmetric. -/
lemma HasMajorDiffOne.symm {m₁ m₂ : MajorZone} (h : HasMajorDiffOne m₁ m₂) :
    HasMajorDiffOne m₂ m₁ := by
  rw [hasMajorDiffOne_iff] at h ⊢
  refine ⟨h.1.symm, ?_⟩
  have hneg : m₂.index - m₁.index = -(m₁.index - m₂.index) := by omega
  rw [hneg, Int.natAbs_neg]
  exact h.2

/-- Commutativity of `HasMajorDiffOne`. -/
lemma hasMajorDiffOne_comm (m₁ m₂ : MajorZone) :
    HasMajorDiffOne m₁ m₂ ↔ HasMajorDiffOne m₂ m₁ :=
  ⟨HasMajorDiffOne.symm, HasMajorDiffOne.symm⟩

/-- `HasMajorDiffOne` is irreflexive. -/
lemma HasMajorDiffOne.irrefl (m : MajorZone) : ¬ HasMajorDiffOne m m := by
  rw [hasMajorDiffOne_iff m m]
  simp

/-- Major zones with a difference of one are distinct. -/
lemma HasMajorDiffOne.ne {m₁ m₂ : MajorZone} (h : HasMajorDiffOne m₁ m₂) : m₁ ≠ m₂ := by
  intro heq
  subst heq
  exact HasMajorDiffOne.irrefl m₁ h

/-- An inner zone identifier consisting of a numeric coordinate and a character coordinate, written
`"{num}{letter}"` after the dot in a zone ID. -/
@[ext]
structure InnerZone where
  /-- Numeric component of the inner zone ID (e.g. `2` in `"2A"`). -/
  num : ℤ
  /-- Character component of the inner zone ID (e.g. `'A'` in `"2A"`). -/
  letter : Char
  deriving Repr

instance instDecidableEqInnerZone : DecidableEq InnerZone := fun a b ↦
  if h1 : a.num = b.num then
    if h2 : a.letter = b.letter then isTrue (InnerZone.ext h1 h2)
    else isFalse fun h ↦ h2 (congrArg InnerZone.letter h)
  else isFalse fun h ↦ h1 (congrArg InnerZone.num h)

namespace InnerZone

/-- Canonical string code `"{num}{letter}"` of an `InnerZone`. -/
@[expose]
def code (z : InnerZone) : String :=
  s!"{z.num}{z.letter}"

/-- Definitional equality for `InnerZone.code`. -/
lemma code_def (z : InnerZone) : z.code = s!"{z.num}{z.letter}" :=
  rfl

@[simp]
lemma code_mk (num : ℤ) (letter : Char) :
    (InnerZone.mk num letter).code = s!"{num}{letter}" :=
  rfl

end InnerZone

/-- Manhattan grid distance between two inner zone IDs using numeric difference and Unicode code
point difference: `|z₁.num - z₂.num| + |ord(z₁.letter) - ord(z₂.letter)|`. -/
@[expose]
def innerZoneDist (z₁ z₂ : InnerZone) : ℕ :=
  Int.natAbs (z₁.num - z₂.num) + Int.natAbs ((z₁.letter.toNat : ℤ) - (z₂.letter.toNat : ℤ))

/-- Definitional equality for `innerZoneDist`. -/
lemma innerZoneDist_def (z₁ z₂ : InnerZone) :
    innerZoneDist z₁ z₂ =
      Int.natAbs (z₁.num - z₂.num) +
        Int.natAbs ((z₁.letter.toNat : ℤ) - (z₂.letter.toNat : ℤ)) :=
  rfl

/-- Distance from an inner zone to itself is zero. -/
@[simp]
lemma innerZoneDist_self (z : InnerZone) : innerZoneDist z z = 0 := by
  rw [innerZoneDist_def z z]
  simp

/-- Zero `innerZoneDist` forces equality of inner zones. -/
lemma eq_of_innerZoneDist_eq_zero {z₁ z₂ : InnerZone} (h : innerZoneDist z₁ z₂ = 0) :
    z₁ = z₂ := by
  rw [innerZoneDist_def] at h
  have hnum : Int.natAbs (z₁.num - z₂.num) = 0 := by omega
  have hchar : Int.natAbs ((z₁.letter.toNat : ℤ) - (z₂.letter.toNat : ℤ)) = 0 := by omega
  have hnumEq : z₁.num = z₂.num := by
    have := Int.natAbs_eq_zero.mp hnum
    omega
  have htoNat : z₁.letter.toNat = z₂.letter.toNat := by
    have := Int.natAbs_eq_zero.mp hchar
    omega
  have hletEq : z₁.letter = z₂.letter := Char.ext (UInt32.toNat_inj.mp htoNat)
  exact InnerZone.ext hnumEq hletEq

/-- Characterization of zero `innerZoneDist`. -/
@[simp]
lemma innerZoneDist_eq_zero_iff (z₁ z₂ : InnerZone) : innerZoneDist z₁ z₂ = 0 ↔ z₁ = z₂ :=
  ⟨eq_of_innerZoneDist_eq_zero, fun h ↦ h ▸ innerZoneDist_self z₁⟩

/-- Symmetry of `innerZoneDist`. -/
lemma innerZoneDist_comm (z₁ z₂ : InnerZone) :
    innerZoneDist z₁ z₂ = innerZoneDist z₂ z₁ := by
  rw [innerZoneDist_def, innerZoneDist_def]
  have h1 : z₁.num - z₂.num = -(z₂.num - z₁.num) := by omega
  have h2 : (z₁.letter.toNat : ℤ) - (z₂.letter.toNat : ℤ) =
      -((z₂.letter.toNat : ℤ) - (z₁.letter.toNat : ℤ)) := by omega
  rw [h1, h2, Int.natAbs_neg, Int.natAbs_neg]

/-- Triangle inequality for `innerZoneDist`. -/
lemma innerZoneDist_triangle (z₁ z₂ z₃ : InnerZone) :
    innerZoneDist z₁ z₃ ≤ innerZoneDist z₁ z₂ + innerZoneDist z₂ z₃ := by
  rw [innerZoneDist_def, innerZoneDist_def, innerZoneDist_def]
  have hnum : z₁.num - z₃.num = (z₁.num - z₂.num) + (z₂.num - z₃.num) := by omega
  have hchar : (z₁.letter.toNat : ℤ) - (z₃.letter.toNat : ℤ) =
      ((z₁.letter.toNat : ℤ) - (z₂.letter.toNat : ℤ)) +
        ((z₂.letter.toNat : ℤ) - (z₃.letter.toNat : ℤ)) := by omega
  have h1 : Int.natAbs (z₁.num - z₃.num) ≤
      Int.natAbs (z₁.num - z₂.num) + Int.natAbs (z₂.num - z₃.num) := by
    rw [hnum]
    exact Int.natAbs_add_le _ _
  have h2 : Int.natAbs ((z₁.letter.toNat : ℤ) - (z₃.letter.toNat : ℤ)) ≤
      Int.natAbs ((z₁.letter.toNat : ℤ) - (z₂.letter.toNat : ℤ)) +
        Int.natAbs ((z₂.letter.toNat : ℤ) - (z₃.letter.toNat : ℤ)) := by
    rw [hchar]
    exact Int.natAbs_add_le _ _
  omega

/-- Two inner zones have a "difference of one" when `innerZoneDist z₁ z₂ = 1`. -/
@[expose]
def HasInnerDiffOne (z₁ z₂ : InnerZone) : Prop :=
  innerZoneDist z₁ z₂ = 1

/-- Definitional equality for `HasInnerDiffOne`. -/
lemma hasInnerDiffOne_def (z₁ z₂ : InnerZone) :
    HasInnerDiffOne z₁ z₂ = (innerZoneDist z₁ z₂ = 1) :=
  rfl

/-- Characterization of `HasInnerDiffOne`. -/
@[simp, grind =]
lemma hasInnerDiffOne_iff (z₁ z₂ : InnerZone) :
    HasInnerDiffOne z₁ z₂ ↔ innerZoneDist z₁ z₂ = 1 :=
  Iff.rfl

instance instDecidableHasInnerDiffOne (z₁ z₂ : InnerZone) :
    Decidable (HasInnerDiffOne z₁ z₂) :=
  decidable_of_iff' _ (hasInnerDiffOne_iff z₁ z₂)

/-- Case-split characterization of `HasInnerDiffOne`: either the numbers differ by `1` with equal
letters, or the numbers agree and the Unicode character codes differ by `1`. -/
lemma hasInnerDiffOne_iff_cases (z₁ z₂ : InnerZone) :
    HasInnerDiffOne z₁ z₂ ↔
      (Int.natAbs (z₁.num - z₂.num) = 1 ∧ z₁.letter = z₂.letter) ∨
        (z₁.num = z₂.num ∧
          Int.natAbs ((z₁.letter.toNat : ℤ) - (z₂.letter.toNat : ℤ)) = 1) := by
  rw [hasInnerDiffOne_iff, innerZoneDist_def]
  constructor
  · intro h
    have hcases : (Int.natAbs (z₁.num - z₂.num) = 1 ∧
        Int.natAbs ((z₁.letter.toNat : ℤ) - (z₂.letter.toNat : ℤ)) = 0) ∨
        (Int.natAbs (z₁.num - z₂.num) = 0 ∧
        Int.natAbs ((z₁.letter.toNat : ℤ) - (z₂.letter.toNat : ℤ)) = 1) := by omega
    rcases hcases with ⟨hn, hc⟩ | ⟨hn, hc⟩
    · left
      have htoNat : z₁.letter.toNat = z₂.letter.toNat := by
        have := Int.natAbs_eq_zero.mp hc
        omega
      exact ⟨hn, Char.ext (UInt32.toNat_inj.mp htoNat)⟩
    · right
      have hnumEq : z₁.num = z₂.num := by
        have := Int.natAbs_eq_zero.mp hn
        omega
      exact ⟨hnumEq, hc⟩
  · rintro (⟨hn, hl⟩ | ⟨hn, hc⟩)
    · rw [hl, hn]
      simp
    · rw [hn, hc]
      simp

/-- Symmetry of `HasInnerDiffOne`. -/
lemma HasInnerDiffOne.symm {z₁ z₂ : InnerZone} (h : HasInnerDiffOne z₁ z₂) :
    HasInnerDiffOne z₂ z₁ := by
  rw [hasInnerDiffOne_iff] at h ⊢
  rw [innerZoneDist_comm]
  exact h

/-- Commutativity of `HasInnerDiffOne`. -/
lemma hasInnerDiffOne_comm (z₁ z₂ : InnerZone) :
    HasInnerDiffOne z₁ z₂ ↔ HasInnerDiffOne z₂ z₁ :=
  ⟨HasInnerDiffOne.symm, HasInnerDiffOne.symm⟩

/-- Irreflexivity of `HasInnerDiffOne`. -/
lemma HasInnerDiffOne.irrefl (z : InnerZone) : ¬ HasInnerDiffOne z z := by
  rw [hasInnerDiffOne_iff z z, innerZoneDist_self z]
  decide

/-- Inner zones with a difference of one are distinct. -/
lemma HasInnerDiffOne.ne {z₁ z₂ : InnerZone} (h : HasInnerDiffOne z₁ z₂) : z₁ ≠ z₂ := by
  intro heq
  subst heq
  exact HasInnerDiffOne.irrefl z₁ h

/-- A full Amazon delivery zone identifier, decomposed into a `MajorZone` before the dot and an
`InnerZone` after the dot (e.g. `"A-2.2A"`). -/
@[ext]
structure ZoneId where
  /-- Major zone component before the dot. -/
  major : MajorZone
  /-- Inner zone component after the dot. -/
  inner : InnerZone
  deriving Repr

instance instDecidableEqZoneId : DecidableEq ZoneId := fun a b ↦
  if h1 : a.major = b.major then
    if h2 : a.inner = b.inner then isTrue (ZoneId.ext h1 h2)
    else isFalse fun h ↦ h2 (congrArg ZoneId.inner h)
  else isFalse fun h ↦ h1 (congrArg ZoneId.major h)

namespace ZoneId

/-- Canonical string representation `"{major.code}.{inner.code}"` of a `ZoneId`. -/
@[expose]
def code (z : ZoneId) : String :=
  s!"{z.major.code}.{z.inner.code}"

/-- Definitional equality for `ZoneId.code`. -/
lemma code_def (z : ZoneId) : z.code = s!"{z.major.code}.{z.inner.code}" :=
  rfl

@[simp]
lemma code_mk (major : MajorZone) (inner : InnerZone) :
    (ZoneId.mk major inner).code = s!"{major.code}.{inner.code}" :=
  rfl

end ZoneId

/-- Property 1 (same major zone): two zone IDs share the same `MajorZone`. -/
@[expose]
def IsSameMajorZone (z₁ z₂ : ZoneId) : Prop :=
  z₁.major = z₂.major

/-- Definitional equality for `IsSameMajorZone`. -/
lemma isSameMajorZone_def (z₁ z₂ : ZoneId) :
    IsSameMajorZone z₁ z₂ = (z₁.major = z₂.major) :=
  rfl

/-- Characterization of `IsSameMajorZone`. -/
@[simp, grind =]
lemma isSameMajorZone_iff (z₁ z₂ : ZoneId) :
    IsSameMajorZone z₁ z₂ ↔ z₁.major = z₂.major :=
  Iff.rfl

instance instDecidableIsSameMajorZone (z₁ z₂ : ZoneId) :
    Decidable (IsSameMajorZone z₁ z₂) :=
  decidable_of_iff' _ (isSameMajorZone_iff z₁ z₂)

/-- Reflexivity of `IsSameMajorZone`. -/
lemma IsSameMajorZone.refl (z : ZoneId) : IsSameMajorZone z z :=
  rfl

/-- Symmetry of `IsSameMajorZone`. -/
lemma IsSameMajorZone.symm {z₁ z₂ : ZoneId} (h : IsSameMajorZone z₁ z₂) :
    IsSameMajorZone z₂ z₁ :=
  Eq.symm h

/-- Transitivity of `IsSameMajorZone`. -/
lemma IsSameMajorZone.trans {z₁ z₂ z₃ : ZoneId} (h₁₂ : IsSameMajorZone z₁ z₂)
    (h₂₃ : IsSameMajorZone z₂ z₃) : IsSameMajorZone z₁ z₃ :=
  Eq.trans h₁₂ h₂₃

/-- Property 2 (inner-zone adjacency): two zone IDs lie in the same major zone and their inner
zones have a difference of one. -/
@[expose]
def IsInnerAdjacent (z₁ z₂ : ZoneId) : Prop :=
  z₁.major = z₂.major ∧ HasInnerDiffOne z₁.inner z₂.inner

/-- Definitional equality for `IsInnerAdjacent`. -/
lemma isInnerAdjacent_def (z₁ z₂ : ZoneId) :
    IsInnerAdjacent z₁ z₂ = (z₁.major = z₂.major ∧ HasInnerDiffOne z₁.inner z₂.inner) :=
  rfl

/-- Characterization of `IsInnerAdjacent`. -/
@[simp, grind =]
lemma isInnerAdjacent_iff (z₁ z₂ : ZoneId) :
    IsInnerAdjacent z₁ z₂ ↔ z₁.major = z₂.major ∧ HasInnerDiffOne z₁.inner z₂.inner :=
  Iff.rfl

instance instDecidableIsInnerAdjacent (z₁ z₂ : ZoneId) :
    Decidable (IsInnerAdjacent z₁ z₂) :=
  decidable_of_iff' _ (isInnerAdjacent_iff z₁ z₂)

/-- Symmetry of `IsInnerAdjacent`. -/
lemma IsInnerAdjacent.symm {z₁ z₂ : ZoneId} (h : IsInnerAdjacent z₁ z₂) :
    IsInnerAdjacent z₂ z₁ :=
  ⟨h.1.symm, h.2.symm⟩

/-- Irreflexivity of `IsInnerAdjacent`. -/
lemma IsInnerAdjacent.irrefl (z : ZoneId) : ¬ IsInnerAdjacent z z := fun h ↦
  HasInnerDiffOne.irrefl z.inner h.2

/-- Inner-adjacent zone IDs are distinct. -/
lemma IsInnerAdjacent.ne {z₁ z₂ : ZoneId} (h : IsInnerAdjacent z₁ z₂) : z₁ ≠ z₂ := by
  intro heq
  subst heq
  exact IsInnerAdjacent.irrefl z₁ h

/-- Inner-adjacent zone IDs share the same major zone. -/
lemma IsInnerAdjacent.isSameMajorZone {z₁ z₂ : ZoneId} (h : IsInnerAdjacent z₁ z₂) :
    IsSameMajorZone z₁ z₂ :=
  h.1

/-- Property 3 (major-zone adjacency): two zone IDs have distinct major zones whose major zone
IDs have a difference of one. -/
@[expose]
def IsMajorAdjacent (z₁ z₂ : ZoneId) : Prop :=
  z₁.major ≠ z₂.major ∧ HasMajorDiffOne z₁.major z₂.major

/-- Definitional equality for `IsMajorAdjacent`. -/
lemma isMajorAdjacent_def (z₁ z₂ : ZoneId) :
    IsMajorAdjacent z₁ z₂ = (z₁.major ≠ z₂.major ∧ HasMajorDiffOne z₁.major z₂.major) :=
  rfl

/-- Characterization of `IsMajorAdjacent`. -/
@[simp, grind =]
lemma isMajorAdjacent_iff (z₁ z₂ : ZoneId) :
    IsMajorAdjacent z₁ z₂ ↔ z₁.major ≠ z₂.major ∧ HasMajorDiffOne z₁.major z₂.major :=
  Iff.rfl

instance instDecidableIsMajorAdjacent (z₁ z₂ : ZoneId) :
    Decidable (IsMajorAdjacent z₁ z₂) :=
  decidable_of_iff' _ (isMajorAdjacent_iff z₁ z₂)

/-- Since `HasMajorDiffOne` already implies distinctness, `IsMajorAdjacent z₁ z₂` is equivalent
to `HasMajorDiffOne z₁.major z₂.major`. -/
lemma isMajorAdjacent_iff_hasMajorDiffOne (z₁ z₂ : ZoneId) :
    IsMajorAdjacent z₁ z₂ ↔ HasMajorDiffOne z₁.major z₂.major :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne, h⟩⟩

/-- Symmetry of `IsMajorAdjacent`. -/
lemma IsMajorAdjacent.symm {z₁ z₂ : ZoneId} (h : IsMajorAdjacent z₁ z₂) :
    IsMajorAdjacent z₂ z₁ :=
  ⟨h.1.symm, h.2.symm⟩

/-- Irreflexivity of `IsMajorAdjacent`. -/
lemma IsMajorAdjacent.irrefl (z : ZoneId) : ¬ IsMajorAdjacent z z := fun h ↦
  h.1 (rfl : z.major = z.major)

/-- Major-adjacent zone IDs are distinct. -/
lemma IsMajorAdjacent.ne {z₁ z₂ : ZoneId} (h : IsMajorAdjacent z₁ z₂) : z₁ ≠ z₂ := fun heq ↦
  h.1 (congrArg ZoneId.major heq)

/-- Major-adjacent zone IDs do not share the same major zone. -/
lemma IsMajorAdjacent.not_isSameMajorZone {z₁ z₂ : ZoneId} (h : IsMajorAdjacent z₁ z₂) :
    ¬ IsSameMajorZone z₁ z₂ :=
  h.1

/-- Combined zone-transition adjacency rule: two consecutive zone IDs satisfy either inner-zone
adjacency within the same major zone or major-zone adjacency across a major-zone boundary. -/
@[expose]
def SatisfiesAdjacentRule (z₁ z₂ : ZoneId) : Prop :=
  IsInnerAdjacent z₁ z₂ ∨ IsMajorAdjacent z₁ z₂

/-- Definitional equality for `SatisfiesAdjacentRule`. -/
lemma satisfiesAdjacentRule_def (z₁ z₂ : ZoneId) :
    SatisfiesAdjacentRule z₁ z₂ = (IsInnerAdjacent z₁ z₂ ∨ IsMajorAdjacent z₁ z₂) :=
  rfl

/-- Characterization of `SatisfiesAdjacentRule`. -/
@[simp, grind =]
lemma satisfiesAdjacentRule_iff (z₁ z₂ : ZoneId) :
    SatisfiesAdjacentRule z₁ z₂ ↔ IsInnerAdjacent z₁ z₂ ∨ IsMajorAdjacent z₁ z₂ :=
  Iff.rfl

instance instDecidableSatisfiesAdjacentRule (z₁ z₂ : ZoneId) :
    Decidable (SatisfiesAdjacentRule z₁ z₂) :=
  decidable_of_iff' _ (satisfiesAdjacentRule_iff z₁ z₂)

/-- Symmetry of `SatisfiesAdjacentRule`. -/
lemma SatisfiesAdjacentRule.symm {z₁ z₂ : ZoneId} (h : SatisfiesAdjacentRule z₁ z₂) :
    SatisfiesAdjacentRule z₂ z₁ :=
  h.elim (fun hi ↦ Or.inl hi.symm) (fun hm ↦ Or.inr hm.symm)

/-- Irreflexivity of `SatisfiesAdjacentRule`. -/
lemma SatisfiesAdjacentRule.irrefl (z : ZoneId) : ¬ SatisfiesAdjacentRule z z := by
  rintro (hi | hm)
  · exact IsInnerAdjacent.irrefl z hi
  · exact IsMajorAdjacent.irrefl z hm

/-- Adjacent zone IDs under `SatisfiesAdjacentRule` are distinct. -/
lemma SatisfiesAdjacentRule.ne {z₁ z₂ : ZoneId} (h : SatisfiesAdjacentRule z₁ z₂) :
    z₁ ≠ z₂ :=
  h.elim IsInnerAdjacent.ne IsMajorAdjacent.ne

/-! #### Source Examples (`main.tex:113–119`) -/

section Examples

/-- Inner zone `"1A"`. -/
@[expose] def innerZone1A : InnerZone := ⟨1, 'A'⟩

/-- Inner zone `"1B"`. -/
@[expose] def innerZone1B : InnerZone := ⟨1, 'B'⟩

/-- Inner zone `"2A"`. -/
@[expose] def innerZone2A : InnerZone := ⟨2, 'A'⟩

/-- Inner zone `"2B"`. -/
@[expose] def innerZone2B : InnerZone := ⟨2, 'B'⟩

/-- Zone ID `"A-2.2A"`. -/
@[expose] def zoneA2Dot2A : ZoneId := ⟨⟨"A", 2⟩, innerZone2A⟩

/-- Zone ID `"A-2.1A"`. -/
@[expose] def zoneA2Dot1A : ZoneId := ⟨⟨"A", 2⟩, innerZone1A⟩

/-- Zone ID `"A-1.1A"`. -/
@[expose] def zoneA1Dot1A : ZoneId := ⟨⟨"A", 1⟩, innerZone1A⟩

/-- Zone ID `"P-13.1A"`. -/
@[expose] def zoneP13Dot1A : ZoneId := ⟨⟨"P", 13⟩, innerZone1A⟩

/-- `"1A"` and `"1B"` have a difference of one. -/
lemma hasInnerDiffOne_1A_1B : HasInnerDiffOne innerZone1A innerZone1B := by
  decide

/-- `"1A"` and `"2A"` have a difference of one. -/
lemma hasInnerDiffOne_1A_2A : HasInnerDiffOne innerZone1A innerZone2A := by
  decide

/-- `"1A"` and `"2B"` have inner-zone distance `2`. -/
lemma innerZoneDist_1A_2B : innerZoneDist innerZone1A innerZone2B = 2 := by
  decide

/-- `"1A"` and `"2B"` do not have a difference of one (their distance is `2`). -/
lemma not_hasInnerDiffOne_1A_2B : ¬ HasInnerDiffOne innerZone1A innerZone2B := by
  decide

/-- `"A-2.2A"` and `"A-2.1A"` are inner-adjacent within major zone `"A-2"`. -/
lemma isInnerAdjacent_A2_2A_A2_1A : IsInnerAdjacent zoneA2Dot2A zoneA2Dot1A := by
  decide

/-- `"A-2.1A"` and `"A-1.1A"` are major-adjacent across major zones `"A-2"` and `"A-1"`. -/
lemma isMajorAdjacent_A2_1A_A1_1A : IsMajorAdjacent zoneA2Dot1A zoneA1Dot1A := by
  decide

/-- `"A-1.1A"` and `"P-13.1A"` violate both inner and major adjacency rules. -/
lemma not_satisfiesAdjacentRule_A1_1A_P13_1A :
    ¬ SatisfiesAdjacentRule zoneA1Dot1A zoneP13Dot1A := by
  decide

end Examples

/-! ### First-Appearance Zone Sequence and Missing Zone ID Completion -/

section FirstAppearanceZones

/-- Auxiliary seen-list accumulator recursion for `firstAppearanceZones`. -/
@[expose]
def firstAppearanceZonesAux {α : Type*} [DecidableEq α] (seen : List α) :
    List α → List α
  | [] => []
  | a :: rest =>
    if a ∈ seen then firstAppearanceZonesAux seen rest
    else a :: firstAppearanceZonesAux (a :: seen) rest

/-- Deduplicates a list by keeping the **first** occurrence of each distinct element in
left-to-right order (unlike `List.dedup`, which keeps the last occurrence). -/
@[expose]
def firstAppearanceZones {α : Type*} [DecidableEq α] (l : List α) : List α :=
  firstAppearanceZonesAux [] l

private lemma mem_firstAppearanceZonesAux_iff {α : Type*} [DecidableEq α]
    (seen l : List α) (x : α) :
    x ∈ firstAppearanceZonesAux seen l ↔ x ∈ l ∧ x ∉ seen := by
  induction l generalizing seen with
  | nil => simp [firstAppearanceZonesAux]
  | cons a rest ih =>
    by_cases ha : a ∈ seen
    · simp only [firstAppearanceZonesAux, ha, ↓reduceIte, ih seen, List.mem_cons]
      constructor
      · rintro ⟨hx, hns⟩
        exact ⟨Or.inr hx, hns⟩
      · rintro ⟨rfl | hx, hns⟩
        · exact False.elim (hns ha)
        · exact ⟨hx, hns⟩
    · simp only [firstAppearanceZonesAux, ha, ↓reduceIte, List.mem_cons, ih (a :: seen),
        not_or]
      constructor
      · rintro (rfl | ⟨hx, hne, hns⟩)
        · exact ⟨Or.inl rfl, ha⟩
        · exact ⟨Or.inr hx, hns⟩
      · rintro ⟨rfl | hx, hns⟩
        · exact Or.inl rfl
        · by_cases hxa : x = a
          · exact Or.inl hxa
          · exact Or.inr ⟨hx, hxa, hns⟩

private lemma firstAppearanceZonesAux_nodup {α : Type*} [DecidableEq α]
    (seen l : List α) : (firstAppearanceZonesAux seen l).Nodup := by
  induction l generalizing seen with
  | nil => simp [firstAppearanceZonesAux]
  | cons a rest ih =>
    by_cases ha : a ∈ seen
    · simp only [firstAppearanceZonesAux, ha, ↓reduceIte]
      exact ih seen
    · simp only [firstAppearanceZonesAux, ha, ↓reduceIte, List.nodup_cons]
      refine ⟨?_, ih (a :: seen)⟩
      intro hmem
      have h := (mem_firstAppearanceZonesAux_iff (a :: seen) rest a).mp hmem
      simp at h

private lemma firstAppearanceZonesAux_eq_self {α : Type*} [DecidableEq α]
    (seen l : List α) (hnodup : l.Nodup) (hdisj : ∀ x ∈ l, x ∉ seen) :
    firstAppearanceZonesAux seen l = l := by
  induction l generalizing seen with
  | nil => rfl
  | cons a rest ih =>
    rw [List.nodup_cons] at hnodup
    have ha : a ∉ seen := hdisj a (by simp)
    simp only [firstAppearanceZonesAux, ha, ↓reduceIte]
    congr 1
    refine ih (a :: seen) hnodup.2 fun x hx ↦ ?_
    simp only [List.mem_cons, not_or]
    refine ⟨?_, hdisj x (by simp [hx])⟩
    rintro rfl
    exact hnodup.1 hx

private lemma firstAppearanceZonesAux_sublist {α : Type*} [DecidableEq α]
    (seen l : List α) : List.Sublist (firstAppearanceZonesAux seen l) l := by
  induction l generalizing seen with
  | nil => simp [firstAppearanceZonesAux]
  | cons a rest ih =>
    by_cases ha : a ∈ seen
    · simp only [firstAppearanceZonesAux, ha, ↓reduceIte]
      exact (ih seen).trans (List.sublist_cons_self a rest)
    · simp only [firstAppearanceZonesAux, ha, ↓reduceIte]
      exact (ih (a :: seen)).cons_cons a

private lemma idxOf_lt_idxOf_aux_iff {α : Type*} [DecidableEq α]
    (seen l : List α) {a b : α} (ha : a ∈ l) (hb : b ∈ l)
    (has : a ∉ seen) (hbs : b ∉ seen) :
    (firstAppearanceZonesAux seen l).idxOf a < (firstAppearanceZonesAux seen l).idxOf b ↔
      l.idxOf a < l.idxOf b := by
  induction l generalizing seen with
  | nil => simp at ha
  | cons c rest ih =>
    by_cases hc : c ∈ seen
    · have hac : a ≠ c := fun h ↦ has (h ▸ hc)
      have hbc : b ≠ c := fun h ↦ hbs (h ▸ hc)
      have ha' : a ∈ rest := (List.mem_cons.mp ha).resolve_left hac
      have hb' : b ∈ rest := (List.mem_cons.mp hb).resolve_left hbc
      simp only [firstAppearanceZonesAux, hc, ↓reduceIte]
      rw [List.idxOf_cons_ne _ (Ne.symm hac), List.idxOf_cons_ne _ (Ne.symm hbc)]
      simpa using ih seen ha' hb' has hbs
    · simp only [firstAppearanceZonesAux, hc, ↓reduceIte]
      by_cases hac : a = c <;> by_cases hbc : b = c
      · subst hac hbc
        simp
      · subst hac
        rw [List.idxOf_cons_self, List.idxOf_cons_self]
        rw [List.idxOf_cons_ne _ (Ne.symm hbc), List.idxOf_cons_ne _ (Ne.symm hbc)]
        simp
      · subst hbc
        rw [List.idxOf_cons_self, List.idxOf_cons_self]
        rw [List.idxOf_cons_ne _ (Ne.symm hac), List.idxOf_cons_ne _ (Ne.symm hac)]
        simp
      · have ha' : a ∈ rest := (List.mem_cons.mp ha).resolve_left hac
        have hb' : b ∈ rest := (List.mem_cons.mp hb).resolve_left hbc
        have hacs : a ∉ c :: seen := by simp [hac, has]
        have hbcs : b ∉ c :: seen := by simp [hbc, hbs]
        rw [List.idxOf_cons_ne _ (Ne.symm hac), List.idxOf_cons_ne _ (Ne.symm hbc)]
        rw [List.idxOf_cons_ne _ (Ne.symm hac), List.idxOf_cons_ne _ (Ne.symm hbc)]
        simpa using ih (c :: seen) ha' hb' hacs hbcs

private lemma firstAppearanceZonesAux_congr {α : Type*} [DecidableEq α]
    {s₁ s₂ : List α} (h : ∀ x, x ∈ s₁ ↔ x ∈ s₂) (l : List α) :
    firstAppearanceZonesAux s₁ l = firstAppearanceZonesAux s₂ l := by
  induction l generalizing s₁ s₂ with
  | nil => rfl
  | cons a rest ih =>
    by_cases ha : a ∈ s₁
    · have ha₂ : a ∈ s₂ := (h a).mp ha
      simp only [firstAppearanceZonesAux, ha, ha₂, ↓reduceIte]
      exact ih h
    · have ha₂ : a ∉ s₂ := fun h2 ↦ ha ((h a).mpr h2)
      simp only [firstAppearanceZonesAux, ha, ha₂, ↓reduceIte]
      congr 1
      refine ih fun x ↦ ?_
      simp [h x]

private lemma firstAppearanceZonesAux_cons_seen {α : Type*} [DecidableEq α]
    (seen l : List α) (a : α) :
    firstAppearanceZonesAux (a :: seen) l =
      (firstAppearanceZonesAux seen l).filter (· != a) := by
  induction l generalizing seen with
  | nil => rfl
  | cons c rest ih =>
    by_cases hca : c = a
    · subst hca
      simp only [firstAppearanceZonesAux, List.mem_cons, true_or, ↓reduceIte]
      by_cases hc : c ∈ seen
      · simp only [hc, ↓reduceIte]
        exact ih seen
      · simp only [hc, ↓reduceIte, List.filter_cons, bne_self_eq_false, Bool.false_eq_true]
        rw [List.filter_eq_self.mpr]
        · exact fun x hx ↦ bne_iff_ne.mpr <| fun hxc ↦ by
            have := (mem_firstAppearanceZonesAux_iff (c :: seen) rest x).mp hx
            simp [hxc] at this
    · have hmem : c ∈ a :: seen ↔ c ∈ seen := by simp [hca]
      by_cases hc : c ∈ seen
      · have hca' : c ∈ a :: seen := hmem.mpr hc
        simp only [firstAppearanceZonesAux, hc, hca', ↓reduceIte]
        exact ih seen
      · have hca' : c ∉ a :: seen := fun h ↦ hc (hmem.mp h)
        simp only [firstAppearanceZonesAux, hc, hca', ↓reduceIte, List.filter_cons,
          bne_iff_ne.mpr hca]
        congr 1
        rw [firstAppearanceZonesAux_congr (s₂ := a :: c :: seen) (fun x ↦ by
          simp only [List.mem_cons]; tauto)]
        exact ih (c :: seen)

/-- Base case evaluation of `firstAppearanceZones` on the empty list. -/
@[simp]
lemma firstAppearanceZones_nil {α : Type*} [DecidableEq α] :
    firstAppearanceZones ([] : List α) = [] :=
  rfl

/-- Evaluation of `firstAppearanceZones` on a cons list: keeps `a` first and filters `a` from
the deduplicated tail. -/
lemma firstAppearanceZones_cons {α : Type*} [DecidableEq α] (a : α) (l : List α) :
    firstAppearanceZones (a :: l) = a :: (firstAppearanceZones l).filter (· != a) := by
  simp only [firstAppearanceZones, firstAppearanceZonesAux, List.not_mem_nil, ↓reduceIte]
  rw [firstAppearanceZonesAux_cons_seen]

/-- `firstAppearanceZones` preserves singleton lists. -/
@[simp]
lemma firstAppearanceZones_singleton {α : Type*} [DecidableEq α] (a : α) :
    firstAppearanceZones [a] = [a] := by
  simp [firstAppearanceZones_cons]

/-- `firstAppearanceZones l` has no duplicate elements. -/
lemma firstAppearanceZones_nodup {α : Type*} [DecidableEq α] (l : List α) :
    (firstAppearanceZones l).Nodup :=
  firstAppearanceZonesAux_nodup [] l

/-- Membership characterization: `firstAppearanceZones l` preserves the exact set of elements of
`l`. -/
@[simp]
lemma mem_firstAppearanceZones_iff {α : Type*} [DecidableEq α] (l : List α) (a : α) :
    a ∈ firstAppearanceZones l ↔ a ∈ l := by
  simpa [firstAppearanceZones] using mem_firstAppearanceZonesAux_iff [] l a

/-- On a duplicate-free list, `firstAppearanceZones` is the identity. -/
lemma firstAppearanceZones_eq_self_of_nodup {α : Type*} [DecidableEq α] {l : List α}
    (h : l.Nodup) : firstAppearanceZones l = l :=
  firstAppearanceZonesAux_eq_self [] l h (by simp)

/-- `firstAppearanceZones` is idempotent. -/
@[simp]
lemma firstAppearanceZones_idempotent {α : Type*} [DecidableEq α] (l : List α) :
    firstAppearanceZones (firstAppearanceZones l) = firstAppearanceZones l :=
  firstAppearanceZones_eq_self_of_nodup (firstAppearanceZones_nodup l)

/-- `firstAppearanceZones l` is a sublist of `l`. -/
lemma firstAppearanceZones_sublist {α : Type*} [DecidableEq α] (l : List α) :
    List.Sublist (firstAppearanceZones l) l :=
  firstAppearanceZonesAux_sublist [] l

/-- Exact first-occurrence order equivalence: `a` precedes `b` in `firstAppearanceZones l` if and
only if the first appearance of `a` precedes the first appearance of `b` in `l`. -/
lemma idxOf_lt_idxOf_firstAppearance_iff {α : Type*} [DecidableEq α] (l : List α)
    {a b : α} (ha : a ∈ l) (hb : b ∈ l) :
    (firstAppearanceZones l).idxOf a < (firstAppearanceZones l).idxOf b ↔
      l.idxOf a < l.idxOf b :=
  idxOf_lt_idxOf_aux_iff [] l ha hb (by simp) (by simp)

/-- Order preservation by first appearance: if `a`'s first appearance precedes `b`'s in `l`, then
`a` precedes `b` in `firstAppearanceZones l`. -/
lemma idxOf_lt_idxOf_of_firstAppearance {α : Type*} [DecidableEq α] (l : List α)
    {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hlt : l.idxOf a < l.idxOf b) :
    (firstAppearanceZones l).idxOf a < (firstAppearanceZones l).idxOf b :=
  (idxOf_lt_idxOf_firstAppearance_iff l ha hb).mpr hlt

/-- Figure 1 witness: extracting the first-appearance zone sequence from
`[A-2.2A, A-2.2A, A-2.1A, A-1.1A, P-13.1A]` yields `[A-2.2A, A-2.1A, A-1.1A, P-13.1A]`. -/
theorem firstAppearanceZones_fig1_witness :
    firstAppearanceZones [zoneA2Dot2A, zoneA2Dot2A, zoneA2Dot1A, zoneA1Dot1A, zoneP13Dot1A] =
      [zoneA2Dot2A, zoneA2Dot1A, zoneA1Dot1A, zoneP13Dot1A] := by
  decide

/-- Negative witness distinguishing `firstAppearanceZones` from `List.dedup`: on `[a, b, a]` with
`a ≠ b`, `firstAppearanceZones` returns `[a, b]` whereas `List.dedup` keeps the last occurrence
`[b, a]`. -/
theorem firstAppearanceZones_ne_dedup_witness {α : Type*} [DecidableEq α] {a b : α}
    (hab : a ≠ b) :
    firstAppearanceZones [a, b, a] = [a, b] ∧
      List.dedup [a, b, a] = [b, a] ∧
      firstAppearanceZones [a, b, a] ≠ List.dedup [a, b, a] := by
  have h1 : firstAppearanceZones [a, b, a] = [a, b] := by
    simp [firstAppearanceZones, firstAppearanceZonesAux, Ne.symm hab]
  have h2 : List.dedup [a, b, a] = [b, a] := by
    rw [List.dedup_cons_of_mem (by simp), List.dedup_cons_of_notMem (by simp [Ne.symm hab]),
      List.dedup_cons_of_notMem (by simp), List.dedup_nil]
  have h3 : firstAppearanceZones [a, b, a] ≠ List.dedup [a, b, a] := by
    rw [h1, h2]
    intro heq
    injection heq with hhead
    exact hab hhead
  exact ⟨h1, h2, h3⟩

/-- Concrete zone-ID instantiation of the negative witness: `firstAppearanceZones` and
`List.dedup` disagree on `[A-2.2A, A-2.1A, A-2.2A]`. -/
theorem firstAppearanceZones_ne_dedup_zones :
    firstAppearanceZones [zoneA2Dot2A, zoneA2Dot1A, zoneA2Dot2A] ≠
      List.dedup [zoneA2Dot2A, zoneA2Dot1A, zoneA2Dot2A] :=
  (firstAppearanceZones_ne_dedup_witness (by decide : zoneA2Dot2A ≠ zoneA2Dot1A)).2.2

end FirstAppearanceZones

section MissingZoneIdCompletion

/-- Chooses a labeled stop `r ∈ labeled` minimizing travel time `t s r` from stop `s`. -/
noncomputable def nearestLabeledStop {S : Type*} (t : S → S → ℝ)
    (labeled : Finset S) (hne : labeled.Nonempty) (s : S) : S :=
  (labeled.exists_min_image (t s) hne).choose

/-- `nearestLabeledStop` always returns an element of the reference set `labeled`. -/
lemma nearestLabeledStop_mem {S : Type*} (t : S → S → ℝ)
    (labeled : Finset S) (hne : labeled.Nonempty) (s : S) :
    nearestLabeledStop t labeled hne s ∈ labeled :=
  (labeled.exists_min_image (t s) hne).choose_spec.1

/-- `nearestLabeledStop` minimizes `t s ·` over all `r ∈ labeled`. -/
lemma nearestLabeledStop_min {S : Type*} (t : S → S → ℝ)
    (labeled : Finset S) (hne : labeled.Nonempty) (s : S) {r : S} (hr : r ∈ labeled) :
    t s (nearestLabeledStop t labeled hne s) ≤ t s r :=
  (labeled.exists_min_image (t s) hne).choose_spec.2 r hr

/-- Completes a missing zone ID at stop `s` using the zone ID of a travel-time-nearest labeled
stop from `labeled`, while preserving any existing `some z` label. -/
noncomputable def fillMissingZoneId {S : Type*} (t : S → S → ℝ)
    (zoneOpt : S → Option ZoneId) (labeled : Finset S) (hne : labeled.Nonempty)
    (hlabeled : ∀ r ∈ labeled, (zoneOpt r).isSome) (s : S) : ZoneId :=
  match zoneOpt s with
  | some z => z
  | none =>
    (zoneOpt (nearestLabeledStop t labeled hne s)).get
      (hlabeled _ (nearestLabeledStop_mem t labeled hne s))

/-- Existing zone labels are left unchanged by `fillMissingZoneId`. -/
@[simp]
lemma fillMissingZoneId_of_some {S : Type*} (t : S → S → ℝ)
    (zoneOpt : S → Option ZoneId) (labeled : Finset S) (hne : labeled.Nonempty)
    (hlabeled : ∀ r ∈ labeled, (zoneOpt r).isSome) {s : S} {z : ZoneId}
    (hz : zoneOpt s = some z) :
    fillMissingZoneId t zoneOpt labeled hne hlabeled s = z := by
  simp [fillMissingZoneId, hz]

/-- When `s` has no zone ID, `fillMissingZoneId` matches the zone ID of `nearestLabeledStop`. -/
lemma fillMissingZoneId_of_none {S : Type*} (t : S → S → ℝ)
    (zoneOpt : S → Option ZoneId) (labeled : Finset S) (hne : labeled.Nonempty)
    (hlabeled : ∀ r ∈ labeled, (zoneOpt r).isSome) {s : S} (hnone : zoneOpt s = none) :
    zoneOpt (nearestLabeledStop t labeled hne s) =
      some (fillMissingZoneId t zoneOpt labeled hne hlabeled s) := by
  simp [fillMissingZoneId, hnone]

/-- The filled zone ID at any stop `s` that is either labeled in `labeled` or missing a label
comes from the range of `zoneOpt` on `labeled`. -/
lemma fillMissingZoneId_mem_labeledRange {S : Type*} (t : S → S → ℝ)
    (zoneOpt : S → Option ZoneId) (labeled : Finset S) (hne : labeled.Nonempty)
    (hlabeled : ∀ r ∈ labeled, (zoneOpt r).isSome) {s : S}
    (hs : s ∈ labeled ∨ zoneOpt s = none) :
    ∃ r ∈ labeled, zoneOpt r = some (fillMissingZoneId t zoneOpt labeled hne hlabeled s) := by
  rcases hs with hmem | hnone
  · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (hlabeled s hmem)
    refine ⟨s, hmem, ?_⟩
    rw [fillMissingZoneId_of_some t zoneOpt labeled hne hlabeled hz, hz]
  · exact ⟨nearestLabeledStop t labeled hne s, nearestLabeledStop_mem t labeled hne s,
      fillMissingZoneId_of_none t zoneOpt labeled hne hlabeled hnone⟩

/-- If `labeled` contains every stop that already carries a zone ID, then `fillMissingZoneId`
maps every stop into the range of `zoneOpt` on `labeled`. -/
lemma fillMissingZoneId_mem_labeledRange_of_complete {S : Type*} (t : S → S → ℝ)
    (zoneOpt : S → Option ZoneId) (labeled : Finset S) (hne : labeled.Nonempty)
    (hlabeled : ∀ r ∈ labeled, (zoneOpt r).isSome)
    (hcomplete : ∀ r, (zoneOpt r).isSome → r ∈ labeled) (s : S) :
    ∃ r ∈ labeled, zoneOpt r = some (fillMissingZoneId t zoneOpt labeled hne hlabeled s) := by
  refine fillMissingZoneId_mem_labeledRange t zoneOpt labeled hne hlabeled ?_
  cases h : zoneOpt s with
  | none => exact Or.inr rfl
  | some z => exact Or.inl (hcomplete s (by simp [h]))

/-- If stop `s` lacks a zone ID, `fillMissingZoneId` assigns the zone ID of a labeled stop
`r ∈ labeled` achieving the minimum travel time `t s r` over `labeled`. -/
lemma fillMissingZoneId_min_travelTime {S : Type*} (t : S → S → ℝ)
    (zoneOpt : S → Option ZoneId) (labeled : Finset S) (hne : labeled.Nonempty)
    (hlabeled : ∀ r ∈ labeled, (zoneOpt r).isSome) {s : S} (hnone : zoneOpt s = none) :
    ∃ r ∈ labeled,
      zoneOpt r = some (fillMissingZoneId t zoneOpt labeled hne hlabeled s) ∧
        ∀ r' ∈ labeled, t s r ≤ t s r' :=
  ⟨nearestLabeledStop t labeled hne s, nearestLabeledStop_mem t labeled hne s,
    fillMissingZoneId_of_none t zoneOpt labeled hne hlabeled hnone,
    fun _ hr' ↦ nearestLabeledStop_min t labeled hne s hr'⟩

/-- Concrete witness for `fillMissingZoneId`: among stops `0, 1, 2 : Fin 3` where stops `0` and
`1` carry `"A-2.2A"` and `"A-2.1A"` and stop `2` has a missing label with travel times `10` to `0`
and `3` to `1`, `fillMissingZoneId` fills stop `2` with `"A-2.1A"`. -/
theorem fillMissingZoneId_sample_witness :
    let t : Fin 3 → Fin 3 → ℝ := fun i j ↦
      if i = 2 ∧ j = 0 then 10 else if i = 2 ∧ j = 1 then 3 else 0
    let zoneOpt : Fin 3 → Option ZoneId := fun i ↦
      match i.1 with
      | 0 => some zoneA2Dot2A
      | 1 => some zoneA2Dot1A
      | _ => none
    let labeled : Finset (Fin 3) := {0, 1}
    let hne : labeled.Nonempty := ⟨0, by simp [labeled]⟩
    let hlabeled : ∀ r ∈ labeled, (zoneOpt r).isSome := by
      intro r hr
      fin_cases r <;> simp [labeled, zoneOpt] at hr ⊢
    fillMissingZoneId t zoneOpt labeled hne hlabeled 2 = zoneA2Dot1A ∧
      fillMissingZoneId t zoneOpt labeled hne hlabeled 0 = zoneA2Dot2A := by
  intro t zoneOpt labeled hne hlabeled
  refine ⟨?_, ?_⟩
  · have hnone : zoneOpt 2 = none := rfl
    obtain ⟨r, hr, hzone, hmin⟩ :=
      fillMissingZoneId_min_travelTime t zoneOpt labeled hne hlabeled (s := 2) hnone
    have h1 : (1 : Fin 3) ∈ labeled := by simp [labeled]
    have hle := hmin 1 h1
    fin_cases r <;> dsimp at hzone hle
    · have h10 : t 2 0 = 10 := by simp [t]
      have h3 : t 2 1 = 3 := by simp [t]
      linarith
    · have hz1 : zoneOpt 1 = some zoneA2Dot1A := rfl
      rw [hz1] at hzone
      exact Option.some.inj hzone.symm
    · simp [labeled] at hr
  · exact fillMissingZoneId_of_some t zoneOpt labeled hne hlabeled rfl

end MissingZoneIdCompletion

/-! ### Delivery Instance Carrier -/

/-- A last-mile delivery route instance with `numZones` delivery zones and `numStops` customer
stops. Index `0 : Fin (numStops + 1)` represents the delivery station (`INIT`), while customer
stop `s : Fin numStops` sits at `s.succ : Fin (numStops + 1)`. Similarly, zone `z : Fin numZones`
corresponds to vertex `z.succ : Fin (numZones + 1)` in the zone-level tour. -/
structure DeliveryInstance where
  /-- Number of distinct delivery zones on the route. -/
  numZones : ℕ
  /-- Number of customer delivery stops (excluding the depot `INIT`). -/
  numStops : ℕ
  /-- Zone ID string structure for each zone index `z : Fin numZones`. -/
  zoneId : Fin numZones → ZoneId
  /-- Assignment of each customer stop `s : Fin numStops` to its delivery zone. -/
  stopZone : Fin numStops → Fin numZones
  /-- Asymmetric travel-time matrix over the depot `0` and customer stops `s.succ`. -/
  stopTravelTime : Matrix (Fin (numStops + 1)) (Fin (numStops + 1)) ℝ
  /-- Two-dimensional coordinates for the depot `0` and all customer stops `s.succ`. -/
  stopCoord : Fin (numStops + 1) → EuclideanSpace ℝ (Fin 2)
  /-- Planned service time for each customer stop `s : Fin numStops`. -/
  plannedServiceTime : Fin numStops → ℝ
  /-- Package dimensions `(depth, width, height)` for each package delivered at customer stop
  `s : Fin numStops`. -/
  packageDims : Fin numStops → List (ℝ × ℝ × ℝ)

section DeliveryInstanceAPI

namespace DeliveryInstance

/-- The finset of stop indices (in `Fin (I.numStops + 1)`, hence excluding depot `0`) belonging
to delivery zone `z : Fin I.numZones`. -/
@[expose]
def zoneStopSet (I : DeliveryInstance) (z : Fin I.numZones) :
    Finset (Fin (I.numStops + 1)) :=
  (Finset.univ.filter fun s : Fin I.numStops ↦ I.stopZone s = z).image Fin.succ

/-- Definitional equality for `zoneStopSet`. -/
lemma zoneStopSet_def (I : DeliveryInstance) (z : Fin I.numZones) :
    I.zoneStopSet z =
      (Finset.univ.filter fun s : Fin I.numStops ↦ I.stopZone s = z).image Fin.succ :=
  rfl

/-- Membership characterization for `zoneStopSet`. -/
@[simp, grind =]
lemma mem_zoneStopSet_iff (I : DeliveryInstance) (z : Fin I.numZones)
    (v : Fin (I.numStops + 1)) :
    v ∈ I.zoneStopSet z ↔ ∃ s : Fin I.numStops, s.succ = v ∧ I.stopZone s = z := by
  rw [zoneStopSet_def, Finset.mem_image]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, rfl, (Finset.mem_filter.mp hs).2⟩
  · rintro ⟨s, rfl, hz⟩
    exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hz⟩, rfl⟩

/-- A customer stop `s.succ` belongs to `I.zoneStopSet z` if and only if `I.stopZone s = z`. -/
lemma succ_mem_zoneStopSet_iff (I : DeliveryInstance) (z : Fin I.numZones)
    (s : Fin I.numStops) :
    s.succ ∈ I.zoneStopSet z ↔ I.stopZone s = z := by
  rw [mem_zoneStopSet_iff I]
  simp

/-- The depot index `0` never belongs to any zone's customer stop set. -/
lemma zero_notMem_zoneStopSet (I : DeliveryInstance) (z : Fin I.numZones) :
    (0 : Fin (I.numStops + 1)) ∉ I.zoneStopSet z := by
  rw [mem_zoneStopSet_iff I]
  simp

/-- Distinct zones have disjoint customer stop sets. -/
lemma pairwise_disjoint_zoneStopSet (I : DeliveryInstance) :
    Pairwise (Function.onFun Disjoint I.zoneStopSet) := by
  intro z₁ z₂ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro v hv₁ hv₂
  rw [mem_zoneStopSet_iff] at hv₁ hv₂
  obtain ⟨s₁, rfl, hz₁⟩ := hv₁
  obtain ⟨s₂, hs, hz₂⟩ := hv₂
  have hsEq : s₂ = s₁ := Fin.succ_inj.mp hs
  subst hsEq
  exact hne (hz₁.symm.trans hz₂)

/-- The union of `I.zoneStopSet z` across all zones `z : Fin I.numZones` equals the set of all
customer stops (`Finset.univ.erase 0`). -/
lemma biUnion_zoneStopSet_eq_erase_zero (I : DeliveryInstance) :
    (Finset.univ : Finset (Fin I.numZones)).biUnion I.zoneStopSet = Finset.univ.erase 0 := by
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_zoneStopSet_iff,
    Finset.mem_erase, ne_eq, and_true]
  constructor
  · rintro ⟨z, s, rfl, _⟩
    exact Fin.succ_ne_zero s
  · intro hv
    induction v using Fin.cases with
    | zero => exact False.elim (hv rfl)
    | succ s => exact ⟨I.stopZone s, s, rfl, rfl⟩

/-- The cardinality of `I.zoneStopSet z` equals the number of customer stops assigned to zone
`z`. -/
lemma card_zoneStopSet (I : DeliveryInstance) (z : Fin I.numZones) :
    (I.zoneStopSet z).card =
      (Finset.univ.filter fun s : Fin I.numStops ↦ I.stopZone s = z).card := by
  rw [zoneStopSet_def, Finset.card_image_of_injective _ (Fin.succ_injective I.numStops)]

/-- Summing a function over `I.zoneStopSet z` equals summing over customer stops `s` assigned to
zone `z` evaluated at `s.succ`. -/
lemma sum_zoneStopSet {M : Type*} [AddCommMonoid M] (I : DeliveryInstance) (z : Fin I.numZones)
    (f : Fin (I.numStops + 1) → M) :
    ∑ v ∈ I.zoneStopSet z, f v =
      ∑ s ∈ Finset.univ.filter fun s : Fin I.numStops ↦ I.stopZone s = z, f s.succ := by
  rw [zoneStopSet_def, Finset.sum_image]
  intro s₁ _ s₂ _ hs
  exact Fin.succ_injective I.numStops hs

/-- The total cardinality across all zone stop sets equals `I.numStops`. -/
lemma sum_card_zoneStopSet (I : DeliveryInstance) :
    ∑ z : Fin I.numZones, (I.zoneStopSet z).card = I.numStops := by
  rw [← Finset.card_biUnion fun z₁ _ z₂ _ hne ↦ I.pairwise_disjoint_zoneStopSet hne,
    biUnion_zoneStopSet_eq_erase_zero, Finset.card_erase_of_mem (Finset.mem_univ 0),
    Finset.card_fin]
  omega

/-- Euclidean centroid of all customer stops in zone `z`. Note: if `I.zoneStopSet z` is empty,
scalar multiplication by `(0 : ℝ)⁻¹ = 0` yields `0`. -/
@[expose]
noncomputable def zoneCentroid (I : DeliveryInstance) (z : Fin I.numZones) :
    EuclideanSpace ℝ (Fin 2) :=
  ((I.zoneStopSet z).card : ℝ)⁻¹ • ∑ s ∈ I.zoneStopSet z, I.stopCoord s

/-- Definitional equality for `zoneCentroid`. -/
lemma zoneCentroid_def (I : DeliveryInstance) (z : Fin I.numZones) :
    I.zoneCentroid z = ((I.zoneStopSet z).card : ℝ)⁻¹ • ∑ s ∈ I.zoneStopSet z, I.stopCoord s :=
  rfl

/-- If all stops in a nonempty zone `z` share coordinate `p`, then `I.zoneCentroid z = p`. -/
lemma zoneCentroid_const (I : DeliveryInstance) {z : Fin I.numZones}
    (hne : (I.zoneStopSet z).Nonempty) (p : EuclideanSpace ℝ (Fin 2))
    (hconst : ∀ s ∈ I.zoneStopSet z, I.stopCoord s = p) :
    I.zoneCentroid z = p := by
  rw [zoneCentroid_def, Finset.sum_congr rfl hconst, Finset.sum_const]
  have hcard : ((I.zoneStopSet z).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne'
  rw [← Nat.cast_smul_eq_nsmul ℝ, ← mul_smul, inv_mul_cancel₀ hcard, one_smul]

/-- Predicate expressing that every zone in `I` contains at least one customer stop. -/
@[expose]
def IsNonemptyZones (I : DeliveryInstance) : Prop :=
  ∀ z : Fin I.numZones, (I.zoneStopSet z).Nonempty

/-- Definitional equality for `IsNonemptyZones`. -/
lemma isNonemptyZones_def (I : DeliveryInstance) :
    I.IsNonemptyZones = ∀ z : Fin I.numZones, (I.zoneStopSet z).Nonempty :=
  rfl

/-- Characterization of `IsNonemptyZones`. -/
@[simp, grind =]
lemma isNonemptyZones_iff (I : DeliveryInstance) :
    I.IsNonemptyZones ↔ ∀ z : Fin I.numZones, (I.zoneStopSet z).Nonempty :=
  Iff.of_eq (isNonemptyZones_def I)

/-- Every zone in a `DeliveryInstance` satisfying `IsNonemptyZones` has strictly positive stop
count. -/
lemma IsNonemptyZones.card_zoneStopSet_pos {I : DeliveryInstance} (h : I.IsNonemptyZones)
    (z : Fin I.numZones) : 0 < (I.zoneStopSet z).card :=
  Finset.card_pos.mpr (h z)

end DeliveryInstance

/-! #### Non-Degenerate 3-Zone, 6-Stop Witness -/

/-- Zone IDs for the 3-zone witness `sampleDeliveryInstance`. -/
@[expose]
def sampleZoneId (z : Fin 3) : ZoneId :=
  match z.1 with
  | 0 => zoneA2Dot2A
  | 1 => zoneA2Dot1A
  | _ => zoneA1Dot1A

/-- Customer-stop-to-zone map for the 6-stop witness `sampleDeliveryInstance`. -/
@[expose]
def sampleStopZone (s : Fin 6) : Fin 3 :=
  match s.1 with
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 1
  | _ => 2

/-- Planar coordinates for the depot and 6 customer stops of `sampleDeliveryInstance`. -/
@[expose]
noncomputable def sampleStopCoord (i : Fin 7) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun k : Fin 2 ↦
    match i.1, k.1 with
    | 0, 0 => 0
    | 0, _ => 0
    | 1, 0 => 1
    | 1, _ => 2
    | 2, 0 => 3
    | 2, _ => 2
    | 3, 0 => 5
    | 3, _ => 1
    | 4, 0 => 5
    | 4, _ => 3
    | 5, 0 => 2
    | 5, _ => -2
    | _, 0 => 4
    | _, _ => -2

/-- Non-degenerate 3-zone, 6-customer-stop `DeliveryInstance` witness using the zone IDs
`"A-2.2A"`, `"A-2.1A"`, and `"A-1.1A"`, two distinct stops per zone, positive travel times,
non-collinear planar stop coordinates, positive service times, and positive package dimensions. -/
@[expose]
noncomputable def sampleDeliveryInstance : DeliveryInstance where
  numZones := 3
  numStops := 6
  zoneId := sampleZoneId
  stopZone := sampleStopZone
  stopTravelTime := Matrix.of fun i j : Fin 7 ↦
    (Int.natAbs ((i : ℤ) - (j : ℤ)) : ℝ)
  stopCoord := sampleStopCoord
  plannedServiceTime := fun s ↦ (s.1 : ℝ) * 15 + 30
  packageDims := fun s ↦ [(10 + (s.1 : ℝ), 8, 6)]

/-- Every zone in `sampleDeliveryInstance` is nonempty. -/
theorem isNonemptyZones_sampleDeliveryInstance : sampleDeliveryInstance.IsNonemptyZones := by
  rw [DeliveryInstance.isNonemptyZones_iff]
  have hz : ∀ z' : Fin 3, ∃ s : Fin 6, sampleStopZone s = z' := by decide
  intro z
  obtain ⟨s, hs⟩ := hz ⟨z.1, z.2⟩
  exact ⟨s.succ, (DeliveryInstance.succ_mem_zoneStopSet_iff sampleDeliveryInstance z s).mpr hs⟩

private lemma sampleStopZone_filter_eq (z : Fin 3) :
    Finset.univ.filter (fun s : Fin 6 ↦ sampleStopZone s = z) =
      if z.1 = 0 then {0, 1} else if z.1 = 1 then {2, 3} else {4, 5} := by
  fin_cases z <;> simp only [↓reduceIte, Nat.one_ne_zero, Nat.reduceEqDiff]
  all_goals
    ext s
    fin_cases s <;> decide

private lemma sampleStopZone_card_eq (z : Fin 3) :
    (Finset.univ.filter (fun s : Fin 6 ↦ sampleStopZone s = z)).card = 2 := by
  rw [sampleStopZone_filter_eq]
  fin_cases z <;> simp only [↓reduceIte, Nat.one_ne_zero, Nat.reduceEqDiff] <;>
    rw [Finset.card_pair (by decide)]

/-- Every zone in `sampleDeliveryInstance` contains exactly `2` customer stops. -/
theorem sampleDeliveryInstance_card_zoneStopSet (z : Fin sampleDeliveryInstance.numZones) :
    (sampleDeliveryInstance.zoneStopSet z).card = 2 := by
  rw [DeliveryInstance.card_zoneStopSet]
  exact sampleStopZone_card_eq ⟨z.1, z.2⟩

private lemma sampleStopCentroid_eq (z : Fin 3) :
    ((Finset.univ.filter (fun s : Fin 6 ↦ sampleStopZone s = z)).card : ℝ)⁻¹ •
        ∑ s ∈ Finset.univ.filter (fun s : Fin 6 ↦ sampleStopZone s = z),
          sampleStopCoord s.succ =
      WithLp.toLp 2 (if z.1 = 0 then ![2, 2] else if z.1 = 1 then ![5, 2] else ![3, -2]) := by
  rw [sampleStopZone_filter_eq]
  fin_cases z <;> simp only [↓reduceIte, Nat.one_ne_zero, Nat.reduceEqDiff] <;>
    rw [Finset.card_pair (by decide), Finset.sum_pair (by decide)]
  all_goals
    ext k
    fin_cases k <;> simp [sampleStopCoord] <;> norm_num

/-- Explicit centroids of the three zones in `sampleDeliveryInstance`: `(2, 2)`, `(5, 2)`, and
`(3, -2)`. -/
theorem sampleDeliveryInstance_centroids (z : Fin sampleDeliveryInstance.numZones) :
    sampleDeliveryInstance.zoneCentroid z =
      WithLp.toLp 2 (if z.1 = 0 then ![2, 2] else if z.1 = 1 then ![5, 2] else ![3, -2]) := by
  rw [DeliveryInstance.zoneCentroid_def, DeliveryInstance.card_zoneStopSet,
    DeliveryInstance.sum_zoneStopSet]
  exact sampleStopCentroid_eq ⟨z.1, z.2⟩

/-- Explicit package-dimension list of `sampleDeliveryInstance` at customer stop `s`. -/
lemma sampleDeliveryInstance_packageDims_eq (s : Fin sampleDeliveryInstance.numStops) :
    sampleDeliveryInstance.packageDims s = [(10 + (s.1 : ℝ), 8, 6)] :=
  rfl

end DeliveryInstanceAPI

end Papers.arxiv_2302_02102
