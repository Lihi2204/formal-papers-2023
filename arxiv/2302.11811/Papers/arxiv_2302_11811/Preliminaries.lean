module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Kumar, "Ordered normed spaces of
   functions of bounded variation", arXiv:2302.11811, https://arxiv.org/abs/2302.11811. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.VectorLattice.Archimedean
public import PaperLib.Analysis.ErgodicDualityPrinciple.OrderUnit
public import PaperLib.Analysis.BanachLattice.LatticeNormedSpace.UnboundedOrder
public import PaperLib.Analysis.Normed.BanachLattice.Basic
public import PaperLib.Analysis.Normed.BanachLattice.OrderedCone
public import Mathlib.Algebra.Order.Group.Cone
public import Mathlib.Geometry.Convex.Cone.Pointed

import Mathlib.Data.List.TFAE

/-!
# Preliminaries on Order Unit Spaces, $AM$-Spaces, and Absolutely Ordered Spaces

This module formalizes the preliminary theory of real ordered vector spaces, proper and
Archimedean cones, order unit norms, ordered normed spaces, $AM$-spaces, Karn's absolutely
ordered spaces, algebraic and $\infty$-orthogonalities, and absolute order unit spaces under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2302_11811.IsProperCone`,
  `Papers.arxiv_2302_11811.isProperCone_iff_inter_neg_eq_singleton_zero`,
  `Papers.arxiv_2302_11811.isProperCone_iff_antisymm_sub_mem`,
  `Papers.arxiv_2302_11811.partialOrderOfProperCone`,
  `Papers.arxiv_2302_11811.isGeneratingCone_iff_positiveCone_sub_eq_univ`: proper and
  generating cones and correspondence between proper cones and antisymmetric vector orders.
- `Papers.arxiv_2302_11811.isOrderUnit_iff_exists_pos_smul_add_sub`,
  `Papers.arxiv_2302_11811.IsArchimedeanCone`,
  `Papers.arxiv_2302_11811.orderUnitGaugeSet`, `Papers.arxiv_2302_11811.orderUnitNorm`,
  `Papers.arxiv_2302_11811.WithOrderUnitNorm`: two-sided positive-scalar order-unit
  characterization, Archimedean cones, order-unit norm, Archimedean attainment, and canonical
  normed space carrier.
- `Papers.arxiv_2302_11811.IsOrderUnitSpace`,
  `Papers.arxiv_2302_11811.isClosed_nonneg_of_isOrderUnitSpace`,
  `Papers.arxiv_2302_11811.completeSpace_of_isDedekindComplete_isOrderUnitSpace`: order unit
  spaces, norm-closedness of the positive cone, and Banach completeness of Dedekind-complete
  order-unit vector lattices.
- `Papers.arxiv_2302_11811.IsOrderedNormedSpace`, `Papers.arxiv_2302_11811.IsAMSpace`,
  `Papers.arxiv_2302_11811.hasSolidNorm_of_isOrderUnitSpace`,
  `Papers.arxiv_2302_11811.hasAMNorm_of_isOrderUnitSpace`,
  `Papers.arxiv_2302_11811.isAMSpace_of_isDedekindComplete_isOrderUnitSpace`: ordered normed
  spaces, $AM$-spaces, and automatic $AM$-norm properties of order-unit vector lattices.
- `Papers.arxiv_2302_11811.Abs`, `Papers.arxiv_2302_11811.AbsolutelyOrderedSpace`,
  `Papers.arxiv_2302_11811.instAbsolutelyOrderedSpaceOfLattice`,
  `Papers.arxiv_2302_11811.dotSup`, `Papers.arxiv_2302_11811.dotSup_tfae`: Karn's absolutely
  ordered spaces, vector-lattice instantiation, $y \dot{\vee} z$, and the four-way equivalence
  characterizing lattice supremum behavior and the triangle inequality.
- `Papers.arxiv_2302_11811.AlgOrth`, `Papers.arxiv_2302_11811.aosPosPart`,
  `Papers.arxiv_2302_11811.aosNegPart`,
  `Papers.arxiv_2302_11811.eq_aosPosPart_and_aosNegPart_of_algOrth`,
  `Papers.arxiv_2302_11811.InftyOrth`, `Papers.arxiv_2302_11811.AbsInftyOrth`,
  `Papers.arxiv_2302_11811.IsAbsoluteOrderUnitSpace`,
  `Papers.arxiv_2302_11811.algOrth_iff_absInftyOrth_of_hasSolidNorm_hasAMNorm`,
  `Papers.arxiv_2302_11811.isAbsoluteOrderUnitSpace_of_isOrderUnitSpace_lattice`: algebraic
  orthogonality, unique orthogonal decomposition, $\infty$-orthogonalities, and absolute order
  unit spaces.

## Source correspondence

- `main.tex`, Section 2 (Preliminaries, lines 81–145):
  - Cones, proper/generating cones, Archimedean cones, and order unit spaces (lines 82–87).
  - Vector lattices, Dedekind completeness, and $AM$-spaces (lines 88–98).
  - Definition 2.1 (`\label{30}`, lines 102–113): `AbsolutelyOrderedSpace`.
  - Theorem 2.2 (`\label{2}`, lines 117–125): `dotSup`, `dotSup_tfae`, and pairwise equivalences.
  - Definitions 2.3 and 2.4 (lines 129–144): `AlgOrth`, `aosPosPart`, `aosNegPart`, `InftyOrth`,
    `AbsInftyOrth`, and `IsAbsoluteOrderUnitSpace`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric PaperLib Set Topology
open scoped Pointwise

namespace Papers.arxiv_2302_11811

/-! ### Cones, Archimedean Property, and Order Unit Spaces -/

section ConesAndOrder

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- A pointed cone `C` in a real vector space `X` is *proper* if `x ∈ C` and `-x ∈ C` imply
`x = 0`. -/
def IsProperCone (C : PointedCone ℝ X) : Prop := ∀ ⦃x : X⦄, x ∈ C → -x ∈ C → x = 0

lemma isProperCone_def (C : PointedCone ℝ X) :
    IsProperCone C = ∀ ⦃x : X⦄, x ∈ C → -x ∈ C → x = 0 := rfl

@[simp, grind =]
lemma isProperCone_iff (C : PointedCone ℝ X) :
    IsProperCone C ↔ ∀ ⦃x : X⦄, x ∈ C → -x ∈ C → x = 0 := Iff.rfl

lemma isProperCone_iff_isPointed (C : PointedCone ℝ X) :
    IsProperCone C ↔ C.toAddSubmonoid.IsPointed := Iff.rfl

/-- A pointed cone `C` is proper if and only if `(C : Set X) ∩ -(C : Set X) = {0}`. -/
theorem isProperCone_iff_inter_neg_eq_singleton_zero (C : PointedCone ℝ X) :
    IsProperCone C ↔ ((C : Set X) ∩ -(C : Set X)) = {0} := by
  refine ⟨fun h ↦ eq_singleton_iff_unique_mem.mpr ⟨⟨C.zero_mem, by simp⟩,
    fun x hx ↦ h hx.1 (by simpa using hx.2)⟩, fun h x hx hnx ↦ ?_⟩
  have hmem : x ∈ (C : Set X) ∩ -(C : Set X) := ⟨hx, by simpa using hnx⟩
  rwa [h, mem_singleton_iff] at hmem

/-- A pointed cone `C` is proper if and only if its cone relation `y - x ∈ C` is antisymmetric. -/
theorem isProperCone_iff_antisymm_sub_mem (C : PointedCone ℝ X) :
    IsProperCone C ↔ ∀ x y : X, y - x ∈ C → x - y ∈ C → x = y :=
  ⟨fun h _ _ hxy hyx ↦ (sub_eq_zero.mp (h hxy (by simpa [neg_sub] using hyx))).symm,
   fun h x hx hnx ↦ (h 0 x (by simpa using hx) (by simpa using hnx)).symm⟩

/-- The partial order on `X` induced by a proper pointed cone `C` via `x ≤ y ↔ y - x ∈ C`. -/
@[implicit_reducible]
def partialOrderOfProperCone {C : PointedCone ℝ X} (hC : IsProperCone C) : PartialOrder X :=
  PartialOrder.ofAddSubmonoid hC

lemma partialOrderOfProperCone_le_iff {C : PointedCone ℝ X} (hC : IsProperCone C) {x y : X} :
    (partialOrderOfProperCone hC).le x y ↔ y - x ∈ C := Iff.rfl

/-- Two translation-invariant partial orders on an abelian group with the same positive cone
coincide. -/
theorem partialOrder_eq_of_nonneg_eq {G : Type*} [AddCommGroup G] {p₁ p₂ : PartialOrder G}
    [h₁ : @IsOrderedAddMonoid G _ p₁.toPreorder] [h₂ : @IsOrderedAddMonoid G _ p₂.toPreorder]
    (hcone : {x : G | p₁.le 0 x} = {x : G | p₂.le 0 x}) : p₁ = p₂ := by
  ext x y
  have hs₁ : p₁.le x y ↔ p₁.le 0 (y - x) := by let _ := p₁; exact sub_nonneg.symm
  have hs₂ : p₂.le x y ↔ p₂.le 0 (y - x) := by let _ := p₂; exact sub_nonneg.symm
  exact hs₁.trans ((Set.ext_iff.mp hcone (y - x)).trans hs₂.symm)

/-- In an ordered real vector space, `PointedCone.positive ℝ X` is proper. -/
theorem isProperCone_positive [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] :
    IsProperCone (PointedCone.positive ℝ X) := fun _ hx hnx ↦
  le_antisymm (neg_nonneg.mp hnx) hx

/-- The positive cone of a preordered abelian group is generating iff `X⁺ - X⁺ = Set.univ`. -/
theorem isGeneratingCone_iff_positiveCone_sub_eq_univ {G : Type*} [AddCommGroup G] [Preorder G] :
    IsGeneratingCone G ↔
      VectorLattice.positiveCone G - VectorLattice.positiveCone G = Set.univ := by
  rw [isGeneratingCone_iff, Set.eq_univ_iff_forall]
  exact ⟨fun h x ↦ let ⟨y, z, hy, hz, hx⟩ := h x; hx ▸ Set.mem_sub.mpr ⟨y, hy, z, hz, rfl⟩,
    fun h x ↦ let ⟨y, hy, z, hz, hx⟩ := Set.mem_sub.mp (h x); ⟨y, z, hy, hz, hx.symm⟩⟩

end ConesAndOrder

/-- Equivalence between `IsOrderUnit e` and the two-sided strict positive scalar criterion
`0 ≤ e ∧ ∀ x, ∃ ε > 0, 0 ≤ ε • e + x ∧ 0 ≤ ε • e - x`. -/
theorem isOrderUnit_iff_exists_pos_smul_add_sub {X : Type*} [AddCommGroup X] [PartialOrder X]
    [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X] {e : X} :
    IsOrderUnit e ↔ 0 ≤ e ∧ ∀ x : X, ∃ ε : ℝ, 0 < ε ∧ 0 ≤ ε • e + x ∧ 0 ≤ ε • e - x := by
  refine ⟨fun he ↦ ⟨he.nonneg, fun x ↦ ?_⟩, fun ⟨_, h⟩ ↦ isOrderUnit_iff.mpr fun x ↦ ?_⟩
  · obtain ⟨r, _, hlo, hhi⟩ := he.exists_abs_le x
    rw [neg_smul] at hlo
    have hre : r • e ≤ (r + 1) • e := smul_le_smul_of_nonneg_right (by linarith) he.nonneg
    refine ⟨r + 1, by linarith, ?_, (sub_nonneg.mpr hhi).trans (sub_le_sub_right hre x)⟩
    have h1 : 0 ≤ r • e + x := by simpa [add_comm] using neg_le_iff_add_nonneg.mp hlo
    exact h1.trans (add_le_add_left hre x)
  · obtain ⟨ε, hε, _, hsub⟩ := h x
    exact ⟨ε, hε.le, sub_nonneg.mp hsub⟩

/-- A real ordered vector space `X` has an *Archimedean positive cone* if `0 ≤ y` and
`∀ ε > 0, 0 ≤ ε • y + x` imply `0 ≤ x`. -/
class IsArchimedeanCone (X : Type*) [AddCommGroup X] [PartialOrder X] [Module ℝ X] : Prop where
  /-- If `0 ≤ y` and `0 ≤ ε • y + x` for all `ε > 0`, then `0 ≤ x`. -/
  nonneg_of_forall_pos_smul_add : ∀ ⦃x y : X⦄, 0 ≤ y → (∀ ε : ℝ, 0 < ε → 0 ≤ ε • y + x) → 0 ≤ x

@[simp, grind =]
theorem isArchimedeanCone_iff (X : Type*) [AddCommGroup X] [PartialOrder X] [Module ℝ X] :
    IsArchimedeanCone X ↔
      ∀ ⦃x y : X⦄, 0 ≤ y → (∀ ε : ℝ, 0 < ε → 0 ≤ ε • y + x) → 0 ≤ x :=
  ⟨fun h ↦ h.nonneg_of_forall_pos_smul_add, fun h ↦ ⟨h⟩⟩

/-- In an ordered real vector space with an Archimedean cone, `0 ≤ u` and `∀ ε > 0, x ≤ y + ε • u`
imply `x ≤ y`. -/
theorem IsArchimedeanCone.le_of_forall_pos_smul_add {X : Type*} [AddCommGroup X] [PartialOrder X]
    [IsOrderedAddMonoid X] [Module ℝ X] [IsArchimedeanCone X] {x y u : X} (hu : 0 ≤ u)
    (h : ∀ ε : ℝ, 0 < ε → x ≤ y + ε • u) : x ≤ y := by
  refine sub_nonneg.mp (IsArchimedeanCone.nonneg_of_forall_pos_smul_add hu fun ε hε ↦ ?_)
  have h' : 0 ≤ y + ε • u - x := sub_nonneg.mpr (h ε hε)
  have hEq : y + ε • u - x = ε • u + (y - x) := by abel
  rwa [hEq] at h'

/-- The real line `ℝ` has an Archimedean positive cone. -/
instance instIsArchimedeanConeReal : IsArchimedeanCone ℝ where
  nonneg_of_forall_pos_smul_add x y hy h := by
    by_contra! hx
    rcases hy.eq_or_lt with rfl | hypos
    · have h1 := h 1 zero_lt_one; simp at h1; linarith
    · have hval := h ((-x) / (2 * y)) (div_pos (neg_pos.mpr hx) (by positivity))
      have hmul : ((-x) / (2 * y)) • y = -x / 2 := by
        change ((-x) / (2 * y)) * y = -x / 2; field_simp [hypos.ne']
      rw [hmul] at hval; linarith

/-- Dependent `Pi` products of Archimedean ordered real vector spaces have Archimedean cones. -/
instance instIsArchimedeanConePi {ι : Type*} {E : ι → Type*} [∀ i, AddCommGroup (E i)]
    [∀ i, PartialOrder (E i)] [∀ i, Module ℝ (E i)] [∀ i, IsArchimedeanCone (E i)] :
    IsArchimedeanCone (∀ i, E i) where
  nonneg_of_forall_pos_smul_add _ _ hy h i :=
    IsArchimedeanCone.nonneg_of_forall_pos_smul_add (hy i) fun ε hε ↦ h ε hε i

/-- Every Archimedean real vector lattice has an Archimedean positive cone. -/
theorem IsArchimedeanCone.of_isArchimedeanLatticeGroup (Y : Type*) [AddCommGroup Y] [Lattice Y]
    [IsOrderedAddMonoid Y] [Module ℝ Y] [PosSMulMono ℝ Y] [IsArchimedeanLatticeGroup Y] :
    IsArchimedeanCone Y where
  nonneg_of_forall_pos_smul_add x y hy h := neg_nonpos.mp <|
    IsArchimedeanLatticeGroup.le_zero_of_forall_pos_smul hy fun ε hε ↦
      neg_le_iff_add_nonneg'.mpr (by simpa [add_comm] using h ε hε)

/-- Every seminormed ordered real vector space with closed positive cone is Archimedean. -/
theorem IsArchimedeanCone.of_isClosed_nonneg {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [PartialOrder X] (hcl : IsClosed {x : X | 0 ≤ x}) :
    IsArchimedeanCone X where
  nonneg_of_forall_pos_smul_add x y _ h := by
    have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have htend : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ • y + x) atTop (𝓝 x) := by
      simpa using (h0.smul_const y).add tendsto_const_nhds
    exact hcl.mem_of_tendsto htend <| Eventually.of_forall fun n ↦
      h ((n : ℝ) + 1)⁻¹ (inv_pos.mpr (by positivity))

/-! ### Order Unit Gauge Norm -/

section OrderUnitNorm

/-- The two-sided positive gauge set `{ε : ℝ | 0 < ε ∧ 0 ≤ ε • e + x ∧ 0 ≤ ε • e - x}`. -/
def orderUnitGaugeSet {X : Type*} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    (e x : X) : Set ℝ :=
  {ε : ℝ | 0 < ε ∧ 0 ≤ ε • e + x ∧ 0 ≤ ε • e - x}

lemma orderUnitGaugeSet_def {X : Type*} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    (e x : X) : orderUnitGaugeSet e x = {ε : ℝ | 0 < ε ∧ 0 ≤ ε • e + x ∧ 0 ≤ ε • e - x} := rfl

@[simp, grind =]
lemma mem_orderUnitGaugeSet_iff {X : Type*} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    {e x : X} {ε : ℝ} :
    ε ∈ orderUnitGaugeSet e x ↔ 0 < ε ∧ 0 ≤ ε • e + x ∧ 0 ≤ ε • e - x := Iff.rfl

/-- The order-unit norm `inf {ε > 0 | 0 ≤ ε • e + x ∧ 0 ≤ ε • e - x}` determined by `e`. -/
noncomputable def orderUnitNorm {X : Type*} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    (e x : X) : ℝ :=
  sInf (orderUnitGaugeSet e x)

lemma orderUnitNorm_def {X : Type*} [AddCommGroup X] [PartialOrder X] [Module ℝ X] (e x : X) :
    orderUnitNorm e x = sInf (orderUnitGaugeSet e x) := rfl

/-- `orderUnitGaugeSet e x` is bounded below by `0`. -/
theorem bddBelow_orderUnitGaugeSet {X : Type*} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    (e x : X) : BddBelow (orderUnitGaugeSet e x) :=
  ⟨0, fun _ hε ↦ hε.1.le⟩

/-- Any member of `orderUnitGaugeSet e x` bounds `orderUnitNorm e x` from above. -/
theorem orderUnitNorm_le_of_mem {X : Type*} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    {e x : X} {ε : ℝ} (hε : ε ∈ orderUnitGaugeSet e x) : orderUnitNorm e x ≤ ε :=
  csInf_le (bddBelow_orderUnitGaugeSet e x) hε

@[simp]
theorem orderUnitGaugeSet_neg {X : Type*} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    (e x : X) : orderUnitGaugeSet e (-x) = orderUnitGaugeSet e x := by
  ext ε; simp [sub_eq_add_neg, and_comm]

@[simp]
theorem orderUnitNorm_neg {X : Type*} [AddCommGroup X] [PartialOrder X] [Module ℝ X] (e x : X) :
    orderUnitNorm e (-x) = orderUnitNorm e x := by
  rw [orderUnitNorm_def, orderUnitGaugeSet_neg, ← orderUnitNorm_def]

/-- `orderUnitNorm e 0 = 0` whenever `0 ≤ e`. -/
@[simp]
theorem orderUnitNorm_zero_of_nonneg {X : Type*} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    [PosSMulMono ℝ X] {e : X} (he : 0 ≤ e) : orderUnitNorm e 0 = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (Real.sInf_nonneg fun _ hε ↦ hε.1.le)
  rw [zero_add]
  exact orderUnitNorm_le_of_mem ⟨hε, by simpa using smul_nonneg hε.le he,
    by simpa using smul_nonneg hε.le he⟩

section OrderedProps

variable {X : Type*} [AddCommGroup X] [PartialOrder X] [IsOrderedAddMonoid X]
  [Module ℝ X] [PosSMulMono ℝ X] {e : X}

/-- For an order unit `e`, `orderUnitGaugeSet e x` is nonempty for every `x : X`. -/
theorem nonempty_orderUnitGaugeSet (he : IsOrderUnit e) (x : X) :
    (orderUnitGaugeSet e x).Nonempty :=
  (isOrderUnit_iff_exists_pos_smul_add_sub.mp he).2 x

/-- Nonnegativity of `orderUnitNorm` when `e` is an order unit. -/
theorem orderUnitNorm_nonneg (he : IsOrderUnit e) (x : X) : 0 ≤ orderUnitNorm e x :=
  le_csInf (nonempty_orderUnitGaugeSet he x) fun _ hε ↦ hε.1.le

/-- `orderUnitNorm` vanishes at `0` for an order unit `e`. -/
theorem orderUnitNorm_zero (he : IsOrderUnit e) : orderUnitNorm e 0 = 0 :=
  orderUnitNorm_zero_of_nonneg he.nonneg

variable [IsArchimedeanCone X]

/-- Archimedean attainment of the lower order-unit bound: `0 ≤ orderUnitNorm e x • e + x`. -/
theorem add_nonneg_orderUnitNorm_smul (he : IsOrderUnit e) (x : X) :
    0 ≤ orderUnitNorm e x • e + x := by
  refine IsArchimedeanCone.nonneg_of_forall_pos_smul_add he.nonneg fun δ hδ ↦ ?_
  obtain ⟨ε, hε, hlt⟩ := Real.lt_sInf_add_pos (nonempty_orderUnitGaugeSet he x) hδ
  have hle : ε • e ≤ (orderUnitNorm e x + δ) • e :=
    smul_le_smul_of_nonneg_right hlt.le he.nonneg
  have hsum : 0 ≤ (orderUnitNorm e x + δ) • e + x := hε.2.1.trans (add_le_add_left hle x)
  have hEq : (orderUnitNorm e x + δ) • e + x = δ • e + (orderUnitNorm e x • e + x) := by
    rw [add_smul]; abel
  rwa [hEq] at hsum

/-- Archimedean attainment of the upper order-unit bound: `0 ≤ orderUnitNorm e x • e - x`. -/
theorem sub_nonneg_orderUnitNorm_smul (he : IsOrderUnit e) (x : X) :
    0 ≤ orderUnitNorm e x • e - x := by
  simpa [sub_eq_add_neg] using add_nonneg_orderUnitNorm_smul he (-x)

/-- Two-sided characterization of `orderUnitNorm e x ≤ r` for `0 ≤ r`. -/
theorem orderUnitNorm_le_iff (he : IsOrderUnit e) {x : X} {r : ℝ} (hr : 0 ≤ r) :
    orderUnitNorm e x ≤ r ↔ 0 ≤ r • e + x ∧ 0 ≤ r • e - x := by
  refine ⟨fun h ↦ ?_, fun ⟨hadd, hsub⟩ ↦ le_of_forall_pos_le_add fun δ hδ ↦ ?_⟩
  · have hsmul : orderUnitNorm e x • e ≤ r • e := smul_le_smul_of_nonneg_right h he.nonneg
    exact ⟨(add_nonneg_orderUnitNorm_smul he x).trans (add_le_add_left hsmul x),
      (sub_nonneg_orderUnitNorm_smul he x).trans (sub_le_sub_right hsmul x)⟩
  · refine orderUnitNorm_le_of_mem ⟨by linarith, ?_, ?_⟩
    · have hEq : (r + δ) • e + x = δ • e + (r • e + x) := by rw [add_smul]; abel
      exact hEq ▸ add_nonneg (smul_nonneg hδ.le he.nonneg) hadd
    · have hEq : (r + δ) • e - x = δ • e + (r • e - x) := by rw [add_smul]; abel
      exact hEq ▸ add_nonneg (smul_nonneg hδ.le he.nonneg) hsub

/-- Characterization of `orderUnitNorm e x = r` via least nonnegative two-sided domination. -/
theorem orderUnitNorm_eq_of_forall_le (he : IsOrderUnit e) {x : X} {r : ℝ} (hr : 0 ≤ r)
    (hhi : 0 ≤ r • e + x ∧ 0 ≤ r • e - x)
    (hlo : ∀ s : ℝ, 0 ≤ s → 0 ≤ s • e + x → 0 ≤ s • e - x → r ≤ s) :
    orderUnitNorm e x = r :=
  le_antisymm ((orderUnitNorm_le_iff he hr).mpr hhi)
    (hlo (orderUnitNorm e x) (orderUnitNorm_nonneg he x)
      (add_nonneg_orderUnitNorm_smul he x) (sub_nonneg_orderUnitNorm_smul he x))

/-- Positive definiteness of `orderUnitNorm`: `orderUnitNorm e x = 0 ↔ x = 0`. -/
theorem orderUnitNorm_eq_zero_iff (he : IsOrderUnit e) {x : X} :
    orderUnitNorm e x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ orderUnitNorm_zero he⟩
  have h1 := add_nonneg_orderUnitNorm_smul he x
  have h2 := sub_nonneg_orderUnitNorm_smul he x
  rw [h, zero_smul, zero_add] at h1
  rw [h, zero_smul, zero_sub, neg_nonneg] at h2
  exact le_antisymm h2 h1

/-- Triangle inequality for `orderUnitNorm`. -/
theorem orderUnitNorm_add_le (he : IsOrderUnit e) (x y : X) :
    orderUnitNorm e (x + y) ≤ orderUnitNorm e x + orderUnitNorm e y := by
  refine (orderUnitNorm_le_iff he
    (add_nonneg (orderUnitNorm_nonneg he x) (orderUnitNorm_nonneg he y))).mpr ⟨?_, ?_⟩
  · have hEq : (orderUnitNorm e x + orderUnitNorm e y) • e + (x + y) =
        (orderUnitNorm e x • e + x) + (orderUnitNorm e y • e + y) := by rw [add_smul]; abel
    exact hEq ▸ add_nonneg (add_nonneg_orderUnitNorm_smul he x)
      (add_nonneg_orderUnitNorm_smul he y)
  · have hEq : (orderUnitNorm e x + orderUnitNorm e y) • e - (x + y) =
        (orderUnitNorm e x • e - x) + (orderUnitNorm e y • e - y) := by rw [add_smul]; abel
    exact hEq ▸ add_nonneg (sub_nonneg_orderUnitNorm_smul he x)
      (sub_nonneg_orderUnitNorm_smul he y)

private lemma orderUnitNorm_smul_le_of_pos (he : IsOrderUnit e) {c : ℝ} (hc : 0 < c) (x : X) :
    orderUnitNorm e (c • x) ≤ c * orderUnitNorm e x := by
  refine (orderUnitNorm_le_iff he (mul_nonneg hc.le (orderUnitNorm_nonneg he x))).mpr ⟨?_, ?_⟩
  · rw [mul_smul, ← smul_add]; exact smul_nonneg hc.le (add_nonneg_orderUnitNorm_smul he x)
  · rw [mul_smul, ← smul_sub]; exact smul_nonneg hc.le (sub_nonneg_orderUnitNorm_smul he x)

/-- Absolute scalar homogeneity of `orderUnitNorm`. -/
theorem orderUnitNorm_smul (he : IsOrderUnit e) (α : ℝ) (x : X) :
    orderUnitNorm e (α • x) = |α| * orderUnitNorm e x := by
  rcases lt_trichotomy α 0 with hneg | rfl | hpos
  · have hpos' : 0 < -α := neg_pos.mpr hneg
    have h1 := orderUnitNorm_smul_le_of_pos he hpos' x
    have h2 := orderUnitNorm_smul_le_of_pos he (inv_pos.mpr hpos') ((-α) • x)
    rw [inv_smul_smul₀ hpos'.ne'] at h2
    have hEq : orderUnitNorm e ((-α) • x) = (-α) * orderUnitNorm e x :=
      le_antisymm h1 ((le_inv_mul_iff₀ hpos').mp h2)
    rw [abs_of_neg hneg, ← hEq, neg_smul, orderUnitNorm_neg]
  · simp [orderUnitNorm_zero he]
  · have h1 := orderUnitNorm_smul_le_of_pos he hpos x
    have h2 := orderUnitNorm_smul_le_of_pos he (inv_pos.mpr hpos) (α • x)
    rw [inv_smul_smul₀ hpos.ne'] at h2
    rw [abs_of_pos hpos]
    exact le_antisymm h1 ((le_inv_mul_iff₀ hpos).mp h2)

/-- Normalization of `orderUnitNorm` at `e` in a nontrivial space. -/
theorem orderUnitNorm_self [Nontrivial X] (he : IsOrderUnit e) : orderUnitNorm e e = 1 := by
  refine le_antisymm ((orderUnitNorm_le_iff he zero_le_one).mpr ⟨?_, by simp⟩) ?_
  · rw [one_smul, ← two_smul ℝ e]; exact smul_nonneg zero_le_two he.nonneg
  · exact he.le_of_smul_le_smul (by simpa using sub_nonneg.mp (sub_nonneg_orderUnitNorm_smul he e))

end OrderedProps

end OrderUnitNorm

/-! ### Canonical Normed Space Carrier Equipped with the Order-Unit Norm -/

/-- Lightweight wrapper equipping an ordered real vector space `X` with the norm determined by a
distinguished element `e : X`. -/
@[ext]
structure WithOrderUnitNorm (X : Type*) (e : X) where
  /-- Underlying vector in `X`. -/
  ofNorm : X

namespace WithOrderUnitNorm

section AlgebraAndOrder

variable {X : Type*} {e : X}

/-- Wrap `x : X` into `WithOrderUnitNorm X e`. -/
def toNorm (e x : X) : WithOrderUnitNorm X e := ⟨x⟩

@[simp] lemma ofNorm_toNorm (e x : X) : (toNorm e x).ofNorm = x := rfl
@[simp] lemma toNorm_ofNorm (x : WithOrderUnitNorm X e) : toNorm e x.ofNorm = x := rfl

instance [AddCommGroup X] : AddCommGroup (WithOrderUnitNorm X e) where
  zero := ⟨0⟩
  add x y := ⟨x.ofNorm + y.ofNorm⟩
  neg x := ⟨-x.ofNorm⟩
  sub x y := ⟨x.ofNorm - y.ofNorm⟩
  nsmul n x := ⟨n • x.ofNorm⟩
  zsmul n x := ⟨n • x.ofNorm⟩
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  nsmul_zero _ := by ext; exact zero_nsmul _
  nsmul_succ _ _ := by ext; exact succ_nsmul _ _
  zsmul_zero' _ := by ext; exact zero_zsmul _
  zsmul_succ' _ _ := by ext; exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := by ext; exact SubNegMonoid.zsmul_neg' _ _
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  add_comm _ _ := by ext; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _

@[simp] lemma ofNorm_zero [AddCommGroup X] : (0 : WithOrderUnitNorm X e).ofNorm = 0 := rfl
@[simp] lemma ofNorm_add [AddCommGroup X] (x y : WithOrderUnitNorm X e) :
    (x + y).ofNorm = x.ofNorm + y.ofNorm := rfl
@[simp] lemma ofNorm_neg [AddCommGroup X] (x : WithOrderUnitNorm X e) :
    (-x).ofNorm = -x.ofNorm := rfl
@[simp] lemma ofNorm_sub [AddCommGroup X] (x y : WithOrderUnitNorm X e) :
    (x - y).ofNorm = x.ofNorm - y.ofNorm := rfl

instance [AddCommGroup X] [Module ℝ X] : Module ℝ (WithOrderUnitNorm X e) where
  smul r x := ⟨r • x.ofNorm⟩
  one_smul _ := by ext; exact one_smul ℝ _
  mul_smul _ _ _ := by ext; exact mul_smul _ _ _
  smul_zero _ := by ext; exact smul_zero _
  smul_add _ _ _ := by ext; exact smul_add _ _ _
  add_smul _ _ _ := by ext; exact add_smul _ _ _
  zero_smul _ := by ext; exact zero_smul ℝ _

@[simp] lemma ofNorm_smul [AddCommGroup X] [Module ℝ X] (r : ℝ) (x : WithOrderUnitNorm X e) :
    (r • x).ofNorm = r • x.ofNorm := rfl

instance [PartialOrder X] : PartialOrder (WithOrderUnitNorm X e) :=
  PartialOrder.lift ofNorm fun _ _ ↦ WithOrderUnitNorm.ext

@[simp, grind =]
lemma ofNorm_le_ofNorm [PartialOrder X] {x y : WithOrderUnitNorm X e} :
    x.ofNorm ≤ y.ofNorm ↔ x ≤ y := Iff.rfl

instance [AddCommGroup X] [PartialOrder X] [IsOrderedAddMonoid X] :
    IsOrderedAddMonoid (WithOrderUnitNorm X e) :=
  Function.Injective.isOrderedAddMonoid ofNorm (fun _ _ ↦ rfl) .rfl

instance [AddCommGroup X] [PartialOrder X] [Module ℝ X] [PosSMulMono ℝ X] :
    PosSMulMono ℝ (WithOrderUnitNorm X e) :=
  PosSMulMono.lift ofNorm .rfl fun _ _ ↦ rfl

instance [AddCommGroup X] [PartialOrder X] [Module ℝ X] [IsArchimedeanCone X] :
    IsArchimedeanCone (WithOrderUnitNorm X e) where
  nonneg_of_forall_pos_smul_add _ _ hy h :=
    IsArchimedeanCone.nonneg_of_forall_pos_smul_add (X := X) hy h

end AlgebraAndOrder

section Normed

variable {X : Type*} [AddCommGroup X] [PartialOrder X] [IsOrderedAddMonoid X]
  [Module ℝ X] [PosSMulMono ℝ X] [IsArchimedeanCone X] {e : X} [Fact (IsOrderUnit e)]

/-- The additive group norm induced by `orderUnitNorm e` on `WithOrderUnitNorm X e`. -/
noncomputable def orderUnitAddGroupNorm : AddGroupNorm (WithOrderUnitNorm X e) where
  toFun x := orderUnitNorm e x.ofNorm
  map_zero' := by exact orderUnitNorm_zero (Fact.out : IsOrderUnit e)
  add_le' x y := by exact orderUnitNorm_add_le (Fact.out : IsOrderUnit e) x.ofNorm y.ofNorm
  neg' x := by exact orderUnitNorm_neg e x.ofNorm
  eq_zero_of_map_eq_zero' x hx := by
    exact WithOrderUnitNorm.ext ((orderUnitNorm_eq_zero_iff (Fact.out : IsOrderUnit e)).mp hx)

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (WithOrderUnitNorm X e) :=
  (orderUnitAddGroupNorm (X := X) (e := e)).toNormedAddCommGroup

@[simp]
lemma norm_def (x : WithOrderUnitNorm X e) : ‖x‖ = orderUnitNorm e x.ofNorm := rfl

instance instNormedSpace : NormedSpace ℝ (WithOrderUnitNorm X e) where
  norm_smul_le r x := by
    rw [norm_def, norm_def, ofNorm_smul, Real.norm_eq_abs,
      orderUnitNorm_smul (Fact.out : IsOrderUnit e)]

end Normed

end WithOrderUnitNorm

/-! ### Order Unit Spaces and Completeness of Dedekind-Complete Order-Unit Lattices -/

section OrderUnitSpace

/-- An ordered real normed space `X` is an *order unit space* with order unit `e` if `e` is an
order unit, the positive cone is Archimedean, and `‖x‖ = orderUnitNorm e x`. -/
class IsOrderUnitSpace (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [PartialOrder X]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X] (e : X) : Prop where
  /-- `e` is an order unit of `X`. -/
  isOrderUnit : IsOrderUnit e
  /-- The positive cone of `X` is Archimedean. -/
  isArchimedean : IsArchimedeanCone X
  /-- Every vector norm equals `orderUnitNorm e`. -/
  norm_eq_orderUnitNorm : ∀ x : X, ‖x‖ = orderUnitNorm e x

theorem isOrderUnitSpace_iff (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] (e : X) :
    IsOrderUnitSpace X e ↔
      IsOrderUnit e ∧ IsArchimedeanCone X ∧ ∀ x : X, ‖x‖ = orderUnitNorm e x :=
  ⟨fun h ↦ ⟨h.isOrderUnit, h.isArchimedean, h.norm_eq_orderUnitNorm⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- `WithOrderUnitNorm X e` canonically forms an `IsOrderUnitSpace` with order unit `toNorm e e`.
-/
instance WithOrderUnitNorm.instIsOrderUnitSpace {X : Type*} [AddCommGroup X] [PartialOrder X]
    [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X] [IsArchimedeanCone X] {e : X}
    [Fact (IsOrderUnit e)] :
    IsOrderUnitSpace (WithOrderUnitNorm X e) (WithOrderUnitNorm.toNorm e e) where
  isOrderUnit := isOrderUnit_iff.mpr fun x ↦
    let ⟨r, hr0, hrx⟩ := isOrderUnit_iff.mp (Fact.out : IsOrderUnit e) x.ofNorm
    ⟨r, hr0, hrx⟩
  isArchimedean := inferInstance
  norm_eq_orderUnitNorm _ := rfl

section GeneralOrderUnitSpace

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [PartialOrder X]
  [IsOrderedAddMonoid X] [PosSMulMono ℝ X]

theorem IsOrderUnitSpace.orderUnit_nonneg (e : X) [IsOrderUnitSpace X e] : 0 ≤ e :=
  (IsOrderUnitSpace.isOrderUnit (X := X) (e := e)).nonneg

/-- In an order unit space `(X, e)`, `0 ≤ ‖x‖ • e + x`. -/
theorem nonneg_norm_smul_add (e : X) [IsOrderUnitSpace X e] (x : X) : 0 ≤ ‖x‖ • e + x := by
  have _ : IsArchimedeanCone X := IsOrderUnitSpace.isArchimedean (e := e)
  rw [IsOrderUnitSpace.norm_eq_orderUnitNorm (e := e) x]
  exact add_nonneg_orderUnitNorm_smul (IsOrderUnitSpace.isOrderUnit (e := e)) x

/-- In an order unit space `(X, e)`, `0 ≤ ‖x‖ • e - x`. -/
theorem nonneg_norm_smul_sub (e : X) [IsOrderUnitSpace X e] (x : X) : 0 ≤ ‖x‖ • e - x := by
  have _ : IsArchimedeanCone X := IsOrderUnitSpace.isArchimedean (e := e)
  rw [IsOrderUnitSpace.norm_eq_orderUnitNorm (e := e) x]
  exact sub_nonneg_orderUnitNorm_smul (IsOrderUnitSpace.isOrderUnit (e := e)) x

/-- Upper bound `x ≤ ‖x‖ • e` in an order unit space. -/
theorem le_norm_smul_orderUnit (e : X) [IsOrderUnitSpace X e] (x : X) : x ≤ ‖x‖ • e :=
  sub_nonneg.mp (nonneg_norm_smul_sub e x)

/-- Lower bound `-‖x‖ • e ≤ x` in an order unit space. -/
theorem neg_norm_smul_orderUnit_le (e : X) [IsOrderUnitSpace X e] (x : X) : -‖x‖ • e ≤ x := by
  simpa [neg_smul] using neg_le_iff_add_nonneg.mpr
    (by simpa [add_comm] using nonneg_norm_smul_add e x)

/-- Two-sided characterization of `‖x‖ ≤ r` (for `0 ≤ r`) in an order unit space. -/
theorem norm_le_iff_of_isOrderUnitSpace (e : X) [IsOrderUnitSpace X e] {x : X} {r : ℝ}
    (hr : 0 ≤ r) : ‖x‖ ≤ r ↔ 0 ≤ r • e + x ∧ 0 ≤ r • e - x := by
  have _ : IsArchimedeanCone X := IsOrderUnitSpace.isArchimedean (e := e)
  rw [IsOrderUnitSpace.norm_eq_orderUnitNorm (e := e) x]
  exact orderUnitNorm_le_iff (IsOrderUnitSpace.isOrderUnit (e := e)) hr

/-- Norm monotonicity on `X⁺` in an order unit space: `0 ≤ x ≤ y` implies `‖x‖ ≤ ‖y‖`. -/
theorem norm_mono_of_nonneg_of_isOrderUnitSpace {e : X} [IsOrderUnitSpace X e] {x y : X}
    (hx : 0 ≤ x) (hxy : x ≤ y) : ‖x‖ ≤ ‖y‖ :=
  (norm_le_iff_of_isOrderUnitSpace e (norm_nonneg y)).mpr
    ⟨add_nonneg (smul_nonneg (norm_nonneg y) (IsOrderUnitSpace.orderUnit_nonneg e)) hx,
     sub_nonneg.mpr (hxy.trans (le_norm_smul_orderUnit e y))⟩

/-- The positive cone `{x : X | 0 ≤ x}` of any order unit space is norm-closed. -/
theorem isClosed_nonneg_of_isOrderUnitSpace (e : X) [IsOrderUnitSpace X e] :
    IsClosed {x : X | 0 ≤ x} := by
  have _ : IsArchimedeanCone X := IsOrderUnitSpace.isArchimedean (e := e)
  have he0 : 0 ≤ e := IsOrderUnitSpace.orderUnit_nonneg e
  refine closure_subset_iff_isClosed.mp fun x hx ↦
    IsArchimedeanCone.nonneg_of_forall_pos_smul_add he0 fun ε hε ↦ ?_
  obtain ⟨z, hz0, hdist⟩ := Metric.mem_closure_iff.mp hx ε hε
  have hsum := add_nonneg (nonneg_norm_smul_add e (x - z)) hz0
  have hEq : ‖x - z‖ • e + (x - z) + z = ‖x - z‖ • e + x := by abel
  have hnorm : ‖x - z‖ ≤ ε := (dist_eq_norm x z ▸ hdist).le
  exact (hEq ▸ hsum).trans (add_le_add_left (smul_le_smul_of_nonneg_right hnorm he0) x)

end GeneralOrderUnitSpace

/-- The real line `ℝ` with order unit `1` is an order unit space. -/
instance instIsOrderUnitSpaceReal : IsOrderUnitSpace ℝ (1 : ℝ) where
  isOrderUnit := isOrderUnit_iff.mpr fun x ↦ ⟨|x|, abs_nonneg x, by simpa using le_abs_self x⟩
  isArchimedean := inferInstance
  norm_eq_orderUnitNorm x := by
    symm
    have he : IsOrderUnit (1 : ℝ) :=
      isOrderUnit_iff.mpr fun y ↦ ⟨|y|, abs_nonneg y, by simpa using le_abs_self y⟩
    refine orderUnitNorm_eq_of_forall_le he (norm_nonneg x) ⟨?_, ?_⟩ fun s _ h1 h2 ↦ ?_
    · rw [Real.norm_eq_abs, smul_eq_mul, mul_one]; linarith [neg_abs_le x]
    · rw [Real.norm_eq_abs, smul_eq_mul, mul_one]; linarith [le_abs_self x]
    · rw [Real.norm_eq_abs]; rw [smul_eq_mul, mul_one] at h1 h2
      exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Finite `Pi` spaces `ι → ℝ` with order unit `1` are order unit spaces under the sup norm. -/
instance instIsOrderUnitSpacePi {ι : Type*} [Fintype ι] :
    IsOrderUnitSpace (ι → ℝ) (1 : ι → ℝ) where
  isOrderUnit := isOrderUnit_iff.mpr fun f ↦ ⟨‖f‖, norm_nonneg f, fun i ↦ by
    simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    exact (le_abs_self (f i)).trans ((Real.norm_eq_abs (f i)).symm.trans_le (norm_le_pi_norm f i))⟩
  isArchimedean := inferInstance
  norm_eq_orderUnitNorm f := by
    symm
    have he : IsOrderUnit (1 : ι → ℝ) := isOrderUnit_iff.mpr fun g ↦ ⟨‖g‖, norm_nonneg g, fun i ↦ by
      simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
      exact (le_abs_self (g i)).trans
        ((Real.norm_eq_abs (g i)).symm.trans_le (norm_le_pi_norm g i))⟩
    refine orderUnitNorm_eq_of_forall_le he (norm_nonneg f) ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      fun s hs h1 h2 ↦ (pi_norm_le_iff_of_nonneg hs).mpr fun i ↦ ?_
    · simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
      linarith [neg_abs_le (f i), Real.norm_eq_abs (f i), norm_le_pi_norm f i]
    · simp only [Pi.zero_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
      linarith [le_abs_self (f i), Real.norm_eq_abs (f i), norm_le_pi_norm f i]
    · have h1i := h1 i; have h2i := h2 i
      simp only [Pi.zero_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply,
        smul_eq_mul, mul_one] at h1i h2i
      rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Every Dedekind-complete vector lattice equipped with an order-unit norm is complete. -/
theorem completeSpace_of_isDedekindComplete_isOrderUnitSpace {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y]
    [VectorLattice.IsDedekindComplete Y] {e : Y} [IsOrderUnitSpace Y e] :
    CompleteSpace Y := by
  have he0 : 0 ≤ e := IsOrderUnitSpace.orderUnit_nonneg e
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff'.mp hu 1 zero_lt_one
  let M : ℝ := (∑ k ∈ Finset.range N₀, ‖u k‖) + ‖u N₀‖ + 1
  have hsum0 : 0 ≤ ∑ k ∈ Finset.range N₀, ‖u k‖ := Finset.sum_nonneg fun k _ ↦ norm_nonneg (u k)
  have hbound : ∀ n : ℕ, ‖u n‖ ≤ M := fun n ↦ by
    rcases lt_or_ge n N₀ with hn | hn
    · have hsum := Finset.single_le_sum (fun k _ ↦ norm_nonneg (u k)) (Finset.mem_range.mpr hn)
      linarith [norm_nonneg (u N₀)]
    · have hd : ‖u n - u N₀‖ < 1 := by simpa [dist_eq_norm] using hN₀ n hn
      linarith [norm_le_insert' (u n) (u N₀)]
  have hhi : ∀ n : ℕ, u n ≤ M • e := fun n ↦
    (le_norm_smul_orderUnit e (u n)).trans (smul_le_smul_of_nonneg_right (hbound n) he0)
  have hlo : ∀ n : ℕ, -M • e ≤ u n := fun n ↦ by
    have hsmul : -(M • e) ≤ -(‖u n‖ • e) :=
      neg_le_neg (smul_le_smul_of_nonneg_right (hbound n) he0)
    have hn := neg_norm_smul_orderUnit_le e (u n)
    simpa [neg_smul] using hsmul.trans (by simpa [neg_smul] using hn)
  let tailSet : ℕ → Set Y := fun k ↦ {z : Y | ∃ n : ℕ, k ≤ n ∧ z = u n}
  have hex_sup : ∀ k : ℕ, ∃ s : Y, IsLUB (tailSet k) s := fun k ↦
    VectorLattice.IsDedekindComplete.exists_isLUB ⟨u k, k, le_rfl, rfl⟩
      ⟨M • e, by rintro _ ⟨n, _, rfl⟩; exact hhi n⟩
  let s : ℕ → Y := fun k ↦ (hex_sup k).choose
  have hs : ∀ k : ℕ, IsLUB (tailSet k) (s k) := fun k ↦ (hex_sup k).choose_spec
  obtain ⟨y, hy⟩ := VectorLattice.exists_isGLB_of_isDedekindComplete (Set.range_nonempty s)
    ⟨-M • e, by rintro _ ⟨k, rfl⟩; exact (hlo k).trans ((hs k).1 ⟨k, le_rfl, rfl⟩)⟩
  refine ⟨y, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) hε2
  refine ⟨N, fun m hm ↦ ?_⟩
  have hmy : ‖u m - y‖ ≤ ε / 2 := by
    refine (norm_le_iff_of_isOrderUnitSpace e hε2.le).mpr ⟨?_, ?_⟩
    · have hsN : s N ≤ (ε / 2) • e + u m := (hs N).2 <| by
        rintro _ ⟨n, hn, rfl⟩
        have hnm : ‖u n - u m‖ ≤ ε / 2 := by simpa [dist_eq_norm] using (hN n hn m hm).le
        have hle := (le_norm_smul_orderUnit e (u n - u m)).trans
          (smul_le_smul_of_nonneg_right hnm he0)
        simpa [add_comm] using sub_le_iff_le_add.mp hle
      have hEq : (ε / 2) • e + (u m - y) = ((ε / 2) • e + u m) - y := by abel
      exact hEq ▸ sub_nonneg.mpr ((hy.1 ⟨N, rfl⟩).trans hsN)
    · have hle_y : u m - (ε / 2) • e ≤ y := hy.2 <| by
        rintro _ ⟨k, rfl⟩
        let n : ℕ := max k N
        have hmn : ‖u m - u n‖ ≤ ε / 2 :=
          by simpa [dist_eq_norm] using (hN m hm n (le_max_right k N)).le
        have hsub := (le_norm_smul_orderUnit e (u m - u n)).trans
          (smul_le_smul_of_nonneg_right hmn he0)
        have h1 : u m - (ε / 2) • e ≤ u n :=
          sub_le_iff_le_add.mpr (by simpa [add_comm] using sub_le_iff_le_add.mp hsub)
        exact h1.trans ((hs k).1 ⟨n, le_max_left k N, rfl⟩)
      have hEq : (ε / 2) • e - (u m - y) = y - (u m - (ε / 2) • e) := by abel
      exact hEq ▸ sub_nonneg.mpr hle_y
  rw [dist_eq_norm]; linarith

end OrderUnitSpace

/-! ### Ordered Normed Spaces and $AM$-Spaces -/

section OrderedNormedAndAMSpaces

/-- A real normed ordered vector space is an *ordered normed space* if its positive cone is
norm-closed and the norm is monotone on `X⁺` (`0 ≤ x ≤ y → ‖x‖ ≤ ‖y‖`). -/
class IsOrderedNormedSpace (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [PartialOrder X]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X] : Prop where
  /-- Norm-closedness of `{x : X | 0 ≤ x}`. -/
  isClosed_nonneg : IsClosed {x : X | 0 ≤ x}
  /-- Monotonicity of the norm on nonnegative vectors. -/
  norm_mono_of_nonneg : ∀ ⦃x y : X⦄, 0 ≤ x → x ≤ y → ‖x‖ ≤ ‖y‖

@[simp, grind =]
theorem isOrderedNormedSpace_iff (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] :
    IsOrderedNormedSpace X ↔
      IsClosed {x : X | 0 ≤ x} ∧ ∀ ⦃x y : X⦄, 0 ≤ x → x ≤ y → ‖x‖ ≤ ‖y‖ :=
  ⟨fun h ↦ ⟨h.isClosed_nonneg, h.norm_mono_of_nonneg⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Every ordered normed space carries an `OrderClosedTopology`. -/
theorem IsOrderedNormedSpace.orderClosedTopology (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    [IsOrderedNormedSpace X] : OrderClosedTopology X :=
  orderClosedTopology_iff_isClosed_nonneg.mpr IsOrderedNormedSpace.isClosed_nonneg

/-- Every ordered normed space has an Archimedean positive cone. -/
instance IsOrderedNormedSpace.instIsArchimedeanCone (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    [IsOrderedNormedSpace X] : IsArchimedeanCone X :=
  IsArchimedeanCone.of_isClosed_nonneg IsOrderedNormedSpace.isClosed_nonneg

/-- Every order unit space is an ordered normed space. -/
theorem IsOrderUnitSpace.isOrderedNormedSpace {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] (e : X)
    [IsOrderUnitSpace X e] : IsOrderedNormedSpace X where
  isClosed_nonneg := isClosed_nonneg_of_isOrderUnitSpace e
  norm_mono_of_nonneg _ _ hx hxy := norm_mono_of_nonneg_of_isOrderUnitSpace (e := e) hx hxy

/-- Every normed Riesz space with a solid norm is an ordered normed space. -/
theorem IsOrderedNormedSpace.of_hasSolidNorm (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y] :
    IsOrderedNormedSpace Y where
  isClosed_nonneg := by
    refine closure_subset_iff_isClosed.mp fun x hx ↦ negPart_eq_zero.mp <|
      norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _))
    rw [zero_add]
    obtain ⟨z, hz0, hdist⟩ := Metric.mem_closure_iff.mp hx ε hε
    have hle : |x⁻| ≤ |x - z| := by
      rw [abs_of_nonneg (negPart_nonneg x)]
      refine sup_le ?_ (abs_nonneg (x - z))
      have hsub : -x ≤ z - x := by simpa [sub_eq_add_neg] using add_le_add_left hz0 (-x)
      exact hsub.trans ((le_abs_self (z - x)).trans_eq (abs_sub_comm z x))
    exact (HasSolidNorm.solid hle).trans (dist_eq_norm x z ▸ hdist).le
  norm_mono_of_nonneg _ _ hx hxy := norm_le_norm_of_nonneg_of_le hx hxy

instance instIsOrderedNormedSpaceReal : IsOrderedNormedSpace ℝ :=
  IsOrderUnitSpace.isOrderedNormedSpace (1 : ℝ)

instance instIsOrderedNormedSpacePi {ι : Type*} [Fintype ι] : IsOrderedNormedSpace (ι → ℝ) :=
  IsOrderUnitSpace.isOrderedNormedSpace (1 : ι → ℝ)

/-- A real normed vector lattice `X` is an *$AM$-space* if it is norm-complete, has a solid
lattice norm, and satisfies `‖x ⊔ y‖ = max ‖x‖ ‖y‖` on `X⁺`. -/
class IsAMSpace (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X] : Prop
    extends CompleteSpace X, HasSolidNorm X, HasAMNorm X

theorem isAMSpace_iff (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X] :
    IsAMSpace X ↔ CompleteSpace X ∧ HasSolidNorm X ∧ HasAMNorm X :=
  ⟨fun h ↦ ⟨h.toCompleteSpace, h.toHasSolidNorm, h.toHasAMNorm⟩, fun ⟨_, _, _⟩ ↦ ⟨⟩⟩

/-- Every order-unit vector lattice has a solid norm. -/
theorem hasSolidNorm_of_isOrderUnitSpace {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] (e : Y) [IsOrderUnitSpace Y e] :
    HasSolidNorm Y where
  solid x y hxy := by
    have hydom : |y| ≤ ‖y‖ • e := sup_le (le_norm_smul_orderUnit e y)
      (neg_le.mp (by simpa [neg_smul] using neg_norm_smul_orderUnit_le e y))
    have hxdom : |x| ≤ ‖y‖ • e := hxy.trans hydom
    refine (norm_le_iff_of_isOrderUnitSpace e (norm_nonneg y)).mpr
      ⟨by simpa [add_comm] using neg_le_iff_add_nonneg'.mp ((neg_le_abs x).trans hxdom),
       sub_nonneg.mpr ((le_abs_self x).trans hxdom)⟩

/-- Every order-unit vector lattice satisfies `HasAMNorm`. -/
theorem hasAMNorm_of_isOrderUnitSpace {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] (e : Y) [IsOrderUnitSpace Y e] :
    HasAMNorm Y where
  norm_sup_eq_max x y hx hy := by
    have he0 : 0 ≤ e := IsOrderUnitSpace.orderUnit_nonneg e
    refine le_antisymm ?_
      (max_le (norm_mono_of_nonneg_of_isOrderUnitSpace (e := e) hx le_sup_left)
        (norm_mono_of_nonneg_of_isOrderUnitSpace (e := e) hy le_sup_right))
    have hrm : 0 ≤ max ‖x‖ ‖y‖ := le_max_of_le_left (norm_nonneg x)
    refine (norm_le_iff_of_isOrderUnitSpace e hrm).mpr
      ⟨add_nonneg (smul_nonneg hrm he0) (hx.trans le_sup_left), sub_nonneg.mpr (sup_le ?_ ?_)⟩
    · exact (le_norm_smul_orderUnit e x).trans
        (smul_le_smul_of_nonneg_right (le_max_left ‖x‖ ‖y‖) he0)
    · exact (le_norm_smul_orderUnit e y).trans
        (smul_le_smul_of_nonneg_right (le_max_right ‖x‖ ‖y‖) he0)

/-- Every norm-complete order-unit vector lattice is an $AM$-space. -/
theorem isAMSpace_of_isOrderUnitSpace_completeSpace {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [CompleteSpace Y]
    (e : Y) [IsOrderUnitSpace Y e] : IsAMSpace Y :=
  let _ : HasSolidNorm Y := hasSolidNorm_of_isOrderUnitSpace e
  let _ : HasAMNorm Y := hasAMNorm_of_isOrderUnitSpace e
  ⟨⟩

/-- Every Dedekind-complete order-unit vector lattice is automatically an $AM$-space. -/
theorem isAMSpace_of_isDedekindComplete_isOrderUnitSpace {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y]
    [VectorLattice.IsDedekindComplete Y] (e : Y) [IsOrderUnitSpace Y e] : IsAMSpace Y :=
  let _ : CompleteSpace Y := completeSpace_of_isDedekindComplete_isOrderUnitSpace (e := e)
  isAMSpace_of_isOrderUnitSpace_completeSpace e

instance instIsAMSpaceReal : IsAMSpace ℝ := ⟨⟩
instance instIsAMSpacePi {ι : Type*} [Fintype ι] : IsAMSpace (ι → ℝ) := ⟨⟩

end OrderedNormedAndAMSpaces

/-! ### Karn's Absolutely Ordered Spaces -/

section AbsolutelyOrderedSpace

/-- Notation typeclass equipping a type `X` with a modulus map `Abs.abs : X → X`, extending `|·|`
to non-lattice ordered spaces (such as general absolutely ordered spaces). -/
class Abs (X : Type*) where
  /-- Modulus of an element of `X`. -/
  abs : X → X

/-- Every lattice-ordered group canonically carries `Abs` via the lattice modulus `x ⊔ -x`. -/
instance instAbsOfLatticeAddGroup {Y : Type*} [Lattice Y] [AddGroup Y] : Abs Y where
  abs := _root_.abs

@[simp]
lemma Abs.abs_eq_abs {Y : Type*} [Lattice Y] [AddGroup Y] (y : Y) :
    Abs.abs y = _root_.abs y := rfl

/-- Scoped `|x|` notation backed by `Abs.abs` (definitionally `_root_.abs` on lattices). -/
scoped notation:max (priority := high) "|" a "|" => Papers.arxiv_2302_11811.Abs.abs a

/-- Karn's *absolutely ordered space*: a real ordered vector space `X` equipped with a modulus map
`|·| : X → X` taking values in `X⁺` and satisfying identity on `X⁺`, two-sided domination
`0 ≤ |x| ± x`, absolute homogeneity, and hereditary/additive stability of algebraic
orthogonality `|x - y| = x + y`. -/
class AbsolutelyOrderedSpace (X : Type*) [AddCommGroup X] [PartialOrder X]
    [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X] [Abs X] : Prop where
  /-- Values of `|·|` lie in `X⁺`. -/
  abs_nonneg : ∀ x : X, 0 ≤ |x|
  /-- `|x| = x` for every `x ∈ X⁺`. -/
  abs_of_nonneg : ∀ ⦃x : X⦄, 0 ≤ x → |x| = x
  /-- `0 ≤ |x| + x` for every `x : X`. -/
  abs_add_self_nonneg : ∀ x : X, 0 ≤ |x| + x
  /-- `0 ≤ |x| - x` for every `x : X`. -/
  abs_sub_self_nonneg : ∀ x : X, 0 ≤ |x| - x
  /-- Absolute real scalar homogeneity `|α • x| = |α| • |x|`. -/
  abs_smul : ∀ (α : ℝ) (x : X), |α • x| = |α| • |x|
  /-- Order-hereditary stability of algebraic orthogonality. -/
  orth_mono : ∀ ⦃x y z : X⦄, |x - y| = x + y → 0 ≤ z → z ≤ y → |x - z| = x + z
  /-- Additive modulus stability of algebraic orthogonality. -/
  orth_abs_add : ∀ ⦃x y z : X⦄, |x - y| = x + y → |x - z| = x + z →
    |x - (|y + z|)| = x + |y + z|
  /-- Subtractive modulus stability of algebraic orthogonality. -/
  orth_abs_sub : ∀ ⦃x y z : X⦄, |x - y| = x + y → |x - z| = x + z →
    |x - (|y - z|)| = x + |y - z|

section BasicAPI

variable {X : Type*} [AddCommGroup X] [PartialOrder X] [IsOrderedAddMonoid X]
  [Module ℝ X] [PosSMulMono ℝ X] [Abs X] [AbsolutelyOrderedSpace X]

@[simp]
theorem abs_zero_aos : |(0 : X)| = 0 := AbsolutelyOrderedSpace.abs_of_nonneg le_rfl

theorem abs_neg_aos (x : X) : |-x| = |x| := by
  calc |-x| = |(-1 : ℝ) • x| := by rw [neg_one_smul]
    _ = |-1| • |x| := AbsolutelyOrderedSpace.abs_smul (-1) x
    _ = |x| := by simp

theorem abs_sub_comm_aos (x y : X) : |x - y| = |y - x| := by
  rw [← neg_sub y x, abs_neg_aos]

theorem self_le_abs_aos (x : X) : x ≤ |x| :=
  sub_nonneg.mp (AbsolutelyOrderedSpace.abs_sub_self_nonneg x)

theorem neg_le_abs_aos (x : X) : -x ≤ |x| := by
  simpa [abs_neg_aos] using self_le_abs_aos (-x)

theorem abs_of_nonpos_aos {x : X} (hx : x ≤ 0) : |x| = -x := by
  rw [← abs_neg_aos, AbsolutelyOrderedSpace.abs_of_nonneg (neg_nonneg.mpr hx)]

@[simp]
theorem abs_abs_aos (x : X) : |(|x|)| = |x| :=
  AbsolutelyOrderedSpace.abs_of_nonneg (AbsolutelyOrderedSpace.abs_nonneg x)

theorem abs_eq_zero_iff_aos {x : X} : |x| = 0 ↔ x = 0 :=
  ⟨fun h ↦ le_antisymm (h ▸ self_le_abs_aos x) (neg_nonpos.mp (h ▸ neg_le_abs_aos x)),
   by rintro rfl; exact abs_zero_aos⟩

/-- If `|x - y| = x + y` in an absolutely ordered space, then both `x` and `y` lie in `X⁺`. -/
theorem nonneg_of_orth_aos {x y : X} (h : |x - y| = x + y) : 0 ≤ x ∧ 0 ≤ y := by
  have hx : 0 ≤ (2 : ℝ) • x := by
    have h1 := AbsolutelyOrderedSpace.abs_add_self_nonneg (x - y)
    have hEq : |x - y| + (x - y) = (2 : ℝ) • x := by rw [h, two_smul]; abel
    rwa [hEq] at h1
  have hy : 0 ≤ (2 : ℝ) • y := by
    have h2 := AbsolutelyOrderedSpace.abs_sub_self_nonneg (x - y)
    have hEq : |x - y| - (x - y) = (2 : ℝ) • y := by rw [h, two_smul]; abel
    rwa [hEq] at h2
  exact ⟨by simpa [inv_smul_smul₀ (two_ne_zero' ℝ)] using
      smul_nonneg (inv_nonneg.mpr (zero_le_two : (0 : ℝ) ≤ 2)) hx,
    by simpa [inv_smul_smul₀ (two_ne_zero' ℝ)] using
      smul_nonneg (inv_nonneg.mpr (zero_le_two : (0 : ℝ) ≤ 2)) hy⟩

end BasicAPI

private lemma lattice_abs_sub_eq_add_iff_inf_eq_zero {Y : Type*} [AddCommGroup Y] [Lattice Y]
    [IsOrderedAddMonoid Y] [Module ℝ Y] {x y : Y} :
    |x - y| = x + y ↔ x ⊓ y = 0 := by
  simp only [Abs.abs_eq_abs]
  have hident : (2 : ℝ) • (x ⊓ y) = x + y - _root_.abs (x - y) := by
    rw [two_smul, ← two_nsmul, two_nsmul_inf_eq_add_sub_abs_sub, abs_sub_comm y x]
  refine ⟨fun h ↦ ?_, fun h ↦ (sub_eq_zero.mp (by rw [← hident, h, smul_zero])).symm⟩
  have h0 : (2 : ℝ) • (x ⊓ y) = 0 := by rw [hident, h, sub_self]
  simpa [inv_smul_smul₀ (two_ne_zero' ℝ)] using congrArg ((2 : ℝ)⁻¹ • ·) h0

private lemma lattice_inf_add_eq_zero {Y : Type*} [AddCommGroup Y] [Lattice Y]
    [IsOrderedAddMonoid Y] {x y z : Y} (hxy : x ⊓ y = 0) (hxz : x ⊓ z = 0) :
    x ⊓ (y + z) = 0 := by
  have hx0 : 0 ≤ x := hxy ▸ inf_le_left
  have hy0 : 0 ≤ y := hxy ▸ inf_le_right
  have hz0 : 0 ≤ z := hxz ▸ inf_le_right
  have hsub : x ⊓ (y + z) - z ≤ x ⊓ y :=
    le_inf ((sub_le_sub_right inf_le_left z).trans (sub_le_self x hz0))
      (sub_le_iff_le_add.mpr inf_le_right)
  exact le_antisymm (hxz ▸ le_inf inf_le_left (sub_nonpos.mp (hxy ▸ hsub)))
    (le_inf hx0 (add_nonneg hy0 hz0))

/-- Every real vector lattice canonically forms an `AbsolutelyOrderedSpace`. -/
instance instAbsolutelyOrderedSpaceOfLattice {Y : Type*} [AddCommGroup Y] [Lattice Y]
    [IsOrderedAddMonoid Y] [Module ℝ Y] [PosSMulMono ℝ Y] :
    AbsolutelyOrderedSpace Y where
  abs_nonneg := abs_nonneg
  abs_of_nonneg _ hx := abs_of_nonneg hx
  abs_add_self_nonneg x := by simpa [add_comm] using neg_le_iff_add_nonneg.mp (neg_le_abs x)
  abs_sub_self_nonneg x := sub_nonneg.mpr (le_abs_self x)
  abs_smul := VectorLattice.abs_smul
  orth_mono _ _ _ hxy hz0 hzy := by
    have hinf := lattice_abs_sub_eq_add_iff_inf_eq_zero.mp hxy
    exact lattice_abs_sub_eq_add_iff_inf_eq_zero.mpr <|
      le_antisymm ((inf_le_inf_left _ hzy).trans_eq hinf) (le_inf (hinf ▸ inf_le_left) hz0)
  orth_abs_add x y z hxy hxz := by
    have h1 := lattice_abs_sub_eq_add_iff_inf_eq_zero.mp hxy
    have h2 := lattice_abs_sub_eq_add_iff_inf_eq_zero.mp hxz
    have hdom : |y + z| ≤ y + z := by
      simpa [abs_of_nonneg (h1 ▸ inf_le_right), abs_of_nonneg (h2 ▸ inf_le_right)] using
        abs_add_le y z
    exact lattice_abs_sub_eq_add_iff_inf_eq_zero.mpr <|
      le_antisymm ((inf_le_inf_left x hdom).trans_eq (lattice_inf_add_eq_zero h1 h2))
        (le_inf (h1 ▸ inf_le_left) (abs_nonneg _))
  orth_abs_sub x y z hxy hxz := by
    have h1 := lattice_abs_sub_eq_add_iff_inf_eq_zero.mp hxy
    have h2 := lattice_abs_sub_eq_add_iff_inf_eq_zero.mp hxz
    have hdom : |y - z| ≤ y + z := by
      simpa [sub_eq_add_neg, abs_neg, abs_of_nonneg (h1 ▸ inf_le_right),
        abs_of_nonneg (h2 ▸ inf_le_right)] using abs_add_le y (-z)
    exact lattice_abs_sub_eq_add_iff_inf_eq_zero.mpr <|
      le_antisymm ((inf_le_inf_left x hdom).trans_eq (lattice_inf_add_eq_zero h1 h2))
        (le_inf (h1 ▸ inf_le_left) (abs_nonneg _))

end AbsolutelyOrderedSpace

/-! ### Binary Operation $y \dot{\vee} z$ and Lattice/Triangle Equivalence -/

section DotSupAndEquivalences

/-- The binary operation $y \dot{\vee} z := \frac{1}{2}(y + z + |y - z|)$ on a real vector space
with modulus. -/
noncomputable def dotSup {X : Type*} [AddCommGroup X] [Module ℝ X] [Abs X] (y z : X) : X :=
  (2 : ℝ)⁻¹ • (y + z + |y - z|)

lemma dotSup_def {X : Type*} [AddCommGroup X] [Module ℝ X] [Abs X] (y z : X) :
    dotSup y z = (2 : ℝ)⁻¹ • (y + z + |y - z|) := rfl

private lemma pair_upperBounds_iff {α : Type*} [Preorder α] {a b c : α} :
    c ∈ upperBounds {a, b} ↔ a ≤ c ∧ b ≤ c := by
  simp [upperBounds]

section AOSCalculus

variable {X : Type*} [AddCommGroup X] [PartialOrder X] [IsOrderedAddMonoid X]
  [Module ℝ X] [PosSMulMono ℝ X] [Abs X] [AbsolutelyOrderedSpace X]

theorem dotSup_comm (y z : X) : dotSup y z = dotSup z y := by
  rw [dotSup_def, dotSup_def, add_comm y z, abs_sub_comm_aos]

@[simp]
theorem dotSup_idem (y : X) : dotSup y y = y := by
  rw [dotSup_def, sub_self, abs_zero_aos, add_zero, ← two_smul ℝ y,
    inv_smul_smul₀ (two_ne_zero' ℝ)]

@[simp]
theorem dotSup_self_neg (y : X) : dotSup y (-y) = |y| := by
  have hsub : y - -y = (2 : ℝ) • y := by rw [two_smul]; abel
  rw [dotSup_def, add_neg_cancel, zero_add, hsub, AbsolutelyOrderedSpace.abs_smul,
    Abs.abs_eq_abs, abs_of_pos (zero_lt_two : (0 : ℝ) < 2), inv_smul_smul₀ (two_ne_zero' ℝ)]

theorem le_dotSup_left (y z : X) : y ≤ dotSup y z := by
  refine sub_nonneg.mp ?_
  have hEq : dotSup y z - y = (2 : ℝ)⁻¹ • (|y - z| - (y - z)) := by
    rw [dotSup_def, sub_eq_iff_eq_add]
    calc (2 : ℝ)⁻¹ • (y + z + |y - z|)
      _ = (2 : ℝ)⁻¹ • ((|y - z| - (y - z)) + (2 : ℝ) • y) := by
          congr 1; rw [two_smul]; abel
      _ = (2 : ℝ)⁻¹ • (|y - z| - (y - z)) + y := by
          rw [smul_add, inv_smul_smul₀ (two_ne_zero' ℝ)]
  exact hEq ▸ smul_nonneg (inv_nonneg.mpr (zero_le_two : (0 : ℝ) ≤ 2))
    (AbsolutelyOrderedSpace.abs_sub_self_nonneg (y - z))

theorem le_dotSup_right (y z : X) : z ≤ dotSup y z := dotSup_comm y z ▸ le_dotSup_left z y

theorem dotSup_eq_right_iff_le {y z : X} : dotSup y z = z ↔ y ≤ z := by
  refine ⟨fun h ↦ h ▸ le_dotSup_left y z, fun hyz ↦ ?_⟩
  rw [dotSup_def, abs_sub_comm_aos, AbsolutelyOrderedSpace.abs_of_nonneg (sub_nonneg.mpr hyz)]
  have hEq : y + z + (z - y) = (2 : ℝ) • z := by rw [two_smul]; abel
  rw [hEq, inv_smul_smul₀ (two_ne_zero' ℝ)]

theorem dotSup_eq_left_iff_le {y z : X} : dotSup y z = y ↔ z ≤ y := by
  rw [dotSup_comm, dotSup_eq_right_iff_le]

private lemma dotSup_assoc_of_forall_isLUB (h1 : ∀ y z : X, IsLUB {y, z} (dotSup y z)) :
    ∀ x y z : X, dotSup (dotSup x y) z = dotSup x (dotSup y z) := fun x y z ↦
  le_antisymm
    ((h1 (dotSup x y) z).2 <| pair_upperBounds_iff.mpr
      ⟨(h1 x y).2 <| pair_upperBounds_iff.mpr
        ⟨le_dotSup_left x _, (le_dotSup_left y z).trans (le_dotSup_right x _)⟩,
       (le_dotSup_right y z).trans (le_dotSup_right x _)⟩)
    ((h1 x (dotSup y z)).2 <| pair_upperBounds_iff.mpr
      ⟨(le_dotSup_left x y).trans (le_dotSup_left _ z),
       (h1 y z).2 <| pair_upperBounds_iff.mpr
        ⟨(le_dotSup_right x y).trans (le_dotSup_left _ z), le_dotSup_right _ z⟩⟩)

private lemma forall_isLUB_of_dotSup_assoc
    (h2 : ∀ x y z : X, dotSup (dotSup x y) z = dotSup x (dotSup y z)) :
    ∀ y z : X, IsLUB {y, z} (dotSup y z) := fun y z ↦
  ⟨pair_upperBounds_iff.mpr ⟨le_dotSup_left y z, le_dotSup_right y z⟩, fun w hw ↦
    let ⟨hyw, hzw⟩ := pair_upperBounds_iff.mp hw
    dotSup_eq_right_iff_le.mp <| by
      rw [h2 y z w, dotSup_eq_right_iff_le.mpr hzw, dotSup_eq_right_iff_le.mpr hyw]⟩

private lemma forall_abs_le_of_forall_isLUB (h1 : ∀ y z : X, IsLUB {y, z} (dotSup y z)) :
    ∀ x y : X, y ≤ x → -y ≤ x → |y| ≤ x := fun x y hy hny ↦ by
  rw [← dotSup_self_neg y]
  exact (h1 y (-y)).2 (pair_upperBounds_iff.mpr ⟨hy, hny⟩)

private lemma forall_abs_add_le_of_forall_abs_le (h3 : ∀ x y : X, y ≤ x → -y ≤ x → |y| ≤ x) :
    ∀ y z : X, |y + z| ≤ |y| + |z| := fun y z ↦
  h3 (|y| + |z|) (y + z) (add_le_add (self_le_abs_aos y) (self_le_abs_aos z))
    (neg_add y z ▸ add_le_add (neg_le_abs_aos y) (neg_le_abs_aos z))

private lemma forall_abs_le_of_forall_abs_add_le (h4 : ∀ y z : X, |y + z| ≤ |y| + |z|) :
    ∀ x y : X, y ≤ x → -y ≤ x → |y| ≤ x := by
  intro x y hy hny
  have hxy1 : |x + y| = x + y :=
    AbsolutelyOrderedSpace.abs_of_nonneg (by simpa [add_comm] using neg_le_iff_add_nonneg.mp hny)
  have hxy2 : |y - x| = x - y := by
    rw [abs_sub_comm_aos, AbsolutelyOrderedSpace.abs_of_nonneg (sub_nonneg.mpr hy)]
  have h2y : (2 : ℝ) • |y| ≤ (2 : ℝ) • x := by
    have hsplit : (2 : ℝ) • y = (x + y) + (y - x) := by rw [two_smul]; abel
    have hsum : (x + y) + (x - y) = (2 : ℝ) • x := by rw [two_smul]; abel
    calc (2 : ℝ) • |y|
      _ = |(2 : ℝ) • y| := by
          rw [AbsolutelyOrderedSpace.abs_smul, Abs.abs_eq_abs, abs_of_pos zero_lt_two]
      _ = |(x + y) + (y - x)| := by rw [hsplit]
      _ ≤ |x + y| + |y - x| := h4 (x + y) (y - x)
      _ = (2 : ℝ) • x := by rw [hxy1, hxy2, hsum]
  simpa [inv_smul_smul₀ (two_ne_zero' ℝ)] using
    smul_le_smul_of_nonneg_left h2y (inv_nonneg.mpr (zero_le_two : (0 : ℝ) ≤ 2))

private lemma forall_isLUB_of_forall_abs_le (h3 : ∀ x y : X, y ≤ x → -y ≤ x → |y| ≤ x) :
    ∀ y z : X, IsLUB {y, z} (dotSup y z) := by
  intro y z
  refine ⟨pair_upperBounds_iff.mpr ⟨le_dotSup_left y z, le_dotSup_right y z⟩, fun w hw ↦ ?_⟩
  obtain ⟨hyw, hzw⟩ := pair_upperBounds_iff.mp hw
  have h1 : y - z ≤ (2 : ℝ) • w - (y + z) := sub_nonneg.mp <| by
    have hEq : (2 : ℝ) • w - (y + z) - (y - z) = (w - y) + (w - y) := by rw [two_smul]; abel
    exact hEq ▸ add_nonneg (sub_nonneg.mpr hyw) (sub_nonneg.mpr hyw)
  have h2 : -(y - z) ≤ (2 : ℝ) • w - (y + z) := sub_nonneg.mp <| by
    have hEq : (2 : ℝ) • w - (y + z) - -(y - z) = (w - z) + (w - z) := by rw [two_smul]; abel
    exact hEq ▸ add_nonneg (sub_nonneg.mpr hzw) (sub_nonneg.mpr hzw)
  have habs := h3 ((2 : ℝ) • w - (y + z)) (y - z) h1 h2
  have hsum : y + z + |y - z| ≤ (2 : ℝ) • w := by simpa [add_comm] using le_sub_iff_add_le.mp habs
  simpa [dotSup_def, inv_smul_smul₀ (two_ne_zero' ℝ)] using
    smul_le_smul_of_nonneg_left hsum (inv_nonneg.mpr (zero_le_two : (0 : ℝ) ≤ 2))

/-- Equivalence `(1) ↔ (2)`: `dotSup` computes binary least upper bounds iff it is associative. -/
theorem forall_isLUB_dotSup_iff_assoc :
    (∀ y z : X, IsLUB {y, z} (dotSup y z)) ↔
      (∀ x y z : X, dotSup (dotSup x y) z = dotSup x (dotSup y z)) :=
  ⟨dotSup_assoc_of_forall_isLUB, forall_isLUB_of_dotSup_assoc⟩

/-- Equivalence `(1) ↔ (3)`: `dotSup` computes binary least upper bounds iff `±y ≤ x → |y| ≤ x`. -/
theorem forall_isLUB_dotSup_iff_abs_le :
    (∀ y z : X, IsLUB {y, z} (dotSup y z)) ↔ (∀ x y : X, y ≤ x → -y ≤ x → |y| ≤ x) :=
  ⟨forall_abs_le_of_forall_isLUB, forall_isLUB_of_forall_abs_le⟩

/-- Equivalence `(3) ↔ (4)`: `±y ≤ x → |y| ≤ x` iff `|y + z| ≤ |y| + |z|`. -/
theorem forall_abs_le_iff_abs_add_le :
    (∀ x y : X, y ≤ x → -y ≤ x → |y| ≤ x) ↔ (∀ y z : X, |y + z| ≤ |y| + |z|) :=
  ⟨forall_abs_add_le_of_forall_abs_le, forall_abs_le_of_forall_abs_add_le⟩

/-- Equivalence `(1) ↔ (4)`: `dotSup` computes binary least upper bounds iff the triangle
inequality holds. -/
theorem forall_isLUB_dotSup_iff_abs_add_le :
    (∀ y z : X, IsLUB {y, z} (dotSup y z)) ↔ (∀ y z : X, |y + z| ≤ |y| + |z|) :=
  forall_isLUB_dotSup_iff_abs_le.trans forall_abs_le_iff_abs_add_le

/-- Equivalence `(2) ↔ (3)`: `dotSup` is associative iff `±y ≤ x → |y| ≤ x`. -/
theorem dotSup_assoc_iff_abs_le :
    (∀ x y z : X, dotSup (dotSup x y) z = dotSup x (dotSup y z)) ↔
      (∀ x y : X, y ≤ x → -y ≤ x → |y| ≤ x) :=
  forall_isLUB_dotSup_iff_assoc.symm.trans forall_isLUB_dotSup_iff_abs_le

/-- Equivalence `(2) ↔ (4)`: `dotSup` is associative iff `|y + z| ≤ |y| + |z|`. -/
theorem dotSup_assoc_iff_abs_add_le :
    (∀ x y z : X, dotSup (dotSup x y) z = dotSup x (dotSup y z)) ↔
      (∀ y z : X, |y + z| ≤ |y| + |z|) :=
  forall_isLUB_dotSup_iff_assoc.symm.trans forall_isLUB_dotSup_iff_abs_add_le

/-- Four-way equivalence on an absolutely ordered space between binary LUBs via `dotSup`,
associativity of `dotSup`, `±y ≤ x → |y| ≤ x`, and `|y + z| ≤ |y| + |z|`. -/
theorem dotSup_tfae :
    List.TFAE
      [∀ y z : X, IsLUB {y, z} (dotSup y z),
       ∀ x y z : X, dotSup (dotSup x y) z = dotSup x (dotSup y z),
       ∀ x y : X, y ≤ x → -y ≤ x → |y| ≤ x,
       ∀ y z : X, |y + z| ≤ |y| + |z|] := by
  refine List.tfae_of_forall (b := ∀ y z : X, IsLUB {y, z} (dotSup y z)) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact forall_isLUB_dotSup_iff_assoc.symm
  · exact forall_isLUB_dotSup_iff_abs_le.symm
  · exact forall_isLUB_dotSup_iff_abs_add_le.symm

/-- Reverse triangle inequality `|(|x| - |y|)| ≤ |x - y|` under `|y + z| ≤ |y| + |z|`. -/
theorem abs_abs_sub_abs_le_of_abs_add_le
    (htri : ∀ y z : X, |y + z| ≤ |y| + |z|) (x y : X) :
    |(|x| - |y|)| ≤ |x - y| := by
  refine forall_abs_le_of_forall_abs_add_le htri |x - y| (|x| - |y|) ?_ ?_
  · exact sub_le_iff_le_add.mpr (by simpa [sub_add_cancel] using htri (x - y) y)
  · rw [neg_sub]
    exact sub_le_iff_le_add.mpr
      (by simpa [sub_add_cancel, abs_sub_comm_aos] using htri (y - x) x)

end AOSCalculus

/-- On any real vector lattice, `dotSup y z` coincides with the lattice supremum `y ⊔ z`. -/
theorem dotSup_eq_sup {Y : Type*} [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y]
    [Module ℝ Y] (y z : Y) : dotSup y z = y ⊔ z := by
  have h2 : (2 : ℝ) • (y ⊔ z) = y + z + _root_.abs (y - z) := by
    rw [two_smul, ← two_nsmul, two_nsmul_sup_eq_add_add_abs_sub, abs_sub_comm z y]
  rw [dotSup_def, Abs.abs_eq_abs, ← h2, inv_smul_smul₀ (two_ne_zero' ℝ)]

/-- Reverse triangle inequality `|(|x| - |y|)| ≤ |x - y|` on a lattice-ordered abelian group. -/
theorem abs_abs_sub_abs_le_lattice {Y : Type*} [AddCommGroup Y] [Lattice Y]
    [IsOrderedAddMonoid Y] (x y : Y) : |(|x| - |y|)| ≤ |x - y| :=
  abs_abs_sub_abs_le x y

end DotSupAndEquivalences

/-! ### Orthogonalities, Unique Orthogonal Decomposition, and Absolute Order Unit Spaces -/

section OrthogonalitiesAndAbsoluteOrderUnit

/-- Algebraic orthogonality $x \perp y$ on `X⁺`: `0 ≤ x`, `0 ≤ y`, and `|x - y| = x + y`. -/
def AlgOrth {X : Type*} [AddCommGroup X] [PartialOrder X] [Abs X] (x y : X) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ |x - y| = x + y

lemma algOrth_def {X : Type*} [AddCommGroup X] [PartialOrder X] [Abs X] (x y : X) :
    AlgOrth x y = (0 ≤ x ∧ 0 ≤ y ∧ |x - y| = x + y) := rfl

@[simp, grind =]
lemma algOrth_iff {X : Type*} [AddCommGroup X] [PartialOrder X] [Abs X] {x y : X} :
    AlgOrth x y ↔ 0 ≤ x ∧ 0 ≤ y ∧ |x - y| = x + y := Iff.rfl

/-- Positive part $x^+ := \frac{1}{2}(|x| + x)$ in an absolutely ordered space. -/
noncomputable def aosPosPart {X : Type*} [AddCommGroup X] [Module ℝ X] [Abs X] (x : X) : X :=
  (2 : ℝ)⁻¹ • (|x| + x)

/-- Negative part $x^- := \frac{1}{2}(|x| - x)$ in an absolutely ordered space. -/
noncomputable def aosNegPart {X : Type*} [AddCommGroup X] [Module ℝ X] [Abs X] (x : X) : X :=
  (2 : ℝ)⁻¹ • (|x| - x)

lemma aosPosPart_def {X : Type*} [AddCommGroup X] [Module ℝ X] [Abs X] (x : X) :
    aosPosPart x = (2 : ℝ)⁻¹ • (|x| + x) := rfl

lemma aosNegPart_def {X : Type*} [AddCommGroup X] [Module ℝ X] [Abs X] (x : X) :
    aosNegPart x = (2 : ℝ)⁻¹ • (|x| - x) := rfl

@[simp]
theorem aosPosPart_sub_aosNegPart {X : Type*} [AddCommGroup X] [Module ℝ X] [Abs X] (x : X) :
    aosPosPart x - aosNegPart x = x := by
  rw [aosPosPart_def, aosNegPart_def, ← smul_sub]
  have hEq : |x| + x - (|x| - x) = (2 : ℝ) • x := by rw [two_smul]; abel
  rw [hEq, inv_smul_smul₀ (two_ne_zero' ℝ)]

@[simp]
theorem aosPosPart_add_aosNegPart {X : Type*} [AddCommGroup X] [Module ℝ X] [Abs X] (x : X) :
    aosPosPart x + aosNegPart x = |x| := by
  rw [aosPosPart_def, aosNegPart_def, ← smul_add]
  have hEq : |x| + x + (|x| - x) = (2 : ℝ) • |x| := by rw [two_smul]; abel
  rw [hEq, inv_smul_smul₀ (two_ne_zero' ℝ)]

/-- Uniqueness of the orthogonal decomposition in `X⁺`: if `AlgOrth x₁ x₂` and `x = x₁ - x₂`,
then `x₁ = aosPosPart x` and `x₂ = aosNegPart x`. -/
theorem eq_aosPosPart_and_aosNegPart_of_algOrth {X : Type*} [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] [Abs X] {x x₁ x₂ : X} (horth : AlgOrth x₁ x₂) (hx : x = x₁ - x₂) :
    x₁ = aosPosPart x ∧ x₂ = aosNegPart x := by
  have habs : |x| = x₁ + x₂ := by rw [hx, horth.2.2]
  refine ⟨?_, ?_⟩
  · rw [aosPosPart_def, habs, hx]
    have hEq : x₁ + x₂ + (x₁ - x₂) = (2 : ℝ) • x₁ := by rw [two_smul]; abel
    rw [hEq, inv_smul_smul₀ (two_ne_zero' ℝ)]
  · rw [aosNegPart_def, habs, hx]
    have hEq : x₁ + x₂ - (x₁ - x₂) = (2 : ℝ) • x₂ := by rw [two_smul]; abel
    rw [hEq, inv_smul_smul₀ (two_ne_zero' ℝ)]

section AOSOrth

variable {X : Type*} [AddCommGroup X] [PartialOrder X] [IsOrderedAddMonoid X]
  [Module ℝ X] [PosSMulMono ℝ X] [Abs X] [AbsolutelyOrderedSpace X]

theorem AlgOrth.symm {x y : X} (h : AlgOrth x y) : AlgOrth y x :=
  ⟨h.2.1, h.1, by rw [abs_sub_comm_aos, h.2.2, add_comm]⟩

theorem algOrth_comm {x y : X} : AlgOrth x y ↔ AlgOrth y x := ⟨AlgOrth.symm, AlgOrth.symm⟩

theorem algOrth_iff_abs_sub_eq_add {x y : X} : AlgOrth x y ↔ |x - y| = x + y :=
  ⟨fun h ↦ h.2.2, fun h ↦ ⟨(nonneg_of_orth_aos h).1, (nonneg_of_orth_aos h).2, h⟩⟩

theorem AlgOrth.mono_right {x y z : X} (h : AlgOrth x y) (hz0 : 0 ≤ z) (hzy : z ≤ y) :
    AlgOrth x z :=
  ⟨h.1, hz0, AbsolutelyOrderedSpace.orth_mono h.2.2 hz0 hzy⟩

theorem aosPosPart_nonneg (x : X) : 0 ≤ aosPosPart x :=
  smul_nonneg (inv_nonneg.mpr (zero_le_two : (0 : ℝ) ≤ 2))
    (AbsolutelyOrderedSpace.abs_add_self_nonneg x)

theorem aosNegPart_nonneg (x : X) : 0 ≤ aosNegPart x :=
  smul_nonneg (inv_nonneg.mpr (zero_le_two : (0 : ℝ) ≤ 2))
    (AbsolutelyOrderedSpace.abs_sub_self_nonneg x)

/-- Algebraic orthogonality of `aosPosPart x` and `aosNegPart x`. -/
theorem algOrth_aosPosPart_aosNegPart (x : X) : AlgOrth (aosPosPart x) (aosNegPart x) :=
  ⟨aosPosPart_nonneg x, aosNegPart_nonneg x, by
    rw [aosPosPart_sub_aosNegPart, aosPosPart_add_aosNegPart]⟩

end AOSOrth

section LatticeOrth

variable {Y : Type*} [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y] [Module ℝ Y]

/-- On a real vector lattice, `AlgOrth x y` is equivalent to `0 ≤ x ∧ 0 ≤ y ∧ x ⊓ y = 0`. -/
theorem algOrth_iff_inf_eq_zero {x y : Y} : AlgOrth x y ↔ 0 ≤ x ∧ 0 ≤ y ∧ x ⊓ y = 0 := by
  rw [algOrth_iff, lattice_abs_sub_eq_add_iff_inf_eq_zero]

theorem aosPosPart_eq_posPart (x : Y) : aosPosPart x = x⁺ :=
  ((eq_aosPosPart_and_aosNegPart_of_algOrth
    (algOrth_iff_inf_eq_zero.mpr
      ⟨posPart_nonneg x, negPart_nonneg x, posPart_inf_negPart_eq_zero x⟩)
    (posPart_sub_negPart x).symm).1).symm

theorem aosNegPart_eq_negPart (x : Y) : aosNegPart x = x⁻ :=
  ((eq_aosPosPart_and_aosNegPart_of_algOrth
    (algOrth_iff_inf_eq_zero.mpr
      ⟨posPart_nonneg x, negPart_nonneg x, posPart_inf_negPart_eq_zero x⟩)
    (posPart_sub_negPart x).symm).2).symm

end LatticeOrth

section InftyOrthDefs

variable {X : Type*} [SeminormedAddCommGroup X] [Module ℝ X] [PartialOrder X]

/-- $\infty$-orthogonality $x \perp_\infty y$ on `X⁺`: `0 ≤ x`, `0 ≤ y`, and
`‖α • x + β • y‖ = max ‖α • x‖ ‖β • y‖` for all `α, β : ℝ`. -/
def InftyOrth (x y : X) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ ∀ α β : ℝ, ‖α • x + β • y‖ = max ‖α • x‖ ‖β • y‖

lemma inftyOrth_def (x y : X) :
    InftyOrth x y = (0 ≤ x ∧ 0 ≤ y ∧ ∀ α β : ℝ, ‖α • x + β • y‖ = max ‖α • x‖ ‖β • y‖) := rfl

@[simp, grind =]
lemma inftyOrth_iff {x y : X} :
    InftyOrth x y ↔ 0 ≤ x ∧ 0 ≤ y ∧ ∀ α β : ℝ, ‖α • x + β • y‖ = max ‖α • x‖ ‖β • y‖ :=
  Iff.rfl

theorem InftyOrth.symm {x y : X} (h : InftyOrth x y) : InftyOrth y x :=
  ⟨h.2.1, h.1, fun α β ↦ by rw [add_comm, h.2.2 β α, max_comm]⟩

/-- Absolute $\infty$-orthogonality $x \perp_\infty^a y$ on `X⁺`: `0 ≤ x`, `0 ≤ y`, and
`InftyOrth x₁ y₁` whenever `0 ≤ x₁ ≤ x` and `0 ≤ y₁ ≤ y`. -/
def AbsInftyOrth (x y : X) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ ∀ ⦃x₁ y₁ : X⦄, 0 ≤ x₁ → x₁ ≤ x → 0 ≤ y₁ → y₁ ≤ y → InftyOrth x₁ y₁

lemma absInftyOrth_def (x y : X) :
    AbsInftyOrth x y =
      (0 ≤ x ∧ 0 ≤ y ∧ ∀ ⦃x₁ y₁ : X⦄, 0 ≤ x₁ → x₁ ≤ x → 0 ≤ y₁ → y₁ ≤ y → InftyOrth x₁ y₁) :=
  rfl

@[simp, grind =]
lemma absInftyOrth_iff {x y : X} :
    AbsInftyOrth x y ↔
      0 ≤ x ∧ 0 ≤ y ∧ ∀ ⦃x₁ y₁ : X⦄, 0 ≤ x₁ → x₁ ≤ x → 0 ≤ y₁ → y₁ ≤ y → InftyOrth x₁ y₁ :=
  Iff.rfl

theorem AbsInftyOrth.inftyOrth {x y : X} (h : AbsInftyOrth x y) : InftyOrth x y :=
  h.2.2 h.1 le_rfl h.2.1 le_rfl

theorem AbsInftyOrth.symm {x y : X} (h : AbsInftyOrth x y) : AbsInftyOrth y x :=
  ⟨h.2.1, h.1, fun _ _ hy₁ hy₁y hx₁ hx₁x ↦ (h.2.2 hx₁ hx₁x hy₁ hy₁y).symm⟩

end InftyOrthDefs

/-- Karn's *absolute order unit space*: an absolutely ordered real normed space `(X, e)` whose
norm is the order-unit norm determined by `e` and in which `AlgOrth` coincides with
`AbsInftyOrth` on `X⁺`. -/
class IsAbsoluteOrderUnitSpace (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [Abs X] (e : X) : Prop
    extends AbsolutelyOrderedSpace X, IsOrderUnitSpace X e where
  /-- Equivalence of `AlgOrth` and `AbsInftyOrth` on nonnegative elements. -/
  algOrth_iff_absInftyOrth : ∀ ⦃x y : X⦄, 0 ≤ x → 0 ≤ y → (AlgOrth x y ↔ AbsInftyOrth x y)

/-- Unconditional equivalence `AlgOrth x y ↔ AbsInftyOrth x y` in any `IsAbsoluteOrderUnitSpace`. -/
theorem algOrth_iff_absInftyOrth_of_isAbsoluteOrderUnitSpace {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [Abs X] (e : X)
    [IsAbsoluteOrderUnitSpace X e] {x y : X} :
    AlgOrth x y ↔ AbsInftyOrth x y :=
  ⟨fun h ↦ (IsAbsoluteOrderUnitSpace.algOrth_iff_absInftyOrth (e := e) h.1 h.2.1).mp h,
   fun h ↦ (IsAbsoluteOrderUnitSpace.algOrth_iff_absInftyOrth (e := e) h.1 h.2.1).mpr h⟩

/-- In any normed vector lattice with `HasSolidNorm` and `HasAMNorm`, `AlgOrth` and
`AbsInftyOrth` coincide on `Y⁺`. -/
theorem algOrth_iff_absInftyOrth_of_hasSolidNorm_hasAMNorm {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]
    [HasAMNorm Y] {x y : Y} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    AlgOrth x y ↔ AbsInftyOrth x y := by
  rw [algOrth_iff_inf_eq_zero]
  refine ⟨fun ⟨_, _, hinf⟩ ↦ ⟨hx, hy, fun x₁ y₁ hx₁ hx₁x hy₁ hy₁y ↦ ?_⟩, fun h ↦ ⟨hx, hy, ?_⟩⟩
  · have hinf₁ : x₁ ⊓ y₁ = 0 :=
      le_antisymm ((inf_le_inf hx₁x hy₁y).trans_eq hinf) (le_inf hx₁ hy₁)
    refine ⟨hx₁, hy₁, fun α β ↦ ?_⟩
    have hdisj : _root_.abs (α • x₁) ⊓ _root_.abs (β • y₁) = 0 := by
      let M : ℝ := max (_root_.abs α) (_root_.abs β)
      have hM0 : 0 ≤ M := le_max_of_le_left (abs_nonneg α)
      have ha : _root_.abs (α • x₁) ≤ M • x₁ := by
        rw [VectorLattice.abs_smul, abs_of_nonneg hx₁]
        exact smul_le_smul_of_nonneg_right (le_max_left _ _) hx₁
      have hb : _root_.abs (β • y₁) ≤ M • y₁ := by
        rw [VectorLattice.abs_smul, abs_of_nonneg hy₁]
        exact smul_le_smul_of_nonneg_right (le_max_right _ _) hy₁
      refine le_antisymm ?_ (le_inf (abs_nonneg _) (abs_nonneg _))
      calc _root_.abs (α • x₁) ⊓ _root_.abs (β • y₁)
        _ ≤ M • x₁ ⊓ M • y₁ := inf_le_inf ha hb
        _ = M • (x₁ ⊓ y₁) := (VectorLattice.smul_inf_of_nonneg hM0 x₁ y₁).symm
        _ = 0 := by rw [hinf₁, smul_zero]
    rw [norm_add_eq_norm_abs_sup_abs_of_abs_inf_eq_zero hdisj,
      HasAMNorm.norm_sup_eq_max (abs_nonneg _) (abs_nonneg _), norm_abs_eq_norm, norm_abs_eq_norm]
  · let z : Y := x ⊓ y
    have hz0 : 0 ≤ z := le_inf hx hy
    have h11 := (h.2.2 hz0 inf_le_left hz0 inf_le_right).2.2 1 1
    rw [one_smul, ← two_smul ℝ z, norm_smul, Real.norm_eq_abs,
      abs_of_pos (zero_lt_two : (0 : ℝ) < 2), max_self] at h11
    exact norm_eq_zero.mp (by linarith)

/-- Every order-unit vector lattice `(Y, e)` is an `IsAbsoluteOrderUnitSpace`. -/
theorem isAbsoluteOrderUnitSpace_of_isOrderUnitSpace_lattice {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] (e : Y)
    [IsOrderUnitSpace Y e] : IsAbsoluteOrderUnitSpace Y e :=
  let _ : HasSolidNorm Y := hasSolidNorm_of_isOrderUnitSpace e
  let _ : HasAMNorm Y := hasAMNorm_of_isOrderUnitSpace e
  { algOrth_iff_absInftyOrth := fun _ _ hx hy ↦
      algOrth_iff_absInftyOrth_of_hasSolidNorm_hasAMNorm hx hy }

instance instIsAbsoluteOrderUnitSpaceReal : IsAbsoluteOrderUnitSpace ℝ (1 : ℝ) :=
  isAbsoluteOrderUnitSpace_of_isOrderUnitSpace_lattice (1 : ℝ)

instance instIsAbsoluteOrderUnitSpacePi {ι : Type*} [Fintype ι] :
    IsAbsoluteOrderUnitSpace (ι → ℝ) (1 : ι → ℝ) :=
  isAbsoluteOrderUnitSpace_of_isOrderUnitSpace_lattice (1 : ι → ℝ)

end OrthogonalitiesAndAbsoluteOrderUnit

end Papers.arxiv_2302_11811
