module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sándor Jenei, "Densification in classes of
   involutive commutative residuated lattices", arXiv:2312.05845,
   https://arxiv.org/abs/2312.05845. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2312.05845/README.md.
-/

public import PaperLib.Order.Lattice.MacNeilleCompletion
public import Mathlib.Algebra.Order.Monoid.Prod
public import Mathlib.Data.Rat.Encodable
public import Mathlib.Order.CompleteLatticeIntervals
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2312_05845.FLeVariety

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Group.Defs

/-!
# Dedekind–MacNeille Completion of Involutive $\mathrm{FL}_e$-Algebras and Unit Interval Transport

This module formalizes the Dedekind–MacNeille completion of (involutive, odd, linear)
$\mathrm{FL}_e$-algebras, the order isomorphisms from the Dedekind–MacNeille completions of
$\mathbb{Q} \cap [0,1]$ and $\mathbb{Q} \cap (0,1)$ to the real unit interval $[0,1]$,
transport of `BoundedFLeAlgebra` along order isomorphisms together with the supremum formula
for monoidal multiplication on $[0,1]$ (`IULfp_SSC.tex`, lines 1995–2005), and Remark 4.9 showing
that idempotent symmetry fails to pass to the Dedekind–MacNeille completion of
$\mathbb{Z} \lex \mathbb{R}$ (`IULfp_SSC.tex`, lines 2008–2015).

## Main declarations

- `instFLeAlgebraDedekindCut`, `instBoundedFLeAlgebraDedekindCut`, `left_resCompl_dedekindCut`,
  `right_resCompl_dedekindCut`, `instIsInvolutiveFLeDedekindCut`, `instIsOddFLeDedekindCut`,
  `instIsLinearFLeDedekindCut`, `isIULfpChain_dedekindCut`, `dedekindCutPrincipalEmbedding`,
  `dedekindCutPrincipalBoundedEmbedding`: Dedekind–MacNeille completion of $\mathrm{FL}_e$-algebras.
- `dedekindCutRatIccOrderIsoUnitInterval`, `dedekindCutRatIooOrderIsoUnitInterval`: canonical
  order isomorphisms onto `unitInterval`.
- `transportBoundedFLeAlgebra`, `orderIsoBoundedFLeEmbedding`, `orderIsoFLeEmbedding`,
  `unitInterval_transport_mul_eq_biSup_of_agree`, `unitInterval_transport_mul_eq_biSup`: transport
  of bounded $\mathrm{FL}_e$-structures and the supremum formula on `unitInterval`.
- `fleAlgebraOfOrderedCommGroup`, `remark4_8_lexGroup_in_idempSymm`,
  `remark4_8_not_isIdempSymmetric_macneille`: Remark 4.8 on `Multiplicative (ℤ ×ₗ ℝ)`.

## Source correspondence

- `IULfp_SSC.tex` (Section 4, lines 1995–2015):
  - MacNeille completion step (`lines 1995–2005`).
  - Remark 4.9 (`lines 2008–2015`).
-/

@[expose] public section

namespace Papers.arxiv_2312_05845

section MacNeilleFLeCompletion

/-- The Dedekind–MacNeille completion of an $\mathrm{FL}_e$-algebra is an $\mathrm{FL}_e$-algebra
with falsum `DedekindCut.principal FLeAlgebra.falsum`. -/
noncomputable instance instFLeAlgebraDedekindCut {L : Type*} [FLeAlgebra L] :
    FLeAlgebra (DedekindCut L) where
  falsum := DedekindCut.principal FLeAlgebra.falsum

/-- The Dedekind–MacNeille completion of an $\mathrm{FL}_e$-algebra is a bounded
$\mathrm{FL}_e$-algebra, reusing `DedekindCut`'s existing `BoundedOrder`. -/
noncomputable instance instBoundedFLeAlgebraDedekindCut {L : Type*} [FLeAlgebra L] :
    BoundedFLeAlgebra (DedekindCut L) where

/-- The falsum of `DedekindCut L` is the principal cut of `FLeAlgebra.falsum`. -/
@[simp] theorem falsum_dedekindCut {L : Type*} [FLeAlgebra L] :
    (FLeAlgebra.falsum : DedekindCut L) = DedekindCut.principal FLeAlgebra.falsum := rfl

/-- Membership in the left set of `resCompl A` in `DedekindCut L`:
`y ∈ (resCompl A).left ↔ resCompl y ∈ A.right`. -/
@[simp] theorem left_resCompl_dedekindCut {L : Type*} [FLeAlgebra L]
    (A : DedekindCut L) (y : L) :
    y ∈ (resCompl A).left ↔ resCompl y ∈ A.right := by
  change y ∈ (A ⇨ DedekindCut.principal FLeAlgebra.falsum).left ↔ resCompl y ∈ A.right
  rw [DedekindCut.left_himp, Set.mem_ofPred_eq, ← A.upperBounds_left, mem_upperBounds]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · have hxy : x * y ≤ FLeAlgebra.falsum := by simpa using h x hx
    exact mul_le_falsum_iff.mp (mul_comm y x ▸ hxy)
  · have hxy : x * y ≤ FLeAlgebra.falsum := mul_comm x y ▸ mul_le_falsum_iff.mpr (h x hx)
    simpa using hxy

/-- Set identity for `(resCompl A).left` in `DedekindCut L`. -/
theorem left_resCompl_dedekindCut_eq {L : Type*} [FLeAlgebra L] (A : DedekindCut L) :
    (resCompl A).left = resCompl ⁻¹' A.right :=
  Set.ext (left_resCompl_dedekindCut A)

/-- Membership in the right set of `resCompl A` in `DedekindCut L` for involutive
$\mathrm{FL}_e$-algebras: `y ∈ (resCompl A).right ↔ resCompl y ∈ A.left`. -/
@[simp] theorem right_resCompl_dedekindCut {L : Type*} [FLeAlgebra L] [IsInvolutiveFLe L]
    (A : DedekindCut L) (y : L) :
    y ∈ (resCompl A).right ↔ resCompl y ∈ A.left := by
  rw [← (resCompl A).upperBounds_left, mem_upperBounds, ← A.lowerBounds_right, mem_lowerBounds]
  refine ⟨fun h b hb ↦ ?_, fun h x hx ↦ ?_⟩
  · have hmem : resCompl b ∈ (resCompl A).left := by
      simpa [left_resCompl_dedekindCut, resCompl_resCompl] using hb
    have hle : resCompl b ≤ y := h (resCompl b) hmem
    simpa [resCompl_resCompl] using resCompl_antitone hle
  · rw [left_resCompl_dedekindCut] at hx
    exact resCompl_le_resCompl_iff.mp (h (resCompl x) hx)

/-- Set identity for `(resCompl A).right` in `DedekindCut L` when `L` is involutive. -/
theorem right_resCompl_dedekindCut_eq {L : Type*} [FLeAlgebra L] [IsInvolutiveFLe L]
    (A : DedekindCut L) :
    (resCompl A).right = resCompl ⁻¹' A.left :=
  Set.ext (right_resCompl_dedekindCut A)

/-- The Dedekind–MacNeille completion of an involutive $\mathrm{FL}_e$-algebra is involutive. -/
instance instIsInvolutiveFLeDedekindCut {L : Type*} [FLeAlgebra L] [IsInvolutiveFLe L] :
    IsInvolutiveFLe (DedekindCut L) where
  resCompl_resCompl A := by
    apply DedekindCut.ext; ext y
    simp

/-- The Dedekind–MacNeille completion of an odd $\mathrm{FL}_e$-algebra is odd. -/
instance instIsOddFLeDedekindCut {L : Type*} [FLeAlgebra L] [IsOddFLe L] :
    IsOddFLe (DedekindCut L) where
  resCompl_one := by
    rw [resCompl_one_eq_falsum, falsum_dedekindCut, falsum_eq_one, DedekindCut.principal_one]

/-- The Dedekind–MacNeille completion of a linearly ordered commutative residuated lattice is
linearly ordered (`IsLinearFLe`), proved directly without requiring `[LinearOrder L]`. -/
instance instIsLinearFLeDedekindCut {L : Type*} [CommResiduatedLattice L] [IsLinearFLe L] :
    IsLinearFLe (DedekindCut L) where
  le_total A B := by
    by_cases hAB : A ≤ B
    · exact Or.inl hAB
    · right
      rw [← DedekindCut.left_subset_left_iff] at hAB ⊢
      obtain ⟨a, haA, haB⟩ := Set.not_subset.mp hAB
      rw [← B.lowerBounds_right, mem_lowerBounds] at haB
      push Not at haB
      obtain ⟨b, hbB, hnab⟩ := haB
      have hba : b ≤ a := (linearFLe_le_total a b).resolve_left hnab
      intro x hxB
      have hxb : x ≤ b := by
        rw [← B.upperBounds_left] at hbB
        exact hbB hxB
      exact A.isLowerSet_left (hxb.trans hba) haA

/-- The principal-cut embedding `DedekindCut.principal` as an `FLeEmbedding`. -/
noncomputable def dedekindCutPrincipalEmbedding {L : Type*} [FLeAlgebra L] :
    FLeEmbedding L (DedekindCut L) where
  toFun := DedekindCut.principal
  map_sup' := DedekindCut.principal_sup
  map_inf' := DedekindCut.principal_inf
  map_mul' := DedekindCut.principal_mul
  map_himp' := DedekindCut.principal_himp
  map_one' := DedekindCut.principal_one
  map_falsum' := rfl
  inj' := DedekindCut.principalEmbedding.injective

@[simp] theorem dedekindCutPrincipalEmbedding_apply {L : Type*} [FLeAlgebra L] (x : L) :
    dedekindCutPrincipalEmbedding x = DedekindCut.principal x := rfl

/-- The principal-cut embedding `DedekindCut.principal` as a `BoundedFLeEmbedding`. -/
noncomputable def dedekindCutPrincipalBoundedEmbedding {L : Type*} [BoundedFLeAlgebra L] :
    BoundedFLeEmbedding L (DedekindCut L) where
  toFLeEmbedding := dedekindCutPrincipalEmbedding
  map_bot' := DedekindCut.principal_bot
  map_top' := DedekindCut.principal_top

@[simp] theorem dedekindCutPrincipalBoundedEmbedding_apply {L : Type*} [BoundedFLeAlgebra L]
    (x : L) : dedekindCutPrincipalBoundedEmbedding x = DedekindCut.principal x := rfl

/-- The Dedekind–MacNeille completion of an $\mathbf{IUL}^{fp}$-chain is an
$\mathbf{IUL}^{fp}$-chain. -/
theorem isIULfpChain_dedekindCut {L : Type*} [BoundedFLeAlgebra L] (hL : IsIULfpChain L) :
    IsIULfpChain (DedekindCut L) := by
  have _ : Nontrivial L := hL.1
  have _ : IsInvolutiveFLe L := hL.2.1
  have _ : IsOddFLe L := hL.2.2.1
  have _ : IsLinearFLe L := hL.2.2.2
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

end MacNeilleFLeCompletion

section UnitIntervalIsoAndTransport

/-- Canonical order embedding of `Set.Icc (0 : ℚ) 1` into `unitInterval`. -/
def ratIccToUnitIntervalEmb : Set.Icc (0 : ℚ) 1 ↪o unitInterval where
  toFun x := ⟨(x.1 : ℝ), Rat.cast_nonneg.mpr x.2.1,
    by simpa using Rat.cast_le (K := ℝ).mpr x.2.2⟩
  inj' x y h := by
    apply Subtype.ext
    have h' : ((x.1 : ℚ) : ℝ) = ((y.1 : ℚ) : ℝ) := congrArg Subtype.val h
    exact Rat.cast_injective h'
  map_rel_iff' {x y} := by
    change ((x.1 : ℚ) : ℝ) ≤ ((y.1 : ℚ) : ℝ) ↔ x.1 ≤ y.1
    exact Rat.cast_le

@[simp] theorem ratIccToUnitIntervalEmb_apply_coe (x : Set.Icc (0 : ℚ) 1) :
    (ratIccToUnitIntervalEmb x : ℝ) = (x.1 : ℝ) := rfl

/-- Canonical order embedding of `Set.Ioo (0 : ℚ) 1` into `unitInterval`. -/
def ratIooToUnitIntervalEmb : Set.Ioo (0 : ℚ) 1 ↪o unitInterval where
  toFun x := ⟨(x.1 : ℝ), (Rat.cast_pos.mpr x.2.1).le,
    by simpa using (Rat.cast_lt (K := ℝ).mpr x.2.2).le⟩
  inj' x y h := by
    apply Subtype.ext
    have h' : ((x.1 : ℚ) : ℝ) = ((y.1 : ℚ) : ℝ) := congrArg Subtype.val h
    exact Rat.cast_injective h'
  map_rel_iff' {x y} := by
    change ((x.1 : ℚ) : ℝ) ≤ ((y.1 : ℚ) : ℝ) ↔ x.1 ≤ y.1
    exact Rat.cast_le

@[simp] theorem ratIooToUnitIntervalEmb_apply_coe (x : Set.Ioo (0 : ℚ) 1) :
    (ratIooToUnitIntervalEmb x : ℝ) = (x.1 : ℝ) := rfl

/-- Normal-cut verification for `{x : Set.Icc (0 : ℚ) 1 | (x.1 : ℝ) ≤ (a : ℝ)}`. -/
theorem isNormalCut_ratIcc_le (a : unitInterval) :
    Order.IsNormalCut {x : Set.Icc (0 : ℚ) 1 | (x.1 : ℝ) ≤ (a : ℝ)} := by
  refine Set.Subset.antisymm (fun y hy ↦ ?_) (subset_lowerBounds_upperBounds _)
  by_contra hy_not
  rw [Set.mem_ofPred_eq, not_le] at hy_not
  obtain ⟨q, haq, hqy⟩ := exists_rat_btwn hy_not
  have hq0 : (0 : ℚ) ≤ q := Rat.cast_nonneg.mp (a.2.1.trans haq.le)
  have hq1 : q ≤ 1 := Rat.cast_le.mp
    (hqy.le.trans (by simpa using Rat.cast_le (K := ℝ).mpr y.2.2))
  let u : Set.Icc (0 : ℚ) 1 := ⟨q, hq0, hq1⟩
  have hu : u ∈ upperBounds {x : Set.Icc (0 : ℚ) 1 | (x.1 : ℝ) ≤ (a : ℝ)} := by
    intro x hx
    exact Rat.cast_le.mp (hx.trans haq.le)
  exact not_lt_of_ge (Rat.cast_le.mpr (hy hu)) hqy

/-- Normal-cut verification for `{x : Set.Ioo (0 : ℚ) 1 | (x.1 : ℝ) ≤ (a : ℝ)}`. -/
theorem isNormalCut_ratIoo_le (a : unitInterval) :
    Order.IsNormalCut {x : Set.Ioo (0 : ℚ) 1 | (x.1 : ℝ) ≤ (a : ℝ)} := by
  refine Set.Subset.antisymm (fun y hy ↦ ?_) (subset_lowerBounds_upperBounds _)
  by_contra hy_not
  rw [Set.mem_ofPred_eq, not_le] at hy_not
  obtain ⟨q, haq, hqy⟩ := exists_rat_btwn hy_not
  have hq0 : (0 : ℚ) < q := Rat.cast_pos.mp (a.2.1.trans_lt haq)
  have hq1 : q < 1 := Rat.cast_lt.mp
    (hqy.trans (by simpa using Rat.cast_lt (K := ℝ).mpr y.2.2))
  let u : Set.Ioo (0 : ℚ) 1 := ⟨q, hq0, hq1⟩
  have hu : u ∈ upperBounds {x : Set.Ioo (0 : ℚ) 1 | (x.1 : ℝ) ≤ (a : ℝ)} := by
    intro x hx
    exact Rat.cast_le.mp (hx.trans haq.le)
  exact not_lt_of_ge (Rat.cast_le.mpr (hy hu)) hqy

/-- Canonical order isomorphism `DedekindCut (Set.Icc (0 : ℚ) 1) ≃o unitInterval`. -/
noncomputable def dedekindCutRatIccOrderIsoUnitInterval :
    DedekindCut (Set.Icc (0 : ℚ) 1) ≃o unitInterval :=
  let f := DedekindCut.factorEmbedding ratIccToUnitIntervalEmb
  let g : unitInterval → DedekindCut (Set.Icc (0 : ℚ) 1) := fun a ↦
    (DedekindCut.normalCutOrderIso (Set.Icc (0 : ℚ) 1)).symm
      ⟨{x : Set.Icc (0 : ℚ) 1 | (x.1 : ℝ) ≤ (a : ℝ)}, isNormalCut_ratIcc_le a⟩
  have hfg : ∀ a : unitInterval, f (g a) = a := by
    intro a
    rw [DedekindCut.factorEmbedding_apply]
    refine le_antisymm ?_ ?_
    · refine sSup_le ?_
      rintro _ ⟨x, hx, rfl⟩
      exact hx
    · by_contra hnot
      rw [not_le] at hnot
      let s : unitInterval := sSup (ratIccToUnitIntervalEmb '' (g a).left)
      obtain ⟨q, hcq, hqa⟩ := exists_rat_btwn (Subtype.coe_lt_coe.mpr (show s < a from hnot))
      have hq0 : (0 : ℚ) ≤ q := Rat.cast_nonneg.mp (s.2.1.trans hcq.le)
      have hq1 : q ≤ 1 := Rat.cast_le.mp (hqa.le.trans (by simpa using a.2.2))
      let u : Set.Icc (0 : ℚ) 1 := ⟨q, hq0, hq1⟩
      have hu : u ∈ (g a).left := hqa.le
      have hle : ratIccToUnitIntervalEmb u ≤ s := le_sSup (Set.mem_image_of_mem _ hu)
      exact not_lt_of_ge (Subtype.coe_le_coe.mpr hle) hcq
  { toFun := f
    invFun := g
    left_inv A := f.injective (hfg (f A))
    right_inv := hfg
    map_rel_iff' := f.map_rel_iff' }

/-- Principal cuts in `DedekindCut (Set.Icc (0 : ℚ) 1)` map to the corresponding rational points
of `unitInterval`. -/
@[simp] theorem dedekindCutRatIccOrderIsoUnitInterval_principal (x : Set.Icc (0 : ℚ) 1) :
    dedekindCutRatIccOrderIsoUnitInterval (DedekindCut.principal x) =
      ratIccToUnitIntervalEmb x :=
  DedekindCut.factorEmbedding_principal ratIccToUnitIntervalEmb x

/-- Left set of `dedekindCutRatIccOrderIsoUnitInterval.symm a`. -/
@[simp] theorem left_dedekindCutRatIccOrderIsoUnitInterval_symm (a : unitInterval) :
    (dedekindCutRatIccOrderIsoUnitInterval.symm a).left =
      {x : Set.Icc (0 : ℚ) 1 | (x.1 : ℝ) ≤ (a : ℝ)} := rfl

/-- Canonical order isomorphism `DedekindCut (Set.Ioo (0 : ℚ) 1) ≃o unitInterval`. -/
noncomputable def dedekindCutRatIooOrderIsoUnitInterval :
    DedekindCut (Set.Ioo (0 : ℚ) 1) ≃o unitInterval :=
  let f := DedekindCut.factorEmbedding ratIooToUnitIntervalEmb
  let g : unitInterval → DedekindCut (Set.Ioo (0 : ℚ) 1) := fun a ↦
    (DedekindCut.normalCutOrderIso (Set.Ioo (0 : ℚ) 1)).symm
      ⟨{x : Set.Ioo (0 : ℚ) 1 | (x.1 : ℝ) ≤ (a : ℝ)}, isNormalCut_ratIoo_le a⟩
  have hfg : ∀ a : unitInterval, f (g a) = a := by
    intro a
    rw [DedekindCut.factorEmbedding_apply]
    refine le_antisymm ?_ ?_
    · refine sSup_le ?_
      rintro _ ⟨x, hx, rfl⟩
      exact hx
    · by_contra hnot
      rw [not_le] at hnot
      let s : unitInterval := sSup (ratIooToUnitIntervalEmb '' (g a).left)
      obtain ⟨q, hcq, hqa⟩ := exists_rat_btwn (Subtype.coe_lt_coe.mpr (show s < a from hnot))
      have hq0 : (0 : ℚ) < q := Rat.cast_pos.mp (s.2.1.trans_lt hcq)
      have hq1 : q < 1 := Rat.cast_lt.mp (hqa.trans_le (by simpa using a.2.2))
      let u : Set.Ioo (0 : ℚ) 1 := ⟨q, hq0, hq1⟩
      have hu : u ∈ (g a).left := hqa.le
      have hle : ratIooToUnitIntervalEmb u ≤ s := le_sSup (Set.mem_image_of_mem _ hu)
      exact not_lt_of_ge (Subtype.coe_le_coe.mpr hle) hcq
  { toFun := f
    invFun := g
    left_inv A := f.injective (hfg (f A))
    right_inv := hfg
    map_rel_iff' := f.map_rel_iff' }

/-- Principal cuts in `DedekindCut (Set.Ioo (0 : ℚ) 1)` map to the corresponding rational points
of `unitInterval`. -/
@[simp] theorem dedekindCutRatIooOrderIsoUnitInterval_principal (x : Set.Ioo (0 : ℚ) 1) :
    dedekindCutRatIooOrderIsoUnitInterval (DedekindCut.principal x) =
      ratIooToUnitIntervalEmb x :=
  DedekindCut.factorEmbedding_principal ratIooToUnitIntervalEmb x

/-- Left set of `dedekindCutRatIooOrderIsoUnitInterval.symm a`. -/
@[simp] theorem left_dedekindCutRatIooOrderIsoUnitInterval_symm (a : unitInterval) :
    (dedekindCutRatIooOrderIsoUnitInterval.symm a).left =
      {x : Set.Ioo (0 : ℚ) 1 | (x.1 : ℝ) ≤ (a : ℝ)} := rfl

section RatIntervalOrderHelpers

/-- `Set.Icc (0 : ℚ) 1` is countable. -/
theorem ratIcc_countable : Countable (Set.Icc (0 : ℚ) 1) := inferInstance

/-- `Set.Icc (0 : ℚ) 1` is densely ordered. -/
theorem ratIcc_denselyOrdered : DenselyOrdered (Set.Icc (0 : ℚ) 1) := inferInstance

/-- `Set.Icc (0 : ℚ) 1` is nontrivial. -/
theorem ratIcc_nontrivial : Nontrivial (Set.Icc (0 : ℚ) 1) :=
  ⟨⟨⊥, ⊤, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩⟩

/-- `Set.Ioo (0 : ℚ) 1` is countable. -/
theorem ratIoo_countable : Countable (Set.Ioo (0 : ℚ) 1) := inferInstance

/-- `Set.Ioo (0 : ℚ) 1` is densely ordered. -/
theorem ratIoo_denselyOrdered : DenselyOrdered (Set.Ioo (0 : ℚ) 1) := inferInstance

/-- `Set.Ioo (0 : ℚ) 1` has no minimum element. -/
theorem ratIoo_noMinOrder : NoMinOrder (Set.Ioo (0 : ℚ) 1) := inferInstance

/-- `Set.Ioo (0 : ℚ) 1` has no maximum element. -/
theorem ratIoo_noMaxOrder : NoMaxOrder (Set.Ioo (0 : ℚ) 1) := inferInstance

/-- `Set.Ioo (0 : ℚ) 1` is nonempty. -/
theorem ratIoo_nonempty : Nonempty (Set.Ioo (0 : ℚ) 1) :=
  ⟨⟨(2 : ℚ)⁻¹, inv_pos.mpr two_pos, inv_lt_one_of_one_lt₀ one_lt_two⟩⟩

/-- Extend an order isomorphism between open interiors `Set.Ioo (⊥ : α) ⊤ ≃o Set.Ioo (⊥ : β) ⊤`
of nontrivial bounded linear orders to an order isomorphism `α ≃o β` fixing endpoints. -/
def boundedLinearOrderIsoOfIooIso {α β : Type*} [LinearOrder α] [BoundedOrder α] [Nontrivial α]
    [LinearOrder β] [BoundedOrder β] [Nontrivial β]
    (e : Set.Ioo (⊥ : α) ⊤ ≃o Set.Ioo (⊥ : β) ⊤) : α ≃o β := by
  classical
  let toFun : α → β := fun x ↦
    if hx0 : x = ⊥ then ⊥ else if hx1 : x = ⊤ then ⊤ else (e ⟨x, bot_lt_iff_ne_bot.mpr hx0,
      lt_top_iff_ne_top.mpr hx1⟩).1
  let invFun : β → α := fun y ↦
    if hy0 : y = ⊥ then ⊥ else if hy1 : y = ⊤ then ⊤ else (e.symm ⟨y, bot_lt_iff_ne_bot.mpr hy0,
      lt_top_iff_ne_top.mpr hy1⟩).1
  have hbot_lt_top_a : (⊥ : α) < ⊤ := bot_lt_top
  have hbot_lt_top_b : (⊥ : β) < ⊤ := bot_lt_top
  have h_to_ioo : ∀ {x : α} (hx0 : x ≠ ⊥) (hx1 : x ≠ ⊤),
      toFun x = (e ⟨x, bot_lt_iff_ne_bot.mpr hx0, lt_top_iff_ne_top.mpr hx1⟩).1 :=
    fun hx0 hx1 ↦ by simp only [toFun, hx0, hx1, ↓reduceDIte]
  have h_inv_ioo : ∀ {y : β} (hy0 : y ≠ ⊥) (hy1 : y ≠ ⊤),
      invFun y = (e.symm ⟨y, bot_lt_iff_ne_bot.mpr hy0, lt_top_iff_ne_top.mpr hy1⟩).1 :=
    fun hy0 hy1 ↦ by simp only [invFun, hy0, hy1, ↓reduceDIte]
  have h_left : Function.LeftInverse invFun toFun := by
    intro x
    by_cases hx0 : x = ⊥
    · subst hx0; simp only [toFun, invFun, ↓reduceDIte]
    · by_cases hx1 : x = ⊤
      · subst hx1; simp only [toFun, invFun, hbot_lt_top_a.ne', hbot_lt_top_b.ne', ↓reduceDIte]
      · have hy := (e ⟨x, bot_lt_iff_ne_bot.mpr hx0, lt_top_iff_ne_top.mpr hx1⟩).2
        rw [h_to_ioo hx0 hx1, h_inv_ioo hy.1.ne' hy.2.ne]
        exact congrArg Subtype.val (e.symm_apply_apply _)
  have h_right : Function.RightInverse invFun toFun := by
    intro y
    by_cases hy0 : y = ⊥
    · subst hy0; simp only [toFun, invFun, ↓reduceDIte]
    · by_cases hy1 : y = ⊤
      · subst hy1; simp only [toFun, invFun, hbot_lt_top_a.ne', hbot_lt_top_b.ne', ↓reduceDIte]
      · have hx := (e.symm ⟨y, bot_lt_iff_ne_bot.mpr hy0, lt_top_iff_ne_top.mpr hy1⟩).2
        rw [h_inv_ioo hy0 hy1, h_to_ioo hx.1.ne' hx.2.ne]
        exact congrArg Subtype.val (e.apply_symm_apply _)
  have h_mono : ∀ x y : α, x ≤ y → toFun x ≤ toFun y := by
    intro x y hxy
    by_cases hx0 : x = ⊥
    · subst hx0; simp only [toFun, ↓reduceDIte, bot_le]
    · by_cases hy1 : y = ⊤
      · subst hy1; by_cases hx0' : (⊤ : α) = ⊥
        · exact absurd hx0'.symm hbot_lt_top_a.ne
        · simp only [toFun, hx0', ↓reduceDIte, le_top]
      · have hy0 : y ≠ ⊥ := fun hy ↦ hx0 (le_bot_iff.mp (hxy.trans hy.le))
        have hx1 : x ≠ ⊤ := fun hx ↦ hy1 (top_le_iff.mp (hx.ge.trans hxy))
        rw [h_to_ioo hx0 hx1, h_to_ioo hy0 hy1]
        exact Subtype.coe_le_coe.mpr (e.monotone (Subtype.coe_le_coe.mp hxy))
  refine
    { toFun := toFun
      invFun := invFun
      left_inv := h_left
      right_inv := h_right
      map_rel_iff' := fun {x y} ↦ ⟨fun hxy ↦ ?_, h_mono x y⟩ }
  by_contra hnot
  have hyx : y < x := lt_of_not_ge hnot
  have hle : toFun y ≤ toFun x := h_mono y x hyx.le
  have heq : toFun x = toFun y := le_antisymm hxy hle
  have hxy_eq : x = y := by
    have := congrArg invFun heq
    rwa [h_left x, h_left y] at this
  exact hyx.ne hxy_eq.symm

end RatIntervalOrderHelpers

section TransportedFLe

/-- Transport a `BoundedFLeAlgebra` structure along an order isomorphism `e : α ≃o β`, reusing
`β`'s existing `Lattice` and `BoundedOrder` instances to avoid order/lattice diamonds. -/
@[instance_reducible]
def transportBoundedFLeAlgebra {α β : Type*} [BoundedFLeAlgebra α] [instLat : Lattice β]
    [instBnd : BoundedOrder β] (e : α ≃o β) : BoundedFLeAlgebra β :=
  let cm : CommMonoid β :=
    { mul x y := e (e.symm x * e.symm y)
      one := e 1
      mul_assoc x y z := by
        change e (e.symm (e (e.symm x * e.symm y)) * e.symm z) =
          e (e.symm x * e.symm (e (e.symm y * e.symm z)))
        simp only [e.symm_apply_apply, mul_assoc]
      one_mul x := by
        change e (e.symm (e 1) * e.symm x) = x
        simp only [e.symm_apply_apply, one_mul, e.apply_symm_apply]
      mul_comm x y := by
        change e (e.symm x * e.symm y) = e (e.symm y * e.symm x)
        simp only [mul_comm]
      mul_one x := by
        change e (e.symm x * e.symm (e 1)) = x
        simp only [e.symm_apply_apply, mul_one, e.apply_symm_apply] }
  { toLattice := instLat
    toCommMonoid := cm
    himp x y := e (e.symm x ⇨ e.symm y)
    falsum := e FLeAlgebra.falsum
    mul_le_iff_le_himp {x y z} := by
      change e (e.symm x * e.symm y) ≤ z ↔ y ≤ e (e.symm x ⇨ e.symm z)
      rw [← e.symm.le_iff_le, e.symm_apply_apply, CommResiduatedLattice.mul_le_iff_le_himp,
        ← e.symm.le_iff_le, e.symm_apply_apply]
    toBoundedOrder := instBnd }

theorem transportBoundedFLeAlgebra_mul {α β : Type*} [BoundedFLeAlgebra α]
    [Lattice β] [BoundedOrder β] (e : α ≃o β) (x y : β) :
    @HMul.hMul β β β (@instHMul β (transportBoundedFLeAlgebra e).toMul) x y =
      e (e.symm x * e.symm y) := rfl

theorem transportBoundedFLeAlgebra_one {α β : Type*} [BoundedFLeAlgebra α]
    [Lattice β] [BoundedOrder β] (e : α ≃o β) :
    @One.one β (transportBoundedFLeAlgebra e).toOne = e 1 := rfl

theorem transportBoundedFLeAlgebra_himp {α β : Type*} [BoundedFLeAlgebra α]
    [Lattice β] [BoundedOrder β] (e : α ≃o β) (x y : β) :
    @HImp.himp β (transportBoundedFLeAlgebra e).toHImp x y = e (e.symm x ⇨ e.symm y) := rfl

theorem transportBoundedFLeAlgebra_falsum {α β : Type*} [BoundedFLeAlgebra α]
    [Lattice β] [BoundedOrder β] (e : α ≃o β) :
    @FLeAlgebra.falsum β (transportBoundedFLeAlgebra e).toFLeAlgebra = e FLeAlgebra.falsum := rfl

theorem transportBoundedFLeAlgebra_resCompl {α β : Type*} [BoundedFLeAlgebra α]
    [Lattice β] [BoundedOrder β] (e : α ≃o β) (x : β) :
    @resCompl β (transportBoundedFLeAlgebra e).toFLeAlgebra x = e (resCompl (e.symm x)) := by
  change e (e.symm x ⇨ e.symm (e FLeAlgebra.falsum)) = e (resCompl (e.symm x))
  rw [e.symm_apply_apply, resCompl_def]

/-- Transported `BoundedFLeAlgebra` preserves involutiveness. -/
theorem isInvolutiveFLe_transportBoundedFLeAlgebra {α β : Type*} [BoundedFLeAlgebra α]
    [Lattice β] [BoundedOrder β] (e : α ≃o β) [IsInvolutiveFLe α] :
    @IsInvolutiveFLe β (transportBoundedFLeAlgebra e).toFLeAlgebra := by
  refine @IsInvolutiveFLe.mk β (transportBoundedFLeAlgebra e).toFLeAlgebra (fun x ↦ ?_)
  rw [transportBoundedFLeAlgebra_resCompl, transportBoundedFLeAlgebra_resCompl,
    e.symm_apply_apply, resCompl_resCompl, e.apply_symm_apply]

/-- Transported `BoundedFLeAlgebra` preserves oddness. -/
theorem isOddFLe_transportBoundedFLeAlgebra {α β : Type*} [BoundedFLeAlgebra α]
    [Lattice β] [BoundedOrder β] (e : α ≃o β) [IsOddFLe α] :
    @IsOddFLe β (transportBoundedFLeAlgebra e).toFLeAlgebra := by
  refine @IsOddFLe.mk β (transportBoundedFLeAlgebra e).toFLeAlgebra ?_
  change @resCompl β (transportBoundedFLeAlgebra e).toFLeAlgebra (e 1) = e 1
  rw [transportBoundedFLeAlgebra_resCompl, e.symm_apply_apply, resCompl_one]

/-- Transported `BoundedFLeAlgebra` preserves linearity (`IsLinearFLe`). -/
theorem isLinearFLe_transportBoundedFLeAlgebra {α β : Type*} [BoundedFLeAlgebra α]
    [Lattice β] [BoundedOrder β] (e : α ≃o β) [IsLinearFLe α] :
    @IsLinearFLe β (transportBoundedFLeAlgebra e).toCommResiduatedLattice := by
  let inst := transportBoundedFLeAlgebra e
  refine @IsLinearFLe.mk β inst.toCommResiduatedLattice (fun x y ↦ ?_)
  rcases linearFLe_le_total (e.symm x) (e.symm y) with h | h
  · exact Or.inl (by simpa using e.monotone h)
  · exact Or.inr (by simpa using e.monotone h)

/-- Transported `BoundedFLeAlgebra` preserves nontriviality. -/
theorem nontrivial_transportBoundedFLeAlgebra {α β : Type*} [LE α] [LE β] [Nontrivial α]
    (e : α ≃o β) : Nontrivial β :=
  e.injective.nontrivial

/-- Transported `BoundedFLeAlgebra` preserves `IsIULfpChain`. -/
theorem isIULfpChain_transportBoundedFLeAlgebra {α β : Type*} [BoundedFLeAlgebra α]
    [Lattice β] [BoundedOrder β] (e : α ≃o β) (hα : IsIULfpChain α) :
    @IsIULfpChain β (transportBoundedFLeAlgebra e) := by
  have _ : Nontrivial α := hα.1
  have _ : IsInvolutiveFLe α := hα.2.1
  have _ : IsOddFLe α := hα.2.2.1
  have _ : IsLinearFLe α := hα.2.2.2
  exact ⟨nontrivial_transportBoundedFLeAlgebra e,
    isInvolutiveFLe_transportBoundedFLeAlgebra e,
    isOddFLe_transportBoundedFLeAlgebra e,
    isLinearFLe_transportBoundedFLeAlgebra e⟩

/-- The order isomorphism `e : α ≃o β` as a `BoundedFLeEmbedding` into the transported
`BoundedFLeAlgebra β`. -/
def orderIsoBoundedFLeEmbedding {α β : Type*} [BoundedFLeAlgebra α] [Lattice β] [BoundedOrder β]
    (e : α ≃o β) :
    @BoundedFLeEmbedding α β _ (transportBoundedFLeAlgebra e) :=
  @BoundedFLeEmbedding.mk α β _ (transportBoundedFLeAlgebra e)
    (@FLeEmbedding.mk α β _ (transportBoundedFLeAlgebra e).toFLeAlgebra
      (@FLeHom.mk α β _ (transportBoundedFLeAlgebra e).toFLeAlgebra
        e e.map_sup e.map_inf
        (fun x y ↦ by
          change e (x * y) = e (e.symm (e x) * e.symm (e y))
          rw [e.symm_apply_apply, e.symm_apply_apply])
        (fun x y ↦ by
          change e (x ⇨ y) = e (e.symm (e x) ⇨ e.symm (e y))
          rw [e.symm_apply_apply, e.symm_apply_apply])
        rfl rfl)
      e.injective)
    e.map_bot e.map_top

@[simp] theorem orderIsoBoundedFLeEmbedding_apply {α β : Type*} [BoundedFLeAlgebra α]
    [Lattice β] [BoundedOrder β] (e : α ≃o β) (x : α) :
    (orderIsoBoundedFLeEmbedding e) x = e x := rfl

/-- The order isomorphism `e : α ≃o β` as an `FLeEmbedding` into the transported
`BoundedFLeAlgebra β`. -/
def orderIsoFLeEmbedding {α β : Type*} [BoundedFLeAlgebra α] [Lattice β] [BoundedOrder β]
    (e : α ≃o β) :
    @FLeEmbedding α β _ (transportBoundedFLeAlgebra e).toFLeAlgebra :=
  @BoundedFLeEmbedding.toFLeEmbedding α β _ (transportBoundedFLeAlgebra e)
    (orderIsoBoundedFLeEmbedding e)

@[simp] theorem orderIsoFLeEmbedding_apply {α β : Type*} [BoundedFLeAlgebra α]
    [Lattice β] [BoundedOrder β] (e : α ≃o β) (x : α) :
    (orderIsoFLeEmbedding e) x = e x := rfl

end TransportedFLe

section UnitIntervalSupFormula

/-- Order isomorphism `id : X → X` between two `PartialOrder` structures on `X` whose `≤`
relations agree pointwise. -/
def orderIsoIdOfLeIff {X : Type*} (po₁ po₂ : PartialOrder X)
    (h : ∀ x y : X, @LE.le X po₁.toLE x y ↔ @LE.le X po₂.toLE x y) :
    @OrderIso X X po₁.toLE po₂.toLE where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {x y} := (h x y).symm

/-- Map a `DedekindCut P` along an order isomorphism `e : P ≃o Q`. -/
def cutMapOfOrderIso {P Q : Type*} [PartialOrder P] [PartialOrder Q] (e : P ≃o Q)
    (A : DedekindCut P) : DedekindCut Q where
  extent := e '' A.left
  intent := e '' A.right
  upperPolar_extent := by
    ext y
    rw [upperPolar_le, mem_upperBounds, Set.forall_mem_image]
    refine ⟨fun hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩, ?_⟩
    · rw [← A.upperBounds_left, mem_upperBounds]
      intro x hx
      exact e.le_iff_le.mp (by simpa only [e.apply_symm_apply] using hy hx)
    · rintro ⟨z, hz, rfl⟩ x hx
      rw [← A.upperBounds_left] at hz
      exact e.monotone (hz hx)
  lowerPolar_intent := by
    ext y
    rw [lowerPolar_le, mem_lowerBounds, Set.forall_mem_image]
    refine ⟨fun hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩, ?_⟩
    · rw [← A.lowerBounds_right, mem_lowerBounds]
      intro x hx
      exact e.le_iff_le.mp (by simpa only [e.apply_symm_apply] using hy hx)
    · rintro ⟨z, hz, rfl⟩ x hx
      rw [← A.lowerBounds_right] at hz
      exact e.monotone (hz hx)

/-- Lift an order isomorphism `e : P ≃o Q` to an order isomorphism `DedekindCut P ≃o DedekindCut Q`.
-/
def cutOrderIsoOfOrderIso {P Q : Type*} [PartialOrder P] [PartialOrder Q] (e : P ≃o Q) :
    DedekindCut P ≃o DedekindCut Q where
  toFun := cutMapOfOrderIso e
  invFun := cutMapOfOrderIso e.symm
  left_inv A := by
    apply DedekindCut.ext
    change e.symm '' (e '' A.left) = A.left
    ext x
    simp
  right_inv B := by
    apply DedekindCut.ext
    change e '' (e.symm '' B.left) = B.left
    ext y
    simp
  map_rel_iff' {A B} := by
    rw [← DedekindCut.left_subset_left_iff, ← DedekindCut.left_subset_left_iff]
    change e '' A.left ⊆ e '' B.left ↔ A.left ⊆ B.left
    exact Set.image_subset_image_iff e.injective

@[simp] theorem left_cutOrderIsoOfOrderIso {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) (A : DedekindCut P) :
    (cutOrderIsoOfOrderIso e A).left = e '' A.left := rfl

@[simp] theorem left_cutOrderIsoOfOrderIso_symm {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) (B : DedekindCut Q) :
    ((cutOrderIsoOfOrderIso e).symm B).left = e.symm '' B.left := rfl

@[simp] theorem cutOrderIsoOfOrderIso_principal {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) (x : P) :
    cutOrderIsoOfOrderIso e (DedekindCut.principal x) = DedekindCut.principal (e x) := by
  apply DedekindCut.ext
  rw [left_cutOrderIsoOfOrderIso, DedekindCut.left_principal, DedekindCut.left_principal]
  ext y
  refine ⟨?_, fun hy ↦ ⟨e.symm y, e.le_iff_le.mp (by simpa using hy), e.apply_symm_apply y⟩⟩
  rintro ⟨z, hz, rfl⟩
  exact e.monotone hz

@[simp] theorem cutOrderIsoOfOrderIso_symm_principal {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) (y : Q) :
    (cutOrderIsoOfOrderIso e).symm (DedekindCut.principal y) =
      DedekindCut.principal (e.symm y) := by
  apply DedekindCut.ext
  rw [left_cutOrderIsoOfOrderIso_symm, DedekindCut.left_principal, DedekindCut.left_principal]
  ext x
  refine ⟨?_, fun hx ↦ ⟨e x, e.symm.le_iff_le.mp (by simpa using hx), e.symm_apply_apply x⟩⟩
  rintro ⟨z, hz, rfl⟩
  exact e.symm.monotone hz

@[simp] theorem cutOrderIsoOfOrderIso_refl_apply {P : Type*} [PartialOrder P]
    (A : DedekindCut P) : cutOrderIsoOfOrderIso (OrderIso.refl P) A = A := by
  apply DedekindCut.ext
  rw [left_cutOrderIsoOfOrderIso]
  simp

private lemma dedekindCut_biSup_mul {L : Type*} [CommResiduatedLattice L]
    {ι : Type*} (p : ι → Prop) (f : ι → DedekindCut L) (B : DedekindCut L) :
    (⨆ (i : ι) (_ : p i), f i) * B = ⨆ (i : ι) (_ : p i), (f i * B) := by
  apply le_antisymm
  · rw [mul_comm, CommResiduatedLattice.mul_le_iff_le_himp]
    refine iSup₂_le fun i hi ↦ ?_
    rw [← CommResiduatedLattice.mul_le_iff_le_himp, mul_comm]
    exact le_iSup₂ (f := fun i _ ↦ f i * B) i hi
  · exact iSup₂_le fun i hi ↦
      ResiduatedLattice.mul_mono (le_iSup₂ (f := fun i _ ↦ f i) i hi) le_rfl

private lemma dedekindCut_mul_biSup {L : Type*} [CommResiduatedLattice L]
    {ι : Type*} (p : ι → Prop) (A : DedekindCut L) (f : ι → DedekindCut L) :
    A * (⨆ (i : ι) (_ : p i), f i) = ⨆ (i : ι) (_ : p i), (A * f i) := by
  rw [mul_comm, dedekindCut_biSup_mul]
  refine iSup_congr fun i ↦ iSup_congr fun _ ↦ mul_comm _ _

private lemma orderIso_map_biSup {α β ι : Type*} [CompleteLattice α] [CompleteLattice β]
    (e : α ≃o β) (p : ι → Prop) (f : ι → α) :
    e (⨆ (i : ι) (_ : p i), f i) = ⨆ (i : ι) (_ : p i), e (f i) := by
  apply le_antisymm
  · rw [← e.symm.le_iff_le, e.symm_apply_apply]
    refine iSup₂_le fun i hi ↦ ?_
    rw [← e.le_iff_le, e.apply_symm_apply]
    exact le_iSup₂ (f := fun i _ ↦ e (f i)) i hi
  · exact iSup₂_le fun i hi ↦ e.monotone (le_iSup₂ (f := fun i _ ↦ f i) i hi)

private lemma cut_eq_biSup_lt_ratIcc (a : unitInterval) :
    dedekindCutRatIccOrderIsoUnitInterval.symm a =
      ⨆ (x : Set.Icc (0 : ℚ) 1) (_ : (x.1 : ℝ) < (a : ℝ)), DedekindCut.principal x := by
  apply le_antisymm
  · rw [← dedekindCutRatIccOrderIsoUnitInterval.le_iff_le,
      dedekindCutRatIccOrderIsoUnitInterval.apply_symm_apply]
    by_contra hnot
    rw [not_le] at hnot
    let b : unitInterval :=
      dedekindCutRatIccOrderIsoUnitInterval
        (⨆ (x : Set.Icc (0 : ℚ) 1) (_ : (x.1 : ℝ) < (a : ℝ)), DedekindCut.principal x)
    obtain ⟨q, hbq, hqa⟩ := exists_rat_btwn (Subtype.coe_lt_coe.mpr hnot)
    have hq0 : (0 : ℚ) ≤ q := Rat.cast_nonneg.mp (b.2.1.trans hbq.le)
    have hq1 : q ≤ 1 := Rat.cast_le.mp (hqa.le.trans (by simpa using a.2.2))
    let u : Set.Icc (0 : ℚ) 1 := ⟨q, hq0, hq1⟩
    have hu : DedekindCut.principal u ≤
        ⨆ (x : Set.Icc (0 : ℚ) 1) (_ : (x.1 : ℝ) < (a : ℝ)), DedekindCut.principal x :=
      le_iSup₂ (f := fun (x : Set.Icc (0 : ℚ) 1) (_ : (x.1 : ℝ) < (a : ℝ)) ↦
        DedekindCut.principal x) u hqa
    have hle := dedekindCutRatIccOrderIsoUnitInterval.monotone hu
    rw [dedekindCutRatIccOrderIsoUnitInterval_principal] at hle
    exact not_lt_of_ge (Subtype.coe_le_coe.mpr hle) hbq
  · exact iSup₂_le fun x hx ↦ DedekindCut.principal_le_iff.mpr hx.le

/-- Order isomorphism between `DedekindCut (Set.Icc (0 : ℚ) 1)` (under `instQ`'s partial order)
and `unitInterval`, whenever `instQ`'s order agrees pointwise with the standard rational order on
`Set.Icc (0 : ℚ) 1`. -/
noncomputable def dedekindCutRatIccOrderIsoUnitIntervalOfAgree
    (instQ : BoundedFLeAlgebra (Set.Icc (0 : ℚ) 1))
    (hord : ∀ x y : Set.Icc (0 : ℚ) 1, @LE.le _ instQ.toLE x y ↔ x.1 ≤ y.1) :
    @DedekindCut (Set.Icc (0 : ℚ) 1) instQ.toPreorder ≃o unitInterval :=
  (@cutOrderIsoOfOrderIso (Set.Icc (0 : ℚ) 1) (Set.Icc (0 : ℚ) 1)
    instQ.toLattice.toPartialOrder inferInstance
    (orderIsoIdOfLeIff instQ.toLattice.toPartialOrder inferInstance hord)).trans
    dedekindCutRatIccOrderIsoUnitInterval

/-- Supremum formula (`IULfp_SSC.tex`, lines 1998–2001) for the transported `BoundedFLeAlgebra`
multiplication on `unitInterval` arising from any `BoundedFLeAlgebra (Set.Icc (0 : ℚ) 1)` whose
lattice order agrees with the standard rational order on `[0,1] ∩ ℚ`. -/
theorem unitInterval_transport_mul_eq_biSup_of_agree
    (instQ : BoundedFLeAlgebra (Set.Icc (0 : ℚ) 1))
    (hord : ∀ x y : Set.Icc (0 : ℚ) 1, @LE.le _ instQ.toLE x y ↔ x.1 ≤ y.1)
    (a b : unitInterval) :
    let instD := @instBoundedFLeAlgebraDedekindCut (Set.Icc (0 : ℚ) 1) instQ.toFLeAlgebra
    let eU := dedekindCutRatIccOrderIsoUnitIntervalOfAgree instQ hord
    let instU := @transportBoundedFLeAlgebra _ unitInterval instD _ _ eU
    let ι := @BoundedFLeEmbedding.comp (Set.Icc (0 : ℚ) 1) _ unitInterval instQ instD instU
      (@orderIsoBoundedFLeEmbedding _ unitInterval instD _ _ eU)
      (@dedekindCutPrincipalBoundedEmbedding _ instQ)
    @HMul.hMul unitInterval unitInterval unitInterval (@instHMul unitInterval instU.toMul) a b =
      ⨆ (x : Set.Icc (0 : ℚ) 1) (_ : (x.1 : ℝ) < (a : ℝ))
        (y : Set.Icc (0 : ℚ) 1) (_ : (y.1 : ℝ) < (b : ℝ)),
        ι (@HMul.hMul (Set.Icc (0 : ℚ) 1) (Set.Icc (0 : ℚ) 1) (Set.Icc (0 : ℚ) 1)
          (@instHMul (Set.Icc (0 : ℚ) 1) instQ.toMul) x y) := by
  dsimp only
  let instD := @instBoundedFLeAlgebraDedekindCut (Set.Icc (0 : ℚ) 1) instQ.toFLeAlgebra
  let eId := orderIsoIdOfLeIff instQ.toLattice.toPartialOrder inferInstance hord
  let eCut := @cutOrderIsoOfOrderIso (Set.Icc (0 : ℚ) 1) (Set.Icc (0 : ℚ) 1)
    instQ.toLattice.toPartialOrder inferInstance eId
  let eU := dedekindCutRatIccOrderIsoUnitIntervalOfAgree instQ hord
  have hcut : ∀ c : unitInterval,
      eU.symm c = ⨆ (x : Set.Icc (0 : ℚ) 1) (_ : (x.1 : ℝ) < (c : ℝ)),
        @DedekindCut.principal (Set.Icc (0 : ℚ) 1) instQ.toPreorder x := by
    intro c
    change eCut.symm (dedekindCutRatIccOrderIsoUnitInterval.symm c) = _
    rw [cut_eq_biSup_lt_ratIcc c]
    rw [@orderIso_map_biSup (DedekindCut (Set.Icc (0 : ℚ) 1))
      (@DedekindCut (Set.Icc (0 : ℚ) 1) instQ.toPreorder) _
      inferInstance inferInstance eCut.symm]
    refine iSup_congr fun x ↦ iSup_congr fun _ ↦ ?_
    exact @cutOrderIsoOfOrderIso_symm_principal _ _ instQ.toLattice.toPartialOrder
      inferInstance eId x
  have hmul :
      @HMul.hMul _ _ _ (@instHMul _ instD.toMul) (eU.symm a) (eU.symm b) =
        ⨆ (x : Set.Icc (0 : ℚ) 1) (_ : (x.1 : ℝ) < (a : ℝ))
          (y : Set.Icc (0 : ℚ) 1) (_ : (y.1 : ℝ) < (b : ℝ)),
          @DedekindCut.principal (Set.Icc (0 : ℚ) 1) instQ.toPreorder
            (@HMul.hMul (Set.Icc (0 : ℚ) 1) (Set.Icc (0 : ℚ) 1) (Set.Icc (0 : ℚ) 1)
              (@instHMul (Set.Icc (0 : ℚ) 1) instQ.toMul) x y) := by
    rw [hcut a, hcut b]
    rw [@dedekindCut_biSup_mul _ instQ.toCommResiduatedLattice]
    refine iSup_congr fun x ↦ iSup_congr fun _ ↦ ?_
    rw [@dedekindCut_mul_biSup _ instQ.toCommResiduatedLattice]
    refine iSup_congr fun y ↦ iSup_congr fun _ ↦ ?_
    exact (@DedekindCut.principal_mul (Set.Icc (0 : ℚ) 1) instQ.toCommResiduatedLattice x y).symm
  change eU (@HMul.hMul _ _ _ (@instHMul _ instD.toMul) (eU.symm a) (eU.symm b)) = _
  rw [hmul, @orderIso_map_biSup (@DedekindCut (Set.Icc (0 : ℚ) 1) instQ.toPreorder)
    unitInterval _ inferInstance inferInstance eU]
  refine iSup_congr fun x ↦ iSup_congr fun _ ↦ ?_
  rw [@orderIso_map_biSup (@DedekindCut (Set.Icc (0 : ℚ) 1) instQ.toPreorder)
    unitInterval _ inferInstance inferInstance eU]
  rfl

/-- Direct specialization of the supremum formula (`IULfp_SSC.tex`, lines 1998–2001) when
`Set.Icc (0 : ℚ) 1` receives its `BoundedFLeAlgebra` by transporting along an order isomorphism
`e₀ : α ≃o Set.Icc (0 : ℚ) 1`, and `unitInterval` receives its `BoundedFLeAlgebra` along
`dedekindCutRatIccOrderIsoUnitInterval`. -/
theorem unitInterval_transport_mul_eq_biSup {α : Type*} [BoundedFLeAlgebra α]
    (e₀ : α ≃o Set.Icc (0 : ℚ) 1) (a b : unitInterval) :
    let instQ := transportBoundedFLeAlgebra e₀
    let instD := @instBoundedFLeAlgebraDedekindCut (Set.Icc (0 : ℚ) 1) instQ.toFLeAlgebra
    let instU := @transportBoundedFLeAlgebra _ unitInterval instD _ _
      dedekindCutRatIccOrderIsoUnitInterval
    let ι := @BoundedFLeEmbedding.comp (Set.Icc (0 : ℚ) 1) _ unitInterval instQ instD instU
      (@orderIsoBoundedFLeEmbedding _ unitInterval instD _ _
        dedekindCutRatIccOrderIsoUnitInterval)
      (@dedekindCutPrincipalBoundedEmbedding _ instQ)
    @HMul.hMul unitInterval unitInterval unitInterval (@instHMul unitInterval instU.toMul) a b =
      ⨆ (x : Set.Icc (0 : ℚ) 1) (_ : (x.1 : ℝ) < (a : ℝ))
        (y : Set.Icc (0 : ℚ) 1) (_ : (y.1 : ℝ) < (b : ℝ)),
        ι (@HMul.hMul (Set.Icc (0 : ℚ) 1) (Set.Icc (0 : ℚ) 1) (Set.Icc (0 : ℚ) 1)
          (@instHMul (Set.Icc (0 : ℚ) 1) instQ.toMul) x y) := by
  dsimp only
  let instQ := transportBoundedFLeAlgebra e₀
  let instD := @instBoundedFLeAlgebraDedekindCut (Set.Icc (0 : ℚ) 1) instQ.toFLeAlgebra
  change dedekindCutRatIccOrderIsoUnitInterval
      (@HMul.hMul _ _ _ (@instHMul _ instD.toMul)
        (dedekindCutRatIccOrderIsoUnitInterval.symm a)
        (dedekindCutRatIccOrderIsoUnitInterval.symm b)) = _
  have hmul :
      @HMul.hMul _ _ _ (@instHMul _ instD.toMul)
        (dedekindCutRatIccOrderIsoUnitInterval.symm a)
        (dedekindCutRatIccOrderIsoUnitInterval.symm b) =
          ⨆ (x : Set.Icc (0 : ℚ) 1) (_ : (x.1 : ℝ) < (a : ℝ))
            (y : Set.Icc (0 : ℚ) 1) (_ : (y.1 : ℝ) < (b : ℝ)),
            DedekindCut.principal
              (@HMul.hMul (Set.Icc (0 : ℚ) 1) (Set.Icc (0 : ℚ) 1) (Set.Icc (0 : ℚ) 1)
                (@instHMul (Set.Icc (0 : ℚ) 1) instQ.toMul) x y) := by
    rw [cut_eq_biSup_lt_ratIcc a, cut_eq_biSup_lt_ratIcc b]
    rw [@dedekindCut_biSup_mul _ instQ.toCommResiduatedLattice]
    refine iSup_congr fun x ↦ iSup_congr fun _ ↦ ?_
    rw [@dedekindCut_mul_biSup _ instQ.toCommResiduatedLattice]
    refine iSup_congr fun y ↦ iSup_congr fun _ ↦ ?_
    exact (@DedekindCut.principal_mul (Set.Icc (0 : ℚ) 1) instQ.toCommResiduatedLattice x y).symm
  rw [hmul, orderIso_map_biSup dedekindCutRatIccOrderIsoUnitInterval]
  refine iSup_congr fun x ↦ iSup_congr fun _ ↦ ?_
  rw [orderIso_map_biSup dedekindCutRatIccOrderIsoUnitInterval]
  rfl

end UnitIntervalSupFormula

end UnitIntervalIsoAndTransport

section Remark4_8

/-- Any linearly ordered abelian group `(G, ≤, *, 1)` forms an $\mathrm{FL}_e$-algebra with
`x ⇨ y := y * x⁻¹` and `falsum := 1`. Declared `@[instance_reducible]` (not a global instance)
to avoid diamonds with `Multiplicative.instCommResiduatedLatticeInt`. -/
@[instance_reducible]
def fleAlgebraOfOrderedCommGroup (G : Type*) [CommGroup G] [LinearOrder G] [IsOrderedMonoid G] :
    FLeAlgebra G where
  himp x y := y * x⁻¹
  falsum := 1
  mul_le_iff_le_himp {x y z} := by
    change x * y ≤ z ↔ y ≤ z * x⁻¹
    rw [mul_comm x y]
    conv_rhs => rw [← mul_le_mul_iff_right x]
    simp [mul_assoc]

theorem fleAlgebraOfOrderedCommGroup_himp {G : Type*} [CommGroup G] [LinearOrder G]
    [IsOrderedMonoid G] (x y : G) :
    @HImp.himp G (fleAlgebraOfOrderedCommGroup G).toHImp x y = y * x⁻¹ := rfl

theorem fleAlgebraOfOrderedCommGroup_falsum {G : Type*} [CommGroup G] [LinearOrder G]
    [IsOrderedMonoid G] :
    @FLeAlgebra.falsum G (fleAlgebraOfOrderedCommGroup G) = 1 := rfl

theorem fleAlgebraOfOrderedCommGroup_resCompl {G : Type*} [CommGroup G] [LinearOrder G]
    [IsOrderedMonoid G] (x : G) :
    @resCompl G (fleAlgebraOfOrderedCommGroup G) x = x⁻¹ := by
  change (1 : G) * x⁻¹ = x⁻¹
  exact one_mul x⁻¹

/-- Every linearly ordered abelian group under `fleAlgebraOfOrderedCommGroup` is involutive. -/
theorem isInvolutiveFLe_ofOrderedCommGroup (G : Type*) [CommGroup G] [LinearOrder G]
    [IsOrderedMonoid G] :
    @IsInvolutiveFLe G (fleAlgebraOfOrderedCommGroup G) := by
  refine @IsInvolutiveFLe.mk G (fleAlgebraOfOrderedCommGroup G) (fun x ↦ ?_)
  rw [fleAlgebraOfOrderedCommGroup_resCompl, fleAlgebraOfOrderedCommGroup_resCompl, inv_inv]

/-- Every linearly ordered abelian group under `fleAlgebraOfOrderedCommGroup` is odd. -/
theorem isOddFLe_ofOrderedCommGroup (G : Type*) [CommGroup G] [LinearOrder G]
    [IsOrderedMonoid G] :
    @IsOddFLe G (fleAlgebraOfOrderedCommGroup G) := by
  refine @IsOddFLe.mk G (fleAlgebraOfOrderedCommGroup G) ?_
  change @resCompl G (fleAlgebraOfOrderedCommGroup G) 1 = 1
  rw [fleAlgebraOfOrderedCommGroup_resCompl, inv_one]

/-- Every linearly ordered abelian group under `fleAlgebraOfOrderedCommGroup` is linear. -/
theorem isLinearFLe_ofOrderedCommGroup (G : Type*) [CommGroup G] [LinearOrder G]
    [IsOrderedMonoid G] :
    @IsLinearFLe G (fleAlgebraOfOrderedCommGroup G).toCommResiduatedLattice :=
  @IsLinearFLe.mk G (fleAlgebraOfOrderedCommGroup G).toCommResiduatedLattice le_total

/-- Every linearly ordered abelian group under `fleAlgebraOfOrderedCommGroup` is
idempotent-symmetric (its only idempotent is `1`). -/
theorem isIdempSymmetric_ofOrderedCommGroup (G : Type*) [CommGroup G] [LinearOrder G]
    [IsOrderedMonoid G] :
    @IsIdempSymmetric G (fleAlgebraOfOrderedCommGroup G) := by
  intro x hx
  have hx1 : x = 1 := by
    have h := congrArg (· * x⁻¹) hx
    simpa [mul_assoc] using h
  subst hx1
  change @resCompl G (fleAlgebraOfOrderedCommGroup G) 1 *
    @resCompl G (fleAlgebraOfOrderedCommGroup G) 1 =
    @resCompl G (fleAlgebraOfOrderedCommGroup G) 1
  rw [fleAlgebraOfOrderedCommGroup_resCompl, inv_one, mul_one]

/-- The lexicographic $o$-group `Multiplicative (ℤ ×ₗ ℝ)` belongs to
$\mathfrak{I}^{\mathfrak{c}}_{\mathfrak{0},\mathfrak{symm}}$: it is a nontrivial odd involutive
idempotent-symmetric $\mathrm{FL}_e$-chain (`IULfp_SSC.tex`, Remark 4.8). -/
theorem remark4_8_lexGroup_in_idempSymm :
    let inst := fleAlgebraOfOrderedCommGroup (Multiplicative (ℤ ×ₗ ℝ))
    Nontrivial (Multiplicative (ℤ ×ₗ ℝ)) ∧
      @IsInvolutiveFLe _ inst ∧
      @IsOddFLe _ inst ∧
      @IsLinearFLe _ inst.toCommResiduatedLattice ∧
      @IsIdempSymmetric _ inst :=
  ⟨⟨⟨Multiplicative.ofAdd (toLex (0, 0)), Multiplicative.ofAdd (toLex (1, 0)), fun h ↦ by
      have h' : (0 : ℤ) = 1 := congrArg (fun x ↦ (ofLex (Multiplicative.toAdd x)).1) h
      omega⟩⟩,
    isInvolutiveFLe_ofOrderedCommGroup _,
    isOddFLe_ofOrderedCommGroup _,
    isLinearFLe_ofOrderedCommGroup _,
    isIdempSymmetric_ofOrderedCommGroup _⟩

private lemma remark4_8_isNormalCut :
    Order.IsNormalCut
      {x : Multiplicative (ℤ ×ₗ ℝ) | (ofLex x.toAdd).1 ≤ (0 : ℤ)} := by
  let S : Set (Multiplicative (ℤ ×ₗ ℝ)) := {x | (ofLex x.toAdd).1 ≤ (0 : ℤ)}
  have hub : upperBounds S = {y : Multiplicative (ℤ ×ₗ ℝ) | (1 : ℤ) ≤ (ofLex y.toAdd).1} := by
    ext y
    rw [mem_upperBounds, Set.mem_ofPred_eq]
    refine ⟨fun hy ↦ ?_, fun hy x hx ↦ ?_⟩
    · by_contra hnot
      have hy0 : (ofLex y.toAdd).1 ≤ 0 := by omega
      let x : Multiplicative (ℤ ×ₗ ℝ) := Multiplicative.ofAdd (toLex (0, (ofLex y.toAdd).2 + 1))
      have hxS : x ∈ S := by
        change (0 : ℤ) ≤ 0
        exact le_rfl
      have hxy : x ≤ y := hy x hxS
      have hlex : x.toAdd ≤ y.toAdd := hxy
      rcases Prod.Lex.le_iff.mp hlex with hlt | ⟨_, hle⟩
      · change (0 : ℤ) < (ofLex y.toAdd).1 at hlt
        omega
      · change (ofLex y.toAdd).2 + 1 ≤ (ofLex y.toAdd).2 at hle
        linarith
    · exact Prod.Lex.le_iff.mpr (Or.inl (lt_of_le_of_lt hx (lt_of_lt_of_le Int.zero_lt_one hy)))
  rw [Order.isNormalCut_iff, hub]
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (fun x hx y hy ↦ ?_)
  · by_contra hnot
    rw [Set.mem_ofPred_eq, not_le] at hnot
    let y : Multiplicative (ℤ ×ₗ ℝ) :=
      Multiplicative.ofAdd (toLex ((ofLex x.toAdd).1, (ofLex x.toAdd).2 - 1))
    have hyub : y ∈ {y : Multiplicative (ℤ ×ₗ ℝ) | (1 : ℤ) ≤ (ofLex y.toAdd).1} := by
      change (1 : ℤ) ≤ (ofLex x.toAdd).1
      omega
    have hxy : x ≤ y := hx hyub
    rcases Prod.Lex.le_iff.mp (show x.toAdd ≤ y.toAdd from hxy) with hlt | ⟨_, hle⟩
    · exact lt_irrefl _ hlt
    · change (ofLex x.toAdd).2 ≤ (ofLex x.toAdd).2 - 1 at hle
      linarith
  · exact Prod.Lex.le_iff.mpr (Or.inl (lt_of_le_of_lt hx (lt_of_lt_of_le Int.zero_lt_one hy)))

/-- **Remark 4.8 (`IULfp_SSC.tex`, lines 2008–2015)**: Idempotent symmetry is not inherited by the
Dedekind–MacNeille completion of `Multiplicative (ℤ ×ₗ ℝ)`. The normal cut `A` with
`A.left = {x | (ofLex x.toAdd).1 ≤ 0}` satisfies `A * A = A`, yet `(resCompl A) * (resCompl A) ≠
resCompl A`. -/
theorem remark4_8_not_isIdempSymmetric_macneille :
    ¬ @IsIdempSymmetric (DedekindCut (Multiplicative (ℤ ×ₗ ℝ)))
      (@instFLeAlgebraDedekindCut _ (fleAlgebraOfOrderedCommGroup (Multiplicative (ℤ ×ₗ ℝ)))) := by
  let _ := fleAlgebraOfOrderedCommGroup (Multiplicative (ℤ ×ₗ ℝ))
  intro hsymm
  let S : Set (Multiplicative (ℤ ×ₗ ℝ)) := {x | (ofLex x.toAdd).1 ≤ (0 : ℤ)}
  let A : DedekindCut (Multiplicative (ℤ ×ₗ ℝ)) :=
    (DedekindCut.normalCutOrderIso (Multiplicative (ℤ ×ₗ ℝ))).symm ⟨S, remark4_8_isNormalCut⟩
  have hAA : A * A = A := by
    apply DedekindCut.ext
    rw [DedekindCut.left_mul]
    have himg : Set.image2 (· * ·) A.left A.left = A.left := by
      ext z
      refine ⟨?_, fun hz ↦ ⟨z, hz, 1, ?_, mul_one z⟩⟩
      · rintro ⟨x, hx, y, hy, rfl⟩
        change (ofLex (x.toAdd + y.toAdd)).1 ≤ 0
        have hx' : (ofLex x.toAdd).1 ≤ 0 := hx
        have hy' : (ofLex y.toAdd).1 ≤ 0 := hy
        have hsum : (ofLex (x.toAdd + y.toAdd)).1 = (ofLex x.toAdd).1 + (ofLex y.toAdd).1 := rfl
        omega
      · change (0 : ℤ) ≤ 0
        exact le_rfl
    rw [himg]
    exact Order.isNormalCut_iff.mp remark4_8_isNormalCut
  have hcomp := hsymm A hAA
  let b : Multiplicative (ℤ ×ₗ ℝ) := Multiplicative.ofAdd (toLex ((-1 : ℤ), (-1 : ℝ)))
  let u : Multiplicative (ℤ ×ₗ ℝ) := Multiplicative.ofAdd (toLex ((-1 : ℤ), (0 : ℝ)))
  have hu_mem : u ∈ (resCompl A).left := by
    rw [left_resCompl_dedekindCut, fleAlgebraOfOrderedCommGroup_resCompl, ← A.upperBounds_left,
      mem_upperBounds]
    intro x hx
    have hx' : (ofLex x.toAdd).1 ≤ 0 := hx
    have hlt : (ofLex x.toAdd).1 < (ofLex (u⁻¹).toAdd).1 := by
      change (ofLex x.toAdd).1 < -((-1 : ℤ))
      omega
    exact Prod.Lex.le_iff.mpr (Or.inl hlt)
  have hb_ub : b ∈ upperBounds (Set.image2 (· * ·) (resCompl A).left (resCompl A).left) := by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [left_resCompl_dedekindCut, fleAlgebraOfOrderedCommGroup_resCompl, ← A.upperBounds_left,
      mem_upperBounds] at hx hy
    have hx1 : (ofLex x.toAdd).1 ≤ -1 := by
      have h2x : Multiplicative.ofAdd (toLex ((0 : ℤ), -(ofLex x.toAdd).2 + 1)) ∈ A.left := by
        change (0 : ℤ) ≤ 0; exact le_rfl
      have h' := hx _ h2x
      rcases Prod.Lex.le_iff.mp (show (toLex ((0 : ℤ), -(ofLex x.toAdd).2 + 1)) ≤ (-x.toAdd)
          from h') with hlt2 | ⟨_, hle2⟩
      · change (0 : ℤ) < -(ofLex x.toAdd).1 at hlt2
        omega
      · change -(ofLex x.toAdd).2 + 1 ≤ -(ofLex x.toAdd).2 at hle2
        linarith
    have hy1 : (ofLex y.toAdd).1 ≤ -1 := by
      have h2y : Multiplicative.ofAdd (toLex ((0 : ℤ), -(ofLex y.toAdd).2 + 1)) ∈ A.left := by
        change (0 : ℤ) ≤ 0; exact le_rfl
      have h' := hy _ h2y
      rcases Prod.Lex.le_iff.mp (show (toLex ((0 : ℤ), -(ofLex y.toAdd).2 + 1)) ≤ (-y.toAdd)
          from h') with hlt2 | ⟨_, hle2⟩
      · change (0 : ℤ) < -(ofLex y.toAdd).1 at hlt2
        omega
      · change -(ofLex y.toAdd).2 + 1 ≤ -(ofLex y.toAdd).2 at hle2
        linarith
    have hprod : (ofLex (x * y).toAdd).1 < (ofLex b.toAdd).1 := by
      change (ofLex x.toAdd).1 + (ofLex y.toAdd).1 < -1
      omega
    exact Prod.Lex.le_iff.mpr (Or.inl hprod)
  have hu_in_mul : u ∈ ((resCompl A) * (resCompl A)).left := hcomp.symm ▸ hu_mem
  rw [DedekindCut.left_mul] at hu_in_mul
  have hub : u ≤ b := hu_in_mul hb_ub
  rcases Prod.Lex.le_iff.mp (show u.toAdd ≤ b.toAdd from hub) with hlt | ⟨_, hle⟩
  · change (-1 : ℤ) < -1 at hlt
    omega
  · change (0 : ℝ) ≤ -1 at hle
    linarith

end Remark4_8

end Papers.arxiv_2312_05845
