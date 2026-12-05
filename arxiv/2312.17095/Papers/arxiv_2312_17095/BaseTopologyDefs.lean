module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Iosif Petrakis, "Topologies of open complemented subsets", arXiv:2312.17095 (v1),
https://arxiv.org/abs/2312.17095. Original paper copyright (c) 2023 Iosif Petrakis, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2312_17095.GeneralTopology
public import Papers.arxiv_2312_17095.MetricContinuityDefs

import Mathlib.Tactic.Linarith

/-!
# Bases for `cs`-Topologies: Induced Equalities, Inequalities, and Metric Bases

Formalization of the first half of Section 9 ("`cs`-Topologies induced by bases", lines 3794–3954)
of Iosif Petrakis, "Topologies of open complemented subsets" (`arXiv:2312.17095v1`), under
standard Lean axioms:

* Induced equality `=_ℬ` (`BaseEq`), inequality `≠_ℬ` (`BaseIneqAt`, `BaseIneq`), canonical-point
  characterizations under `[IsSymmIneq X]`, `Setoid`/`Ineq` structures (`baseEqSetoid`,
  `baseOrigIneq`, `baseInducedIneq`), point separation / `0`-tightness (`SeparatesPoints`,
  `IsZeroTightBaseIneq`), co-separation (`CoseparatesPoints`), cotransitivity (`IsCotransBase`),
  `∅_ℬ` (`baseExtEmpty`), strongly extensional pairs (`ExtSubset.PairIneq`,
  `ExtSubset.IsStronglyExtPair`), and metric-ball equivalences (`eq_iff_baseEq_metricBallSet`,
  `dist_pos_iff_baseIneq_metricBallSet`, `isCotransBase_metricBallSet`).
* Bases `(ℬ, β_X, β_{∅_X}, β_ℬ)` (`CSBase`), covering base-moduli (`CSBase.IsCoveringTop`,
  `CSBase.IsCoveringBot`, `CSBase.IsCoveringInter`, `CSBase.IsCovering`), `CSBSpace`, the metric
  base (`CompSubset.metricBallInter`, `CSBase.ofMetric`, `CSBSpace.ofMetric`,
  `CSBase.isCovering_ofMetric`, `CSBase.ofMetric_real_βInter_eq`), pullback ball-intersection
  identities (`rem_pcont5_both_le_preimage`, `rem_pcont5_of_monotone`), and sharpness witnesses.

## Source correspondence & errata

* `main.tex`, Section 9 (`\label{sec: csbtop}`, lines 3794–3954):
  `\label{def: eqineqB}`, `\label{rem: B1}`, lines 3857–3869, `\label{rem: metriceqineq}`,
  `\label{def: csbase}`, lines 3892–3909, `\label{rem: metricbase}`, and `\label{rem: pcont5}`.
* Errata: (1) `\label{def: eqineqB}` canonical-point formulas require `[IsSymmIneq X]`, and
  `BaseIneq ℬ` is extensional wrt `=_X` (`isExtIneq_baseOrigIneq`) while extensionality wrt `=_ℬ`
  can fail without `1`-tightness (`not_isExtIneq_baseInducedIneq_real`); (2) `\label{rem: B1}`(ii)
  writes `x =_X x'` for `x ≠_X x'` (`not_baseIneq_imp_equiv_real`) and needs `[IsSymmIneq X]`
  (`not_baseIneq_imp_ineq_without_symm`), and line 3863 writes "complemented" for "extensional";
  (3) `\label{rem: metricbase}` depends on ball presentation on `[0, 1]`
  (`not_wellDefined_metricBallInter_unitInterval`), resolved by `CSBase.ofMetric` and canonical on
  `ℝ` (`CSBase.ofMetric_real_βInter_eq`); (4) `\label{rem: pcont5}` requires monotone `ω_{f, u}`
  (`not_rem_pcont5_without_monotone_real`, `rem_pcont5_of_monotone`), `f⁻¹(B(y, ε))` need not lie
  in `B(X)` (`exists_preimage_metricBall_notMem_metricBallSet_real`), and line 3948 writes
  `B(y, δ)` for `B(y', δ)`.
-/

public section

namespace Papers.arxiv_2312_17095

open scoped Papers.arxiv_2312_17095

universe u v

attribute [local instance 100] metricIneq isExtIneq_metricIneq isTightIneq_metricIneq
  isApartness_metricIneq isSymmIneq_metricIneq isCotransIneq_metricIneq

/-! ### Canonical equality and inequality induced by a collection of complemented subsets -/

section BaseEqIneq

variable {X : Type u} [Ineq X]

/-- Canonical equality `x =_ℬ x'` induced by `ℬ`: `∀ B ∈ ℬ, x ∈ B¹ ↔ x' ∈ B¹`. -/
def BaseEq (ℬ : ExtSubset (CompSubset X)) (x x' : X) : Prop := ∀ B ∈ ℬ, x ∈ B.pos ↔ x' ∈ B.pos
theorem baseEq_def (ℬ : ExtSubset (CompSubset X)) (x x' : X) :
    BaseEq ℬ x x' ↔ ∀ B ∈ ℬ, x ∈ B.pos ↔ x' ∈ B.pos := by rfl
@[grind =] theorem baseEq_iff {ℬ : ExtSubset (CompSubset X)} {x x' : X} :
    BaseEq ℬ x x' ↔ ∀ B ∈ ℬ, x ∈ B.pos ↔ x' ∈ B.pos := by rfl
/-- Reflexivity of `BaseEq ℬ`. -/
@[simp] theorem BaseEq.refl (ℬ : ExtSubset (CompSubset X)) (x : X) : BaseEq ℬ x x :=
  fun _ _ ↦ Iff.rfl
/-- Symmetry of `BaseEq ℬ`. -/
theorem BaseEq.symm {ℬ : ExtSubset (CompSubset X)} {x x' : X} (h : BaseEq ℬ x x') :
    BaseEq ℬ x' x := fun B hB ↦ (h B hB).symm
/-- Transitivity of `BaseEq ℬ`. -/
theorem BaseEq.trans {ℬ : ExtSubset (CompSubset X)} {x y z : X}
    (hxy : BaseEq ℬ x y) (hyz : BaseEq ℬ y z) : BaseEq ℬ x z :=
  fun B hB ↦ (hxy B hB).trans (hyz B hB)

/-- Inequality `x ≠_B x'` witnessed by `B`: `(x ∈ B¹ ∧ x' ∈ B⁰) ∨ (x' ∈ B¹ ∧ x ∈ B⁰)`. -/
def BaseIneqAt (B : CompSubset X) (x x' : X) : Prop :=
  (x ∈ B.pos ∧ x' ∈ B.neg) ∨ (x' ∈ B.pos ∧ x ∈ B.neg)
theorem baseIneqAt_def (B : CompSubset X) (x x' : X) :
    BaseIneqAt B x x' ↔ (x ∈ B.pos ∧ x' ∈ B.neg) ∨ (x' ∈ B.pos ∧ x ∈ B.neg) := by rfl
@[grind =] theorem baseIneqAt_iff {B : CompSubset X} {x x' : X} :
    BaseIneqAt B x x' ↔ (x ∈ B.pos ∧ x' ∈ B.neg) ∨ (x' ∈ B.pos ∧ x ∈ B.neg) := by rfl
/-- Symmetry of `BaseIneqAt B`. -/
theorem BaseIneqAt.symm {B : CompSubset X} {x x' : X} (h : BaseIneqAt B x x') :
    BaseIneqAt B x' x := Or.symm h
/-- Irreflexivity of `BaseIneqAt B`. -/
@[simp] theorem not_baseIneqAt_self (B : CompSubset X) (x : X) : ¬ BaseIneqAt B x x := by
  rintro (⟨hx1, hx0⟩ | ⟨hx1, hx0⟩) <;> exact Ineq.irrefl x (B.disj x hx1 x hx0)
/-- Extensionality of `BaseIneqAt B` with respect to `≈` on `X`. -/
theorem BaseIneqAt.ext {B : CompSubset X} {x x' y y' : X}
    (hx : x ≈ x') (hy : y ≈ y') (h : BaseIneqAt B x y) : BaseIneqAt B x' y' :=
  h.imp (fun ⟨hx1, hy0⟩ ↦ ⟨B.pos.isExt hx hx1, B.neg.isExt hy hy0⟩)
    (fun ⟨hy1, hx0⟩ ↦ ⟨B.pos.isExt hy hy1, B.neg.isExt hx hx0⟩)

/-- Canonical inequality `x ≠_ℬ x'` induced by `ℬ`: `∃ B ∈ ℬ, BaseIneqAt B x x'`. -/
def BaseIneq (ℬ : ExtSubset (CompSubset X)) (x x' : X) : Prop := ∃ B ∈ ℬ, BaseIneqAt B x x'
theorem baseIneq_def (ℬ : ExtSubset (CompSubset X)) (x x' : X) :
    BaseIneq ℬ x x' ↔ ∃ B ∈ ℬ, BaseIneqAt B x x' := by rfl
@[grind =] theorem baseIneq_iff {ℬ : ExtSubset (CompSubset X)} {x x' : X} :
    BaseIneq ℬ x x' ↔ ∃ B ∈ ℬ, BaseIneqAt B x x' := by rfl
/-- Symmetry of `BaseIneq ℬ`. -/
theorem BaseIneq.symm {ℬ : ExtSubset (CompSubset X)} {x x' : X} (h : BaseIneq ℬ x x') :
    BaseIneq ℬ x' x := let ⟨B, hB, hxy⟩ := h; ⟨B, hB, hxy.symm⟩
/-- Points equivalent under `BaseEq ℬ` cannot stand in `BaseIneq ℬ`. -/
theorem BaseEq.not_baseIneq {ℬ : ExtSubset (CompSubset X)} {x x' : X}
    (heq : BaseEq ℬ x x') : ¬ BaseIneq ℬ x x' := by
  rintro ⟨B, hB, ⟨hx1, hx'0⟩ | ⟨hx'1, hx0⟩⟩
  · exact Ineq.irrefl x' (B.disj x' ((heq B hB).mp hx1) x' hx'0)
  · exact Ineq.irrefl x (B.disj x ((heq B hB).mpr hx'1) x hx0)
/-- Irreflexivity of `BaseIneq ℬ`. -/
@[simp] theorem not_baseIneq_self (ℬ : ExtSubset (CompSubset X)) (x : X) : ¬ BaseIneq ℬ x x :=
  (BaseEq.refl ℬ x).not_baseIneq
/-- Extensionality of `BaseIneq ℬ` with respect to `≈` on `X`. -/
theorem BaseIneq.ext {ℬ : ExtSubset (CompSubset X)} {x x' y y' : X}
    (hx : x ≈ x') (hy : y ≈ y') (h : BaseIneq ℬ x y) : BaseIneq ℬ x' y' :=
  let ⟨B, hB, hxy⟩ := h; ⟨B, hB, hxy.ext hx hy⟩
/-- Equivalence invariance of `BaseIneq ℬ` with respect to `≈` on `X`. -/
theorem BaseIneq.congr {ℬ : ExtSubset (CompSubset X)} {x x' y y' : X}
    (hx : x ≈ x') (hy : y ≈ y') : BaseIneq ℬ x y ↔ BaseIneq ℬ x' y' :=
  ⟨BaseIneq.ext hx hy, BaseIneq.ext (Setoid.symm hx) (Setoid.symm hy)⟩
/-- For every `x, x' : X`, `x ≈ x'` implies `BaseEq ℬ x x'`. -/
theorem BaseEq.of_equiv {ℬ : ExtSubset (CompSubset X)} {x x' : X} (h : x ≈ x') :
    BaseEq ℬ x x' := fun B _ ↦ B.pos.mem_congr h

/-- The `Setoid` structure on `X` given by `BaseEq ℬ`. -/
@[instance_reducible] def baseEqSetoid (ℬ : ExtSubset (CompSubset X)) : Setoid X :=
  ⟨BaseEq ℬ, ⟨BaseEq.refl ℬ, BaseEq.symm, BaseEq.trans⟩⟩
theorem baseEqSetoid_equiv_def (ℬ : ExtSubset (CompSubset X)) (x x' : X) :
    @HasEquiv.Equiv X (@instHasEquivOfSetoid X (baseEqSetoid ℬ)) x x' ↔ BaseEq ℬ x x' := by rfl

/-- The `Ineq` structure on `X` pairing the original setoid on `X` with `BaseIneq ℬ`. -/
@[instance_reducible] def baseOrigIneq (ℬ : ExtSubset (CompSubset X)) : Ineq X :=
  { Ineq.toSetoid with
    ineq := BaseIneq ℬ, irrefl_of_equiv := fun h ↦ (BaseEq.of_equiv h).not_baseIneq }
theorem baseOrigIneq_ineq_def (ℬ : ExtSubset (CompSubset X)) (x x' : X) :
    @Ineq.ineq X (baseOrigIneq ℬ) x x' ↔ BaseIneq ℬ x x' := by rfl
/-- `BaseIneq ℬ` is extensional with respect to the original equality `≈` on `X`. -/
theorem isExtIneq_baseOrigIneq (ℬ : ExtSubset (CompSubset X)) : @IsExtIneq X (baseOrigIneq ℬ) :=
  @IsExtIneq.mk X (baseOrigIneq ℬ) fun hx hy h ↦ h.ext hx hy
/-- `BaseIneq ℬ` is symmetric on `(X, ≈)`. -/
theorem isSymmIneq_baseOrigIneq (ℬ : ExtSubset (CompSubset X)) : @IsSymmIneq X (baseOrigIneq ℬ) :=
  @IsSymmIneq.mk X (baseOrigIneq ℬ) fun h ↦ h.symm

/-- The `Ineq` structure on `X` pairing `BaseEq ℬ` with `BaseIneq ℬ`. -/
@[instance_reducible] def baseInducedIneq (ℬ : ExtSubset (CompSubset X)) : Ineq X :=
  { baseEqSetoid ℬ with ineq := BaseIneq ℬ, irrefl_of_equiv := fun h ↦ h.not_baseIneq }
theorem baseInducedIneq_ineq_def (ℬ : ExtSubset (CompSubset X)) (x x' : X) :
    @Ineq.ineq X (baseInducedIneq ℬ) x x' ↔ BaseIneq ℬ x x' := by rfl
/-- `BaseIneq ℬ` is symmetric with respect to `baseInducedIneq ℬ`. -/
theorem isSymmIneq_baseInducedIneq (ℬ : ExtSubset (CompSubset X)) :
    @IsSymmIneq X (baseInducedIneq ℬ) := @IsSymmIneq.mk X (baseInducedIneq ℬ) fun h ↦ h.symm
/-- When every `B ∈ ℬ` is `1`-tight, `BaseIneq ℬ` is extensional with respect to `BaseEq ℬ`. -/
theorem isExtIneq_baseInducedIneq_of_isOneTight {ℬ : ExtSubset (CompSubset X)}
    (ht : ∀ B ∈ ℬ, B.IsOneTight) : @IsExtIneq X (baseInducedIneq ℬ) := by
  refine @IsExtIneq.mk X (baseInducedIneq ℬ) fun {x x' y y'} hx hy ⟨B, hB, hxy⟩ ↦ ⟨B, hB, ?_⟩
  have hneg : ∀ {u v : X}, BaseEq ℬ u v → u ∈ B.neg → v ∈ B.neg := fun huv hu0 ↦
    ht B hB _ fun hv1 ↦ Ineq.irrefl _ (B.disj _ ((huv B hB).mpr hv1) _ hu0)
  exact hxy.imp (fun ⟨hx1, hy0⟩ ↦ ⟨(hx B hB).mp hx1, hneg hy hy0⟩)
    (fun ⟨hy1, hx0⟩ ↦ ⟨(hy B hB).mp hy1, hneg hx hx0⟩)

/-- Canonical-point characterization of `BaseEq ℬ` under `[IsExtIneq X] [IsSymmIneq X]`. -/
theorem baseEq_iff_canonPoint [IsExtIneq X] [IsSymmIneq X]
    (ℬ : ExtSubset (CompSubset X)) (x x' : X) : BaseEq ℬ x x' ↔
      ∀ B ∈ ℬ, (CompSubset.canonPoint x).PointMem B ↔ (CompSubset.canonPoint x').PointMem B := by
  simp only [BaseEq, CompSubset.pointMem_def, CompSubset.canonPoint_le_iff]
/-- Canonical-point characterization of `BaseIneqAt B` under `[IsExtIneq X] [IsSymmIneq X]`. -/
theorem baseIneqAt_iff_canonPoint [IsExtIneq X] [IsSymmIneq X] (B : CompSubset X) (x x' : X) :
    BaseIneqAt B x x' ↔
      ((CompSubset.canonPoint x).PointMem B ∧ (CompSubset.canonPoint x').PointNotMem B) ∨
      ((CompSubset.canonPoint x').PointMem B ∧ (CompSubset.canonPoint x).PointNotMem B) := by
  simp only [BaseIneqAt, CompSubset.pointMem_def, CompSubset.pointNotMem_def,
    CompSubset.canonPoint_le_iff, CompSubset.pos_compl]
/-- Canonical-point characterization of `BaseIneq ℬ` under `[IsExtIneq X] [IsSymmIneq X]`. -/
theorem baseIneq_iff_canonPoint [IsExtIneq X] [IsSymmIneq X]
    (ℬ : ExtSubset (CompSubset X)) (x x' : X) :
    BaseIneq ℬ x x' ↔ ∃ B ∈ ℬ,
      ((CompSubset.canonPoint x).PointMem B ∧ (CompSubset.canonPoint x').PointNotMem B) ∨
      ((CompSubset.canonPoint x').PointMem B ∧ (CompSubset.canonPoint x).PointNotMem B) := by
  simp only [BaseIneq, baseIneqAt_iff_canonPoint]

/-- A collection `ℬ` separates the points of `X` if `BaseEq ℬ x x' → x ≈ x'` for all `x, x'`. -/
def SeparatesPoints (ℬ : ExtSubset (CompSubset X)) : Prop := ∀ ⦃x x' : X⦄, BaseEq ℬ x x' → x ≈ x'
theorem separatesPoints_def (ℬ : ExtSubset (CompSubset X)) :
    SeparatesPoints ℬ ↔ ∀ ⦃x x' : X⦄, BaseEq ℬ x x' → x ≈ x' := by rfl
@[grind =] theorem separatesPoints_iff {ℬ : ExtSubset (CompSubset X)} :
    SeparatesPoints ℬ ↔ ∀ ⦃x x' : X⦄, BaseEq ℬ x x' → x ≈ x' := by rfl
/-- `0`-tightness of the induced inequality `≠_ℬ`, defined as `SeparatesPoints ℬ`. -/
def IsZeroTightBaseIneq (ℬ : ExtSubset (CompSubset X)) : Prop := SeparatesPoints ℬ
theorem isZeroTightBaseIneq_def (ℬ : ExtSubset (CompSubset X)) :
    IsZeroTightBaseIneq ℬ ↔ SeparatesPoints ℬ := by rfl
@[simp, grind =] theorem isZeroTightBaseIneq_iff_separatesPoints
    {ℬ : ExtSubset (CompSubset X)} : IsZeroTightBaseIneq ℬ ↔ SeparatesPoints ℬ := by rfl
/-- A collection `ℬ` co-separates the points of `X` if `x ≠ᵢ x' → BaseIneq ℬ x x'`. -/
def CoseparatesPoints (ℬ : ExtSubset (CompSubset X)) : Prop :=
  ∀ ⦃x x' : X⦄, x ≠ᵢ x' → BaseIneq ℬ x x'
theorem coseparatesPoints_def (ℬ : ExtSubset (CompSubset X)) :
    CoseparatesPoints ℬ ↔ ∀ ⦃x x' : X⦄, x ≠ᵢ x' → BaseIneq ℬ x x' := by rfl
@[grind =] theorem coseparatesPoints_iff {ℬ : ExtSubset (CompSubset X)} :
    CoseparatesPoints ℬ ↔ ∀ ⦃x x' : X⦄, x ≠ᵢ x' → BaseIneq ℬ x x' := by rfl
/-- A collection `ℬ` is cotransitive if `BaseIneq ℬ` is cotransitive. -/
def IsCotransBase (ℬ : ExtSubset (CompSubset X)) : Prop :=
  ∀ ⦃x y : X⦄, BaseIneq ℬ x y → ∀ z : X, BaseIneq ℬ z x ∨ BaseIneq ℬ z y
theorem isCotransBase_def (ℬ : ExtSubset (CompSubset X)) :
    IsCotransBase ℬ ↔ ∀ ⦃x y : X⦄, BaseIneq ℬ x y → ∀ z : X, BaseIneq ℬ z x ∨ BaseIneq ℬ z y :=
  by rfl
@[grind =] theorem isCotransBase_iff {ℬ : ExtSubset (CompSubset X)} :
    IsCotransBase ℬ ↔ ∀ ⦃x y : X⦄, BaseIneq ℬ x y → ∀ z : X, BaseIneq ℬ z x ∨ BaseIneq ℬ z y :=
  by rfl
/-- `IsCotransBase ℬ` coincides with `@IsCotransIneq X (baseOrigIneq ℬ)`. -/
theorem isCotransBase_iff_baseOrigIneq (ℬ : ExtSubset (CompSubset X)) :
    IsCotransBase ℬ ↔ @IsCotransIneq X (baseOrigIneq ℬ) :=
  ⟨fun h ↦ @IsCotransIneq.mk X (baseOrigIneq ℬ) fun hxy z ↦ h hxy z,
   fun h _ _ hxy z ↦ @IsCotransIneq.cotrans X (baseOrigIneq ℬ) h _ _ hxy z⟩
/-- `IsCotransBase ℬ` coincides with `@IsCotransIneq X (baseInducedIneq ℬ)`. -/
theorem isCotransBase_iff_baseInducedIneq (ℬ : ExtSubset (CompSubset X)) :
    IsCotransBase ℬ ↔ @IsCotransIneq X (baseInducedIneq ℬ) :=
  ⟨fun h ↦ @IsCotransIneq.mk X (baseInducedIneq ℬ) fun hxy z ↦ h hxy z,
   fun h _ _ hxy z ↦ @IsCotransIneq.cotrans X (baseInducedIneq ℬ) h _ _ hxy z⟩
/-- When `ℬ` is cotransitive, `baseOrigIneq ℬ` is an apartness relation on `X`. -/
theorem IsCotransBase.isApartness_baseOrigIneq {ℬ : ExtSubset (CompSubset X)}
    (hc : IsCotransBase ℬ) : @IsApartness X (baseOrigIneq ℬ) :=
  @IsApartness.mk X (baseOrigIneq ℬ) (isSymmIneq_baseOrigIneq ℬ)
    ((isCotransBase_iff_baseOrigIneq ℬ).mp hc)
/-- The induced extensional empty subset `∅_ℬ := {x ∈ X | BaseIneq ℬ x x}`. -/
def baseExtEmpty (ℬ : ExtSubset (CompSubset X)) : ExtSubset X :=
  ⟨{x : X | BaseIneq ℬ x x}, fun hxy hx ↦ hx.ext hxy hxy⟩
theorem baseExtEmpty_def (ℬ : ExtSubset (CompSubset X)) (x : X) :
    x ∈ baseExtEmpty ℬ ↔ BaseIneq ℬ x x := by rfl
@[simp, grind =] theorem mem_baseExtEmpty_iff {ℬ : ExtSubset (CompSubset X)} {x : X} :
    x ∈ baseExtEmpty ℬ ↔ BaseIneq ℬ x x := by rfl

/-! ### Properties of `=_ℬ`, `≠_ℬ`, `∅_ℬ`, and strongly extensional pairs -/

/-- Under `[IsSymmIneq X]`, `BaseIneqAt B x x'` implies `x ≠ᵢ x'`. -/
theorem BaseIneqAt.imp_ineq [IsSymmIneq X] {B : CompSubset X} {x x' : X}
    (h : BaseIneqAt B x x') : x ≠ᵢ x' :=
  h.elim (fun ⟨hx1, hx'0⟩ ↦ B.disj x hx1 x' hx'0)
    (fun ⟨hx'1, hx0⟩ ↦ IsSymmIneq.symm (B.disj x' hx'1 x hx0))
/-- Under `[IsSymmIneq X]`, `BaseIneq ℬ x x'` implies `x ≠ᵢ x'`. -/
theorem BaseIneq.imp_ineq [IsSymmIneq X] {ℬ : ExtSubset (CompSubset X)} {x x' : X}
    (h : BaseIneq ℬ x x') : x ≠ᵢ x' := let ⟨_, _, hxy⟩ := h; hxy.imp_ineq
/-- If `ℬ` separates the points of `X`, then `x ≈ x'` is equivalent to `BaseEq ℬ x x'`. -/
theorem SeparatesPoints.equiv_iff_baseEq {ℬ : ExtSubset (CompSubset X)}
    (hsep : SeparatesPoints ℬ) (x x' : X) : x ≈ x' ↔ BaseEq ℬ x x' :=
  ⟨BaseEq.of_equiv, fun h ↦ hsep h⟩
/-- If every `B ∈ ℬ` is `0`-tight, then `¬ BaseIneq ℬ x x'` implies `BaseEq ℬ x x'`. -/
theorem baseEq_of_not_baseIneq_of_isZeroTight {ℬ : ExtSubset (CompSubset X)}
    (hzt : ∀ B ∈ ℬ, B.IsZeroTight) {x x' : X} (hn : ¬ BaseIneq ℬ x x') : BaseEq ℬ x x' :=
  fun B hB ↦ ⟨fun hx1 ↦ hzt B hB x' fun hx'0 ↦ hn ⟨B, hB, Or.inl ⟨hx1, hx'0⟩⟩,
    fun hx'1 ↦ hzt B hB x fun hx0 ↦ hn ⟨B, hB, Or.inr ⟨hx'1, hx0⟩⟩⟩
/-- If every `B ∈ ℬ` is `0`-tight, then `BaseIneq ℬ` is tight with respect to `BaseEq ℬ`. -/
theorem isTightIneq_baseInducedIneq_of_isZeroTight {ℬ : ExtSubset (CompSubset X)}
    (hzt : ∀ B ∈ ℬ, B.IsZeroTight) : @IsTightIneq X (baseInducedIneq ℬ) :=
  @IsTightIneq.mk X (baseInducedIneq ℬ) fun hn ↦ baseEq_of_not_baseIneq_of_isZeroTight hzt hn
/-- If every `B ∈ ℬ` is total, then `ℬ` is cotransitive. -/
theorem isCotransBase_of_isTotal {ℬ : ExtSubset (CompSubset X)}
    (htot : ∀ B ∈ ℬ, B.IsTotal) : IsCotransBase ℬ := by
  rintro x y ⟨B, hB, hxy⟩ z
  rcases (CompSubset.isTotal_iff_forall B).mp (htot B hB) z with hz1 | hz0
  · exact hxy.elim (fun ⟨_, hy0⟩ ↦ Or.inr ⟨B, hB, Or.inl ⟨hz1, hy0⟩⟩)
      (fun ⟨_, hx0⟩ ↦ Or.inl ⟨B, hB, Or.inl ⟨hz1, hx0⟩⟩)
  · exact hxy.elim (fun ⟨hx1, _⟩ ↦ Or.inl ⟨B, hB, Or.inr ⟨hx1, hz0⟩⟩)
      (fun ⟨hy1, _⟩ ↦ Or.inr ⟨B, hB, Or.inr ⟨hy1, hz0⟩⟩)
/-- If `BaseIneq ℬ` is tight with respect to `≈` on `X`, then `ℬ` separates the points of `X`. -/
theorem separatesPoints_of_tight_baseIneq {ℬ : ExtSubset (CompSubset X)}
    (htight : ∀ ⦃x x' : X⦄, ¬ BaseIneq ℬ x x' → x ≈ x') : SeparatesPoints ℬ :=
  fun _ _ heq ↦ htight heq.not_baseIneq
/-- Typeclass form: `@IsTightIneq X (baseOrigIneq ℬ)` implies `SeparatesPoints ℬ`. -/
theorem separatesPoints_of_isTightIneq_baseOrigIneq {ℬ : ExtSubset (CompSubset X)}
    (ht : @IsTightIneq X (baseOrigIneq ℬ)) : SeparatesPoints ℬ :=
  separatesPoints_of_tight_baseIneq fun _ _ hn ↦ @IsTightIneq.tight X (baseOrigIneq ℬ) ht _ _ hn
/-- If `ℬ` separates points and every `B ∈ ℬ` is `0`-tight, then `BaseIneq ℬ` is tight wrt `≈`. -/
theorem tight_baseIneq_of_separatesPoints_of_isZeroTight {ℬ : ExtSubset (CompSubset X)}
    (hsep : SeparatesPoints ℬ) (hzt : ∀ B ∈ ℬ, B.IsZeroTight) :
    ∀ ⦃x x' : X⦄, ¬ BaseIneq ℬ x x' → x ≈ x' :=
  fun _ _ hn ↦ hsep (baseEq_of_not_baseIneq_of_isZeroTight hzt hn)
/-- Under `∀ B ∈ ℬ, B.IsZeroTight`, `@IsTightIneq X (baseOrigIneq ℬ) ↔ SeparatesPoints ℬ`. -/
theorem isTightIneq_baseOrigIneq_iff_separatesPoints {ℬ : ExtSubset (CompSubset X)}
    (hzt : ∀ B ∈ ℬ, B.IsZeroTight) : @IsTightIneq X (baseOrigIneq ℬ) ↔ SeparatesPoints ℬ :=
  ⟨separatesPoints_of_isTightIneq_baseOrigIneq,
   fun hsep ↦ @IsTightIneq.mk X (baseOrigIneq ℬ) fun hn ↦
     tight_baseIneq_of_separatesPoints_of_isZeroTight hsep hzt hn⟩
/-- Minimal-logic inclusion `baseExtEmpty ℬ ≤ ExtSubset.extEmpty X` without symmetry. -/
theorem baseExtEmpty_le_extEmpty [IsExtIneq X] (ℬ : ExtSubset (CompSubset X)) :
    baseExtEmpty ℬ ≤ ExtSubset.extEmpty X := by
  rintro x ⟨B, _, ⟨hx1, hx0⟩ | ⟨hx1, hx0⟩⟩ <;> exact B.disj x hx1 x hx0
/-- Intuitionistic inclusion `ExtSubset.extEmpty X ≤ baseExtEmpty ℬ`. -/
theorem extEmpty_le_baseExtEmpty [IsExtIneq X] (ℬ : ExtSubset (CompSubset X)) :
    ExtSubset.extEmpty X ≤ baseExtEmpty ℬ := ExtSubset.extEmpty_le (baseExtEmpty ℬ)
/-- Equality `baseExtEmpty ℬ = ExtSubset.extEmpty X` of the induced and ambient empty subsets. -/
theorem baseExtEmpty_eq_extEmpty [IsExtIneq X] (ℬ : ExtSubset (CompSubset X)) :
    baseExtEmpty ℬ = ExtSubset.extEmpty X :=
  le_antisymm (baseExtEmpty_le_extEmpty ℬ) (extEmpty_le_baseExtEmpty ℬ)
/-- Minimal-logic `ExtSubset.extEmpty X ≤ baseExtEmpty ℬ` under `CoseparatesPoints ℬ`. -/
theorem CoseparatesPoints.extEmpty_le_baseExtEmpty [IsExtIneq X] {ℬ : ExtSubset (CompSubset X)}
    (hcosep : CoseparatesPoints ℬ) : ExtSubset.extEmpty X ≤ baseExtEmpty ℬ := fun _ hx ↦ hcosep hx
end BaseEqIneq

namespace ExtSubset
variable {X : Type u}
/-- Pair-inequality `x ≠_{(B, C)} x' :⇔ (x ∈ B ∧ x' ∈ C) ∨ (x' ∈ B ∧ x ∈ C)` on `ExtSubset X`. -/
def PairIneq [Setoid X] (B C : ExtSubset X) (x x' : X) : Prop :=
  (x ∈ B ∧ x' ∈ C) ∨ (x' ∈ B ∧ x ∈ C)
theorem pairIneq_def [Setoid X] (B C : ExtSubset X) (x x' : X) :
    PairIneq B C x x' ↔ (x ∈ B ∧ x' ∈ C) ∨ (x' ∈ B ∧ x ∈ C) := by rfl
@[simp, grind =] theorem pairIneq_pos_neg_eq_baseIneqAt [Ineq X] (A : CompSubset X) (x x' : X) :
    PairIneq A.pos A.neg x x' ↔ BaseIneqAt A x x' := by rfl
/-- Strong extensionality of `(B, C)`: `PairIneq B C x x' → x ≠ᵢ x'`. -/
def IsStronglyExtPair [Ineq X] (B C : ExtSubset X) : Prop :=
  ∀ ⦃x x' : X⦄, PairIneq B C x x' → x ≠ᵢ x'
theorem isStronglyExtPair_def [Ineq X] (B C : ExtSubset X) :
    IsStronglyExtPair B C ↔ ∀ ⦃x x' : X⦄, PairIneq B C x x' → x ≠ᵢ x' := by rfl
@[grind =] theorem isStronglyExtPair_iff [Ineq X] {B C : ExtSubset X} :
    IsStronglyExtPair B C ↔ ∀ ⦃x x' : X⦄, PairIneq B C x x' → x ≠ᵢ x' := by rfl
/-- Every strongly extensional pair `(B, C)` is positively disjoint (`B.Disj C`). -/
theorem IsStronglyExtPair.disj [Ineq X] {B C : ExtSubset X} (h : IsStronglyExtPair B C) :
    B.Disj C := fun _ hx _ hx' ↦ h (Or.inl ⟨hx, hx'⟩)
/-- Under `[IsSymmIneq X]`, any positively disjoint pair `(B, C)` is strongly extensional. -/
theorem Disj.isStronglyExtPair [Ineq X] [IsSymmIneq X] {B C : ExtSubset X} (h : B.Disj C) :
    IsStronglyExtPair B C := fun x x' hxy ↦ hxy.elim (fun ⟨hx, hx'⟩ ↦ h x hx x' hx')
    (fun ⟨hx', hx⟩ ↦ IsSymmIneq.symm (h x' hx' x hx))
/-- Under `[IsSymmIneq X]`, `IsStronglyExtPair B C ↔ B.Disj C`. -/
theorem isStronglyExtPair_iff_disj [Ineq X] [IsSymmIneq X] (B C : ExtSubset X) :
    IsStronglyExtPair B C ↔ B.Disj C := ⟨IsStronglyExtPair.disj, Disj.isStronglyExtPair⟩

end ExtSubset

/-- Under `[IsSymmIneq X]`, `(A¹, A⁰)` is strongly extensional for every `A : CompSubset X`. -/
theorem CompSubset.isStronglyExtPair {X : Type u} [Ineq X] [IsSymmIneq X] (A : CompSubset X) :
    A.pos.IsStronglyExtPair A.neg := A.disj.isStronglyExtPair

/-! ### Metric equality and inequality via complemented balls -/

section MetricEqIneq

variable {X : Type u} [MetricSpace X]

/-- In a metric space `X`, `x = x'` iff `BaseEq (CompSubset.metricBallSet X) x x'`. -/
theorem eq_iff_baseEq_metricBallSet (x x' : X) :
    x = x' ↔ BaseEq (CompSubset.metricBallSet X) x x' := by
  refine ⟨fun h ↦ h ▸ BaseEq.refl _ x, fun h ↦ dist_le_zero.mp (not_lt.mp fun hpos ↦ ?_)⟩
  have hB := CompSubset.metricBall_mem_metricBallSet x (half_pos hpos)
  have hx : x ∈ (CompSubset.metricBall x (dist x x' / 2)).pos := by
    rw [CompSubset.pos_metricBall, ExtSubset.mem_metricOpenBall_iff, dist_self]
    exact half_pos hpos
  have hx' := (h _ hB).mp hx
  rw [CompSubset.pos_metricBall, ExtSubset.mem_metricOpenBall_iff] at hx'; linarith
/-- `CompSubset.metricBallSet X` separates the points of `X`. -/
theorem separatesPoints_metricBallSet : SeparatesPoints (CompSubset.metricBallSet X) :=
  fun x x' h ↦ (eq_iff_baseEq_metricBallSet x x').mpr h
/-- In a metric space `X`, `0 < dist x x'` iff `BaseIneq (CompSubset.metricBallSet X) x x'`. -/
theorem dist_pos_iff_baseIneq_metricBallSet (x x' : X) :
    0 < dist x x' ↔ BaseIneq (CompSubset.metricBallSet X) x x' := by
  refine ⟨fun hpos ↦ ⟨CompSubset.metricBall x (dist x x' / 2),
      CompSubset.metricBall_mem_metricBallSet x (half_pos hpos), Or.inl ⟨?_, ?_⟩⟩,
    fun h ↦ h.imp_ineq⟩
  · rw [CompSubset.pos_metricBall, ExtSubset.mem_metricOpenBall_iff, dist_self]
    exact half_pos hpos
  · rw [CompSubset.neg_metricBall, ExtSubset.mem_metricBallCompl_iff]; linarith
/-- Equivalence of `metricIneq X` with `BaseIneq (CompSubset.metricBallSet X)`. -/
theorem metricIneq_iff_baseIneq_metricBallSet (x x' : X) :
    @Ineq.ineq X (metricIneq X) x x' ↔ BaseIneq (CompSubset.metricBallSet X) x x' :=
  dist_pos_iff_baseIneq_metricBallSet x x'
/-- `CompSubset.metricBallSet X` co-separates the points of `X`. -/
theorem coseparatesPoints_metricBallSet : CoseparatesPoints (CompSubset.metricBallSet X) :=
  fun x x' h ↦ (dist_pos_iff_baseIneq_metricBallSet x x').mp h
/-- `CompSubset.metricBallSet X` is cotransitive. -/
theorem isCotransBase_metricBallSet : IsCotransBase (CompSubset.metricBallSet X) := by
  intro x y hxy z
  have hd : @Ineq.ineq X (metricIneq X) x y := (dist_pos_iff_baseIneq_metricBallSet x y).mpr hxy
  exact (@IsCotransIneq.cotrans X (metricIneq X) (isCotransIneq_metricIneq X) x y hd z).imp
    (dist_pos_iff_baseIneq_metricBallSet z x).mp (dist_pos_iff_baseIneq_metricBallSet z y).mp

end MetricEqIneq

/-! ### Bases for `cs`-topologies (`CSBase`), covering moduli, and `CSBSpace` -/

/-- A base `(ℬ, β_X, β_{∅_X}, β_ℬ)` for a `cs`-topology on `X`. -/
@[ext] structure CSBase (X : Type u) [Ineq X] [IsExtIneq X] where
  /-- Underlying extensional collection `ℬ` of basic complemented subsets of `X`. -/
  carrier : ExtSubset (CompSubset X)
  /-- Base-modulus `β_X : X → ℬ` for `(X, ∅_X)`. -/
  βX : X → ↥carrier
  /-- Extensionality of `β_X` with respect to `≈` on `X`. -/
  βX_congr : ∀ ⦃x x' : X⦄, x ≈ x' → βX x = βX x'
  /-- Base-modulus `β_{∅_X} : ∅_X → ℬ` for `(∅_X, X)`. -/
  βEmpty : ↥(ExtSubset.extEmpty X) → ↥carrier
  /-- Intersection base-modulus family `β_{B, C} : B¹ ∩ C¹ → ℬ` for `B, C ∈ ℬ`. -/
  βInter : ∀ B C : ↥carrier, ↥(B.1.pos.inter C.1.pos) → ↥carrier
  /-- Extensionality of `β_{B, C}` with respect to `≈` on `B¹ ∩ C¹`. -/
  βInter_congr : ∀ (B C : ↥carrier) ⦃z z' : ↥(B.1.pos.inter C.1.pos)⦄,
    z.1 ≈ z'.1 → βInter B C z = βInter B C z'
  /-- Condition `(Base_1)`: `x ∈ (β_X(x))¹` for every `x : X`. -/
  mem_pos_βX : ∀ x : X, x ∈ (βX x).1.pos
  /-- Membership clause of `(Base_2)`: `x ∈ (β_{∅_X}(x))¹` for every `x ∈ ∅_X`. -/
  mem_pos_βEmpty : ∀ x : ↥(ExtSubset.extEmpty X), x.1 ∈ (βEmpty x).1.pos
  /-- Inclusion clause of `(Base_2)`: `β_{∅_X}(x) ≤ (∅_X, X)` for every `x ∈ ∅_X`. -/
  βEmpty_le : ∀ x : ↥(ExtSubset.extEmpty X), (βEmpty x).1 ≤ CompSubset.botSubset X
  /-- Membership clause of `(Base_3)`: `z ∈ (β_{B, C}(z))¹` for every `z ∈ B¹ ∩ C¹`. -/
  mem_pos_βInter : ∀ (B C : ↥carrier) (z : ↥(B.1.pos.inter C.1.pos)), z.1 ∈ (βInter B C z).1.pos
  /-- Inclusion clause of `(Base_3)`: `β_{B, C}(z) ≤ B ∩ C` for every `z ∈ B¹ ∩ C¹`. -/
  βInter_le : ∀ (B C : ↥carrier) (z : ↥(B.1.pos.inter C.1.pos)), (βInter B C z).1 ≤ B.1.inter C.1

namespace CSBase

variable {X : Type u} [Ineq X] [IsExtIneq X]

/-- Every `β_X(x)` belongs to `ℬ.carrier`. -/
theorem βX_mem (ℬ : CSBase X) (x : X) : (ℬ.βX x).1 ∈ ℬ.carrier := (ℬ.βX x).2
/-- Every `β_{∅_X}(x)` belongs to `ℬ.carrier`. -/
theorem βEmpty_mem (ℬ : CSBase X) (x : ↥(ExtSubset.extEmpty X)) :
    (ℬ.βEmpty x).1 ∈ ℬ.carrier := (ℬ.βEmpty x).2
/-- Every `β_{B, C}(z)` belongs to `ℬ.carrier`. -/
theorem βInter_mem (ℬ : CSBase X) (B C : ↥ℬ.carrier) (z : ↥(B.1.pos.inter C.1.pos)) :
    (ℬ.βInter B C z).1 ∈ ℬ.carrier := (ℬ.βInter B C z).2
/-- Inclusion `β_X(x) ≤ (X, ∅_X)` for every `x : X`. -/
theorem βX_le (ℬ : CSBase X) (x : X) : (ℬ.βX x).1 ≤ CompSubset.topSubset X :=
  CompSubset.le_topSubset _
/-- Extensionality of `β_{∅_X}` on `↥(ExtSubset.extEmpty X)`. -/
theorem βEmpty_congr (ℬ : CSBase X) ⦃x x' : ↥(ExtSubset.extEmpty X)⦄ (_ : x.1 ≈ x'.1) :
    ℬ.βEmpty x = ℬ.βEmpty x' := False.elim (Ineq.irrefl x.1 x.2)
/-- `β_X` bundled as a `SetoidFun X ↥ℬ.carrier`. -/
def βXSetoidFun (ℬ : CSBase X) : SetoidFun X ↥ℬ.carrier := ⟨ℬ.βX, fun h ↦ by rw [ℬ.βX_congr h]⟩
theorem βXSetoidFun_def (ℬ : CSBase X) (x : X) : ℬ.βXSetoidFun x = ℬ.βX x := by rfl
@[simp, grind =] theorem βXSetoidFun_apply (ℬ : CSBase X) (x : X) :
    ℬ.βXSetoidFun x = ℬ.βX x := by rfl
/-- `β_{∅_X}` bundled as a `SetoidFun ↥(ExtSubset.extEmpty X) ↥ℬ.carrier`. -/
def βEmptySetoidFun (ℬ : CSBase X) : SetoidFun ↥(ExtSubset.extEmpty X) ↥ℬ.carrier :=
  ⟨ℬ.βEmpty, fun h ↦ by rw [ℬ.βEmpty_congr h]⟩
theorem βEmptySetoidFun_def (ℬ : CSBase X) (x : ↥(ExtSubset.extEmpty X)) :
    ℬ.βEmptySetoidFun x = ℬ.βEmpty x := by rfl
@[simp, grind =] theorem βEmptySetoidFun_apply (ℬ : CSBase X) (x : ↥(ExtSubset.extEmpty X)) :
    ℬ.βEmptySetoidFun x = ℬ.βEmpty x := by rfl
/-- `β_{B, C}` bundled as a `SetoidFun ↥(B¹ ∩ C¹) ↥ℬ.carrier`. -/
def βInterSetoidFun (ℬ : CSBase X) (B C : ↥ℬ.carrier) :
    SetoidFun ↥(B.1.pos.inter C.1.pos) ↥ℬ.carrier :=
  ⟨ℬ.βInter B C, fun h ↦ by rw [ℬ.βInter_congr B C h]⟩
theorem βInterSetoidFun_def (ℬ : CSBase X) (B C : ↥ℬ.carrier) (z : ↥(B.1.pos.inter C.1.pos)) :
    ℬ.βInterSetoidFun B C z = ℬ.βInter B C z := by rfl
@[simp, grind =] theorem βInterSetoidFun_apply (ℬ : CSBase X) (B C : ↥ℬ.carrier)
    (z : ↥(B.1.pos.inter C.1.pos)) : ℬ.βInterSetoidFun B C z = ℬ.βInter B C z := by rfl
/-- Canonical-point form of `(Base_1)` under `[IsSymmIneq X]`: `canonPoint x ≤ β_X(x)`. -/
theorem canonPoint_le_βX [IsSymmIneq X] (ℬ : CSBase X) (x : X) :
    CompSubset.canonPoint x ≤ (ℬ.βX x).1 := CompSubset.canonPoint_le_iff.mpr (ℬ.mem_pos_βX x)
/-- Canonical-point form of `(Base_2)` under `[IsSymmIneq X]`: `canonPoint x ≤ β_{∅_X}(x)`. -/
theorem canonPoint_le_βEmpty [IsSymmIneq X] (ℬ : CSBase X) (x : ↥(ExtSubset.extEmpty X)) :
    CompSubset.canonPoint x.1 ≤ (ℬ.βEmpty x).1 :=
  CompSubset.canonPoint_le_iff.mpr (ℬ.mem_pos_βEmpty x)
/-- Canonical-point form of `(Base_3)` under `[IsSymmIneq X]`: `canonPoint z ≤ β_{B, C}(z)`. -/
theorem canonPoint_le_βInter [IsSymmIneq X] (ℬ : CSBase X) (B C : ↥ℬ.carrier)
    (z : ↥(B.1.pos.inter C.1.pos)) : CompSubset.canonPoint z.1 ≤ (ℬ.βInter B C z).1 :=
  CompSubset.canonPoint_le_iff.mpr (ℬ.mem_pos_βInter B C z)

/-- The base-modulus `β_X` is covering if `⋃_{x : X} β_X(x) = (X, ∅_X)`. -/
def IsCoveringTop (ℬ : CSBase X) : Prop :=
  CompSubset.iUnion (fun x : X ↦ (ℬ.βX x).1) = CompSubset.topSubset X
theorem isCoveringTop_def (ℬ : CSBase X) :
    ℬ.IsCoveringTop ↔ CompSubset.iUnion (fun x : X ↦ (ℬ.βX x).1) = CompSubset.topSubset X :=
  by rfl
/-- The base-modulus `β_{∅_X}` is covering if `⋃_{x ∈ ∅_X} β_{∅_X}(x) = (∅_X, X)`. -/
def IsCoveringBot (ℬ : CSBase X) : Prop :=
  CompSubset.iUnion (fun x : ↥(ExtSubset.extEmpty X) ↦ (ℬ.βEmpty x).1) = CompSubset.botSubset X
theorem isCoveringBot_def (ℬ : CSBase X) :
    ℬ.IsCoveringBot ↔ CompSubset.iUnion (fun x : ↥(ExtSubset.extEmpty X) ↦ (ℬ.βEmpty x).1) =
      CompSubset.botSubset X := by rfl
/-- The intersection base-modulus `β_ℬ` is covering if `B ∩ C = ⋃_{z ∈ B¹ ∩ C¹} β_{B, C}(z)`. -/
def IsCoveringInter (ℬ : CSBase X) : Prop :=
  ∀ B C : ↥ℬ.carrier,
    B.1.inter C.1 = CompSubset.iUnion (fun z : ↥(B.1.pos.inter C.1.pos) ↦ (ℬ.βInter B C z).1)
theorem isCoveringInter_def (ℬ : CSBase X) :
    ℬ.IsCoveringInter ↔ ∀ B C : ↥ℬ.carrier,
      B.1.inter C.1 = CompSubset.iUnion (fun z : ↥(B.1.pos.inter C.1.pos) ↦ (ℬ.βInter B C z).1) :=
  by rfl
/-- All three base-moduli `β_X`, `β_{∅_X}`, and `β_ℬ` are covering. -/
def IsCovering (ℬ : CSBase X) : Prop := ℬ.IsCoveringTop ∧ ℬ.IsCoveringBot ∧ ℬ.IsCoveringInter
theorem isCovering_def (ℬ : CSBase X) :
    ℬ.IsCovering ↔ ℬ.IsCoveringTop ∧ ℬ.IsCoveringBot ∧ ℬ.IsCoveringInter := by rfl
/-- Positive-part identity `(⋃_{x : X} β_X(x))¹ = X`. -/
theorem pos_iUnion_βX (ℬ : CSBase X) :
    (CompSubset.iUnion (fun x : X ↦ (ℬ.βX x).1)).pos = ExtSubset.univ X := by
  ext y; rw [CompSubset.pos_iUnion, ExtSubset.mem_iUnion_iff]
  exact ⟨fun _ ↦ ExtSubset.mem_univ y, fun _ ↦ ⟨y, ℬ.mem_pos_βX y⟩⟩
/-- Minimal-logic inclusion `⋂_{x : X} (β_X(x))⁰ ≤ ∅_X` without Ex Falso. -/
theorem iInter_neg_βX_le_extEmpty (ℬ : CSBase X) :
    ExtSubset.iInter (fun x : X ↦ (ℬ.βX x).1.neg) ≤ ExtSubset.extEmpty X :=
  fun y hy ↦ ((ℬ.βX y).1).disj y (ℬ.mem_pos_βX y) y (ExtSubset.mem_iInter_iff.mp hy y)
/-- `β_X` is covering if and only if `⋂_{x : X} (β_X(x))⁰ ≤ ∅_X`. -/
theorem isCoveringTop_iff_iInter_neg_le (ℬ : CSBase X) :
    ℬ.IsCoveringTop ↔ ExtSubset.iInter (fun x : X ↦ (ℬ.βX x).1.neg) ≤ ExtSubset.extEmpty X := by
  rw [isCoveringTop_def]; exact ⟨fun h ↦ (CompSubset.le_iff.mp h.ge).2, fun h ↦
    le_antisymm (CompSubset.le_topSubset _) (CompSubset.le_iff.mpr ⟨ℬ.pos_iUnion_βX.ge, h⟩)⟩
/-- Every `ℬ : CSBase X` has a covering top base-modulus `β_X`. -/
theorem isCoveringTop (ℬ : CSBase X) : ℬ.IsCoveringTop :=
  (ℬ.isCoveringTop_iff_iInter_neg_le).mpr ℬ.iInter_neg_βX_le_extEmpty
/-- Positive-part identity `(⋃_{x ∈ ∅_X} β_{∅_X}(x))¹ = ∅_X` without Ex Falso. -/
theorem pos_iUnion_βEmpty (ℬ : CSBase X) :
    (CompSubset.iUnion (fun x : ↥(ExtSubset.extEmpty X) ↦ (ℬ.βEmpty x).1)).pos =
      ExtSubset.extEmpty X := by
  ext y; rw [CompSubset.pos_iUnion, ExtSubset.mem_iUnion_iff]
  exact ⟨fun ⟨x, hy⟩ ↦ (ℬ.βEmpty_le x).1 hy, fun hy ↦ ⟨⟨y, hy⟩, ℬ.mem_pos_βEmpty ⟨y, hy⟩⟩⟩
/-- Minimal-logic inclusion `X ≤ ⋂_{x ∈ ∅_X} (β_{∅_X}(x))⁰` without Ex Falso. -/
theorem univ_le_iInter_neg_βEmpty (ℬ : CSBase X) :
    ExtSubset.univ X ≤ ExtSubset.iInter (fun x : ↥(ExtSubset.extEmpty X) ↦ (ℬ.βEmpty x).1.neg) :=
  fun _ hy ↦ ExtSubset.mem_iInter_iff.mpr fun x ↦ (ℬ.βEmpty_le x).2 hy
/-- `β_{∅_X}` is covering if and only if `X ≤ ⋂_{x ∈ ∅_X} (β_{∅_X}(x))⁰`. -/
theorem isCoveringBot_iff_univ_le_iInter_neg (ℬ : CSBase X) :
    ℬ.IsCoveringBot ↔ ExtSubset.univ X ≤
      ExtSubset.iInter (fun x : ↥(ExtSubset.extEmpty X) ↦ (ℬ.βEmpty x).1.neg) := by
  rw [isCoveringBot_def]
  exact ⟨fun h ↦ (CompSubset.le_iff.mp h.le).2,
    fun h ↦ CompSubset.ext ℬ.pos_iUnion_βEmpty (le_antisymm (ExtSubset.le_univ _) h)⟩
/-- Every `ℬ : CSBase X` has a covering bottom base-modulus `β_{∅_X}`. -/
theorem isCoveringBot (ℬ : CSBase X) : ℬ.IsCoveringBot :=
  (ℬ.isCoveringBot_iff_univ_le_iInter_neg).mpr ℬ.univ_le_iInter_neg_βEmpty
/-- Positive-part identity `(⋃_{z ∈ B¹ ∩ C¹} β_{B, C}(z))¹ = B¹ ∩ C¹`. -/
theorem pos_iUnion_βInter (ℬ : CSBase X) (B C : ↥ℬ.carrier) :
    (CompSubset.iUnion (fun z : ↥(B.1.pos.inter C.1.pos) ↦ (ℬ.βInter B C z).1)).pos =
      B.1.pos.inter C.1.pos := by
  ext y; rw [CompSubset.pos_iUnion, ExtSubset.mem_iUnion_iff]
  exact ⟨fun ⟨z, hy⟩ ↦ (ℬ.βInter_le B C z).1 hy,
    fun hy ↦ ⟨⟨y, hy⟩, ℬ.mem_pos_βInter B C ⟨y, hy⟩⟩⟩
/-- Unconditional inclusion `⋃_{z ∈ B¹ ∩ C¹} β_{B, C}(z) ≤ B ∩ C`. -/
theorem iUnion_βInter_le (ℬ : CSBase X) (B C : ↥ℬ.carrier) :
    CompSubset.iUnion (fun z : ↥(B.1.pos.inter C.1.pos) ↦ (ℬ.βInter B C z).1) ≤
      B.1.inter C.1 := CompSubset.iUnion_le (ℬ.βInter_le B C)
/-- `β_ℬ` is covering iff `⋂_{z ∈ B¹ ∩ C¹} (β_{B, C}(z))⁰ ≤ B⁰ ∪ C⁰` for all `B, C ∈ ℬ`. -/
theorem isCoveringInter_iff_iInter_neg_le (ℬ : CSBase X) :
    ℬ.IsCoveringInter ↔ ∀ B C : ↥ℬ.carrier,
      ExtSubset.iInter (fun z : ↥(B.1.pos.inter C.1.pos) ↦ (ℬ.βInter B C z).1.neg) ≤
        B.1.neg.union C.1.neg := by
  rw [isCoveringInter_def]
  exact ⟨fun h B C ↦ (CompSubset.le_iff.mp (h B C).le).2, fun h B C ↦
    le_antisymm (CompSubset.le_iff.mpr ⟨(ℬ.pos_iUnion_βInter B C).ge, h B C⟩)
      (ℬ.iUnion_βInter_le B C)⟩
/-- `ℬ` is covering if and only if `β_ℬ` satisfies the intersection-of-negatives inclusion. -/
theorem isCovering_iff_iInter_neg_le (ℬ : CSBase X) :
    ℬ.IsCovering ↔ ∀ B C : ↥ℬ.carrier,
      ExtSubset.iInter (fun z : ↥(B.1.pos.inter C.1.pos) ↦ (ℬ.βInter B C z).1.neg) ≤
        B.1.neg.union C.1.neg := by
  rw [isCovering_def, ← isCoveringInter_iff_iInter_neg_le]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨ℬ.isCoveringTop, ℬ.isCoveringBot, h⟩⟩
/-- If every element of `ℬ.carrier` is `1`-tight, then `ℬ` is covering. -/
theorem isCovering_of_forall_isOneTight (ℬ : CSBase X)
    (ht : ∀ B ∈ ℬ.carrier, B.IsOneTight) : ℬ.IsCovering := by
  rw [isCovering_iff_iInter_neg_le]; intro B C y hy
  refine ((ht B.1 B.2).inter (ht C.1 C.2)) y fun hypos ↦ ?_
  exact Ineq.irrefl y (((ℬ.βInter B C ⟨y, hypos⟩).1).disj y
    (ℬ.mem_pos_βInter B C ⟨y, hypos⟩) y (ExtSubset.mem_iInter_iff.mp hy ⟨y, hypos⟩))

end CSBase

/-- Bundled `csb`-topological space `(X, =_X, ≠_X; ℬ, β_X, β_{∅_X}, β_ℬ)`. -/
structure CSBSpace : Type (u + 1) where
  /-- The underlying carrier type. -/
  carrier : Type u
  /-- The inequality structure on `carrier`. -/
  [ineq : Ineq carrier]
  /-- Extensionality of the inequality on `carrier`. -/
  [isExtIneq : IsExtIneq carrier]
  /-- The base for a `cs`-topology on `carrier`. -/
  base : CSBase carrier

attribute [scoped instance] CSBSpace.ineq CSBSpace.isExtIneq

namespace CSBSpace
/-- Bundles a carrier `X` and `ℬ : CSBase X` into a `CSBSpace`. -/
@[reducible] def of (X : Type u) [Ineq X] [IsExtIneq X] (ℬ : CSBase X) : CSBSpace.{u} := ⟨X, ℬ⟩
/-- Underlying object in `SetExtIneqCat` obtained by forgetting the `cs`-base. -/
@[reducible] def toSetExtIneq (X : CSBSpace.{u}) : SetExtIneqCat.{u} := SetExtIneqCat.of X.carrier
end CSBSpace

/-! ### The metric base on complemented balls (`CSBase.ofMetric`) -/

/-- Explicit intersection base-modulus `z ↦ B(z, (ε - d(x, z)) ⊓ (δ - d(y, z)))` for `B(x, ε)` and
`B(y, δ)`. -/
def CompSubset.metricBallInter {X : Type u} [MetricSpace X] (x y : X) (ε δ : ℝ)
    (z : ↥((CompSubset.metricBall x ε).pos.inter (CompSubset.metricBall y δ).pos)) :
    ↥(CompSubset.metricBallSet X) :=
  ((CompSubset.OpenMod.metricBall x ε).inter (CompSubset.OpenMod.metricBall y δ)).toBaseModulus z
theorem CompSubset.metricBallInter_def {X : Type u} [MetricSpace X] (x y : X) (ε δ : ℝ)
    (z : ↥((CompSubset.metricBall x ε).pos.inter (CompSubset.metricBall y δ).pos)) :
    (CompSubset.metricBallInter x y ε δ z).1 =
      CompSubset.metricBall z.1 ((ε - dist x z.1) ⊓ (δ - dist y z.1)) := by rfl
@[simp, grind =] theorem CompSubset.val_metricBallInter_apply {X : Type u} [MetricSpace X]
    (x y : X) (ε δ : ℝ)
    (z : ↥((CompSubset.metricBall x ε).pos.inter (CompSubset.metricBall y δ).pos)) :
    (CompSubset.metricBallInter x y ε δ z).1 =
      CompSubset.metricBall z.1 ((ε - dist x z.1) ⊓ (δ - dist y z.1)) := by rfl
/-- Condition `(Base_3)` for `CompSubset.metricBallInter`. -/
theorem CompSubset.metricBallInter_spec {X : Type u} [MetricSpace X] (x y : X) (ε δ : ℝ)
    (z : ↥((CompSubset.metricBall x ε).pos.inter (CompSubset.metricBall y δ).pos)) :
    CompSubset.canonPoint z.1 ≤ (CompSubset.metricBallInter x y ε δ z).1 ∧
      (CompSubset.metricBallInter x y ε δ z).1 ≤
        (CompSubset.metricBall x ε).inter (CompSubset.metricBall y δ) :=
  let β :=
    ((CompSubset.OpenMod.metricBall x ε).inter (CompSubset.OpenMod.metricBall y δ)).toBaseModulus
  ⟨β.point_le z, β.ball_le z⟩
/-- Covering identity `B(x, ε) ∩ B(y, δ) = ⋃_z metricBallInter x y ε δ z`. -/
theorem CompSubset.iUnion_metricBallInter_eq {X : Type u} [MetricSpace X] (x y : X) (ε δ : ℝ) :
    (CompSubset.metricBall x ε).inter (CompSubset.metricBall y δ) =
      CompSubset.iUnion
        (fun z : ↥((CompSubset.metricBall x ε).pos.inter (CompSubset.metricBall y δ).pos) ↦
          (CompSubset.metricBallInter x y ε δ z).1) :=
  CompSubset.isCovering_inter_metricBall x y ε δ

private noncomputable def chosenCenter {X : Type u} [MetricSpace X]
    (B : ↥(CompSubset.metricBallSet X)) : X := Classical.choose B.2
private noncomputable def chosenRadius {X : Type u} [MetricSpace X]
    (B : ↥(CompSubset.metricBallSet X)) : ℝ := Classical.choose (Classical.choose_spec B.2)
private lemma chosenRadius_pos {X : Type u} [MetricSpace X]
    (B : ↥(CompSubset.metricBallSet X)) : 0 < chosenRadius B :=
  (Classical.choose_spec (Classical.choose_spec B.2)).1
private lemma chosenBall_eq {X : Type u} [MetricSpace X] (B : ↥(CompSubset.metricBallSet X)) :
    B.1 = CompSubset.metricBall (chosenCenter B) (chosenRadius B) :=
  (Classical.choose_spec (Classical.choose_spec B.2)).2

private noncomputable def metricBallInterChosen {X : Type u} [MetricSpace X]
    (B C : ↥(CompSubset.metricBallSet X)) (z : X)
    (hzB_mem : z ∈ B.1.pos) (hzC_mem : z ∈ C.1.pos) : ↥(CompSubset.metricBallSet X) :=
  have hzB : dist (chosenCenter B) z < chosenRadius B := by
    rwa [chosenBall_eq B, CompSubset.pos_metricBall, ExtSubset.mem_metricOpenBall_iff] at hzB_mem
  have hzC : dist (chosenCenter C) z < chosenRadius C := by
    rwa [chosenBall_eq C, CompSubset.pos_metricBall, ExtSubset.mem_metricOpenBall_iff] at hzC_mem
  CompSubset.metricBallInter (chosenCenter B) (chosenCenter C)
    (chosenRadius B) (chosenRadius C) ⟨z, hzB, hzC⟩

private lemma metricBallInterChosen_spec {X : Type u} [MetricSpace X]
    (B C : ↥(CompSubset.metricBallSet X)) (z : X)
    (hzB_mem : z ∈ B.1.pos) (hzC_mem : z ∈ C.1.pos) :
    z ∈ (metricBallInterChosen B C z hzB_mem hzC_mem).1.pos ∧
      (metricBallInterChosen B C z hzB_mem hzC_mem).1 ≤ B.1.inter C.1 := by
  have hzB : dist (chosenCenter B) z < chosenRadius B := by
    have hp := hzB_mem
    rwa [chosenBall_eq B, CompSubset.pos_metricBall, ExtSubset.mem_metricOpenBall_iff] at hp
  have hzC : dist (chosenCenter C) z < chosenRadius C := by
    have hp := hzC_mem
    rwa [chosenBall_eq C, CompSubset.pos_metricBall, ExtSubset.mem_metricOpenBall_iff] at hp
  have hspec := CompSubset.metricBallInter_spec (chosenCenter B) (chosenCenter C)
    (chosenRadius B) (chosenRadius C) ⟨z, hzB, hzC⟩
  have heqBC : (CompSubset.metricBall (chosenCenter B) (chosenRadius B)).inter
      (CompSubset.metricBall (chosenCenter C) (chosenRadius C)) = B.1.inter C.1 := by
    rw [← chosenBall_eq B, ← chosenBall_eq C]
  exact ⟨CompSubset.canonPoint_le_iff.mp hspec.1, hspec.2.trans heqBC.le⟩

/-- The `CSBase` on a metric space `X` over `CompSubset.metricBallSet X`. -/
noncomputable def CSBase.ofMetric (X : Type u) [MetricSpace X] : CSBase X where
  carrier := CompSubset.metricBallSet X
  βX x := (CompSubset.OpenMod.topSubset X).toBaseModulus ⟨x, ExtSubset.mem_univ x⟩
  βX_congr {_ _} h := congrArg _ (Subtype.ext h)
  βEmpty x := (CompSubset.OpenMod.botSubset X).toBaseModulus x
  βInter B C z := metricBallInterChosen B C z.1 z.2.1 z.2.2
  βInter_congr _ _ {_ _} h := by have heq := Subtype.ext h; subst heq; rfl
  mem_pos_βX x := CompSubset.canonPoint_le_iff.mp
    (((CompSubset.OpenMod.topSubset X).toBaseModulus).point_le ⟨x, ExtSubset.mem_univ x⟩)
  mem_pos_βEmpty x := CompSubset.canonPoint_le_iff.mp
    (((CompSubset.OpenMod.botSubset X).toBaseModulus).point_le x)
  βEmpty_le x := ((CompSubset.OpenMod.botSubset X).toBaseModulus).ball_le x
  mem_pos_βInter B C z := (metricBallInterChosen_spec B C z.1 z.2.1 z.2.2).1
  βInter_le B C z := (metricBallInterChosen_spec B C z.1 z.2.1 z.2.2).2
@[simp, grind =] theorem CSBase.carrier_ofMetric (X : Type u) [MetricSpace X] :
    (CSBase.ofMetric X).carrier = CompSubset.metricBallSet X := by rfl
@[simp, grind =] theorem CSBase.val_ofMetric_βX (X : Type u) [MetricSpace X] (x : X) :
    ((CSBase.ofMetric X).βX x).1 = CompSubset.metricBall x 1 := by rfl
@[simp, grind =] theorem CSBase.val_ofMetric_βEmpty (X : Type u) [MetricSpace X]
    (x : ↥(ExtSubset.extEmpty X)) :
    ((CSBase.ofMetric X).βEmpty x).1 = CompSubset.metricBall x.1 (dist x.1 x.1 / 2) := by rfl

/-- The metric base `CSBase.ofMetric X` has covering base-moduli `β_X`, `β_{∅_X}`, and
`β_{B(X)}`. -/
theorem CSBase.isCovering_ofMetric (X : Type u) [MetricSpace X] :
    (CSBase.ofMetric X).IsCovering := by
  refine ⟨(CSBase.ofMetric X).isCoveringTop, (CSBase.ofMetric X).isCoveringBot, fun B C ↦ ?_⟩
  refine le_antisymm (CompSubset.le_iff.mpr ⟨((CSBase.ofMetric X).pos_iUnion_βInter B C).ge, ?_⟩)
    ((CSBase.ofMetric X).iUnion_βInter_le B C)
  intro k hk
  have hcov := (CompSubset.le_iff.mp (CompSubset.iUnion_metricBallInter_eq
    (chosenCenter B) (chosenCenter C) (chosenRadius B) (chosenRadius C)).le).2
  rw [chosenBall_eq B, chosenBall_eq C]
  refine hcov (ExtSubset.mem_iInter_iff.mpr fun z ↦ ?_)
  have hzB : z.1 ∈ B.1.pos := by rw [chosenBall_eq B]; exact z.2.1
  have hzC : z.1 ∈ C.1.pos := by rw [chosenBall_eq C]; exact z.2.2
  exact ExtSubset.mem_iInter_iff.mp hk ⟨z.1, hzB, hzC⟩

/-- On `ℝ`, `CSBase.ofMetric ℝ` canonically evaluates to `B(z, (ε - d(x, z)) ⊓ (δ - d(y, z)))`
for every `0 < ε` and `0 < δ`, independent of representation choices. -/
theorem CSBase.ofMetric_real_βInter_eq {x y ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (B C : ↥(CSBase.ofMetric ℝ).carrier)
    (hB : B.1 = CompSubset.metricBall x ε) (hC : C.1 = CompSubset.metricBall y δ)
    (z : ↥(B.1.pos.inter C.1.pos)) : ((CSBase.ofMetric ℝ).βInter B C z).1 =
      CompSubset.metricBall z.1 ((ε - dist x z.1) ⊓ (δ - dist y z.1)) := by
  rcases (real_metricBall_eq_iff hε (chosenRadius_pos B)).mp
    (hB.symm.trans (chosenBall_eq B)) with ⟨hxB, hεB⟩
  rcases (real_metricBall_eq_iff hδ (chosenRadius_pos C)).mp
    (hC.symm.trans (chosenBall_eq C)) with ⟨hxC, hεC⟩
  have hval : ((CSBase.ofMetric ℝ).βInter B C z).1 = CompSubset.metricBall z.1
      ((chosenRadius B - dist (chosenCenter B) z.1) ⊓
        (chosenRadius C - dist (chosenCenter C) z.1)) := rfl
  rw [hval, ← hεB, ← hxB, ← hεC, ← hxC]

/-- Bundled metric `CSBSpace` equipping `X` with `metricIneq X` and `CSBase.ofMetric X`. -/
@[reducible] noncomputable def CSBSpace.ofMetric (X : Type u) [MetricSpace X] : CSBSpace.{u} :=
  @CSBSpace.of X (metricIneq X) (isExtIneq_metricIneq X) (CSBase.ofMetric X)

/-! ### Pullback of ball-intersection base-moduli under pointwise continuous maps -/

section PointwiseContBallInter
variable {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]

/-- Reduced radius `(ε - d(y, f u)) ⊓ (δ - d(y', f u))` for `u ∈ (f⁻¹(B(y, ε) ∩ B(y', δ)))¹`. -/
def pullbackInterTargetRadius {f : X → Y} {hf : (metricSetoidFun f).IsStronglyExtensional}
    (y y' : Y) (ε δ : PosReal) {u : X}
    (hu : u ∈ (CompSubset.preimage (metricSetoidFun f) hf
      ((CompSubset.metricBall y ε.1).inter (CompSubset.metricBall y' δ.1))).pos) : PosReal :=
  ⟨(ε.1 - dist y (f u)) ⊓ (δ.1 - dist y' (f u)),
    let hfu := ExtSubset.mem_preimage_iff.mp hu; lt_min (sub_pos.mpr hfu.1) (sub_pos.mpr hfu.2)⟩
theorem pullbackInterTargetRadius_def {f : X → Y} {hf : (metricSetoidFun f).IsStronglyExtensional}
    (y y' : Y) (ε δ : PosReal) {u : X}
    (hu : u ∈ (CompSubset.preimage (metricSetoidFun f) hf
      ((CompSubset.metricBall y ε.1).inter (CompSubset.metricBall y' δ.1))).pos) :
    (pullbackInterTargetRadius y y' ε δ hu).1 = (ε.1 - dist y (f u)) ⊓ (δ.1 - dist y' (f u)) :=
  by rfl
@[simp, grind =] theorem val_pullbackInterTargetRadius {f : X → Y}
    {hf : (metricSetoidFun f).IsStronglyExtensional} (y y' : Y) (ε δ : PosReal) {u : X}
    (hu : u ∈ (CompSubset.preimage (metricSetoidFun f) hf
      ((CompSubset.metricBall y ε.1).inter (CompSubset.metricBall y' δ.1))).pos) :
    (pullbackInterTargetRadius y y' ε δ hu).1 = (ε.1 - dist y (f u)) ⊓ (δ.1 - dist y' (f u)) :=
  by rfl
/-- Reduced radius `ε - d(y, f u)` for `u ∈ (f⁻¹(B(y, ε)))¹`. -/
def pullbackBallTargetRadius {f : X → Y} {hf : (metricSetoidFun f).IsStronglyExtensional}
    (y : Y) (ε : PosReal) {u : X}
    (hu : u ∈ (CompSubset.preimage (metricSetoidFun f) hf (CompSubset.metricBall y ε.1)).pos) :
    PosReal := ⟨ε.1 - dist y (f u), sub_pos.mpr (ExtSubset.mem_preimage_iff.mp hu)⟩
theorem pullbackBallTargetRadius_def {f : X → Y} {hf : (metricSetoidFun f).IsStronglyExtensional}
    (y : Y) (ε : PosReal) {u : X}
    (hu : u ∈ (CompSubset.preimage (metricSetoidFun f) hf (CompSubset.metricBall y ε.1)).pos) :
    (pullbackBallTargetRadius y ε hu).1 = ε.1 - dist y (f u) := by rfl
@[simp, grind =] theorem val_pullbackBallTargetRadius {f : X → Y}
    {hf : (metricSetoidFun f).IsStronglyExtensional} (y : Y) (ε : PosReal) {u : X}
    (hu : u ∈ (CompSubset.preimage (metricSetoidFun f) hf (CompSubset.metricBall y ε.1)).pos) :
    (pullbackBallTargetRadius y ε hu).1 = ε.1 - dist y (f u) := by rfl

/-- Without monotonicity of `ω`, both centered pullback balls belong to `metricBallAt u` and are
included in `f⁻¹(B(y, ε) ∩ B(y', δ))`. -/
theorem rem_pcont5_both_le_preimage {f : X → Y} {ω : X → PosReal → PosReal}
    (hf : IsPointwiseContMod f ω) (y y' : Y) (ε δ : PosReal) {u : X}
    (hu : u ∈ (CompSubset.preimage (metricSetoidFun f) hf.isStronglyExtensional
      ((CompSubset.metricBall y ε.1).inter (CompSubset.metricBall y' δ.1))).pos) :
    let r₁₂ := (ω u (pullbackInterTargetRadius y y' ε δ hu)).1
    let r₁ := (ω u (pullbackBallTargetRadius y ε
      ((CompSubset.preimage_mono hf.isStronglyExtensional inf_le_left).1 hu))).1
    let r₂ := (ω u (pullbackBallTargetRadius y' δ
      ((CompSubset.preimage_mono hf.isStronglyExtensional inf_le_right).1 hu))).1
    CompSubset.metricBall u r₁₂ ∈ CompSubset.metricBallAt u ∧
      CompSubset.metricBall u (r₁ ⊓ r₂) ∈ CompSubset.metricBallAt u ∧
      CompSubset.metricBall u r₁₂ ≤
        CompSubset.preimage (metricSetoidFun f) hf.isStronglyExtensional
          ((CompSubset.metricBall y ε.1).inter (CompSubset.metricBall y' δ.1)) ∧
      CompSubset.metricBall u (r₁ ⊓ r₂) ≤
        CompSubset.preimage (metricSetoidFun f) hf.isStronglyExtensional
          ((CompSubset.metricBall y ε.1).inter (CompSubset.metricBall y' δ.1)) := by
  have hfu := ExtSubset.mem_preimage_iff.mp hu
  let ζ := pullbackInterTargetRadius y y' ε δ hu
  let ζ₁ := pullbackBallTargetRadius y ε
    ((CompSubset.preimage_mono hf.isStronglyExtensional inf_le_left).1 hu)
  let ζ₂ := pullbackBallTargetRadius y' δ
    ((CompSubset.preimage_mono hf.isStronglyExtensional inf_le_right).1 hu)
  have ht₁₂ := (CompSubset.metricBallInter_spec y y' ε.1 δ.1 ⟨f u, hfu⟩).2
  have ht₁ := (CompSubset.OpenMod.metricBall y ε.1).ball_le ⟨f u, hfu.1⟩
  have ht₂ := (CompSubset.OpenMod.metricBall y' δ.1).ball_le ⟨f u, hfu.2⟩
  refine ⟨CompSubset.metricBall_self_mem_metricBallAt u (ω u ζ).2,
    CompSubset.metricBall_self_mem_metricBallAt u (lt_min (ω u ζ₁).2 (ω u ζ₂).2),
    (hf.ball_le_preimage u ζ).trans (CompSubset.preimage_mono hf.isStronglyExtensional ht₁₂), ?_⟩
  rw [CompSubset.preimage_inter]
  exact le_inf ((CompSubset.metricBall_mono u inf_le_left).trans ((hf.ball_le_preimage u ζ₁).trans
      (CompSubset.preimage_mono hf.isStronglyExtensional ht₁)))
    ((CompSubset.metricBall_mono u inf_le_right).trans ((hf.ball_le_preimage u ζ₂).trans
      (CompSubset.preimage_mono hf.isStronglyExtensional ht₂)))

/-- When `ω u` is monotone on `(0, +∞)`, the centered pullback of `β_{B(y, ε), B(y', δ)}(f u)`
coincides with `B(u, ω_{f, u}(op_{B(y, ε)}(f u)) ⊓ ω_{f, u}(op_{B(y', δ)}(f u)))`. -/
theorem rem_pcont5_of_monotone {f : X → Y} {ω : X → PosReal → PosReal}
    (hf : IsPointwiseContMod f ω) (y y' : Y) (ε δ : PosReal) {u : X}
    (hu : u ∈ (CompSubset.preimage (metricSetoidFun f) hf.isStronglyExtensional
      ((CompSubset.metricBall y ε.1).inter (CompSubset.metricBall y' δ.1))).pos)
    (hmono : Monotone (fun r : PosReal ↦ (ω u r).1)) :
    CompSubset.metricBall u (ω u (pullbackInterTargetRadius y y' ε δ hu)).1 =
      CompSubset.metricBall u
        ((ω u (pullbackBallTargetRadius y ε
            ((CompSubset.preimage_mono hf.isStronglyExtensional inf_le_left).1 hu))).1 ⊓
          (ω u (pullbackBallTargetRadius y' δ
            ((CompSubset.preimage_mono hf.isStronglyExtensional inf_le_right).1 hu))).1) := by
  congr 1
  let r₁ := pullbackBallTargetRadius y ε
    ((CompSubset.preimage_mono hf.isStronglyExtensional inf_le_left).1 hu)
  let r₂ := pullbackBallTargetRadius y' δ
    ((CompSubset.preimage_mono hf.isStronglyExtensional inf_le_right).1 hu)
  rcases le_total r₁.1 r₂.1 with hle | hle
  · have hmin : pullbackInterTargetRadius y y' ε δ hu = r₁ := Subtype.ext (inf_eq_left.mpr hle)
    rw [hmin]; exact (inf_eq_left.mpr (hmono hle)).symm
  · have hmin : pullbackInterTargetRadius y y' ε δ hu = r₂ := Subtype.ext (inf_eq_right.mpr hle)
    rw [hmin]; exact (inf_eq_right.mpr (hmono hle)).symm
end PointwiseContBallInter

/-! ### Source-errata counterexamples and sharpness witnesses -/

@[instance_reducible] private def asymBoolIneq : Ineq Bool where
  r := Eq; iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩
  ineq a b := a = false ∧ b = true; irrefl_of_equiv := by rintro a b rfl ⟨rfl, h⟩; cases h
private theorem isExtIneq_asymBool : @IsExtIneq Bool asymBoolIneq :=
  @IsExtIneq.mk Bool asymBoolIneq fun hx hy h ↦ by cases hx; cases hy; exact h

/-- Counterexample on `ℝ` refuting the literal typographic claim `BaseIneq ℬ x x' → x =_X x'`. -/
theorem not_baseIneq_imp_equiv_real :
    BaseIneq (CompSubset.metricBallSet ℝ) (0 : ℝ) 1 ∧ (0 : ℝ) ≠ 1 :=
  ⟨(dist_pos_iff_baseIneq_metricBallSet (0 : ℝ) 1).mp (by rw [Real.dist_eq]; norm_num),
   zero_ne_one⟩

/-- Counterexample on `Bool` showing that without `[IsSymmIneq X]`, a complemented subset need not
be a strongly extensional pair and `BaseIneq ℬ x x'` need not imply `x ≠ᵢ x'`. -/
theorem not_baseIneq_imp_ineq_without_symm :
    ∃ (inst : Ineq Bool), @IsExtIneq Bool inst ∧
      ∃ (A : @CompSubset Bool inst)
        (ℬ : @ExtSubset (@CompSubset Bool inst) (@CompSubset.instSetoid Bool inst)),
        A ∈ ℬ ∧ ¬ @ExtSubset.IsStronglyExtPair Bool inst A.pos A.neg ∧
          @BaseIneq Bool inst ℬ true false ∧ ¬ @Ineq.ineq Bool inst true false := by
  let _ : Ineq Bool := asymBoolIneq
  have hdisj : (ExtSubset.singleton false).Disj (ExtSubset.singleton true) := by
    rintro a rfl b rfl; exact ⟨rfl, rfl⟩
  let A : CompSubset Bool := ⟨ExtSubset.singleton false, ExtSubset.singleton true, hdisj⟩
  let ℬ : ExtSubset (CompSubset Bool) := ExtSubset.singleton A
  have hnot : ¬ (true ≠ᵢ false) := by rintro ⟨h, _⟩; cases h
  exact ⟨asymBoolIneq, isExtIneq_asymBool, A, ℬ, ExtSubset.mem_singleton_self A,
    fun hse ↦ hnot (hse (Or.inr ⟨rfl, rfl⟩)), ⟨A, ExtSubset.mem_singleton_self A,
      Or.inr ⟨ExtSubset.mem_singleton_self false, ExtSubset.mem_singleton_self true⟩⟩, hnot⟩

/-- Counterexample on `ℝ` showing that when `ℬ` contains a non-`1`-tight complemented subset
`G = ((-1, 1), ℝ \ (-2, 2))`, `BaseIneq ℬ` is not extensional with respect to `BaseEq ℬ`. -/
theorem not_isExtIneq_baseInducedIneq_real :
    ∃ ℬ : ExtSubset (CompSubset ℝ), BaseEq ℬ 1 3 ∧ BaseIneq ℬ 0 3 ∧ ¬ BaseIneq ℬ 0 1 ∧
      ¬ @IsExtIneq ℝ (baseInducedIneq ℬ) := by
  have hdisj : (ExtSubset.metricOpenBall (0 : ℝ) 1).Disj (ExtSubset.metricBallCompl (0 : ℝ) 2) :=
    (ExtSubset.disj_metricOpenBall_metricBallCompl 0 1).mono le_rfl
      (ExtSubset.metricBallCompl_anti 0 (by norm_num : (1 : ℝ) ≤ 2))
  let G : CompSubset ℝ := ⟨ExtSubset.metricOpenBall 0 1, ExtSubset.metricBallCompl 0 2, hdisj⟩
  let ℬ : ExtSubset (CompSubset ℝ) := ExtSubset.singleton G
  have h1not : (1 : ℝ) ∉ G.pos := by change ¬ (dist (0 : ℝ) 1 < 1); rw [Real.dist_eq]; norm_num
  have h3not : (3 : ℝ) ∉ G.pos := by change ¬ (dist (0 : ℝ) 3 < 1); rw [Real.dist_eq]; norm_num
  have heq13 : BaseEq ℬ 1 3 := fun B hB ↦ by
    rw [ExtSubset.mem_singleton_iff, CompSubset.equiv_iff_eq] at hB; subst hB
    exact ⟨fun h ↦ False.elim (h1not h), fun h ↦ False.elim (h3not h)⟩
  have hineq03 : BaseIneq ℬ 0 3 := ⟨G, ExtSubset.mem_singleton_self G, Or.inl
    ⟨by change dist (0 : ℝ) 0 < 1; rw [Real.dist_eq]; norm_num,
     by change (2 : ℝ) ≤ dist (0 : ℝ) 3; rw [Real.dist_eq]; norm_num⟩⟩
  have hnot01 : ¬ BaseIneq ℬ 0 1 := by
    rintro ⟨B, hB, ⟨_, h1neg⟩ | ⟨h1pos, _⟩⟩ <;>
      (rw [ExtSubset.mem_singleton_iff, CompSubset.equiv_iff_eq] at hB; subst hB)
    · change (2 : ℝ) ≤ dist (0 : ℝ) 1 at h1neg; rw [Real.dist_eq] at h1neg; norm_num at h1neg
    · exact h1not h1pos
  exact ⟨ℬ, heq13, hineq03, hnot01, fun hext ↦ hnot01
    (@IsExtIneq.ext ℝ (baseInducedIneq ℬ) hext 0 0 3 1 (BaseEq.refl ℬ 0) heq13.symm hineq03)⟩

attribute [-instance] instIneqSubtype instIsExtIneqSubtype in
/-- Counterexample on `[0, 1]` showing that `(x, ε), (y, δ) ↦ B(z, (ε - d(x, z)) ⊓ (δ - d(y, z)))`
depends on the chosen ball presentation (`B(0, 5/4) = B(0, 2)` yet `B(1, 1/4) ≠ B(1, 1/2)`). -/
theorem not_wellDefined_metricBallInter_unitInterval :
    let I01 := Set.Icc (0 : ℝ) 1
    let x₀ : I01 := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
    let z₁ : I01 := ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩
    CompSubset.metricBall x₀ (5 / 4) = CompSubset.metricBall x₀ 2 ∧
      ∃ (hz₁ : z₁ ∈ ((CompSubset.metricBall x₀ (5 / 4)).inter
            (CompSubset.metricBall x₀ (3 / 2))).pos)
        (hz₂ : z₁ ∈ ((CompSubset.metricBall x₀ 2).inter
            (CompSubset.metricBall x₀ (3 / 2))).pos),
        (CompSubset.metricBallInter x₀ x₀ (5 / 4) (3 / 2) ⟨z₁, hz₁⟩).1 ≠
          (CompSubset.metricBallInter x₀ x₀ 2 (3 / 2) ⟨z₁, hz₂⟩).1 := by
  let I01 := Set.Icc (0 : ℝ) 1
  let x₀ : I01 := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  let z₁ : I01 := ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩
  have hball_eq : CompSubset.metricBall x₀ (5 / 4) = CompSubset.metricBall x₀ 2 := by
    apply CompSubset.ext <;> apply SetLike.ext <;> rintro ⟨w, hw0, hw1⟩
    · rw [CompSubset.pos_metricBall, CompSubset.pos_metricBall, ExtSubset.mem_metricOpenBall_iff,
        ExtSubset.mem_metricOpenBall_iff, Subtype.dist_eq, Real.dist_eq]
      exact ⟨fun _ ↦ abs_lt.mpr ⟨by linarith, by linarith⟩,
        fun _ ↦ abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    · rw [CompSubset.neg_metricBall, CompSubset.neg_metricBall, ExtSubset.mem_metricBallCompl_iff,
        ExtSubset.mem_metricBallCompl_iff, Subtype.dist_eq, Real.dist_eq]
      have h54 : ¬ (5 / 4 ≤ |0 - w|) := not_le.mpr (abs_lt.mpr ⟨by linarith, by linarith⟩)
      have h2 : ¬ (2 ≤ |0 - w|) := not_le.mpr (abs_lt.mpr ⟨by linarith, by linarith⟩)
      exact ⟨fun h ↦ False.elim (h54 h), fun h ↦ False.elim (h2 h)⟩
  have hz₁ : z₁ ∈ ((CompSubset.metricBall x₀ (5 / 4)).inter
      (CompSubset.metricBall x₀ (3 / 2))).pos := by
    change z₁ ∈ (CompSubset.metricBall x₀ (5 / 4)).pos ∧
      z₁ ∈ (CompSubset.metricBall x₀ (3 / 2)).pos
    constructor <;> (rw [CompSubset.pos_metricBall, ExtSubset.mem_metricOpenBall_iff,
      Subtype.dist_eq, Real.dist_eq]; norm_num)
  have hz₂ : z₁ ∈ ((CompSubset.metricBall x₀ 2).inter
      (CompSubset.metricBall x₀ (3 / 2))).pos := by
    change z₁ ∈ (CompSubset.metricBall x₀ 2).pos ∧ z₁ ∈ (CompSubset.metricBall x₀ (3 / 2)).pos
    constructor <;> (rw [CompSubset.pos_metricBall, ExtSubset.mem_metricOpenBall_iff,
      Subtype.dist_eq, Real.dist_eq]; norm_num)
  refine ⟨hball_eq, hz₁, hz₂, fun heq ↦ ?_⟩
  let w : I01 := ⟨5 / 8, by constructor <;> norm_num⟩
  have hw₂ : w ∈ (CompSubset.metricBallInter x₀ x₀ 2 (3 / 2) ⟨z₁, hz₂⟩).1.pos := by
    rw [CompSubset.val_metricBallInter_apply, CompSubset.pos_metricBall,
      ExtSubset.mem_metricOpenBall_iff, Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq,
      Real.dist_eq]; norm_num
  have hw₁ : w ∈ (CompSubset.metricBallInter x₀ x₀ (5 / 4) (3 / 2) ⟨z₁, hz₁⟩).1.pos := heq ▸ hw₂
  rw [CompSubset.val_metricBallInter_apply, CompSubset.pos_metricBall,
    ExtSubset.mem_metricOpenBall_iff, Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq,
    Real.dist_eq] at hw₁; norm_num at hw₁

/-- Counterexample on `ℝ` showing that without monotonicity of `ω_{f, u}`, the ball equality in
`rem_pcont5_of_monotone` fails for `f = id` and `ω _ ε := if ε ≤ 1 then ε else 1/2`. -/
theorem not_rem_pcont5_without_monotone_real :
    let ω : ℝ → PosReal → PosReal := fun _ ε ↦ if ε.1 ≤ 1 then ε else ⟨1 / 2, by norm_num⟩
    let ε : PosReal := ⟨1, zero_lt_one⟩; let δ : PosReal := ⟨2, two_pos⟩
    ∃ (hf : IsPointwiseContMod (id : ℝ → ℝ) ω)
      (hu : (0 : ℝ) ∈ (CompSubset.preimage (metricSetoidFun (id : ℝ → ℝ)) hf.isStronglyExtensional
        ((CompSubset.metricBall (0 : ℝ) ε.1).inter (CompSubset.metricBall (0 : ℝ) δ.1))).pos),
      CompSubset.metricBall (0 : ℝ) (ω 0 (pullbackInterTargetRadius (0 : ℝ) 0 ε δ hu)).1 ≠
        CompSubset.metricBall (0 : ℝ)
          ((ω 0 (pullbackBallTargetRadius (0 : ℝ) ε
              ((CompSubset.preimage_mono hf.isStronglyExtensional inf_le_left).1 hu))).1 ⊓
            (ω 0 (pullbackBallTargetRadius (0 : ℝ) δ
              ((CompSubset.preimage_mono hf.isStronglyExtensional inf_le_right).1 hu))).1) := by
  let ω : ℝ → PosReal → PosReal := fun _ ε ↦ if ε.1 ≤ 1 then ε else ⟨1 / 2, by norm_num⟩
  let ε : PosReal := ⟨1, zero_lt_one⟩; let δ : PosReal := ⟨2, two_pos⟩
  have hf : IsPointwiseContMod (id : ℝ → ℝ) ω := fun x₀ r x hx ↦ by
    dsimp [ω] at hx; split_ifs at hx with hr
    · exact hx
    · change dist x x₀ < 1 / 2 at hx; change dist x x₀ < r.1; linarith
  have hu : (0 : ℝ) ∈ (CompSubset.preimage (metricSetoidFun (id : ℝ → ℝ)) hf.isStronglyExtensional
      ((CompSubset.metricBall (0 : ℝ) ε.1).inter (CompSubset.metricBall (0 : ℝ) δ.1))).pos :=
    ExtSubset.mem_preimage_iff.mpr ⟨by simp [ε], by simp [δ]⟩
  refine ⟨hf, hu, fun heq ↦ ?_⟩
  let hu₁ := (CompSubset.preimage_mono hf.isStronglyExtensional inf_le_left).1 hu
  let hu₂ := (CompSubset.preimage_mono hf.isStronglyExtensional inf_le_right).1 hu
  have hval : pullbackInterTargetRadius (0 : ℝ) 0 ε δ hu = ⟨1, zero_lt_one⟩ := by
    apply Subtype.ext; rw [val_pullbackInterTargetRadius, id_eq, dist_self]; dsimp [ε, δ]
    norm_num
  have hval₁ : pullbackBallTargetRadius (0 : ℝ) ε hu₁ = ⟨1, zero_lt_one⟩ := by
    apply Subtype.ext; rw [val_pullbackBallTargetRadius, id_eq, dist_self]; dsimp [ε]; norm_num
  have hval₂ : pullbackBallTargetRadius (0 : ℝ) δ hu₂ = ⟨2, two_pos⟩ := by
    apply Subtype.ext; rw [val_pullbackBallTargetRadius, id_eq, dist_self]; dsimp [δ]; norm_num
  have hr_inter : (ω 0 (pullbackInterTargetRadius (0 : ℝ) 0 ε δ hu)).1 = 1 := by
    rw [hval]; dsimp [ω]; simp
  have hr_meet : ((ω 0 (pullbackBallTargetRadius (0 : ℝ) ε hu₁)).1 ⊓
      (ω 0 (pullbackBallTargetRadius (0 : ℝ) δ hu₂)).1) = 1 / 2 := by
    rw [hval₁, hval₂]; dsimp [ω]; norm_num
  change CompSubset.metricBall (0 : ℝ) (ω 0 (pullbackInterTargetRadius (0 : ℝ) 0 ε δ hu)).1 =
    CompSubset.metricBall (0 : ℝ) ((ω 0 (pullbackBallTargetRadius (0 : ℝ) ε hu₁)).1 ⊓
      (ω 0 (pullbackBallTargetRadius (0 : ℝ) δ hu₂)).1) at heq
  rw [hr_inter, hr_meet] at heq
  have h12 := (real_metricBall_eq_iff zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2)).mp heq
  norm_num at h12

/-- For the uniformly continuous map `f(x) = |x|` on `ℝ`, `f⁻¹(B(2, 1)) ∉ metricBallSet ℝ`. -/
theorem exists_preimage_metricBall_notMem_metricBallSet_real :
    ∃ hf : IsUniformContMod (fun x : ℝ ↦ |x|) id,
      CompSubset.preimage (metricSetoidFun (fun x : ℝ ↦ |x|)) hf.isStronglyExtensional
        (CompSubset.metricBall (2 : ℝ) 1) ∉ CompSubset.metricBallSet ℝ := by
  have hf : IsUniformContMod (fun x : ℝ ↦ |x|) id := fun ε x x' hlt ↦ by
    change dist |x| |x'| < ε.1; change dist x x' < ε.1 at hlt; rw [Real.dist_eq] at hlt ⊢
    exact lt_of_le_of_lt (abs_abs_sub_abs_le_abs_sub x x') hlt
  refine ⟨hf, fun ⟨c, r, _, heq⟩ ↦ ?_⟩
  have hm2 : (-2 : ℝ) ∈ (CompSubset.metricBall c r).pos := by
    rw [← heq, CompSubset.pos_preimage, ExtSubset.mem_preimage_iff, CompSubset.pos_metricBall,
      ExtSubset.mem_metricOpenBall_iff, metricSetoidFun_apply, Real.dist_eq]; norm_num
  have hp2 : (2 : ℝ) ∈ (CompSubset.metricBall c r).pos := by
    rw [← heq, CompSubset.pos_preimage, ExtSubset.mem_preimage_iff, CompSubset.pos_metricBall,
      ExtSubset.mem_metricOpenBall_iff, metricSetoidFun_apply, Real.dist_eq]; norm_num
  rw [CompSubset.pos_metricBall, ExtSubset.mem_metricOpenBall_iff, Real.dist_eq] at hm2 hp2
  have h0ball : (0 : ℝ) ∈ (CompSubset.metricBall c r).pos := by
    rw [CompSubset.pos_metricBall, ExtSubset.mem_metricOpenBall_iff, Real.dist_eq, sub_zero]
    rcases abs_lt.mp hm2 with ⟨h1, h2⟩; rcases abs_lt.mp hp2 with ⟨h3, h4⟩
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  rw [← heq, CompSubset.pos_preimage, ExtSubset.mem_preimage_iff, CompSubset.pos_metricBall,
    ExtSubset.mem_metricOpenBall_iff, metricSetoidFun_apply, Real.dist_eq] at h0ball
  norm_num at h0ball

end Papers.arxiv_2312_17095
