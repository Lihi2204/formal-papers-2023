module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Iosif Petrakis, "Topologies of open complemented subsets", arXiv:2312.17095 (v2),
https://arxiv.org/abs/2312.17095. Original paper copyright (c) 2023 Iosif Petrakis, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2312_17095.BaseContinuityDefs

import Mathlib.Tactic.Linarith

/-!
# Properties of `csb`-Continuity, Metric Bridge on `ℝ`, and Subcategory Separation

Formalization of the second half of Section 10 (line 4086 and Proposition `\label{prp: csbpcont1}`
(i)–(v), lines 4085–4120) of Iosif Petrakis, "Topologies of open complemented subsets"
(`arXiv:2312.17095v2`), together with the metric-to-`csb` continuity bridge on `ℝ`, strict
subcategory separations, and source-errata counterexamples, under standard Lean axioms:

* Reflection of base inequality `BaseIneq` and preservation of base equality `BaseEq` under both
  `CSBContFun` (with explicit pullback witnesses) and general `IsCSContinuous` maps.
* Uniqueness and canonical representation of pointwise continuity moduli
  `CSBContFun.candPointwiseMod` (`\label{prp: csbpcont1}`(i)).
* Base-coherence `CSBContFun.IsBaseCoherent` characterizing existence of a pointwise modulus of
  continuity, and comparison with the literal base-only condition `IsCSBPointwiseContOnBase`
  (`\label{prp: csbpcont1}`(ii)).
* Exact `iff` characterizations for top base-modulus preservation (`\label{prp: csbpcont1}`(iii))
  and intersection pullback compatibility (`\label{prp: csbpcont1}`(v)), plus the unconditional
  empty-locus base-modulus identity (`\label{prp: csbpcont1}`(iv)).
* Real metric-to-`csb` pointwise continuity bridge (`PointwiseContFun.toCSBPointwiseContFunReal`)
  via unique real ball centers and radii (`real_metricBall_eq_iff`), witnessing strictness of
  `(csbTop, csbUnifCont) < (csbTop, csbPointCont)` via the constant zero map on `ℝ`.
* Source-errata counterexamples on `(ℝ, CSBase.ofMetric ℝ)`.

## Main declarations

* Base-inequality reflection and base-equality preservation:
  `Papers.«arxiv-2312.17095».CSBContFun.baseIneqAt_opPull_ofBase`,
  `Papers.«arxiv-2312.17095».CSBContFun.baseIneq_of_baseIneqAt_map`,
  `Papers.«arxiv-2312.17095».CSBContFun.baseIneq_of_map`,
  `Papers.«arxiv-2312.17095».CSBContFun.baseEq_map`,
  `Papers.«arxiv-2312.17095».IsCSContinuous.baseIneq_of_map`,
  `Papers.«arxiv-2312.17095».IsCSContinuous.baseEq_map`.
* Proposition `\label{prp: csbpcont1}`(i)–(v):
  `Papers.«arxiv-2312.17095».CSBContFun.candPointwiseMod`,
  `Papers.«arxiv-2312.17095».CSBPointwiseContFun.mod_eq_candPointwiseMod`,
  `Papers.«arxiv-2312.17095».IsCSBPointwiseContMod.unique`,
  `Papers.«arxiv-2312.17095».CSBContFun.IsBaseCoherent`,
  `Papers.«arxiv-2312.17095».CSBPointwiseContFun.isBaseCoherent`,
  `Papers.«arxiv-2312.17095».exists_isCSBPointwiseContMod_iff_isBaseCoherent`,
  `Papers.«arxiv-2312.17095».IsCSBPointwiseContOnBase`,
  `Papers.«arxiv-2312.17095».isCSBPointwiseContMod_iff_onBase_and_isBaseCoherent`,
  `Papers.«arxiv-2312.17095».CSBPointwiseContFun.mod_βX_eq_iff_opPull_topSubset`,
  `Papers.«arxiv-2312.17095».CSBPointwiseContFun.mod_βEmpty_eq`,
  `Papers.«arxiv-2312.17095».CSBPointwiseContFun.mod_inter_eq_iff_opPull_inter`.
* Real metric bridge and strict subcategory separation:
  `Papers.«arxiv-2312.17095».PointwiseContFun.toCSBPointwiseContFunReal`,
  `Papers.«arxiv-2312.17095».no_csbUniformContFun_const_zero_real`,
  `Papers.«arxiv-2312.17095».not_full_toPointContFunctor_real`.
* Source-errata counterexamples:
  `Papers.«arxiv-2312.17095».not_comp_isCSBPointwiseContOnBase_real`,
  `Papers.«arxiv-2312.17095».not_csbpcont1_ii_without_pointwise_real`,
  `Papers.«arxiv-2312.17095».not_csbpcont1_iii_real`,
  `Papers.«arxiv-2312.17095».not_csbpcont1_v_real`.

## Source correspondence

* `main.tex`, Section 10 (`\label{sec: csbcont}`, lines 4085–4120):
  reflection of base inequality (line 4086) and Proposition `\label{prp: csbpcont1}`(i)–(v)
  (lines 4092–4115).
-/

public section

namespace Papers.arxiv_2312_17095

open CategoryTheory
open scoped Papers.arxiv_2312_17095

universe u v w

attribute [local instance 100] metricIneq isExtIneq_metricIneq isTightIneq_metricIneq
  isApartness_metricIneq isSymmIneq_metricIneq isCotransIneq_metricIneq

/-! ### Reflection of base inequality and preservation of base equality -/

section BaseReflection

variable {X : Type u} {Y : Type v}
  [Ineq X] [IsExtIneq X] [Ineq Y] [IsExtIneq Y]
  {ℬ : CSBase X} {𝒞 : CSBase Y}

/-- Explicit pullback witness for reflection of base inequality: if `F x ∈ C¹` and `F x' ∈ C⁰` for
`C ∈ 𝒞`, then `(F.opPull (ofBase 𝒞 C) x).1` lies in `ℬ` and witnesses `BaseIneqAt _ x x'`. -/
theorem CSBContFun.baseIneqAt_opPull_ofBase (F : CSBContFun ℬ 𝒞) (C : ↥𝒞.carrier)
    {x x' : X} (hx : F x ∈ C.1.pos) (hx' : F x' ∈ C.1.neg) :
    let opC := CSBase.OpenMod.ofBase 𝒞 C
    let xp : ↥(CompSubset.preimage F.toSetoidFun F.isStronglyExtensional C.1).pos :=
      ⟨x, ExtSubset.mem_preimage_iff.mpr hx⟩
    (F.opPull opC xp).1 ∈ ℬ.carrier ∧ BaseIneqAt (F.opPull opC xp).1 x x' := by
  let opC := CSBase.OpenMod.ofBase 𝒞 C
  let xp : ↥(CompSubset.preimage F.toSetoidFun F.isStronglyExtensional C.1).pos :=
    ⟨x, ExtSubset.mem_preimage_iff.mpr hx⟩
  refine ⟨(F.opPull opC xp).2, baseIneqAt_iff.mpr (Or.inl ⟨(F.opPull opC).mem_pos xp, ?_⟩)⟩
  exact ((F.opPull opC).base_le xp).2 (ExtSubset.mem_preimage_iff.mpr hx')

/-- Symmetric reflection of single-subset base inequality along a `CSBContFun`. -/
theorem CSBContFun.baseIneq_of_baseIneqAt_map (F : CSBContFun ℬ 𝒞) (C : ↥𝒞.carrier)
    {x x' : X} (h : BaseIneqAt C.1 (F x) (F x')) : BaseIneq ℬ.carrier x x' := by
  rw [baseIneqAt_iff] at h
  rcases h with ⟨hx, hx'⟩ | ⟨hx', hx⟩
  · have hw := F.baseIneqAt_opPull_ofBase C hx hx'
    exact baseIneq_iff.mpr ⟨_, hw.1, hw.2⟩
  · have hw := F.baseIneqAt_opPull_ofBase C hx' hx
    exact baseIneq_iff.mpr ⟨_, hw.1, hw.2.symm⟩

/-- Reflection of base inequality along a `CSBContFun`: `BaseIneq 𝒞 (F x) (F x')` implies
`BaseIneq ℬ x x'`. -/
theorem CSBContFun.baseIneq_of_map (F : CSBContFun ℬ 𝒞) {x x' : X}
    (h : BaseIneq 𝒞.carrier (F x) (F x')) : BaseIneq ℬ.carrier x x' := by
  rw [baseIneq_iff] at h
  rcases h with ⟨C, hC, hxx'⟩
  exact F.baseIneq_of_baseIneqAt_map ⟨C, hC⟩ hxx'

/-- General reflection of base inequality along any `cs`-continuous function between induced
base topologies `ℬ.toCSTopology` and `𝒞.toCSTopology`. -/
theorem IsCSContinuous.baseIneq_of_map {f : SetoidFun X Y}
    (hf : IsCSContinuous ℬ.toCSTopology 𝒞.toCSTopology f) {x x' : X}
    (h : BaseIneq 𝒞.carrier (f x) (f x')) : BaseIneq ℬ.carrier x x' := by
  rw [baseIneq_iff] at h ⊢
  rcases h with ⟨C, hC, hxx'⟩
  rw [baseIneqAt_iff] at hxx'
  have hopen : ℬ.IsOpen (CompSubset.preimage f hf.isStronglyExtensional C) :=
    ℬ.mem_toCSTopology_iff.mp (hf.preimage_mem (𝒞.base_mem_toCSTopology hC))
  rw [CSBase.isOpen_def] at hopen
  rcases hxx' with ⟨hx, hx'⟩ | ⟨hx', hx⟩
  · rcases hopen x (ExtSubset.mem_preimage_iff.mpr hx) with ⟨B, hB, hxB, hBC⟩
    exact ⟨B, hB, baseIneqAt_iff.mpr (Or.inl ⟨hxB, hBC.2 (ExtSubset.mem_preimage_iff.mpr hx')⟩)⟩
  · rcases hopen x' (ExtSubset.mem_preimage_iff.mpr hx') with ⟨B, hB, hx'B, hBC⟩
    exact ⟨B, hB, baseIneqAt_iff.mpr (Or.inr ⟨hx'B, hBC.2 (ExtSubset.mem_preimage_iff.mpr hx)⟩)⟩

/-- General preservation of base equality along any `cs`-continuous function between induced
base topologies `ℬ.toCSTopology` and `𝒞.toCSTopology`. -/
theorem IsCSContinuous.baseEq_map {f : SetoidFun X Y}
    (hf : IsCSContinuous ℬ.toCSTopology 𝒞.toCSTopology f) {x x' : X}
    (h : BaseEq ℬ.carrier x x') : BaseEq 𝒞.carrier (f x) (f x') := by
  rw [baseEq_iff] at h ⊢
  intro C hC
  have hopen : ℬ.IsOpen (CompSubset.preimage f hf.isStronglyExtensional C) :=
    ℬ.mem_toCSTopology_iff.mp (hf.preimage_mem (𝒞.base_mem_toCSTopology hC))
  rw [CSBase.isOpen_def] at hopen
  constructor
  · intro hx
    rcases hopen x (ExtSubset.mem_preimage_iff.mpr hx) with ⟨B, hB, hxB, hBC⟩
    exact ExtSubset.mem_preimage_iff.mp (hBC.1 ((h B hB).mp hxB))
  · intro hx'
    rcases hopen x' (ExtSubset.mem_preimage_iff.mpr hx') with ⟨B, hB, hx'B, hBC⟩
    exact ExtSubset.mem_preimage_iff.mp (hBC.1 ((h B hB).mpr hx'B))

/-- Preservation of base equality along a `CSBContFun`: `BaseEq ℬ x x'` implies
`BaseEq 𝒞 (F x) (F x')`. -/
theorem CSBContFun.baseEq_map (F : CSBContFun ℬ 𝒞) {x x' : X}
    (h : BaseEq ℬ.carrier x x') : BaseEq 𝒞.carrier (F x) (F x') :=
  F.isCSContinuous.baseEq_map h

end BaseReflection

/-! ### Candidate modulus, uniqueness, and base-coherence (`prp: csbpcont1` (i)–(v)) -/

section PropositionCSBPCont1

variable {X : Type u} {Y : Type v}
  [Ineq X] [IsExtIneq X] [Ineq Y] [IsExtIneq Y]
  {ℬ : CSBase X} {𝒞 : CSBase Y}

/-- Canonical candidate pointwise continuity modulus induced by `F : CSBContFun ℬ 𝒞` via pullback
of constant basic moduli `OpenMod.ofBase 𝒞 C`. -/
def CSBContFun.candPointwiseMod (F : CSBContFun ℬ 𝒞) (x : X) (C : ↥(𝒞.baseAt (F x))) :
    ↥(ℬ.baseAt x) :=
  (F.opPull (CSBase.OpenMod.ofBase 𝒞 (CSBase.baseAtToCarrier C))).applyBaseAt
    ⟨x, ExtSubset.mem_preimage_iff.mpr (CSBase.mem_pos_of_baseAt C)⟩

theorem CSBContFun.candPointwiseMod_def (F : CSBContFun ℬ 𝒞) (x : X) (C : ↥(𝒞.baseAt (F x))) :
    F.candPointwiseMod x C =
      (F.opPull (CSBase.OpenMod.ofBase 𝒞 (CSBase.baseAtToCarrier C))).applyBaseAt
        ⟨x, ExtSubset.mem_preimage_iff.mpr (CSBase.mem_pos_of_baseAt C)⟩ := by rfl

@[simp, grind =] theorem CSBContFun.val_candPointwiseMod (F : CSBContFun ℬ 𝒞) (x : X)
    (C : ↥(𝒞.baseAt (F x))) :
    (F.candPointwiseMod x C).1 =
      (F.opPull (CSBase.OpenMod.ofBase 𝒞 (CSBase.baseAtToCarrier C))
        ⟨x, ExtSubset.mem_preimage_iff.mpr (CSBase.mem_pos_of_baseAt C)⟩).1 := by rfl

/-- The candidate pointwise modulus satisfies `F.candPointwiseMod x C ≤ F⁻¹(C)`. -/
theorem CSBContFun.candPointwiseMod_le_preimage (F : CSBContFun ℬ 𝒞) (x : X)
    (C : ↥(𝒞.baseAt (F x))) :
    (F.candPointwiseMod x C).1 ≤
      CompSubset.preimage F.toSetoidFun F.isStronglyExtensional C.1 :=
  (F.opPull (CSBase.OpenMod.ofBase 𝒞 (CSBase.baseAtToCarrier C))).base_le
    ⟨x, ExtSubset.mem_preimage_iff.mpr (CSBase.mem_pos_of_baseAt C)⟩

private lemma val_opPull_ofBase_congr (F : CSBContFun ℬ 𝒞)
    {B₁ B₂ : ↥𝒞.carrier} (hB : B₁ = B₂) {x : X}
    (hx₁ : x ∈ (CompSubset.preimage F.toSetoidFun F.isStronglyExtensional B₁.1).pos)
    (hx₂ : x ∈ (CompSubset.preimage F.toSetoidFun F.isStronglyExtensional B₂.1).pos) :
    (F.opPull (CSBase.OpenMod.ofBase 𝒞 B₁) ⟨x, hx₁⟩).1 =
      (F.opPull (CSBase.OpenMod.ofBase 𝒞 B₂) ⟨x, hx₂⟩).1 := by
  subst hB
  rfl

/-- Congruence of `F.candPointwiseMod` with respect to `x ≈ x'`. -/
theorem CSBContFun.candPointwiseMod_congr (F : CSBContFun ℬ 𝒞) {x x' : X} (hxx' : x ≈ x')
    (C : ↥(𝒞.baseAt (F x))) :
    (F.candPointwiseMod x C).1 =
      (F.candPointwiseMod x' (CSBase.baseAtCast (F.map_equiv hxx') C)).1 := by
  have hcar : CSBase.baseAtToCarrier (CSBase.baseAtCast (F.map_equiv hxx') C) =
      CSBase.baseAtToCarrier C := Subtype.ext rfl
  have hx' : x' ∈ (CompSubset.preimage F.toSetoidFun F.isStronglyExtensional
      (CSBase.baseAtToCarrier C).1).pos :=
    ExtSubset.mem_preimage_iff.mpr
      ((CSBase.baseAtToCarrier C).1.pos.isExt (F.map_equiv hxx') (CSBase.mem_pos_of_baseAt C))
  simp only [CSBContFun.val_candPointwiseMod]
  exact ((F.opPull (CSBase.OpenMod.ofBase 𝒞 (CSBase.baseAtToCarrier C))).val_congr
      (x' := ⟨x', hx'⟩) hxx').trans (val_opPull_ofBase_congr F hcar.symm hx' _)

/-- For any `F : CSBPointwiseContFun ℬ 𝒞`, its pointwise modulus agrees with
`F.toCSBContFun.candPointwiseMod`. -/
theorem CSBPointwiseContFun.mod_eq_candPointwiseMod (F : CSBPointwiseContFun ℬ 𝒞) (x : X)
    (C : ↥(𝒞.baseAt (F x))) : F.mod x C = F.toCSBContFun.candPointwiseMod x C := by
  let opC := CSBase.OpenMod.ofBase 𝒞 (CSBase.baseAtToCarrier C)
  let xp : ↥(CompSubset.preimage F.toSetoidFun F.isStronglyExtensional C.1).pos :=
    ⟨x, ExtSubset.mem_preimage_iff.mpr (CSBase.mem_pos_of_baseAt C)⟩
  have heq := (F.isPointwiseCont opC xp).symm
  have harg : opC.applyBaseAt ⟨F x, ExtSubset.mem_preimage_iff.mp xp.2⟩ = C :=
    Subtype.ext (by rw [CSBase.OpenMod.val_applyBaseAt, CSBase.OpenMod.ofBase_apply]; rfl)
  rwa [harg] at heq

/-- Value-level formula for `F.mod` in terms of `F.toCSBContFun.opPull`. -/
theorem CSBPointwiseContFun.val_mod_eq_opPull (F : CSBPointwiseContFun ℬ 𝒞) (x : X)
    (C : ↥(𝒞.baseAt (F x))) :
    (F.mod x C).1 =
      (F.toCSBContFun.opPull (CSBase.OpenMod.ofBase 𝒞 (CSBase.baseAtToCarrier C))
        ⟨x, ExtSubset.mem_preimage_iff.mpr (CSBase.mem_pos_of_baseAt C)⟩).1 :=
  congrArg Subtype.val (F.mod_eq_candPointwiseMod x C)

/-- Inclusion `(F.mod x C).1 ≤ F⁻¹(C)` for every pointwise `csb`-continuous function. -/
theorem CSBPointwiseContFun.mod_le_preimage (F : CSBPointwiseContFun ℬ 𝒞) (x : X)
    (C : ↥(𝒞.baseAt (F x))) :
    (F.mod x C).1 ≤ CompSubset.preimage F.toSetoidFun F.isStronglyExtensional C.1 := by
  rw [F.mod_eq_candPointwiseMod x C]
  exact F.toCSBContFun.candPointwiseMod_le_preimage x C

/-- Congruence of `F.mod` with respect to `x ≈ x'`. -/
theorem CSBPointwiseContFun.mod_congr (F : CSBPointwiseContFun ℬ 𝒞) {x x' : X} (hxx' : x ≈ x')
    (C : ↥(𝒞.baseAt (F x))) :
    (F.mod x C).1 =
      (F.mod x' (CSBase.baseAtCast (F.toCSBContFun.map_equiv hxx') C)).1 := by
  rw [F.mod_eq_candPointwiseMod x C,
    F.mod_eq_candPointwiseMod x' (CSBase.baseAtCast (F.toCSBContFun.map_equiv hxx') C)]
  exact F.toCSBContFun.candPointwiseMod_congr hxx' C

/-- Any pointwise continuity modulus `ω` for `F : CSBContFun ℬ 𝒞` equals `F.candPointwiseMod`. -/
theorem IsCSBPointwiseContMod.eq_candPointwiseMod {F : CSBContFun ℬ 𝒞}
    {ω : ∀ x : X, ↥(𝒞.baseAt (F x)) → ↥(ℬ.baseAt x)} (hω : IsCSBPointwiseContMod F ω) :
    ω = F.candPointwiseMod := by
  funext x C
  exact ({ toCSBContFun := F, mod := ω, isPointwiseCont := hω } :
    CSBPointwiseContFun ℬ 𝒞).mod_eq_candPointwiseMod x C

/-- Uniqueness of the pointwise continuity modulus of a `CSBContFun`. -/
theorem IsCSBPointwiseContMod.unique {F : CSBContFun ℬ 𝒞}
    {ω₁ ω₂ : ∀ x : X, ↥(𝒞.baseAt (F x)) → ↥(ℬ.baseAt x)}
    (h₁ : IsCSBPointwiseContMod F ω₁) (h₂ : IsCSBPointwiseContMod F ω₂) : ω₁ = ω₂ :=
  h₁.eq_candPointwiseMod.trans h₂.eq_candPointwiseMod.symm

/-- Base-coherence of `F : CSBContFun ℬ 𝒞`: for every open `(H, op_H)` and `x ∈ f⁻¹(H¹)`,
`F.opPull op_H x` agrees with `F.opPull (ofBase 𝒞 (op_H (F x))) x`. -/
def CSBContFun.IsBaseCoherent (F : CSBContFun ℬ 𝒞) : Prop :=
  ∀ {H : CompSubset Y} (opH : 𝒞.OpenMod H)
    (x : ↥(CompSubset.preimage F.toSetoidFun F.isStronglyExtensional H).pos),
    F.opPull opH x =
      F.opPull (CSBase.OpenMod.ofBase 𝒞 (opH ⟨F x.1, ExtSubset.mem_preimage_iff.mp x.2⟩))
        ⟨x.1, ExtSubset.mem_preimage_iff.mpr (opH.mem_pos _)⟩

theorem CSBContFun.isBaseCoherent_def (F : CSBContFun ℬ 𝒞) :
    F.IsBaseCoherent ↔
      ∀ {H : CompSubset Y} (opH : 𝒞.OpenMod H)
        (x : ↥(CompSubset.preimage F.toSetoidFun F.isStronglyExtensional H).pos),
        F.opPull opH x =
          F.opPull (CSBase.OpenMod.ofBase 𝒞 (opH ⟨F x.1, ExtSubset.mem_preimage_iff.mp x.2⟩))
            ⟨x.1, ExtSubset.mem_preimage_iff.mpr (opH.mem_pos _)⟩ := by rfl

@[grind =] theorem CSBContFun.isBaseCoherent_iff {F : CSBContFun ℬ 𝒞} :
    F.IsBaseCoherent ↔
      ∀ {H : CompSubset Y} (opH : 𝒞.OpenMod H)
        (x : ↥(CompSubset.preimage F.toSetoidFun F.isStronglyExtensional H).pos),
        F.opPull opH x =
          F.opPull (CSBase.OpenMod.ofBase 𝒞 (opH ⟨F x.1, ExtSubset.mem_preimage_iff.mp x.2⟩))
            ⟨x.1, ExtSubset.mem_preimage_iff.mpr (opH.mem_pos _)⟩ := by rfl

/-- Every pointwise `csb`-continuous function has a base-coherent underlying `CSBContFun`. -/
theorem CSBPointwiseContFun.isBaseCoherent (F : CSBPointwiseContFun ℬ 𝒞) :
    F.toCSBContFun.IsBaseCoherent := by
  intro H opH x
  let fx : ↥H.pos := ⟨F x.1, ExtSubset.mem_preimage_iff.mp x.2⟩
  let C : ↥(𝒞.baseAt (F x.1)) := opH.applyBaseAt fx
  have h₁ : (F.toCSBContFun.opPull opH).applyBaseAt x = F.mod x.1 C := F.isPointwiseCont opH x
  have h₂ : F.mod x.1 C = F.toCSBContFun.candPointwiseMod x.1 C :=
    F.mod_eq_candPointwiseMod x.1 C
  have hval := congrArg Subtype.val (h₁.trans h₂)
  rw [CSBase.OpenMod.val_applyBaseAt, CSBContFun.val_candPointwiseMod] at hval
  have hcar : CSBase.baseAtToCarrier C = opH fx :=
    CSBase.OpenMod.baseAtToCarrier_applyBaseAt opH fx
  exact Subtype.ext (hval.trans (val_opPull_ofBase_congr F.toCSBContFun hcar _ _))

/-- Any `opH : 𝒞.OpenMod H` satisfies `opH y = ofBase 𝒞 (opH y) y` automatically. -/
theorem CSBase.OpenMod.apply_eq_ofBase {H : CompSubset Y} (opH : 𝒞.OpenMod H) (y : ↥H.pos) :
    opH y = CSBase.OpenMod.ofBase 𝒞 (opH y) ⟨y.1, opH.mem_pos y⟩ :=
  (CSBase.OpenMod.ofBase_apply 𝒞 (opH y) ⟨y.1, opH.mem_pos y⟩).symm

/-- Conditional form matching the source coherence statement for `CSBPointwiseContFun`. -/
theorem CSBPointwiseContFun.opPull_eq_opPull_ofBase_of_cond (F : CSBPointwiseContFun ℬ 𝒞)
    {H : CompSubset Y} (opH : 𝒞.OpenMod H)
    (_hcond : ∀ y : ↥H.pos, opH y = CSBase.OpenMod.ofBase 𝒞 (opH y) ⟨y.1, opH.mem_pos y⟩)
    (x : ↥(CompSubset.preimage F.toSetoidFun F.isStronglyExtensional H).pos) :
    F.toCSBContFun.opPull opH x =
      F.toCSBContFun.opPull
        (CSBase.OpenMod.ofBase 𝒞 (opH ⟨F x.1, ExtSubset.mem_preimage_iff.mp x.2⟩))
        ⟨x.1, ExtSubset.mem_preimage_iff.mpr (opH.mem_pos _)⟩ :=
  F.isBaseCoherent opH x

/-- A `CSBContFun ℬ 𝒞` admits a pointwise continuity modulus iff it is base-coherent. -/
theorem exists_isCSBPointwiseContMod_iff_isBaseCoherent (F : CSBContFun ℬ 𝒞) :
    (∃ ω, IsCSBPointwiseContMod F ω) ↔ F.IsBaseCoherent := by
  refine ⟨fun ⟨ω, hω⟩ ↦ ({ toCSBContFun := F, mod := ω, isPointwiseCont := hω } :
      CSBPointwiseContFun ℬ 𝒞).isBaseCoherent,
    fun hcoh ↦ ⟨F.candPointwiseMod, fun {H} opH x ↦ Subtype.ext ?_⟩⟩
  rw [CSBase.OpenMod.val_applyBaseAt, CSBContFun.val_candPointwiseMod]
  have hcar : opH ⟨F x.1, ExtSubset.mem_preimage_iff.mp x.2⟩ =
      CSBase.baseAtToCarrier (opH.applyBaseAt ⟨F x.1, ExtSubset.mem_preimage_iff.mp x.2⟩) :=
    (CSBase.OpenMod.baseAtToCarrier_applyBaseAt opH _).symm
  exact (congrArg Subtype.val (hcoh opH x)).trans (val_opPull_ofBase_congr F hcar _ _)

/-- Literal basic-subset restriction of `IsCSBPointwiseContMod`, quantifying only over
`C : ↥𝒞.carrier` and `opC : 𝒞.OpenMod C.1`. -/
def IsCSBPointwiseContOnBase (F : CSBContFun ℬ 𝒞)
    (ω : ∀ x : X, ↥(𝒞.baseAt (F x)) → ↥(ℬ.baseAt x)) : Prop :=
  ∀ (C : ↥𝒞.carrier) (opC : 𝒞.OpenMod C.1)
    (x : ↥(CompSubset.preimage F.toSetoidFun F.isStronglyExtensional C.1).pos),
    (F.opPull opC).applyBaseAt x =
      ω x.1 (opC.applyBaseAt ⟨F x.1, ExtSubset.mem_preimage_iff.mp x.2⟩)

theorem isCSBPointwiseContOnBase_def (F : CSBContFun ℬ 𝒞)
    (ω : ∀ x : X, ↥(𝒞.baseAt (F x)) → ↥(ℬ.baseAt x)) :
    IsCSBPointwiseContOnBase F ω ↔
      ∀ (C : ↥𝒞.carrier) (opC : 𝒞.OpenMod C.1)
        (x : ↥(CompSubset.preimage F.toSetoidFun F.isStronglyExtensional C.1).pos),
        (F.opPull opC).applyBaseAt x =
          ω x.1 (opC.applyBaseAt ⟨F x.1, ExtSubset.mem_preimage_iff.mp x.2⟩) := by rfl

@[grind =] theorem isCSBPointwiseContOnBase_iff {F : CSBContFun ℬ 𝒞}
    {ω : ∀ x : X, ↥(𝒞.baseAt (F x)) → ↥(ℬ.baseAt x)} :
    IsCSBPointwiseContOnBase F ω ↔
      ∀ (C : ↥𝒞.carrier) (opC : 𝒞.OpenMod C.1)
        (x : ↥(CompSubset.preimage F.toSetoidFun F.isStronglyExtensional C.1).pos),
        (F.opPull opC).applyBaseAt x =
          ω x.1 (opC.applyBaseAt ⟨F x.1, ExtSubset.mem_preimage_iff.mp x.2⟩) := by rfl

/-- `IsCSBPointwiseContMod F ω` is equivalent to the basic-set condition
`IsCSBPointwiseContOnBase F ω` together with `F.IsBaseCoherent`. -/
theorem isCSBPointwiseContMod_iff_onBase_and_isBaseCoherent (F : CSBContFun ℬ 𝒞)
    (ω : ∀ x : X, ↥(𝒞.baseAt (F x)) → ↥(ℬ.baseAt x)) :
    IsCSBPointwiseContMod F ω ↔ IsCSBPointwiseContOnBase F ω ∧ F.IsBaseCoherent := by
  refine ⟨fun h ↦ ⟨fun C opC x ↦ h opC x,
      (exists_isCSBPointwiseContMod_iff_isBaseCoherent F).mp ⟨ω, h⟩⟩,
    fun ⟨hon, hcoh⟩ {H} opH x ↦ Subtype.ext ?_⟩
  let fx : ↥H.pos := ⟨F x.1, ExtSubset.mem_preimage_iff.mp x.2⟩
  let xC : ↥(CompSubset.preimage F.toSetoidFun F.isStronglyExtensional (opH fx).1).pos :=
    ⟨x.1, ExtSubset.mem_preimage_iff.mpr (opH.mem_pos fx)⟩
  have h1 := congrArg Subtype.val (hcoh opH x)
  have h2 := congrArg Subtype.val (hon (opH fx) (CSBase.OpenMod.ofBase 𝒞 (opH fx)) xC)
  have harg : (CSBase.OpenMod.ofBase 𝒞 (opH fx)).applyBaseAt ⟨F x.1, opH.mem_pos fx⟩ =
      opH.applyBaseAt fx := Subtype.ext (by
    rw [CSBase.OpenMod.val_applyBaseAt, CSBase.OpenMod.ofBase_apply,
      CSBase.OpenMod.val_applyBaseAt])
  rw [harg] at h2
  rw [CSBase.OpenMod.val_applyBaseAt] at h2 ⊢
  exact h1.trans h2

/-- Characterization for top base-modulus preservation: `F.mod x (β_Y(F x)) = β_X(x)` for all
`x` iff `F.opPull (topSubset 𝒞)` agrees with `topSubset ℬ` after casting along
`f⁻¹(1_Y) = 1_X`. -/
theorem CSBPointwiseContFun.mod_βX_eq_iff_opPull_topSubset (F : CSBPointwiseContFun ℬ 𝒞) :
    (∀ x : X, (F.mod x ⟨(𝒞.βX (F x)).1, 𝒞.βX_mem_baseAt (F x)⟩).1 = (ℬ.βX x).1) ↔
      (F.toCSBContFun.opPull (CSBase.OpenMod.topSubset 𝒞)).cast
          (CompSubset.preimage_topSubset F.toSetoidFun F.isStronglyExtensional) =
        CSBase.OpenMod.topSubset ℬ := by
  have hcast : ∀ x : ↥(CompSubset.topSubset X).pos,
      (((F.toCSBContFun.opPull (CSBase.OpenMod.topSubset 𝒞)).cast
          (CompSubset.preimage_topSubset F.toSetoidFun F.isStronglyExtensional)) x).1 =
        (F.mod x.1 ⟨(𝒞.βX (F x.1)).1, 𝒞.βX_mem_baseAt (F x.1)⟩).1 := by
    intro x
    rw [CSBase.OpenMod.cast_apply]
    have hxpre : x.1 ∈ (CompSubset.preimage F.toSetoidFun F.isStronglyExtensional
        (CompSubset.topSubset Y)).pos :=
      ExtSubset.mem_preimage_iff.mpr
        (@CompSubset.pos_topSubset Y _ _ ▸ ExtSubset.mem_univ (F x.1))
    have hp := congrArg Subtype.val
      (F.isPointwiseCont (CSBase.OpenMod.topSubset 𝒞) ⟨x.1, hxpre⟩)
    rw [CSBase.OpenMod.val_applyBaseAt] at hp
    have harg : (CSBase.OpenMod.topSubset 𝒞).applyBaseAt
        ⟨F x.1, ExtSubset.mem_preimage_iff.mp hxpre⟩ =
        ⟨(𝒞.βX (F x.1)).1, 𝒞.βX_mem_baseAt (F x.1)⟩ := Subtype.ext (by
      rw [CSBase.OpenMod.val_applyBaseAt, CSBase.OpenMod.topSubset_def])
    rw [harg] at hp
    exact hp
  constructor
  · intro h
    apply CSBase.OpenMod.ext
    intro x
    rw [hcast x, h x.1, CSBase.OpenMod.topSubset_def]
  · intro heq x
    let xp : ↥(CompSubset.topSubset X).pos :=
      ⟨x, @CompSubset.pos_topSubset X _ _ ▸ ExtSubset.mem_univ x⟩
    have hx := congrArg (fun op : ℬ.OpenMod (CompSubset.topSubset X) ↦ (op xp).1) heq
    rw [hcast xp, CSBase.OpenMod.topSubset_def] at hx
    exact hx

/-- Unconditional empty-locus base-modulus identity: for every `u ∈ ∅_X`, `F.mod u.1` maps
`β_{∅_Y}(f u)` to `β_{∅_X}(u)`. -/
theorem CSBPointwiseContFun.mod_βEmpty_eq (F : CSBPointwiseContFun ℬ 𝒞)
    (u : ↥(ExtSubset.extEmpty X)) :
    let fu : ↥(ExtSubset.extEmpty Y) := False.elim (ExtSubset.notMem_extEmpty u.1 u.2)
    (F.mod u.1 ⟨(𝒞.βEmpty fu).1, CSBase.mem_baseAt_iff.mpr
      ⟨𝒞.βEmpty_mem fu, False.elim (ExtSubset.notMem_extEmpty u.1 u.2)⟩⟩).1 =
      (ℬ.βEmpty u).1 :=
  False.elim (ExtSubset.notMem_extEmpty u.1 u.2)

/-- Unconditional pullback equality on the bottom complemented subset `botSubset`. -/
theorem CSBContFun.opPull_botSubset_eq (F : CSBContFun ℬ 𝒞) :
    (F.opPull (CSBase.OpenMod.botSubset 𝒞)).cast
        (CompSubset.preimage_botSubset F.toSetoidFun F.isStronglyExtensional) =
      CSBase.OpenMod.botSubset ℬ :=
  CSBase.OpenMod.ext fun u ↦ False.elim (ExtSubset.notMem_extEmpty u.1 u.2)

/-- Characterization for intersection modulus compatibility: `(F.opPull opK ∩ F.opPull opL)(x)`
agrees with `F.mod x ((opK ∩ opL)(F x))` for all `x ∈ f⁻¹(K¹) ∩ f⁻¹(L¹)` iff
`F.opPull (opK ∩ opL)` equals `(F.opPull opK) ∩ (F.opPull opL)` after casting along
`f⁻¹(K ∩ L) = f⁻¹(K) ∩ f⁻¹(L)`. -/
theorem CSBPointwiseContFun.mod_inter_eq_iff_opPull_inter (F : CSBPointwiseContFun ℬ 𝒞)
    {K L : CompSubset Y} (opK : 𝒞.OpenMod K) (opL : 𝒞.OpenMod L) :
    (∀ x : ↥((CompSubset.preimage F.toSetoidFun F.isStronglyExtensional K).pos.inter
        (CompSubset.preimage F.toSetoidFun F.isStronglyExtensional L).pos),
      (((F.toCSBContFun.opPull opK).inter (F.toCSBContFun.opPull opL)) x).1 =
        (F.mod x.1 ((opK.inter opL).applyBaseAt
          ⟨F x.1, ExtSubset.mem_preimage_iff.mp x.2.1,
            ExtSubset.mem_preimage_iff.mp x.2.2⟩)).1) ↔
      (F.toCSBContFun.opPull (opK.inter opL)).cast
          (CompSubset.preimage_inter F.toSetoidFun F.isStronglyExtensional K L) =
        (F.toCSBContFun.opPull opK).inter (F.toCSBContFun.opPull opL) := by
  have hcast : ∀ x : ↥((CompSubset.preimage F.toSetoidFun F.isStronglyExtensional K).inter
      (CompSubset.preimage F.toSetoidFun F.isStronglyExtensional L)).pos,
      (((F.toCSBContFun.opPull (opK.inter opL)).cast
          (CompSubset.preimage_inter F.toSetoidFun F.isStronglyExtensional K L)) x).1 =
        (F.mod x.1 ((opK.inter opL).applyBaseAt
          ⟨F x.1, ExtSubset.mem_preimage_iff.mp x.2.1,
            ExtSubset.mem_preimage_iff.mp x.2.2⟩)).1 := by
    intro x
    rw [CSBase.OpenMod.cast_apply]
    have hx' : x.1 ∈ (CompSubset.preimage F.toSetoidFun F.isStronglyExtensional
        (K.inter L)).pos :=
      ExtSubset.mem_preimage_iff.mpr
        ⟨ExtSubset.mem_preimage_iff.mp x.2.1, ExtSubset.mem_preimage_iff.mp x.2.2⟩
    have hpirrel : ∀ p, ((F.toCSBContFun.opPull (opK.inter opL)) ⟨x.1, p⟩).1 =
        ((F.toCSBContFun.opPull (opK.inter opL)) ⟨x.1, hx'⟩).1 := fun p ↦
      congrArg (fun q ↦ ((F.toCSBContFun.opPull (opK.inter opL)) ⟨x.1, q⟩).1)
        (Subsingleton.elim p hx')
    have hp := congrArg Subtype.val
      (F.isPointwiseCont (opK.inter opL) ⟨x.1, hx'⟩)
    rw [CSBase.OpenMod.val_applyBaseAt] at hp
    exact (hpirrel _).trans hp
  constructor
  · intro h
    apply CSBase.OpenMod.ext
    intro x
    rw [hcast x]
    exact (h x).symm
  · intro heq x
    have hx := congrArg (fun op : ℬ.OpenMod
        ((CompSubset.preimage F.toSetoidFun F.isStronglyExtensional K).inter
          (CompSubset.preimage F.toSetoidFun F.isStronglyExtensional L)) ↦
        (op x).1) heq
    rw [hcast x] at hx
    exact hx.symm

end PropositionCSBPCont1

/-! ### Metric-to-`csb` continuity bridge on `ℝ` and strict subcategory separation -/

section RealMetricBridge

private lemma mem_metricBallSet_of_mem_carrier (C : ↥((CSBase.ofMetric ℝ).carrier)) :
    C.1 ∈ CompSubset.metricBallSet ℝ :=
  Eq.mp (congrArg (C.1 ∈ ·) (CSBase.carrier_ofMetric ℝ)) C.2

private noncomputable def realBallCenter (C : ↥((CSBase.ofMetric ℝ).carrier)) : ℝ :=
  Classical.choose (CompSubset.mem_metricBallSet_iff.mp (mem_metricBallSet_of_mem_carrier C))

private noncomputable def realBallRadius (C : ↥((CSBase.ofMetric ℝ).carrier)) : ℝ :=
  Classical.choose (Classical.choose_spec
    (CompSubset.mem_metricBallSet_iff.mp (mem_metricBallSet_of_mem_carrier C)))

private lemma realBallRadius_pos (C : ↥((CSBase.ofMetric ℝ).carrier)) :
    0 < realBallRadius C :=
  (Classical.choose_spec (Classical.choose_spec
    (CompSubset.mem_metricBallSet_iff.mp (mem_metricBallSet_of_mem_carrier C)))).1

private lemma realBall_eq (C : ↥((CSBase.ofMetric ℝ).carrier)) :
    C.1 = CompSubset.metricBall (realBallCenter C) (realBallRadius C) :=
  (Classical.choose_spec (Classical.choose_spec
    (CompSubset.mem_metricBallSet_iff.mp (mem_metricBallSet_of_mem_carrier C)))).2

private lemma realBallCenter_radius_eq_of_eq {C : ↥((CSBase.ofMetric ℝ).carrier)} {c r : ℝ}
    (hr : 0 < r) (hC : C.1 = CompSubset.metricBall c r) :
    realBallCenter C = c ∧ realBallRadius C = r :=
  (real_metricBall_eq_iff (realBallRadius_pos C) hr).mp ((realBall_eq C).symm.trans hC)

private lemma realBall_targetRadius_pos {y : ℝ} (C : ↥((CSBase.ofMetric ℝ).baseAt y)) :
    0 < realBallRadius (CSBase.baseAtToCarrier C) -
      dist (realBallCenter (CSBase.baseAtToCarrier C)) y := by
  have hy : y ∈ (CompSubset.metricBall (realBallCenter (CSBase.baseAtToCarrier C))
      (realBallRadius (CSBase.baseAtToCarrier C))).pos := by
    rw [← realBall_eq (CSBase.baseAtToCarrier C)]
    exact CSBase.mem_pos_of_baseAt C
  exact sub_pos.mpr (ExtSubset.mem_metricOpenBall_iff.mp hy)

/-- Lift a pointwise continuous function `f : PointwiseContFun ℝ ℝ` to a
`CSBPointwiseContFun (CSBase.ofMetric ℝ) (CSBase.ofMetric ℝ)` using unique centers and radii of
complemented balls on `ℝ`. -/
noncomputable def PointwiseContFun.toCSBPointwiseContFunReal (f : PointwiseContFun ℝ ℝ) :
    CSBPointwiseContFun (CSBase.ofMetric ℝ) (CSBase.ofMetric ℝ) :=
  CSBPointwiseContFun.ofMod f.toSetoidFun f.isStronglyExtensional
    (fun x C ↦
      let c := realBallCenter (CSBase.baseAtToCarrier C)
      let r := realBallRadius (CSBase.baseAtToCarrier C)
      let ε : PosReal := ⟨r - dist c (f x), realBall_targetRadius_pos C⟩
      let δ := f.mod x ε
      ⟨CompSubset.metricBall x δ.1, CSBase.mem_baseAt_iff.mpr
        ⟨by rw [CSBase.carrier_ofMetric ℝ]
            exact CompSubset.metricBall_mem_metricBallSet x δ.2,
          by rw [CompSubset.pos_metricBall, ExtSubset.mem_metricOpenBall_iff, dist_self]
             exact δ.2⟩⟩)
    (fun {x x'} hxx' C ↦ by
      have heq : x = x' := hxx'
      subst heq
      rfl)
    (fun x C ↦ by
      let C' := CSBase.baseAtToCarrier C
      let c := realBallCenter C'
      let r := realBallRadius C'
      let ε : PosReal := ⟨r - dist c (f x), realBall_targetRadius_pos C⟩
      have hfx : f x ∈ (CompSubset.metricBall c r).pos := by
        rw [← realBall_eq C']
        exact CSBase.mem_pos_of_baseAt C
      have h1 : CompSubset.metricBall x (f.mod x ε).1 ≤
          CompSubset.preimage f.toSetoidFun f.isStronglyExtensional
            (CompSubset.metricBall (f x) ε.1) :=
        f.isCont.ball_le_preimage x ε
      have h2 : CompSubset.metricBall (f x) ε.1 ≤ C.1 := by
        change CompSubset.metricBall (f x) (r - dist c (f x)) ≤ C'.1
        rw [realBall_eq C']
        exact (CompSubset.OpenMod.metricBall c r).ball_le ⟨f x, hfx⟩
      exact h1.trans (CompSubset.preimage_mono f.isStronglyExtensional h2))

@[grind =] theorem PointwiseContFun.toCSBPointwiseContFunReal_apply
    (f : PointwiseContFun ℝ ℝ) (x : ℝ) : f.toCSBPointwiseContFunReal x = f x := by rfl

@[simp, grind =] theorem PointwiseContFun.toSetoidFun_toCSBPointwiseContFunReal
    (f : PointwiseContFun ℝ ℝ) : f.toCSBPointwiseContFunReal.toSetoidFun = f.toSetoidFun := by rfl

/-- Explicit ball formula for `f.toCSBPointwiseContFunReal.mod` on a metric ball `B(c, r)`. -/
theorem PointwiseContFun.val_mod_toCSBPointwiseContFunReal_metricBall
    (f : PointwiseContFun ℝ ℝ) (x : ℝ)
    (C : ↥((CSBase.ofMetric ℝ).baseAt (f.toCSBPointwiseContFunReal x)))
    {c r : ℝ} (hr : 0 < r) (hC : C.1 = CompSubset.metricBall c r)
    (hdist : dist c (f x) < r) :
    (f.toCSBPointwiseContFunReal.mod x C).1 =
      CompSubset.metricBall x (f.mod x ⟨r - dist c (f x), sub_pos.mpr hdist⟩).1 := by
  let C' : ↥((CSBase.ofMetric ℝ).baseAt (f x)) := ⟨C.1, C.2⟩
  rcases realBallCenter_radius_eq_of_eq (C := CSBase.baseAtToCarrier C') hr hC with ⟨hc, hr'⟩
  change CompSubset.metricBall x (f.mod x
    ⟨realBallRadius (CSBase.baseAtToCarrier C') -
        dist (realBallCenter (CSBase.baseAtToCarrier C')) (f x),
      realBall_targetRadius_pos C'⟩).1 = _
  congr 1
  exact congrArg (fun ε : PosReal ↦ (f.mod x ε).1)
    (Subtype.ext (show realBallRadius (CSBase.baseAtToCarrier C') -
        dist (realBallCenter (CSBase.baseAtToCarrier C')) (f x) = r - dist c (f x) by
      rw [hc, hr']))

/-- Centered specialization of `val_mod_toCSBPointwiseContFunReal_metricBall` for `B(f x, r)`. -/
theorem PointwiseContFun.val_mod_toCSBPointwiseContFunReal_metricBall_self
    (f : PointwiseContFun ℝ ℝ) (x : ℝ)
    (C : ↥((CSBase.ofMetric ℝ).baseAt (f.toCSBPointwiseContFunReal x)))
    {r : ℝ} (hr : 0 < r) (hC : C.1 = CompSubset.metricBall (f x) r) :
    (f.toCSBPointwiseContFunReal.mod x C).1 =
      CompSubset.metricBall x (f.mod x ⟨r, hr⟩).1 := by
  have hdist : dist (f x) (f x) < r := by simpa [dist_self] using hr
  rw [f.val_mod_toCSBPointwiseContFunReal_metricBall x C hr hC hdist]
  congr 2
  exact Subtype.ext (by simp [dist_self])

private noncomputable def realConstZeroPointwiseCont : PointwiseContFun ℝ ℝ where
  toFun _ := 0
  mod _ ε := ε
  isCont _ ε _ _ := by simpa [dist_self] using ε.2

/-- Strictness of `(csbTop, csbUnifCont) < (csbTop, csbPointCont)`: the constant map `0` on
`(ℝ, CSBase.ofMetric ℝ)` lifts to `CSBPointwiseContFun`, yet admits NO `CSBUniformContFun` lift
because `f⁻¹(B(0, 1)) = 1_ℝ` is not a metric ball. -/
theorem no_csbUniformContFun_const_zero_real :
    ∃ F : CSBPointwiseContFun (CSBase.ofMetric ℝ) (CSBase.ofMetric ℝ),
      (∀ x : ℝ, F x = 0) ∧
      ¬ ∃ U : CSBUniformContFun (CSBase.ofMetric ℝ) (CSBase.ofMetric ℝ), ∀ x : ℝ, U x = 0 := by
  refine ⟨realConstZeroPointwiseCont.toCSBPointwiseContFunReal, fun _ ↦ rfl, fun ⟨U, hU⟩ ↦ ?_⟩
  let B₀ : CompSubset ℝ := CompSubset.metricBall 0 1
  have hB₀ : B₀ ∈ (CSBase.ofMetric ℝ).baseRange U.toSetoidFun := by
    refine CSBase.mem_baseRange_iff.mpr ⟨?_, 0, ?_⟩
    · rw [CSBase.carrier_ofMetric ℝ]
      exact CompSubset.metricBall_mem_metricBallSet 0 zero_lt_one
    · change U 0 ∈ (CompSubset.metricBall (0 : ℝ) 1).pos
      rw [hU 0, CompSubset.pos_metricBall, ExtSubset.mem_metricOpenBall_iff, dist_self]
      exact zero_lt_one
  have hmem : (U.mod ⟨B₀, hB₀⟩).1 ∈ CompSubset.metricBallSet ℝ :=
    mem_metricBallSet_of_mem_carrier (U.mod ⟨B₀, hB₀⟩)
  rcases CompSubset.mem_metricBallSet_iff.mp hmem with ⟨c, r, hr, hball⟩
  have hpos := U.pos_mod_eq_preimage ⟨B₀, hB₀⟩
  have hpt : c + r ∈ (U.mod ⟨B₀, hB₀⟩).1.pos := by
    rw [hpos, ExtSubset.mem_preimage_iff]
    change U (c + r) ∈ (CompSubset.metricBall (0 : ℝ) 1).pos
    rw [hU (c + r), CompSubset.pos_metricBall, ExtSubset.mem_metricOpenBall_iff, dist_self]
    exact zero_lt_one
  rw [hball, CompSubset.pos_metricBall, ExtSubset.mem_metricOpenBall_iff, Real.dist_eq] at hpt
  have habs : |c - (c + r)| = r := by
    have hsub : c - (c + r) = -r := by ring
    rw [hsub, abs_neg, abs_of_pos hr]
  linarith

/-- Categorical strictness of `(csbTop, csbUnifCont) < (csbTop, csbPointCont)`: the forgetful
functor `CSBUnifContCat.toPointContFunctor` is not full. -/
theorem not_full_toPointContFunctor_real :
    let X : CSBUnifContCat := ⟨⟨ℝ, CSBase.ofMetric ℝ⟩⟩
    ∃ φ : CSBUnifContCat.toPointContFunctor.obj X ⟶ CSBUnifContCat.toPointContFunctor.obj X,
      ¬ ∃ ψ : X ⟶ X, CSBUnifContCat.toPointContFunctor.map ψ = φ := by
  intro X
  rcases no_csbUniformContFun_const_zero_real with ⟨F, hF, hno⟩
  refine ⟨CSBPointContCat.homMk F, fun ⟨ψ, hψ⟩ ↦ ?_⟩
  refine Quotient.inductionOn ψ (fun U hU ↦ hno ⟨U, fun x ↦ ?_⟩) hψ
  change CSBUnifContCat.toPointContFunctor.map (CSBUnifContCat.homMk U) =
    CSBPointContCat.homMk F at hU
  rw [CSBUnifContCat.toPointContFunctor_map_homMk] at hU
  have heq := ((CSBPointContCat.homMk_eq_iff U.toPointwiseContFun F).mp hU) x
  exact heq.trans (hF x)

end RealMetricBridge

/-! ### Source-errata counterexamples on `(ℝ, CSBase.ofMetric ℝ)` -/

section ErrataCounterexamples

private noncomputable def realAbsUniformCont : UniformContFun ℝ ℝ where
  toFun x := |x|
  mod ε := ε
  isUnifCont ε x x' hlt := by
    change dist |x| |x'| < ε.1
    change dist x x' < ε.1 at hlt
    rw [Real.dist_eq] at hlt ⊢
    exact lt_of_le_of_lt (abs_abs_sub_abs_le_abs_sub x x') hlt

private noncomputable def shrinkNonBallIdPullbackReal {H : CompSubset ℝ}
    (opH : (CSBase.ofMetric ℝ).OpenMod H) :
    (CSBase.ofMetric ℝ).OpenMod
      (CompSubset.preimage (SetoidFun.id ℝ) (SetoidFun.isStronglyExtensional_id ℝ) H) := by
  classical
  refine
    { toFun := fun x ↦
        if H ∈ CompSubset.metricBallSet ℝ then
          opH ⟨x.1, ExtSubset.mem_preimage_iff.mp x.2⟩
        else
          let B : ↥((CSBase.ofMetric ℝ).baseAt x.1) :=
            opH.applyBaseAt ⟨x.1, ExtSubset.mem_preimage_iff.mp x.2⟩
          let r' := (realBallRadius (CSBase.baseAtToCarrier B) -
            dist (realBallCenter (CSBase.baseAtToCarrier B)) x.1) / 2
          ⟨CompSubset.metricBall x.1 r', by
            rw [CSBase.carrier_ofMetric ℝ]
            exact CompSubset.metricBall_mem_metricBallSet x.1
              (half_pos (realBall_targetRadius_pos B))⟩
      map_equiv' := fun {x x'} hxx' ↦ by
        have heq : x = x' := Subtype.ext hxx'
        subst heq
        rfl
      mem_pos' := fun x ↦ by
        split_ifs
        · exact opH.mem_pos ⟨x.1, ExtSubset.mem_preimage_iff.mp x.2⟩
        · let B : ↥((CSBase.ofMetric ℝ).baseAt x.1) :=
            opH.applyBaseAt ⟨x.1, ExtSubset.mem_preimage_iff.mp x.2⟩
          rw [CompSubset.pos_metricBall, ExtSubset.mem_metricOpenBall_iff, dist_self]
          exact half_pos (realBall_targetRadius_pos B)
      base_le' := fun x ↦ by
        have hpre : CompSubset.preimage (SetoidFun.id ℝ)
            (SetoidFun.isStronglyExtensional_id ℝ) H = H := CompSubset.preimage_id H
        refine le_of_le_of_eq ?_ hpre.symm
        split_ifs
        · exact opH.base_le ⟨x.1, ExtSubset.mem_preimage_iff.mp x.2⟩
        · let B : ↥((CSBase.ofMetric ℝ).baseAt x.1) :=
            opH.applyBaseAt ⟨x.1, ExtSubset.mem_preimage_iff.mp x.2⟩
          let c := realBallCenter (CSBase.baseAtToCarrier B)
          let r := realBallRadius (CSBase.baseAtToCarrier B)
          have hfx : x.1 ∈ (CompSubset.metricBall c r).pos := by
            rw [← realBall_eq (CSBase.baseAtToCarrier B)]
            exact CSBase.mem_pos_of_baseAt B
          have hm : CompSubset.metricBall x.1 ((r - dist c x.1) / 2) ≤
              CompSubset.metricBall x.1 (r - dist c x.1) :=
            CompSubset.metricBall_mono x.1 (half_le_self (realBall_targetRadius_pos B).le)
          have hball : CompSubset.metricBall x.1 (r - dist c x.1) ≤ B.1 := by
            change CompSubset.metricBall x.1 (r - dist c x.1) ≤ (CSBase.baseAtToCarrier B).1
            rw [realBall_eq (CSBase.baseAtToCarrier B)]
            exact (CompSubset.OpenMod.metricBall c r).ball_le ⟨x.1, hfx⟩
          exact hm.trans (hball.trans (opH.base_le ⟨x.1, ExtSubset.mem_preimage_iff.mp x.2⟩)) }

private noncomputable def shrinkNonBallIdCSBReal :
    CSBContFun (CSBase.ofMetric ℝ) (CSBase.ofMetric ℝ) where
  toSetoidFun := SetoidFun.id ℝ
  isStronglyExtensional := SetoidFun.isStronglyExtensional_id ℝ
  opPull := shrinkNonBallIdPullbackReal

private lemma val_shrinkNonBallIdCSBReal_opPull_of_mem {H : CompSubset ℝ}
    (hH : H ∈ CompSubset.metricBallSet ℝ)
    (opH : (CSBase.ofMetric ℝ).OpenMod H)
    (x : ↥(CompSubset.preimage shrinkNonBallIdCSBReal.toSetoidFun
      shrinkNonBallIdCSBReal.isStronglyExtensional H).pos) :
    (shrinkNonBallIdCSBReal.opPull opH x).1 =
      (opH ⟨x.1, ExtSubset.mem_preimage_iff.mp x.2⟩).1 := by
  classical
  have heq : (shrinkNonBallIdCSBReal.opPull opH x).1 =
      ((if H ∈ CompSubset.metricBallSet ℝ then
          opH ⟨x.1, ExtSubset.mem_preimage_iff.mp x.2⟩
        else
          let B : ↥((CSBase.ofMetric ℝ).baseAt x.1) :=
            opH.applyBaseAt ⟨x.1, ExtSubset.mem_preimage_iff.mp x.2⟩
          let r' := (realBallRadius (CSBase.baseAtToCarrier B) -
            dist (realBallCenter (CSBase.baseAtToCarrier B)) x.1) / 2
          ⟨CompSubset.metricBall x.1 r', by
            rw [CSBase.carrier_ofMetric ℝ]
            exact CompSubset.metricBall_mem_metricBallSet x.1
              (half_pos (realBall_targetRadius_pos B))⟩ :
        ↥(CSBase.ofMetric ℝ).carrier)).1 := rfl
  rw [heq, apply_ite Subtype.val, ite_eq_left_iff.mpr fun hn ↦ (hn hH).elim]

private lemma val_shrinkNonBallIdCSBReal_opPull_of_notMem {H : CompSubset ℝ}
    (hH : H ∉ CompSubset.metricBallSet ℝ)
    (opH : (CSBase.ofMetric ℝ).OpenMod H)
    (x : ↥(CompSubset.preimage shrinkNonBallIdCSBReal.toSetoidFun
      shrinkNonBallIdCSBReal.isStronglyExtensional H).pos) :
    let B : ↥((CSBase.ofMetric ℝ).baseAt x.1) :=
      opH.applyBaseAt ⟨x.1, ExtSubset.mem_preimage_iff.mp x.2⟩
    (shrinkNonBallIdCSBReal.opPull opH x).1 =
      CompSubset.metricBall x.1
        ((realBallRadius (CSBase.baseAtToCarrier B) -
          dist (realBallCenter (CSBase.baseAtToCarrier B)) x.1) / 2) := by
  classical
  have heq : (shrinkNonBallIdCSBReal.opPull opH x).1 =
      ((if H ∈ CompSubset.metricBallSet ℝ then
          opH ⟨x.1, ExtSubset.mem_preimage_iff.mp x.2⟩
        else
          let B : ↥((CSBase.ofMetric ℝ).baseAt x.1) :=
            opH.applyBaseAt ⟨x.1, ExtSubset.mem_preimage_iff.mp x.2⟩
          let r' := (realBallRadius (CSBase.baseAtToCarrier B) -
            dist (realBallCenter (CSBase.baseAtToCarrier B)) x.1) / 2
          ⟨CompSubset.metricBall x.1 r', by
            rw [CSBase.carrier_ofMetric ℝ]
            exact CompSubset.metricBall_mem_metricBallSet x.1
              (half_pos (realBall_targetRadius_pos B))⟩ :
        ↥(CSBase.ofMetric ℝ).carrier)).1 := rfl
  rw [heq, apply_ite Subtype.val, ite_eq_right_iff.mpr fun h ↦ (hH h).elim]

private noncomputable def ball03SpecialModReal :
    (CSBase.ofMetric ℝ).OpenMod (CompSubset.metricBall (0 : ℝ) 3) where
  toFun y := by
    classical
    exact if y.1 = 2 then
      ⟨CompSubset.metricBall (2 : ℝ) 1, by
        rw [CSBase.carrier_ofMetric ℝ]
        exact CompSubset.metricBall_mem_metricBallSet 2 zero_lt_one⟩
    else
      ⟨CompSubset.metricBall y.1 (3 - dist (0 : ℝ) y.1), by
        rw [CSBase.carrier_ofMetric ℝ]
        exact CompSubset.metricBall_mem_metricBallSet y.1
          (sub_pos.mpr (ExtSubset.mem_metricOpenBall_iff.mp y.2))⟩
  map_equiv' {y y'} hy := by
    have heq : y = y' := Subtype.ext hy
    subst heq
    rfl
  mem_pos' y := by
    classical
    split_ifs with hy
    · rw [CompSubset.pos_metricBall, ExtSubset.mem_metricOpenBall_iff, hy, dist_self]
      exact zero_lt_one
    · rw [CompSubset.pos_metricBall, ExtSubset.mem_metricOpenBall_iff, dist_self]
      exact sub_pos.mpr (ExtSubset.mem_metricOpenBall_iff.mp y.2)
  base_le' y := by
    classical
    split_ifs
    · refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
      · rw [CompSubset.pos_metricBall, ExtSubset.mem_metricOpenBall_iff, Real.dist_eq] at hz ⊢
        rcases abs_lt.mp hz with ⟨h1, h2⟩
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
      · rw [CompSubset.neg_metricBall, ExtSubset.mem_metricBallCompl_iff, Real.dist_eq] at hz ⊢
        rcases le_abs.mp hz with h | h
        · exact le_abs.mpr (Or.inl (by linarith))
        · exact le_abs.mpr (Or.inr (by linarith))
    · exact (CompSubset.OpenMod.metricBall (0 : ℝ) 3).ball_le y

/-- Counterexample on `(ℝ, CSBase.ofMetric ℝ)` to literal closure under composition when
pointwise continuity only requires the basic-set clause `IsCSBPointwiseContOnBase`:
`f = id` (shrinking outside `metricBallSet ℝ`) and `g(y) = |y|` both satisfy
`IsCSBPointwiseContOnBase`, yet their composite fails `IsCSBPointwiseContOnBase` at
`CompSubset.metricBall 2 1` for the composite modulus and in fact for every `ω`. -/
theorem not_comp_isCSBPointwiseContOnBase_real :
    ∃ (F G : CSBContFun (CSBase.ofMetric ℝ) (CSBase.ofMetric ℝ))
      (ωF : ∀ x : ℝ, ↥((CSBase.ofMetric ℝ).baseAt (F x)) → ↥((CSBase.ofMetric ℝ).baseAt x))
      (ωG : ∀ y : ℝ, ↥((CSBase.ofMetric ℝ).baseAt (G y)) → ↥((CSBase.ofMetric ℝ).baseAt y)),
      (∀ x : ℝ, F x = x) ∧ (∀ y : ℝ, G y = |y|) ∧
      IsCSBPointwiseContOnBase F ωF ∧ IsCSBPointwiseContOnBase G ωG ∧
      ¬ IsCSBPointwiseContOnBase (G.comp F) (fun x D ↦ ωF x (ωG (F x) D)) ∧
      ¬ ∃ ω, IsCSBPointwiseContOnBase (G.comp F) ω := by
  let F := shrinkNonBallIdCSBReal
  let Gp := realAbsUniformCont.toPointwiseContFun.toCSBPointwiseContFunReal
  let G := Gp.toCSBContFun
  let ωF : ∀ x : ℝ, ↥((CSBase.ofMetric ℝ).baseAt (F x)) →
      ↥((CSBase.ofMetric ℝ).baseAt x) := fun _ B ↦ B
  let ωG := Gp.mod
  have hF_on : IsCSBPointwiseContOnBase F ωF := by
    intro C opC x
    apply Subtype.ext
    rw [CSBase.OpenMod.val_applyBaseAt]
    exact (val_shrinkNonBallIdCSBReal_opPull_of_mem
      (mem_metricBallSet_of_mem_carrier C) opC x).trans
      (CSBase.OpenMod.val_applyBaseAt opC _).symm
  have hG_on : IsCSBPointwiseContOnBase G ωG := fun C opC y ↦ Gp.isPointwiseCont opC y
  let C₁ : ↥(CSBase.ofMetric ℝ).carrier :=
    ⟨CompSubset.metricBall (2 : ℝ) 1, by
      rw [CSBase.carrier_ofMetric ℝ]
      exact CompSubset.metricBall_mem_metricBallSet 2 zero_lt_one⟩
  let opC₁ : (CSBase.ofMetric ℝ).OpenMod C₁.1 := CSBase.OpenMod.ofBase (CSBase.ofMetric ℝ) C₁
  have hx₂ : (2 : ℝ) ∈ (CompSubset.preimage (G.comp F).toSetoidFun
      (G.comp F).isStronglyExtensional C₁.1).pos := by
    rw [CompSubset.pos_preimage, ExtSubset.mem_preimage_iff]
    change dist (2 : ℝ) |(2 : ℝ)| < 1
    rw [abs_of_pos two_pos, dist_self]
    exact zero_lt_one
  have harg₁ : (opC₁.applyBaseAt ⟨G (F 2), ExtSubset.mem_preimage_iff.mp hx₂⟩).1 =
      CompSubset.metricBall (2 : ℝ) 1 := by
    rw [CSBase.OpenMod.val_applyBaseAt, CSBase.OpenMod.ofBase_apply]
  have hG_2 : (G.opPull opC₁ ⟨2, ExtSubset.mem_preimage_iff.mpr (ExtSubset.mem_preimage_iff.mp
      hx₂)⟩).1 = CompSubset.metricBall (2 : ℝ) 1 := by
    have hp := congrArg Subtype.val (Gp.isPointwiseCont opC₁
      ⟨2, ExtSubset.mem_preimage_iff.mpr (ExtSubset.mem_preimage_iff.mp hx₂)⟩)
    rw [CSBase.OpenMod.val_applyBaseAt] at hp
    have hmod := PointwiseContFun.val_mod_toCSBPointwiseContFunReal_metricBall
      realAbsUniformCont.toPointwiseContFun
      2 (opC₁.applyBaseAt ⟨G (F 2), ExtSubset.mem_preimage_iff.mp hx₂⟩) zero_lt_one harg₁
      (by
        change dist (2 : ℝ) |(2 : ℝ)| < 1
        rw [abs_of_pos two_pos, dist_self]
        exact zero_lt_one)
    have hr : (realAbsUniformCont.toPointwiseContFun.mod 2
        ⟨1 - dist (2 : ℝ) (realAbsUniformCont.toPointwiseContFun 2),
          sub_pos.mpr (by change dist (2 : ℝ) |(2 : ℝ)| < 1
                          rw [abs_of_pos two_pos, dist_self]; exact zero_lt_one)⟩).1 = 1 := by
      change (1 : ℝ) - dist (2 : ℝ) |(2 : ℝ)| = 1
      rw [abs_of_pos two_pos, dist_self, sub_zero]
    rw [hr] at hmod
    exact hp.trans hmod
  have hpre_not : CompSubset.preimage G.toSetoidFun G.isStronglyExtensional C₁.1 ∉
      CompSubset.metricBallSet ℝ := by
    rcases exists_preimage_metricBall_notMem_metricBallSet_real with ⟨hfabs, hnot⟩
    have heq : CompSubset.preimage G.toSetoidFun G.isStronglyExtensional C₁.1 =
        CompSubset.preimage (metricSetoidFun (fun x : ℝ ↦ |x|)) hfabs.isStronglyExtensional
          (CompSubset.metricBall (2 : ℝ) 1) := by
      ext x <;> rfl
    rwa [heq]
  have hlhs₁ : (((G.comp F).opPull opC₁) ⟨2, hx₂⟩).1 = CompSubset.metricBall (2 : ℝ) (1 / 2) := by
    refine (congrArg Subtype.val (CSBContFun.opPull_comp_apply G F opC₁ ⟨2, hx₂⟩)).trans ?_
    let x' : ↥(CompSubset.preimage G.toSetoidFun G.isStronglyExtensional C₁.1).pos :=
      ⟨2, ExtSubset.mem_preimage_iff.mpr (ExtSubset.mem_preimage_iff.mp hx₂)⟩
    have hop := val_shrinkNonBallIdCSBReal_opPull_of_notMem hpre_not (G.opPull opC₁)
      ⟨2, ExtSubset.mem_preimage_iff.mpr x'.2⟩
    refine (congrArg (fun p ↦ (shrinkNonBallIdCSBReal.opPull (G.opPull opC₁) ⟨2, p⟩).1)
      (Subsingleton.elim _ (ExtSubset.mem_preimage_iff.mpr x'.2))).trans (hop.trans ?_)
    let B := (G.opPull opC₁).applyBaseAt x'
    have hB : (CSBase.baseAtToCarrier B).1 = CompSubset.metricBall (2 : ℝ) 1 := hG_2
    rcases realBallCenter_radius_eq_of_eq zero_lt_one hB with ⟨hc, hr⟩
    change CompSubset.metricBall (2 : ℝ)
        ((realBallRadius (CSBase.baseAtToCarrier B) -
          dist (realBallCenter (CSBase.baseAtToCarrier B)) 2) / 2) = _
    rw [hc, hr, dist_self, sub_zero]
  have hrhs₁ : (ωF 2 (ωG (F 2) (opC₁.applyBaseAt ⟨(G.comp F) 2,
      ExtSubset.mem_preimage_iff.mp hx₂⟩))).1 = CompSubset.metricBall (2 : ℝ) 1 := by
    change (Gp.mod 2 (opC₁.applyBaseAt ⟨G (F 2), ExtSubset.mem_preimage_iff.mp hx₂⟩)).1 = _
    have hmod := PointwiseContFun.val_mod_toCSBPointwiseContFunReal_metricBall
      realAbsUniformCont.toPointwiseContFun
      2 (opC₁.applyBaseAt ⟨G (F 2), ExtSubset.mem_preimage_iff.mp hx₂⟩) zero_lt_one harg₁
      (by
        change dist (2 : ℝ) |(2 : ℝ)| < 1
        rw [abs_of_pos two_pos, dist_self]
        exact zero_lt_one)
    have hr : (realAbsUniformCont.toPointwiseContFun.mod 2
        ⟨1 - dist (2 : ℝ) (realAbsUniformCont.toPointwiseContFun 2),
          sub_pos.mpr (by change dist (2 : ℝ) |(2 : ℝ)| < 1
                          rw [abs_of_pos two_pos, dist_self]; exact zero_lt_one)⟩).1 = 1 := by
      change (1 : ℝ) - dist (2 : ℝ) |(2 : ℝ)| = 1
      rw [abs_of_pos two_pos, dist_self, sub_zero]
    rw [hr] at hmod
    exact hmod
  have hne_balls : CompSubset.metricBall (2 : ℝ) (1 / 2) ≠ CompSubset.metricBall (2 : ℝ) 1 := by
    intro heq
    have h12 := (real_metricBall_eq_iff (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one).mp heq
    norm_num at h12
  refine ⟨F, G, ωF, ωG, fun _ ↦ rfl, fun _ ↦ rfl, hF_on, hG_on, fun hcomp ↦ ?_, fun ⟨ω, hω⟩ ↦ ?_⟩
  · have hval := congrArg Subtype.val (hcomp C₁ opC₁ ⟨2, hx₂⟩)
    rw [CSBase.OpenMod.val_applyBaseAt, hlhs₁, hrhs₁] at hval
    exact hne_balls hval
  · let C₂ : ↥(CSBase.ofMetric ℝ).carrier :=
      ⟨CompSubset.metricBall (0 : ℝ) 3, by
        rw [CSBase.carrier_ofMetric ℝ]
        exact CompSubset.metricBall_mem_metricBallSet 0 (by norm_num)⟩
    have hx₂' : (2 : ℝ) ∈ (CompSubset.preimage (G.comp F).toSetoidFun
        (G.comp F).isStronglyExtensional C₂.1).pos := by
      rw [CompSubset.pos_preimage, ExtSubset.mem_preimage_iff]
      change dist (0 : ℝ) |(2 : ℝ)| < 3
      rw [Real.dist_eq]
      norm_num
    have hpre_mem : CompSubset.preimage G.toSetoidFun G.isStronglyExtensional C₂.1 ∈
        CompSubset.metricBallSet ℝ := by
      have heq : CompSubset.preimage G.toSetoidFun G.isStronglyExtensional C₂.1 =
          CompSubset.metricBall (0 : ℝ) 3 := by
        apply CompSubset.ext <;> apply ExtSubset.ext <;> intro y
        · have hGy : G.toSetoidFun y = |y| := rfl
          dsimp only [C₂]
          simp only [CompSubset.pos_preimage, ExtSubset.mem_preimage_iff, hGy,
            CompSubset.pos_metricBall, ExtSubset.mem_metricOpenBall_iff, Real.dist_eq,
            zero_sub, abs_neg, abs_abs]
        · have hGy : G.toSetoidFun y = |y| := rfl
          dsimp only [C₂]
          simp only [CompSubset.neg_preimage, ExtSubset.mem_preimage_iff, hGy,
            CompSubset.neg_metricBall, ExtSubset.mem_metricBallCompl_iff, Real.dist_eq,
            zero_sub, abs_neg, abs_abs]
      rw [heq]
      exact CompSubset.metricBall_mem_metricBallSet 0 (by norm_num)
    have harg₂ : (ball03SpecialModReal.applyBaseAt ⟨G (F 2),
        ExtSubset.mem_preimage_iff.mp hx₂'⟩).1 = CompSubset.metricBall (2 : ℝ) 1 := by
      rw [CSBase.OpenMod.val_applyBaseAt]
      have hfun : ∀ z : ↥(CompSubset.metricBall (0 : ℝ) 3).pos,
          (ball03SpecialModReal z).1 =
            if z.1 = 2 then CompSubset.metricBall (2 : ℝ) 1
            else CompSubset.metricBall z.1 (3 - dist (0 : ℝ) z.1) := by
        intro z
        classical
        dsimp only [ball03SpecialModReal]
        rw [CSBase.OpenMod.coe_mk, apply_ite Subtype.val]
      rw [hfun]
      have h2 : (G (F 2) : ℝ) = 2 := by
        change |(2 : ℝ)| = 2
        exact abs_of_pos two_pos
      rw [ite_eq_left_iff.mpr fun hn ↦ (hn h2).elim]
    have hlhs₂ : (((G.comp F).opPull ball03SpecialModReal) ⟨2, hx₂'⟩).1 =
        CompSubset.metricBall (2 : ℝ) 1 := by
      refine (congrArg Subtype.val
        (CSBContFun.opPull_comp_apply G F ball03SpecialModReal ⟨2, hx₂'⟩)).trans ?_
      refine (val_shrinkNonBallIdCSBReal_opPull_of_mem hpre_mem
        (G.opPull ball03SpecialModReal) _).trans ?_
      have hp := congrArg Subtype.val (Gp.isPointwiseCont ball03SpecialModReal
        ⟨2, ExtSubset.mem_preimage_iff.mpr (ExtSubset.mem_preimage_iff.mp hx₂')⟩)
      rw [CSBase.OpenMod.val_applyBaseAt] at hp
      have hmod := PointwiseContFun.val_mod_toCSBPointwiseContFunReal_metricBall
        realAbsUniformCont.toPointwiseContFun
        2 (ball03SpecialModReal.applyBaseAt ⟨G (F 2), ExtSubset.mem_preimage_iff.mp hx₂'⟩)
        zero_lt_one harg₂
        (by
          change dist (2 : ℝ) |(2 : ℝ)| < 1
          rw [abs_of_pos two_pos, dist_self]
          exact zero_lt_one)
      have hr : (realAbsUniformCont.toPointwiseContFun.mod 2
          ⟨1 - dist (2 : ℝ) (realAbsUniformCont.toPointwiseContFun 2),
            sub_pos.mpr (by change dist (2 : ℝ) |(2 : ℝ)| < 1
                            rw [abs_of_pos two_pos, dist_self]; exact zero_lt_one)⟩).1 = 1 := by
        change (1 : ℝ) - dist (2 : ℝ) |(2 : ℝ)| = 1
        rw [abs_of_pos two_pos, dist_self, sub_zero]
      rw [hr] at hmod
      exact hp.trans hmod
    have hω₁ := congrArg Subtype.val (hω C₁ opC₁ ⟨2, hx₂⟩)
    have hω₂ := congrArg Subtype.val (hω C₂ ball03SpecialModReal ⟨2, hx₂'⟩)
    have harg12 : opC₁.applyBaseAt ⟨(G.comp F) 2, ExtSubset.mem_preimage_iff.mp hx₂⟩ =
        ball03SpecialModReal.applyBaseAt ⟨(G.comp F) 2, ExtSubset.mem_preimage_iff.mp hx₂'⟩ :=
      Subtype.ext (harg₁.trans harg₂.symm)
    rw [CSBase.OpenMod.val_applyBaseAt, hlhs₁] at hω₁
    rw [CSBase.OpenMod.val_applyBaseAt, hlhs₂] at hω₂
    rw [harg12, ← hω₂] at hω₁
    exact hne_balls hω₁

private noncomputable def nonCoherentTopIdCSBReal :
    CSBContFun (CSBase.ofMetric ℝ) (CSBase.ofMetric ℝ) where
  toSetoidFun := SetoidFun.id ℝ
  isStronglyExtensional := SetoidFun.isStronglyExtensional_id ℝ
  opPull {H} opH := by
    classical
    refine
      { toFun := fun x ↦
          if H = CompSubset.topSubset ℝ then
            ⟨CompSubset.metricBall x.1 2, by
              rw [CSBase.carrier_ofMetric ℝ]
              exact CompSubset.metricBall_mem_metricBallSet x.1 two_pos⟩
          else opH ⟨x.1, ExtSubset.mem_preimage_iff.mp x.2⟩
        map_equiv' := fun {x x'} hxx' ↦ by
          have heq : x = x' := Subtype.ext hxx'
          subst heq
          rfl
        mem_pos' := fun x ↦ by
          split_ifs
          · rw [CompSubset.pos_metricBall, ExtSubset.mem_metricOpenBall_iff, dist_self]
            exact two_pos
          · exact opH.mem_pos ⟨x.1, ExtSubset.mem_preimage_iff.mp x.2⟩
        base_le' := fun x ↦ by
          have hpre : CompSubset.preimage (SetoidFun.id ℝ)
              (SetoidFun.isStronglyExtensional_id ℝ) H = H := CompSubset.preimage_id H
          refine le_of_le_of_eq ?_ hpre.symm
          split_ifs
          · rename_i htop
            exact le_of_le_of_eq (CompSubset.le_topSubset _) htop.symm
          · exact opH.base_le ⟨x.1, ExtSubset.mem_preimage_iff.mp x.2⟩ }

private lemma val_nonCoherentTopIdCSBReal_opPull_top
    (opH : (CSBase.ofMetric ℝ).OpenMod (CompSubset.topSubset ℝ))
    (x : ↥(CompSubset.preimage nonCoherentTopIdCSBReal.toSetoidFun
      nonCoherentTopIdCSBReal.isStronglyExtensional (CompSubset.topSubset ℝ)).pos) :
    (nonCoherentTopIdCSBReal.opPull opH x).1 = CompSubset.metricBall x.1 2 := by
  classical
  have heq : (nonCoherentTopIdCSBReal.opPull opH x).1 =
      ((if CompSubset.topSubset ℝ = CompSubset.topSubset ℝ then
          ⟨CompSubset.metricBall x.1 2, by
            rw [CSBase.carrier_ofMetric ℝ]
            exact CompSubset.metricBall_mem_metricBallSet x.1 two_pos⟩
        else opH ⟨x.1, ExtSubset.mem_preimage_iff.mp x.2⟩ :
        ↥(CSBase.ofMetric ℝ).carrier)).1 := rfl
  rw [heq, apply_ite Subtype.val, ite_eq_left_iff.mpr fun hn ↦ (hn rfl).elim]

private lemma val_nonCoherentTopIdCSBReal_opPull_of_ne {H : CompSubset ℝ}
    (hH : H ≠ CompSubset.topSubset ℝ)
    (opH : (CSBase.ofMetric ℝ).OpenMod H)
    (x : ↥(CompSubset.preimage nonCoherentTopIdCSBReal.toSetoidFun
      nonCoherentTopIdCSBReal.isStronglyExtensional H).pos) :
    (nonCoherentTopIdCSBReal.opPull opH x).1 =
      (opH ⟨x.1, ExtSubset.mem_preimage_iff.mp x.2⟩).1 := by
  classical
  have heq : (nonCoherentTopIdCSBReal.opPull opH x).1 =
      ((if H = CompSubset.topSubset ℝ then
          ⟨CompSubset.metricBall x.1 2, by
            rw [CSBase.carrier_ofMetric ℝ]
            exact CompSubset.metricBall_mem_metricBallSet x.1 two_pos⟩
        else opH ⟨x.1, ExtSubset.mem_preimage_iff.mp x.2⟩ :
        ↥(CSBase.ofMetric ℝ).carrier)).1 := rfl
  rw [heq, apply_ite Subtype.val, ite_eq_right_iff.mpr fun h ↦ (hH h).elim]

private lemma metricBall_zero_one_ne_topSubset_real :
    CompSubset.metricBall (0 : ℝ) 1 ≠ CompSubset.topSubset ℝ := by
  intro heq
  have h1 : (1 : ℝ) ∈ (CompSubset.metricBall (0 : ℝ) 1).pos := by
    rw [heq]
    exact ExtSubset.mem_univ (1 : ℝ)
  rw [CompSubset.pos_metricBall, ExtSubset.mem_metricOpenBall_iff, Real.dist_eq] at h1
  norm_num at h1

/-- Counterexample on `(ℝ, CSBase.ofMetric ℝ)` showing base-coherence and existence of a
pointwise continuity modulus fail for a plain `CSBContFun` without pointwise `csb`-continuity
(and witnessing bundled strictness of `(csbTop, csbPointCont) < (csbTop, csbCont)`). -/
theorem not_csbpcont1_ii_without_pointwise_real :
    ∃ F : CSBContFun (CSBase.ofMetric ℝ) (CSBase.ofMetric ℝ),
      (∀ x : ℝ, F x = x) ∧
      (∀ y : ↥(CompSubset.topSubset ℝ).pos,
        CSBase.OpenMod.topSubset (CSBase.ofMetric ℝ) y =
          CSBase.OpenMod.ofBase (CSBase.ofMetric ℝ)
            (CSBase.OpenMod.topSubset (CSBase.ofMetric ℝ) y)
            ⟨y.1, (CSBase.OpenMod.topSubset (CSBase.ofMetric ℝ)).mem_pos y⟩) ∧
      ¬ F.IsBaseCoherent ∧ ¬ ∃ ω, IsCSBPointwiseContMod F ω := by
  let F := nonCoherentTopIdCSBReal
  have hnot_coh : ¬ F.IsBaseCoherent := by
    intro hcoh
    let x0 : ↥(CompSubset.preimage F.toSetoidFun F.isStronglyExtensional
        (CompSubset.topSubset ℝ)).pos :=
      ⟨0, ExtSubset.mem_preimage_iff.mpr
        (by rw [CompSubset.pos_topSubset]; exact ExtSubset.mem_univ (0 : ℝ))⟩
    have hval := congrArg Subtype.val (hcoh (CSBase.OpenMod.topSubset (CSBase.ofMetric ℝ)) x0)
    have hlhs : (F.opPull (CSBase.OpenMod.topSubset (CSBase.ofMetric ℝ)) x0).1 =
        CompSubset.metricBall (0 : ℝ) 2 :=
      val_nonCoherentTopIdCSBReal_opPull_top (CSBase.OpenMod.topSubset (CSBase.ofMetric ℝ)) x0
    have htop_val : ((CSBase.OpenMod.topSubset (CSBase.ofMetric ℝ))
        ⟨F x0.1, ExtSubset.mem_preimage_iff.mp x0.2⟩).1 = CompSubset.metricBall (0 : ℝ) 1 := by
      rw [CSBase.OpenMod.topSubset_def]
      exact CSBase.val_ofMetric_βX ℝ 0
    have htop_ne : ((CSBase.OpenMod.topSubset (CSBase.ofMetric ℝ))
        ⟨F x0.1, ExtSubset.mem_preimage_iff.mp x0.2⟩).1 ≠ CompSubset.topSubset ℝ := by
      rw [htop_val]
      exact metricBall_zero_one_ne_topSubset_real
    have hrhs : (F.opPull (CSBase.OpenMod.ofBase (CSBase.ofMetric ℝ)
          ((CSBase.OpenMod.topSubset (CSBase.ofMetric ℝ))
            ⟨F x0.1, ExtSubset.mem_preimage_iff.mp x0.2⟩))
        ⟨x0.1, ExtSubset.mem_preimage_iff.mpr
          ((CSBase.OpenMod.topSubset (CSBase.ofMetric ℝ)).mem_pos _)⟩).1 =
        CompSubset.metricBall (0 : ℝ) 1 := by
      rw [val_nonCoherentTopIdCSBReal_opPull_of_ne htop_ne, CSBase.OpenMod.ofBase_apply]
      exact htop_val
    rw [hlhs, hrhs] at hval
    have h21 := (real_metricBall_eq_iff two_pos zero_lt_one).mp hval
    norm_num at h21
  exact ⟨F, fun _ ↦ rfl,
    fun y ↦ CSBase.OpenMod.apply_eq_ofBase (CSBase.OpenMod.topSubset (CSBase.ofMetric ℝ)) y,
    hnot_coh, fun hex ↦ hnot_coh ((exists_isCSBPointwiseContMod_iff_isBaseCoherent F).mp hex)⟩

/-- Counterexample on `(ℝ, CSBase.ofMetric ℝ)` showing `β_X`-preservation fails in general:
`f(x) = 2 * x` lifts to `CSBPointwiseContFun`, yet no `CSBPointwiseContFun` lifting `2 * x`
preserves `β_X` at `x = 0`. -/
theorem not_csbpcont1_iii_real :
    ∃ F₀ : CSBPointwiseContFun (CSBase.ofMetric ℝ) (CSBase.ofMetric ℝ),
      (∀ x : ℝ, F₀ x = 2 * x) ∧
      ∀ F : CSBPointwiseContFun (CSBase.ofMetric ℝ) (CSBase.ofMetric ℝ),
        (∀ x : ℝ, F x = 2 * x) →
        (F.mod 0 ⟨((CSBase.ofMetric ℝ).βX (F 0)).1,
            (CSBase.ofMetric ℝ).βX_mem_baseAt (F 0)⟩).1 ≠
          ((CSBase.ofMetric ℝ).βX 0).1 := by
  refine ⟨realDoubleUniformCont.toPointwiseContFun.toCSBPointwiseContFunReal, fun _ ↦ rfl,
    fun F hF heq ↦ ?_⟩
  have hle := F.mod_le_preimage 0
    ⟨((CSBase.ofMetric ℝ).βX (F 0)).1, (CSBase.ofMetric ℝ).βX_mem_baseAt (F 0)⟩
  rw [heq, CSBase.val_ofMetric_βX] at hle
  have h34 : (3 / 4 : ℝ) ∈ (CompSubset.metricBall (0 : ℝ) 1).pos := by
    rw [CompSubset.pos_metricBall, ExtSubset.mem_metricOpenBall_iff, Real.dist_eq]
    norm_num
  have hpre := ExtSubset.mem_preimage_iff.mp (hle.1 h34)
  rw [CSBase.val_ofMetric_βX, CompSubset.pos_metricBall, ExtSubset.mem_metricOpenBall_iff,
    hF 0, hF (3 / 4), Real.dist_eq] at hpre
  norm_num at hpre

/-- Counterexample on `(ℝ, CSBase.ofMetric ℝ)` showing intersection modulus compatibility fails
for non-monotone moduli: using `ω _ ε := if ε ≤ 1 then ε else 1 / 2` for `id : ℝ → ℝ`, the
compatibility fails for `K = B(0, 1)`, `L = B(0, 2)` at `x = 0`. -/
theorem not_csbpcont1_v_real :
    let ℬ := CSBase.ofMetric ℝ
    let K : CompSubset ℝ := CompSubset.metricBall 0 1
    let L : CompSubset ℝ := CompSubset.metricBall 0 2
    let opK : ℬ.OpenMod K := CSBase.OpenMod.ofBase ℬ
      ⟨K, by
        rw [CSBase.carrier_ofMetric ℝ]
        exact CompSubset.metricBall_mem_metricBallSet 0 one_pos⟩
    let opL : ℬ.OpenMod L := CSBase.OpenMod.ofBase ℬ
      ⟨L, by
        rw [CSBase.carrier_ofMetric ℝ]
        exact CompSubset.metricBall_mem_metricBallSet 0 two_pos⟩
    ∃ F : CSBPointwiseContFun ℬ ℬ, (∀ x : ℝ, F x = x) ∧
      ∃ hx : (0 : ℝ) ∈ ((CompSubset.preimage F.toSetoidFun F.isStronglyExtensional K).pos.inter
          (CompSubset.preimage F.toSetoidFun F.isStronglyExtensional L).pos),
        (((F.toCSBContFun.opPull opK).inter (F.toCSBContFun.opPull opL)) ⟨0, hx⟩).1 ≠
          (F.mod 0 ((opK.inter opL).applyBaseAt ⟨F 0, ExtSubset.mem_preimage_iff.mp hx.1,
            ExtSubset.mem_preimage_iff.mp hx.2⟩)).1 ∧
        (F.toCSBContFun.opPull (opK.inter opL)).cast
            (CompSubset.preimage_inter F.toSetoidFun F.isStronglyExtensional K L) ≠
          (F.toCSBContFun.opPull opK).inter (F.toCSBContFun.opPull opL) := by
  let ω : ℝ → PosReal → PosReal := fun _ ε ↦ if ε.1 ≤ 1 then ε else ⟨1 / 2, by norm_num⟩
  have hω : IsPointwiseContMod (_root_.id : ℝ → ℝ) ω := fun x₀ r x hx ↦ by
    refine lt_of_lt_of_le hx ?_
    dsimp [ω]
    split_ifs with hr
    · exact le_rfl
    · linarith [not_le.mp hr]
  let f : PointwiseContFun ℝ ℝ := ⟨_root_.id, ω, hω⟩
  let F := f.toCSBPointwiseContFunReal
  let ℬ := CSBase.ofMetric ℝ
  let K : CompSubset ℝ := CompSubset.metricBall 0 1
  let L : CompSubset ℝ := CompSubset.metricBall 0 2
  let hK : K ∈ ℬ.carrier := by
    rw [CSBase.carrier_ofMetric ℝ]
    exact CompSubset.metricBall_mem_metricBallSet 0 zero_lt_one
  let hL : L ∈ ℬ.carrier := by
    rw [CSBase.carrier_ofMetric ℝ]
    exact CompSubset.metricBall_mem_metricBallSet 0 two_pos
  let opK : ℬ.OpenMod K := CSBase.OpenMod.ofBase ℬ ⟨K, hK⟩
  let opL : ℬ.OpenMod L := CSBase.OpenMod.ofBase ℬ ⟨L, hL⟩
  have hxK : (0 : ℝ) ∈ (CompSubset.preimage F.toSetoidFun F.isStronglyExtensional K).pos := by
    rw [CompSubset.pos_preimage, ExtSubset.mem_preimage_iff]
    change dist (0 : ℝ) 0 < 1
    rw [dist_self]
    exact zero_lt_one
  have hxL : (0 : ℝ) ∈ (CompSubset.preimage F.toSetoidFun F.isStronglyExtensional L).pos := by
    rw [CompSubset.pos_preimage, ExtSubset.mem_preimage_iff]
    change dist (0 : ℝ) 0 < 2
    rw [dist_self]
    exact two_pos
  have hx : (0 : ℝ) ∈ ((CompSubset.preimage F.toSetoidFun F.isStronglyExtensional K).pos.inter
      (CompSubset.preimage F.toSetoidFun F.isStronglyExtensional L).pos) := ⟨hxK, hxL⟩
  have hargK : (opK.applyBaseAt ⟨F 0, ExtSubset.mem_preimage_iff.mp hxK⟩).1 =
      CompSubset.metricBall (0 : ℝ) 1 := by
    rw [CSBase.OpenMod.val_applyBaseAt, CSBase.OpenMod.ofBase_apply]
  have hargL : (opL.applyBaseAt ⟨F 0, ExtSubset.mem_preimage_iff.mp hxL⟩).1 =
      CompSubset.metricBall (0 : ℝ) 2 := by
    rw [CSBase.OpenMod.val_applyBaseAt, CSBase.OpenMod.ofBase_apply]
  have hpullK : (F.toCSBContFun.opPull opK ⟨0, hxK⟩).1 = CompSubset.metricBall (0 : ℝ) 1 := by
    have hp := congrArg Subtype.val (F.isPointwiseCont opK ⟨0, hxK⟩)
    rw [CSBase.OpenMod.val_applyBaseAt] at hp
    have hmod := f.val_mod_toCSBPointwiseContFunReal_metricBall 0
      (opK.applyBaseAt ⟨F 0, ExtSubset.mem_preimage_iff.mp hxK⟩) zero_lt_one hargK
      (by change dist (0 : ℝ) 0 < 1; rw [dist_self]; exact zero_lt_one)
    have hr : (f.mod 0 ⟨1 - dist (0 : ℝ) (f 0), sub_pos.mpr
        (by change dist (0 : ℝ) 0 < 1; rw [dist_self]; exact zero_lt_one)⟩).1 = 1 := by
      dsimp only [f, ω]
      have hle : (1 - dist (0 : ℝ) (_root_.id 0) : ℝ) ≤ 1 := by
        rw [id_eq, dist_self, sub_zero]
      rw [ite_eq_left_iff.mpr fun hn ↦ (hn hle).elim]
      change (1 - dist (0 : ℝ) (_root_.id 0) : ℝ) = 1
      rw [id_eq, dist_self, sub_zero]
    rw [hr] at hmod
    exact hp.trans hmod
  have hpullL : (F.toCSBContFun.opPull opL ⟨0, hxL⟩).1 =
      CompSubset.metricBall (0 : ℝ) (1 / 2) := by
    have hp := congrArg Subtype.val (F.isPointwiseCont opL ⟨0, hxL⟩)
    rw [CSBase.OpenMod.val_applyBaseAt] at hp
    have hmod := f.val_mod_toCSBPointwiseContFunReal_metricBall 0
      (opL.applyBaseAt ⟨F 0, ExtSubset.mem_preimage_iff.mp hxL⟩) two_pos hargL
      (by change dist (0 : ℝ) 0 < 2; rw [dist_self]; exact two_pos)
    have hr : (f.mod 0 ⟨2 - dist (0 : ℝ) (f 0), sub_pos.mpr
        (by change dist (0 : ℝ) 0 < 2; rw [dist_self]; exact two_pos)⟩).1 = 1 / 2 := by
      dsimp only [f, ω]
      have hgt : ¬ (2 - dist (0 : ℝ) (_root_.id 0) : ℝ) ≤ 1 := by
        rw [id_eq, dist_self, sub_zero]
        norm_num
      rw [ite_eq_right_iff.mpr fun hle ↦ (hgt hle).elim]
    rw [hr] at hmod
    exact hp.trans hmod
  have hlhs : (((F.toCSBContFun.opPull opK).inter (F.toCSBContFun.opPull opL)) ⟨0, hx⟩).1 =
      CompSubset.metricBall (0 : ℝ) (1 / 2) := by
    have hinter := congrArg Subtype.val
      (CSBase.OpenMod.inter_def (F.toCSBContFun.opPull opK) (F.toCSBContFun.opPull opL)
        ⟨0, hx⟩)
    rw [hinter]
    have hβ := CSBase.ofMetric_real_βInter_eq zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2)
      (F.toCSBContFun.opPull opK ⟨0, hxK⟩) (F.toCSBContFun.opPull opL ⟨0, hxL⟩) hpullK hpullL
      ⟨0, (F.toCSBContFun.opPull opK).mem_pos ⟨0, hxK⟩,
        (F.toCSBContFun.opPull opL).mem_pos ⟨0, hxL⟩⟩
    rw [hβ, dist_self, sub_zero, sub_zero]
    congr 1
    norm_num
  have hKL_ball : ((opK.inter opL).applyBaseAt ⟨F 0, ExtSubset.mem_preimage_iff.mp hx.1,
      ExtSubset.mem_preimage_iff.mp hx.2⟩).1 = CompSubset.metricBall (0 : ℝ) 1 := by
    rw [CSBase.OpenMod.val_applyBaseAt]
    have hinter := congrArg Subtype.val (CSBase.OpenMod.inter_def opK opL
      ⟨F 0, ExtSubset.mem_preimage_iff.mp hx.1, ExtSubset.mem_preimage_iff.mp hx.2⟩)
    rw [hinter]
    have hopK0 : (opK ⟨F 0, ExtSubset.mem_preimage_iff.mp hx.1⟩).1 =
        CompSubset.metricBall (0 : ℝ) 1 :=
      congrArg Subtype.val (CSBase.OpenMod.ofBase_apply ℬ ⟨K, hK⟩ _)
    have hopL0 : (opL ⟨F 0, ExtSubset.mem_preimage_iff.mp hx.2⟩).1 =
        CompSubset.metricBall (0 : ℝ) 2 :=
      congrArg Subtype.val (CSBase.OpenMod.ofBase_apply ℬ ⟨L, hL⟩ _)
    have hβ := CSBase.ofMetric_real_βInter_eq zero_lt_one two_pos
      (opK ⟨F 0, ExtSubset.mem_preimage_iff.mp hx.1⟩)
      (opL ⟨F 0, ExtSubset.mem_preimage_iff.mp hx.2⟩) hopK0 hopL0
      ⟨F 0, opK.mem_pos _, opL.mem_pos _⟩
    rw [hβ]
    change CompSubset.metricBall (0 : ℝ) ((1 - dist (0 : ℝ) 0) ⊓ (2 - dist (0 : ℝ) 0)) = _
    rw [dist_self, sub_zero, sub_zero]
    congr 1
    norm_num
  have hrhs : (F.mod 0 ((opK.inter opL).applyBaseAt ⟨F 0, ExtSubset.mem_preimage_iff.mp hx.1,
      ExtSubset.mem_preimage_iff.mp hx.2⟩)).1 = CompSubset.metricBall (0 : ℝ) 1 := by
    have hmod := f.val_mod_toCSBPointwiseContFunReal_metricBall 0
      ((opK.inter opL).applyBaseAt ⟨F 0, ExtSubset.mem_preimage_iff.mp hx.1,
        ExtSubset.mem_preimage_iff.mp hx.2⟩) zero_lt_one hKL_ball
      (by change dist (0 : ℝ) 0 < 1; rw [dist_self]; exact zero_lt_one)
    have hr : (f.mod 0 ⟨1 - dist (0 : ℝ) (f 0), sub_pos.mpr
        (by change dist (0 : ℝ) 0 < 1; rw [dist_self]; exact zero_lt_one)⟩).1 = 1 := by
      dsimp only [f, ω]
      have hle : (1 - dist (0 : ℝ) (_root_.id 0) : ℝ) ≤ 1 := by
        rw [id_eq, dist_self, sub_zero]
      rw [ite_eq_left_iff.mpr fun hn ↦ (hn hle).elim]
      change (1 - dist (0 : ℝ) (_root_.id 0) : ℝ) = 1
      rw [id_eq, dist_self, sub_zero]
    rw [hr] at hmod
    exact hmod
  have hneq : (((F.toCSBContFun.opPull opK).inter (F.toCSBContFun.opPull opL)) ⟨0, hx⟩).1 ≠
      (F.mod 0 ((opK.inter opL).applyBaseAt ⟨F 0, ExtSubset.mem_preimage_iff.mp hx.1,
        ExtSubset.mem_preimage_iff.mp hx.2⟩)).1 := by
    rw [hlhs, hrhs]
    intro heq
    have h12 := (real_metricBall_eq_iff (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one).mp heq
    norm_num at h12
  exact ⟨F, fun _ ↦ rfl, hx, hneq, fun heq ↦
    hneq ((F.mod_inter_eq_iff_opPull_inter opK opL).mpr heq ⟨0, hx⟩)⟩

end ErrataCounterexamples

end Papers.arxiv_2312_17095
