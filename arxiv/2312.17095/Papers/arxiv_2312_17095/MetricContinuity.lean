module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Iosif Petrakis, "Topologies of open complemented subsets", arXiv:2312.17095 (v1),
https://arxiv.org/abs/2312.17095. Original paper copyright (c) 2023 Iosif Petrakis, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2312_17095.MetricContinuityDefs
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Tactic.Linarith

/-!
# Pointwise and Uniform Metric Continuity: Pullbacks of Openness Moduli

Formalization of the second half of Section 7 ("Pointwise and uniformly continuous functions
between metric spaces", lines 3327–3583) of Iosif Petrakis, "Topologies of open complemented
subsets" (`arXiv:2312.17095v1`), covering:

* Pullbacks of open complemented subsets and openness moduli along pointwise continuous maps
  (`\label{prp: pcont1}`): `CompSubset.OpenMod.preimage`,
  `IsPointwiseContMod.isMetricOpen_preimage`, `CompSubset.OpenMod.preimage_ball_coherence` `(*)`,
  `CompSubset.OpenMod.preimage_id` `(i)`, `CompSubset.OpenMod.preimage_comp` `(ii)`, and
  `CompSubset.OpenMod.preimage_metricBall`.
* The disjoint union `⋃_{G ∈ 𝒯_d} Mod(G)` (`OpenModPair`, `OpenModPair.equivSigma`), pullback
  `op_f^*` (`OpenModPair.pullback`), binary ball-coherence (`CompSubset.OpenMod.IsBallCoherent`),
  and `Mod*(G)` (`CompSubset.openModStarSet`).
* Converse (`\label{prp: pcont2}`: `modulusOfPullback`,
  `isPointwiseContMod_modulusOfPullback`), round-trip equivalence (`\label{prp: pcont3}`:
  `modulusOfPullback_preimage`, `preimage_modulusOfPullback`), and counterexample without `(*)`
  (`not_preimage_modulusOfPullback_without_isBallCoherent_real`).
* Refutation and repaired positive characterizations for `\label{rem: pcont4}`(i)–(ii):
  `not_rem_pcont4_i_real`, `rem_pcont4_i_iff`, `not_rem_pcont4_ii_real`,
  `rem_pcont4_ii_of_monotone`, `CompSubset.OpenMod.preimage_inter_of_monotone`.
* Uniform pullbacks (`\label{prp: ucont1}`: `CompSubset.OpenMod.preimageUnif`), converse under
  `x₀ : X` and uniform ball-constancy (`\label{prp: ucont2}`:
  `CompSubset.OpenMod.IsUniformBallConstant`, `unifModulusOfPullback`,
  `isUniformContMod_unifModulusOfPullback`), repaired round-trip (`\label{prp: ucont3}`:
  `unifModulusOfPullback_preimageUnif`, `preimageUnif_unifModulusOfPullback`), and counterexamples
  (`not_ucont3_i_empty`, `not_preimageUnif_without_isBallCoherent_real`,
  `not_preimageUnif_without_isUniformBallConstant_real`).
* Concrete uniform continuity examples (line 3582): `isUniformContMod_const`,
  `UniformContFun.const`, `isUniformContMod_dist_left`, `UniformContFun.distPoint`,
  `isUniformContMod_infDist`, and `UniformContFun.infDist`.

## Main declarations

* Pointwise pullbacks and disjoint-union moduli:
  `Papers.«arxiv-2312.17095».CompSubset.OpenMod.preimage`,
  `Papers.«arxiv-2312.17095».IsPointwiseContMod.isMetricOpen_preimage`,
  `Papers.«arxiv-2312.17095».CompSubset.OpenMod.preimage_ball_coherence`,
  `Papers.«arxiv-2312.17095».CompSubset.OpenMod.preimage_id`,
  `Papers.«arxiv-2312.17095».CompSubset.OpenMod.preimage_comp`,
  `Papers.«arxiv-2312.17095».OpenModPair`, `Papers.«arxiv-2312.17095».OpenModPair.equivSigma`,
  `Papers.«arxiv-2312.17095».OpenModPair.pullback`,
  `Papers.«arxiv-2312.17095».CompSubset.OpenMod.IsBallCoherent`,
  `Papers.«arxiv-2312.17095».CompSubset.openModStarSet`.
* Pointwise converse, round-trip, and `\label{rem: pcont4}`:
  `Papers.«arxiv-2312.17095».modulusOfPullback`,
  `Papers.«arxiv-2312.17095».isPointwiseContMod_modulusOfPullback`,
  `Papers.«arxiv-2312.17095».modulusOfPullback_preimage`,
  `Papers.«arxiv-2312.17095».preimage_modulusOfPullback`,
  `Papers.«arxiv-2312.17095».not_preimage_modulusOfPullback_without_isBallCoherent_real`,
  `Papers.«arxiv-2312.17095».not_rem_pcont4_i_real`,
  `Papers.«arxiv-2312.17095».rem_pcont4_i_iff`,
  `Papers.«arxiv-2312.17095».not_rem_pcont4_ii_real`,
  `Papers.«arxiv-2312.17095».rem_pcont4_ii_of_monotone`,
  `Papers.«arxiv-2312.17095».CompSubset.OpenMod.preimage_inter_of_monotone`.
* Uniform pullbacks, converse, round-trip, and concrete examples:
  `Papers.«arxiv-2312.17095».CompSubset.OpenMod.preimageUnif`,
  `Papers.«arxiv-2312.17095».IsUniformContMod.isMetricOpen_preimage`,
  `Papers.«arxiv-2312.17095».CompSubset.OpenMod.IsUniformBallConstant`,
  `Papers.«arxiv-2312.17095».unifModulusOfPullback`,
  `Papers.«arxiv-2312.17095».isUniformContMod_unifModulusOfPullback`,
  `Papers.«arxiv-2312.17095».unifModulusOfPullback_preimageUnif`,
  `Papers.«arxiv-2312.17095».preimageUnif_unifModulusOfPullback`,
  `Papers.«arxiv-2312.17095».not_ucont3_i_empty`,
  `Papers.«arxiv-2312.17095».not_preimageUnif_without_isBallCoherent_real`,
  `Papers.«arxiv-2312.17095».not_preimageUnif_without_isUniformBallConstant_real`,
  `Papers.«arxiv-2312.17095».UniformContFun.const`,
  `Papers.«arxiv-2312.17095».UniformContFun.distPoint`,
  `Papers.«arxiv-2312.17095».UniformContFun.infDist`.

## Source correspondence

* `main.tex`, Section 7 (`\label{sec: csmetriccont}`, lines
  3327–3583): `\label{prp: pcont1}`, lines 3393–3402, `\label{prp: pcont2}`,
  `\label{prp: pcont3}`, `\label{rem: pcont4}`, `\label{prp: ucont1}`, `\label{prp: ucont2}`,
  `\label{prp: ucont3}`, and line 3582.

## Formalization notes

* Line 3398 and `\label{prp: pcont3}`(ii) (lines 3464–3467) write `Mod*(G)` as a unary subset of
  `Mod(G)`, whereas condition `(*)` relates `op_f^*(H, op_H)` to `op_f^*(B(f x, op_H(f x)), ...)`
  and therefore depends on `f` and `op_f^*`. Formalizing `(*)` as `IsBallCoherent` on `opStar`
  repairs `\label{prp: pcont3}`(ii), while omitting it fails for `f = id` on `ℝ`.
* Both claims in `\label{rem: pcont4}` (lines 3495–3514) fail in general: `ω_{f, x}(1) = 1` fails
  for `f(x) = 2 * x` on `ℝ` (`1_X` admits distinct moduli), and `(ii)` (also mislabeled `(i)`, with
  `op_K(x)` for `op_K(f x)` and `x ∈ K¹ ∩ L¹` for `f x ∈ K¹ ∩ L¹`) fails for non-monotone moduli
  when `f = id` on `ℝ`; positive characterizations hold when `op_{f⁻¹(1_Y)} = op_{1_X}` and when
  `ω_{f, x}` is monotone.
* `\label{prp: ucont1}` (line 3527) writes `op_{f⁻¹(B H)}(x¹)` without `\op` and `f(x)` for
  `f(x¹)`; line 3538 writes `f⁻¹(B(x, ε))` for `f⁻¹(B(y, ε))`.
* `\label{prp: ucont3}` (lines 3570–3577) omits `x₀ : X` (`Nonempty X`) in `(i)` (failing on
  `Empty`) and omits both `(*)` (`IsBallCoherent`) and uniform ball-constancy
  (`IsUniformBallConstant`) in `(ii)` (each independently fails for `f = id` on `ℝ`).
-/

public section

namespace Papers.arxiv_2312_17095

open scoped Papers.arxiv_2312_17095

universe u v w

attribute [local instance 100] metricIneq isExtIneq_metricIneq isTightIneq_metricIneq
  isApartness_metricIneq isSymmIneq_metricIneq isCotransIneq_metricIneq

/-! ### Pullbacks of openness moduli along pointwise continuous maps (`prp: pcont1`) -/

namespace CompSubset

section PreimageHelpers

variable {X : Type u} {Y : Type v} {Z : Type w}
  [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

/-- `FunLike`-level extensionality for `OpenMod G`. -/
theorem OpenMod.ext_coe {G : CompSubset X} {op₁ op₂ : G.OpenMod}
    (h : ∀ x : ↥G.pos, op₁ x = op₂ x) : op₁ = op₂ :=
  OpenMod.ext (funext h)

/-- Pulling back a complemented subset along `metricSetoidFun id` returns the same subset. -/
theorem preimage_metricId
    (hfse : (metricSetoidFun (_root_.id : X → X)).IsStronglyExtensional)
    (G : CompSubset X) :
    CompSubset.preimage (metricSetoidFun (_root_.id : X → X)) hfse G = G := by
  ext x <;> simp

/-- Pulling back a complemented subset along `metricSetoidFun (fun x ↦ g (f x))` agrees with
iterated pullback along `metricSetoidFun g` and `metricSetoidFun f`. -/
theorem preimage_metricComp
    {g : Y → Z} (hgse : (metricSetoidFun g).IsStronglyExtensional)
    {f : X → Y} (hfse : (metricSetoidFun f).IsStronglyExtensional)
    (hcomp : (metricSetoidFun (fun x ↦ g (f x))).IsStronglyExtensional)
    (K : CompSubset Z) :
    CompSubset.preimage (metricSetoidFun (fun x ↦ g (f x))) hcomp K =
      CompSubset.preimage (metricSetoidFun f) hfse
        (CompSubset.preimage (metricSetoidFun g) hgse K) := by
  ext x <;> simp

/-- Every `x : X` belongs to `f⁻¹(B(f x, r))¹` whenever `0 < r`. -/
theorem mem_preimage_self_metricBall {f : X → Y}
    (hfse : (metricSetoidFun f).IsStronglyExtensional) (x : X) {r : ℝ} (hr : 0 < r) :
    x ∈ (CompSubset.preimage (metricSetoidFun f) hfse (CompSubset.metricBall (f x) r)).pos := by
  rw [pos_preimage, ExtSubset.mem_preimage_iff, pos_metricBall,
    ExtSubset.mem_metricOpenBall_iff, metricSetoidFun_apply, dist_self]
  exact hr

end PreimageHelpers

section PointwisePullback

variable {X : Type u} {Y : Type v} {Z : Type w}
  [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

/-- Pullback `op_{f⁻¹(H)}(x) := ω_{f, x}(op_H(f x))` of a modulus of openness `op_H` along a
pointwise continuous map `(f, ω)`. -/
def OpenMod.preimage {f : X → Y} {ω : X → PosReal → PosReal}
    (hf : IsPointwiseContMod f ω) {H : CompSubset Y} (opH : H.OpenMod) :
    (CompSubset.preimage (metricSetoidFun f) hf.isStronglyExtensional H).OpenMod where
  toFun x :=
    (ω x.1 ⟨opH ⟨f x.1, ExtSubset.mem_preimage_iff.mp x.2⟩,
      opH.pos ⟨f x.1, ExtSubset.mem_preimage_iff.mp x.2⟩⟩).1
  pos x :=
    (ω x.1 ⟨opH ⟨f x.1, ExtSubset.mem_preimage_iff.mp x.2⟩,
      opH.pos ⟨f x.1, ExtSubset.mem_preimage_iff.mp x.2⟩⟩).2
  ball_le x :=
    (hf.ball_le_preimage x.1 ⟨opH ⟨f x.1, ExtSubset.mem_preimage_iff.mp x.2⟩,
        opH.pos ⟨f x.1, ExtSubset.mem_preimage_iff.mp x.2⟩⟩).trans
      (CompSubset.preimage_mono hf.isStronglyExtensional
        (opH.ball_le ⟨f x.1, ExtSubset.mem_preimage_iff.mp x.2⟩))

theorem OpenMod.preimage_def {f : X → Y} {ω : X → PosReal → PosReal}
    (hf : IsPointwiseContMod f ω) {H : CompSubset Y} (opH : H.OpenMod)
    (x : ↥(CompSubset.preimage (metricSetoidFun f) hf.isStronglyExtensional H).pos) :
    opH.preimage hf x =
      (ω x.1 ⟨opH ⟨f x.1, ExtSubset.mem_preimage_iff.mp x.2⟩,
        opH.pos ⟨f x.1, ExtSubset.mem_preimage_iff.mp x.2⟩⟩).1 := by
  rfl

@[simp, grind =] theorem OpenMod.preimage_apply {f : X → Y} {ω : X → PosReal → PosReal}
    (hf : IsPointwiseContMod f ω) {H : CompSubset Y} (opH : H.OpenMod)
    (x : ↥(ExtSubset.preimage (metricSetoidFun f) H.pos)) :
    @DFunLike.coe (CompSubset.preimage (metricSetoidFun f) hf.isStronglyExtensional H).OpenMod
      (↥(ExtSubset.preimage (metricSetoidFun f) H.pos)) (fun _ ↦ ℝ)
      OpenMod.instFunLike (opH.preimage hf) x =
      (ω x.1 ⟨opH ⟨f x.1, ExtSubset.mem_preimage_iff.mp x.2⟩,
        opH.pos ⟨f x.1, ExtSubset.mem_preimage_iff.mp x.2⟩⟩).1 := by
  rfl

/-- Pointwise pullback formula on a complemented ball:
`op_{f⁻¹(B(y₀, ε))}(x₀) = ω_{f, x₀}(ε - dist y₀ (f x₀))`. -/
theorem OpenMod.preimage_metricBall {f : X → Y} {ω : X → PosReal → PosReal}
    (hf : IsPointwiseContMod f ω) (y₀ : Y) (ε : ℝ)
    (x₀ : ↥(CompSubset.preimage (metricSetoidFun f) hf.isStronglyExtensional
      (CompSubset.metricBall y₀ ε)).pos) :
    (OpenMod.metricBall y₀ ε).preimage hf x₀ =
      (ω x₀.1 ⟨ε - dist y₀ (f x₀.1), sub_pos.mpr
        (ExtSubset.mem_metricOpenBall_iff.mp (ExtSubset.mem_preimage_iff.mp x₀.2))⟩).1 := by
  rfl

/-- Ball-coherence identity `op_{f⁻¹(H)}(x) = op_{f⁻¹(B(f x, op_H(f x)))}(x)` for
`OpenMod.preimage`. -/
theorem OpenMod.preimage_ball_coherence {f : X → Y} {ω : X → PosReal → PosReal}
    (hf : IsPointwiseContMod f ω) {H : CompSubset Y} (opH : H.OpenMod)
    (x : ↥(CompSubset.preimage (metricSetoidFun f) hf.isStronglyExtensional H).pos) :
    let hx := ExtSubset.mem_preimage_iff.mp x.2
    let r := opH ⟨f x.1, hx⟩
    opH.preimage hf x =
      (OpenMod.metricBall (f x.1) r).preimage hf
        ⟨x.1, mem_preimage_self_metricBall hf.isStronglyExtensional x.1
          (opH.pos ⟨f x.1, hx⟩)⟩ := by
  intro hx r
  rw [OpenMod.preimage_def, OpenMod.preimage_def]
  have hval : (OpenMod.metricBall (f x.1) r) ⟨f x.1, by
      rw [pos_metricBall, ExtSubset.mem_metricOpenBall_iff, dist_self]
      exact opH.pos ⟨f x.1, hx⟩⟩ = r := by
    rw [OpenMod.metricBall_def, dist_self, sub_zero]
  congr 2
  exact Subtype.ext hval.symm

/-- Pullback of a modulus of openness along `id_X` with `ω_{id, x} = id` recovers `op_G`. -/
theorem OpenMod.preimage_id {G : CompSubset X} (opG : G.OpenMod) :
    (opG.preimage (isPointwiseContMod_id X)).cast
      (CompSubset.preimage_metricId (isPointwiseContMod_id X).isStronglyExtensional G) = opG := by
  apply OpenMod.ext_coe
  intro x
  rfl

/-- Pullback of a modulus of openness along `g ∘ f` agrees with iterated pullback along `g`
then `f`. -/
theorem OpenMod.preimage_comp {g : Y → Z} {ωg : Y → PosReal → PosReal}
    (hg : IsPointwiseContMod g ωg) {f : X → Y} {ωf : X → PosReal → PosReal}
    (hf : IsPointwiseContMod f ωf) {K : CompSubset Z} (opK : K.OpenMod) :
    (opK.preimage (hg.comp hf)).cast
      (CompSubset.preimage_metricComp hg.isStronglyExtensional
        hf.isStronglyExtensional (hg.comp hf).isStronglyExtensional K) =
      (opK.preimage hg).preimage hf := by
  apply OpenMod.ext_coe
  intro x
  rfl

end PointwisePullback

end CompSubset

/-- Inverse image of a `𝒯_e`-open complemented subset under a pointwise continuous map `(f, ω)`
is `𝒯_d`-open. -/
theorem IsPointwiseContMod.isMetricOpen_preimage
    {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    {f : X → Y} {ω : X → PosReal → PosReal} (hf : IsPointwiseContMod f ω)
    {H : CompSubset Y} (hH : H.IsMetricOpen) :
    (CompSubset.preimage (metricSetoidFun f) hf.isStronglyExtensional H).IsMetricOpen := by
  intro x hx
  rcases hH (f x) (ExtSubset.mem_preimage_iff.mp hx) with ⟨ε, hε, hle⟩
  exact ⟨(ω x ⟨ε, hε⟩).1, (ω x ⟨ε, hε⟩).2,
    (hf.ball_le_preimage x ⟨ε, hε⟩).trans (CompSubset.preimage_mono hf.isStronglyExtensional hle)⟩

/-! ### Disjoint union `⋃_{G ∈ 𝒯_d} Mod(G)`, `Mod*(G)`, and pullback `op_f^*` -/

/-- Element `(G, op_G)` of the disjoint union `⋃_{G ∈ 𝒯_d} Mod(G)` of moduli of openness over
`𝒯_d`-open complemented subsets. -/
structure OpenModPair (X : Type u) [MetricSpace X] where
  /-- The complemented subset `G`. -/
  subset : CompSubset X
  /-- The modulus of openness `op_G : G.OpenMod` witnessing `G ∈ 𝒯_d`. -/
  mod : subset.OpenMod

namespace OpenModPair

section Basic

variable {X : Type u} [MetricSpace X]

theorem subset_mk (G : CompSubset X) (op : G.OpenMod) :
    (OpenModPair.mk G op).subset = G := by rfl

/-- Extensionality for `OpenModPair`: equal subsets and cast-equal moduli yield equal pairs. -/
theorem ext {p q : OpenModPair X} (hs : p.subset = q.subset) (hm : p.mod.cast hs = q.mod) :
    p = q := by
  rcases p with ⟨Gp, opp⟩
  rcases q with ⟨Gq, opq⟩
  dsimp only at hs hm
  subst hs
  simp only [CompSubset.OpenMod.cast_rfl] at hm
  subst hm
  rfl

theorem ext_iff (p q : OpenModPair X) :
    p = q ↔ ∃ hs : p.subset = q.subset, p.mod.cast hs = q.mod :=
  ⟨by rintro rfl; exact ⟨rfl, rfl⟩, fun ⟨hs, hm⟩ ↦ ext hs hm⟩

/-- Disjoint-union equality setoid on `OpenModPair X`. -/
instance instSetoid : Setoid (OpenModPair X) where
  r p q := ∃ hs : p.subset = q.subset, p.mod.cast hs = q.mod
  iseqv :=
    ⟨fun _ ↦ ⟨rfl, rfl⟩,
     fun hpq ↦ (ext_iff _ _).mp ((ext_iff _ _).mpr hpq).symm,
     fun h1 h2 ↦ (ext_iff _ _).mp (((ext_iff _ _).mpr h1).trans ((ext_iff _ _).mpr h2))⟩

theorem equiv_def (p q : OpenModPair X) :
    (p ≈ q) ↔ ∃ hs : p.subset = q.subset, p.mod.cast hs = q.mod := Iff.rfl

@[simp, grind =] theorem equiv_iff_eq (p q : OpenModPair X) : (p ≈ q) ↔ p = q :=
  (ext_iff p q).symm

/-- Every `p : OpenModPair X` has `𝒯_d`-open carrier `p.subset`. -/
theorem isMetricOpen (p : OpenModPair X) : p.subset.IsMetricOpen :=
  p.mod.isMetricOpen

/-- Every `p : OpenModPair X` satisfies `p.subset ∈ metricOpenColl X`. -/
theorem mem_metricOpenColl (p : OpenModPair X) : p.subset ∈ CompSubset.metricOpenColl X :=
  CompSubset.mem_metricOpenColl_iff.mpr p.isMetricOpen

end Basic

/-- Canonical bijection `OpenModPair X ≃ Σ G : ↥(metricOpenColl X), ↥G.1.openModSet` identifying
`OpenModPair X` with `⋃_{G ∈ 𝒯_d} Mod(G)`. -/
def equivSigma (X : Type u) [MetricSpace X] :
    OpenModPair X ≃ Σ G : ↥(CompSubset.metricOpenColl X), ↥G.1.openModSet where
  toFun p := ⟨⟨p.subset, p.mem_metricOpenColl⟩, CompSubset.OpenMod.equivOpenModSet _ p.mod⟩
  invFun s := ⟨s.1.1, (CompSubset.OpenMod.equivOpenModSet s.1.1).symm s.2⟩
  left_inv p := by
    refine ext rfl ?_
    simp only [CompSubset.OpenMod.cast_rfl]
    exact (CompSubset.OpenMod.equivOpenModSet p.subset).left_inv p.mod
  right_inv s := by
    rcases s with ⟨⟨G, hG⟩, φ⟩
    rfl

section EquivSigma

variable {X : Type u} [MetricSpace X]

theorem equivSigma_def (p : OpenModPair X) :
    equivSigma X p =
      ⟨⟨p.subset, p.mem_metricOpenColl⟩, CompSubset.OpenMod.equivOpenModSet _ p.mod⟩ := by rfl

@[simp, grind =] theorem equivSigma_fst (p : OpenModPair X) :
    (equivSigma X p).1 = ⟨p.subset, p.mem_metricOpenColl⟩ := by rfl

@[simp, grind =] theorem equivSigma_symm_apply
    (s : Σ G : ↥(CompSubset.metricOpenColl X), ↥G.1.openModSet) :
    (equivSigma X).symm s = ⟨s.1.1, (CompSubset.OpenMod.equivOpenModSet s.1.1).symm s.2⟩ := by rfl

end EquivSigma

section PullbackPair

variable {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]

/-- Pullback map `op_f^* : OpenModPair Y → OpenModPair X` induced by `opStar`. -/
def pullback {f : X → Y} (hfse : (metricSetoidFun f).IsStronglyExtensional)
    (opStar : ∀ {H : CompSubset Y}, H.OpenMod →
      (CompSubset.preimage (metricSetoidFun f) hfse H).OpenMod)
    (p : OpenModPair Y) : OpenModPair X :=
  ⟨CompSubset.preimage (metricSetoidFun f) hfse p.subset, opStar p.mod⟩

theorem pullback_def {f : X → Y} (hfse : (metricSetoidFun f).IsStronglyExtensional)
    (opStar : ∀ {H : CompSubset Y}, H.OpenMod →
      (CompSubset.preimage (metricSetoidFun f) hfse H).OpenMod)
    (p : OpenModPair Y) :
    p.pullback hfse opStar =
      ⟨CompSubset.preimage (metricSetoidFun f) hfse p.subset, opStar p.mod⟩ := by rfl

@[simp, grind =] theorem subset_pullback {f : X → Y}
    (hfse : (metricSetoidFun f).IsStronglyExtensional)
    (opStar : ∀ {H : CompSubset Y}, H.OpenMod →
      (CompSubset.preimage (metricSetoidFun f) hfse H).OpenMod)
    (p : OpenModPair Y) :
    (p.pullback hfse opStar).subset =
      CompSubset.preimage (metricSetoidFun f) hfse p.subset := by rfl

@[simp, grind =] theorem pullback_mk {f : X → Y}
    (hfse : (metricSetoidFun f).IsStronglyExtensional)
    (opStar : ∀ {H : CompSubset Y}, H.OpenMod →
      (CompSubset.preimage (metricSetoidFun f) hfse H).OpenMod)
    (H : CompSubset Y) (opH : H.OpenMod) :
    (OpenModPair.mk H opH).pullback hfse opStar =
      ⟨CompSubset.preimage (metricSetoidFun f) hfse H, opStar opH⟩ := by rfl

end PullbackPair

end OpenModPair

namespace CompSubset

section CoherenceAndModStar

variable {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]

/-- Ball-coherence `(*)` of `opStar` at a single `(H, op_H)`. -/
def OpenMod.IsBallCoherentAt {f : X → Y} (hfse : (metricSetoidFun f).IsStronglyExtensional)
    (opStar : ∀ {H : CompSubset Y}, H.OpenMod →
      (CompSubset.preimage (metricSetoidFun f) hfse H).OpenMod)
    {H : CompSubset Y} (opH : H.OpenMod) : Prop :=
  ∀ x : ↥(CompSubset.preimage (metricSetoidFun f) hfse H).pos,
    opStar opH x =
      opStar (OpenMod.metricBall (f x.1) (opH ⟨f x.1, ExtSubset.mem_preimage_iff.mp x.2⟩))
        ⟨x.1, mem_preimage_self_metricBall hfse x.1
          (opH.pos ⟨f x.1, ExtSubset.mem_preimage_iff.mp x.2⟩)⟩

theorem OpenMod.isBallCoherentAt_def {f : X → Y}
    (hfse : (metricSetoidFun f).IsStronglyExtensional)
    (opStar : ∀ {H : CompSubset Y}, H.OpenMod →
      (CompSubset.preimage (metricSetoidFun f) hfse H).OpenMod)
    {H : CompSubset Y} (opH : H.OpenMod) :
    OpenMod.IsBallCoherentAt hfse opStar opH ↔
      ∀ x : ↥(CompSubset.preimage (metricSetoidFun f) hfse H).pos,
        opStar opH x =
          opStar (OpenMod.metricBall (f x.1) (opH ⟨f x.1, ExtSubset.mem_preimage_iff.mp x.2⟩))
            ⟨x.1, mem_preimage_self_metricBall hfse x.1
              (opH.pos ⟨f x.1, ExtSubset.mem_preimage_iff.mp x.2⟩)⟩ := Iff.rfl

/-- Binary ball-coherence relation `(*)` on a pullback `opStar` over `(f, hfse)`. -/
def OpenMod.IsBallCoherent {f : X → Y} (hfse : (metricSetoidFun f).IsStronglyExtensional)
    (opStar : ∀ {H : CompSubset Y}, H.OpenMod →
      (CompSubset.preimage (metricSetoidFun f) hfse H).OpenMod) : Prop :=
  ∀ {H : CompSubset Y} (opH : H.OpenMod), OpenMod.IsBallCoherentAt hfse opStar opH

theorem OpenMod.isBallCoherent_def {f : X → Y}
    (hfse : (metricSetoidFun f).IsStronglyExtensional)
    (opStar : ∀ {H : CompSubset Y}, H.OpenMod →
      (CompSubset.preimage (metricSetoidFun f) hfse H).OpenMod) :
    OpenMod.IsBallCoherent hfse opStar ↔
      ∀ {H : CompSubset Y} (opH : H.OpenMod), OpenMod.IsBallCoherentAt hfse opStar opH := Iff.rfl

/-- Every pullback `fun opH ↦ opH.preimage hf` satisfies ball-coherence `(*)`. -/
theorem OpenMod.isBallCoherent_preimage {f : X → Y} {ω : X → PosReal → PosReal}
    (hf : IsPointwiseContMod f ω) :
    OpenMod.IsBallCoherent hf.isStronglyExtensional (fun {_} opH ↦ opH.preimage hf) :=
  fun opH x ↦ OpenMod.preimage_ball_coherence hf opH x

/-- The extensional subset `Mod*_{f, opStar}(G) ⊆ Mod(G)` of moduli realized as coherent pullbacks
`opStar op_H` along `f⁻¹(H) = G`. -/
def openModStarSet {f : X → Y} (hfse : (metricSetoidFun f).IsStronglyExtensional)
    (opStar : ∀ {H : CompSubset Y}, H.OpenMod →
      (CompSubset.preimage (metricSetoidFun f) hfse H).OpenMod)
    (G : CompSubset X) : ExtSubset (SetoidFun ↥G.pos PosReal) where
  carrier := {φ | ∃ (hφ : φ ∈ G.openModSet) (H : CompSubset Y) (opH : H.OpenMod)
    (hG : CompSubset.preimage (metricSetoidFun f) hfse H = G),
    (opStar opH).cast hG = (OpenMod.equivOpenModSet G).symm ⟨φ, hφ⟩ ∧
    OpenMod.IsBallCoherentAt hfse opStar opH}
  isExt' {φ ψ} hφψ := by
    rintro ⟨hφ, H, opH, hG, heq, hcoh⟩
    have hψ : ψ ∈ G.openModSet := G.openModSet.isExt hφψ hφ
    have heqv : (OpenMod.equivOpenModSet G).symm ⟨φ, hφ⟩ =
        (OpenMod.equivOpenModSet G).symm ⟨ψ, hψ⟩ := by
      apply OpenMod.ext_coe
      intro x
      exact hφψ x
    exact ⟨hψ, H, opH, hG, heq.trans heqv, hcoh⟩

theorem openModStarSet_def {f : X → Y} (hfse : (metricSetoidFun f).IsStronglyExtensional)
    (opStar : ∀ {H : CompSubset Y}, H.OpenMod →
      (CompSubset.preimage (metricSetoidFun f) hfse H).OpenMod)
    (G : CompSubset X) (φ : SetoidFun ↥G.pos PosReal) :
    φ ∈ openModStarSet hfse opStar G ↔
      ∃ (hφ : φ ∈ G.openModSet) (H : CompSubset Y) (opH : H.OpenMod)
        (hG : CompSubset.preimage (metricSetoidFun f) hfse H = G),
        (opStar opH).cast hG = (OpenMod.equivOpenModSet G).symm ⟨φ, hφ⟩ ∧
        OpenMod.IsBallCoherentAt hfse opStar opH := by rfl

@[simp, grind =] theorem mem_openModStarSet_iff {f : X → Y}
    (hfse : (metricSetoidFun f).IsStronglyExtensional)
    (opStar : ∀ {H : CompSubset Y}, H.OpenMod →
      (CompSubset.preimage (metricSetoidFun f) hfse H).OpenMod)
    {G : CompSubset X} {φ : SetoidFun ↥G.pos PosReal} :
    φ ∈ openModStarSet hfse opStar G ↔
      ∃ (hφ : φ ∈ G.openModSet) (H : CompSubset Y) (opH : H.OpenMod)
        (hG : CompSubset.preimage (metricSetoidFun f) hfse H = G),
        (opStar opH).cast hG = (OpenMod.equivOpenModSet G).symm ⟨φ, hφ⟩ ∧
        OpenMod.IsBallCoherentAt hfse opStar opH := by rfl

/-- `Mod*(G) ⊆ Mod(G)`. -/
theorem openModStarSet_le_openModSet {f : X → Y}
    (hfse : (metricSetoidFun f).IsStronglyExtensional)
    (opStar : ∀ {H : CompSubset Y}, H.OpenMod →
      (CompSubset.preimage (metricSetoidFun f) hfse H).OpenMod)
    (G : CompSubset X) :
    openModStarSet hfse opStar G ≤ G.openModSet := by
  intro _ h
  rcases (openModStarSet_def hfse opStar G _).mp h with ⟨hφ, _⟩
  exact hφ

/-- Every pullback modulus induced by `(f, ω)` lies in `Mod*_{f, op_f^*}(f⁻¹(H))`. -/
theorem OpenMod.toPosSetoidFun_preimage_mem_openModStarSet {f : X → Y}
    {ω : X → PosReal → PosReal} (hf : IsPointwiseContMod f ω)
    {H : CompSubset Y} (opH : H.OpenMod) :
    (opH.preimage hf).toPosSetoidFun ∈
      openModStarSet hf.isStronglyExtensional (fun {_} op ↦ op.preimage hf)
        (CompSubset.preimage (metricSetoidFun f) hf.isStronglyExtensional H) :=
  (openModStarSet_def _ _ _ _).mpr ⟨fun x ↦ (opH.preimage hf).ball_le x, H, opH, rfl, rfl,
    fun x ↦ OpenMod.preimage_ball_coherence hf opH x⟩

end CoherenceAndModStar

end CompSubset

/-! ### Converse and round-trip equivalence (`prp: pcont2`, `prp: pcont3`) -/

section PointwiseConverseAndRoundTrip

variable {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]

/-- Pointwise continuity modulus `ω_{f, x}(ε) := opStar (B(f x, ε)) x` induced by a pullback
`opStar` of openness moduli. -/
def modulusOfPullback (f : X → Y) (hfse : (metricSetoidFun f).IsStronglyExtensional)
    (opStar : ∀ {H : CompSubset Y}, H.OpenMod →
      (CompSubset.preimage (metricSetoidFun f) hfse H).OpenMod) :
    X → PosReal → PosReal :=
  fun x ε ↦
    ⟨opStar (CompSubset.OpenMod.metricBall (f x) ε.1)
        ⟨x, CompSubset.mem_preimage_self_metricBall hfse x ε.2⟩,
      (opStar (CompSubset.OpenMod.metricBall (f x) ε.1)).pos
        ⟨x, CompSubset.mem_preimage_self_metricBall hfse x ε.2⟩⟩

theorem modulusOfPullback_def (f : X → Y) (hfse : (metricSetoidFun f).IsStronglyExtensional)
    (opStar : ∀ {H : CompSubset Y}, H.OpenMod →
      (CompSubset.preimage (metricSetoidFun f) hfse H).OpenMod)
    (x : X) (ε : PosReal) :
    (modulusOfPullback f hfse opStar x ε).1 =
      opStar (CompSubset.OpenMod.metricBall (f x) ε.1)
        ⟨x, CompSubset.mem_preimage_self_metricBall hfse x ε.2⟩ := by rfl

@[simp, grind =] theorem val_modulusOfPullback_apply (f : X → Y)
    (hfse : (metricSetoidFun f).IsStronglyExtensional)
    (opStar : ∀ {H : CompSubset Y}, H.OpenMod →
      (CompSubset.preimage (metricSetoidFun f) hfse H).OpenMod)
    (x : X) (ε : PosReal) :
    ((modulusOfPullback f hfse opStar x ε : PosReal) : ℝ) =
      opStar (CompSubset.OpenMod.metricBall (f x) ε.1)
        ⟨x, CompSubset.mem_preimage_self_metricBall hfse x ε.2⟩ := by rfl

/-- A strongly extensional map `f` equipped with a pullback `opStar` of openness moduli is
pointwise continuous with modulus `modulusOfPullback f hfse opStar`. -/
theorem isPointwiseContMod_modulusOfPullback (f : X → Y)
    (hfse : (metricSetoidFun f).IsStronglyExtensional)
    (opStar : ∀ {H : CompSubset Y}, H.OpenMod →
      (CompSubset.preimage (metricSetoidFun f) hfse H).OpenMod) :
    IsPointwiseContMod f (modulusOfPullback f hfse opStar) := by
  intro x₀ ε x hx
  rw [val_modulusOfPullback_apply, dist_comm x x₀] at hx
  have hmem : x ∈ (CompSubset.metricBall x₀
      (opStar (CompSubset.OpenMod.metricBall (f x₀) ε.1)
        ⟨x₀, CompSubset.mem_preimage_self_metricBall hfse x₀ ε.2⟩)).pos := by
    rw [CompSubset.pos_metricBall, ExtSubset.mem_metricOpenBall_iff]; exact hx
  have hpre := ((opStar (CompSubset.OpenMod.metricBall (f x₀) ε.1)).ball_le
    ⟨x₀, CompSubset.mem_preimage_self_metricBall hfse x₀ ε.2⟩).1 hmem
  rw [CompSubset.pos_preimage, ExtSubset.mem_preimage_iff, CompSubset.pos_metricBall,
    ExtSubset.mem_metricOpenBall_iff, metricSetoidFun_apply, dist_comm] at hpre
  exact hpre

/-- First round-trip identity: `ω_f ↦ op_f^* ↦ ω'_f` recovers `ω'_f = ω_f` unconditionally. -/
theorem modulusOfPullback_preimage {f : X → Y} {ω : X → PosReal → PosReal}
    (hf : IsPointwiseContMod f ω) :
    modulusOfPullback f hf.isStronglyExtensional
      (fun {_} opH ↦ opH.preimage hf) = ω := by
  funext x ε
  apply Subtype.ext
  rw [val_modulusOfPullback_apply, CompSubset.OpenMod.preimage_def]
  have hval : CompSubset.OpenMod.metricBall (f x) ε.1
      ⟨f x, ExtSubset.mem_preimage_iff.mp
        (CompSubset.mem_preimage_self_metricBall hf.isStronglyExtensional x ε.2)⟩ = ε.1 := by
    rw [CompSubset.OpenMod.metricBall_def, dist_self, sub_zero]
  congr 2
  exact Subtype.ext hval

/-- Second round-trip identity: `op_f^* ↦ ω_f ↦ op'_f` recovers `op'_f = op_f^*` under
`IsBallCoherent`. -/
theorem preimage_modulusOfPullback {f : X → Y}
    (hfse : (metricSetoidFun f).IsStronglyExtensional)
    (opStar : ∀ {H : CompSubset Y}, H.OpenMod →
      (CompSubset.preimage (metricSetoidFun f) hfse H).OpenMod)
    (hcoh : CompSubset.OpenMod.IsBallCoherent hfse opStar)
    {H : CompSubset Y} (opH : H.OpenMod) :
    opH.preimage (isPointwiseContMod_modulusOfPullback f hfse opStar) = opStar opH := by
  apply CompSubset.OpenMod.ext_coe
  intro x
  rw [CompSubset.OpenMod.preimage_def, val_modulusOfPullback_apply]
  exact (hcoh opH x).symm

/-- Pair-level form of `preimage_modulusOfPullback`. -/
theorem pullbackPair_modulusOfPullback {f : X → Y}
    (hfse : (metricSetoidFun f).IsStronglyExtensional)
    (opStar : ∀ {H : CompSubset Y}, H.OpenMod →
      (CompSubset.preimage (metricSetoidFun f) hfse H).OpenMod)
    (hcoh : CompSubset.OpenMod.IsBallCoherent hfse opStar) :
    OpenModPair.pullback (isPointwiseContMod_modulusOfPullback f hfse opStar).isStronglyExtensional
        (fun {_} opH ↦ opH.preimage (isPointwiseContMod_modulusOfPullback f hfse opStar)) =
      OpenModPair.pullback hfse opStar := by
  funext p
  rw [OpenModPair.pullback_def, OpenModPair.pullback_def]
  congr 1
  exact preimage_modulusOfPullback hfse opStar hcoh p.mod

end PointwiseConverseAndRoundTrip

private noncomputable def nonCoherentIdPullbackReal :
    ∀ {H : CompSubset ℝ}, H.OpenMod →
      (CompSubset.preimage (metricSetoidFun (_root_.id : ℝ → ℝ))
        (isPointwiseContMod_id ℝ).isStronglyExtensional H).OpenMod :=
  fun {H} opH ↦
    let hpre : CompSubset.preimage (metricSetoidFun (_root_.id : ℝ → ℝ))
        (isPointwiseContMod_id ℝ).isStronglyExtensional H = H :=
      CompSubset.preimage_metricId (isPointwiseContMod_id ℝ).isStronglyExtensional H
    { toFun := fun x ↦ by
        classical
        exact if H = CompSubset.topSubset ℝ then
          opH ⟨x.1, ExtSubset.mem_preimage_iff.mp x.2⟩ / 2
        else opH ⟨x.1, ExtSubset.mem_preimage_iff.mp x.2⟩
      pos := fun x ↦ by
        classical split_ifs
        · exact half_pos (opH.pos ⟨x.1, ExtSubset.mem_preimage_iff.mp x.2⟩)
        · exact opH.pos ⟨x.1, ExtSubset.mem_preimage_iff.mp x.2⟩
      ball_le := fun x ↦ by
        classical
        have hle : CompSubset.metricBall x.1
            (if H = CompSubset.topSubset ℝ then
              opH ⟨x.1, ExtSubset.mem_preimage_iff.mp x.2⟩ / 2
            else opH ⟨x.1, ExtSubset.mem_preimage_iff.mp x.2⟩) ≤ H := by
          split_ifs
          · exact (CompSubset.metricBall_mono x.1
                (half_le_self (opH.pos ⟨x.1, ExtSubset.mem_preimage_iff.mp x.2⟩).le)).trans
              (opH.ball_le ⟨x.1, ExtSubset.mem_preimage_iff.mp x.2⟩)
          · exact opH.ball_le ⟨x.1, ExtSubset.mem_preimage_iff.mp x.2⟩
        exact le_of_le_of_eq hle hpre.symm }

private lemma metricBall_ne_topSubset_real (y r : ℝ) (hr : 0 < r) :
    CompSubset.metricBall y r ≠ CompSubset.topSubset ℝ := by
  intro heq
  have hmem : y + r ∈ (CompSubset.metricBall y r).pos := by
    rw [heq]; exact ExtSubset.mem_univ (y + r)
  rw [CompSubset.pos_metricBall, ExtSubset.mem_metricOpenBall_iff, Real.dist_eq] at hmem
  have habs : |y - (y + r)| = r := by
    have hsub : y - (y + r) = -r := by ring
    rw [hsub, abs_neg, abs_of_pos hr]
  linarith

private lemma nonCoherentIdPullbackReal_metricBall (y : ℝ) (ε : PosReal) :
    nonCoherentIdPullbackReal (CompSubset.OpenMod.metricBall y ε.1)
      ⟨y, CompSubset.mem_preimage_self_metricBall
        (isPointwiseContMod_id ℝ).isStronglyExtensional y ε.2⟩ = ε.1 := by
  classical
  change (if CompSubset.metricBall y ε.1 = CompSubset.topSubset ℝ then _ else _) = ε.1
  rw [ite_eq_right_iff.mpr fun h ↦ (metricBall_ne_topSubset_real y ε.1 ε.2 h).elim]
  change ε.1 - dist y y = ε.1
  simp [dist_self]

private lemma nonCoherentIdPullbackReal_topSubset
    (x : ↥(CompSubset.preimage (metricSetoidFun (_root_.id : ℝ → ℝ))
      (isPointwiseContMod_id ℝ).isStronglyExtensional (CompSubset.topSubset ℝ)).pos) :
    nonCoherentIdPullbackReal (CompSubset.OpenMod.topSubset ℝ) x = 1 / 2 := by
  classical
  change (if CompSubset.topSubset ℝ = CompSubset.topSubset ℝ then _ else _) = 1 / 2
  rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  rfl

/-- Counterexample showing `preimage_modulusOfPullback` fails without `IsBallCoherent`: for
`f = id` on `ℝ`, scaling only `topSubset ℝ` by `1 / 2` gives a valid pullback `opStar` that fails
`IsBallCoherent`, recovers `ω _ ε = ε`, and differs from the reconstructed pullback at
`topSubset ℝ`. -/
theorem not_preimage_modulusOfPullback_without_isBallCoherent_real :
    let hfse := (isPointwiseContMod_id ℝ).isStronglyExtensional
    ∃ opStar : ∀ {H : CompSubset ℝ}, H.OpenMod →
        (CompSubset.preimage (metricSetoidFun (_root_.id : ℝ → ℝ)) hfse H).OpenMod,
      ¬ CompSubset.OpenMod.IsBallCoherent hfse opStar ∧
      modulusOfPullback (_root_.id : ℝ → ℝ) hfse opStar = (fun _ ε ↦ ε) ∧
      (CompSubset.OpenMod.topSubset ℝ).preimage
          (isPointwiseContMod_modulusOfPullback (_root_.id : ℝ → ℝ) hfse opStar) ≠
        opStar (CompSubset.OpenMod.topSubset ℝ) := by
  intro hfse
  let opStar : ∀ {H : CompSubset ℝ}, H.OpenMod →
      (CompSubset.preimage (metricSetoidFun (_root_.id : ℝ → ℝ)) hfse H).OpenMod :=
    fun {_} opH ↦ nonCoherentIdPullbackReal opH
  let hf := isPointwiseContMod_modulusOfPullback (_root_.id : ℝ → ℝ) hfse opStar
  have hmod : modulusOfPullback (_root_.id : ℝ → ℝ) hfse opStar = (fun _ ε ↦ ε) := by
    funext x ε
    apply Subtype.ext
    rw [val_modulusOfPullback_apply]
    exact nonCoherentIdPullbackReal_metricBall x ε
  have hne : (CompSubset.OpenMod.topSubset ℝ).preimage hf ≠
      opStar (CompSubset.OpenMod.topSubset ℝ) := by
    intro heq
    have hx0 : (0 : ℝ) ∈ (CompSubset.preimage (metricSetoidFun (_root_.id : ℝ → ℝ)) hfse
        (CompSubset.topSubset ℝ)).pos :=
      ExtSubset.mem_preimage_iff.mpr (ExtSubset.mem_univ (0 : ℝ))
    have hval := congrArg (fun op ↦ op ⟨0, hx0⟩) heq
    have hlhs : ((CompSubset.OpenMod.topSubset ℝ).preimage hf) ⟨0, hx0⟩ = 1 :=
      congrArg (fun m ↦ (m 0 ⟨1, zero_lt_one⟩).1) hmod
    have hrhs : opStar (CompSubset.OpenMod.topSubset ℝ) ⟨0, hx0⟩ = 1 / 2 :=
      nonCoherentIdPullbackReal_topSubset ⟨0, hx0⟩
    linarith [hval, hlhs, hrhs]
  exact ⟨opStar, fun hcoh ↦
    hne (preimage_modulusOfPullback hfse opStar hcoh (CompSubset.OpenMod.topSubset ℝ)), hmod, hne⟩

/-! ### Counterexamples and repaired positive lemmas for `\label{rem: pcont4}` -/

section RemarkPCont4

/-- Counterexample showing `ω_{f, x}(1) = 1` need not hold for pointwise continuous maps: for
`f(x) = 2 * x` on `ℝ`, `ω _ ε = ε / 2` witnesses `IsPointwiseContMod f ω` with `(ω 0 1).1 ≠ 1`,
and no pointwise continuity modulus satisfies `(ω' 0 1).1 = 1`. -/
theorem not_rem_pcont4_i_real :
    let f : ℝ → ℝ := fun x ↦ 2 * x
    let ω : ℝ → PosReal → PosReal := fun _ ε ↦ ⟨ε.1 / 2, half_pos ε.2⟩
    IsPointwiseContMod f ω ∧ (ω 0 ⟨1, zero_lt_one⟩).1 ≠ 1 ∧
      ∀ ω' : ℝ → PosReal → PosReal, IsPointwiseContMod f ω' →
        (ω' 0 ⟨1, zero_lt_one⟩).1 ≠ 1 := by
  refine ⟨realDoubleUniformCont.toPointwiseContFun.isCont, by norm_num, fun ω' hω' h1 ↦ ?_⟩
  have hlt := hω' 0 ⟨1, zero_lt_one⟩ (3 / 4) (by rw [Real.dist_eq, h1]; norm_num)
  rw [Real.dist_eq] at hlt
  norm_num at hlt

/-- The pullback of the canonical unit modulus `OpenMod.topSubset Y` along `(f, ω)` equals
`OpenMod.topSubset X` if and only if `ω_{f, x}(1) = 1` for every `x : X`. -/
theorem rem_pcont4_i_iff {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    {f : X → Y} {ω : X → PosReal → PosReal} (hf : IsPointwiseContMod f ω) :
    ((CompSubset.OpenMod.topSubset Y).preimage hf).cast
        (CompSubset.preimage_topSubset (metricSetoidFun f) hf.isStronglyExtensional) =
      CompSubset.OpenMod.topSubset X ↔
    ∀ x : X, (ω x ⟨1, zero_lt_one⟩).1 = 1 := by
  constructor
  · intro h x
    have hxmem : x ∈ (CompSubset.topSubset X).pos := ExtSubset.mem_univ x
    have hx := congrArg (fun op ↦ op ⟨x, hxmem⟩) h
    exact hx
  · intro h
    apply CompSubset.OpenMod.ext_coe
    intro x
    exact h x.1

/-- Counterexample showing non-monotone continuity moduli need not preserve binary minima or
intersection pullbacks: for `f = id` on `ℝ` and `ω _ ε := if ε ≤ 1 then ε else 1 / 2`, both
min-preservation and intersection-pullback compatibility fail. -/
theorem not_rem_pcont4_ii_real :
    let ω : ℝ → PosReal → PosReal := fun _ ε ↦ if ε.1 ≤ 1 then ε else ⟨1 / 2, by norm_num⟩
    let K : CompSubset ℝ := CompSubset.metricBall 0 1
    let L : CompSubset ℝ := CompSubset.metricBall 0 2
    let opK : K.OpenMod := CompSubset.OpenMod.metricBall 0 1
    let opL : L.OpenMod := CompSubset.OpenMod.metricBall 0 2
    ∃ (hf : IsPointwiseContMod (_root_.id : ℝ → ℝ) ω) (hxK : (0 : ℝ) ∈ K.pos)
      (hxL : (0 : ℝ) ∈ L.pos),
      (ω 0 ⟨opK ⟨0, hxK⟩ ⊓ opL ⟨0, hxL⟩, lt_min (opK.pos ⟨0, hxK⟩) (opL.pos ⟨0, hxL⟩)⟩).1 ≠
        (ω 0 ⟨opK ⟨0, hxK⟩, opK.pos ⟨0, hxK⟩⟩).1 ⊓
          (ω 0 ⟨opL ⟨0, hxL⟩, opL.pos ⟨0, hxL⟩⟩).1 ∧
      ((opK.inter opL).preimage hf).cast
          (CompSubset.preimage_inter (metricSetoidFun (_root_.id : ℝ → ℝ))
            hf.isStronglyExtensional K L) ≠
        (opK.preimage hf).inter (opL.preimage hf) := by
  let ω : ℝ → PosReal → PosReal := fun _ ε ↦ if ε.1 ≤ 1 then ε else ⟨1 / 2, by norm_num⟩
  have hf : IsPointwiseContMod (_root_.id : ℝ → ℝ) ω := fun x₀ ε x hx ↦ by
    refine lt_of_lt_of_le hx ?_
    dsimp [ω]; split_ifs with h <;> [exact le_rfl; linarith [not_le.mp h]]
  let K : CompSubset ℝ := CompSubset.metricBall 0 1
  let L : CompSubset ℝ := CompSubset.metricBall 0 2
  let opK : K.OpenMod := CompSubset.OpenMod.metricBall 0 1
  let opL : L.OpenMod := CompSubset.OpenMod.metricBall 0 2
  have hxK : (0 : ℝ) ∈ K.pos := by
    rw [CompSubset.pos_metricBall, ExtSubset.mem_metricOpenBall_iff, dist_self]; exact zero_lt_one
  have hxL : (0 : ℝ) ∈ L.pos := by
    rw [CompSubset.pos_metricBall, ExtSubset.mem_metricOpenBall_iff, dist_self]; exact two_pos
  have hkval : opK ⟨0, hxK⟩ = 1 := by rw [CompSubset.OpenMod.metricBall_def, dist_self, sub_zero]
  have hlval : opL ⟨0, hxL⟩ = 2 := by rw [CompSubset.OpenMod.metricBall_def, dist_self, sub_zero]
  have hneq : (ω 0 ⟨opK ⟨0, hxK⟩ ⊓ opL ⟨0, hxL⟩,
        lt_min (opK.pos ⟨0, hxK⟩) (opL.pos ⟨0, hxL⟩)⟩).1 ≠
      (ω 0 ⟨opK ⟨0, hxK⟩, opK.pos ⟨0, hxK⟩⟩).1 ⊓
        (ω 0 ⟨opL ⟨0, hxL⟩, opL.pos ⟨0, hxL⟩⟩).1 := by
    simp only [ω, hkval, hlval]; norm_num
  refine ⟨hf, hxK, hxL, hneq, fun heq ↦ hneq ?_⟩
  have hxKL : (0 : ℝ) ∈ ((CompSubset.preimage (metricSetoidFun (_root_.id : ℝ → ℝ))
      hf.isStronglyExtensional K).inter (CompSubset.preimage (metricSetoidFun (_root_.id : ℝ → ℝ))
      hf.isStronglyExtensional L)).pos :=
    ⟨ExtSubset.mem_preimage_iff.mpr hxK, ExtSubset.mem_preimage_iff.mpr hxL⟩
  exact congrArg (fun op ↦ op ⟨0, hxKL⟩) heq

/-- When `ω_{f, x}` is monotone on `(0, +∞)`, it preserves binary minima of openness moduli. -/
theorem rem_pcont4_ii_of_monotone {X : Type u} {Y : Type v} [MetricSpace Y]
    {f : X → Y} {ω : X → PosReal → PosReal}
    (hmono : ∀ x : X, Monotone (fun ε : PosReal ↦ (ω x ε).1))
    {K L : CompSubset Y} (opK : K.OpenMod) (opL : L.OpenMod)
    (x : X) (hxK : f x ∈ K.pos) (hxL : f x ∈ L.pos) :
    (ω x ⟨opK ⟨f x, hxK⟩ ⊓ opL ⟨f x, hxL⟩, lt_min (opK.pos ⟨f x, hxK⟩) (opL.pos ⟨f x, hxL⟩)⟩).1 =
      (ω x ⟨opK ⟨f x, hxK⟩, opK.pos ⟨f x, hxK⟩⟩).1 ⊓
        (ω x ⟨opL ⟨f x, hxL⟩, opL.pos ⟨f x, hxL⟩⟩).1 := by
  let a : PosReal := ⟨opK ⟨f x, hxK⟩, opK.pos ⟨f x, hxK⟩⟩
  let b : PosReal := ⟨opL ⟨f x, hxL⟩, opL.pos ⟨f x, hxL⟩⟩
  rcases le_total a.1 b.1 with hab | hba
  · rw [show (⟨a.1 ⊓ b.1, lt_min a.2 b.2⟩ : PosReal) = a from Subtype.ext (min_eq_left hab),
      min_eq_left (hmono x (Subtype.mk_le_mk.mpr hab))]
  · rw [show (⟨a.1 ⊓ b.1, lt_min a.2 b.2⟩ : PosReal) = b from Subtype.ext (min_eq_right hba),
      min_eq_right (hmono x (Subtype.mk_le_mk.mpr hba))]

/-- Pullback of `opK.inter opL` along `(f, ω)` equals `(opK.preimage hf).inter (opL.preimage hf)`
whenever each `ω_{f, x}` is monotone. -/
theorem CompSubset.OpenMod.preimage_inter_of_monotone {X : Type u} {Y : Type v}
    [MetricSpace X] [MetricSpace Y] {f : X → Y} {ω : X → PosReal → PosReal}
    (hf : IsPointwiseContMod f ω) (hmono : ∀ x : X, Monotone (fun ε : PosReal ↦ (ω x ε).1))
    {K L : CompSubset Y} (opK : K.OpenMod) (opL : L.OpenMod) :
    ((opK.inter opL).preimage hf).cast
        (CompSubset.preimage_inter (metricSetoidFun f) hf.isStronglyExtensional K L) =
      (opK.preimage hf).inter (opL.preimage hf) := by
  apply CompSubset.OpenMod.ext_coe
  intro x
  exact rem_pcont4_ii_of_monotone hmono opK opL x.1
    (ExtSubset.mem_preimage_iff.mp x.2.1) (ExtSubset.mem_preimage_iff.mp x.2.2)

end RemarkPCont4

/-! ### Uniform continuity pullbacks, converse, and round-trip (`prp: ucont1`–`prp: ucont3`) -/

namespace CompSubset

section UniformPullback

variable {X : Type u} {Y : Type v} {Z : Type w}
  [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

/-- Pullback `op_{f⁻¹(H)}(x) := Ω_f(op_H(f x))` of a modulus of openness along a uniformly
continuous map `(f, Ω)`. -/
def OpenMod.preimageUnif {f : X → Y} {Ω : PosReal → PosReal}
    (hf : IsUniformContMod f Ω) {H : CompSubset Y} (opH : H.OpenMod) :
    (CompSubset.preimage (metricSetoidFun f) hf.isStronglyExtensional H).OpenMod :=
  opH.preimage hf.isPointwiseContMod

theorem OpenMod.preimageUnif_def {f : X → Y} {Ω : PosReal → PosReal}
    (hf : IsUniformContMod f Ω) {H : CompSubset Y} (opH : H.OpenMod)
    (x : ↥(CompSubset.preimage (metricSetoidFun f) hf.isStronglyExtensional H).pos) :
    opH.preimageUnif hf x =
      (Ω ⟨opH ⟨f x.1, ExtSubset.mem_preimage_iff.mp x.2⟩,
        opH.pos ⟨f x.1, ExtSubset.mem_preimage_iff.mp x.2⟩⟩).1 := by
  rfl

@[simp, grind =] theorem OpenMod.preimageUnif_apply {f : X → Y} {Ω : PosReal → PosReal}
    (hf : IsUniformContMod f Ω) {H : CompSubset Y} (opH : H.OpenMod)
    (x : ↥(ExtSubset.preimage (metricSetoidFun f) H.pos)) :
    @DFunLike.coe (CompSubset.preimage (metricSetoidFun f) hf.isStronglyExtensional H).OpenMod
      (↥(ExtSubset.preimage (metricSetoidFun f) H.pos)) (fun _ ↦ ℝ)
      OpenMod.instFunLike (opH.preimageUnif hf) x =
      (Ω ⟨opH ⟨f x.1, ExtSubset.mem_preimage_iff.mp x.2⟩,
        opH.pos ⟨f x.1, ExtSubset.mem_preimage_iff.mp x.2⟩⟩).1 := by
  rfl

/-- Ball-coherence for `OpenMod.preimageUnif`. -/
theorem OpenMod.preimageUnif_ball_coherence {f : X → Y} {Ω : PosReal → PosReal}
    (hf : IsUniformContMod f Ω) :
    OpenMod.IsBallCoherent hf.isStronglyExtensional (fun {_} opH ↦ opH.preimageUnif hf) :=
  OpenMod.isBallCoherent_preimage hf.isPointwiseContMod

/-- Uniform pullback along `id_X` with `Ω_{id} = id` recovers `op_G`. -/
theorem OpenMod.preimageUnif_id {G : CompSubset X} (opG : G.OpenMod) :
    (opG.preimageUnif (isUniformContMod_id X)).cast
      (CompSubset.preimage_metricId (isUniformContMod_id X).isStronglyExtensional G) = opG :=
  OpenMod.preimage_id opG

/-- Uniform pullback along `g ∘ f` agrees with iterated pullback along `g` then `f`. -/
theorem OpenMod.preimageUnif_comp {g : Y → Z} {Ωg : PosReal → PosReal}
    (hg : IsUniformContMod g Ωg) {f : X → Y} {Ωf : PosReal → PosReal}
    (hf : IsUniformContMod f Ωf) {K : CompSubset Z} (opK : K.OpenMod) :
    (opK.preimageUnif (hg.comp hf)).cast
      (CompSubset.preimage_metricComp hg.isStronglyExtensional
        hf.isStronglyExtensional (hg.comp hf).isStronglyExtensional K) =
      (opK.preimageUnif hg).preimageUnif hf :=
  OpenMod.preimage_comp hg.isPointwiseContMod hf.isPointwiseContMod opK

/-- Uniform pullback formula on a complemented ball:
`op_{f⁻¹(B(y, ε))}(x) = Ω_f(ε - dist y (f x))`. -/
theorem OpenMod.preimageUnif_metricBall {f : X → Y} {Ω : PosReal → PosReal}
    (hf : IsUniformContMod f Ω) (y : Y) (ε : ℝ)
    (x : ↥(CompSubset.preimage (metricSetoidFun f) hf.isStronglyExtensional
      (CompSubset.metricBall y ε)).pos) :
    (OpenMod.metricBall y ε).preimageUnif hf x =
      (Ω ⟨ε - dist y (f x.1), sub_pos.mpr
        (ExtSubset.mem_metricOpenBall_iff.mp (ExtSubset.mem_preimage_iff.mp x.2))⟩).1 := by
  rfl

/-- Diagonal uniform pullback formula: `op_{f⁻¹(B(f x, ε))}(x) = Ω_f(ε)`. -/
theorem OpenMod.preimageUnif_metricBall_self {f : X → Y} {Ω : PosReal → PosReal}
    (hf : IsUniformContMod f Ω) (x : X) (ε : PosReal) :
    (OpenMod.metricBall (f x) ε.1).preimageUnif hf
      ⟨x, mem_preimage_self_metricBall hf.isStronglyExtensional x ε.2⟩ = (Ω ε).1 := by
  rw [OpenMod.preimageUnif_def]
  have hval : (OpenMod.metricBall (f x) ε.1) ⟨f x, by
      rw [pos_metricBall, ExtSubset.mem_metricOpenBall_iff, dist_self]; exact ε.2⟩ = ε.1 := by
    rw [OpenMod.metricBall_def, dist_self, sub_zero]
  congr 2
  exact Subtype.ext hval

/-- Uniform ball-constancy of a pullback `opStar`:
`opStar (B(f x, ε)) x = opStar (B(f x', ε)) x'` for all `ε > 0` and `x, x' : X`. -/
def OpenMod.IsUniformBallConstant {f : X → Y}
    (hfse : (metricSetoidFun f).IsStronglyExtensional)
    (opStar : ∀ {H : CompSubset Y}, H.OpenMod →
      (CompSubset.preimage (metricSetoidFun f) hfse H).OpenMod) : Prop :=
  ∀ (ε : PosReal) (x x' : X),
    opStar (OpenMod.metricBall (f x) ε.1)
      ⟨x, mem_preimage_self_metricBall hfse x ε.2⟩ =
    opStar (OpenMod.metricBall (f x') ε.1)
      ⟨x', mem_preimage_self_metricBall hfse x' ε.2⟩

theorem OpenMod.isUniformBallConstant_def {f : X → Y}
    (hfse : (metricSetoidFun f).IsStronglyExtensional)
    (opStar : ∀ {H : CompSubset Y}, H.OpenMod →
      (CompSubset.preimage (metricSetoidFun f) hfse H).OpenMod) :
    OpenMod.IsUniformBallConstant hfse opStar ↔
      ∀ (ε : PosReal) (x x' : X),
        opStar (OpenMod.metricBall (f x) ε.1)
          ⟨x, mem_preimage_self_metricBall hfse x ε.2⟩ =
        opStar (OpenMod.metricBall (f x') ε.1)
          ⟨x', mem_preimage_self_metricBall hfse x' ε.2⟩ := Iff.rfl

/-- Every pullback induced by a uniform continuity modulus `Ω` is uniformly ball-constant. -/
theorem OpenMod.isUniformBallConstant_preimageUnif {f : X → Y} {Ω : PosReal → PosReal}
    (hf : IsUniformContMod f Ω) :
    OpenMod.IsUniformBallConstant hf.isStronglyExtensional
      (fun {_} opH ↦ opH.preimageUnif hf) :=
  fun ε x x' ↦
    (OpenMod.preimageUnif_metricBall_self hf x ε).trans
      (OpenMod.preimageUnif_metricBall_self hf x' ε).symm

end UniformPullback

end CompSubset

/-- Preimage of a `𝒯_e`-open complemented subset under a uniformly continuous map `(f, Ω)` is
`𝒯_d`-open. -/
theorem IsUniformContMod.isMetricOpen_preimage
    {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    {f : X → Y} {Ω : PosReal → PosReal} (hf : IsUniformContMod f Ω)
    {H : CompSubset Y} (hH : H.IsMetricOpen) :
    (CompSubset.preimage (metricSetoidFun f) hf.isStronglyExtensional H).IsMetricOpen :=
  hf.isPointwiseContMod.isMetricOpen_preimage hH

section UniformConverseAndRoundTrip

variable {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]

/-- Uniform continuity modulus `Ω_f(ε) := opStar (B(f x₀, ε)) x₀` induced at an inhabited base
point `x₀ : X` by a pullback `opStar`. -/
def unifModulusOfPullback (f : X → Y) (x₀ : X)
    (hfse : (metricSetoidFun f).IsStronglyExtensional)
    (opStar : ∀ {H : CompSubset Y}, H.OpenMod →
      (CompSubset.preimage (metricSetoidFun f) hfse H).OpenMod) :
    PosReal → PosReal :=
  fun ε ↦
    ⟨opStar (CompSubset.OpenMod.metricBall (f x₀) ε.1)
        ⟨x₀, CompSubset.mem_preimage_self_metricBall hfse x₀ ε.2⟩,
      (opStar (CompSubset.OpenMod.metricBall (f x₀) ε.1)).pos
        ⟨x₀, CompSubset.mem_preimage_self_metricBall hfse x₀ ε.2⟩⟩

theorem unifModulusOfPullback_def (f : X → Y) (x₀ : X)
    (hfse : (metricSetoidFun f).IsStronglyExtensional)
    (opStar : ∀ {H : CompSubset Y}, H.OpenMod →
      (CompSubset.preimage (metricSetoidFun f) hfse H).OpenMod)
    (ε : PosReal) :
    (unifModulusOfPullback f x₀ hfse opStar ε).1 =
      opStar (CompSubset.OpenMod.metricBall (f x₀) ε.1)
        ⟨x₀, CompSubset.mem_preimage_self_metricBall hfse x₀ ε.2⟩ := by rfl

@[simp, grind =] theorem val_unifModulusOfPullback_apply (f : X → Y) (x₀ : X)
    (hfse : (metricSetoidFun f).IsStronglyExtensional)
    (opStar : ∀ {H : CompSubset Y}, H.OpenMod →
      (CompSubset.preimage (metricSetoidFun f) hfse H).OpenMod)
    (ε : PosReal) :
    ((unifModulusOfPullback f x₀ hfse opStar ε : PosReal) : ℝ) =
      opStar (CompSubset.OpenMod.metricBall (f x₀) ε.1)
        ⟨x₀, CompSubset.mem_preimage_self_metricBall hfse x₀ ε.2⟩ := by rfl

/-- Given `x₀ : X` and a uniformly ball-constant pullback `opStar`, `f` is uniformly continuous
with modulus `unifModulusOfPullback f x₀ hfse opStar`. -/
theorem isUniformContMod_unifModulusOfPullback (f : X → Y) (x₀ : X)
    (hfse : (metricSetoidFun f).IsStronglyExtensional)
    (opStar : ∀ {H : CompSubset Y}, H.OpenMod →
      (CompSubset.preimage (metricSetoidFun f) hfse H).OpenMod)
    (hconst : CompSubset.OpenMod.IsUniformBallConstant hfse opStar) :
    IsUniformContMod f (unifModulusOfPullback f x₀ hfse opStar) := by
  intro ε x x' hlt
  rw [val_unifModulusOfPullback_apply, hconst ε x₀ x] at hlt
  have hmem : x' ∈ (CompSubset.metricBall x
      (opStar (CompSubset.OpenMod.metricBall (f x) ε.1)
        ⟨x, CompSubset.mem_preimage_self_metricBall hfse x ε.2⟩)).pos := by
    rw [CompSubset.pos_metricBall, ExtSubset.mem_metricOpenBall_iff]; exact hlt
  have hpre := ((opStar (CompSubset.OpenMod.metricBall (f x) ε.1)).ball_le
    ⟨x, CompSubset.mem_preimage_self_metricBall hfse x ε.2⟩).1 hmem
  rw [CompSubset.pos_preimage, ExtSubset.mem_preimage_iff, CompSubset.pos_metricBall,
    ExtSubset.mem_metricOpenBall_iff, metricSetoidFun_apply] at hpre
  exact hpre

/-- First uniform round-trip identity (with `x₀ : X`): `Ω_f ↦ Op_f^* ↦ Ω'_f` recovers
`Ω'_f = Ω_f`. -/
theorem unifModulusOfPullback_preimageUnif {f : X → Y} {Ω : PosReal → PosReal}
    (hf : IsUniformContMod f Ω) (x₀ : X) :
    unifModulusOfPullback f x₀ hf.isStronglyExtensional
      (fun {_} opH ↦ opH.preimageUnif hf) = Ω := by
  funext ε
  apply Subtype.ext
  rw [val_unifModulusOfPullback_apply]
  exact CompSubset.OpenMod.preimageUnif_metricBall_self hf x₀ ε

/-- Second uniform round-trip identity (with `x₀ : X`, `IsBallCoherent`, and
`IsUniformBallConstant`): `Op_f^* ↦ Ω_f ↦ Op'_f` recovers `Op'_f = Op_f^*`. -/
theorem preimageUnif_unifModulusOfPullback {f : X → Y} (x₀ : X)
    (hfse : (metricSetoidFun f).IsStronglyExtensional)
    (opStar : ∀ {H : CompSubset Y}, H.OpenMod →
      (CompSubset.preimage (metricSetoidFun f) hfse H).OpenMod)
    (hcoh : CompSubset.OpenMod.IsBallCoherent hfse opStar)
    (hconst : CompSubset.OpenMod.IsUniformBallConstant hfse opStar)
    {H : CompSubset Y} (opH : H.OpenMod) :
    opH.preimageUnif (isUniformContMod_unifModulusOfPullback f x₀ hfse opStar hconst) =
      opStar opH := by
  apply CompSubset.OpenMod.ext_coe
  intro x
  rw [CompSubset.OpenMod.preimageUnif_def, val_unifModulusOfPullback_apply,
    hconst ⟨opH ⟨f x.1, ExtSubset.mem_preimage_iff.mp x.2⟩,
      opH.pos ⟨f x.1, ExtSubset.mem_preimage_iff.mp x.2⟩⟩ x₀ x.1]
  exact (hcoh opH x).symm

/-- Pair-level form of `preimageUnif_unifModulusOfPullback`. -/
theorem pullbackPair_unifModulusOfPullback {f : X → Y} (x₀ : X)
    (hfse : (metricSetoidFun f).IsStronglyExtensional)
    (opStar : ∀ {H : CompSubset Y}, H.OpenMod →
      (CompSubset.preimage (metricSetoidFun f) hfse H).OpenMod)
    (hcoh : CompSubset.OpenMod.IsBallCoherent hfse opStar)
    (hconst : CompSubset.OpenMod.IsUniformBallConstant hfse opStar) :
    OpenModPair.pullback
        (isUniformContMod_unifModulusOfPullback f x₀ hfse opStar hconst).isStronglyExtensional
        (fun {_} opH ↦ opH.preimageUnif
          (isUniformContMod_unifModulusOfPullback f x₀ hfse opStar hconst)) =
      OpenModPair.pullback hfse opStar := by
  funext p
  rw [OpenModPair.pullback_def, OpenModPair.pullback_def]
  congr 1
  exact preimageUnif_unifModulusOfPullback x₀ hfse opStar hcoh hconst p.mod

end UniformConverseAndRoundTrip

/-- Counterexample showing `Ω_f` cannot be recovered from `Op_f^*` without an inhabited point
`x₀ : X`: on `X = Empty`, distinct moduli `Ω₁ ≠ Ω₂` induce identical pullbacks `preimageUnif`. -/
theorem not_ucont3_i_empty :
    let f : Empty → ℝ := Empty.elim
    let Ω₁ : PosReal → PosReal := fun _ ↦ ⟨1, zero_lt_one⟩
    let Ω₂ : PosReal → PosReal := fun _ ↦ ⟨2, two_pos⟩
    ∃ (hf₁ : IsUniformContMod f Ω₁) (hf₂ : IsUniformContMod f Ω₂),
      Ω₁ ≠ Ω₂ ∧
      (∀ (H : CompSubset ℝ) (opH : H.OpenMod), opH.preimageUnif hf₁ = opH.preimageUnif hf₂) ∧
      OpenModPair.pullback hf₁.isStronglyExtensional (fun {_} opH ↦ opH.preimageUnif hf₁) =
        OpenModPair.pullback hf₂.isStronglyExtensional (fun {_} opH ↦ opH.preimageUnif hf₂) := by
  let f : Empty → ℝ := Empty.elim
  let Ω₁ : PosReal → PosReal := fun _ ↦ ⟨1, zero_lt_one⟩
  let Ω₂ : PosReal → PosReal := fun _ ↦ ⟨2, two_pos⟩
  have hf₁ : IsUniformContMod f Ω₁ := fun _ x ↦ x.elim
  have hf₂ : IsUniformContMod f Ω₂ := fun _ x ↦ x.elim
  have hne : Ω₁ ≠ Ω₂ := fun heq ↦ by
    have hval := congrArg (fun (g : PosReal → PosReal) ↦ (g ⟨1, zero_lt_one⟩).1) heq
    norm_num [Ω₁, Ω₂] at hval
  have heqMod : ∀ (H : CompSubset ℝ) (opH : H.OpenMod),
      opH.preimageUnif hf₁ = opH.preimageUnif hf₂ := fun H opH ↦ by
    ext x; exact x.1.elim
  refine ⟨hf₁, hf₂, hne, heqMod, ?_⟩
  funext p
  rw [OpenModPair.pullback_def, OpenModPair.pullback_def]
  congr 1; exact heqMod p.subset p.mod

/-- Counterexample showing `preimageUnif_unifModulusOfPullback` fails without `IsBallCoherent`:
on `f = id : ℝ → ℝ` with `x₀ = 0`, `nonCoherentIdPullbackReal` is uniformly ball-constant yet
differs from the reconstructed uniform pullback at `topSubset ℝ`. -/
theorem not_preimageUnif_without_isBallCoherent_real :
    let hfse := (isPointwiseContMod_id ℝ).isStronglyExtensional
    ∃ (opStar : ∀ {H : CompSubset ℝ}, H.OpenMod →
        (CompSubset.preimage (metricSetoidFun (_root_.id : ℝ → ℝ)) hfse H).OpenMod)
      (hconst : CompSubset.OpenMod.IsUniformBallConstant hfse opStar),
      ¬ CompSubset.OpenMod.IsBallCoherent hfse opStar ∧
      unifModulusOfPullback (_root_.id : ℝ → ℝ) 0 hfse opStar = _root_.id ∧
      (CompSubset.OpenMod.topSubset ℝ).preimageUnif
          (isUniformContMod_unifModulusOfPullback (_root_.id : ℝ → ℝ) 0 hfse opStar hconst) ≠
        opStar (CompSubset.OpenMod.topSubset ℝ) := by
  intro hfse
  let opStar : ∀ {H : CompSubset ℝ}, H.OpenMod →
      (CompSubset.preimage (metricSetoidFun (_root_.id : ℝ → ℝ)) hfse H).OpenMod :=
    fun {_} opH ↦ nonCoherentIdPullbackReal opH
  have hconst : CompSubset.OpenMod.IsUniformBallConstant hfse opStar :=
    fun ε x x' ↦ (nonCoherentIdPullbackReal_metricBall x ε).trans
      (nonCoherentIdPullbackReal_metricBall x' ε).symm
  have hmod : unifModulusOfPullback (_root_.id : ℝ → ℝ) 0 hfse opStar = _root_.id := by
    funext ε
    apply Subtype.ext
    rw [val_unifModulusOfPullback_apply]
    exact nonCoherentIdPullbackReal_metricBall 0 ε
  have hne : (CompSubset.OpenMod.topSubset ℝ).preimageUnif
      (isUniformContMod_unifModulusOfPullback (_root_.id : ℝ → ℝ) 0 hfse opStar hconst) ≠
      opStar (CompSubset.OpenMod.topSubset ℝ) := by
    intro heq
    have hx0 : (0 : ℝ) ∈ (CompSubset.preimage (metricSetoidFun (_root_.id : ℝ → ℝ)) hfse
        (CompSubset.topSubset ℝ)).pos :=
      ExtSubset.mem_preimage_iff.mpr (ExtSubset.mem_univ (0 : ℝ))
    have hval := congrArg (fun op ↦ op ⟨0, hx0⟩) heq
    have hlhs : ((CompSubset.OpenMod.topSubset ℝ).preimageUnif
        (isUniformContMod_unifModulusOfPullback (_root_.id : ℝ → ℝ) 0 hfse opStar hconst))
        ⟨0, hx0⟩ = 1 :=
      congrArg (fun m ↦ (m ⟨1, zero_lt_one⟩).1) hmod
    have hrhs : opStar (CompSubset.OpenMod.topSubset ℝ) ⟨0, hx0⟩ = 1 / 2 :=
      nonCoherentIdPullbackReal_topSubset ⟨0, hx0⟩
    linarith [hval, hlhs, hrhs]
  refine ⟨opStar, hconst, fun hcoh ↦ ?_, hmod, hne⟩
  exact hne (preimageUnif_unifModulusOfPullback 0 hfse opStar hcoh hconst _)

/-- Counterexample showing `preimageUnif_unifModulusOfPullback` fails without
`IsUniformBallConstant`: for `f = id` on `ℝ` with `ω x ε := if x = 0 then ε / 2 else ε`,
`opStar` is ball-coherent yet fails `IsUniformBallConstant` and differs from the reconstructed
uniform pullback at `metricBall 1 1`. -/
theorem not_preimageUnif_without_isUniformBallConstant_real :
    let ω : ℝ → PosReal → PosReal := fun x ε ↦
      if x = 0 then ⟨ε.1 / 2, half_pos ε.2⟩ else ε
    have hf : IsPointwiseContMod (_root_.id : ℝ → ℝ) ω := fun x₀ ε x hx ↦ by
      refine lt_of_lt_of_le hx ?_
      dsimp [ω]; split_ifs <;> [linarith [ε.2]; exact le_rfl]
    let opStar : ∀ {H : CompSubset ℝ}, H.OpenMod →
        (CompSubset.preimage (metricSetoidFun (_root_.id : ℝ → ℝ))
          hf.isStronglyExtensional H).OpenMod :=
      fun {_} opH ↦ opH.preimage hf
    CompSubset.OpenMod.IsBallCoherent hf.isStronglyExtensional opStar ∧
      ¬ CompSubset.OpenMod.IsUniformBallConstant hf.isStronglyExtensional opStar ∧
      ∀ (hunif : IsUniformContMod (_root_.id : ℝ → ℝ)
          (unifModulusOfPullback (_root_.id : ℝ → ℝ) 0 hf.isStronglyExtensional opStar)),
        (CompSubset.OpenMod.metricBall (1 : ℝ) 1).preimageUnif hunif ≠
          opStar (CompSubset.OpenMod.metricBall (1 : ℝ) 1) := by
  classical
  let ω : ℝ → PosReal → PosReal := fun x ε ↦
    if x = 0 then ⟨ε.1 / 2, half_pos ε.2⟩ else ε
  have hf : IsPointwiseContMod (_root_.id : ℝ → ℝ) ω := fun x₀ ε x hx ↦ by
    refine lt_of_lt_of_le hx ?_
    dsimp [ω]; split_ifs <;> [linarith [ε.2]; exact le_rfl]
  let opStar : ∀ {H : CompSubset ℝ}, H.OpenMod →
      (CompSubset.preimage (metricSetoidFun (_root_.id : ℝ → ℝ))
        hf.isStronglyExtensional H).OpenMod :=
    fun {_} opH ↦ opH.preimage hf
  have hcoh : CompSubset.OpenMod.IsBallCoherent hf.isStronglyExtensional opStar :=
    CompSubset.OpenMod.isBallCoherent_preimage hf
  have hmp : modulusOfPullback (_root_.id : ℝ → ℝ) hf.isStronglyExtensional opStar = ω :=
    modulusOfPullback_preimage hf
  have hnconst : ¬ CompSubset.OpenMod.IsUniformBallConstant hf.isStronglyExtensional opStar := by
    intro hconst
    have h01 := hconst ⟨1, zero_lt_one⟩ 0 1
    change (modulusOfPullback (_root_.id : ℝ → ℝ) hf.isStronglyExtensional opStar 0
        ⟨1, zero_lt_one⟩).1 =
      (modulusOfPullback (_root_.id : ℝ → ℝ) hf.isStronglyExtensional opStar 1
        ⟨1, zero_lt_one⟩).1 at h01
    rw [hmp] at h01
    simp only [ω, ↓reduceIte, one_ne_zero] at h01
    norm_num at h01
  refine ⟨hcoh, hnconst, fun hunif heq ↦ ?_⟩
  have hx1 : (1 : ℝ) ∈ (CompSubset.preimage (metricSetoidFun (_root_.id : ℝ → ℝ))
      hf.isStronglyExtensional (CompSubset.metricBall (1 : ℝ) 1)).pos :=
    CompSubset.mem_preimage_self_metricBall hf.isStronglyExtensional 1 zero_lt_one
  have hval := congrArg (fun op ↦ op ⟨1, hx1⟩) heq
  have hlhs : (CompSubset.OpenMod.metricBall (1 : ℝ) 1).preimageUnif hunif ⟨1, hx1⟩ =
      (ω 0 ⟨1, zero_lt_one⟩).1 := by
    have hself := CompSubset.OpenMod.preimageUnif_metricBall_self hunif 1 ⟨1, zero_lt_one⟩
    change (CompSubset.OpenMod.metricBall (1 : ℝ) 1).preimageUnif hunif ⟨1, hx1⟩ =
      (modulusOfPullback (_root_.id : ℝ → ℝ) hf.isStronglyExtensional opStar 0
        ⟨1, zero_lt_one⟩).1 at hself
    rwa [hmp] at hself
  have hrhs : opStar (CompSubset.OpenMod.metricBall (1 : ℝ) 1) ⟨1, hx1⟩ =
      (ω 1 ⟨1, zero_lt_one⟩).1 := by
    have hm1 := val_modulusOfPullback_apply (_root_.id : ℝ → ℝ)
      hf.isStronglyExtensional opStar 1 ⟨1, zero_lt_one⟩
    rw [hmp] at hm1
    exact hm1.symm
  rw [hlhs, hrhs] at hval
  simp only [ω, ↓reduceIte, one_ne_zero] at hval
  norm_num at hval

/-! ### Concrete uniform continuity examples -/

/-- Every constant function `x ↦ y₀` is uniformly continuous with any modulus `Ω`. -/
theorem isUniformContMod_const (X : Type u) [MetricSpace X] {Y : Type v} [MetricSpace Y]
    (y₀ : Y) (Ω : PosReal → PosReal) :
    IsUniformContMod (fun _ : X ↦ y₀) Ω := by
  intro ε _ _ _
  simpa [dist_self] using ε.2

/-- Bundled constant map as a `UniformContFun X Y`. -/
def UniformContFun.const (X : Type u) [MetricSpace X] {Y : Type v} [MetricSpace Y]
    (y₀ : Y) (Ω : PosReal → PosReal) :
    UniformContFun X Y :=
  ⟨fun _ ↦ y₀, Ω, isUniformContMod_const X y₀ Ω⟩

section ConcreteUniformExamples

variable {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]

theorem UniformContFun.const_def (y₀ : Y) (Ω : PosReal → PosReal) (x : X) :
    UniformContFun.const X y₀ Ω x = y₀ := by rfl

@[simp, grind =] theorem UniformContFun.const_apply (y₀ : Y) (Ω : PosReal → PosReal) (x : X) :
    UniformContFun.const X y₀ Ω x = y₀ := by rfl

@[simp, grind =] theorem UniformContFun.const_mod (y₀ : Y) (Ω : PosReal → PosReal)
    (ε : PosReal) : (UniformContFun.const X y₀ Ω).mod ε = Ω ε := by rfl

/-- When `dist y y₀ < ε`, pulling back `B(y, ε)` along `const y₀` with `Ω = id` yields
`topSubset X` with constant modulus `ε - dist y y₀`. -/
theorem preimageUnif_const_metricBall (y y₀ : Y) {ε : ℝ} (hε : dist y y₀ < ε) :
    let hf := isUniformContMod_const X y₀ _root_.id
    let htop : CompSubset.preimage (metricSetoidFun (fun _ : X ↦ y₀)) hf.isStronglyExtensional
        (CompSubset.metricBall y ε) = CompSubset.topSubset X := by
      ext x
      · simp [CompSubset.pos_preimage, hε]
      · simp only [CompSubset.neg_preimage, ExtSubset.mem_preimage_iff, CompSubset.neg_metricBall,
          ExtSubset.mem_metricBallCompl_iff, metricSetoidFun_apply, CompSubset.neg_topSubset,
          mem_metricExtEmpty_iff, dist_self]
        exact ⟨fun h ↦ False.elim (not_lt_of_ge h hε), fun h ↦ False.elim (lt_irrefl 0 h)⟩
    ((CompSubset.OpenMod.metricBall y ε).preimageUnif hf).cast htop =
      CompSubset.OpenMod.topSubsetOfConst X (ε - dist y y₀) (sub_pos.mpr hε) := by
  intro hf htop
  apply CompSubset.OpenMod.ext_coe
  intro x
  rfl

/-- The point-distance map `x ↦ dist x x₀` is uniformly continuous with modulus `id`. -/
theorem isUniformContMod_dist_left (x₀ : X) :
    IsUniformContMod (fun x : X ↦ dist x x₀) _root_.id := by
  intro ε x x' hlt
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (abs_dist_sub_le x x' x₀) hlt

/-- Bundled point-distance map `x ↦ dist x x₀` as a `UniformContFun X ℝ`. -/
def UniformContFun.distPoint (x₀ : X) : UniformContFun X ℝ :=
  ⟨fun x ↦ dist x x₀, _root_.id, isUniformContMod_dist_left x₀⟩

theorem UniformContFun.distPoint_def (x₀ x : X) :
    UniformContFun.distPoint x₀ x = dist x x₀ := by rfl

@[simp, grind =] theorem UniformContFun.distPoint_apply (x₀ x : X) :
    UniformContFun.distPoint x₀ x = dist x x₀ := by rfl

@[simp, grind =] theorem UniformContFun.distPoint_mod (x₀ : X) (ε : PosReal) :
    (UniformContFun.distPoint x₀).mod ε = ε := by rfl

/-- Pullback of `OpenMod.metricBall r ε` along `x ↦ dist x x₀` evaluates to
`ε - |r - dist x x₀|`. -/
theorem preimageUnif_distPoint_metricBall (x₀ : X) (r ε : ℝ)
    (x : ↥(CompSubset.preimage (metricSetoidFun (fun x : X ↦ dist x x₀))
      (isUniformContMod_dist_left x₀).isStronglyExtensional
      (CompSubset.metricBall r ε)).pos) :
    (CompSubset.OpenMod.metricBall r ε).preimageUnif (isUniformContMod_dist_left x₀) x =
      ε - |r - dist x.1 x₀| := by
  change ε - dist r (dist x.1 x₀) = ε - |r - dist x.1 x₀|
  rw [Real.dist_eq]

/-- Nontrivial witness: pulling back `B(2, 1)` along `x ↦ dist x 0` on `ℝ` gives modulus `1 / 2`
at `3 / 2`. -/
theorem preimageUnif_distPoint_real_example :
    let hf := isUniformContMod_dist_left (0 : ℝ)
    have hx : (3 / 2 : ℝ) ∈ (CompSubset.preimage (metricSetoidFun (fun x : ℝ ↦ dist x 0))
        hf.isStronglyExtensional (CompSubset.metricBall 2 1)).pos := by
      rw [CompSubset.pos_preimage, ExtSubset.mem_preimage_iff, CompSubset.pos_metricBall,
        ExtSubset.mem_metricOpenBall_iff, metricSetoidFun_apply, Real.dist_eq, Real.dist_eq]
      norm_num
    (CompSubset.OpenMod.metricBall (2 : ℝ) 1).preimageUnif hf ⟨3 / 2, hx⟩ = 1 / 2 := by
  intro hf hx
  rw [preimageUnif_distPoint_metricBall (0 : ℝ) 2 1 ⟨3 / 2, hx⟩, Real.dist_eq]
  norm_num

/-- The distance map `x ↦ Metric.infDist x s` to a subset `s : Set X` is uniformly continuous
with modulus `id`. -/
theorem isUniformContMod_infDist (s : Set X) :
    IsUniformContMod (fun x : X ↦ Metric.infDist x s) _root_.id := by
  intro ε x x' hlt
  change dist x x' < ε.1 at hlt
  dsimp only
  rw [Real.dist_eq, abs_lt]
  have h1 : Metric.infDist x s ≤ Metric.infDist x' s + dist x x' :=
    Metric.infDist_le_infDist_add_dist
  have h2 : Metric.infDist x' s ≤ Metric.infDist x s + dist x' x :=
    Metric.infDist_le_infDist_add_dist
  rw [dist_comm x' x] at h2
  exact ⟨by linarith, by linarith⟩

/-- Bundled subset-distance map `x ↦ Metric.infDist x s` as a `UniformContFun X ℝ`. -/
noncomputable def UniformContFun.infDist (s : Set X) : UniformContFun X ℝ :=
  ⟨fun x ↦ Metric.infDist x s, _root_.id, isUniformContMod_infDist s⟩

theorem UniformContFun.infDist_def (s : Set X) (x : X) :
    UniformContFun.infDist s x = Metric.infDist x s := by rfl

@[simp, grind =] theorem UniformContFun.infDist_apply (s : Set X) (x : X) :
    UniformContFun.infDist s x = Metric.infDist x s := by rfl

@[simp, grind =] theorem UniformContFun.infDist_mod (s : Set X) (ε : PosReal) :
    (UniformContFun.infDist s).mod ε = ε := by rfl

/-- Pullback of `OpenMod.metricBall r ε` along `x ↦ Metric.infDist x s` evaluates to
`ε - |r - Metric.infDist x s|`. -/
theorem preimageUnif_infDist_metricBall (s : Set X) (r ε : ℝ)
    (x : ↥(CompSubset.preimage (metricSetoidFun (fun x : X ↦ Metric.infDist x s))
      (isUniformContMod_infDist s).isStronglyExtensional
      (CompSubset.metricBall r ε)).pos) :
    (CompSubset.OpenMod.metricBall r ε).preimageUnif (isUniformContMod_infDist s) x =
      ε - |r - Metric.infDist x.1 s| := by
  change ε - dist r (Metric.infDist x.1 s) = ε - |r - Metric.infDist x.1 s|
  rw [Real.dist_eq]

end ConcreteUniformExamples

end Papers.arxiv_2312_17095
