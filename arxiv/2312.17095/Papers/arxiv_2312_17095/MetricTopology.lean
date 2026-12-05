module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Iosif Petrakis, "Topologies of open complemented subsets", arXiv:2312.17095 (v1),
https://arxiv.org/abs/2312.17095. Original paper copyright (c) 2023 Iosif Petrakis, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2312_17095.ComplementedPoint

import Mathlib.Tactic.Linarith

/-!
# The Canonical `cs`-Topology Induced by a Metric

Formalization of Section 6 ("The canonical `cs`-topology induced by a metric", lines 2936–3243) of
Iosif Petrakis, "Topologies of open complemented subsets" (`arXiv:2312.17095v1`), covering:

* Constructive real order preliminaries and negation-of-inequality lemmas (`real_le_iff_not_gt`,
  `real_lt_or_gt_of_lt`, `real_not_lt_zero_and_lt_zero`, `real_not_lt_and_lt`,
  `real_not_lt_zero_or_lt_zero`, `real_not_lt_or_lt`).
* Metric empty subset and inequality-complement characterizations on `(X, metricIneq X)`, exterior
  balls `[d_x ≥ ε]` (`ExtSubset.metricBallCompl`), and complemented balls
  `B(x, ε) := ([d_x < ε], [d_x ≥ ε])` (`CompSubset.metricBall`) with canonical-point membership,
  inequality-complement identity `[d_x ≥ ε] = [d_x < ε]^{≠}`, `1`-tightness, and radius
  monotonicity.
* The canonical `cs`-topology `𝒯_d` (`CompSubset.IsMetricOpen`, `CompSubset.metricOpenColl`),
  moduli of openness (`CompSubset.IsOpenModulus`, `CompSubset.OpenMod`, `CompSubset.openModSet`),
  closure under `1_X`, `0_X`, binary intersections, binary unions, and arbitrary indexed or
  collection unions, canonical moduli (`OpenMod.topSubset`, `OpenMod.botSubset`, `OpenMod.inter`),
  and projection-based union moduli (`OpenMod.iUnionOfProj`).
* The set `B(X)` of complemented balls (`CompSubset.metricBallSet`), `B(X)`-moduli (base-moduli,
  `CompSubset.BaseModulus`), covering base-moduli (`BaseModulus.IsCovering`), the covering-inclusion
  criterion `(CI_G)` (`OpenMod.CoveringInclusion`, `OpenMod.isCovering_iff_coveringInclusion`), and
  covering criteria for intersections (`OpenMod.isCovering_inter_of_isOneTight`).
* Covering base-moduli for `1_X`, `0_X`, pairwise-disjoint discrete-indexed unions via Myhill's
  unique choice principle (`OpenMod.myhillUnion`, `OpenMod.isCovering_myhillUnion`), intersections
  and unions of two complemented balls (`CompSubset.isCovering_inter_metricBall`,
  `OpenMod.unionMetricBall`, `CompSubset.isCovering_unionMetricBall`), canonical complemented
  copoints (`OpenMod.canonCopoint`, `CompSubset.isCovering_canonCopoint`), and extension-based
  binary and indexed union moduli (`OpenMod.unionOfExt`, `OpenMod.iUnionOfExt`).

## Main declarations

* Real order helpers: `Papers.«arxiv-2312.17095».real_le_iff_not_gt`,
  `Papers.«arxiv-2312.17095».real_lt_or_gt_of_lt`,
  `Papers.«arxiv-2312.17095».real_not_lt_zero_and_lt_zero`,
  `Papers.«arxiv-2312.17095».real_not_lt_and_lt`,
  `Papers.«arxiv-2312.17095».real_not_lt_zero_or_lt_zero`,
  `Papers.«arxiv-2312.17095».real_not_lt_or_lt`.
* Complemented balls: `Papers.«arxiv-2312.17095».ExtSubset.metricBallCompl`,
  `Papers.«arxiv-2312.17095».ExtSubset.metricBallCompl_eq_ineqCompl`,
  `Papers.«arxiv-2312.17095».CompSubset.metricBall`,
  `Papers.«arxiv-2312.17095».CompSubset.canonPoint_le_metricBall`,
  `Papers.«arxiv-2312.17095».CompSubset.isOneTight_metricBall`,
  `Papers.«arxiv-2312.17095».CompSubset.metricBall_mono`.
* Canonical metric `cs`-topology and moduli of openness:
  `Papers.«arxiv-2312.17095».CompSubset.IsMetricOpen`,
  `Papers.«arxiv-2312.17095».CompSubset.metricOpenColl`,
  `Papers.«arxiv-2312.17095».CompSubset.IsOpenModulus`,
  `Papers.«arxiv-2312.17095».CompSubset.OpenMod`,
  `Papers.«arxiv-2312.17095».CompSubset.openModSet`,
  `Papers.«arxiv-2312.17095».CompSubset.isMetricOpen_topSubset`,
  `Papers.«arxiv-2312.17095».CompSubset.isMetricOpen_botSubset`,
  `Papers.«arxiv-2312.17095».CompSubset.IsMetricOpen.inter`,
  `Papers.«arxiv-2312.17095».CompSubset.IsMetricOpen.union`,
  `Papers.«arxiv-2312.17095».CompSubset.isMetricOpen_iUnion`,
  `Papers.«arxiv-2312.17095».CompSubset.isMetricOpen_sUnion`,
  `Papers.«arxiv-2312.17095».CompSubset.OpenMod.topSubset`,
  `Papers.«arxiv-2312.17095».CompSubset.OpenMod.botSubset`,
  `Papers.«arxiv-2312.17095».CompSubset.OpenMod.inter`,
  `Papers.«arxiv-2312.17095».CompSubset.OpenMod.iUnionOfProj`.
* Base-moduli and covering base-moduli:
  `Papers.«arxiv-2312.17095».CompSubset.metricBallSet`,
  `Papers.«arxiv-2312.17095».CompSubset.IsMetricBaseModulus`,
  `Papers.«arxiv-2312.17095».CompSubset.BaseModulus`,
  `Papers.«arxiv-2312.17095».CompSubset.BaseModulus.IsCovering`,
  `Papers.«arxiv-2312.17095».CompSubset.MetricTopologyBaseModulus`,
  `Papers.«arxiv-2312.17095».CompSubset.OpenMod.toBaseModulus`,
  `Papers.«arxiv-2312.17095».CompSubset.BaseModulus.toOpenMod`,
  `Papers.«arxiv-2312.17095».CompSubset.OpenMod.metricBall`,
  `Papers.«arxiv-2312.17095».CompSubset.isMetricOpen_metricBall`,
  `Papers.«arxiv-2312.17095».CompSubset.isCovering_metricBall`,
  `Papers.«arxiv-2312.17095».CompSubset.OpenMod.CoveringInclusion`,
  `Papers.«arxiv-2312.17095».CompSubset.OpenMod.isCovering_iff_coveringInclusion`,
  `Papers.«arxiv-2312.17095».CompSubset.OpenMod.isCovering_inter_of_isOneTight`.
* Covering constructions and union moduli:
  `Papers.«arxiv-2312.17095».CompSubset.isCovering_topSubset`,
  `Papers.«arxiv-2312.17095».CompSubset.isCovering_botSubset`,
  `Papers.«arxiv-2312.17095».CompSubset.OpenMod.myhillUnion`,
  `Papers.«arxiv-2312.17095».CompSubset.OpenMod.isCovering_myhillUnion`,
  `Papers.«arxiv-2312.17095».CompSubset.isCovering_inter_metricBall`,
  `Papers.«arxiv-2312.17095».CompSubset.OpenMod.unionMetricBall`,
  `Papers.«arxiv-2312.17095».CompSubset.isCovering_unionMetricBall`,
  `Papers.«arxiv-2312.17095».CompSubset.OpenMod.canonCopoint`,
  `Papers.«arxiv-2312.17095».CompSubset.isMetricOpen_canonCopoint`,
  `Papers.«arxiv-2312.17095».CompSubset.isCovering_canonCopoint`,
  `Papers.«arxiv-2312.17095».CompSubset.OpenMod.unionOfExt`,
  `Papers.«arxiv-2312.17095».CompSubset.OpenMod.isCovering_unionOfExt`,
  `Papers.«arxiv-2312.17095».CompSubset.OpenMod.iUnionOfExt`,
  `Papers.«arxiv-2312.17095».CompSubset.OpenMod.isCovering_iUnionOfExt`.
* Real characterizations and errata witnesses:
  `Papers.«arxiv-2312.17095».real_metricBall_eq_iff`,
  `Papers.«arxiv-2312.17095».CompSubset.OpenMod.equivCenteredBaseModulusReal`,
  `Papers.«arxiv-2312.17095».not_isOpenModulus_radius_of_baseModulus_real`,
  `Papers.«arxiv-2312.17095».not_unique_radius_metricBall_unitInterval`,
  `Papers.«arxiv-2312.17095».not_injective_toBaseModulus_unitInterval`,
  `Papers.«arxiv-2312.17095».exists_isMetricOpen_not_isOneTight_real`,
  `Papers.«arxiv-2312.17095».myhillUnion_int_balls_real`.

## Source correspondence

* `main.tex`, Section 6 (`\label{sec: csmetric}`, lines 2936–3243):
  Remark `\label{rem: order1}` (lines 2942–2945); metric empty subset and inequality-complement
  (lines 2949–2954); Definition `\label{def: ball}` (lines 2958–2965); Remark `\label{rem: ball1}`
  (lines 2968–2984); Definition `\label{def: canonicalcs}` (lines 2987–2998); Proposition
  `\label{prp: metric}` (lines 3001–3029); Remark `\label{rem: modmetric1}` and projection union
  moduli (lines 3032–3045); Definition `\label{def: dtop}` and base-modulus correspondence
  (lines 3047–3061); second Remark `\label{rem: ball1}` (lines 3062–3101); Remarks
  `\label{rem: expl1}` (lines 3106–3116) and `\label{rem: expl2}` (lines 3118–3125); Lemma
  `\label{lem: neglemma}` (lines 3132–3149); Proposition `\label{prp: basemodule1}`
  (lines 3151–3199); and Remark `\label{rem: modunionmetric}` with indexed extension
  (lines 3203–3240).

## Formalization notes

* In Proposition `\label{prp: metric}` (line 3002), the statement writes "closed under finite
  unions" whereas the proof (lines 3019–3024) proves closure under binary intersections
  `G ∩ H` (matching axiom `(cTop_2)` in Definition `\label{def: ctop}`, line 3621). Both binary
  intersections (`CompSubset.IsMetricOpen.inter`) and binary unions
  (`CompSubset.IsMetricOpen.union`) hold and are formalized here.
* In Definition `\label{def: dtop}` (line 3052), `\beta_{\mathbf{B}(x, \epsilon)}(y) \subseteq
  \mathbf{B}(x, \epsilon)` in the definition of a base-modulus for `\mathbf{G}` is a notation
  typo for `\beta_{\mathbf{G}}(y) \subseteq \mathbf{G}` (cf. Section 9, line 3974).
* After Definition `\label{def: dtop}` (line 3060), the remark states that a base-modulus
  `\beta_{\mathbf{G}} \colon G^1 \to \mathbf{B}(X)` defines a modulus of openness `\mathrm{op}_G`
  "by taking the radius of the corresponding complemented ball". Two subtleties arise:
  (1) Even on `X = ℝ` — where every complemented ball `B(x', ε')` with `ε' > 0` uniquely
  determines both `x'` and `ε'` (`real_metricBall_eq_iff`) — a base-modulus `β_G(y)` need not be
  centered at `y`: for `G = B(0, 1)`, the constant map `β(y) = B(0, 1)` is a covering base-modulus
  whose ball has unique radius `1`, yet the constant function `1` is not a modulus of openness for
  `B(0, 1)` (`not_isOpenModulus_radius_of_baseModulus_real`). Extracting the reduced radius
  `ε' - d(x', y)` from a representation `β_G(y) = B(x', ε')` yields a valid modulus of openness
  (`CompSubset.BaseModulus.toOpenMod`), establishing `Nonempty G.OpenMod ↔ Nonempty G.BaseModulus`.
  (2) On bounded metric spaces such as `[0, 1]`, distinct positive radii can produce the same
  complemented ball (`B(0, 2) = B(0, 3)`, `not_unique_radius_metricBall_unitInterval`), so
  `OpenMod.toBaseModulus` need not be injective (`not_injective_toBaseModulus_unitInterval`); on
  `ℝ`, `OpenMod G` is in canonical bijection with centered base-moduli
  (`CompSubset.OpenMod.equivCenteredBaseModulusReal`).
* In the proof of Proposition `\label{prp: basemodule1}`(iv) (lines 3187, 3188, 3190), the negative
  part `(B(x, ε) ∪ B(y, δ))⁰ = [d_x ≥ ε] ∩ [d_y ≥ δ]` is written as `[d_x < ε] ∩ [d_y < δ]`; the
  proposition statement itself (lines 3166–3169) and the concluding step of the proof (line 3193)
  are unaffected.
-/

@[expose] public section

namespace Papers.arxiv_2312_17095

open scoped Papers.arxiv_2312_17095

universe u v

/-! ### Real order preliminaries (`rem: order1`, `lem: neglemma`) -/

/-- For real numbers `a` and `b`, `b ≤ a` is equivalent to `¬ (a < b)`. -/
theorem real_le_iff_not_gt (a b : ℝ) : b ≤ a ↔ ¬ a < b := not_lt.symm

/-- Constructive cotransitivity (trichotomy) of `<` on `ℝ`: if `a < b`, then for every `c : ℝ`,
either `c < b` or `a < c`. -/
theorem real_lt_or_gt_of_lt {a b : ℝ} (hab : a < b) (c : ℝ) : c < b ∨ a < c :=
  if hcb : c < b then Or.inl hcb else Or.inr (lt_of_lt_of_le hab (not_lt.mp hcb))

/-- If `¬ (x < 0 ∧ y < 0)` in `ℝ`, then `0 ≤ x ∨ 0 ≤ y`. -/
theorem real_not_lt_zero_and_lt_zero {x y : ℝ} (h : ¬ (x < 0 ∧ y < 0)) : 0 ≤ x ∨ 0 ≤ y :=
  le_max_iff.mp (not_lt.mp fun hmax ↦ h (max_lt_iff.mp hmax))

/-- If `¬ (x < y ∧ x' < y')` in `ℝ`, then `y ≤ x ∨ y' ≤ x'`. -/
theorem real_not_lt_and_lt {x x' y y' : ℝ} (h : ¬ (x < y ∧ x' < y')) : y ≤ x ∨ y' ≤ x' :=
  (real_not_lt_zero_and_lt_zero (x := x - y) (y := x' - y')
    (fun ⟨h1, h2⟩ ↦ h ⟨sub_lt_zero.mp h1, sub_lt_zero.mp h2⟩)).imp sub_nonneg.mp sub_nonneg.mp

/-- If `¬ (x < 0 ∨ y < 0)` in `ℝ`, then `0 ≤ x ∧ 0 ≤ y`. -/
theorem real_not_lt_zero_or_lt_zero {x y : ℝ} (h : ¬ (x < 0 ∨ y < 0)) : 0 ≤ x ∧ 0 ≤ y :=
  ⟨not_lt.mp fun hx ↦ h (Or.inl hx), not_lt.mp fun hy ↦ h (Or.inr hy)⟩

/-- If `¬ (x < y ∨ x' < y')` in `ℝ`, then `y ≤ x ∧ y' ≤ x'`. -/
theorem real_not_lt_or_lt {x x' y y' : ℝ} (h : ¬ (x < y ∨ x' < y')) : y ≤ x ∧ y' ≤ x' := by
  have h0 := real_not_lt_zero_or_lt_zero (x := x - y) (y := x' - y')
    (fun hsub ↦ h (hsub.imp sub_lt_zero.mp sub_lt_zero.mp))
  exact ⟨sub_nonneg.mp h0.1, sub_nonneg.mp h0.2⟩

/-! ### Metric inequality instances and subset characterizations -/

/-- Symmetry of the canonical metric inequality `metricIneq X`. -/
theorem isSymmIneq_metricIneq (X : Type u) [MetricSpace X] : @IsSymmIneq X (metricIneq X) :=
  (isApartness_metricIneq X).toIsSymmIneq

/-- Cotransitivity of the canonical metric inequality `metricIneq X`. -/
theorem isCotransIneq_metricIneq (X : Type u) [MetricSpace X] : @IsCotransIneq X (metricIneq X) :=
  (isApartness_metricIneq X).toIsCotransIneq

attribute [local instance 100] metricIneq isExtIneq_metricIneq isTightIneq_metricIneq
  isApartness_metricIneq isSymmIneq_metricIneq isCotransIneq_metricIneq

section MetricSubsets

variable {X : Type u} [MetricSpace X]

@[grind =] theorem metricIneq_equiv_iff (x y : X) :
    @HasEquiv.Equiv X (@instHasEquivOfSetoid X (metricIneq X).toSetoid) x y ↔ x = y := Iff.rfl

/-- Characterization of `∅_{(X, d)}`: `y ∈ ∅_{(X, d)} ↔ 0 < dist y y`. -/
theorem mem_metricExtEmpty_iff (y : X) : y ∈ ExtSubset.extEmpty X ↔ 0 < dist y y := Iff.rfl

/-- Characterization of `A^{≠_{(X, d)}}`: `x ∈ A^{≠_{(X, d)}} ↔ ∀ a ∈ A, 0 < dist x a`. -/
theorem mem_metricIneqCompl_iff (A : ExtSubset X) (x : X) :
    x ∈ A.ineqCompl ↔ ∀ a ∈ A, 0 < dist x a := Iff.rfl

@[simp, grind =] theorem ExtSubset.mem_metricOpenBall_iff {x y : X} {ε : ℝ} :
    y ∈ ExtSubset.metricOpenBall x ε ↔ dist x y < ε :=
  ExtSubset.metricOpenBall_def x ε y

/-- Monotonicity of open metric balls `[d_x < ε]` in the radius `ε`. -/
theorem ExtSubset.metricOpenBall_mono (x : X) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    ExtSubset.metricOpenBall x ε₁ ≤ ExtSubset.metricOpenBall x ε₂ :=
  fun _ hy ↦ lt_of_lt_of_le (ExtSubset.mem_metricOpenBall_iff.mp hy) hε

/-- On a metric space `(X, d)`, canonical complemented points are injective (`x = y`). -/
theorem CompSubset.metricCanonPoint_injective {x y : X}
    (h : CompSubset.canonPoint x = CompSubset.canonPoint y) : x = y := by
  have hx : x ∈ (CompSubset.canonPoint y).pos := by
    rw [← congrArg CompSubset.pos h, CompSubset.pos_canonPoint]
    exact ExtSubset.mem_singleton_self x
  rwa [CompSubset.pos_canonPoint, ExtSubset.mem_singleton_iff] at hx

@[simp, grind =] theorem CompSubset.metricCanonPoint_eq_iff {x y : X} :
    CompSubset.canonPoint x = CompSubset.canonPoint y ↔ x = y :=
  ⟨CompSubset.metricCanonPoint_injective, fun h ↦ h ▸ rfl⟩

end MetricSubsets

/-! ### Complemented metric balls (`def: ball`, first `rem: ball1`) -/

/-- Exterior `[d_x ≥ ε] := {y : X | ε ≤ dist x y}` of the open ball around `x` in a metric space,
bundled as an extensional subset with respect to `metricIneq X`. -/
def ExtSubset.metricBallCompl {X : Type u} [MetricSpace X] (x : X) (ε : ℝ) : ExtSubset X where
  carrier := {y : X | ε ≤ dist x y}
  isExt' hxy hy := hxy ▸ hy

theorem ExtSubset.metricBallCompl_def {X : Type u} [MetricSpace X] (x : X) (ε : ℝ) (y : X) :
    y ∈ ExtSubset.metricBallCompl x ε ↔ ε ≤ dist x y := Iff.rfl

@[simp, grind =] theorem ExtSubset.mem_metricBallCompl_iff {X : Type u} [MetricSpace X]
    {x y : X} {ε : ℝ} : y ∈ ExtSubset.metricBallCompl x ε ↔ ε ≤ dist x y := Iff.rfl

/-- Antitonicity of `[d_x ≥ ε]` in the radius `ε`: `ε₁ ≤ ε₂ → [d_x ≥ ε₂] ≤ [d_x ≥ ε₁]`. -/
theorem ExtSubset.metricBallCompl_anti {X : Type u} [MetricSpace X] (x : X) {ε₁ ε₂ : ℝ}
    (hε : ε₁ ≤ ε₂) : ExtSubset.metricBallCompl x ε₂ ≤ ExtSubset.metricBallCompl x ε₁ :=
  fun _ hy ↦ le_trans hε (ExtSubset.mem_metricBallCompl_iff.mp hy)

/-- Positive disjointness `[d_x < ε] ≬ [d_x ≥ ε]` with respect to `metricIneq X`. -/
theorem ExtSubset.disj_metricOpenBall_metricBallCompl {X : Type u} [MetricSpace X]
    (x : X) (ε : ℝ) : (ExtSubset.metricOpenBall x ε).Disj (ExtSubset.metricBallCompl x ε) := by
  intro x' hx' x'' hx''
  rw [ExtSubset.mem_metricOpenBall_iff] at hx'
  rw [ExtSubset.mem_metricBallCompl_iff] at hx''
  rw [metricIneq_ineq_def]
  have htri : dist x x'' ≤ dist x x' + dist x' x'' := dist_triangle x x' x''
  linarith

/-- For every `x : X` and `ε : ℝ`, `[d_x ≥ ε]` equals `[d_x < ε]^{≠_{(X, d)}}`. -/
theorem ExtSubset.metricBallCompl_eq_ineqCompl {X : Type u} [MetricSpace X] (x : X) (ε : ℝ) :
    ExtSubset.metricBallCompl x ε = (ExtSubset.metricOpenBall x ε).ineqCompl := by
  ext y
  rw [ExtSubset.mem_metricBallCompl_iff, ExtSubset.mem_ineqCompl_iff]
  refine ⟨fun hy z hz ↦ (ExtSubset.disj_metricOpenBall_metricBallCompl x ε).symm y hy z hz,
    fun hy ↦ not_lt.mp fun hlt ↦ ?_⟩
  have hyy : 0 < dist y y :=
    (metricIneq_ineq_def X y y).mp (hy y (ExtSubset.mem_metricOpenBall_iff.mpr hlt))
  simp at hyy

namespace CompSubset

section MetricBall

variable {X : Type u} [MetricSpace X]

/-- The `ε`-complemented ball `B(x, ε) := ([d_x < ε], [d_x ≥ ε])` around `x` in a metric space. -/
def metricBall (x : X) (ε : ℝ) : CompSubset X where
  pos := ExtSubset.metricOpenBall x ε
  neg := ExtSubset.metricBallCompl x ε
  disj := ExtSubset.disj_metricOpenBall_metricBallCompl x ε

theorem metricBall_def (x : X) (ε : ℝ) :
    metricBall x ε = ⟨ExtSubset.metricOpenBall x ε, ExtSubset.metricBallCompl x ε,
      ExtSubset.disj_metricOpenBall_metricBallCompl x ε⟩ := rfl

@[simp, grind =] theorem pos_metricBall (x : X) (ε : ℝ) :
    (metricBall x ε).pos = ExtSubset.metricOpenBall x ε := rfl
@[simp, grind =] theorem neg_metricBall (x : X) (ε : ℝ) :
    (metricBall x ε).neg = ExtSubset.metricBallCompl x ε := rfl
@[grind =] theorem mem_pos_metricBall_iff {x y : X} {ε : ℝ} :
    y ∈ (metricBall x ε).pos ↔ dist x y < ε := Iff.rfl
@[grind =] theorem mem_neg_metricBall_iff {x y : X} {ε : ℝ} :
    y ∈ (metricBall x ε).neg ↔ ε ≤ dist x y := Iff.rfl

/-- Every complemented ball `B(x, ε)` coincides with `(metricOpenBall x ε).toCompSubset`. -/
theorem metricBall_eq_toCompSubset (x : X) (ε : ℝ) :
    metricBall x ε = (ExtSubset.metricOpenBall x ε).toCompSubset :=
  CompSubset.ext rfl (ExtSubset.metricBallCompl_eq_ineqCompl x ε)

/-- Canonical-point membership characterization: `canonPoint x ≤ metricBall x ε ↔ 0 < ε`. -/
@[grind =] theorem canonPoint_le_metricBall_iff (x : X) (ε : ℝ) :
    canonPoint x ≤ metricBall x ε ↔ 0 < ε := by
  rw [canonPoint_le_iff, pos_metricBall, ExtSubset.mem_metricOpenBall_iff, dist_self]

/-- For `0 < ε`, the canonical complemented point `canonPoint x` belongs to `metricBall x ε`. -/
theorem canonPoint_le_metricBall (x : X) {ε : ℝ} (hε : 0 < ε) : canonPoint x ≤ metricBall x ε :=
  (canonPoint_le_metricBall_iff x ε).mpr hε

/-- Every complemented ball `B(x, ε)` is `1`-tight. -/
theorem isOneTight_metricBall (x : X) (ε : ℝ) : (metricBall x ε).IsOneTight := by
  intro y hy
  rw [pos_metricBall, ExtSubset.mem_metricOpenBall_iff] at hy
  exact ExtSubset.mem_metricBallCompl_iff.mpr (not_lt.mp hy)

/-- Radius monotonicity of complemented balls: `ε₁ ≤ ε₂ → metricBall x ε₁ ≤ metricBall x ε₂`. -/
theorem metricBall_mono (x : X) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    metricBall x ε₁ ≤ metricBall x ε₂ :=
  ⟨ExtSubset.metricOpenBall_mono x hε, ExtSubset.metricBallCompl_anti x hε⟩

end MetricBall

/-! ### The canonical `cs`-topology and moduli of openness (`def: canonicalcs`) -/

section CanonicalTopology

variable {X : Type u} [MetricSpace X]

/-- A complemented subset `G` of a metric space `X` is `𝒯_d`-open (`T_d(G)`) if every `x ∈ G¹`
admits `ε > 0` with `B(x, ε) ≤ G`. -/
def IsMetricOpen (G : CompSubset X) : Prop :=
  ∀ x ∈ G.pos, ∃ ε : ℝ, 0 < ε ∧ metricBall x ε ≤ G

theorem isMetricOpen_def (G : CompSubset X) :
    G.IsMetricOpen ↔ ∀ x ∈ G.pos, ∃ ε : ℝ, 0 < ε ∧ metricBall x ε ≤ G := Iff.rfl

/-- Componentwise characterization of `T_d(G)`: for every `x ∈ G¹` there exists `ε > 0` with
`[d_x < ε] ≤ G¹` and `G⁰ ≤ [d_x ≥ ε]`. -/
theorem isMetricOpen_iff_pos_neg (G : CompSubset X) :
    G.IsMetricOpen ↔ ∀ x ∈ G.pos, ∃ ε : ℝ, 0 < ε ∧
      ExtSubset.metricOpenBall x ε ≤ G.pos ∧ G.neg ≤ ExtSubset.metricBallCompl x ε := by
  simp only [IsMetricOpen, le_iff, pos_metricBall, neg_metricBall]

/-- Equivalence between quantification over `cPoint(G)` and quantification over `G¹` in `T_d(G)`. -/
theorem isMetricOpen_iff_canonPointIn (G : CompSubset X) :
    G.IsMetricOpen ↔
      ∀ p ∈ CanonPointIn G, ∃ x : X, p = canonPoint x ∧ ∃ ε : ℝ, 0 < ε ∧ metricBall x ε ≤ G := by
  refine ⟨fun hG p ⟨x, hxG, h⟩ ↦ ⟨x, h, hG x hxG⟩, fun hG x hxG ↦ ?_⟩
  rcases hG (canonPoint x) ⟨x, hxG, rfl⟩ with ⟨x', hx', ε, hε, hle⟩
  exact ⟨ε, hε, (metricCanonPoint_injective hx') ▸ hle⟩

/-- `IsMetricOpen` is an extensional property on `CompSubset X`. -/
theorem isExtProp_isMetricOpen : IsExtProp (IsMetricOpen (X := X)) := by
  intro G H hGH hG; rw [equiv_iff_eq] at hGH; exact hGH ▸ hG

end CanonicalTopology

/-- The canonical `cs`-topology `𝒯_d := {G ∈ E^Disj(X) | T_d(G)}` on a metric space `X`. -/
def metricOpenColl (X : Type u) [MetricSpace X] : ExtSubset (CompSubset X) :=
  ExtSubset.ofPred IsMetricOpen isExtProp_isMetricOpen

theorem metricOpenColl_def (X : Type u) [MetricSpace X] (G : CompSubset X) :
    G ∈ metricOpenColl X ↔ G.IsMetricOpen := Iff.rfl

@[simp, grind =] theorem mem_metricOpenColl_iff {X : Type u} [MetricSpace X] {G : CompSubset X} :
    G ∈ metricOpenColl X ↔ G.IsMetricOpen := Iff.rfl

section OpenModuli

variable {X : Type u} [MetricSpace X]

/-- Predicate that `op : ↥G.pos → ℝ` is a modulus of openness for `G`: `∀ x ∈ G¹, 0 < op(x)` and
`B(x, op(x)) ≤ G`. -/
def IsOpenModulus (G : CompSubset X) (op : ↥G.pos → ℝ) : Prop :=
  ∀ x : ↥G.pos, 0 < op x ∧ metricBall x.1 (op x) ≤ G

theorem isOpenModulus_def (G : CompSubset X) (op : ↥G.pos → ℝ) :
    G.IsOpenModulus op ↔ ∀ x : ↥G.pos, 0 < op x ∧ metricBall x.1 (op x) ≤ G := Iff.rfl

/-- Equivalence between canonical-point quantification and `G¹`-quantification in
`IsOpenModulus`. -/
theorem isOpenModulus_iff_canonPointIn (G : CompSubset X) {op : ↥G.pos → ℝ}
    (hpos : ∀ x : ↥G.pos, 0 < op x) :
    G.IsOpenModulus op ↔
      ∀ (x : X) (hx : canonPoint x ∈ CanonPointIn G),
        metricBall x (op ⟨x, canonPoint_le_iff.mp
          ((mem_CanonPointIn_iff_mem_and_le.mp hx).2)⟩) ≤ G :=
  ⟨fun hop x hx ↦ (hop ⟨x, canonPoint_le_iff.mp (mem_CanonPointIn_iff_mem_and_le.mp hx).2⟩).2,
   fun hop ⟨x, hx⟩ ↦ ⟨hpos ⟨x, hx⟩, hop x ⟨x, hx, rfl⟩⟩⟩

/-- Bundled modulus of openness `op_G : G¹ → (0, +∞)` for a complemented subset `G`. -/
@[ext]
structure OpenMod (G : CompSubset X) where
  /-- The underlying radius assignment `G¹ → ℝ`. -/
  toFun : ↥G.pos → ℝ
  /-- Strict positivity `0 < op_G(x)` for every `x ∈ G¹`. -/
  pos : ∀ x : ↥G.pos, 0 < toFun x
  /-- Ball inclusion `B(x, op_G(x)) ≤ G` for every `x ∈ G¹`. -/
  ball_le : ∀ x : ↥G.pos, metricBall x.1 (toFun x) ≤ G

namespace OpenMod

/-- `FunLike` coercion from `OpenMod G` to `↥G.pos → ℝ`. -/
instance instFunLike {G : CompSubset X} : FunLike G.OpenMod ↥G.pos ℝ where
  coe := OpenMod.toFun
  coe_injective φ ψ h := by cases φ; cases ψ; cases h; rfl

@[simp, grind =] theorem coe_mk {G : CompSubset X} (f : ↥G.pos → ℝ) (hpos : ∀ x, 0 < f x)
    (hball : ∀ x, metricBall x.1 (f x) ≤ G) (x : ↥G.pos) :
    (OpenMod.mk f hpos hball : G.OpenMod) x = f x := rfl

/-- Strict positivity of `op x` via the `FunLike` coercion. -/
theorem coe_pos {G : CompSubset X} (op : G.OpenMod) (x : ↥G.pos) : 0 < op x := op.pos x

/-- Pointwise equality setoid on `OpenMod G`, matching equality in `𝔽(G¹, (0, +∞))`. -/
instance instSetoid {G : CompSubset X} : Setoid G.OpenMod where
  r φ ψ := ∀ x : ↥G.pos, φ x = ψ x
  iseqv := ⟨fun _ _ ↦ rfl, fun h x ↦ (h x).symm, fun h1 h2 x ↦ (h1 x).trans (h2 x)⟩

theorem equiv_def {G : CompSubset X} (φ ψ : G.OpenMod) : (φ ≈ ψ) ↔ ∀ x : ↥G.pos, φ x = ψ x :=
  Iff.rfl

@[simp, grind =] theorem equiv_iff_eq {G : CompSubset X} (φ ψ : G.OpenMod) : (φ ≈ ψ) ↔ φ = ψ :=
  ⟨fun h ↦ OpenMod.ext (funext h), fun h ↦ h ▸ fun _ ↦ rfl⟩

/-- Every `OpenMod G` satisfies `G.IsOpenModulus`. -/
theorem isOpenModulus {G : CompSubset X} (op : G.OpenMod) : G.IsOpenModulus op :=
  fun x ↦ ⟨op.pos x, op.ball_le x⟩

/-- Any complemented subset admitting a modulus of openness is `𝒯_d`-open. -/
theorem isMetricOpen {G : CompSubset X} (op : G.OpenMod) : G.IsMetricOpen :=
  fun x hx ↦ ⟨op ⟨x, hx⟩, op.pos ⟨x, hx⟩, op.ball_le ⟨x, hx⟩⟩

/-- Transport a modulus of openness along an equality `G = H` of complemented subsets. -/
def cast {G H : CompSubset X} (h : G = H) (op : G.OpenMod) : H.OpenMod where
  toFun x := op ⟨x.1, h ▸ x.2⟩
  pos x := by cases h; exact op.pos x
  ball_le x := by cases h; exact op.ball_le x

theorem cast_def {G H : CompSubset X} (h : G = H) (op : G.OpenMod) (x : ↥H.pos) :
    op.cast h x = op ⟨x.1, h ▸ x.2⟩ := rfl
@[simp, grind =] theorem cast_apply {G H : CompSubset X} (h : G = H) (op : G.OpenMod) (x : ↥H.pos) :
    op.cast h x = op ⟨x.1, h ▸ x.2⟩ := rfl
@[simp, grind =] theorem cast_rfl {G : CompSubset X} (op : G.OpenMod) : op.cast rfl = op := rfl

/-- Extensionality requirement for an indexed family of moduli of openness: equivalent indices
`i ≈ j` assign equal radii on `(G i)¹ = (G j)¹`. -/
def IsFamilyExt {I : Type v} [Setoid I] {G : SetoidFun I (CompSubset X)}
    (op : ∀ i : I, (G i).OpenMod) : Prop :=
  ∀ ⦃i j : I⦄, i ≈ j → ∀ (x : X) (hxi : x ∈ (G i).pos) (hxj : x ∈ (G j).pos),
    op i ⟨x, hxi⟩ = op j ⟨x, hxj⟩

theorem isFamilyExt_def {I : Type v} [Setoid I] {G : SetoidFun I (CompSubset X)}
    (op : ∀ i : I, (G i).OpenMod) :
    IsFamilyExt op ↔
      ∀ ⦃i j : I⦄, i ≈ j → ∀ (x : X) (hxi : x ∈ (G i).pos) (hxj : x ∈ (G j).pos),
        op i ⟨x, hxi⟩ = op j ⟨x, hxj⟩ := Iff.rfl

/-- Over an equality setoid `Ineq.ofEq I`, any indexed family of moduli satisfies `IsFamilyExt`. -/
theorem isFamilyExt_ofEq {I : Type v}
    {G : @SetoidFun I (CompSubset X) (Ineq.ofEq I).toSetoid inferInstance}
    (op : ∀ i : I, (G i).OpenMod) :
    @IsFamilyExt X _ I (Ineq.ofEq I).toSetoid G op :=
  fun {_ _} hij _ _ _ ↦ by cases hij; rfl

private lemma app_coll_congr {A B : CompSubset X} (h : A = B) (hA : A.IsMetricOpen)
    (hB : B.IsMetricOpen) (op : ∀ H : ↥(metricOpenColl X), H.1.OpenMod)
    (x : X) (hxA : x ∈ A.pos) (hxB : x ∈ B.pos) :
    op ⟨A, mem_metricOpenColl_iff.mpr hA⟩ ⟨x, hxA⟩ =
      op ⟨B, mem_metricOpenColl_iff.mpr hB⟩ ⟨x, hxB⟩ := by
  cases h; rfl

/-- Any modulus assignment `op : ∀ G : ↥(metricOpenColl X), G.1.OpenMod` on `𝒯_d` induces an
extensional family of moduli along a `SetoidFun` family of open complemented subsets. -/
theorem isFamilyExt_of_coll {I : Type v} [Setoid I] {G : SetoidFun I (CompSubset X)}
    (hopen : ∀ i : I, (G i).IsMetricOpen) (op : ∀ H : ↥(metricOpenColl X), H.1.OpenMod) :
    IsFamilyExt (fun i ↦ op ⟨G i, mem_metricOpenColl_iff.mpr (hopen i)⟩) :=
  fun {i j} hij x hxi hxj ↦
    app_coll_congr ((CompSubset.equiv_iff_eq _ _).mp (G.map_equiv hij))
      (hopen i) (hopen j) op x hxi hxj

/-- View an `OpenMod G` as a `SetoidFun ↥G.pos {r : ℝ // 0 < r}` into `(0, +∞)`. -/
def toPosSetoidFun {G : CompSubset X} (op : G.OpenMod) :
    SetoidFun ↥G.pos {r : ℝ // 0 < r} where
  toFun x := ⟨op x, op.pos x⟩
  map_equiv hxy := by have heq := Subtype.ext hxy; subst heq; rfl

theorem toPosSetoidFun_def {G : CompSubset X} (op : G.OpenMod) (x : ↥G.pos) :
    (op.toPosSetoidFun x : ℝ) = op x := rfl
@[simp, grind =] theorem val_toPosSetoidFun_apply {G : CompSubset X} (op : G.OpenMod) (x : ↥G.pos) :
    (op.toPosSetoidFun x : ℝ) = op x := rfl

end OpenMod

/-- Under standard Lean axioms, `G` is `𝒯_d`-open if and only if `G.OpenMod` is nonempty. -/
theorem isMetricOpen_iff_nonempty_openMod (G : CompSubset X) :
    G.IsMetricOpen ↔ Nonempty G.OpenMod := by
  refine ⟨fun hG ↦ ?_, fun ⟨op⟩ ↦ op.isMetricOpen⟩
  classical
  exact ⟨⟨fun x ↦ Classical.choose (hG x.1 x.2),
    fun x ↦ (Classical.choose_spec (hG x.1 x.2)).1,
    fun x ↦ (Classical.choose_spec (hG x.1 x.2)).2⟩⟩

/-- The extensional set `Mod(G) ⊆ 𝔽(G¹, (0, +∞))` of moduli of openness for `G`. -/
def openModSet (G : CompSubset X) : ExtSubset (SetoidFun ↥G.pos {r : ℝ // 0 < r}) where
  carrier := {φ | ∀ x : ↥G.pos, metricBall x.1 (φ x).1 ≤ G}
  isExt' {φ ψ} hφψ hφ x := by
    have heq : (φ x : ℝ) = (ψ x : ℝ) := hφψ x
    rw [← heq]; exact hφ x

theorem openModSet_def (G : CompSubset X) (φ : SetoidFun ↥G.pos {r : ℝ // 0 < r}) :
    φ ∈ G.openModSet ↔ ∀ x : ↥G.pos, metricBall x.1 (φ x).1 ≤ G := Iff.rfl
@[simp, grind =] theorem mem_openModSet_iff {G : CompSubset X}
    {φ : SetoidFun ↥G.pos {r : ℝ // 0 < r}} :
    φ ∈ G.openModSet ↔ ∀ x : ↥G.pos, metricBall x.1 (φ x).1 ≤ G := Iff.rfl

/-- Canonical equivalence between bundled `G.OpenMod` and `↥G.openModSet`. -/
def OpenMod.equivOpenModSet (G : CompSubset X) : G.OpenMod ≃ ↥G.openModSet where
  toFun op := ⟨op.toPosSetoidFun, fun x ↦ op.ball_le x⟩
  invFun φ := ⟨fun x ↦ (φ.1 x).1, fun x ↦ (φ.1 x).2, φ.2⟩
  left_inv op := OpenMod.ext (funext fun _ ↦ rfl)
  right_inv φ := by apply Subtype.ext; ext x; rfl

@[simp, grind =] theorem OpenMod.equivOpenModSet_apply_val {G : CompSubset X} (op : G.OpenMod)
    (x : ↥G.pos) : (((OpenMod.equivOpenModSet G op).1 x) : ℝ) = op x := rfl
@[simp, grind =] theorem OpenMod.equivOpenModSet_symm_apply {G : CompSubset X}
    (φ : ↥G.openModSet) (x : ↥G.pos) : (OpenMod.equivOpenModSet G).symm φ x = (φ.1 x).1 := rfl

end OpenModuli

/-! ### Closure properties of `𝒯_d` and canonical moduli (`prp: metric`, `rem: modmetric1`) -/

/-- Any positive constant `c > 0` defines a modulus of openness for `topSubset X = (X, ∅_X)`. -/
def OpenMod.topSubsetOfConst (X : Type u) [MetricSpace X] (c : ℝ) (hc : 0 < c) :
    (CompSubset.topSubset X).OpenMod where
  toFun _ := c
  pos _ := hc
  ball_le _ := ⟨ExtSubset.le_univ _, ExtSubset.extEmpty_le _⟩

theorem OpenMod.topSubsetOfConst_def (X : Type u) [MetricSpace X] (c : ℝ) (hc : 0 < c)
    (x : ↥(CompSubset.topSubset X).pos) : OpenMod.topSubsetOfConst X c hc x = c := rfl

@[simp, grind =] theorem OpenMod.topSubsetOfConst_apply {X : Type u} [MetricSpace X]
    (c : ℝ) (hc : 0 < c) (x : ↥(ExtSubset.univ X)) :
    @DFunLike.coe (CompSubset.topSubset X).OpenMod (↥(ExtSubset.univ X)) (fun _ ↦ ℝ)
      OpenMod.instFunLike (OpenMod.topSubsetOfConst X c hc) x = c := rfl

/-- The canonical modulus of openness `op_{(X, ∅_X)} := 1` for `topSubset X = (X, ∅_X)`. -/
def OpenMod.topSubset (X : Type u) [MetricSpace X] : (CompSubset.topSubset X).OpenMod :=
  OpenMod.topSubsetOfConst X 1 zero_lt_one

theorem OpenMod.topSubset_def (X : Type u) [MetricSpace X]
    (x : ↥(CompSubset.topSubset X).pos) : OpenMod.topSubset X x = 1 := rfl

@[simp, grind =] theorem OpenMod.topSubset_apply {X : Type u} [MetricSpace X]
    (x : ↥(ExtSubset.univ X)) :
    @DFunLike.coe (CompSubset.topSubset X).OpenMod (↥(ExtSubset.univ X)) (fun _ ↦ ℝ)
      OpenMod.instFunLike (OpenMod.topSubset X) x = 1 := rfl

/-- The top complemented subset `(X, ∅_X)` is `𝒯_d`-open. -/
theorem isMetricOpen_topSubset (X : Type u) [MetricSpace X] :
    (CompSubset.topSubset X).IsMetricOpen :=
  (OpenMod.topSubset X).isMetricOpen

/-- The canonical constructive modulus of openness `op_{(∅_X, X)}(x) := d(x, x) / 2` for
`botSubset X = (∅_X, X)`, proved via the triangle inequality. -/
noncomputable def OpenMod.botSubset (X : Type u) [MetricSpace X] :
    (CompSubset.botSubset X).OpenMod where
  toFun x := dist x.1 x.1 / 2
  pos x := half_pos ((mem_metricExtEmpty_iff x.1).mp x.2)
  ball_le x := by
    refine ⟨fun x' hx' ↦ ?_, fun x'' _ ↦ ?_⟩
    · rw [pos_metricBall, ExtSubset.mem_metricOpenBall_iff] at hx'
      rw [pos_botSubset, mem_metricExtEmpty_iff]
      have h1 : dist x.1 x.1 ≤ dist x.1 x' + dist x' x.1 := dist_triangle x.1 x' x.1
      have h2 : dist x' x.1 = dist x.1 x' := dist_comm x' x.1
      have h3 : 0 ≤ dist x' x' := dist_nonneg
      linarith
    · rw [neg_metricBall, ExtSubset.mem_metricBallCompl_iff]
      have h1 : dist x.1 x.1 ≤ dist x.1 x'' + dist x'' x.1 := dist_triangle x.1 x'' x.1
      have h2 : dist x'' x.1 = dist x.1 x'' := dist_comm x'' x.1
      linarith

theorem OpenMod.botSubset_def (X : Type u) [MetricSpace X]
    (x : ↥(CompSubset.botSubset X).pos) : OpenMod.botSubset X x = dist x.1 x.1 / 2 := rfl

@[simp, grind =] theorem OpenMod.botSubset_apply {X : Type u} [MetricSpace X]
    (x : ↥(ExtSubset.extEmpty X)) :
    @DFunLike.coe (CompSubset.botSubset X).OpenMod (↥(ExtSubset.extEmpty X)) (fun _ ↦ ℝ)
      OpenMod.instFunLike (OpenMod.botSubset X) x = dist x.1 x.1 / 2 := rfl

/-- The bottom complemented subset `(∅_X, X)` is `𝒯_d`-open. -/
theorem isMetricOpen_botSubset (X : Type u) [MetricSpace X] :
    (CompSubset.botSubset X).IsMetricOpen :=
  (OpenMod.botSubset X).isMetricOpen

section ClosureOps

variable {X : Type u} [MetricSpace X]

/-- Canonical modulus of openness `op_G ∧ op_H` for the binary intersection `G ∩ H`. -/
def OpenMod.inter {G H : CompSubset X} (opG : G.OpenMod) (opH : H.OpenMod) :
    (G.inter H).OpenMod where
  toFun x := opG ⟨x.1, x.2.1⟩ ⊓ opH ⟨x.1, x.2.2⟩
  pos x := lt_min (opG.pos ⟨x.1, x.2.1⟩) (opH.pos ⟨x.1, x.2.2⟩)
  ball_le x :=
    compSubset_le_inter
      ((metricBall_mono x.1 inf_le_left).trans (opG.ball_le ⟨x.1, x.2.1⟩))
      ((metricBall_mono x.1 inf_le_right).trans (opH.ball_le ⟨x.1, x.2.2⟩))

theorem OpenMod.inter_def {G H : CompSubset X} (opG : G.OpenMod) (opH : H.OpenMod)
    (x : ↥(G.inter H).pos) : opG.inter opH x = opG ⟨x.1, x.2.1⟩ ⊓ opH ⟨x.1, x.2.2⟩ := rfl

@[simp, grind =] theorem OpenMod.inter_apply {G H : CompSubset X} (opG : G.OpenMod)
    (opH : H.OpenMod) (x : ↥(G.pos.inter H.pos)) :
    @DFunLike.coe (G.inter H).OpenMod (↥(G.pos.inter H.pos)) (fun _ ↦ ℝ)
      OpenMod.instFunLike (opG.inter opH) x = opG ⟨x.1, x.2.1⟩ ⊓ opH ⟨x.1, x.2.2⟩ := rfl

/-- `𝒯_d`-open complemented subsets are closed under binary intersection `G ∩ H`. -/
theorem IsMetricOpen.inter {G H : CompSubset X} (hG : G.IsMetricOpen) (hH : H.IsMetricOpen) :
    (G.inter H).IsMetricOpen := by
  rintro x ⟨hxG, hxH⟩
  rcases hG x hxG with ⟨ε₁, hε₁, hle₁⟩
  rcases hH x hxH with ⟨ε₂, hε₂, hle₂⟩
  exact ⟨ε₁ ⊓ ε₂, lt_min hε₁ hε₂,
    compSubset_le_inter ((metricBall_mono x inf_le_left).trans hle₁)
      ((metricBall_mono x inf_le_right).trans hle₂)⟩

/-- `𝒯_d`-open complemented subsets are closed under arbitrary indexed unions `⋃ i, G i`. -/
theorem isMetricOpen_iUnion {I : Sort v} {G : I → CompSubset X}
    (hG : ∀ i : I, (G i).IsMetricOpen) : (iUnion G).IsMetricOpen := by
  intro x hx
  rcases ExtSubset.mem_iUnion_iff.mp hx with ⟨i, hxi⟩
  rcases hG i x hxi with ⟨ε, hε, hle⟩
  exact ⟨ε, hε, compSubset_le_iUnion i hle⟩

/-- `𝒯_d`-open complemented subsets are closed under binary union `G ∪ H`. -/
theorem IsMetricOpen.union {G H : CompSubset X} (hG : G.IsMetricOpen) (hH : H.IsMetricOpen) :
    (G.union H).IsMetricOpen := by
  have heq : G.union H = iUnion (fun b : Bool ↦ cond b H G) :=
    (iUnion_bool_eq (fun b ↦ cond b H G)).symm
  rw [heq]
  exact isMetricOpen_iUnion fun b ↦ by cases b <;> assumption

/-- `𝒯_d`-open complemented subsets are closed under collection unions `⋃ ℱ`. -/
theorem isMetricOpen_sUnion {ℱ : ExtSubset (CompSubset X)} (hℱ : ℱ ≤ metricOpenColl X) :
    (sUnion ℱ).IsMetricOpen := by
  intro x hx
  rcases mem_pos_sUnion.mp hx with ⟨A, hA, hxA⟩
  rcases mem_metricOpenColl_iff.mp (hℱ hA) x hxA with ⟨ε, hε, hle⟩
  exact ⟨ε, hε, compSubset_le_sUnion hA hle⟩

/-- Given a witness projection `pr : ↥(⋃ i, G i)¹ → I` with `x ∈ (G (pr x))¹`, the positive union
`⋃ i, (G i)¹` coincides with `⋃ x : ↥(⋃ i, G i)¹, (G (pr x))¹`. -/
theorem iUnion_pos_eq_of_proj {I : Sort v} (G : I → CompSubset X)
    (pr : ↥(iUnion G).pos → I) (hpr : ∀ x : ↥(iUnion G).pos, x.1 ∈ (G (pr x)).pos) :
    (iUnion G).pos = ExtSubset.iUnion (fun x : ↥(iUnion G).pos ↦ (G (pr x)).pos) := by
  ext y
  exact ⟨fun hy ↦ ExtSubset.mem_iUnion_iff.mpr ⟨⟨y, hy⟩, hpr ⟨y, hy⟩⟩,
    fun hy ↦ let ⟨x, hx⟩ := ExtSubset.mem_iUnion_iff.mp hy
      ExtSubset.mem_iUnion_iff.mpr ⟨pr x, hx⟩⟩

/-- Modulus of openness `x ↦ op_{G_{pr(x)}}(x)` for `⋃ i, G i` induced by moduli `(op i)_{i : I}`
and a witness projection `pr : ↥(⋃ i, G i)¹ → I` satisfying `∀ x, x.1 ∈ (G (pr x))¹`. -/
def OpenMod.iUnionOfProj {I : Sort v} {G : I → CompSubset X}
    (op : ∀ i : I, (G i).OpenMod) (pr : ↥(iUnion G).pos → I)
    (hpr : ∀ x : ↥(iUnion G).pos, x.1 ∈ (G (pr x)).pos) : (iUnion G).OpenMod where
  toFun x := op (pr x) ⟨x.1, hpr x⟩
  pos x := (op (pr x)).pos ⟨x.1, hpr x⟩
  ball_le x := compSubset_le_iUnion (pr x) ((op (pr x)).ball_le ⟨x.1, hpr x⟩)

theorem OpenMod.iUnionOfProj_def {I : Sort v} {G : I → CompSubset X}
    (op : ∀ i : I, (G i).OpenMod) (pr : ↥(iUnion G).pos → I)
    (hpr : ∀ x : ↥(iUnion G).pos, x.1 ∈ (G (pr x)).pos) (x : ↥(iUnion G).pos) :
    OpenMod.iUnionOfProj op pr hpr x = op (pr x) ⟨x.1, hpr x⟩ := rfl

@[simp, grind =] theorem OpenMod.iUnionOfProj_apply {I : Sort v} {G : I → CompSubset X}
    (op : ∀ i : I, (G i).OpenMod) (pr : ↥(iUnion G).pos → I)
    (hpr : ∀ x : ↥(iUnion G).pos, x.1 ∈ (G (pr x)).pos)
    (x : ↥(ExtSubset.iUnion fun i ↦ (G i).pos)) :
    @DFunLike.coe (iUnion G).OpenMod (↥(ExtSubset.iUnion fun i ↦ (G i).pos)) (fun _ ↦ ℝ)
      OpenMod.instFunLike (OpenMod.iUnionOfProj op pr hpr) x = op (pr x) ⟨x.1, hpr x⟩ := rfl

end ClosureOps

/-! ### Complemented-ball base, base-moduli, and covering inclusion (`def: dtop`, `rem: expl1`) -/

/-- The extensional set `B(X) := {G ∈ E^Disj(X) | ∃ x' ∈ X, ∃ ε' > 0, G = B(x', ε')}` of
complemented balls of a metric space `X`. -/
def metricBallSet (X : Type u) [MetricSpace X] : ExtSubset (CompSubset X) where
  carrier := {G : CompSubset X | ∃ x' : X, ∃ ε' : ℝ, 0 < ε' ∧ G = metricBall x' ε'}
  isExt' {G H} hGH hG := by rw [equiv_iff_eq] at hGH; exact hGH ▸ hG

theorem metricBallSet_def (X : Type u) [MetricSpace X] (G : CompSubset X) :
    G ∈ metricBallSet X ↔ ∃ x' : X, ∃ ε' : ℝ, 0 < ε' ∧ G = metricBall x' ε' := Iff.rfl

@[simp, grind =] theorem mem_metricBallSet_iff {X : Type u} [MetricSpace X] {G : CompSubset X} :
    G ∈ metricBallSet X ↔ ∃ x' : X, ∃ ε' : ℝ, 0 < ε' ∧ G = metricBall x' ε' := Iff.rfl

/-- Every complemented ball `B(x, ε)` with `0 < ε` belongs to `metricBallSet X`. -/
theorem metricBall_mem_metricBallSet {X : Type u} [MetricSpace X] (x : X) {ε : ℝ} (hε : 0 < ε) :
    metricBall x ε ∈ metricBallSet X :=
  ⟨x, ε, hε, rfl⟩

section BaseModuli

variable {X : Type u} [MetricSpace X]

/-- Predicate that `β : ↥G.pos → ↥(metricBallSet X)` is a `B(X)`-modulus (base-modulus) for `G`:
for every `y ∈ G¹`, `canonPoint y ≤ β(y)` and `β(y) ≤ G`. -/
def IsMetricBaseModulus (G : CompSubset X) (β : ↥G.pos → ↥(metricBallSet X)) : Prop :=
  ∀ y : ↥G.pos, canonPoint y.1 ≤ (β y).1 ∧ (β y).1 ≤ G

theorem isMetricBaseModulus_def (G : CompSubset X) (β : ↥G.pos → ↥(metricBallSet X)) :
    G.IsMetricBaseModulus β ↔ ∀ y : ↥G.pos, canonPoint y.1 ≤ (β y).1 ∧ (β y).1 ≤ G := Iff.rfl

/-- Bundled `B(X)`-modulus (base-modulus) `β_G : G¹ → B(X)` for a complemented subset `G`. -/
@[ext]
structure BaseModulus (G : CompSubset X) where
  /-- The underlying map `G¹ → B(X)` into complemented balls. -/
  toFun : ↥G.pos → ↥(metricBallSet X)
  /-- Canonical-point membership `canonPoint y ≤ β_G(y)` for every `y ∈ G¹`. -/
  point_le : ∀ y : ↥G.pos, canonPoint y.1 ≤ (toFun y).1
  /-- Inclusion `β_G(y) ≤ G` for every `y ∈ G¹`. -/
  ball_le : ∀ y : ↥G.pos, (toFun y).1 ≤ G

namespace BaseModulus

/-- `FunLike` coercion from `BaseModulus G` to `↥G.pos → ↥(metricBallSet X)`. -/
instance instFunLike {G : CompSubset X} :
    FunLike G.BaseModulus ↥G.pos ↥(metricBallSet X) where
  coe := BaseModulus.toFun
  coe_injective β₁ β₂ h := by cases β₁; cases β₂; cases h; rfl

@[simp, grind =] theorem coe_mk {G : CompSubset X} (f : ↥G.pos → ↥(metricBallSet X))
    (hp : ∀ y, canonPoint y.1 ≤ (f y).1) (hb : ∀ y, (f y).1 ≤ G) (y : ↥G.pos) :
    (BaseModulus.mk f hp hb : G.BaseModulus) y = f y := rfl

/-- Pointwise setoid on `BaseModulus G`. -/
instance instSetoid {G : CompSubset X} : Setoid G.BaseModulus where
  r β₁ β₂ := ∀ y : ↥G.pos, (β₁ y).1 = (β₂ y).1
  iseqv := ⟨fun _ _ ↦ rfl, fun h y ↦ (h y).symm, fun h1 h2 y ↦ (h1 y).trans (h2 y)⟩

theorem equiv_def {G : CompSubset X} (β₁ β₂ : G.BaseModulus) :
    (β₁ ≈ β₂) ↔ ∀ y : ↥G.pos, (β₁ y).1 = (β₂ y).1 := Iff.rfl

@[simp, grind =] theorem equiv_iff_eq {G : CompSubset X} (β₁ β₂ : G.BaseModulus) :
    (β₁ ≈ β₂) ↔ β₁ = β₂ :=
  ⟨fun h ↦ BaseModulus.ext (funext fun y ↦ Subtype.ext (h y)), fun h ↦ h ▸ fun _ ↦ rfl⟩

/-- Every `BaseModulus G` satisfies `G.IsMetricBaseModulus`. -/
theorem isMetricBaseModulus {G : CompSubset X} (β : G.BaseModulus) : G.IsMetricBaseModulus β :=
  fun y ↦ ⟨β.point_le y, β.ball_le y⟩

/-- A base-modulus `β` for `G` is covering if `G = ⋃_{y ∈ G¹} β(y)`. -/
def IsCovering {G : CompSubset X} (β : G.BaseModulus) : Prop :=
  G = iUnion (fun y : ↥G.pos ↦ (β y).1)

theorem isCovering_def {G : CompSubset X} (β : G.BaseModulus) :
    β.IsCovering ↔ G = iUnion (fun y : ↥G.pos ↦ (β y).1) := Iff.rfl

/-- A base-modulus `β` is centered if each `β(y)` is a complemented ball centered at `y`. -/
def IsCentered {G : CompSubset X} (β : G.BaseModulus) : Prop :=
  ∀ y : ↥G.pos, ∃ ε : ℝ, 0 < ε ∧ (β y).1 = metricBall y.1 ε

theorem isCentered_def {G : CompSubset X} (β : G.BaseModulus) :
    β.IsCentered ↔ ∀ y : ↥G.pos, ∃ ε : ℝ, 0 < ε ∧ (β y).1 = metricBall y.1 ε := Iff.rfl

/-- For any base-modulus `β` of `G`, the positive union `⋃_{y ∈ G¹} β(y)¹` equals `G¹`. -/
theorem pos_iUnion {G : CompSubset X} (β : G.BaseModulus) :
    (iUnion (fun y : ↥G.pos ↦ (β y).1)).pos = G.pos := by
  ext x
  rw [CompSubset.pos_iUnion, ExtSubset.mem_iUnion_iff]
  exact ⟨fun ⟨y, hx⟩ ↦ (β.ball_le y).1 hx,
    fun hx ↦ ⟨⟨x, hx⟩, canonPoint_le_iff.mp (β.point_le ⟨x, hx⟩)⟩⟩

/-- For any base-modulus `β` of `G`, `G⁰ ≤ ⋂_{y ∈ G¹} β(y)⁰`. -/
theorem neg_le_iInter {G : CompSubset X} (β : G.BaseModulus) :
    G.neg ≤ (iUnion (fun y : ↥G.pos ↦ (β y).1)).neg :=
  fun _ hz y ↦ (β.ball_le y).2 hz

/-- For any base-modulus `β` of `G`, `⋃_{y ∈ G¹} β(y) ≤ G`. -/
theorem iUnion_le {G : CompSubset X} (β : G.BaseModulus) :
    iUnion (fun y : ↥G.pos ↦ (β y).1) ≤ G :=
  ⟨(pos_iUnion β).le, neg_le_iInter β⟩

/-- A base-modulus `β` for `G` is covering iff `⋂_{y ∈ G¹} β(y)⁰ ≤ G⁰`. -/
theorem isCovering_iff_iInter_neg_le {G : CompSubset X} (β : G.BaseModulus) :
    β.IsCovering ↔ ExtSubset.iInter (fun y : ↥G.pos ↦ ((β y).1).neg) ≤ G.neg := by
  rw [IsCovering]
  exact ⟨fun h ↦ (le_iff.mp h.le).2,
    fun h ↦ le_antisymm (le_iff.mpr ⟨(pos_iUnion β).ge, h⟩) (iUnion_le β)⟩

/-- Every base-modulus `β` of `G` is covering if and only if `G` is `1`-tight. -/
theorem isCovering_iff_isOneTight {G : CompSubset X} (β : G.BaseModulus) :
    β.IsCovering ↔ G.IsOneTight := by
  rw [isCovering_iff_iInter_neg_le, isOneTight_def]
  constructor
  · intro hcov z hzG
    refine hcov (ExtSubset.mem_iInter_iff.mpr fun y ↦ ?_)
    rcases (β y).2 with ⟨x', ε', _, hball⟩
    rw [hball]
    exact isOneTight_metricBall x' ε' z fun hzpos ↦ hzG ((β.ball_le y).1 (hball ▸ hzpos))
  · intro ht z hz
    refine ht z fun hzG ↦ ?_
    have hzpos : z ∈ ((β ⟨z, hzG⟩).1).pos := canonPoint_le_iff.mp (β.point_le ⟨z, hzG⟩)
    have hzneg : z ∈ ((β ⟨z, hzG⟩).1).neg := ExtSubset.mem_iInter_iff.mp hz ⟨z, hzG⟩
    exact Ineq.irrefl z (((β ⟨z, hzG⟩).1).disj z hzpos z hzneg)

end BaseModulus

/-- The canonical `B(X)`-modulus `x ↦ B(x, op_G(x))` induced by a modulus of openness `op_G`. -/
def OpenMod.toBaseModulus {G : CompSubset X} (op : G.OpenMod) : G.BaseModulus where
  toFun x := ⟨CompSubset.metricBall x.1 (op x), metricBall_mem_metricBallSet x.1 (op.pos x)⟩
  point_le x := canonPoint_le_metricBall x.1 (op.pos x)
  ball_le x := op.ball_le x

theorem OpenMod.toBaseModulus_def {G : CompSubset X} (op : G.OpenMod) (x : ↥G.pos) :
    (op.toBaseModulus x).1 = CompSubset.metricBall x.1 (op x) := rfl

@[simp, grind =] theorem OpenMod.val_toBaseModulus_apply {G : CompSubset X} (op : G.OpenMod)
    (x : ↥G.pos) : (op.toBaseModulus x).1 = CompSubset.metricBall x.1 (op x) := rfl

/-- Every canonical base-modulus `op.toBaseModulus` is centered. -/
theorem OpenMod.isCentered_toBaseModulus {G : CompSubset X} (op : G.OpenMod) :
    op.toBaseModulus.IsCentered :=
  fun y ↦ ⟨op y, op.pos y, rfl⟩

/-! ### Openness and covering base-modulus of complemented balls (second `rem: ball1`) -/

/-- Canonical modulus of openness `op_{B(x, ε)}(y) := ε - d(x, y)` for `B(x, ε)`. -/
def OpenMod.metricBall (x : X) (ε : ℝ) : (CompSubset.metricBall x ε).OpenMod where
  toFun y := ε - dist x y.1
  pos y := sub_pos.mpr (ExtSubset.mem_metricOpenBall_iff.mp y.2)
  ball_le y := by
    refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · rw [pos_metricBall, ExtSubset.mem_metricOpenBall_iff] at hz ⊢
      have htri : dist x z ≤ dist x y.1 + dist y.1 z := dist_triangle x y.1 z
      linarith
    · rw [neg_metricBall, ExtSubset.mem_metricBallCompl_iff] at hz ⊢
      have htri : dist x z ≤ dist x y.1 + dist y.1 z := dist_triangle x y.1 z
      linarith

theorem OpenMod.metricBall_def (x : X) (ε : ℝ) (y : ↥(CompSubset.metricBall x ε).pos) :
    OpenMod.metricBall x ε y = ε - dist x y.1 := rfl

@[simp, grind =] theorem OpenMod.metricBall_apply (x : X) (ε : ℝ)
    (y : ↥(ExtSubset.metricOpenBall x ε)) :
    @DFunLike.coe (CompSubset.metricBall x ε).OpenMod (↥(ExtSubset.metricOpenBall x ε))
      (fun _ ↦ ℝ) OpenMod.instFunLike (OpenMod.metricBall x ε) y = ε - dist x y.1 := rfl

/-- Every complemented ball `B(x, ε)` is `𝒯_d`-open. -/
theorem isMetricOpen_metricBall (x : X) (ε : ℝ) : (CompSubset.metricBall x ε).IsMetricOpen :=
  (OpenMod.metricBall x ε).isMetricOpen

/-- Extract a modulus of openness from any `BaseModulus G` by choosing a center/radius
representation `β(y) = B(x', ε')` and taking the reduced radius `ε' - d(x', y)` around `y`. -/
noncomputable def BaseModulus.toOpenMod {G : CompSubset X} (β : G.BaseModulus) : G.OpenMod where
  toFun y :=
    let x' := Classical.choose (β y).2
    let ε' := Classical.choose (Classical.choose_spec (β y).2)
    ε' - dist x' y.1
  pos y := by
    let x' := Classical.choose (β y).2
    let ε' := Classical.choose (Classical.choose_spec (β y).2)
    let hspec := Classical.choose_spec (Classical.choose_spec (β y).2)
    have hy : y.1 ∈ (CompSubset.metricBall x' ε').pos := by
      rw [← hspec.2]
      exact canonPoint_le_iff.mp (β.point_le y)
    exact sub_pos.mpr (ExtSubset.mem_metricOpenBall_iff.mp hy)
  ball_le y := by
    let x' := Classical.choose (β y).2
    let ε' := Classical.choose (Classical.choose_spec (β y).2)
    let hspec := Classical.choose_spec (Classical.choose_spec (β y).2)
    have hy : y.1 ∈ (CompSubset.metricBall x' ε').pos := by
      rw [← hspec.2]
      exact canonPoint_le_iff.mp (β.point_le y)
    exact ((OpenMod.metricBall x' ε').ball_le ⟨y.1, hy⟩).trans (hspec.2 ▸ β.ball_le y)

/-- Existence of a modulus of openness is equivalent to existence of a `B(X)`-modulus. -/
theorem nonempty_openMod_iff_nonempty_baseModulus (G : CompSubset X) :
    Nonempty G.OpenMod ↔ Nonempty G.BaseModulus :=
  ⟨fun ⟨op⟩ ↦ ⟨op.toBaseModulus⟩, fun ⟨β⟩ ↦ ⟨β.toOpenMod⟩⟩

/-! ### Covering-inclusion criterion (`rem: expl1`) and intersection remark (`rem: expl2`) -/

/-- The covering-inclusion `(CI_G)` for a modulus of openness `op_G`:
`⋂_{y ∈ G¹} [d_y ≥ op_G(y)] ≤ G⁰`. -/
def OpenMod.CoveringInclusion {G : CompSubset X} (op : G.OpenMod) : Prop :=
  ExtSubset.iInter (fun y : ↥G.pos ↦ ExtSubset.metricBallCompl y.1 (op y)) ≤ G.neg

theorem OpenMod.coveringInclusion_def {G : CompSubset X} (op : G.OpenMod) :
    op.CoveringInclusion ↔
      ExtSubset.iInter (fun y : ↥G.pos ↦ ExtSubset.metricBallCompl y.1 (op y)) ≤ G.neg := Iff.rfl

/-- The canonical `B(X)`-modulus induced by `op_G` is covering if and only if `(CI_G)` holds. -/
theorem OpenMod.isCovering_iff_coveringInclusion {G : CompSubset X} (op : G.OpenMod) :
    op.toBaseModulus.IsCovering ↔ op.CoveringInclusion :=
  BaseModulus.isCovering_iff_iInter_neg_le op.toBaseModulus

/-- For any modulus of openness `op` on `G`, `⋂_{y ∈ G¹} [d_y ≥ op(y)]` equals `(G¹)^c`. -/
theorem OpenMod.iInter_metricBallCompl_eq_compl {G : CompSubset X} (op : G.OpenMod) :
    ExtSubset.iInter (fun y : ↥G.pos ↦ ExtSubset.metricBallCompl y.1 (op y)) = G.pos.compl := by
  ext z
  rw [ExtSubset.mem_iInter_iff, ExtSubset.mem_compl_iff]
  refine ⟨fun hz hzG ↦ ?_, fun hz y ↦ ExtSubset.mem_metricBallCompl_iff.mpr
    (not_lt.mp fun hlt ↦ hz ((op.ball_le y).1 (ExtSubset.mem_metricOpenBall_iff.mpr hlt)))⟩
  have hge : op ⟨z, hzG⟩ ≤ dist z z := ExtSubset.mem_metricBallCompl_iff.mp (hz ⟨z, hzG⟩)
  rw [dist_self] at hge
  exact not_lt_of_ge hge (op.coe_pos ⟨z, hzG⟩)

/-- For any modulus of openness `op` on `G`, `(CI_G)` holds if and only if `G` is `1`-tight. -/
theorem OpenMod.coveringInclusion_iff_isOneTight {G : CompSubset X} (op : G.OpenMod) :
    op.CoveringInclusion ↔ G.IsOneTight := by
  rw [OpenMod.CoveringInclusion, OpenMod.iInter_metricBallCompl_eq_compl,
    isOneTight_iff_compl_le]

/-- A base-modulus `β` is covering iff the canonical base-modulus of `β.toOpenMod` is covering. -/
theorem BaseModulus.isCovering_iff_toOpenMod_isCovering {G : CompSubset X} (β : G.BaseModulus) :
    β.IsCovering ↔ β.toOpenMod.toBaseModulus.IsCovering := by
  rw [β.isCovering_iff_isOneTight, OpenMod.isCovering_iff_coveringInclusion,
    OpenMod.coveringInclusion_iff_isOneTight]

/-- The canonical `B(X)`-modulus for any complemented ball `B(x, ε)` is covering. -/
theorem isCovering_metricBall (x : X) (ε : ℝ) :
    (OpenMod.metricBall x ε).toBaseModulus.IsCovering :=
  (OpenMod.isCovering_iff_coveringInclusion _).mpr
    ((OpenMod.coveringInclusion_iff_isOneTight _).mpr (isOneTight_metricBall x ε))

/-- Constructive covering-inclusion criterion for `G ∩ H`: if `G ∩ H` is `1`-tight, then
`opG.inter opH` satisfies `(CI_{G ∩ H})`. -/
theorem OpenMod.coveringInclusion_inter_of_isOneTight {G H : CompSubset X}
    (opG : G.OpenMod) (opH : H.OpenMod) (ht : (G.inter H).IsOneTight) :
    (opG.inter opH).CoveringInclusion :=
  (OpenMod.coveringInclusion_iff_isOneTight (opG.inter opH)).mpr ht

/-- Constructive covering criterion for `G ∩ H`: if `G ∩ H` is `1`-tight, then the canonical
base-modulus induced by `opG.inter opH` is covering. -/
theorem OpenMod.isCovering_inter_of_isOneTight {G H : CompSubset X}
    (opG : G.OpenMod) (opH : H.OpenMod) (ht : (G.inter H).IsOneTight) :
    (opG.inter opH).toBaseModulus.IsCovering :=
  (OpenMod.isCovering_iff_coveringInclusion _).mpr
    (OpenMod.coveringInclusion_inter_of_isOneTight opG opH ht)

/-- Under standard Lean axioms, binary intersections of `1`-tight complemented subsets are
`1`-tight. -/
theorem IsOneTight.inter {Y : Type u} [Ineq Y] {G H : CompSubset Y}
    (hG : G.IsOneTight) (hH : H.IsOneTight) : (G.inter H).IsOneTight := by
  intro x hx
  by_cases hxG : x ∈ G.pos
  · exact Or.inr (hH x fun hxH ↦ hx ⟨hxG, hxH⟩)
  · exact Or.inl (hG x hxG)

/-- Under standard Lean axioms, if `opG` and `opH` induce covering base-moduli, then
`opG.inter opH` also induces a covering base-modulus. -/
theorem OpenMod.isCovering_inter {G H : CompSubset X} {opG : G.OpenMod} {opH : H.OpenMod}
    (hG : opG.toBaseModulus.IsCovering) (hH : opH.toBaseModulus.IsCovering) :
    (opG.inter opH).toBaseModulus.IsCovering :=
  OpenMod.isCovering_inter_of_isOneTight opG opH
    (((BaseModulus.isCovering_iff_isOneTight _).mp hG).inter
      ((BaseModulus.isCovering_iff_isOneTight _).mp hH))

end BaseModuli

/-- A `B(X)`-modulus for the canonical metric topology `𝒯_d`: a family assigning a `BaseModulus`
to every `G ∈ 𝒯_d`. -/
abbrev MetricTopologyBaseModulus (X : Type u) [MetricSpace X] :=
  ∀ G : ↥(metricOpenColl X), G.1.BaseModulus

/-- Every element of `metricBallSet X` belongs to `metricOpenColl X` (`B(X) ≤ 𝒯_d`). -/
theorem metricBallSet_le_metricOpenColl (X : Type u) [MetricSpace X] :
    metricBallSet X ≤ metricOpenColl X := by
  rintro G ⟨x', ε', _, rfl⟩
  exact mem_metricOpenColl_iff.mpr (isMetricOpen_metricBall x' ε')

/-! ### Covering base-moduli and union moduli (`prp: basemodule1`, `rem: modunionmetric`) -/

/-- The canonical `B(X)`-modulus for `(X, ∅_X)` (`topSubset X`) is covering. -/
theorem isCovering_topSubset (X : Type u) [MetricSpace X] :
    (OpenMod.topSubset X).toBaseModulus.IsCovering := by
  rw [OpenMod.isCovering_iff_coveringInclusion, OpenMod.CoveringInclusion]
  intro y hy
  have hyy : (1 : ℝ) ≤ dist y y :=
    ExtSubset.mem_metricBallCompl_iff.mp (ExtSubset.mem_iInter_iff.mp hy ⟨y, ExtSubset.mem_univ y⟩)
  rw [dist_self] at hyy
  linarith

/-- The canonical `B(X)`-modulus for `(∅_X, X)` (`botSubset X`) is covering. -/
theorem isCovering_botSubset (X : Type u) [MetricSpace X] :
    (OpenMod.botSubset X).toBaseModulus.IsCovering := by
  rw [OpenMod.isCovering_iff_coveringInclusion, OpenMod.CoveringInclusion, neg_botSubset]
  exact ExtSubset.le_univ _

section CoveringAndUnions

variable {X : Type u} [MetricSpace X]

/-- Uniqueness up to index equivalence in Myhill's unique choice principle: if `G` is a discrete-
indexed family of complemented subsets satisfying `i ≠ᵢ j → G i ∩ G j ≤ 0_X`, then any `x`
belonging to both `(G i)¹` and `(G j)¹` forces `i ≈ j`. -/
theorem myhill_index_equiv {I : Type v} [Ineq I] [IsDiscreteIneq I]
    {G : SetoidFun I (CompSubset X)}
    (hdisj : ∀ i j : I, i ≠ᵢ j → (G i).inter (G j) ≤ CompSubset.botSubset X)
    {i j : I} {x : X} (hxi : x ∈ (G i).pos) (hxj : x ∈ (G j).pos) : i ≈ j :=
  (IsDiscreteIneq.discrete i j).resolve_right fun hij ↦
    ExtSubset.notMem_extEmpty x ((hdisj i j hij).1 ⟨hxi, hxj⟩)

/-- Modulus of openness on `⋃ i, G i` selecting an index witness for each `x ∈ (⋃ i, G i)¹`. -/
noncomputable def OpenMod.myhillUnion {I : Type v} [Setoid I] {G : SetoidFun I (CompSubset X)}
    (op : ∀ i : I, (G i).OpenMod) : (iUnion G).OpenMod :=
  OpenMod.iUnionOfProj op (fun x ↦ Classical.choose x.2) (fun x ↦ Classical.choose_spec x.2)

/-- Evaluation law for `OpenMod.myhillUnion` under pairwise disjointness over a discrete index set:
at any `x ∈ (G i)¹`, `myhillUnion op` agrees with `op i`. -/
theorem OpenMod.myhillUnion_eq_of_mem {I : Type v} [Ineq I] [IsDiscreteIneq I]
    {G : SetoidFun I (CompSubset X)}
    (hdisj : ∀ i j : I, i ≠ᵢ j → (G i).inter (G j) ≤ CompSubset.botSubset X)
    {op : ∀ i : I, (G i).OpenMod} (hop : OpenMod.IsFamilyExt op)
    (i : I) (x : X) (hxi : x ∈ (G i).pos) :
    OpenMod.myhillUnion op ⟨x, ExtSubset.mem_iUnion_iff.mpr ⟨i, hxi⟩⟩ = op i ⟨x, hxi⟩ := by
  have hx : ∃ j : I, x ∈ (G j).pos := ⟨i, hxi⟩
  exact hop (myhill_index_equiv hdisj (Classical.choose_spec hx) hxi) x
    (Classical.choose_spec hx) hxi

/-- Myhill's unique choice principle for covering base-moduli: if `(I, =_I, ≠_I)` has a discrete
inequality, `G : SetoidFun I (CompSubset X)` satisfies `i ≠ᵢ j → G i ∩ G j ≤ 0_X`, and `op` is an
extensional family of moduli whose canonical `B(X)`-moduli are covering, then the canonical
`B(X)`-modulus of `OpenMod.myhillUnion op` is covering for `⋃ i, G i`. -/
theorem OpenMod.isCovering_myhillUnion {I : Type v} [Ineq I] [IsDiscreteIneq I]
    {G : SetoidFun I (CompSubset X)}
    (hdisj : ∀ i j : I, i ≠ᵢ j → (G i).inter (G j) ≤ CompSubset.botSubset X)
    {op : ∀ i : I, (G i).OpenMod} (hop : OpenMod.IsFamilyExt op)
    (hcov : ∀ i : I, (op i).toBaseModulus.IsCovering) :
    (OpenMod.myhillUnion op).toBaseModulus.IsCovering := by
  rw [OpenMod.isCovering_iff_coveringInclusion, OpenMod.CoveringInclusion]
  intro k hk
  rw [neg_iUnion, ExtSubset.mem_iInter_iff]
  intro i
  refine ((OpenMod.isCovering_iff_coveringInclusion (op i)).mp (hcov i))
    (ExtSubset.mem_iInter_iff.mpr fun z ↦ ?_)
  have hmem : z.1 ∈ (iUnion G).pos := ExtSubset.mem_iUnion_iff.mpr ⟨i, z.2⟩
  have hkz : OpenMod.myhillUnion op ⟨z.1, hmem⟩ ≤ dist z.1 k :=
    ExtSubset.mem_metricBallCompl_iff.mp (ExtSubset.mem_iInter_iff.mp hk ⟨z.1, hmem⟩)
  rwa [OpenMod.myhillUnion_eq_of_mem hdisj hop i z.1 z.2] at hkz

/-- Specialization of Myhill's unique choice principle to a topology-wide modulus assignment
`op : ∀ H : ↥(metricOpenColl X), H.1.OpenMod`. -/
theorem OpenMod.isCovering_myhillUnion_of_coll {I : Type v} [Ineq I] [IsDiscreteIneq I]
    {G : SetoidFun I (CompSubset X)} (hopen : ∀ i : I, (G i).IsMetricOpen)
    (hdisj : ∀ i j : I, i ≠ᵢ j → (G i).inter (G j) ≤ CompSubset.botSubset X)
    (op : ∀ H : ↥(metricOpenColl X), H.1.OpenMod)
    (hcov : ∀ i : I, (op ⟨G i, mem_metricOpenColl_iff.mpr (hopen i)⟩).toBaseModulus.IsCovering) :
    (OpenMod.myhillUnion
      (fun i ↦ op ⟨G i, mem_metricOpenColl_iff.mpr (hopen i)⟩)).toBaseModulus.IsCovering :=
  OpenMod.isCovering_myhillUnion hdisj (OpenMod.isFamilyExt_of_coll hopen op) hcov

/-- The canonical `B(X)`-modulus for `B(x, ε) ∩ B(y, δ)` is covering, proved constructively via
`real_not_lt_and_lt`. -/
theorem isCovering_inter_metricBall (x y : X) (ε δ : ℝ) :
    (((OpenMod.metricBall x ε).inter (OpenMod.metricBall y δ)).toBaseModulus).IsCovering := by
  rw [OpenMod.isCovering_iff_coveringInclusion, OpenMod.CoveringInclusion]
  intro k hk
  refine real_not_lt_and_lt fun hmem ↦ ?_
  have hzk : k ∈ ((CompSubset.metricBall x ε).inter (CompSubset.metricBall y δ)).pos := hmem
  have hge := ExtSubset.mem_metricBallCompl_iff.mp (ExtSubset.mem_iInter_iff.mp hk ⟨k, hzk⟩)
  rw [dist_self] at hge
  exact not_lt_of_ge hge (((OpenMod.metricBall x ε).inter (OpenMod.metricBall y δ)).coe_pos _)

/-- Canonical modulus of openness `z ↦ (ε - d(x, z)) ⊔ (δ - d(y, z))` for `B(x, ε) ∪ B(y, δ)`. -/
def OpenMod.unionMetricBall (x y : X) (ε δ : ℝ) :
    ((CompSubset.metricBall x ε).union (CompSubset.metricBall y δ)).OpenMod where
  toFun z := (ε - dist x z.1) ⊔ (δ - dist y z.1)
  pos z := z.2.elim
    (fun hxz ↦ lt_sup_of_lt_left (sub_pos.mpr (ExtSubset.mem_metricOpenBall_iff.mp hxz)))
    (fun hyz ↦ lt_sup_of_lt_right (sub_pos.mpr (ExtSubset.mem_metricOpenBall_iff.mp hyz)))
  ball_le z := by
    have hpos_le :
        ExtSubset.metricOpenBall z.1 ((ε - dist x z.1) ⊔ (δ - dist y z.1)) ≤
          ((CompSubset.metricBall x ε).union (CompSubset.metricBall y δ)).pos := by
      intro w hw
      rcases lt_sup_iff.mp (ExtSubset.mem_metricOpenBall_iff.mp hw) with h1 | h2
      · left; rw [pos_metricBall, ExtSubset.mem_metricOpenBall_iff]
        have htri : dist x w ≤ dist x z.1 + dist z.1 w := dist_triangle x z.1 w
        linarith
      · right; rw [pos_metricBall, ExtSubset.mem_metricOpenBall_iff]
        have htri : dist y w ≤ dist y z.1 + dist z.1 w := dist_triangle y z.1 w
        linarith
    exact ⟨hpos_le, fun u hu ↦ ExtSubset.mem_metricBallCompl_iff.mpr (not_lt.mp fun hlt ↦
      Ineq.irrefl u (((CompSubset.metricBall x ε).union (CompSubset.metricBall y δ)).disj u
        (hpos_le (ExtSubset.mem_metricOpenBall_iff.mpr hlt)) u hu))⟩

theorem OpenMod.unionMetricBall_def (x y : X) (ε δ : ℝ)
    (z : ↥((CompSubset.metricBall x ε).union (CompSubset.metricBall y δ)).pos) :
    OpenMod.unionMetricBall x y ε δ z = (ε - dist x z.1) ⊔ (δ - dist y z.1) := rfl

@[simp, grind =] theorem OpenMod.unionMetricBall_apply (x y : X) (ε δ : ℝ)
    (z : ↥((ExtSubset.metricOpenBall x ε).union (ExtSubset.metricOpenBall y δ))) :
    @DFunLike.coe ((CompSubset.metricBall x ε).union (CompSubset.metricBall y δ)).OpenMod
      (↥((ExtSubset.metricOpenBall x ε).union (ExtSubset.metricOpenBall y δ))) (fun _ ↦ ℝ)
      OpenMod.instFunLike (OpenMod.unionMetricBall x y ε δ) z =
      (ε - dist x z.1) ⊔ (δ - dist y z.1) := rfl

/-- The canonical `B(X)`-modulus for `B(x, ε) ∪ B(y, δ)` is covering, proved constructively via
`real_not_lt_or_lt`. -/
theorem isCovering_unionMetricBall (x y : X) (ε δ : ℝ) :
    (OpenMod.unionMetricBall x y ε δ).toBaseModulus.IsCovering := by
  rw [OpenMod.isCovering_iff_coveringInclusion, OpenMod.CoveringInclusion]
  intro k hk
  refine real_not_lt_or_lt fun hmem ↦ ?_
  have hzk : k ∈ ((CompSubset.metricBall x ε).union (CompSubset.metricBall y δ)).pos := hmem
  have hge := ExtSubset.mem_metricBallCompl_iff.mp (ExtSubset.mem_iInter_iff.mp hk ⟨k, hzk⟩)
  rw [dist_self] at hge
  exact not_lt_of_ge hge ((OpenMod.unionMetricBall x y ε δ).coe_pos _)

/-- Canonical modulus of openness `y ↦ d(x, y) / 2` for the canonical complemented copoint
`canonCopoint x = ({x}^{≠_{(X, d)}}, {x})`. -/
noncomputable def OpenMod.canonCopoint (x : X) : (CompSubset.canonCopoint x).OpenMod where
  toFun y := dist x y.1 / 2
  pos y := by
    have hy := (metricIneq_ineq_def X y.1 x).mp (ExtSubset.mem_singleton_ineqCompl_iff.mp y.2)
    rw [dist_comm] at hy; exact half_pos hy
  ball_le y := by
    have hy : 0 < dist x y.1 := by
      have h := (metricIneq_ineq_def X y.1 x).mp (ExtSubset.mem_singleton_ineqCompl_iff.mp y.2)
      rwa [dist_comm] at h
    refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · rw [pos_metricBall, ExtSubset.mem_metricOpenBall_iff] at hz
      rw [pos_canonCopoint, ExtSubset.mem_singleton_ineqCompl_iff, metricIneq_ineq_def,
        dist_comm z x]
      have htri : dist x y.1 ≤ dist x z + dist z y.1 := dist_triangle x z y.1
      have hsymm : dist z y.1 = dist y.1 z := dist_comm z y.1
      linarith
    · rw [neg_canonCopoint, ExtSubset.mem_singleton_iff] at hz
      subst hz
      rw [neg_metricBall, ExtSubset.mem_metricBallCompl_iff, dist_comm y.1 z]
      linarith

theorem OpenMod.canonCopoint_def (x : X) (y : ↥(CompSubset.canonCopoint x).pos) :
    OpenMod.canonCopoint x y = dist x y.1 / 2 := rfl

@[simp, grind =] theorem OpenMod.canonCopoint_apply (x : X)
    (y : ↥(ExtSubset.singleton x).ineqCompl) :
    @DFunLike.coe (CompSubset.canonCopoint x).OpenMod (↥(ExtSubset.singleton x).ineqCompl)
      (fun _ ↦ ℝ) OpenMod.instFunLike (OpenMod.canonCopoint x) y = dist x y.1 / 2 := rfl

/-- Every canonical complemented copoint `canonCopoint x` is `𝒯_d`-open. -/
theorem isMetricOpen_canonCopoint (x : X) : (CompSubset.canonCopoint x).IsMetricOpen :=
  (OpenMod.canonCopoint x).isMetricOpen

/-- The canonical `B(X)`-modulus for `canonCopoint x` is covering. -/
theorem isCovering_canonCopoint (x : X) : (OpenMod.canonCopoint x).toBaseModulus.IsCovering := by
  rw [OpenMod.isCovering_iff_coveringInclusion, OpenMod.CoveringInclusion]
  intro k hk
  rw [neg_canonCopoint, ExtSubset.mem_singleton_iff]
  refine dist_le_zero.mp (not_lt.mp fun hpos ↦ ?_)
  have hk_mem : k ∈ (CompSubset.canonCopoint x).pos :=
    ExtSubset.mem_singleton_ineqCompl_iff.mpr ((metricIneq_ineq_def X k x).mpr hpos)
  have hge := ExtSubset.mem_metricBallCompl_iff.mp (ExtSubset.mem_iInter_iff.mp hk ⟨k, hk_mem⟩)
  rw [dist_self] at hge
  exact not_lt_of_ge hge ((OpenMod.canonCopoint x).coe_pos _)

/-! ### Extension-based union moduli (`rem: modunionmetric` and indexed union extension) -/

/-- Modulus of openness `opGExt ⊔ opHExt` for `G ∪ H` induced by real-valued extensions
`opGExt, opHExt : ↥(G ∪ H)¹ → ℝ` of `opG` and `opH` satisfying
`∀ z ∈ (G ∪ H)¹, [d_z < opGExt(z) ⊔ opHExt(z)] ≤ (G ∪ H)¹`. -/
def OpenMod.unionOfExt {G H : CompSubset X} (opG : G.OpenMod) (opH : H.OpenMod)
    (opGExt opHExt : ↥(G.union H).pos → ℝ)
    (hG : ∀ (z : ↥(G.union H).pos) (hz : z.1 ∈ G.pos), opGExt z = opG ⟨z.1, hz⟩)
    (hH : ∀ (z : ↥(G.union H).pos) (hz : z.1 ∈ H.pos), opHExt z = opH ⟨z.1, hz⟩)
    (hball : ∀ z : ↥(G.union H).pos,
      ExtSubset.metricOpenBall z.1 (opGExt z ⊔ opHExt z) ≤ (G.union H).pos) :
    (G.union H).OpenMod where
  toFun z := opGExt z ⊔ opHExt z
  pos z := z.2.elim
    (fun hzG ↦ lt_sup_of_lt_left (by rw [hG z hzG]; exact opG.pos ⟨z.1, hzG⟩))
    (fun hzH ↦ lt_sup_of_lt_right (by rw [hH z hzH]; exact opH.pos ⟨z.1, hzH⟩))
  ball_le z := ⟨hball z, fun u hu ↦ ExtSubset.mem_metricBallCompl_iff.mpr (not_lt.mp fun hlt ↦
    Ineq.irrefl u
      ((G.union H).disj u (hball z (ExtSubset.mem_metricOpenBall_iff.mpr hlt)) u hu))⟩

theorem OpenMod.unionOfExt_def {G H : CompSubset X} (opG : G.OpenMod) (opH : H.OpenMod)
    (opGExt opHExt : ↥(G.union H).pos → ℝ)
    (hG : ∀ (z : ↥(G.union H).pos) (hz : z.1 ∈ G.pos), opGExt z = opG ⟨z.1, hz⟩)
    (hH : ∀ (z : ↥(G.union H).pos) (hz : z.1 ∈ H.pos), opHExt z = opH ⟨z.1, hz⟩)
    (hball : ∀ z : ↥(G.union H).pos,
      ExtSubset.metricOpenBall z.1 (opGExt z ⊔ opHExt z) ≤ (G.union H).pos)
    (z : ↥(G.union H).pos) :
    OpenMod.unionOfExt opG opH opGExt opHExt hG hH hball z = opGExt z ⊔ opHExt z := rfl

@[simp, grind =] theorem OpenMod.unionOfExt_apply {G H : CompSubset X} (opG : G.OpenMod)
    (opH : H.OpenMod) (opGExt opHExt : ↥(G.union H).pos → ℝ)
    (hG : ∀ (z : ↥(G.union H).pos) (hz : z.1 ∈ G.pos), opGExt z = opG ⟨z.1, hz⟩)
    (hH : ∀ (z : ↥(G.union H).pos) (hz : z.1 ∈ H.pos), opHExt z = opH ⟨z.1, hz⟩)
    (hball : ∀ z : ↥(G.union H).pos,
      ExtSubset.metricOpenBall z.1 (opGExt z ⊔ opHExt z) ≤ (G.union H).pos)
    (z : ↥(G.pos.union H.pos)) :
    @DFunLike.coe (G.union H).OpenMod (↥(G.pos.union H.pos)) (fun _ ↦ ℝ)
      OpenMod.instFunLike (OpenMod.unionOfExt opG opH opGExt opHExt hG hH hball) z =
      opGExt z ⊔ opHExt z := rfl

/-- If `G ∪ H` is `1`-tight, then the canonical `B(X)`-modulus induced by `OpenMod.unionOfExt` is
covering. -/
theorem OpenMod.isCovering_unionOfExt {G H : CompSubset X} (opG : G.OpenMod) (opH : H.OpenMod)
    (opGExt opHExt : ↥(G.union H).pos → ℝ)
    (hG : ∀ (z : ↥(G.union H).pos) (hz : z.1 ∈ G.pos), opGExt z = opG ⟨z.1, hz⟩)
    (hH : ∀ (z : ↥(G.union H).pos) (hz : z.1 ∈ H.pos), opHExt z = opH ⟨z.1, hz⟩)
    (hball : ∀ z : ↥(G.union H).pos,
      ExtSubset.metricOpenBall z.1 (opGExt z ⊔ opHExt z) ≤ (G.union H).pos)
    (htight : (G.union H).IsOneTight) :
    (OpenMod.unionOfExt opG opH opGExt opHExt hG hH hball).toBaseModulus.IsCovering :=
  (OpenMod.isCovering_iff_coveringInclusion _).mpr
    ((OpenMod.coveringInclusion_iff_isOneTight _).mpr htight)

/-- Indexed supremum modulus of openness `z ↦ sSup {opExt i z | i : I}` for `⋃ i, G i` induced by
bounded-above extensions `opExt i : ↥(⋃ i, G i)¹ → ℝ` of `op i` satisfying
`∀ z, [d_z < sSup {opExt i z | i : I}] ≤ (⋃ i, G i)¹`. -/
noncomputable def OpenMod.iUnionOfExt {I : Type v} {G : I → CompSubset X}
    (op : ∀ i : I, (G i).OpenMod) (opExt : I → ↥(iUnion G).pos → ℝ)
    (hExt : ∀ (i : I) (z : ↥(iUnion G).pos) (hz : z.1 ∈ (G i).pos), opExt i z = op i ⟨z.1, hz⟩)
    (hbdd : ∀ z : ↥(iUnion G).pos, BddAbove (Set.range fun i : I ↦ opExt i z))
    (hball : ∀ z : ↥(iUnion G).pos,
      ExtSubset.metricOpenBall z.1 (sSup (Set.range fun i : I ↦ opExt i z)) ≤ (iUnion G).pos) :
    (iUnion G).OpenMod where
  toFun z := sSup (Set.range fun i : I ↦ opExt i z)
  pos z := by
    rcases ExtSubset.mem_iUnion_iff.mp z.2 with ⟨i₀, hzi₀⟩
    have hpos₀ : 0 < opExt i₀ z := by rw [hExt i₀ z hzi₀]; exact (op i₀).pos ⟨z.1, hzi₀⟩
    exact lt_of_lt_of_le hpos₀ (le_csSup (hbdd z) ⟨i₀, rfl⟩)
  ball_le z := ⟨hball z, fun u hu ↦ ExtSubset.mem_metricBallCompl_iff.mpr (not_lt.mp fun hlt ↦
    Ineq.irrefl u
      ((iUnion G).disj u (hball z (ExtSubset.mem_metricOpenBall_iff.mpr hlt)) u hu))⟩

theorem OpenMod.iUnionOfExt_def {I : Type v} {G : I → CompSubset X}
    (op : ∀ i : I, (G i).OpenMod) (opExt : I → ↥(iUnion G).pos → ℝ)
    (hExt : ∀ (i : I) (z : ↥(iUnion G).pos) (hz : z.1 ∈ (G i).pos), opExt i z = op i ⟨z.1, hz⟩)
    (hbdd : ∀ z : ↥(iUnion G).pos, BddAbove (Set.range fun i : I ↦ opExt i z))
    (hball : ∀ z : ↥(iUnion G).pos,
      ExtSubset.metricOpenBall z.1 (sSup (Set.range fun i : I ↦ opExt i z)) ≤ (iUnion G).pos)
    (z : ↥(iUnion G).pos) :
    OpenMod.iUnionOfExt op opExt hExt hbdd hball z = sSup (Set.range fun i : I ↦ opExt i z) := rfl

@[simp, grind =] theorem OpenMod.iUnionOfExt_apply {I : Type v} {G : I → CompSubset X}
    (op : ∀ i : I, (G i).OpenMod) (opExt : I → ↥(iUnion G).pos → ℝ)
    (hExt : ∀ (i : I) (z : ↥(iUnion G).pos) (hz : z.1 ∈ (G i).pos), opExt i z = op i ⟨z.1, hz⟩)
    (hbdd : ∀ z : ↥(iUnion G).pos, BddAbove (Set.range fun i : I ↦ opExt i z))
    (hball : ∀ z : ↥(iUnion G).pos,
      ExtSubset.metricOpenBall z.1 (sSup (Set.range fun i : I ↦ opExt i z)) ≤ (iUnion G).pos)
    (z : ↥(ExtSubset.iUnion fun i ↦ (G i).pos)) :
    @DFunLike.coe (iUnion G).OpenMod (↥(ExtSubset.iUnion fun i ↦ (G i).pos)) (fun _ ↦ ℝ)
      OpenMod.instFunLike (OpenMod.iUnionOfExt op opExt hExt hbdd hball) z =
      sSup (Set.range fun i : I ↦ opExt i z) := rfl

/-- If `⋃ i, G i` is `1`-tight, then the canonical `B(X)`-modulus induced by `OpenMod.iUnionOfExt`
is covering. -/
theorem OpenMod.isCovering_iUnionOfExt {I : Type v} {G : I → CompSubset X}
    (op : ∀ i : I, (G i).OpenMod) (opExt : I → ↥(iUnion G).pos → ℝ)
    (hExt : ∀ (i : I) (z : ↥(iUnion G).pos) (hz : z.1 ∈ (G i).pos), opExt i z = op i ⟨z.1, hz⟩)
    (hbdd : ∀ z : ↥(iUnion G).pos, BddAbove (Set.range fun i : I ↦ opExt i z))
    (hball : ∀ z : ↥(iUnion G).pos,
      ExtSubset.metricOpenBall z.1 (sSup (Set.range fun i : I ↦ opExt i z)) ≤ (iUnion G).pos)
    (htight : (iUnion G).IsOneTight) :
    (OpenMod.iUnionOfExt op opExt hExt hbdd hball).toBaseModulus.IsCovering :=
  (OpenMod.isCovering_iff_coveringInclusion _).mpr
    ((OpenMod.coveringInclusion_iff_isOneTight _).mpr htight)

end CoveringAndUnions

end CompSubset

/-! ### Real specialization, errata counterexamples, and intended-domain benchmarks -/

private lemma real_abs_lt_endpoint_le {x₁ x₂ ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁)
    (hmem : ∀ y : ℝ, |x₁ - y| < ε₁ → |x₂ - y| < ε₂) :
    x₂ - ε₂ ≤ x₁ - ε₁ ∧ x₁ + ε₁ ≤ x₂ + ε₂ := by
  have hx₁ : x₂ - ε₂ < x₁ ∧ x₁ < x₂ + ε₂ := by
    have h0 := abs_lt.mp (hmem x₁ (by simpa using hε₁))
    exact ⟨by linarith, by linarith⟩
  refine ⟨not_lt.mp fun hlt ↦ ?_, not_lt.mp fun hlt ↦ ?_⟩
  · let y := (x₁ - ε₁ + (x₂ - ε₂)) / 2
    have hy₁ : |x₁ - y| < ε₁ := abs_lt.mpr ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩
    have hy₂ := abs_lt.mp (hmem y hy₁)
    dsimp [y] at hy₂; linarith
  · let y := (x₂ + ε₂ + (x₁ + ε₁)) / 2
    have hy₁ : |x₁ - y| < ε₁ := abs_lt.mpr ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩
    have hy₂ := abs_lt.mp (hmem y hy₁)
    dsimp [y] at hy₂; linarith

/-- On `ℝ`, two complemented balls `B(x₁, ε₁)` and `B(x₂, ε₂)` with positive radii `0 < ε₁`,
`0 < ε₂` are equal if and only if they have the same center and the same radius. -/
theorem real_metricBall_eq_iff {x₁ x₂ ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    CompSubset.metricBall x₁ ε₁ = CompSubset.metricBall x₂ ε₂ ↔ x₁ = x₂ ∧ ε₁ = ε₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hx, hε⟩ ↦ by subst hx; subst hε; rfl⟩
  have hmem : ∀ y : ℝ, |x₁ - y| < ε₁ ↔ |x₂ - y| < ε₂ := fun y ↦ by
    have hp := (congrArg (fun G : CompSubset ℝ ↦ y ∈ G.pos) h).to_iff
    simpa only [CompSubset.pos_metricBall, ExtSubset.mem_metricOpenBall_iff, Real.dist_eq] using hp
  have hb₁ := real_abs_lt_endpoint_le hε₁ fun y ↦ (hmem y).mp
  have hb₂ := real_abs_lt_endpoint_le hε₂ fun y ↦ (hmem y).mpr
  exact ⟨by linarith, by linarith⟩

/-- On `ℝ`, moduli of openness `G.OpenMod` are in canonical bijection with centered `B(ℝ)`-moduli
`{β : G.BaseModulus // β.IsCentered}`. -/
noncomputable def CompSubset.OpenMod.equivCenteredBaseModulusReal (G : CompSubset ℝ) :
    G.OpenMod ≃ {β : G.BaseModulus // β.IsCentered} where
  toFun op := ⟨op.toBaseModulus, op.isCentered_toBaseModulus⟩
  invFun β :=
    { toFun := fun y ↦ Classical.choose (β.2 y)
      pos := fun y ↦ (Classical.choose_spec (β.2 y)).1
      ball_le := fun y ↦ (Classical.choose_spec (β.2 y)).2 ▸ β.1.ball_le y }
  left_inv op := by
    ext y
    have hspec := Classical.choose_spec (op.isCentered_toBaseModulus y)
    exact ((real_metricBall_eq_iff hspec.1 (op.pos y)).mp hspec.2.symm).2
  right_inv β :=
    Subtype.ext (CompSubset.BaseModulus.ext
      (funext fun y ↦ Subtype.ext (Classical.choose_spec (β.2 y)).2.symm))

/-- Counterexample on `X = ℝ` showing that taking the radius of `β(y)` need not yield a modulus of
openness: for `G = B(0, 1)`, the constant map `β(y) = B(0, 1)` is a covering `B(ℝ)`-modulus whose
ball at every `y ∈ G¹` has unique center `0` and unique radius `1`, yet the radius function
`y ↦ 1` is not a modulus of openness for `G`. -/
theorem not_isOpenModulus_radius_of_baseModulus_real :
    let G : CompSubset ℝ := CompSubset.metricBall 0 1
    ∃ β : G.BaseModulus, β.IsCovering ∧
      (∀ y : ↥G.pos, (β y).1 = CompSubset.metricBall 0 1) ∧
      ¬ G.IsOpenModulus (fun _ ↦ 1) := by
  let G : CompSubset ℝ := CompSubset.metricBall 0 1
  let β : G.BaseModulus :=
    { toFun := fun _ ↦ ⟨G, CompSubset.metricBall_mem_metricBallSet 0 zero_lt_one⟩
      point_le := fun y ↦ CompSubset.canonPoint_le_iff.mpr y.2
      ball_le := fun _ ↦ le_rfl }
  refine ⟨β, (CompSubset.BaseModulus.isCovering_iff_isOneTight β).mpr
    (CompSubset.isOneTight_metricBall 0 1), fun _ ↦ rfl, fun hop ↦ ?_⟩
  have hy : (1 / 2 : ℝ) ∈ G.pos := by
    rw [CompSubset.pos_metricBall, ExtSubset.mem_metricOpenBall_iff, Real.dist_eq]; norm_num
  have hw_in : (5 / 4 : ℝ) ∈ ExtSubset.metricOpenBall (1 / 2 : ℝ) 1 := by
    rw [ExtSubset.mem_metricOpenBall_iff, Real.dist_eq]; norm_num
  have hw_G : (5 / 4 : ℝ) ∈ G.pos := (hop ⟨1 / 2, hy⟩).2.1 hw_in
  rw [CompSubset.pos_metricBall, ExtSubset.mem_metricOpenBall_iff, Real.dist_eq] at hw_G
  norm_num at hw_G

private lemma unitInterval_metricBall_two_eq_three (x₀ : Set.Icc (0 : ℝ) 1) :
    CompSubset.metricBall x₀ 2 = CompSubset.metricBall x₀ 3 := by
  rcases x₀ with ⟨y, hy0, hy1⟩
  apply CompSubset.ext <;> apply SetLike.ext <;> rintro ⟨z, hz0, hz1⟩
  · rw [CompSubset.pos_metricBall, CompSubset.pos_metricBall, ExtSubset.mem_metricOpenBall_iff,
      ExtSubset.mem_metricOpenBall_iff, Subtype.dist_eq, Real.dist_eq]
    have h2 : |y - z| < 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have h3 : |y - z| < 3 := abs_lt.mpr ⟨by linarith, by linarith⟩
    exact ⟨fun _ ↦ h3, fun _ ↦ h2⟩
  · rw [CompSubset.neg_metricBall, CompSubset.neg_metricBall, ExtSubset.mem_metricBallCompl_iff,
      ExtSubset.mem_metricBallCompl_iff, Subtype.dist_eq, Real.dist_eq]
    have h2 : ¬ (2 ≤ |y - z|) := not_le.mpr (abs_lt.mpr ⟨by linarith, by linarith⟩)
    have h3 : ¬ (3 ≤ |y - z|) := not_le.mpr (abs_lt.mpr ⟨by linarith, by linarith⟩)
    exact ⟨fun h ↦ False.elim (h2 h), fun h ↦ False.elim (h3 h)⟩

/-- On the bounded metric space `[0, 1]`, complemented balls do not determine a unique positive
radius: `B(0, 2) = B(0, 3)`. -/
theorem not_unique_radius_metricBall_unitInterval :
    let x₀ : Set.Icc (0 : ℝ) 1 := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
    CompSubset.metricBall x₀ 2 = CompSubset.metricBall x₀ 3 :=
  unitInterval_metricBall_two_eq_three _

/-- On `[0, 1]`, `OpenMod.toBaseModulus` is not injective even on `topSubset [0, 1]`: the distinct
open moduli `2` and `3` induce the exact same centered `BaseModulus`. -/
theorem not_injective_toBaseModulus_unitInterval :
    let I01 := Set.Icc (0 : ℝ) 1
    let topI := @CompSubset.topSubset I01 (metricIneq I01) (isExtIneq_metricIneq I01)
    ∃ op₁ op₂ : topI.OpenMod, op₁ ≠ op₂ ∧ op₁.toBaseModulus = op₂.toBaseModulus := by
  let I01 := Set.Icc (0 : ℝ) 1
  let topI := @CompSubset.topSubset I01 (metricIneq I01) (isExtIneq_metricIneq I01)
  let op₁ : topI.OpenMod := CompSubset.OpenMod.topSubsetOfConst I01 2 (by norm_num)
  let op₂ : topI.OpenMod := CompSubset.OpenMod.topSubsetOfConst I01 3 (by norm_num)
  refine ⟨op₁, op₂, fun heq ↦ ?_, CompSubset.BaseModulus.ext
    (funext fun p ↦ Subtype.ext (unitInterval_metricBall_two_eq_three p.1))⟩
  let pt₀ : I01 := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  have h23 : (2 : ℝ) = 3 := congrFun (congrArg CompSubset.OpenMod.toFun heq) ⟨pt₀, rfl⟩
  norm_num at h23

/-- On `ℝ`, `G = ((-1, 1), ℝ \ (-2, 2))` is `𝒯_d`-open yet not `1`-tight, so no `B(ℝ)`-modulus for
`G` is covering. -/
theorem exists_isMetricOpen_not_isOneTight_real :
    ∃ G : CompSubset ℝ, G.IsMetricOpen ∧ ¬ G.IsOneTight ∧
      ¬ ∃ β : G.BaseModulus, β.IsCovering := by
  have hdisj : (ExtSubset.metricOpenBall (0 : ℝ) 1).Disj (ExtSubset.metricBallCompl (0 : ℝ) 2) :=
    (ExtSubset.disj_metricOpenBall_metricBallCompl 0 1).mono le_rfl
      (ExtSubset.metricBallCompl_anti 0 (by norm_num : (1 : ℝ) ≤ 2))
  let G : CompSubset ℝ := ⟨ExtSubset.metricOpenBall 0 1, ExtSubset.metricBallCompl 0 2, hdisj⟩
  have hle : CompSubset.metricBall (0 : ℝ) 1 ≤ G :=
    ⟨le_rfl, ExtSubset.metricBallCompl_anti 0 (by norm_num : (1 : ℝ) ≤ 2)⟩
  have hopen : G.IsMetricOpen := fun x hx ↦
    ⟨1 - dist 0 x, (CompSubset.OpenMod.metricBall 0 1).pos ⟨x, hx⟩,
      ((CompSubset.OpenMod.metricBall 0 1).ball_le ⟨x, hx⟩).trans hle⟩
  have hntight : ¬ G.IsOneTight := fun ht ↦ by
    have h1not : (1 : ℝ) ∉ G.pos := by
      change ¬ (dist (0 : ℝ) 1 < 1); rw [Real.dist_eq]; norm_num
    have h1neg : (1 : ℝ) ∈ G.neg := ht 1 h1not
    change (2 : ℝ) ≤ dist (0 : ℝ) 1 at h1neg; rw [Real.dist_eq] at h1neg; norm_num at h1neg
  exact ⟨G, hopen, hntight, fun ⟨β, hcov⟩ ↦
    hntight ((CompSubset.BaseModulus.isCovering_iff_isOneTight β).mp hcov)⟩

/-- Intended-domain non-vacuity witness for Myhill's unique choice principle on `ℝ`: the
`ℤ`-indexed family of pairwise disjoint complemented balls `B(n, 1/3)` carries a covering union
modulus via `OpenMod.myhillUnion` evaluating to `1/3 - |n - x|` on each ball. -/
theorem myhillUnion_int_balls_real :
    let _ : Ineq ℤ := Ineq.ofEq ℤ
    let _ : IsDiscreteIneq ℤ := isDiscreteIneq_ofEq ℤ
    let G : SetoidFun ℤ (CompSubset ℝ) :=
      ⟨fun n : ℤ ↦ CompSubset.metricBall (n : ℝ) (1 / 3), fun h ↦ by subst h; rfl⟩
    let op : ∀ n : ℤ, (G n).OpenMod := fun n ↦ CompSubset.OpenMod.metricBall (n : ℝ) (1 / 3)
    (∀ m n : ℤ, m ≠ n → (G m).inter (G n) ≤ CompSubset.botSubset ℝ) ∧
      (CompSubset.OpenMod.myhillUnion op).toBaseModulus.IsCovering := by
  let _ : Ineq ℤ := Ineq.ofEq ℤ
  let _ : IsDiscreteIneq ℤ := isDiscreteIneq_ofEq ℤ
  let G : SetoidFun ℤ (CompSubset ℝ) :=
    ⟨fun n : ℤ ↦ CompSubset.metricBall (n : ℝ) (1 / 3), fun h ↦ by subst h; rfl⟩
  let op : ∀ n : ℤ, (G n).OpenMod := fun n ↦ CompSubset.OpenMod.metricBall (n : ℝ) (1 / 3)
  have hdisj : ∀ m n : ℤ, m ≠ᵢ n → (G m).inter (G n) ≤ CompSubset.botSubset ℝ := by
    intro m n hmn
    have hnot : ∀ x : ℝ, ¬ (dist (m : ℝ) x < 1 / 3 ∧ dist (n : ℝ) x < 1 / 3) := by
      intro x ⟨hxm, hxn⟩
      rw [Real.dist_eq] at hxm hxn
      have hne : m ≠ n := hmn
      have hdiff : (1 : ℝ) ≤ |(m : ℝ) - (n : ℝ)| :=
        by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
      have htri : |(m : ℝ) - (n : ℝ)| ≤ |(m : ℝ) - x| + |(n : ℝ) - x| := by
        have hsub : (m : ℝ) - (n : ℝ) = ((m : ℝ) - x) - ((n : ℝ) - x) := by ring
        rw [hsub]; exact abs_sub _ _
      linarith
    exact ⟨fun x hx ↦ False.elim (hnot x hx), fun x _ ↦ real_not_lt_and_lt (hnot x)⟩
  exact ⟨hdisj, CompSubset.OpenMod.isCovering_myhillUnion hdisj
    (CompSubset.OpenMod.isFamilyExt_ofEq op)
    (fun n ↦ CompSubset.isCovering_metricBall (n : ℝ) (1 / 3))⟩

end Papers.arxiv_2312_17095
