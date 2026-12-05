/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Mielke, "Non-equilibrium steady
   states as saddle points and EDP-convergence for slow-fast gradient systems",
   arXiv:2303.07175, https://arxiv.org/abs/2303.07175, DOI: https://doi.org/10.1063/5.0149910.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Convex.FenchelRockafellar
public import PaperLib.Optimization.Minimax.SaddlePoint

import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.LocallyConvex.WeakSpace

/-!
# Port Gradient Systems, B-Functions, Slope Hulls, and Saddle Points for NESS

Core formalization of port gradient systems (PGS), non-equilibrium steady states (NESS),
B-functions, slope hulls, global saddle-point characterizations, and
constrained saddle-point problems. Examples, counterexamples,
Euler–Lagrange computations, and Appendix A existence results live in
`Papers.arxiv_2303_07175.SaddleExamples`.

## Main declarations

- Dissipation potentials & conjugates: `IsDissipPotential`, `dissipConj`, `dissipRate`,
  `dissipConj_nonneg`, `dissipConj_zero`, `dissipConj_lowerSemicontinuous`,
  `dissipConj_convex_epigraph`, `dissipConj_isProper`, `dissipConj_biconjugate_eq`,
  `fenchelYoung_dissipRate`, `dissipRate_eq_pairing_iff_mem_subdifferential`,
  `mem_subdifferential_dissipConj_iff`, `pairing_nonneg_of_mem_subdifferential_dissipConj`.
- Port gradient flow & NESS: `IsPortGradFlow`, `powerBalance`, `IsNESSEqn`, `IsNESS`,
  `isNESSEqn_iff_const_isPortGradFlow`, `isNESS_iff_const_isPortGradFlow`,
  `isNESSEqn_dissip_nonneg`, `ness_dissip_pos`.
- B-functions & slope hulls: `bFun`, `bFun_neg_deriv`, `bFun_zero`, `bFun_zero_le`,
  `slopeHull`, `slopeHull_nonneg`, `slopeHull_le_dissipConj`, `slopeHull_eq_of_isWeakSeqLsc`.
- Global saddle points & `\label{th:SaddleNESS}`: `IsGlobalSaddle`,
  `isGlobalSaddle_iff_isSaddlePointOn_neg`, `isGlobalSaddle_iff_isSaddlePointOn_swap`,
  `estimSP_a`, `estimSP_b`, `saddleNESS_mp`, `saddleNESS_mpr_of_forall_zero`,
  `saddleNESS_iff_of_stateIndep`, `saddleNESS_part_b`, `saddleNESS_part_c`.
- Constrained saddle points: `IsConstrainedSaddle`, `isConstrainedSaddle_iff_isSaddlePointOn`,
  `IsNullConstrainedSaddle`.

## Source correspondence

Anchored to `NESS_saddle20231005.ltx`:

- `\label{se:Intro}` (ltx:167–181): `IsDissipPotential`, `dissipConj`, `dissipRate`,
  `fenchelYoung_dissipRate`, `dissipRate_eq_pairing_iff_mem_subdifferential`,
  `mem_subdifferential_dissipConj_iff`.
- `\label{su:PGS.NESS}` (`\eqref{eq:PGS.GFE}`, `\eqref{eq:NESSeqn}`, ltx:569–602):
  `IsPortGradFlow`, `powerBalance`, `IsNESSEqn`, `IsNESS`, `isNESS_iff_const_isPortGradFlow`,
  `ness_dissip_pos`.
- `\label{su:ClassSP}` (`\eqref{eq:def.calL.ER}`, `\eqref{eq:Slope.Hull}`,
  `\eqref{eq:EstimSP}`, ltx:650–805): `bFun`, `slopeHull`,
  `IsGlobalSaddle`, `estimSP_a`, `estimSP_b`, `saddleNESS_mp`, `saddleNESS_mpr_of_forall_zero`,
  `saddleNESS_iff_of_stateIndep`, `saddleNESS_part_b`, `saddleNESS_part_c`.
- `\label{problem:CSPP}` (`\eqref{eq:CSPP}`, ltx:885–905): `IsConstrainedSaddle`,
  `IsNullConstrainedSaddle`.

## Formalization notes

`\label{th:SaddleNESS}`(a) (ltx:764–769): both directions of the stated equivalence fail without
extra hypotheses. For `⇒`, if `dissipConj R u (-DE u) = ⊤` for all `u`, then `bFun R DE ≡ ⊥` and
every pair is a global saddle point; assuming `∃ u₀, dissipConj R u₀ (-DE u₀) ≠ ⊤` repairs `⇒`
(`saddleNESS_mp`). For `⇐`, when `R` depends on `u`, `dissipConj R uBar ξBar = 0` does not force
`dissipConj R u ξBar = 0` at `u ≠ uBar`; assuming `∀ u, dissipConj R u ξBar = 0` repairs `⇐`
(`saddleNESS_mpr_of_forall_zero`), yielding an exact iff for state-independent dissipation
(`saddleNESS_iff_of_stateIndep`). Counterexamples live in
`Papers.arxiv_2303_07175.SaddleExamples`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2303_07175

private lemma ne_bot_of_nonneg {a : EReal} (ha : 0 ≤ a) : a ≠ ⊥ :=
  fun h ↦ by simp [h] at ha

private lemma ne_bot_of_le_of_ne_bot {a b : EReal} (ha : a ≠ ⊥) (hab : a ≤ b) : b ≠ ⊥ :=
  fun hb ↦ ha (le_bot_iff.mp (hb ▸ hab))

/-! ### Dissipation potentials, Legendre–Fenchel conjugates, and dissipation rate -/

section DissipationPotential

/-- A state-dependent dissipation potential $\mathcal{R} : X \times X \to [0, \infty]$: each
velocity slice $\mathcal{R}(u, \cdot)$ is nonnegative, vanishes at $0$, is lower semicontinuous,
and has convex real epigraph. -/
class IsDissipPotential {X : Type*} [AddCommMonoid X] [Module ℝ X] [TopologicalSpace X]
    (R : X → X → EReal) : Prop where
  /-- Dissipation potential is nonnegative everywhere. -/
  nonneg : ∀ u v, 0 ≤ R u v
  /-- Dissipation potential vanishes at zero velocity. -/
  zero_eq : ∀ u, R u 0 = 0
  /-- Velocity slice `R u` is lower semicontinuous for every state `u`. -/
  lowerSemicontinuous : ∀ u, LowerSemicontinuous (R u)
  /-- Real epigraph of `R u` is convex for every state `u`. -/
  convex_epigraph : ∀ u, Convex ℝ {p : X × ℝ | R u p.1 ≤ (p.2 : EReal)}

section BasicDissip

variable {X : Type*} [AddCommMonoid X] [Module ℝ X] [TopologicalSpace X]

/-- A dissipation potential never takes the value `⊥`. -/
theorem IsDissipPotential.ne_bot {R : X → X → EReal} (hR : IsDissipPotential R) (u v : X) :
    R u v ≠ ⊥ := ne_bot_of_nonneg (hR.nonneg u v)

/-- Every velocity slice `R u` of a dissipation potential is proper. -/
theorem IsDissipPotential.isProper {R : X → X → EReal} (hR : IsDissipPotential R) (u : X) :
    TauCeti.IsProper (R u) :=
  TauCeti.isProper_iff.mpr ⟨hR.ne_bot u, 0, by rw [hR.zero_eq u]; exact EReal.zero_ne_top⟩

/-- The dual dissipation potential $\mathcal{R}^*(u, \xi) = \sup_{v \in X} (\langle \xi, v \rangle
- \mathcal{R}(u, v))$. -/
def dissipConj (R : X → X → EReal) (u : X) (ξ : StrongDual ℝ X) : EReal :=
  TauCeti.fenchelConjugate TauCeti.strongDualPairing (R u) ξ

/-- Definitional equality for `dissipConj`. -/
theorem dissipConj_def (R : X → X → EReal) (u : X) (ξ : StrongDual ℝ X) :
    dissipConj R u ξ = TauCeti.fenchelConjugate TauCeti.strongDualPairing (R u) ξ := rfl

/-- Pointwise evaluation formula for `dissipConj`. -/
@[grind =]
theorem dissipConj_apply (R : X → X → EReal) (u : X) (ξ : StrongDual ℝ X) :
    dissipConj R u ξ = TauCeti.fenchelConjugate TauCeti.strongDualPairing (R u) ξ := rfl

/-- The dual dissipation potential `dissipConj R u` is nonnegative everywhere. -/
theorem dissipConj_nonneg {R : X → X → EReal} (hR : IsDissipPotential R) (u : X)
    (ξ : StrongDual ℝ X) : 0 ≤ dissipConj R u ξ := by
  have h := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing (R u) 0 ξ
  rw [TauCeti.strongDualPairing_apply, map_zero, hR.zero_eq u, EReal.coe_zero, sub_zero] at h
  exact h

/-- The dual dissipation potential `dissipConj R u` never takes the value `⊥`. -/
theorem dissipConj_ne_bot {R : X → X → EReal} (hR : IsDissipPotential R) (u : X)
    (ξ : StrongDual ℝ X) : dissipConj R u ξ ≠ ⊥ :=
  ne_bot_of_nonneg (dissipConj_nonneg hR u ξ)

/-- The dual dissipation potential vanishes at `ξ = 0`. -/
@[simp]
theorem dissipConj_zero {R : X → X → EReal} (hR : IsDissipPotential R) (u : X) :
    dissipConj R u 0 = 0 := by
  refine le_antisymm ?_ (dissipConj_nonneg hR u 0)
  rw [dissipConj_apply]
  refine TauCeti.fenchelConjugate_le TauCeti.strongDualPairing fun v ↦ ?_
  rw [TauCeti.strongDualPairing_apply, zero_apply, EReal.coe_zero, zero_sub,
    ← neg_zero, EReal.neg_le_neg_iff]
  exact hR.nonneg u v

/-- The dual dissipation potential `dissipConj R u` is proper. -/
theorem dissipConj_isProper {R : X → X → EReal} (hR : IsDissipPotential R) (u : X) :
    TauCeti.IsProper (dissipConj R u) :=
  TauCeti.isProper_iff.mpr
    ⟨dissipConj_ne_bot hR u, 0, by rw [dissipConj_zero hR u]; exact EReal.zero_ne_top⟩

/-- The real epigraph of `dissipConj R u` is convex. -/
theorem dissipConj_convex_epigraph (R : X → X → EReal) (u : X) :
    Convex ℝ {p : StrongDual ℝ X × ℝ | dissipConj R u p.1 ≤ (p.2 : EReal)} :=
  TauCeti.convex_epigraph_fenchelConjugate TauCeti.strongDualPairing (R u)

/-- The dissipation rate $\mathcal{D}(u, v, \xi) = \mathcal{R}(u, v) + \mathcal{R}^*(u, \xi)$. -/
def dissipRate (R : X → X → EReal) (u v : X) (ξ : StrongDual ℝ X) : EReal :=
  R u v + dissipConj R u ξ

/-- Definitional equality for `dissipRate`. -/
theorem dissipRate_def (R : X → X → EReal) (u v : X) (ξ : StrongDual ℝ X) :
    dissipRate R u v ξ = R u v + dissipConj R u ξ := rfl

/-- Pointwise evaluation formula for `dissipRate`. -/
@[grind =]
theorem dissipRate_apply (R : X → X → EReal) (u v : X) (ξ : StrongDual ℝ X) :
    dissipRate R u v ξ = R u v + dissipConj R u ξ := rfl

/-- The dissipation rate is nonnegative everywhere for a dissipation potential. -/
theorem dissipRate_nonneg {R : X → X → EReal} (hR : IsDissipPotential R) (u v : X)
    (ξ : StrongDual ℝ X) : 0 ≤ dissipRate R u v ξ :=
  add_nonneg (hR.nonneg u v) (dissipConj_nonneg hR u ξ)

/-- Fenchel–Young inequality:
$\langle \xi, v \rangle \le \mathcal{R}(u, v) + \mathcal{R}^*(u, \xi)$. -/
theorem fenchelYoung_dissipRate {R : X → X → EReal} (hR : IsDissipPotential R) (u v : X)
    (ξ : StrongDual ℝ X) : (ξ v : EReal) ≤ dissipRate R u v ξ := by
  rw [dissipRate_apply, dissipConj_apply, ← TauCeti.strongDualPairing_apply v ξ]
  exact TauCeti.le_add_fenchelConjugate TauCeti.strongDualPairing
    (hR.ne_bot u v) (dissipConj_ne_bot hR u ξ)

end BasicDissip

section GroupDissip

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]

/-- `dissipConj R u` is lower semicontinuous on `StrongDual ℝ X`. -/
theorem dissipConj_lowerSemicontinuous [ContinuousSMul ℝ X] (R : X → X → EReal) (u : X) :
    LowerSemicontinuous (dissipConj R u) := by
  have heq : dissipConj R u = TauCeti.fenchelConjugate TauCeti.strongDualPairing (R u) := rfl
  rw [heq]
  refine TauCeti.lowerSemicontinuous_fenchelConjugate TauCeti.strongDualPairing (fun v ↦ ?_) (R u)
  have hc : Continuous (fun ξ : StrongDual ℝ X ↦ ξ v) := continuous_eval_const v
  convert hc using 1
  ext ξ
  exact TauCeti.strongDualPairing_apply v ξ

/-- Fenchel–Young equality characterization:
$\mathcal{D}(u, v, \xi) = \langle \xi, v \rangle \iff \xi \in \partial_v \mathcal{R}(u, v)$. -/
theorem dissipRate_eq_pairing_iff_mem_subdifferential (R : X → X → EReal) (u v : X)
    (ξ : StrongDual ℝ X) :
    dissipRate R u v ξ = (ξ v : EReal) ↔
      ξ ∈ TauCeti.subdifferential TauCeti.strongDualPairing (R u) v := by
  rw [dissipRate_apply, dissipConj_apply, ← TauCeti.strongDualPairing_apply v ξ,
    TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq]

/-- Fenchel–Moreau biconjugate identity on a locally convex space:
$\mathcal{R}^{**}(u, v) = \mathcal{R}(u, v)$. -/
theorem dissipConj_biconjugate_eq [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    [LocallyConvexSpace ℝ X] {R : X → X → EReal} (hR : IsDissipPotential R) (u : X) :
    TauCeti.fenchelConjugate TauCeti.strongDualPairing.flip (dissipConj R u) = R u := by
  have heq : dissipConj R u = TauCeti.fenchelConjugate TauCeti.strongDualPairing (R u) := rfl
  rw [heq]
  exact TauCeti.fenchelConjugate_flip_fenchelConjugate_eq
    (fun ℓ ↦ ⟨ℓ, fun x ↦ TauCeti.strongDualPairing_apply x ℓ⟩)
    (hR.convex_epigraph u) (hR.lowerSemicontinuous u) (hR.ne_bot u)

/-- Conjugate–subgradient reciprocity:
$v \in \partial_\xi \mathcal{R}^*(u, \xi) \iff \xi \in \partial_v \mathcal{R}(u, v)$. -/
theorem mem_subdifferential_dissipConj_iff [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    [LocallyConvexSpace ℝ X] {R : X → X → EReal} (hR : IsDissipPotential R) (u v : X)
    (ξ : StrongDual ℝ X) :
    v ∈ TauCeti.subdifferential TauCeti.strongDualPairing.flip (dissipConj R u) ξ ↔
      ξ ∈ TauCeti.subdifferential TauCeti.strongDualPairing (R u) v := by
  rw [TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq,
    TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq, dissipConj_apply,
    congrFun (dissipConj_biconjugate_eq hR u) v, LinearMap.flip_apply, add_comm]

/-- If $v \in \partial_\xi \mathcal{R}^*(u, \xi)$, then $\langle \xi, v \rangle \ge 0$. -/
theorem pairing_nonneg_of_mem_subdifferential_dissipConj {R : X → X → EReal}
    (hR : IsDissipPotential R) {u v : X} {ξ : StrongDual ℝ X}
    (hv : v ∈ TauCeti.subdifferential TauCeti.strongDualPairing.flip (dissipConj R u) ξ) :
    0 ≤ ξ v := by
  have hsub := TauCeti.add_le_of_mem_subdifferential TauCeti.strongDualPairing.flip hv
    (0 : StrongDual ℝ X)
  rw [dissipConj_zero hR u, zero_sub, LinearMap.flip_apply, map_neg,
    TauCeti.strongDualPairing_apply, EReal.coe_neg] at hsub
  have hle : (0 : EReal) - (ξ v : EReal) ≤ 0 := by
    calc (0 : EReal) - (ξ v : EReal)
        = (0 : EReal) + -(ξ v : EReal) := sub_eq_add_neg _ _
      _ ≤ dissipConj R u ξ + -(ξ v : EReal) :=
          add_le_add (dissipConj_nonneg hR u ξ) le_rfl
      _ ≤ 0 := hsub
  rw [zero_sub, ← neg_zero, EReal.neg_le_neg_iff, EReal.coe_nonneg] at hle
  exact hle

end GroupDissip

end DissipationPotential

/-! ### Port gradient flow, power balance, and NESS -/

section PortGradientFlow

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Solution of the port gradient-flow equation `\eqref{eq:PGS.GFE}`:
$\dot u(t) + P y(t) \in \partial_\xi \mathcal{R}^*(u(t), -\mathrm{D}\mathcal{E}(u(t)))$ and
$P^* \mathrm{D}\mathcal{E}(u(t)) = -\eta(t)$ for all $t \in \mathbb{R}$. -/
def IsPortGradFlow (R : X → X → EReal) (DE : X → StrongDual ℝ X) (P : Y →L[ℝ] X)
    (u u' : ℝ → X) (y : ℝ → Y) (η : ℝ → StrongDual ℝ Y) : Prop :=
  ∀ t : ℝ, HasDerivAt u (u' t) t ∧
    u' t + P (y t) ∈
      TauCeti.subdifferential TauCeti.strongDualPairing.flip (dissipConj R (u t)) (-DE (u t)) ∧
    ContinuousLinearMap.precomp ℝ P (DE (u t)) = -η t

/-- Definitional equality for `IsPortGradFlow`. -/
theorem isPortGradFlow_def (R : X → X → EReal) (DE : X → StrongDual ℝ X) (P : Y →L[ℝ] X)
    (u u' : ℝ → X) (y : ℝ → Y) (η : ℝ → StrongDual ℝ Y) :
    IsPortGradFlow R DE P u u' y η =
      (∀ t : ℝ, HasDerivAt u (u' t) t ∧
        u' t + P (y t) ∈ TauCeti.subdifferential TauCeti.strongDualPairing.flip
          (dissipConj R (u t)) (-DE (u t)) ∧
        ContinuousLinearMap.precomp ℝ P (DE (u t)) = -η t) := rfl

/-- Logical characterization of `IsPortGradFlow`. -/
@[grind =]
theorem isPortGradFlow_iff {R : X → X → EReal} {DE : X → StrongDual ℝ X} {P : Y →L[ℝ] X}
    {u u' : ℝ → X} {y : ℝ → Y} {η : ℝ → StrongDual ℝ Y} :
    IsPortGradFlow R DE P u u' y η ↔
      ∀ t : ℝ, HasDerivAt u (u' t) t ∧
        u' t + P (y t) ∈ TauCeti.subdifferential TauCeti.strongDualPairing.flip
          (dissipConj R (u t)) (-DE (u t)) ∧
        ContinuousLinearMap.precomp ℝ P (DE (u t)) = -η t := Iff.rfl

/-- **Power balance along port gradient flows**:
$\frac{\mathrm{d}}{\mathrm{d}t}\mathcal{E}(u(t)) = -\langle -\mathrm{D}\mathcal{E}(u(t)),
\dot u(t) + P y(t)\rangle + \langle \eta(t), y(t)\rangle$ with
$\langle -\mathrm{D}\mathcal{E}(u(t)), \dot u(t) + P y(t)\rangle \ge 0$. -/
theorem powerBalance {R : X → X → EReal} (hR : IsDissipPotential R)
    {E : X → ℝ} {DE : X → StrongDual ℝ X} {P : Y →L[ℝ] X}
    {u u' : ℝ → X} {y : ℝ → Y} {η : ℝ → StrongDual ℝ Y}
    (hflow : IsPortGradFlow R DE P u u' y η) {t : ℝ}
    (hE : HasFDerivAt E (DE (u t)) (u t)) :
    HasDerivAt (fun s ↦ E (u s)) (-((-DE (u t)) (u' t + P (y t))) + η t (y t)) t ∧
      0 ≤ (-DE (u t)) (u' t + P (y t)) := by
  obtain ⟨hu, hsub, hport⟩ := hflow t
  have hcomp : HasDerivAt (fun s ↦ E (u s)) (DE (u t) (u' t)) t := hE.comp_hasDerivAt t hu
  have hval : DE (u t) (u' t) = -((-DE (u t)) (u' t + P (y t))) + η t (y t) := by
    have hpy : DE (u t) (P (y t)) = -η t (y t) := by
      simpa only [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply,
        neg_apply] using congrArg (fun f : StrongDual ℝ Y ↦ f (y t)) hport
    simp only [neg_apply, map_add, neg_add_rev, neg_neg, hpy]
    ring
  rw [hval] at hcomp
  exact ⟨hcomp, pairing_nonneg_of_mem_subdifferential_dissipConj hR hsub⟩

/-- The algebraic NESS equations `\eqref{eq:NESSeqn}`:
$P y \in \partial_\xi \mathcal{R}^*(u, -\mathrm{D}\mathcal{E}(u))$ and
$P^* \mathrm{D}\mathcal{E}(u) = -\eta$. -/
def IsNESSEqn (R : X → X → EReal) (DE : X → StrongDual ℝ X) (P : Y →L[ℝ] X)
    (u : X) (y : Y) (η : StrongDual ℝ Y) : Prop :=
  P y ∈ TauCeti.subdifferential TauCeti.strongDualPairing.flip (dissipConj R u) (-DE u) ∧
    ContinuousLinearMap.precomp ℝ P (DE u) = -η

/-- Definitional equality for `IsNESSEqn`. -/
theorem isNESSEqn_def (R : X → X → EReal) (DE : X → StrongDual ℝ X) (P : Y →L[ℝ] X)
    (u : X) (y : Y) (η : StrongDual ℝ Y) :
    IsNESSEqn R DE P u y η =
      (P y ∈ TauCeti.subdifferential TauCeti.strongDualPairing.flip (dissipConj R u) (-DE u) ∧
        ContinuousLinearMap.precomp ℝ P (DE u) = -η) := rfl

/-- Logical characterization of `IsNESSEqn`. -/
@[simp, grind =]
theorem isNESSEqn_iff {R : X → X → EReal} {DE : X → StrongDual ℝ X} {P : Y →L[ℝ] X}
    {u : X} {y : Y} {η : StrongDual ℝ Y} :
    IsNESSEqn R DE P u y η ↔
      P y ∈ TauCeti.subdifferential TauCeti.strongDualPairing.flip (dissipConj R u) (-DE u) ∧
        ContinuousLinearMap.precomp ℝ P (DE u) = -η := Iff.rfl

/-- A state $u \in X$ is a *non-equilibrium steady state* (NESS) if constant `(y, η)` solve
`\eqref{eq:NESSeqn}` with $\langle \eta, y \rangle \neq 0$. -/
def IsNESS (R : X → X → EReal) (DE : X → StrongDual ℝ X) (P : Y →L[ℝ] X) (u : X) : Prop :=
  ∃ (y : Y) (η : StrongDual ℝ Y), IsNESSEqn R DE P u y η ∧ η y ≠ 0

/-- Definitional equality for `IsNESS`. -/
theorem isNESS_def (R : X → X → EReal) (DE : X → StrongDual ℝ X) (P : Y →L[ℝ] X) (u : X) :
    IsNESS R DE P u =
      (∃ (y : Y) (η : StrongDual ℝ Y), IsNESSEqn R DE P u y η ∧ η y ≠ 0) := rfl

/-- Logical characterization of `IsNESS`. -/
@[grind =]
theorem isNESS_iff {R : X → X → EReal} {DE : X → StrongDual ℝ X} {P : Y →L[ℝ] X} {u : X} :
    IsNESS R DE P u ↔ ∃ (y : Y) (η : StrongDual ℝ Y), IsNESSEqn R DE P u y η ∧ η y ≠ 0 :=
  Iff.rfl

/-- Constant trajectories satisfy `IsPortGradFlow` iff `(u, y, η)` solves `IsNESSEqn`. -/
theorem isNESSEqn_iff_const_isPortGradFlow {R : X → X → EReal} {DE : X → StrongDual ℝ X}
    {P : Y →L[ℝ] X} {u : X} {y : Y} {η : StrongDual ℝ Y} :
    IsNESSEqn R DE P u y η ↔
      IsPortGradFlow R DE P (fun _ ↦ u) (fun _ ↦ 0) (fun _ ↦ y) (fun _ ↦ η) := by
  rw [isNESSEqn_iff, isPortGradFlow_iff]
  refine ⟨fun ⟨hsub, hport⟩ t ↦ ⟨hasDerivAt_const t u, by simpa using hsub, hport⟩,
    fun h ↦ let ⟨_, hsub, hport⟩ := h 0; ⟨by simpa using hsub, hport⟩⟩

/-- `u` is a NESS iff $t \mapsto u$ solves `IsPortGradFlow` for constant `(y, η)` with
$\langle \eta, y \rangle \neq 0$. -/
theorem isNESS_iff_const_isPortGradFlow {R : X → X → EReal} {DE : X → StrongDual ℝ X}
    {P : Y →L[ℝ] X} {u : X} :
    IsNESS R DE P u ↔
      ∃ (y : Y) (η : StrongDual ℝ Y),
        IsPortGradFlow R DE P (fun _ ↦ u) (fun _ ↦ 0) (fun _ ↦ y) (fun _ ↦ η) ∧ η y ≠ 0 := by
  simp only [isNESS_iff, isNESSEqn_iff_const_isPortGradFlow]

/-- Any solution of `IsNESSEqn` satisfies $\langle \eta, y \rangle =
\langle -\mathrm{D}\mathcal{E}(u), P y \rangle \ge 0$. -/
theorem isNESSEqn_dissip_nonneg {R : X → X → EReal} (hR : IsDissipPotential R)
    {DE : X → StrongDual ℝ X} {P : Y →L[ℝ] X} {u : X} {y : Y} {η : StrongDual ℝ Y}
    (hness : IsNESSEqn R DE P u y η) : η y = (-DE u) (P y) ∧ 0 ≤ η y := by
  obtain ⟨hsub, hport⟩ := hness
  have heq : η y = (-DE u) (P y) := by
    have hcongr := congrArg (fun f : StrongDual ℝ Y ↦ f y) hport
    simp only [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply,
      neg_apply] at hcongr ⊢
    linarith
  exact ⟨heq, heq ▸ pairing_nonneg_of_mem_subdifferential_dissipConj hR hsub⟩

/-- Every NESS strictly dissipates energy: $\langle \eta, y \rangle > 0$. -/
theorem ness_dissip_pos {R : X → X → EReal} (hR : IsDissipPotential R)
    {DE : X → StrongDual ℝ X} {P : Y →L[ℝ] X} {u : X} (hness : IsNESS R DE P u) :
    ∃ (y : Y) (η : StrongDual ℝ Y), IsNESSEqn R DE P u y η ∧ 0 < η y := by
  obtain ⟨y, η, heqn, hne⟩ := hness
  exact ⟨y, η, heqn, lt_of_le_of_ne (isNESSEqn_dissip_nonneg hR heqn).2 hne.symm⟩

end PortGradientFlow

/-! ### B-function and slope hull -/

section BFunctionAndSlopeHull

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]

/-- The B-function $\mathfrak{B}_{\mathcal{E},\mathcal{R}}(u, \xi) =
\mathcal{R}^*(u, \xi) - \mathcal{R}^*(u, -\mathrm{D}\mathcal{E}(u))$. -/
def bFun (R : X → X → EReal) (DE : X → StrongDual ℝ X) (u : X) (ξ : StrongDual ℝ X) : EReal :=
  dissipConj R u ξ - dissipConj R u (-DE u)

/-- Definitional equality for `bFun`. -/
theorem bFun_def (R : X → X → EReal) (DE : X → StrongDual ℝ X) (u : X) (ξ : StrongDual ℝ X) :
    bFun R DE u ξ = dissipConj R u ξ - dissipConj R u (-DE u) := rfl

/-- Pointwise evaluation formula for `bFun`. -/
@[grind =]
theorem bFun_apply (R : X → X → EReal) (DE : X → StrongDual ℝ X) (u : X) (ξ : StrongDual ℝ X) :
    bFun R DE u ξ = dissipConj R u ξ - dissipConj R u (-DE u) := rfl

/-- Along $\xi = -\mathrm{D}\mathcal{E}(u)$, `bFun` vanishes whenever the slope is finite. -/
@[simp]
theorem bFun_neg_deriv {R : X → X → EReal} (hR : IsDissipPotential R) (DE : X → StrongDual ℝ X)
    (u : X) (htop : dissipConj R u (-DE u) ≠ ⊤) : bFun R DE u (-DE u) = 0 := by
  rw [bFun_apply]
  lift dissipConj R u (-DE u) to ℝ using ⟨htop, dissipConj_ne_bot hR u (-DE u)⟩ with r
  norm_cast
  exact sub_self r

/-- Evaluating `bFun R DE u` at `0` yields `-dissipConj R u (-DE u)`. -/
theorem bFun_zero {R : X → X → EReal} (hR : IsDissipPotential R) (DE : X → StrongDual ℝ X)
    (u : X) : bFun R DE u 0 = -dissipConj R u (-DE u) := by
  rw [bFun_apply, dissipConj_zero hR u, zero_sub]

/-- `ξ = 0` globally minimizes `bFun R DE u` over `StrongDual ℝ X`. -/
theorem bFun_zero_le {R : X → X → EReal} (hR : IsDissipPotential R) (DE : X → StrongDual ℝ X)
    (u : X) (ξ : StrongDual ℝ X) : bFun R DE u 0 ≤ bFun R DE u ξ := by
  rw [bFun_apply, bFun_apply, dissipConj_zero hR u]
  exact EReal.sub_le_sub (dissipConj_nonneg hR u ξ) le_rfl

/-- Weak lower semicontinuous slope hull `\eqref{eq:Slope.Hull}`:
$\mathcal{S}_{\mathcal{R}}(u) = \inf \{ \liminf_n \mathcal{R}^*(v_n, -\mathrm{D}\mathcal{E}(v_n))
\mid v_n \rightharpoonup u,\; v_n \in \mathrm{dom}(\mathrm{D}\mathcal{E}) \}$. -/
def slopeHull (R : X → X → EReal) (DE : X → StrongDual ℝ X) (domDE : Set X) (u : X) : EReal :=
  sInf {r : EReal | ∃ v : ℕ → X, (∀ n, v n ∈ domDE) ∧
    Tendsto (fun n ↦ toWeakSpace ℝ X (v n)) atTop (𝓝 (toWeakSpace ℝ X u)) ∧
    r = liminf (fun n ↦ dissipConj R (v n) (-DE (v n))) atTop}

/-- Definitional equality for `slopeHull`. -/
theorem slopeHull_def (R : X → X → EReal) (DE : X → StrongDual ℝ X) (domDE : Set X) (u : X) :
    slopeHull R DE domDE u =
      sInf {r : EReal | ∃ v : ℕ → X, (∀ n, v n ∈ domDE) ∧
        Tendsto (fun n ↦ toWeakSpace ℝ X (v n)) atTop (𝓝 (toWeakSpace ℝ X u)) ∧
        r = liminf (fun n ↦ dissipConj R (v n) (-DE (v n))) atTop} := rfl

/-- The slope hull is nonnegative everywhere for a dissipation potential. -/
theorem slopeHull_nonneg {R : X → X → EReal} (hR : IsDissipPotential R) (DE : X → StrongDual ℝ X)
    (domDE : Set X) (u : X) : 0 ≤ slopeHull R DE domDE u := by
  rw [slopeHull_def]
  refine le_sInf ?_
  rintro _ ⟨v, _, _, rfl⟩
  exact le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall fun n ↦
    dissipConj_nonneg hR (v n) (-DE (v n)))

/-- At $u \in \mathrm{dom}(\mathrm{D}\mathcal{E})$, the slope hull is bounded above by
`dissipConj R u (-DE u)`. -/
theorem slopeHull_le_dissipConj (R : X → X → EReal) (DE : X → StrongDual ℝ X) (domDE : Set X)
    {u : X} (hu : u ∈ domDE) : slopeHull R DE domDE u ≤ dissipConj R u (-DE u) := by
  rw [slopeHull_def]
  exact sInf_le ⟨fun _ ↦ u, fun _ ↦ hu, tendsto_const_nhds, by simp [liminf_const]⟩

/-- When $v \mapsto \mathcal{R}^*(v, -\mathrm{D}\mathcal{E}(v))$ is sequentially weakly lower
semicontinuous at $u \in \mathrm{dom}(\mathrm{D}\mathcal{E})$, `slopeHull` equals `dissipConj`. -/
theorem slopeHull_eq_of_isWeakSeqLsc (R : X → X → EReal) (DE : X → StrongDual ℝ X)
    (domDE : Set X) {u : X} (hu : u ∈ domDE)
    (hlsc : ∀ v : ℕ → X, (∀ n, v n ∈ domDE) →
      Tendsto (fun n ↦ toWeakSpace ℝ X (v n)) atTop (𝓝 (toWeakSpace ℝ X u)) →
      dissipConj R u (-DE u) ≤ liminf (fun n ↦ dissipConj R (v n) (-DE (v n))) atTop) :
    slopeHull R DE domDE u = dissipConj R u (-DE u) := by
  refine le_antisymm (slopeHull_le_dissipConj R DE domDE hu) ?_
  rw [slopeHull_def]
  refine le_sInf ?_
  rintro _ ⟨v, hv_dom, hv_lim, rfl⟩
  exact hlsc v hv_dom hv_lim

end BFunctionAndSlopeHull

/-! ### Global saddle points and characterization -/

section GlobalSaddle

/-- Global saddle point of $B : X \to Y \to \overline{\mathbb{R}}$ in the B-function convention:
$B(u, \bar y) \le B(\bar u, \bar y) \le B(\bar u, y)$ for all $u \in X, y \in Y$. -/
def IsGlobalSaddle {X Y : Type*} (B : X → Y → EReal) (uBar : X) (yBar : Y) : Prop :=
  ∀ (u : X) (y : Y), B u yBar ≤ B uBar yBar ∧ B uBar yBar ≤ B uBar y

/-- Definitional equality for `IsGlobalSaddle`. -/
theorem isGlobalSaddle_def {X Y : Type*} (B : X → Y → EReal) (uBar : X) (yBar : Y) :
    IsGlobalSaddle B uBar yBar =
      (∀ (u : X) (y : Y), B u yBar ≤ B uBar yBar ∧ B uBar yBar ≤ B uBar y) := rfl

/-- Logical characterization of `IsGlobalSaddle`. -/
@[simp, grind =]
theorem isGlobalSaddle_iff {X Y : Type*} {B : X → Y → EReal} {uBar : X} {yBar : Y} :
    IsGlobalSaddle B uBar yBar ↔
      ∀ (u : X) (y : Y), B u yBar ≤ B uBar yBar ∧ B uBar yBar ≤ B uBar y := Iff.rfl

/-- Bridge to Mathlib's `IsSaddlePointOn` via negation `L(u, y) = -B(u, y)`. -/
theorem isGlobalSaddle_iff_isSaddlePointOn_neg {X Y : Type*} {B : X → Y → EReal}
    {uBar : X} {yBar : Y} :
    IsGlobalSaddle B uBar yBar ↔
      IsSaddlePointOn Set.univ Set.univ (fun u y ↦ -B u y) uBar yBar := by
  refine ⟨fun h u _ y _ ↦ EReal.neg_le_neg_iff.mpr ((h u y).1.trans (h u y).2), fun h u y ↦ ?_⟩
  have h1 : -B uBar y ≤ -B uBar yBar := h uBar (mem_univ _) y (mem_univ _)
  have h2 : -B uBar yBar ≤ -B u yBar := h u (mem_univ _) yBar (mem_univ _)
  rw [EReal.neg_le_neg_iff] at h1 h2
  exact ⟨h2, h1⟩

/-- Bridge to Mathlib's `IsSaddlePointOn` via argument swap `(y, u) ↦ B u y`. -/
theorem isGlobalSaddle_iff_isSaddlePointOn_swap {X Y : Type*} {B : X → Y → EReal}
    {uBar : X} {yBar : Y} :
    IsGlobalSaddle B uBar yBar ↔
      IsSaddlePointOn Set.univ Set.univ (fun y u ↦ B u y) yBar uBar :=
  ⟨fun h y _ u _ ↦ (h u y).1.trans (h u y).2,
    fun h u y ↦ ⟨h yBar (mem_univ _) u (mem_univ _), h y (mem_univ _) uBar (mem_univ _)⟩⟩

/-- Weak minimax inequality `\eqref{eq:EstimSP.a}` for B-functions. -/
theorem estimSP_a {X Y : Type*} (B : X → Y → EReal) :
    (⨆ u : X, ⨅ y : Y, B u y) ≤ (⨅ y : Y, ⨆ u : X, B u y) :=
  iSup_le fun u ↦ le_iInf fun y ↦ (iInf_le (B u) y).trans (le_iSup (fun u' ↦ B u' y) u)

/-- Strong minimax equality `\eqref{eq:EstimSP.b}` at any global saddle point. -/
theorem estimSP_b {X Y : Type*} {B : X → Y → EReal} {uBar : X} {yBar : Y}
    (hs : IsGlobalSaddle B uBar yBar) :
    (⨆ u : X, ⨅ y : Y, B u y) = B uBar yBar ∧ B uBar yBar = (⨅ y : Y, ⨆ u : X, B u y) := by
  have hs' := isGlobalSaddle_iff_isSaddlePointOn_swap.mp hs
  obtain ⟨hinf_sup, hsup_inf⟩ := isSaddlePointOn_value (mem_univ yBar) (mem_univ uBar) hs'
  simp only [mem_univ, iSup_pos, iInf_pos] at hinf_sup hsup_inf
  exact ⟨hsup_inf, hinf_sup.symm⟩

section SaddleNESS

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]

/-- Repaired forward direction of `\ref{th:SaddleNESS}`(a) under existence of one finite slope
point `u₀`. -/
theorem saddleNESS_mp {R : X → X → EReal} (hR : IsDissipPotential R)
    {DE : X → StrongDual ℝ X} {uBar : X} {ξBar : StrongDual ℝ X}
    (hfin : ∃ u₀ : X, dissipConj R u₀ (-DE u₀) ≠ ⊤)
    (hs : IsGlobalSaddle (bFun R DE) uBar ξBar) :
    dissipConj R uBar ξBar = 0 ∧ dissipConj R uBar (-DE uBar) ≠ ⊤ ∧
      ∀ u : X, dissipConj R uBar (-DE uBar) ≤ dissipConj R u (-DE u) := by
  obtain ⟨u₀, hu₀_top⟩ := hfin
  have hu₀_ne_bot : bFun R DE u₀ ξBar ≠ ⊥ := by
    rw [bFun_apply]
    lift dissipConj R u₀ (-DE u₀) to ℝ using ⟨hu₀_top, dissipConj_ne_bot hR u₀ (-DE u₀)⟩ with r₀
    have hge := EReal.sub_le_sub (dissipConj_nonneg hR u₀ ξBar) (le_refl (r₀ : EReal))
    rw [zero_sub, ← EReal.coe_neg] at hge
    exact ne_bot_of_le_of_ne_bot (EReal.coe_ne_bot (-r₀)) hge
  have huBar_ne_bot : bFun R DE uBar ξBar ≠ ⊥ :=
    ne_bot_of_le_of_ne_bot hu₀_ne_bot (hs u₀ ξBar).1
  have huBar_top : dissipConj R uBar (-DE uBar) ≠ ⊤ := fun htop ↦
    huBar_ne_bot (by rw [bFun_apply, htop]; exact EReal.sub_top _)
  obtain ⟨rBar, hrBar⟩ : ∃ r : ℝ, dissipConj R uBar (-DE uBar) = r :=
    ⟨_, (EReal.coe_toReal huBar_top (dissipConj_ne_bot hR uBar (-DE uBar))).symm⟩
  have hle_zero := (hs uBar 0).2
  rw [bFun_apply, bFun_zero hR DE uBar, hrBar] at hle_zero
  have hξ_zero : dissipConj R uBar ξBar = 0 := by
    refine le_antisymm ?_ (dissipConj_nonneg hR uBar ξBar)
    rcases eq_or_ne (dissipConj R uBar ξBar) ⊤ with htop | htop
    · rw [htop, EReal.top_sub_coe] at hle_zero
      exact False.elim (EReal.coe_ne_top (-rBar) (top_le_iff.mp hle_zero))
    · lift dissipConj R uBar ξBar to ℝ using ⟨htop, dissipConj_ne_bot hR uBar ξBar⟩ with s
      rw [← EReal.coe_sub, ← EReal.coe_neg, EReal.coe_le_coe_iff] at hle_zero
      norm_cast
      linarith
  refine ⟨hξ_zero, huBar_top, fun u ↦ ?_⟩
  rcases eq_or_ne (dissipConj R u (-DE u)) ⊤ with hutop | hutop
  · rw [hutop]; exact le_top
  · obtain ⟨ru, hru⟩ : ∃ r : ℝ, dissipConj R u (-DE u) = r :=
      ⟨_, (EReal.coe_toReal hutop (dissipConj_ne_bot hR u (-DE u))).symm⟩
    have hle_u := (hs u ξBar).1
    rw [bFun_apply, bFun_apply, hξ_zero, zero_sub, hrBar, hru] at hle_u
    have hge := EReal.sub_le_sub (dissipConj_nonneg hR u ξBar) (le_refl (ru : EReal))
    rw [zero_sub, ← EReal.coe_neg] at hge
    have hcmp := hge.trans hle_u
    rw [← EReal.coe_neg, EReal.coe_le_coe_iff] at hcmp
    rw [hrBar, hru, EReal.coe_le_coe_iff]
    linarith

/-- Repaired converse of `\ref{th:SaddleNESS}`(a) when `dissipConj R u ξBar = 0` for all `u`. -/
theorem saddleNESS_mpr_of_forall_zero {R : X → X → EReal} (hR : IsDissipPotential R)
    {DE : X → StrongDual ℝ X} {uBar : X} {ξBar : StrongDual ℝ X}
    (hξ : ∀ u : X, dissipConj R u ξBar = 0)
    (hmin : ∀ u : X, dissipConj R uBar (-DE uBar) ≤ dissipConj R u (-DE u)) :
    IsGlobalSaddle (bFun R DE) uBar ξBar := by
  intro u ξ
  have huBar_eq : bFun R DE uBar ξBar = -dissipConj R uBar (-DE uBar) := by
    rw [bFun_apply, hξ uBar, zero_sub]
  refine ⟨?_, ?_⟩
  · rw [bFun_apply, hξ u, zero_sub, huBar_eq]
    exact EReal.neg_le_neg_iff.mpr (hmin u)
  · rw [huBar_eq, bFun_apply]
    simpa only [zero_sub] using
      EReal.sub_le_sub (dissipConj_nonneg hR uBar ξ) (le_refl (dissipConj R uBar (-DE uBar)))

/-- Exact iff characterization of `\ref{th:SaddleNESS}`(a) for state-independent dissipation. -/
theorem saddleNESS_iff_of_stateIndep {R₀ : X → EReal}
    (hR : IsDissipPotential (fun _ ↦ R₀)) {DE : X → StrongDual ℝ X}
    {uBar : X} {ξBar : StrongDual ℝ X}
    (hfin : ∃ u₀ : X, dissipConj (fun _ ↦ R₀) u₀ (-DE u₀) ≠ ⊤) :
    IsGlobalSaddle (bFun (fun _ ↦ R₀) DE) uBar ξBar ↔
      dissipConj (fun _ ↦ R₀) uBar ξBar = 0 ∧
        dissipConj (fun _ ↦ R₀) uBar (-DE uBar) ≠ ⊤ ∧
        ∀ u : X, dissipConj (fun _ ↦ R₀) uBar (-DE uBar) ≤ dissipConj (fun _ ↦ R₀) u (-DE u) :=
  ⟨saddleNESS_mp hR hfin, fun ⟨hξ, _, hmin⟩ ↦
    saddleNESS_mpr_of_forall_zero hR (fun u ↦ by simpa only [dissipConj_apply] using hξ) hmin⟩

/-- Part (b) of `\ref{th:SaddleNESS}`: existence of an equilibrium `DE uStar = 0` forces
`dissipConj R uBar ξBar = 0`, `dissipConj R uBar (-DE uBar) = 0`, and
`bFun R DE uBar ξBar = 0`. -/
theorem saddleNESS_part_b {R : X → X → EReal} (hR : IsDissipPotential R)
    {DE : X → StrongDual ℝ X} {uBar : X} {ξBar : StrongDual ℝ X}
    (heq : ∃ uStar : X, DE uStar = 0)
    (hs : IsGlobalSaddle (bFun R DE) uBar ξBar) :
    dissipConj R uBar ξBar = 0 ∧ dissipConj R uBar (-DE uBar) = 0 ∧
      bFun R DE uBar ξBar = 0 := by
  obtain ⟨uStar, huStar⟩ := heq
  have hfin : ∃ u₀ : X, dissipConj R u₀ (-DE u₀) ≠ ⊤ :=
    ⟨uStar, by rw [huStar, neg_zero, dissipConj_zero hR uStar]; exact EReal.zero_ne_top⟩
  obtain ⟨hξ, -, hmin⟩ := saddleNESS_mp hR hfin hs
  have hmin_zero : dissipConj R uBar (-DE uBar) = 0 := by
    refine le_antisymm ?_ (dissipConj_nonneg hR uBar (-DE uBar))
    calc dissipConj R uBar (-DE uBar)
        ≤ dissipConj R uStar (-DE uStar) := hmin uStar
      _ = 0 := by rw [huStar, neg_zero, dissipConj_zero hR uStar]
  exact ⟨hξ, hmin_zero, by rw [bFun_apply, hξ, hmin_zero, sub_zero]⟩

private lemma eq_zero_of_dissipConj_eq_zero_of_strictConvexOn {R : X → X → EReal}
    (hR : IsDissipPotential R) {u : X}
    (hsconv : StrictConvexOn ℝ {ξ | dissipConj R u ξ ≠ ⊤} (fun ξ ↦ (dissipConj R u ξ).toReal))
    {ξ : StrongDual ℝ X} (hξ : dissipConj R u ξ = 0) : ξ = 0 := by
  by_contra hne
  have hmem_ξ : ξ ∈ {η | dissipConj R u η ≠ ⊤} := by
    change dissipConj R u ξ ≠ ⊤; rw [hξ]; exact EReal.zero_ne_top
  have hmem_0 : (0 : StrongDual ℝ X) ∈ {η | dissipConj R u η ≠ ⊤} := by
    change dissipConj R u 0 ≠ ⊤; rw [dissipConj_zero hR u]; exact EReal.zero_ne_top
  have hstrict := hsconv.2 hmem_ξ hmem_0 hne (show (0 : ℝ) < 1 / 2 by norm_num)
    (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  simp only [hξ, dissipConj_zero hR u, EReal.toReal_zero, smul_eq_mul, mul_zero,
    add_zero] at hstrict
  have hnonneg : (0 : ℝ) ≤ (dissipConj R u ((1 / 2 : ℝ) • ξ + (1 / 2 : ℝ) • 0)).toReal :=
    EReal.toReal_nonneg (dissipConj_nonneg hR u _)
  linarith

/-- Part (c) of `\ref{th:SaddleNESS}`: adding strict convexity of `dissipConj R u` on its
effective domain forces `ξBar = 0` and `DE uBar = 0`. -/
theorem saddleNESS_part_c {R : X → X → EReal} (hR : IsDissipPotential R)
    {DE : X → StrongDual ℝ X} {uBar : X} {ξBar : StrongDual ℝ X}
    (heq : ∃ uStar : X, DE uStar = 0)
    (hsconv : ∀ u : X, StrictConvexOn ℝ {ξ | dissipConj R u ξ ≠ ⊤}
      (fun ξ ↦ (dissipConj R u ξ).toReal))
    (hs : IsGlobalSaddle (bFun R DE) uBar ξBar) : ξBar = 0 ∧ DE uBar = 0 := by
  obtain ⟨hξ, hDE, -⟩ := saddleNESS_part_b hR heq hs
  exact ⟨eq_zero_of_dissipConj_eq_zero_of_strictConvexOn hR (hsconv uBar) hξ,
    neg_eq_zero.mp (eq_zero_of_dissipConj_eq_zero_of_strictConvexOn hR (hsconv uBar) hDE)⟩

end SaddleNESS

end GlobalSaddle

/-! ### Constrained saddle-point problem -/

section ConstrainedSaddle

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Constrained saddle-point problem (`\ref{problem:CSPP}`, `\eqref{eq:CSPP}`):
$P^*\mathrm{D}\mathcal{E}(\bar u_\eta) = -\eta$, $P^* \bar\xi_\eta = \eta$, and
$\mathfrak{B}(u, \bar\xi_\eta) \le \mathfrak{B}(\bar u_\eta, \bar\xi_\eta) \le
\mathfrak{B}(\bar u_\eta, \xi)$ for all feasible $(u, \xi)$. -/
def IsConstrainedSaddle (R : X → X → EReal) (DE : X → StrongDual ℝ X) (P : Y →L[ℝ] X)
    (η : StrongDual ℝ Y) (uBar : X) (ξBar : StrongDual ℝ X) : Prop :=
  ContinuousLinearMap.precomp ℝ P (DE uBar) = -η ∧
    ContinuousLinearMap.precomp ℝ P ξBar = η ∧
    ∀ (u : X), ContinuousLinearMap.precomp ℝ P (DE u) = -η →
      ∀ (ξ : StrongDual ℝ X), ContinuousLinearMap.precomp ℝ P ξ = η →
        bFun R DE u ξBar ≤ bFun R DE uBar ξBar ∧ bFun R DE uBar ξBar ≤ bFun R DE uBar ξ

/-- Definitional equality for `IsConstrainedSaddle`. -/
theorem isConstrainedSaddle_def (R : X → X → EReal) (DE : X → StrongDual ℝ X) (P : Y →L[ℝ] X)
    (η : StrongDual ℝ Y) (uBar : X) (ξBar : StrongDual ℝ X) :
    IsConstrainedSaddle R DE P η uBar ξBar =
      (ContinuousLinearMap.precomp ℝ P (DE uBar) = -η ∧
        ContinuousLinearMap.precomp ℝ P ξBar = η ∧
        ∀ (u : X), ContinuousLinearMap.precomp ℝ P (DE u) = -η →
          ∀ (ξ : StrongDual ℝ X), ContinuousLinearMap.precomp ℝ P ξ = η →
            bFun R DE u ξBar ≤ bFun R DE uBar ξBar ∧
              bFun R DE uBar ξBar ≤ bFun R DE uBar ξ) := rfl

/-- Logical characterization of `IsConstrainedSaddle`. -/
@[grind =]
theorem isConstrainedSaddle_iff {R : X → X → EReal} {DE : X → StrongDual ℝ X} {P : Y →L[ℝ] X}
    {η : StrongDual ℝ Y} {uBar : X} {ξBar : StrongDual ℝ X} :
    IsConstrainedSaddle R DE P η uBar ξBar ↔
      ContinuousLinearMap.precomp ℝ P (DE uBar) = -η ∧
        ContinuousLinearMap.precomp ℝ P ξBar = η ∧
        ∀ (u : X), ContinuousLinearMap.precomp ℝ P (DE u) = -η →
          ∀ (ξ : StrongDual ℝ X), ContinuousLinearMap.precomp ℝ P ξ = η →
            bFun R DE u ξBar ≤ bFun R DE uBar ξBar ∧
              bFun R DE uBar ξBar ≤ bFun R DE uBar ξ := Iff.rfl

/-- Bridge between `IsConstrainedSaddle` and Mathlib's `IsSaddlePointOn`. -/
theorem isConstrainedSaddle_iff_isSaddlePointOn {R : X → X → EReal} {DE : X → StrongDual ℝ X}
    {P : Y →L[ℝ] X} {η : StrongDual ℝ Y} {uBar : X} {ξBar : StrongDual ℝ X} :
    IsConstrainedSaddle R DE P η uBar ξBar ↔
      uBar ∈ {u | ContinuousLinearMap.precomp ℝ P (DE u) = -η} ∧
        ξBar ∈ {ξ | ContinuousLinearMap.precomp ℝ P ξ = η} ∧
        IsSaddlePointOn {u | ContinuousLinearMap.precomp ℝ P (DE u) = -η}
          {ξ | ContinuousLinearMap.precomp ℝ P ξ = η}
          (fun u ξ ↦ -bFun R DE u ξ) uBar ξBar := by
  rw [isConstrainedSaddle_iff]
  refine and_congr_right fun huBar ↦ and_congr_right fun hξBar ↦ ⟨fun h u hu ξ hξ ↦ ?_, ?_⟩
  · rw [EReal.neg_le_neg_iff]; exact (h u hu ξ hξ).1.trans (h u hu ξ hξ).2
  · intro h u hu ξ hξ
    have h1 : -bFun R DE uBar ξ ≤ -bFun R DE uBar ξBar := h uBar huBar ξ hξ
    have h2 : -bFun R DE uBar ξBar ≤ -bFun R DE u ξBar := h u hu ξBar hξBar
    rw [EReal.neg_le_neg_iff] at h1 h2
    exact ⟨h2, h1⟩

/-- A constrained saddle point $(\bar u_\eta, \bar\xi_\eta)$ is a *null-saddle*
(`\ref{problem:CSPP}`) if
$\mathfrak{B}_{\mathcal{E},\mathcal{R}}(\bar u_\eta, \bar\xi_\eta) = 0$. -/
def IsNullConstrainedSaddle (R : X → X → EReal) (DE : X → StrongDual ℝ X) (P : Y →L[ℝ] X)
    (η : StrongDual ℝ Y) (uBar : X) (ξBar : StrongDual ℝ X) : Prop :=
  IsConstrainedSaddle R DE P η uBar ξBar ∧ bFun R DE uBar ξBar = 0

/-- Definitional equality for `IsNullConstrainedSaddle`. -/
theorem isNullConstrainedSaddle_def (R : X → X → EReal) (DE : X → StrongDual ℝ X) (P : Y →L[ℝ] X)
    (η : StrongDual ℝ Y) (uBar : X) (ξBar : StrongDual ℝ X) :
    IsNullConstrainedSaddle R DE P η uBar ξBar =
      (IsConstrainedSaddle R DE P η uBar ξBar ∧ bFun R DE uBar ξBar = 0) := rfl

/-- Logical characterization of `IsNullConstrainedSaddle`. -/
@[grind =]
theorem isNullConstrainedSaddle_iff {R : X → X → EReal} {DE : X → StrongDual ℝ X} {P : Y →L[ℝ] X}
    {η : StrongDual ℝ Y} {uBar : X} {ξBar : StrongDual ℝ X} :
    IsNullConstrainedSaddle R DE P η uBar ξBar ↔
      IsConstrainedSaddle R DE P η uBar ξBar ∧ bFun R DE uBar ξBar = 0 := Iff.rfl

end ConstrainedSaddle

end Papers.arxiv_2303_07175

end
