module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Bilal Moustaid, Mohamed Laghdir,
   Issam Dali, Ahmed Rikouane, "Sequential Henig proper optimality conditions for multiobjective
   fractional programming problems via sequential proper subdifferential calculus",
   arXiv:2302.10297, https://arxiv.org/abs/2302.10297. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.BrondstedRockafellar
public import Mathlib.Analysis.Normed.Module.DoubleDual

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WeakDual
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Conjugate Epigraph Calculus and Brøndsted–Rockafellar Approximation

This module formalizes the scalar convex analysis preliminaries from Section 2 of Moustaid,
Laghdir, Dali, and Rikouane (`arXiv:2302.10297v1`): conjugate epigraphs in both the strong dual
and the weak-* dual, the Young–Fenchel equality and its epigraph inclusion, `ε`-normal cones and
their identification with `ε`-subdifferentials of extended-real indicator functions, the
Boţ–Grad–Wanka weak-* closure formula for the conjugate epigraph of a finite sum (together with
its norm-closure specialization on reflexive Banach spaces), the Jeyakumar–Lee–Dinh union
representation of `epi f⋆` via `ε`-subdifferentials, and the `2ε` Brøndsted–Rockafellar
approximation theorem.

## Main declarations

* `Papers.«arxiv-2302.10297».conjEpigraph`, `Papers.«arxiv-2302.10297».weakStarConjEpigraph`:
  real epigraphs of the Legendre–Fenchel conjugate in `StrongDual ℝ X × ℝ` and
  `WeakDual ℝ X × ℝ`, with convexity, closedness, and Young–Fenchel APIs
  (`Papers.«arxiv-2302.10297».mem_subdifferential_iff_fenchelConjugate_add_eq`,
  `Papers.«arxiv-2302.10297».mem_conjEpigraph_of_mem_subdifferential`).
* `Papers.«arxiv-2302.10297».epsNormalCone`, `Papers.«arxiv-2302.10297».normalCone`:
  `ε`-normal and normal cones to a subset `C ⊆ X`, identified with
  `TauCeti.epsSubdifferential` and `TauCeti.subdifferential` of `TauCeti.erealIndicator C`
  (`Papers.«arxiv-2302.10297».epsNormalCone_eq_epsSubdifferential_erealIndicator`,
  `Papers.«arxiv-2302.10297».normalCone_eq_subdifferential_erealIndicator`).
* `Papers.«arxiv-2302.10297».weakStarConjEpigraph_add_eq_closure`,
  `Papers.«arxiv-2302.10297».weakStarConjEpigraph_sum_eq_closure`,
  `Papers.«arxiv-2302.10297».conjEpigraph_sum_eq_closure_of_reflexive`:
  Boţ–Grad–Wanka conjugate epigraph sum rule in locally convex topological vector spaces and its
  norm-closure corollary in reflexive Banach spaces.
* `Papers.«arxiv-2302.10297».conjEpigraph_eq_biUnion_epsSubdifferential`:
  Jeyakumar–Lee–Dinh representation of `conjEpigraph f` as a union over `0 ≤ ε` of graphs of
  `ε`-subdifferentials.
* `Papers.«arxiv-2302.10297».brondsted_rockafellar_two_eps`,
  `Papers.«arxiv-2302.10297».brondsted_rockafellar_two_eps_of_nonneg`:
  Brøndsted–Rockafellar approximation with value-gap bound `2 * ε`.

## Source correspondence

Read against `Sequential_Henig_proper_optimality_conditions__1_.tex`
(`arXiv:2302.10297v1`, lines 199–252):

* Lines 199–210: `conjEpigraph`, `weakStarConjEpigraph`,
  `mem_subdifferential_iff_fenchelConjugate_add_eq`, `mem_conjEpigraph_of_mem_subdifferential`.
* Lines 211–226: `epsNormalCone`, `normalCone`,
  `epsNormalCone_eq_epsSubdifferential_erealIndicator`,
  `normalCone_eq_subdifferential_erealIndicator`.
* `\label{epiofthesum}` (lines 229–234): `weakStarConjEpigraph_add_eq_closure`,
  `weakStarConjEpigraph_sum_eq_closure`, `conjEpigraph_sum_eq_closure_of_reflexive`.
* `\label{jekumyaar}` (lines 237–242): `conjEpigraph_eq_biUnion_epsSubdifferential`.
* `\label{thibault}` (lines 244–252): `brondsted_rockafellar_two_eps`,
  `brondsted_rockafellar_two_eps_of_nonneg`.
-/

public section
noncomputable section

open Filter Set Topology
open scoped Pointwise

namespace Papers.arxiv_2302_10297

/-! ### Conjugate epigraphs and Young–Fenchel calculus -/
section ConjugateEpigraph

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]

/-- The real epigraph `epi f⋆` of the Legendre–Fenchel conjugate `f⋆` in `StrongDual ℝ X × ℝ`. -/
def conjEpigraph (f : X → EReal) : Set (StrongDual ℝ X × ℝ) :=
  {p | TauCeti.fenchelConjugate (topDualPairing ℝ X).flip f p.1 ≤ (p.2 : EReal)}

/-- Defining set-comprehension formula for `conjEpigraph`. -/
theorem conjEpigraph_def (f : X → EReal) :
    conjEpigraph f =
      {p : StrongDual ℝ X × ℝ |
        TauCeti.fenchelConjugate (topDualPairing ℝ X).flip f p.1 ≤ (p.2 : EReal)} :=
  (rfl)

/-- Membership in `conjEpigraph f`. -/
@[simp, grind =]
theorem mem_conjEpigraph_iff {f : X → EReal} {p : StrongDual ℝ X × ℝ} :
    p ∈ conjEpigraph f ↔
      TauCeti.fenchelConjugate (topDualPairing ℝ X).flip f p.1 ≤ (p.2 : EReal) :=
  (Iff.rfl)

/-- The conjugate epigraph `conjEpigraph f` is convex in `StrongDual ℝ X × ℝ`. -/
theorem convex_conjEpigraph (f : X → EReal) : Convex ℝ (conjEpigraph f) :=
  TauCeti.convex_epigraph_fenchelConjugate (topDualPairing ℝ X).flip f

/-- On a seminormed space, `conjEpigraph f` is closed in the norm topology of
`StrongDual ℝ X × ℝ`. -/
theorem isClosed_conjEpigraph_of_norm {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → EReal) : IsClosed (conjEpigraph f) := by
  have hlsc : LowerSemicontinuous
      (TauCeti.fenchelConjugate (topDualPairing ℝ E).flip f) :=
    TauCeti.lowerSemicontinuous_fenchelConjugate (topDualPairing ℝ E).flip
      (fun x ↦ (ContinuousLinearMap.apply ℝ ℝ x).continuous) f
  have hlsc_sub : LowerSemicontinuous fun p : StrongDual ℝ E × ℝ ↦
      TauCeti.fenchelConjugate (topDualPairing ℝ E).flip f p.1 + ((-p.2 : ℝ) : EReal) :=
    (hlsc.comp continuous_fst).add'
      (continuous_coe_real_ereal.comp continuous_snd.neg).lowerSemicontinuous
      fun _ ↦ EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))
  have heq : conjEpigraph f =
      (fun p : StrongDual ℝ E × ℝ ↦
        TauCeti.fenchelConjugate (topDualPairing ℝ E).flip f p.1 + ((-p.2 : ℝ) : EReal)) ⁻¹'
        Iic (0 : EReal) := by
    ext p
    simp only [mem_conjEpigraph_iff, mem_preimage, mem_Iic, EReal.coe_neg, ← sub_eq_add_neg]
    exact EReal.sub_nonpos.symm
  rw [heq]
  exact hlsc_sub.isClosed_preimage (0 : EReal)

/-- The real epigraph `epi f⋆` viewed in the weak-* dual product `WeakDual ℝ X × ℝ`. -/
def weakStarConjEpigraph (f : X → EReal) : Set (WeakDual ℝ X × ℝ) :=
  {p | TauCeti.fenchelConjugate (topDualPairing ℝ X).flip f
    (WeakDual.toStrongDual p.1) ≤ (p.2 : EReal)}

/-- Defining set-comprehension formula for `weakStarConjEpigraph`. -/
theorem weakStarConjEpigraph_def (f : X → EReal) :
    weakStarConjEpigraph f =
      {p : WeakDual ℝ X × ℝ |
        TauCeti.fenchelConjugate (topDualPairing ℝ X).flip f
          (WeakDual.toStrongDual p.1) ≤ (p.2 : EReal)} :=
  (rfl)

/-- Membership in `weakStarConjEpigraph f`. -/
@[simp, grind =]
theorem mem_weakStarConjEpigraph_iff {f : X → EReal} {p : WeakDual ℝ X × ℝ} :
    p ∈ weakStarConjEpigraph f ↔
      TauCeti.fenchelConjugate (topDualPairing ℝ X).flip f
        (WeakDual.toStrongDual p.1) ≤ (p.2 : EReal) :=
  (Iff.rfl)

/-- Passing between `WeakDual ℝ X × ℝ` and `StrongDual ℝ X × ℝ` via `WeakDual.toStrongDual`. -/
theorem mem_conjEpigraph_toStrongDual_iff {f : X → EReal} {p : WeakDual ℝ X × ℝ} :
    (WeakDual.toStrongDual p.1, p.2) ∈ conjEpigraph f ↔ p ∈ weakStarConjEpigraph f :=
  (Iff.rfl)

/-- Passing between `StrongDual ℝ X × ℝ` and `WeakDual ℝ X × ℝ` via `StrongDual.toWeakDual`. -/
theorem mem_weakStarConjEpigraph_toWeakDual_iff {f : X → EReal} {p : StrongDual ℝ X × ℝ} :
    (StrongDual.toWeakDual p.1, p.2) ∈ weakStarConjEpigraph f ↔ p ∈ conjEpigraph f :=
  (Iff.rfl)

/-- The weak-* conjugate epigraph `weakStarConjEpigraph f` is convex in `WeakDual ℝ X × ℝ`. -/
theorem convex_weakStarConjEpigraph (f : X → EReal) : Convex ℝ (weakStarConjEpigraph f) := by
  intro p hp q hq a b ha hb hab
  exact convex_conjEpigraph f (x := (WeakDual.toStrongDual p.1, p.2)) hp
    (y := (WeakDual.toStrongDual q.1, q.2)) hq ha hb hab

/-- The weak-* conjugate epigraph `weakStarConjEpigraph f` is closed in `WeakDual ℝ X × ℝ`. -/
theorem isClosed_weakStarConjEpigraph (f : X → EReal) :
    IsClosed (weakStarConjEpigraph f) := by
  have hfn : (fun p : WeakDual ℝ X ↦
      TauCeti.fenchelConjugate (topDualPairing ℝ X).flip f (WeakDual.toStrongDual p)) =
      fun p : WeakDual ℝ X ↦ ⨆ x : X, ((p x : EReal) - f x) := by
    ext p
    rw [TauCeti.fenchelConjugate_apply]
    rfl
  have hlsc : LowerSemicontinuous (fun p : WeakDual ℝ X ↦
      TauCeti.fenchelConjugate (topDualPairing ℝ X).flip f (WeakDual.toStrongDual p)) := by
    rw [hfn]
    refine lowerSemicontinuous_iSup fun x ↦ ?_
    rcases eq_or_ne (f x) ⊥ with hbot | hbot
    · simp [hbot, lowerSemicontinuous_const]
    rcases eq_or_ne (f x) ⊤ with htop | htop
    · simp [htop, lowerSemicontinuous_const]
    have hterm : (fun p : WeakDual ℝ X ↦ ((p x : EReal) - f x)) =
        fun p : WeakDual ℝ X ↦ ((p x - (f x).toReal : ℝ) : EReal) := by
      ext p
      conv_lhs => rw [← EReal.coe_toReal htop hbot, ← EReal.coe_sub]
    rw [hterm]
    exact (continuous_coe_real_ereal.comp
      ((WeakDual.eval_continuous x).sub continuous_const)).lowerSemicontinuous
  have hlsc_sub : LowerSemicontinuous fun p : WeakDual ℝ X × ℝ ↦
      TauCeti.fenchelConjugate (topDualPairing ℝ X).flip f (WeakDual.toStrongDual p.1) +
        ((-p.2 : ℝ) : EReal) :=
    (hlsc.comp continuous_fst).add'
      (continuous_coe_real_ereal.comp continuous_snd.neg).lowerSemicontinuous
      fun _ ↦ EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))
  have heq : weakStarConjEpigraph f =
      (fun p : WeakDual ℝ X × ℝ ↦
        TauCeti.fenchelConjugate (topDualPairing ℝ X).flip f (WeakDual.toStrongDual p.1) +
          ((-p.2 : ℝ) : EReal)) ⁻¹' Iic (0 : EReal) := by
    ext p
    simp only [mem_weakStarConjEpigraph_iff, mem_preimage, mem_Iic, EReal.coe_neg, ← sub_eq_add_neg]
    exact EReal.sub_nonpos.symm
  rw [heq]
  exact hlsc_sub.isClosed_preimage (0 : EReal)

/-- **Young–Fenchel equality**: `xStar ∈ ∂f(xBar)` if and only if
`f⋆(xStar) + f(xBar) = xStar xBar`. -/
theorem mem_subdifferential_iff_fenchelConjugate_add_eq {f : X → EReal} {xBar : X}
    {xStar : StrongDual ℝ X} :
    xStar ∈ TauCeti.subdifferential (topDualPairing ℝ X).flip f xBar ↔
      TauCeti.fenchelConjugate (topDualPairing ℝ X).flip f xStar + f xBar =
        (xStar xBar : EReal) := by
  rw [TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq, add_comm,
    LinearMap.flip_apply, topDualPairing_apply]

/-- **Epigraph consequence of Young–Fenchel**: if `xStar ∈ ∂f(xBar)` and `f xBar = r`, then
`(xStar, xStar xBar - r) ∈ conjEpigraph f`. -/
theorem mem_conjEpigraph_of_mem_subdifferential {f : X → EReal} {xBar : X}
    {xStar : StrongDual ℝ X} {r : ℝ}
    (hxStar : xStar ∈ TauCeti.subdifferential (topDualPairing ℝ X).flip f xBar)
    (hr : f xBar = (r : EReal)) :
    (xStar, xStar xBar - r) ∈ conjEpigraph f := by
  rw [mem_conjEpigraph_iff, TauCeti.fenchelConjugate_eq_of_mem_subdifferential _ hxStar, hr,
    LinearMap.flip_apply, topDualPairing_apply, ← EReal.coe_sub]

end ConjugateEpigraph

/-! ### `ε`-normal cones and indicator subdifferentials -/
section NormalCone

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]

/-- The *`ε`-normal cone* `N_ε(xBar, C)` of a set `C ⊆ X` at `xBar : X`: the set of continuous
linear functionals `xStar : StrongDual ℝ X` with `xBar ∈ C` and `xStar (x - xBar) ≤ ε` for all
`x ∈ C`. -/
def epsNormalCone (ε : ℝ) (C : Set X) (xBar : X) : Set (StrongDual ℝ X) :=
  {xStar | xBar ∈ C ∧ ∀ x ∈ C, xStar (x - xBar) ≤ ε}

/-- Defining set-comprehension formula for `epsNormalCone`. -/
theorem epsNormalCone_def (ε : ℝ) (C : Set X) (xBar : X) :
    epsNormalCone ε C xBar = {xStar | xBar ∈ C ∧ ∀ x ∈ C, xStar (x - xBar) ≤ ε} :=
  (rfl)

/-- Membership in `epsNormalCone ε C xBar`. -/
@[simp, grind =]
theorem mem_epsNormalCone_iff {ε : ℝ} {C : Set X} {xBar : X} {xStar : StrongDual ℝ X} :
    xStar ∈ epsNormalCone ε C xBar ↔ xBar ∈ C ∧ ∀ x ∈ C, xStar (x - xBar) ≤ ε :=
  (Iff.rfl)

/-- The *normal cone* `N(xBar, C) := N_0(xBar, C)` of a set `C ⊆ X` at `xBar : X`. -/
def normalCone (C : Set X) (xBar : X) : Set (StrongDual ℝ X) :=
  epsNormalCone 0 C xBar

/-- Defining formula for `normalCone`. -/
theorem normalCone_def (C : Set X) (xBar : X) :
    normalCone C xBar = epsNormalCone 0 C xBar :=
  (rfl)

/-- Membership in `normalCone C xBar`. -/
@[simp, grind =]
theorem mem_normalCone_iff {C : Set X} {xBar : X} {xStar : StrongDual ℝ X} :
    xStar ∈ normalCone C xBar ↔ xBar ∈ C ∧ ∀ x ∈ C, xStar (x - xBar) ≤ 0 :=
  (Iff.rfl)

/-- The `ε`-normal cone `epsNormalCone ε C xBar` coincides with the `ε`-subdifferential of the
extended-real indicator function `TauCeti.erealIndicator C` at `xBar`. -/
theorem epsNormalCone_eq_epsSubdifferential_erealIndicator (ε : ℝ) (C : Set X) (xBar : X) :
    epsNormalCone ε C xBar =
      TauCeti.epsSubdifferential (topDualPairing ℝ X).flip (TauCeti.erealIndicator C) ε xBar := by
  ext xStar
  rw [mem_epsNormalCone_iff, TauCeti.mem_epsSubdifferential_iff]
  constructor
  · rintro ⟨hxBar, hle⟩
    refine ⟨TauCeti.erealIndicator_ne_bot C xBar, by simp [hxBar], fun x ↦ ?_⟩
    by_cases hx : x ∈ C
    · rw [TauCeti.erealIndicator_of_mem hxBar, TauCeti.erealIndicator_of_mem hx, zero_add,
        LinearMap.flip_apply, topDualPairing_apply, ← EReal.coe_zero, EReal.coe_le_coe_iff]
      linarith [hle x hx]
    · rw [TauCeti.erealIndicator_of_notMem hx]
      exact le_top
  · rintro ⟨-, htop, hle⟩
    have hxBar : xBar ∈ C := by
      rwa [ne_eq, TauCeti.erealIndicator_eq_top_iff, not_not] at htop
    refine ⟨hxBar, fun x hx ↦ ?_⟩
    have h1 := hle x
    rw [TauCeti.erealIndicator_of_mem hxBar, TauCeti.erealIndicator_of_mem hx, zero_add,
      LinearMap.flip_apply, topDualPairing_apply, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h1
    linarith

/-- The normal cone `normalCone C xBar` coincides with the exact subdifferential of
`TauCeti.erealIndicator C` at `xBar`. -/
theorem normalCone_eq_subdifferential_erealIndicator (C : Set X) (xBar : X) :
    normalCone C xBar =
      TauCeti.subdifferential (topDualPairing ℝ X).flip (TauCeti.erealIndicator C) xBar := by
  rw [normalCone_def, epsNormalCone_eq_epsSubdifferential_erealIndicator,
    TauCeti.epsSubdifferential_zero]

end NormalCone

/-! ### Private helpers for the conjugate epigraph sum rule -/
section SumHelpers

private theorem fenchelConjugate_add_le_add {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] {f g : X → EReal} (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ x, g x ≠ ⊥)
    (y z : StrongDual ℝ X) :
    TauCeti.fenchelConjugate (topDualPairing ℝ X).flip (f + g) (y + z) ≤
      TauCeti.fenchelConjugate (topDualPairing ℝ X).flip f y +
        TauCeti.fenchelConjugate (topDualPairing ℝ X).flip g z := by
  refine TauCeti.fenchelConjugate_le (topDualPairing ℝ X).flip fun x ↦ ?_
  simp only [Pi.add_apply, LinearMap.flip_apply, topDualPairing_apply, add_apply]
  rcases eq_or_ne (f x) ⊤ with hfx | hfx
  · rw [hfx, EReal.top_add_of_ne_bot (hg_bot x), EReal.sub_top]
    exact bot_le
  rcases eq_or_ne (g x) ⊤ with hgx | hgx
  · rw [hgx, EReal.add_top_of_ne_bot (hf_bot x), EReal.sub_top]
    exact bot_le
  have h1 : ((y x : EReal) - f x) ≤ TauCeti.fenchelConjugate (topDualPairing ℝ X).flip f y :=
    TauCeti.sub_le_fenchelConjugate (topDualPairing ℝ X).flip f x y
  have h2 : ((z x : EReal) - g x) ≤ TauCeti.fenchelConjugate (topDualPairing ℝ X).flip g z :=
    TauCeti.sub_le_fenchelConjugate (topDualPairing ℝ X).flip g x z
  have hsplit : (((y x + z x : ℝ) : EReal) - (f x + g x)) =
      ((y x : EReal) - f x) + ((z x : EReal) - g x) := by
    rw [← EReal.coe_toReal hfx (hf_bot x), ← EReal.coe_toReal hgx (hg_bot x),
      ← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add]
    congr 1
    ring
  rw [hsplit]
  exact add_le_add h1 h2

private theorem weakStarConjEpigraph_add_subset {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] {f g : X → EReal} (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ x, g x ≠ ⊥) :
    weakStarConjEpigraph f + weakStarConjEpigraph g ⊆ weakStarConjEpigraph (f + g) := by
  rintro _ ⟨p, hp, q, hq, rfl⟩
  rw [mem_weakStarConjEpigraph_iff] at hp hq ⊢
  calc TauCeti.fenchelConjugate (topDualPairing ℝ X).flip (f + g)
          (WeakDual.toStrongDual (p + q).1)
      ≤ TauCeti.fenchelConjugate (topDualPairing ℝ X).flip f (WeakDual.toStrongDual p.1) +
          TauCeti.fenchelConjugate (topDualPairing ℝ X).flip g (WeakDual.toStrongDual q.1) :=
        fenchelConjugate_add_le_add hf_bot hg_bot _ _
    _ ≤ (p.2 : EReal) + (q.2 : EReal) := add_le_add hp hq
    _ = (((p + q).2 : ℝ) : EReal) := by rw [Prod.snd_add, EReal.coe_add]

private theorem conjEpigraph_add_subset {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] {f g : X → EReal} (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ x, g x ≠ ⊥) :
    conjEpigraph f + conjEpigraph g ⊆ conjEpigraph (f + g) := by
  rintro _ ⟨p, hp, q, hq, rfl⟩
  rw [mem_conjEpigraph_iff] at hp hq ⊢
  calc TauCeti.fenchelConjugate (topDualPairing ℝ X).flip (f + g) (p + q).1
      ≤ TauCeti.fenchelConjugate (topDualPairing ℝ X).flip f p.1 +
          TauCeti.fenchelConjugate (topDualPairing ℝ X).flip g q.1 :=
        fenchelConjugate_add_le_add hf_bot hg_bot _ _
    _ ≤ (p.2 : EReal) + (q.2 : EReal) := add_le_add hp hq
    _ = (((p + q).2 : ℝ) : EReal) := by rw [Prod.snd_add, EReal.coe_add]

private theorem weakStarConjEpigraph_nonempty {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
    {f : X → EReal} (hf_prop : TauCeti.IsProper f) (hlsc : LowerSemicontinuous f)
    (hf_conv : Convex ℝ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)}) :
    (weakStarConjEpigraph f).Nonempty := by
  obtain ⟨x₁, hx₁_top⟩ := hf_prop.exists_ne_top
  have hx₁_bot := hf_prop.ne_bot x₁
  have hlt : (((f x₁).toReal - 1 : ℝ) : EReal) < f x₁ :=
    (EReal.coe_lt_coe_iff.2 (sub_one_lt _)).trans_eq (EReal.coe_toReal hx₁_top hx₁_bot)
  obtain ⟨ℓ, c, hle, -⟩ := TauCeti.exists_affine_le_of_lt hf_conv hlsc hf_prop.ne_bot hlt
  refine ⟨(StrongDual.toWeakDual ℓ, -c), ?_⟩
  rw [mem_weakStarConjEpigraph_iff]
  refine TauCeti.fenchelConjugate_le (topDualPairing ℝ X).flip fun x ↦ ?_
  rcases eq_or_ne (f x) ⊤ with hx | hx
  · simp [hx]
  · have hx_coe := (EReal.coe_toReal hx (hf_prop.ne_bot x)).symm
    have h2 := hle x
    rw [hx_coe, EReal.coe_le_coe_iff] at h2
    rw [hx_coe, LinearMap.flip_apply, topDualPairing_apply, ← EReal.coe_sub,
      EReal.coe_le_coe_iff]
    simp only [StrongDual.toStrongDual_toWeakDual]
    linarith

private theorem le_add_coe_of_forall_dom_fenchelConjugate_le {X : Type*} [AddCommGroup X]
    [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    [LocallyConvexSpace ℝ X] {f : X → EReal} (hf_prop : TauCeti.IsProper f)
    (hlsc : LowerSemicontinuous f) (hf_conv : Convex ℝ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)})
    {x₀ xHat : X} (hx₀ : f x₀ ≠ ⊤) {M : ℝ}
    (hM : ∀ y : StrongDual ℝ X,
      TauCeti.fenchelConjugate (topDualPairing ℝ X).flip f y ≠ ⊤ → y xHat ≤ M)
    {t : ℝ} (ht : 0 ≤ t) :
    f (x₀ + t • xHat) ≤ f x₀ + ((t * M : ℝ) : EReal) := by
  have hfm : TauCeti.fenchelConjugate (topDualPairing ℝ X)
      (TauCeti.fenchelConjugate (topDualPairing ℝ X).flip f) = f :=
    TauCeti.fenchelConjugate_flip_fenchelConjugate_eq (B := (topDualPairing ℝ X).flip)
      (fun ℓ ↦ ⟨ℓ, fun _ ↦ rfl⟩) hf_conv hlsc hf_prop.ne_bot
  conv_lhs => rw [← hfm]
  conv_rhs => rw [← EReal.coe_toReal hx₀ (hf_prop.ne_bot x₀)]
  rw [TauCeti.fenchelConjugate_apply]
  refine iSup_le fun y ↦ ?_
  rcases eq_or_ne (TauCeti.fenchelConjugate (topDualPairing ℝ X).flip f y) ⊤ with hy | hy
  · simp [hy]
  · have hy_bot := hf_prop.fenchelConjugate_ne_bot (topDualPairing ℝ X).flip y
    have hy_le : y xHat ≤ M := hM y hy
    have hfy : (y x₀ : EReal) - f x₀ ≤
        TauCeti.fenchelConjugate (topDualPairing ℝ X).flip f y :=
      TauCeti.sub_le_fenchelConjugate (topDualPairing ℝ X).flip f x₀ y
    rw [← EReal.coe_toReal hx₀ (hf_prop.ne_bot x₀), ← EReal.coe_toReal hy hy_bot,
      ← EReal.coe_sub, EReal.coe_le_coe_iff] at hfy
    rw [← EReal.coe_toReal hy hy_bot, topDualPairing_apply, map_add, map_smul, smul_eq_mul,
      ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff]
    nlinarith

private theorem closure_closure_add_eq_closure_add {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] (A B : Set G) :
    closure (closure A + B) = closure (A + B) := by
  refine subset_antisymm ?_ (closure_mono (add_subset_add_right subset_closure))
  rw [isClosed_closure.closure_subset_iff]
  rintro _ ⟨a, ha, b, hb, rfl⟩
  have himg : a + b ∈ (fun x ↦ x + b) '' closure A := ⟨a, ha, rfl⟩
  have hcl := image_closure_subset_closure_image (continuous_id.add continuous_const) himg
  refine closure_mono ?_ hcl
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, hx, b, hb, rfl⟩

private theorem ne_bot_sum_fin {X : Type*} {m : ℕ} (f : Fin m → X → EReal)
    (hbot : ∀ i x, f i x ≠ ⊥) (x : X) :
    (∑ i, f i) x ≠ ⊥ := by
  rw [Finset.sum_apply]
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    exact EReal.add_ne_bot_iff.2 ⟨ih (fun i ↦ f i.castSucc) (fun i ↦ hbot i.castSucc),
      hbot (Fin.last k) x⟩

private theorem ne_top_sum_fin_at {X : Type*} {m : ℕ} (f : Fin m → X → EReal)
    {x₀ : X} (hx₀ : ∀ i, f i x₀ ≠ ⊤) :
    (∑ i, f i) x₀ ≠ ⊤ := by
  rw [Finset.sum_apply]
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    exact EReal.add_ne_top (ih (fun i ↦ f i.castSucc) (fun i ↦ hx₀ i.castSucc))
      (hx₀ (Fin.last k))

private theorem isProper_sum_fin {X : Type*} {m : ℕ} (f : Fin m → X → EReal)
    (hprop : ∀ i, TauCeti.IsProper (f i)) (hdom : ∃ x₀, ∀ i, f i x₀ ≠ ⊤) :
    TauCeti.IsProper (∑ i, f i) := by
  obtain ⟨x₀, hx₀⟩ := hdom
  exact TauCeti.isProper_iff.2
    ⟨ne_bot_sum_fin f (fun i x ↦ (hprop i).ne_bot x), x₀, ne_top_sum_fin_at f hx₀⟩

private theorem convex_epigraph_add {X : Type*} [AddCommMonoid X] [SMul ℝ X]
    {f g : X → EReal} (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ x, g x ≠ ⊥)
    (hf : Convex ℝ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hg : Convex ℝ {p : X × ℝ | g p.1 ≤ (p.2 : EReal)}) :
    Convex ℝ {p : X × ℝ | (f + g) p.1 ≤ (p.2 : EReal)} := by
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, Pi.add_apply] at hp hq ⊢
  have hfp_top : f p.1 ≠ ⊤ := fun ht ↦ by
    rw [ht, EReal.top_add_of_ne_bot (hg_bot p.1)] at hp
    exact EReal.coe_ne_top p.2 (top_le_iff.1 hp)
  have hgp_top : g p.1 ≠ ⊤ := fun ht ↦ by
    rw [ht, EReal.add_top_of_ne_bot (hf_bot p.1)] at hp
    exact EReal.coe_ne_top p.2 (top_le_iff.1 hp)
  have hfq_top : f q.1 ≠ ⊤ := fun ht ↦ by
    rw [ht, EReal.top_add_of_ne_bot (hg_bot q.1)] at hq
    exact EReal.coe_ne_top q.2 (top_le_iff.1 hq)
  have hgq_top : g q.1 ≠ ⊤ := fun ht ↦ by
    rw [ht, EReal.add_top_of_ne_bot (hf_bot q.1)] at hq
    exact EReal.coe_ne_top q.2 (top_le_iff.1 hq)
  set rp : ℝ := (f p.1).toReal
  set sp : ℝ := (g p.1).toReal
  set rq : ℝ := (f q.1).toReal
  set sq : ℝ := (g q.1).toReal
  have hrp : f p.1 = (rp : EReal) := (EReal.coe_toReal hfp_top (hf_bot p.1)).symm
  have hsp : g p.1 = (sp : EReal) := (EReal.coe_toReal hgp_top (hg_bot p.1)).symm
  have hrq : f q.1 = (rq : EReal) := (EReal.coe_toReal hfq_top (hf_bot q.1)).symm
  have hsq : g q.1 = (sq : EReal) := (EReal.coe_toReal hgq_top (hg_bot q.1)).symm
  rw [hrp, hsp, ← EReal.coe_add, EReal.coe_le_coe_iff] at hp
  rw [hrq, hsq, ← EReal.coe_add, EReal.coe_le_coe_iff] at hq
  have h1 : f (a • p.1 + b • q.1) ≤ ((a * rp + b * rq : ℝ) : EReal) :=
    hf (x := (p.1, rp)) (by simp [hrp]) (y := (q.1, rq)) (by simp [hrq]) ha hb hab
  have h2 : g (a • p.1 + b • q.1) ≤ ((a * sp + b * sq : ℝ) : EReal) :=
    hg (x := (p.1, sp)) (by simp [hsp]) (y := (q.1, sq)) (by simp [hsq]) ha hb hab
  calc f (a • p.1 + b • q.1) + g (a • p.1 + b • q.1)
      ≤ ((a * rp + b * rq : ℝ) : EReal) + ((a * sp + b * sq : ℝ) : EReal) := add_le_add h1 h2
    _ = ((a * (rp + sp) + b * (rq + sq) : ℝ) : EReal) := by
          rw [← EReal.coe_add]; congr 1; ring
    _ ≤ ((a • p + b • q).2 : EReal) := by
          rw [EReal.coe_le_coe_iff, Prod.snd_add, Prod.smul_snd, Prod.smul_snd, smul_eq_mul,
            smul_eq_mul]
          nlinarith

private theorem convex_epigraph_sum_fin {X : Type*} [AddCommMonoid X] [SMul ℝ X]
    {m : ℕ} (f : Fin m → X → EReal) (hbot : ∀ i x, f i x ≠ ⊥)
    (hconv : ∀ i, Convex ℝ {p : X × ℝ | f i p.1 ≤ (p.2 : EReal)}) :
    Convex ℝ {p : X × ℝ | (∑ i, f i) p.1 ≤ (p.2 : EReal)} := by
  induction m with
  | zero =>
    have heq : {p : X × ℝ | (∑ i : Fin 0, f i) p.1 ≤ (p.2 : EReal)} =
        {p : X × ℝ | 0 ≤ p.2} := by
      ext p; simp
    rw [heq]
    intro p hp q hq a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hp hq ⊢
    exact add_nonneg (mul_nonneg ha hp) (mul_nonneg hb hq)
  | succ k ih =>
    have hsum : (∑ i : Fin (k + 1), f i) =
        (∑ i : Fin k, f i.castSucc) + f (Fin.last k) := by
      ext x; simp [Fin.sum_univ_castSucc]
    rw [hsum]
    exact convex_epigraph_add (ne_bot_sum_fin (fun i ↦ f i.castSucc) (fun i ↦ hbot i.castSucc))
      (hbot (Fin.last k)) (ih (fun i ↦ f i.castSucc) (fun i ↦ hbot i.castSucc)
        (fun i ↦ hconv i.castSucc)) (hconv (Fin.last k))

private theorem lowerSemicontinuous_sum_fin {X : Type*} [TopologicalSpace X]
    {m : ℕ} (f : Fin m → X → EReal) (hbot : ∀ i x, f i x ≠ ⊥)
    (hlsc : ∀ i, LowerSemicontinuous (f i)) :
    LowerSemicontinuous (∑ i, f i) := by
  induction m with
  | zero =>
    have hzero : (∑ i : Fin 0, f i) = fun _ ↦ (0 : EReal) := by ext x; simp
    rw [hzero]
    exact lowerSemicontinuous_const
  | succ k ih =>
    have hsum : (∑ i : Fin (k + 1), f i) =
        (∑ i : Fin k, f i.castSucc) + f (Fin.last k) := by
      ext x; simp [Fin.sum_univ_castSucc]
    rw [hsum]
    refine (ih (fun i ↦ f i.castSucc) (fun i ↦ hbot i.castSucc)
      (fun i ↦ hlsc i.castSucc)).add' (hlsc (Fin.last k)) fun x ↦ ?_
    exact EReal.continuousAt_add
      (.inr (hbot (Fin.last k) x))
      (.inl (ne_bot_sum_fin (fun i ↦ f i.castSucc) (fun i ↦ hbot i.castSucc) x))

private theorem sum_conjEpigraph_subset_conjEpigraph_sum {X : Type*} [AddCommGroup X]
    [Module ℝ X] [TopologicalSpace X] {m : ℕ} (hm : 1 ≤ m) (f : Fin m → X → EReal)
    (hbot : ∀ i x, f i x ≠ ⊥) :
    ∑ i, conjEpigraph (f i) ⊆ conjEpigraph (∑ i, f i) := by
  induction m with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hsum_f : (∑ i : Fin (k + 1), f i) =
          (∑ i : Fin k, f i.castSucc) + f (Fin.last k) := by
        ext x; simp [Fin.sum_univ_castSucc]
      have hsum_epi : (∑ i : Fin (k + 1), conjEpigraph (f i)) =
          (∑ i : Fin k, conjEpigraph (f i.castSucc)) + conjEpigraph (f (Fin.last k)) := by
        simp [Fin.sum_univ_castSucc]
      rw [hsum_f, hsum_epi]
      exact (add_subset_add_right
        (ih (by omega) (fun i ↦ f i.castSucc) (fun i ↦ hbot i.castSucc))).trans
        (conjEpigraph_add_subset
          (ne_bot_sum_fin (fun i ↦ f i.castSucc) (fun i ↦ hbot i.castSucc))
          (hbot (Fin.last k)))

private theorem convex_sum_conjEpigraph {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] {m : ℕ} (hm : 1 ≤ m) (f : Fin m → X → EReal) :
    Convex ℝ (∑ i, conjEpigraph (f i)) := by
  induction m with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · simpa using convex_conjEpigraph (f 0)
    · simp only [Fin.sum_univ_castSucc]
      exact (ih (by omega) (fun i ↦ f i.castSucc)).add (convex_conjEpigraph (f (Fin.last k)))

private theorem image_toStrongDual_weakStarConjEpigraph {X : Type*} [AddCommGroup X]
    [Module ℝ X] [TopologicalSpace X] (f : X → EReal) :
    (fun w : WeakDual ℝ X × ℝ ↦ (WeakDual.toStrongDual w.1, w.2)) ''
      weakStarConjEpigraph f = conjEpigraph f := by
  ext ⟨xStar, r⟩
  simp only [mem_image, mem_weakStarConjEpigraph_iff, Prod.exists]
  refine ⟨?_, fun h ↦ ⟨StrongDual.toWeakDual xStar, r, h, rfl⟩⟩
  rintro ⟨wStar, s, hw, hEq⟩
  cases hEq
  exact hw

private theorem image_toStrongDual_sum_weakStarConjEpigraph {X : Type*} [AddCommGroup X]
    [Module ℝ X] [TopologicalSpace X] {m : ℕ} (hm : 1 ≤ m) (f : Fin m → X → EReal) :
    (fun w : WeakDual ℝ X × ℝ ↦ (WeakDual.toStrongDual w.1, w.2)) ''
      (∑ i, weakStarConjEpigraph (f i)) = ∑ i, conjEpigraph (f i) := by
  let φ : (WeakDual ℝ X × ℝ) →+ (StrongDual ℝ X × ℝ) :=
    { toFun := fun w ↦ (WeakDual.toStrongDual w.1, w.2)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  change φ '' (∑ i, weakStarConjEpigraph (f i)) = ∑ i, conjEpigraph (f i)
  induction m with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · rw [Fin.sum_univ_one, Fin.sum_univ_one]
      exact image_toStrongDual_weakStarConjEpigraph (f 0)
    · rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Set.image_add]
      rw [ih (by omega) (fun i ↦ f i.castSucc)]
      congr 1
      exact image_toStrongDual_weakStarConjEpigraph (f (Fin.last k))

end SumHelpers

/-! ### Theorem 1 (`\label{epiofthesum}`): Conjugate epigraph of a finite sum -/
section EpigraphSum

/-- **Boţ–Grad–Wanka conjugate epigraph sum rule (two functions)** on a locally convex
topological vector space: for proper, lower semicontinuous `f, g : X → EReal` with convex real
epigraphs and `∃ x₀, f x₀ ≠ ⊤ ∧ g x₀ ≠ ⊤`, `epi (f + g)⋆` equals the weak-* closure of
`epi f⋆ + epi g⋆` in `WeakDual ℝ X × ℝ`. -/
theorem weakStarConjEpigraph_add_eq_closure {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
    {f g : X → EReal} (hf_prop : TauCeti.IsProper f) (hg_prop : TauCeti.IsProper g)
    (hf_conv : Convex ℝ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hg_conv : Convex ℝ {p : X × ℝ | g p.1 ≤ (p.2 : EReal)})
    (hf_lsc : LowerSemicontinuous f) (hg_lsc : LowerSemicontinuous g)
    (hdom : ∃ x₀, f x₀ ≠ ⊤ ∧ g x₀ ≠ ⊤) :
    weakStarConjEpigraph (f + g) =
      closure (weakStarConjEpigraph f + weakStarConjEpigraph g) := by
  refine subset_antisymm ?_
    ((isClosed_weakStarConjEpigraph (f + g)).closure_subset_iff.2
      (weakStarConjEpigraph_add_subset hf_prop.ne_bot hg_prop.ne_bot))
  intro zBar hzBar
  by_contra hnot_mem
  let K : Set (WeakDual ℝ X × ℝ) :=
    closure (weakStarConjEpigraph f + weakStarConjEpigraph g)
  have hK_conv : Convex ℝ K :=
    ((convex_weakStarConjEpigraph f).add (convex_weakStarConjEpigraph g)).closure
  let instLCWeak : LocallyConvexSpace ℝ (WeakDual ℝ X) := WeakBilin.locallyConvexSpace
  obtain ⟨Φ, u, hsep, hu⟩ :=
    geometric_hahn_banach_closed_point hK_conv isClosed_closure hnot_mem
  let φ : StrongDual ℝ (WeakDual ℝ X) :=
    Φ.comp (ContinuousLinearMap.inl ℝ (WeakDual ℝ X) ℝ)
  set α : ℝ := Φ (0, 1)
  have hΦ_decomp (p : WeakDual ℝ X × ℝ) : Φ p = φ p.1 + α * p.2 := by
    have hp : p = (p.1, 0) + p.2 • (0, (1 : ℝ)) := by ext <;> simp
    calc Φ p = Φ ((p.1, 0) + p.2 • (0, (1 : ℝ))) := congrArg Φ hp
      _ = Φ (p.1, 0) + p.2 • Φ (0, (1 : ℝ)) := by rw [map_add, map_smul]
      _ = φ p.1 + α * p.2 := by simp [φ, α, smul_eq_mul, mul_comm]
  obtain ⟨xHat, hxHat⟩ := LinearMap.dualEmbedding_surjective (topDualPairing ℝ X) φ
  have hφ_eval (w : WeakDual ℝ X) : φ w = w xHat :=
    (DFunLike.congr_fun hxHat w).symm
  obtain ⟨p₀, hp₀⟩ := weakStarConjEpigraph_nonempty hf_prop hf_lsc hf_conv
  obtain ⟨q₀, hq₀⟩ := weakStarConjEpigraph_nonempty hg_prop hg_lsc hg_conv
  have hpair_lt {p q : WeakDual ℝ X × ℝ} (hp : p ∈ weakStarConjEpigraph f)
      (hq : q ∈ weakStarConjEpigraph g) :
      p.1 xHat + α * p.2 + (q.1 xHat + α * q.2) < u := by
    have h1 := hsep (p + q) (subset_closure ⟨p, hp, q, hq, rfl⟩)
    rw [hΦ_decomp, hφ_eval] at h1
    have hadd_apply : (p + q).1 xHat = p.1 xHat + q.1 xHat := rfl
    rw [hadd_apply, Prod.snd_add] at h1
    linarith
  have hzBar_gt : u < zBar.1 xHat + α * zBar.2 := by
    have h1 := hu
    rw [hΦ_decomp, hφ_eval] at h1
    exact h1
  rcases lt_trichotomy α 0 with hα_neg | hα_zero | hα_pos
  · set β : ℝ := (-α)⁻¹
    have hβ : 0 < β := inv_pos.2 (neg_pos.2 hα_neg)
    set xTilde : X := β • xHat
    set w : ℝ := β * u
    have hβ_neg_α : β * (-α) = 1 := inv_mul_cancel₀ (neg_ne_zero.2 hα_neg.ne)
    have hfm_f : TauCeti.fenchelConjugate (topDualPairing ℝ X)
        (TauCeti.fenchelConjugate (topDualPairing ℝ X).flip f) = f :=
      TauCeti.fenchelConjugate_flip_fenchelConjugate_eq (B := (topDualPairing ℝ X).flip)
        (fun ℓ ↦ ⟨ℓ, fun _ ↦ rfl⟩) hf_conv hf_lsc hf_prop.ne_bot
    have hfm_g : TauCeti.fenchelConjugate (topDualPairing ℝ X)
        (TauCeti.fenchelConjugate (topDualPairing ℝ X).flip g) = g :=
      TauCeti.fenchelConjugate_flip_fenchelConjugate_eq (B := (topDualPairing ℝ X).flip)
        (fun ℓ ↦ ⟨ℓ, fun _ ↦ rfl⟩) hg_conv hg_lsc hg_prop.ne_bot
    have hpair_scaled {y z : StrongDual ℝ X}
        (hy : TauCeti.fenchelConjugate (topDualPairing ℝ X).flip f y ≠ ⊤)
        (hz : TauCeti.fenchelConjugate (topDualPairing ℝ X).flip g z ≠ ⊤) :
        (y xTilde - (TauCeti.fenchelConjugate (topDualPairing ℝ X).flip f y).toReal) +
          (z xTilde - (TauCeti.fenchelConjugate (topDualPairing ℝ X).flip g z).toReal) ≤ w := by
      have hy_bot := hf_prop.fenchelConjugate_ne_bot (topDualPairing ℝ X).flip y
      have hz_bot := hg_prop.fenchelConjugate_ne_bot (topDualPairing ℝ X).flip z
      set ry : ℝ := (TauCeti.fenchelConjugate (topDualPairing ℝ X).flip f y).toReal
      set rz : ℝ := (TauCeti.fenchelConjugate (topDualPairing ℝ X).flip g z).toReal
      have hlt_u := hpair_lt
        (p := (StrongDual.toWeakDual y, ry)) (by simp [EReal.coe_toReal hy hy_bot, ry])
        (q := (StrongDual.toWeakDual z, rz)) (by simp [EReal.coe_toReal hz hz_bot, rz])
      simp only [StrongDual.toWeakDual_apply] at hlt_u
      have hscaled := mul_le_mul_of_nonneg_left hlt_u.le hβ.le
      simp only [xTilde, w, map_smul, smul_eq_mul]
      have h_alg : β * (y xHat + α * ry + (z xHat + α * rz)) =
          β * y xHat - ry + (β * z xHat - rz) := by
        linear_combination -(ry + rz) * hβ_neg_α
      linarith
    have hfg_le : f xTilde + g xTilde ≤ (w : EReal) := by
      refine le_of_not_gt fun hgt ↦ ?_
      have hq₀_top : TauCeti.fenchelConjugate (topDualPairing ℝ X).flip g
          (WeakDual.toStrongDual q₀.1) ≠ ⊤ :=
        ne_top_of_le_ne_top (EReal.coe_ne_top q₀.2) hq₀
      have hp₀_top : TauCeti.fenchelConjugate (topDualPairing ℝ X).flip f
          (WeakDual.toStrongDual p₀.1) ≠ ⊤ :=
        ne_top_of_le_ne_top (EReal.coe_ne_top p₀.2) hp₀
      have hf_top : f xTilde ≠ ⊤ := by
        intro hft
        set M : ℝ := w - ((WeakDual.toStrongDual q₀.1) xTilde -
          (TauCeti.fenchelConjugate (topDualPairing ℝ X).flip g
            (WeakDual.toStrongDual q₀.1)).toReal) + 1
        have hlt_f : (M : EReal) < f xTilde := hft ▸ EReal.coe_lt_top M
        rw [← hfm_f, TauCeti.fenchelConjugate_apply, lt_iSup_iff] at hlt_f
        obtain ⟨y, hy_gt⟩ := hlt_f
        have hy_top : TauCeti.fenchelConjugate (topDualPairing ℝ X).flip f y ≠ ⊤ := by
          intro hyt
          simp [hyt] at hy_gt
        have hy_bot := hf_prop.fenchelConjugate_ne_bot (topDualPairing ℝ X).flip y
        rw [← EReal.coe_toReal hy_top hy_bot, topDualPairing_apply, ← EReal.coe_sub,
          EReal.coe_lt_coe_iff] at hy_gt
        have hps := hpair_scaled hy_top hq₀_top
        simp only [M, WeakDual.toStrongDual_apply] at hy_gt hps
        linarith
      have hg_top : g xTilde ≠ ⊤ := by
        intro hgt'
        set M : ℝ := w - ((WeakDual.toStrongDual p₀.1) xTilde -
          (TauCeti.fenchelConjugate (topDualPairing ℝ X).flip f
            (WeakDual.toStrongDual p₀.1)).toReal) + 1
        have hlt_g : (M : EReal) < g xTilde := hgt' ▸ EReal.coe_lt_top M
        rw [← hfm_g, TauCeti.fenchelConjugate_apply, lt_iSup_iff] at hlt_g
        obtain ⟨z, hz_gt⟩ := hlt_g
        have hz_top : TauCeti.fenchelConjugate (topDualPairing ℝ X).flip g z ≠ ⊤ := by
          intro hzt
          simp [hzt] at hz_gt
        have hz_bot := hg_prop.fenchelConjugate_ne_bot (topDualPairing ℝ X).flip z
        rw [← EReal.coe_toReal hz_top hz_bot, topDualPairing_apply, ← EReal.coe_sub,
          EReal.coe_lt_coe_iff] at hz_gt
        have hps := hpair_scaled hp₀_top hz_top
        simp only [M, WeakDual.toStrongDual_apply] at hz_gt hps
        linarith
      rw [← EReal.coe_toReal hf_top (hf_prop.ne_bot xTilde),
        ← EReal.coe_toReal hg_top (hg_prop.ne_bot xTilde), ← EReal.coe_add,
        EReal.coe_lt_coe_iff] at hgt
      set δ : ℝ := ((f xTilde).toReal + (g xTilde).toReal - w) / 2
      have hδ : 0 < δ := by dsimp [δ]; linarith
      have hlt_f : (((f xTilde).toReal - δ : ℝ) : EReal) < f xTilde :=
        (EReal.coe_lt_coe_iff.2 (by linarith)).trans_eq
          (EReal.coe_toReal hf_top (hf_prop.ne_bot xTilde))
      have hlt_g : (((g xTilde).toReal - δ : ℝ) : EReal) < g xTilde :=
        (EReal.coe_lt_coe_iff.2 (by linarith)).trans_eq
          (EReal.coe_toReal hg_top (hg_prop.ne_bot xTilde))
      conv_rhs at hlt_f => rw [← hfm_f, TauCeti.fenchelConjugate_apply]
      conv_rhs at hlt_g => rw [← hfm_g, TauCeti.fenchelConjugate_apply]
      rw [lt_iSup_iff] at hlt_f hlt_g
      obtain ⟨y, hy_gt⟩ := hlt_f
      obtain ⟨z, hz_gt⟩ := hlt_g
      have hy_top : TauCeti.fenchelConjugate (topDualPairing ℝ X).flip f y ≠ ⊤ := by
        intro hyt; simp [hyt] at hy_gt
      have hz_top : TauCeti.fenchelConjugate (topDualPairing ℝ X).flip g z ≠ ⊤ := by
        intro hzt; simp [hzt] at hz_gt
      rw [← EReal.coe_toReal hy_top (hf_prop.fenchelConjugate_ne_bot _ y),
        topDualPairing_apply, ← EReal.coe_sub, EReal.coe_lt_coe_iff] at hy_gt
      rw [← EReal.coe_toReal hz_top (hg_prop.fenchelConjugate_ne_bot _ z),
        topDualPairing_apply, ← EReal.coe_sub, EReal.coe_lt_coe_iff] at hz_gt
      have hps := hpair_scaled hy_top hz_top
      dsimp [δ] at hy_gt hz_gt
      linarith
    have hconj_bound : ((WeakDual.toStrongDual zBar.1 xTilde : EReal) - (w : EReal)) ≤
        (zBar.2 : EReal) := by
      have hsub := TauCeti.sub_le_fenchelConjugate (topDualPairing ℝ X).flip (f + g) xTilde
        (WeakDual.toStrongDual zBar.1)
      rw [LinearMap.flip_apply, topDualPairing_apply, Pi.add_apply] at hsub
      exact (EReal.sub_le_sub le_rfl hfg_le).trans (hsub.trans hzBar)
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff] at hconj_bound
    have hscaled := mul_lt_mul_of_pos_left hzBar_gt hβ
    simp only [xTilde, w, WeakDual.toStrongDual_apply, map_smul, smul_eq_mul] at hconj_bound hscaled
    have h_alg : β * (zBar.1 xHat + α * zBar.2) = β * zBar.1 xHat - zBar.2 := by
      linear_combination -zBar.2 * hβ_neg_α
    linarith
  · rw [hα_zero] at hpair_lt hzBar_gt
    simp only [zero_mul, add_zero] at hpair_lt hzBar_gt
    obtain ⟨x₀, hfx₀, hgx₀⟩ := hdom
    let S₁ : Set ℝ := (fun y : StrongDual ℝ X ↦ y xHat) ''
      {y | TauCeti.fenchelConjugate (topDualPairing ℝ X).flip f y ≠ ⊤}
    let S₂ : Set ℝ := (fun z : StrongDual ℝ X ↦ z xHat) ''
      {z | TauCeti.fenchelConjugate (topDualPairing ℝ X).flip g z ≠ ⊤}
    have hS₁_ne : S₁.Nonempty := by
      refine ⟨WeakDual.toStrongDual p₀.1 xHat, WeakDual.toStrongDual p₀.1, ?_, rfl⟩
      exact ne_top_of_le_ne_top (EReal.coe_ne_top p₀.2) hp₀
    have hS₂_ne : S₂.Nonempty := by
      refine ⟨WeakDual.toStrongDual q₀.1 xHat, WeakDual.toStrongDual q₀.1, ?_, rfl⟩
      exact ne_top_of_le_ne_top (EReal.coe_ne_top q₀.2) hq₀
    have hS₁_bdd : BddAbove S₁ := by
      refine ⟨u - q₀.1 xHat, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      have hy_bot := hf_prop.fenchelConjugate_ne_bot (topDualPairing ℝ X).flip y
      have hlt := hpair_lt (p := (StrongDual.toWeakDual y,
        (TauCeti.fenchelConjugate (topDualPairing ℝ X).flip f y).toReal))
        (by simp [EReal.coe_toReal hy hy_bot]) hq₀
      simp only [StrongDual.toWeakDual_apply] at hlt
      linarith
    have hS₂_bdd : BddAbove S₂ := by
      refine ⟨u - p₀.1 xHat, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      have hz_bot := hg_prop.fenchelConjugate_ne_bot (topDualPairing ℝ X).flip z
      have hlt := hpair_lt hp₀ (q := (StrongDual.toWeakDual z,
        (TauCeti.fenchelConjugate (topDualPairing ℝ X).flip g z).toReal))
        (by simp [EReal.coe_toReal hz hz_bot])
      simp only [StrongDual.toWeakDual_apply] at hlt
      linarith
    set M₁ : ℝ := sSup S₁
    set M₂ : ℝ := sSup S₂
    have hM₁_add_M₂ : M₁ + M₂ ≤ u := by
      rw [← le_sub_iff_add_le]
      refine csSup_le hS₁_ne ?_
      rintro _ ⟨y, hy, rfl⟩
      rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
      refine csSup_le hS₂_ne ?_
      rintro _ ⟨z, hz, rfl⟩
      have hy_bot := hf_prop.fenchelConjugate_ne_bot (topDualPairing ℝ X).flip y
      have hz_bot := hg_prop.fenchelConjugate_ne_bot (topDualPairing ℝ X).flip z
      have hlt := hpair_lt
        (p := (StrongDual.toWeakDual y,
          (TauCeti.fenchelConjugate (topDualPairing ℝ X).flip f y).toReal))
        (by simp [EReal.coe_toReal hy hy_bot])
        (q := (StrongDual.toWeakDual z,
          (TauCeti.fenchelConjugate (topDualPairing ℝ X).flip g z).toReal))
        (by simp [EReal.coe_toReal hz hz_bot])
      simp only [StrongDual.toWeakDual_apply] at hlt
      linarith
    have hgap : 0 < zBar.1 xHat - (M₁ + M₂) := by linarith
    set C₀ : ℝ := |((f x₀).toReal + (g x₀).toReal + zBar.2) - zBar.1 x₀| + 1
    set t : ℝ := max 1 (C₀ / (zBar.1 xHat - (M₁ + M₂)))
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hf_ray := le_add_coe_of_forall_dom_fenchelConjugate_le hf_prop hf_lsc hf_conv hfx₀
      (fun y hy ↦ le_csSup hS₁_bdd ⟨y, hy, rfl⟩) ht_pos.le
    have hg_ray := le_add_coe_of_forall_dom_fenchelConjugate_le hg_prop hg_lsc hg_conv hgx₀
      (fun z hz ↦ le_csSup hS₂_bdd ⟨z, hz, rfl⟩) ht_pos.le
    have hsub := TauCeti.sub_le_fenchelConjugate (topDualPairing ℝ X).flip (f + g)
      (x₀ + t • xHat) (WeakDual.toStrongDual zBar.1)
    rw [LinearMap.flip_apply, topDualPairing_apply, Pi.add_apply] at hsub
    have htot : ((WeakDual.toStrongDual zBar.1 (x₀ + t • xHat) : EReal) -
        (((f x₀).toReal + t * M₁ : ℝ) + ((g x₀).toReal + t * M₂ : ℝ) : ℝ)) ≤
        (zBar.2 : EReal) := by
      refine (EReal.sub_le_sub le_rfl ?_).trans (hsub.trans hzBar)
      rw [← EReal.coe_toReal hfx₀ (hf_prop.ne_bot x₀)] at hf_ray
      rw [← EReal.coe_toReal hgx₀ (hg_prop.ne_bot x₀)] at hg_ray
      calc f (x₀ + t • xHat) + g (x₀ + t • xHat)
          ≤ (((f x₀).toReal + t * M₁ : ℝ) : EReal) + (((g x₀).toReal + t * M₂ : ℝ) : EReal) :=
            add_le_add hf_ray hg_ray
        _ = ((((f x₀).toReal + t * M₁) + ((g x₀).toReal + t * M₂) : ℝ) : EReal) :=
            (EReal.coe_add _ _).symm
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff, WeakDual.toStrongDual_apply, map_add, map_smul,
      smul_eq_mul] at htot
    have ht_ge : C₀ / (zBar.1 xHat - (M₁ + M₂)) ≤ t := le_max_right _ _
    have hprod : C₀ ≤ t * (zBar.1 xHat - (M₁ + M₂)) := (div_le_iff₀ hgap).1 ht_ge
    have habs := le_abs_self (((f x₀).toReal + (g x₀).toReal + zBar.2) - zBar.1 x₀)
    dsimp [C₀] at hprod
    nlinarith
  · set s : ℝ := max 0 ((u - (p₀.1 xHat + α * p₀.2 + (q₀.1 xHat + α * q₀.2)) + 1) / α)
    have hs_nonneg : 0 ≤ s := le_max_left _ _
    have hp₀_shift : (p₀.1, p₀.2 + s) ∈ weakStarConjEpigraph f := by
      rw [mem_weakStarConjEpigraph_iff, EReal.coe_add]
      exact hp₀.trans (le_add_of_nonneg_right (EReal.coe_nonneg.2 hs_nonneg))
    have hlt := hpair_lt hp₀_shift hq₀
    have hs_ge : (u - (p₀.1 xHat + α * p₀.2 + (q₀.1 xHat + α * q₀.2)) + 1) / α ≤ s :=
      le_max_right _ _
    have hprod := (div_le_iff₀ hα_pos).1 hs_ge
    nlinarith

/-- **Boţ–Grad–Wanka conjugate epigraph sum rule (finite family)** on a locally convex
topological vector space: for `1 ≤ m` and proper, lower semicontinuous `f i : X → EReal` with
convex real epigraphs and `∃ x₀, ∀ i, f i x₀ ≠ ⊤`, `epi (∑ i, f i)⋆` equals the weak-* closure
of `∑ i, epi (f i)⋆` in `WeakDual ℝ X × ℝ`. -/
theorem weakStarConjEpigraph_sum_eq_closure {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
    {m : ℕ} (hm : 1 ≤ m) (f : Fin m → X → EReal)
    (hprop : ∀ i, TauCeti.IsProper (f i))
    (hconv : ∀ i, Convex ℝ {p : X × ℝ | f i p.1 ≤ (p.2 : EReal)})
    (hlsc : ∀ i, LowerSemicontinuous (f i))
    (hdom : ∃ x₀, ∀ i, f i x₀ ≠ ⊤) :
    weakStarConjEpigraph (∑ i, f i) = closure (∑ i, weakStarConjEpigraph (f i)) := by
  induction m with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · rw [Fin.sum_univ_one, Fin.sum_univ_one]
      exact (isClosed_weakStarConjEpigraph (f 0)).closure_eq.symm
    · have hsum_f : (∑ i : Fin (k + 1), f i) =
          (∑ i : Fin k, f i.castSucc) + f (Fin.last k) := by
        ext x; simp [Fin.sum_univ_castSucc]
      have hsum_epi : (∑ i : Fin (k + 1), weakStarConjEpigraph (f i)) =
          (∑ i : Fin k, weakStarConjEpigraph (f i.castSucc)) +
            weakStarConjEpigraph (f (Fin.last k)) := by
        simp [Fin.sum_univ_castSucc]
      obtain ⟨x₀, hx₀⟩ := hdom
      have hprop_init : TauCeti.IsProper (∑ i : Fin k, f i.castSucc) :=
        isProper_sum_fin (fun i ↦ f i.castSucc) (fun i ↦ hprop i.castSucc)
          ⟨x₀, fun i ↦ hx₀ i.castSucc⟩
      have hconv_init : Convex ℝ {p : X × ℝ | (∑ i : Fin k, f i.castSucc) p.1 ≤ (p.2 : EReal)} :=
        convex_epigraph_sum_fin (fun i ↦ f i.castSucc)
          (fun i x ↦ (hprop i.castSucc).ne_bot x) (fun i ↦ hconv i.castSucc)
      have hlsc_init : LowerSemicontinuous (∑ i : Fin k, f i.castSucc) :=
        lowerSemicontinuous_sum_fin (fun i ↦ f i.castSucc)
          (fun i x ↦ (hprop i.castSucc).ne_bot x) (fun i ↦ hlsc i.castSucc)
      have hdom_init : ∃ y₀, (∑ i : Fin k, f i.castSucc) y₀ ≠ ⊤ ∧ f (Fin.last k) y₀ ≠ ⊤ :=
        ⟨x₀, ne_top_sum_fin_at (fun i ↦ f i.castSucc) (fun i ↦ hx₀ i.castSucc), hx₀ (Fin.last k)⟩
      rw [hsum_f, hsum_epi,
        weakStarConjEpigraph_add_eq_closure hprop_init (hprop (Fin.last k)) hconv_init
          (hconv (Fin.last k)) hlsc_init (hlsc (Fin.last k)) hdom_init,
        ih (by omega) (fun i ↦ f i.castSucc) (fun i ↦ hprop i.castSucc) (fun i ↦ hconv i.castSucc)
          (fun i ↦ hlsc i.castSucc) ⟨x₀, fun i ↦ hx₀ i.castSucc⟩,
        closure_closure_add_eq_closure_add]

/-- **Norm-closure conjugate epigraph sum rule on a reflexive Banach space**: when `X` is a
reflexive real Banach space (`Function.Bijective (NormedSpace.inclusionInDoubleDual ℝ X)`) and
`1 ≤ m`, `epi (∑ i, f i)⋆` coincides with the norm closure of `∑ i, epi (f i)⋆` in
`StrongDual ℝ X × ℝ`. -/
theorem conjEpigraph_sum_eq_closure_of_reflexive {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X]
    (hrefl : Function.Bijective (NormedSpace.inclusionInDoubleDual ℝ X))
    {m : ℕ} (hm : 1 ≤ m) (f : Fin m → X → EReal)
    (hprop : ∀ i, TauCeti.IsProper (f i))
    (hconv : ∀ i, Convex ℝ {p : X × ℝ | f i p.1 ≤ (p.2 : EReal)})
    (hlsc : ∀ i, LowerSemicontinuous (f i))
    (hdom : ∃ x₀, ∀ i, f i x₀ ≠ ⊤) :
    conjEpigraph (∑ i, f i) = closure (∑ i, conjEpigraph (f i)) := by
  have hsub := sum_conjEpigraph_subset_conjEpigraph_sum hm f (fun i x ↦ (hprop i).ne_bot x)
  refine subset_antisymm ?_ ((isClosed_conjEpigraph_of_norm (∑ i, f i)).closure_subset_iff.2 hsub)
  intro pBar hpBar
  by_contra hnot_mem
  obtain ⟨Ψ, u, hsep, hu⟩ := geometric_hahn_banach_closed_point
    (convex_sum_conjEpigraph hm f).closure isClosed_closure hnot_mem
  let ψ : StrongDual ℝ (StrongDual ℝ X) :=
    Ψ.comp (ContinuousLinearMap.inl ℝ (StrongDual ℝ X) ℝ)
  set α : ℝ := Ψ (0, 1)
  have hΨ_decomp (p : StrongDual ℝ X × ℝ) : Ψ p = ψ p.1 + α * p.2 := by
    have hp : p = (p.1, 0) + p.2 • (0, (1 : ℝ)) := by ext <;> simp
    calc Ψ p = Ψ ((p.1, 0) + p.2 • (0, (1 : ℝ))) := congrArg Ψ hp
      _ = Ψ (p.1, 0) + p.2 • Ψ (0, (1 : ℝ)) := by rw [map_add, map_smul]
      _ = ψ p.1 + α * p.2 := by simp [ψ, α, smul_eq_mul, mul_comm]
  obtain ⟨xHat, hxHat⟩ := hrefl.2 ψ
  have hψ_eval (xStar : StrongDual ℝ X) : ψ xStar = xStar xHat := by
    rw [← hxHat, NormedSpace.dual_def]
  have hw_mem : (StrongDual.toWeakDual pBar.1, pBar.2) ∈
      closure (∑ i, weakStarConjEpigraph (f i)) := by
    rw [← weakStarConjEpigraph_sum_eq_closure hm f hprop hconv hlsc hdom]
    exact hpBar
  have hU_open : IsOpen {q : WeakDual ℝ X × ℝ | u < q.1 xHat + α * q.2} :=
    isOpen_lt continuous_const (((WeakDual.eval_continuous xHat).comp continuous_fst).add
      (continuous_const.mul continuous_snd))
  have hpBar_U : (StrongDual.toWeakDual pBar.1, pBar.2) ∈
      {q : WeakDual ℝ X × ℝ | u < q.1 xHat + α * q.2} := by
    simpa [hΨ_decomp, hψ_eval] using hu
  obtain ⟨q, hq_U, hq_sum⟩ := mem_closure_iff.1 hw_mem _ hU_open hpBar_U
  have hq_norm : (WeakDual.toStrongDual q.1, q.2) ∈ ∑ i, conjEpigraph (f i) := by
    rw [← image_toStrongDual_sum_weakStarConjEpigraph hm f]
    exact ⟨q, hq_sum, rfl⟩
  have hlt := hsep (WeakDual.toStrongDual q.1, q.2) (subset_closure hq_norm)
  rw [hΨ_decomp, hψ_eval] at hlt
  exact (not_lt_of_gt hq_U) hlt

end EpigraphSum

/-! ### Theorem 2 (`\label{jekumyaar}`): Jeyakumar–Lee–Dinh representation -/
section JeyakumarLeeDinh

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]

/-- **Jeyakumar–Lee–Dinh representation of the conjugate epigraph**: for any `f : X → EReal`
never taking `⊥` and finite at `xBar` (`f xBar = r`), `conjEpigraph f` equals the union over
`0 ≤ ε` of `{(xStar, xStar xBar + ε - r) | xStar ∈ ∂_ε f(xBar)}`. -/
theorem conjEpigraph_eq_biUnion_epsSubdifferential {f : X → EReal}
    (hbot : ∀ x, f x ≠ ⊥) {xBar : X} {r : ℝ} (hr : f xBar = (r : EReal)) :
    conjEpigraph f =
      ⋃ (ε : ℝ) (_ : 0 ≤ ε),
        {p : StrongDual ℝ X × ℝ |
          p.1 ∈ TauCeti.epsSubdifferential (topDualPairing ℝ X).flip f ε xBar ∧
            p.2 = p.1 xBar + ε - r} := by
  have hxBar_top : f xBar ≠ ⊤ := hr ▸ EReal.coe_ne_top r
  have hxBar_toReal : (f xBar).toReal = r := hr ▸ EReal.toReal_coe r
  ext ⟨xStar, s⟩
  simp only [mem_conjEpigraph_iff, mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  constructor
  · intro hs
    have hfb := TauCeti.fenchelConjugate_ne_bot (topDualPairing ℝ X).flip hxBar_top xStar
    have hft : TauCeti.fenchelConjugate (topDualPairing ℝ X).flip f xStar ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top s) hs
    set t : ℝ := (TauCeti.fenchelConjugate (topDualPairing ℝ X).flip f xStar).toReal
    have ht_le_s : t ≤ s := by
      rw [← EReal.coe_toReal hft hfb, EReal.coe_le_coe_iff] at hs
      exact hs
    have hfy :=
      TauCeti.le_toReal_add_toReal_fenchelConjugate (topDualPairing ℝ X).flip hxBar_top hft
    rw [LinearMap.flip_apply, topDualPairing_apply, hxBar_toReal] at hfy
    refine ⟨r + s - xStar xBar, by linarith, ?_, by ring⟩
    rw [TauCeti.mem_epsSubdifferential_iff_toReal_add_toReal_fenchelConjugate_le,
      LinearMap.flip_apply, topDualPairing_apply, hxBar_toReal]
    exact ⟨hbot xBar, hxBar_top, hft, by linarith⟩
  · rintro ⟨ε, -, hxStar, rfl⟩
    obtain ⟨-, -, hft, hreal⟩ :=
      (TauCeti.mem_epsSubdifferential_iff_toReal_add_toReal_fenchelConjugate_le
        (topDualPairing ℝ X).flip).1 hxStar
    have hfb := TauCeti.fenchelConjugate_ne_bot (topDualPairing ℝ X).flip hxBar_top xStar
    rw [LinearMap.flip_apply, topDualPairing_apply, hxBar_toReal] at hreal
    rw [← EReal.coe_toReal hft hfb, EReal.coe_le_coe_iff]
    linarith

end JeyakumarLeeDinh

/-! ### Theorem 3 (`\label{thibault}`): Brøndsted–Rockafellar `2ε` approximation -/
section BrondstedRockafellarTwoEps

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- **Brøndsted–Rockafellar theorem with `2ε` value-gap bound (`0 < ε`)**: for proper, lower
semicontinuous `f : X → EReal` with convex real epigraph, `0 < ε`, and `xBarStar ∈ ∂_ε f(xBar)`,
there exist `x` with `f x ≠ ⊤` and `xStar ∈ ∂f(x)` such that `‖x - xBar‖ ≤ √ε`,
`‖xStar - xBarStar‖ ≤ √ε`, and `|(f x).toReal - (f xBar).toReal - xStar (x - xBar)| ≤ 2 * ε`. -/
theorem brondsted_rockafellar_two_eps {f : X → EReal} (hf_prop : TauCeti.IsProper f)
    (hlsc : LowerSemicontinuous f) (hf_conv : Convex ℝ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)})
    {ε : ℝ} (hε : 0 < ε) {xBar : X} {xBarStar : StrongDual ℝ X}
    (hxBarStar : xBarStar ∈ TauCeti.epsSubdifferential (topDualPairing ℝ X).flip f ε xBar) :
    ∃ (x : X) (xStar : StrongDual ℝ X),
      f x ≠ ⊤ ∧
      xStar ∈ TauCeti.subdifferential (topDualPairing ℝ X).flip f x ∧
      ‖x - xBar‖ ≤ Real.sqrt ε ∧
      ‖xStar - xBarStar‖ ≤ Real.sqrt ε ∧
      |(f x).toReal - (f xBar).toReal - xStar (x - xBar)| ≤ 2 * ε := by
  obtain ⟨x, xStar, hx_top, hxStar, hprim, hdual, -⟩ :=
    TauCeti.brondsted_rockafellar_sqrt hf_prop hlsc hf_conv hε hxBarStar
  refine ⟨x, xStar, hx_top, hxStar, hprim, hdual, ?_⟩
  have hsub1 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential
    (topDualPairing ℝ X).flip hxStar
    (TauCeti.ne_top_of_mem_epsSubdifferential (topDualPairing ℝ X).flip hxBarStar)
  rw [LinearMap.flip_apply, topDualPairing_apply, ← neg_sub x xBar, map_neg] at hsub1
  have hsub2 := TauCeti.toReal_add_sub_le_toReal_of_mem_epsSubdifferential
    (topDualPairing ℝ X).flip hxBarStar hx_top
  rw [LinearMap.flip_apply, topDualPairing_apply] at hsub2
  have hdual_pair : |(xBarStar - xStar) (x - xBar)| ≤ ε := by
    calc |(xBarStar - xStar) (x - xBar)|
        ≤ ‖xBarStar - xStar‖ * ‖x - xBar‖ := (xBarStar - xStar).le_opNorm (x - xBar)
      _ = ‖xStar - xBarStar‖ * ‖x - xBar‖ := by rw [norm_sub_rev]
      _ ≤ Real.sqrt ε * Real.sqrt ε :=
          mul_le_mul hdual hprim (norm_nonneg _) (Real.sqrt_nonneg ε)
      _ = ε := Real.mul_self_sqrt hε.le
  rw [sub_apply, abs_le] at hdual_pair
  rw [abs_le]
  exact ⟨by linarith [hsub2, hdual_pair.1], by linarith [hsub1]⟩

/-- **Brøndsted–Rockafellar theorem with `2ε` value-gap bound (`0 ≤ ε`)**: extends
`brondsted_rockafellar_two_eps` to `0 ≤ ε` by taking `(xBar, xBarStar)` when `ε = 0`. -/
theorem brondsted_rockafellar_two_eps_of_nonneg {f : X → EReal} (hf_prop : TauCeti.IsProper f)
    (hlsc : LowerSemicontinuous f) (hf_conv : Convex ℝ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)})
    {ε : ℝ} (hε : 0 ≤ ε) {xBar : X} {xBarStar : StrongDual ℝ X}
    (hxBarStar : xBarStar ∈ TauCeti.epsSubdifferential (topDualPairing ℝ X).flip f ε xBar) :
    ∃ (x : X) (xStar : StrongDual ℝ X),
      f x ≠ ⊤ ∧
      xStar ∈ TauCeti.subdifferential (topDualPairing ℝ X).flip f x ∧
      ‖x - xBar‖ ≤ Real.sqrt ε ∧
      ‖xStar - xBarStar‖ ≤ Real.sqrt ε ∧
      |(f x).toReal - (f xBar).toReal - xStar (x - xBar)| ≤ 2 * ε := by
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · rw [TauCeti.epsSubdifferential_zero] at hxBarStar
    refine ⟨xBar, xBarStar,
      TauCeti.ne_top_of_mem_subdifferential (topDualPairing ℝ X).flip hxBarStar,
      hxBarStar, by simp, by simp, by simp⟩
  · exact brondsted_rockafellar_two_eps hf_prop hlsc hf_conv hε_pos hxBarStar

end BrondstedRockafellarTwoEps

end Papers.arxiv_2302_10297
