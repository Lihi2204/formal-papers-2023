module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Ciaci, "On the transfinite
   symmetric strong diameter two property", arXiv:2302.14414, https://arxiv.org/abs/2302.14414v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.SetTheory.Cardinal.Order

import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Transfinite Symmetric Strong Diameter Two Properties

This module formalizes the foundational definitions, norming relations, linear isometric invariance,
and implication diagram from Section 1 of Stefano Ciaci,
*On the transfinite symmetric strong diameter two property* (`arXiv:2302.14414`).

## Main declarations

- `Papers.arxiv_2302_14414.HasSSD2P`, `Papers.arxiv_2302_14414.hasSSD2P_iff_strong`:
  the symmetric strong diameter two property ($\mathrm{SSD2P}$) and
  its equivalence with the original formulation from Abrahamsen–Nygaard–Põldvere.
- `Papers.arxiv_2302_14414.RNorms`, `Papers.arxiv_2302_14414.Norms`: the $r$-norming and
  norming relations between subsets of $B_X$ and $S_{X^*}$.
- `Papers.arxiv_2302_14414.HasTransfiniteSSD2P`, `Papers.arxiv_2302_14414.HasTransfiniteASSD2P`:
  the transfinite symmetric strong diameter two properties $\mathrm{SSD2P}_\kappa$ and
  $\mathrm{1\text{-}ASSD2P}_\kappa$.
- `Papers.arxiv_2302_14414.IsTransfiniteASQ`, `Papers.arxiv_2302_14414.IsTransfiniteSQ`:
  the transfinite almost squareness properties $\mathrm{ASQ}_\kappa$ and $\mathrm{SQ}_\kappa$.
- `Papers.arxiv_2302_14414.HasTransfiniteSD2P`, `Papers.arxiv_2302_14414.HasTransfiniteASD2P`:
  the transfinite strong diameter two properties $\mathrm{SD2P}_\kappa$ and
  $\mathrm{1\text{-}ASD2P}_\kappa$.
- Implication diagram (`\label{section: introduction}`, Figure 1):
  `IsTransfiniteSQ.isTransfiniteASQ`, `HasTransfiniteASSD2P.hasTransfiniteSSD2P`,
  `HasTransfiniteASD2P.hasTransfiniteSD2P`, `IsTransfiniteSQ.hasTransfiniteASSD2P`,
  `IsTransfiniteASQ.hasTransfiniteSSD2P`, `HasTransfiniteASSD2P.hasTransfiniteASD2P`,
  `HasTransfiniteSSD2P.hasTransfiniteSD2P`, and `hasTransfiniteSSD2P_aleph0_iff_hasSSD2P`.

## Source correspondence

- `main.tex`, `\label{section: introduction}` (lines 60–122).

## Formalization notes

- Section 1 (`main.tex`, lines 75, 102, 104–122, Figure 1, `arXiv:2302.14414v1`) states
  $\mathrm{SQ}_\kappa \implies \mathrm{1\text{-}ASSD2P}_\kappa$ for every infinite cardinal
  $\kappa$, whereas the implication fails at $\kappa = \aleph_0$ and holds for every uncountable
  cardinal $\kappa > \aleph_0$. `IsTransfiniteSQ.hasTransfiniteASSD2P` proves the sharp uncountable
  version (`ℵ₀ < κ`), complemented by the counterexample
  `Papers.arxiv_2302_14414.sq_aleph0_not_imp_assd2p_aleph0` in `SQCounterexample.lean` (see
  `Papers/arxiv_2302_14414/README.md`, `## Formalization Notes`).
-/

@[expose] public section

open Metric Set
open scoped Cardinal

namespace Papers.arxiv_2302_14414

universe u

/-! ### Classical symmetric strong diameter two property -/

section ClassicalSSD2P

variable (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A real normed space `X` has the **symmetric strong diameter two property** ($\mathrm{SSD2P}$)
if for every finite tuple `xStar : Fin n → StrongDual ℝ X` of unit functionals and every `ε > 0`,
there exist `x : Fin n → X` and `y : X` in the closed unit ball `Metric.closedBall 0 1` such that
`1 - ε ≤ ‖y‖`, `x i ± y ∈ Metric.closedBall 0 1`, and `1 - ε ≤ xStar i (x i)` for all `i`. -/
def HasSSD2P : Prop :=
  ∀ (n : ℕ) (xStar : Fin n → StrongDual ℝ X) (ε : ℝ),
    0 < ε → (∀ i, xStar i ∈ Metric.sphere (0 : StrongDual ℝ X) 1) →
    ∃ (x : Fin n → X) (y : X),
      (∀ i, x i ∈ Metric.closedBall (0 : X) 1) ∧
      y ∈ Metric.closedBall (0 : X) 1 ∧
      1 - ε ≤ ‖y‖ ∧
      (∀ i, x i + y ∈ Metric.closedBall (0 : X) 1 ∧ x i - y ∈ Metric.closedBall (0 : X) 1) ∧
      (∀ i, 1 - ε ≤ xStar i (x i))

variable {X}

/-- Definitional unfolding of `HasSSD2P`. -/
theorem hasSSD2P_def :
    HasSSD2P X =
      (∀ (n : ℕ) (xStar : Fin n → StrongDual ℝ X) (ε : ℝ),
        0 < ε → (∀ i, xStar i ∈ Metric.sphere (0 : StrongDual ℝ X) 1) →
        ∃ (x : Fin n → X) (y : X),
          (∀ i, x i ∈ Metric.closedBall (0 : X) 1) ∧
          y ∈ Metric.closedBall (0 : X) 1 ∧
          1 - ε ≤ ‖y‖ ∧
          (∀ i, x i + y ∈ Metric.closedBall (0 : X) 1 ∧ x i - y ∈ Metric.closedBall (0 : X) 1) ∧
          (∀ i, 1 - ε ≤ xStar i (x i))) :=
  rfl

/-- Equivalence with the original Abrahamsen–Nygaard–Põldvere formulation requiring
`1 - ε ≤ xStar i (x i ± y)` (line 68 of `main.tex`). -/
theorem hasSSD2P_iff_strong :
    HasSSD2P X ↔
      ∀ (n : ℕ) (xStar : Fin n → StrongDual ℝ X) (ε : ℝ),
        0 < ε → (∀ i, xStar i ∈ Metric.sphere (0 : StrongDual ℝ X) 1) →
        ∃ (x : Fin n → X) (y : X),
          (∀ i, x i ∈ Metric.closedBall (0 : X) 1) ∧
          y ∈ Metric.closedBall (0 : X) 1 ∧
          1 - ε ≤ ‖y‖ ∧
          (∀ i, x i + y ∈ Metric.closedBall (0 : X) 1 ∧ x i - y ∈ Metric.closedBall (0 : X) 1) ∧
          (∀ i, 1 - ε ≤ xStar i (x i + y) ∧ 1 - ε ≤ xStar i (x i - y)) := by
  refine ⟨fun h n xStar ε hε hxStar ↦ ?_, fun h n xStar ε hε hxStar ↦ ?_⟩
  · obtain ⟨x, y, hxB, hyB, hyNorm, hxyB, hxEval⟩ := h n xStar (ε / 2) (half_pos hε) hxStar
    refine ⟨x, y, hxB, hyB, by linarith, hxyB, fun i ↦ ?_⟩
    have hxStar_norm : ‖xStar i‖ = 1 := by simpa using hxStar i
    have hadd_le : xStar i (x i + y) ≤ 1 := by
      have hb : ‖x i + y‖ ≤ 1 := by simpa using (hxyB i).1
      calc xStar i (x i + y) ≤ ‖xStar i (x i + y)‖ := Real.le_norm_self _
        _ ≤ ‖xStar i‖ * ‖x i + y‖ := (xStar i).le_opNorm _
        _ ≤ 1 * 1 := by rw [hxStar_norm]; exact mul_le_mul_of_nonneg_left hb zero_le_one
        _ = 1 := mul_one 1
    have hsub_le : xStar i (x i - y) ≤ 1 := by
      have hb : ‖x i - y‖ ≤ 1 := by simpa using (hxyB i).2
      calc xStar i (x i - y) ≤ ‖xStar i (x i - y)‖ := Real.le_norm_self _
        _ ≤ ‖xStar i‖ * ‖x i - y‖ := (xStar i).le_opNorm _
        _ ≤ 1 * 1 := by rw [hxStar_norm]; exact mul_le_mul_of_nonneg_left hb zero_le_one
        _ = 1 := mul_one 1
    have h1 : xStar i (x i) + xStar i y ≤ 1 := by simpa [map_add] using hadd_le
    have h2 : xStar i (x i) - xStar i y ≤ 1 := by simpa [map_sub] using hsub_le
    have hxi : 1 - ε / 2 ≤ xStar i (x i) := hxEval i
    refine ⟨?_, ?_⟩
    · rw [map_add]; linarith
    · rw [map_sub]; linarith
  · obtain ⟨x, y, hxB, hyB, hyNorm, hxyB, hxyEval⟩ := h n xStar ε hε hxStar
    refine ⟨x, y, hxB, hyB, hyNorm, hxyB, fun i ↦ ?_⟩
    have h1 : 1 - ε ≤ xStar i (x i) + xStar i y := by simpa [map_add] using (hxyEval i).1
    have h2 : 1 - ε ≤ xStar i (x i) - xStar i y := by simpa [map_sub] using (hxyEval i).2
    linarith

end ClassicalSSD2P

/-! ### Norming relations and transfinite diameter two properties -/

section TransfiniteDefs

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- `RNorms B A r` means that `B ⊆ B_X` **$r$-norms** `A ⊆ S_{X^*}`: for every `xStar ∈ A`,
there exists `x ∈ B` such that `r ≤ xStar x`. -/
def RNorms (B : Set X) (A : Set (StrongDual ℝ X)) (r : ℝ) : Prop :=
  ∀ xStar ∈ A, ∃ x ∈ B, r ≤ xStar x

/-- `Norms B A` means that `B` **norms** `A`: `B` $r$-norms `A` for every `r ∈ (0, 1)`. -/
def Norms (B : Set X) (A : Set (StrongDual ℝ X)) : Prop :=
  ∀ r ∈ Set.Ioo (0 : ℝ) 1, RNorms B A r

/-- Unfolding of `RNorms`. -/
@[simp, grind =]
theorem rNorms_iff {B : Set X} {A : Set (StrongDual ℝ X)} {r : ℝ} :
    RNorms B A r ↔ ∀ xStar ∈ A, ∃ x ∈ B, r ≤ xStar x :=
  Iff.rfl

/-- Unfolding of `Norms`. -/
@[simp, grind =]
theorem norms_iff {B : Set X} {A : Set (StrongDual ℝ X)} :
    Norms B A ↔ ∀ r ∈ Set.Ioo (0 : ℝ) 1, RNorms B A r :=
  Iff.rfl

/-- Monotonicity of `RNorms` in the threshold `r`. -/
theorem RNorms.mono {B : Set X} {A : Set (StrongDual ℝ X)} {r₁ r₂ : ℝ}
    (h : RNorms B A r₂) (hr : r₁ ≤ r₂) : RNorms B A r₁ :=
  fun xStar hxStar ↦ let ⟨x, hxB, hrx⟩ := h xStar hxStar; ⟨x, hxB, hr.trans hrx⟩

/-- Enlarging `B` preserves `RNorms`. -/
theorem RNorms.mono_left {B₁ B₂ : Set X} {A : Set (StrongDual ℝ X)} {r : ℝ}
    (h : RNorms B₁ A r) (hsub : B₁ ⊆ B₂) : RNorms B₂ A r :=
  fun xStar hxStar ↦ let ⟨x, hxB, hrx⟩ := h xStar hxStar; ⟨x, hsub hxB, hrx⟩

/-- Shrinking `A` preserves `RNorms`. -/
theorem RNorms.mono_right {B : Set X} {A₁ A₂ : Set (StrongDual ℝ X)} {r : ℝ}
    (h : RNorms B A₂ r) (hsub : A₁ ⊆ A₂) : RNorms B A₁ r :=
  fun xStar hxStar ↦ h xStar (hsub hxStar)

/-- Enlarging `B` preserves `Norms`. -/
theorem Norms.mono_left {B₁ B₂ : Set X} {A : Set (StrongDual ℝ X)}
    (h : Norms B₁ A) (hsub : B₁ ⊆ B₂) : Norms B₂ A :=
  fun r hr ↦ (h r hr).mono_left hsub

/-- Shrinking `A` preserves `Norms`. -/
theorem Norms.mono_right {B : Set X} {A₁ A₂ : Set (StrongDual ℝ X)}
    (h : Norms B A₂) (hsub : A₁ ⊆ A₂) : Norms B A₁ :=
  fun r hr ↦ (h r hr).mono_right hsub

variable (X)

/-- A real normed space `X` has the **transfinite symmetric strong diameter two property**
$\mathrm{SSD2P}_\kappa$ (`\label{definition: k-SSD2P}` `(i)`) if for every `A ⊆ S_{X^*}` of
cardinality `< κ` and every `ε > 0`, there exist `B ⊆ B_X` which `(1 - ε)`-norms `A` and
`y ∈ B_X` with `1 - ε ≤ ‖y‖` and `x ± y ∈ B_X` for all `x ∈ B`. -/
def HasTransfiniteSSD2P (κ : Cardinal.{u}) : Prop :=
  ∀ (A : Set (StrongDual ℝ X)), A ⊆ Metric.sphere (0 : StrongDual ℝ X) 1 → #A < κ →
    ∀ ε : ℝ, 0 < ε →
    ∃ (B : Set X) (y : X),
      B ⊆ Metric.closedBall (0 : X) 1 ∧
      RNorms B A (1 - ε) ∧
      y ∈ Metric.closedBall (0 : X) 1 ∧
      (∀ x ∈ B, x + y ∈ Metric.closedBall (0 : X) 1 ∧ x - y ∈ Metric.closedBall (0 : X) 1) ∧
      1 - ε ≤ ‖y‖

/-- A real normed space `X` has the **attaining transfinite symmetric strong diameter two
property** $\mathrm{1\text{-}ASSD2P}_\kappa$ (`\label{definition: k-SSD2P}` `(ii)`) if for every
`A ⊆ S_{X^*}` of cardinality `< κ`, there exist `B ⊆ S_X` which norms `A` and `y ∈ S_X`
satisfying `x ± y ∈ S_X` for all `x ∈ B`. -/
def HasTransfiniteASSD2P (κ : Cardinal.{u}) : Prop :=
  ∀ (A : Set (StrongDual ℝ X)), A ⊆ Metric.sphere (0 : StrongDual ℝ X) 1 → #A < κ →
    ∃ (B : Set X) (y : X),
      B ⊆ Metric.sphere (0 : X) 1 ∧
      Norms B A ∧
      y ∈ Metric.sphere (0 : X) 1 ∧
      (∀ x ∈ B, x + y ∈ Metric.sphere (0 : X) 1 ∧ x - y ∈ Metric.sphere (0 : X) 1)

/-- A real normed space `X` is **$\kappa$-almost square** ($\mathrm{ASQ}_\kappa$,
`\label{definition: k-ASQ}` `(i)`) if for every `A ⊆ S_X` of cardinality `< κ` and every
`ε > 0`, there exists `y ∈ S_X` such that `‖x + y‖ ≤ 1 + ε` and `‖x - y‖ ≤ 1 + ε` for all
`x ∈ A`. -/
def IsTransfiniteASQ (κ : Cardinal.{u}) : Prop :=
  ∀ (A : Set X), A ⊆ Metric.sphere (0 : X) 1 → #A < κ →
    ∀ ε : ℝ, 0 < ε →
    ∃ y ∈ Metric.sphere (0 : X) 1,
      ∀ x ∈ A, ‖x + y‖ ≤ 1 + ε ∧ ‖x - y‖ ≤ 1 + ε

/-- A real normed space `X` is **$\kappa$-square** ($\mathrm{SQ}_\kappa$,
`\label{definition: k-ASQ}` `(ii)`) if for every `A ⊆ S_X` of cardinality `< κ`, there exists
`y ∈ S_X` such that `‖x + y‖ ≤ 1` and `‖x - y‖ ≤ 1` for all `x ∈ A`. -/
def IsTransfiniteSQ (κ : Cardinal.{u}) : Prop :=
  ∀ (A : Set X), A ⊆ Metric.sphere (0 : X) 1 → #A < κ →
    ∃ y ∈ Metric.sphere (0 : X) 1,
      ∀ x ∈ A, ‖x + y‖ ≤ 1 ∧ ‖x - y‖ ≤ 1

/-- A real normed space `X` has the **transfinite strong diameter two property**
$\mathrm{SD2P}_\kappa$ (`\label{definition: k-SD2P}` `(i)`) if for every `A ⊆ S_{X^*}` of
cardinality `< κ` and every `ε > 0`, there exist `B ⊆ B_X` which `(1 - ε)`-norms `A` and
`xStar ∈ B_{X^*}` satisfying `1 - ε ≤ xStar x` for all `x ∈ B`. -/
def HasTransfiniteSD2P (κ : Cardinal.{u}) : Prop :=
  ∀ (A : Set (StrongDual ℝ X)), A ⊆ Metric.sphere (0 : StrongDual ℝ X) 1 → #A < κ →
    ∀ ε : ℝ, 0 < ε →
    ∃ (B : Set X) (xStar : StrongDual ℝ X),
      B ⊆ Metric.closedBall (0 : X) 1 ∧
      RNorms B A (1 - ε) ∧
      xStar ∈ Metric.closedBall (0 : StrongDual ℝ X) 1 ∧
      ∀ x ∈ B, 1 - ε ≤ xStar x

/-- A real normed space `X` has the **attaining transfinite strong diameter two property**
$\mathrm{1\text{-}ASD2P}_\kappa$ (`\label{definition: k-SD2P}` `(ii)`) if for every `A ⊆ S_{X^*}`
of cardinality `< κ`, there exist `B ⊆ S_X` which norms `A` and `xStar ∈ S_{X^*}` satisfying
`xStar x = 1` for all `x ∈ B`. -/
def HasTransfiniteASD2P (κ : Cardinal.{u}) : Prop :=
  ∀ (A : Set (StrongDual ℝ X)), A ⊆ Metric.sphere (0 : StrongDual ℝ X) 1 → #A < κ →
    ∃ (B : Set X) (xStar : StrongDual ℝ X),
      B ⊆ Metric.sphere (0 : X) 1 ∧
      Norms B A ∧
      xStar ∈ Metric.sphere (0 : StrongDual ℝ X) 1 ∧
      ∀ x ∈ B, xStar x = 1

end TransfiniteDefs

/-! ### Cardinal monotonicity and isometric equivalence invariance -/

section Monotonicity

variable {X : Type u} [NormedAddCommGroup X]

/-- $\mathrm{ASQ}_\kappa$ is downward monotone in the cardinal `κ`. -/
theorem IsTransfiniteASQ.anti {κ₁ κ₂ : Cardinal.{u}}
    (h : IsTransfiniteASQ X κ₂) (hκ : κ₁ ≤ κ₂) : IsTransfiniteASQ X κ₁ :=
  fun A hA hAcard ε hε ↦ h A hA (hAcard.trans_le hκ) ε hε

/-- $\mathrm{SQ}_\kappa$ is downward monotone in the cardinal `κ`. -/
theorem IsTransfiniteSQ.anti {κ₁ κ₂ : Cardinal.{u}}
    (h : IsTransfiniteSQ X κ₂) (hκ : κ₁ ≤ κ₂) : IsTransfiniteSQ X κ₁ :=
  fun A hA hAcard ↦ h A hA (hAcard.trans_le hκ)

variable [NormedSpace ℝ X]

/-- $\mathrm{SSD2P}_\kappa$ is downward monotone in the cardinal `κ`. -/
theorem HasTransfiniteSSD2P.anti {κ₁ κ₂ : Cardinal.{u}}
    (h : HasTransfiniteSSD2P X κ₂) (hκ : κ₁ ≤ κ₂) : HasTransfiniteSSD2P X κ₁ :=
  fun A hA hAcard ε hε ↦ h A hA (hAcard.trans_le hκ) ε hε

/-- $\mathrm{1\text{-}ASSD2P}_\kappa$ is downward monotone in the cardinal `κ`. -/
theorem HasTransfiniteASSD2P.anti {κ₁ κ₂ : Cardinal.{u}}
    (h : HasTransfiniteASSD2P X κ₂) (hκ : κ₁ ≤ κ₂) : HasTransfiniteASSD2P X κ₁ :=
  fun A hA hAcard ↦ h A hA (hAcard.trans_le hκ)

/-- $\mathrm{SD2P}_\kappa$ is downward monotone in the cardinal `κ`. -/
theorem HasTransfiniteSD2P.anti {κ₁ κ₂ : Cardinal.{u}}
    (h : HasTransfiniteSD2P X κ₂) (hκ : κ₁ ≤ κ₂) : HasTransfiniteSD2P X κ₁ :=
  fun A hA hAcard ε hε ↦ h A hA (hAcard.trans_le hκ) ε hε

/-- $\mathrm{1\text{-}ASD2P}_\kappa$ is downward monotone in the cardinal `κ`. -/
theorem HasTransfiniteASD2P.anti {κ₁ κ₂ : Cardinal.{u}}
    (h : HasTransfiniteASD2P X κ₂) (hκ : κ₁ ≤ κ₂) : HasTransfiniteASD2P X κ₁ :=
  fun A hA hAcard ↦ h A hA (hAcard.trans_le hκ)

end Monotonicity

section Invariance

variable {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private noncomputable def precompDualEquiv (e : X ≃ₗᵢ[ℝ] Y) :
    StrongDual ℝ Y ≃ₗᵢ[ℝ] StrongDual ℝ X where
  toFun f := f.comp e.toLinearIsometry.toContinuousLinearMap
  invFun g := g.comp e.symm.toLinearIsometry.toContinuousLinearMap
  left_inv f := by ext y; simp
  right_inv g := by ext x; simp
  map_add' f₁ f₂ := by ext x; simp
  map_smul' c f := by ext x; simp
  norm_map' f := by
    refine le_antisymm ?_ ?_
    · exact ((f.comp e.toLinearIsometry.toContinuousLinearMap).opNorm_le_bound (norm_nonneg f)
        fun x ↦ by simpa [e.norm_map] using f.le_opNorm (e x))
    · exact f.opNorm_le_bound (norm_nonneg _) fun y ↦ by
        simpa [e.symm.norm_map] using
          (f.comp e.toLinearIsometry.toContinuousLinearMap).le_opNorm (e.symm y)

/-- Linear isometric equivalences preserve $\mathrm{SSD2P}$. -/
theorem LinearIsometryEquiv.hasSSD2P_iff (e : X ≃ₗᵢ[ℝ] Y) : HasSSD2P X ↔ HasSSD2P Y := by
  let d := precompDualEquiv e
  refine ⟨fun hX n yStar ε hε hyStar ↦ ?_, fun hY n xStar ε hε hxStar ↦ ?_⟩
  · obtain ⟨x, y, hxB, hyB, hyNorm, hxyB, hxEval⟩ :=
      hX n (fun i ↦ d (yStar i)) ε hε fun i ↦ by
        have h1 : ‖yStar i‖ = 1 := by simpa using hyStar i
        simp [d.norm_map, h1]
    refine ⟨fun i ↦ e (x i), e y, fun i ↦ by simpa [e.norm_map] using hxB i,
      by simpa [e.norm_map] using hyB, by simpa [e.norm_map] using hyNorm,
      fun i ↦ ⟨by simpa [← map_add, e.norm_map] using (hxyB i).1,
        by simpa [← map_sub, e.norm_map] using (hxyB i).2⟩,
      fun i ↦ hxEval i⟩
  · obtain ⟨x, y, hxB, hyB, hyNorm, hxyB, hxEval⟩ :=
      hY n (fun i ↦ d.symm (xStar i)) ε hε fun i ↦ by
        have h1 : ‖xStar i‖ = 1 := by simpa using hxStar i
        simp [d.symm.norm_map, h1]
    refine ⟨fun i ↦ e.symm (x i), e.symm y, fun i ↦ by simpa [e.symm.norm_map] using hxB i,
      by simpa [e.symm.norm_map] using hyB, by simpa [e.symm.norm_map] using hyNorm,
      fun i ↦ ⟨by simpa [← map_add, e.symm.norm_map] using (hxyB i).1,
        by simpa [← map_sub, e.symm.norm_map] using (hxyB i).2⟩,
      fun i ↦ by dsimp [d, precompDualEquiv] at hxEval; exact hxEval i⟩

/-- Linear isometric equivalences preserve $\mathrm{SSD2P}_\kappa$. -/
theorem LinearIsometryEquiv.hasTransfiniteSSD2P_iff (e : X ≃ₗᵢ[ℝ] Y) (κ : Cardinal.{u}) :
    HasTransfiniteSSD2P X κ ↔ HasTransfiniteSSD2P Y κ := by
  let d := precompDualEquiv e
  refine ⟨fun hX A hA hAcard ε hε ↦ ?_, fun hY A hA hAcard ε hε ↦ ?_⟩
  · let A' : Set (StrongDual ℝ X) := d '' A
    have hA' : A' ⊆ Metric.sphere 0 1 := by
      rintro _ ⟨f, hf, rfl⟩
      have hf1 : ‖f‖ = 1 := by simpa using hA hf
      simp [d.norm_map, hf1]
    have hA'card : #A' = #A := Cardinal.mk_image_eq d.injective
    obtain ⟨B', y', hB'ball, hB'norms, hy'ball, hB'y', hy'norm⟩ :=
      hX A' hA' (hA'card ▸ hAcard) ε hε
    refine ⟨e '' B', e y', ?_, ?_, by simpa [e.norm_map] using hy'ball, ?_,
      by simpa [e.norm_map] using hy'norm⟩
    · rintro _ ⟨x, hx, rfl⟩; simpa [e.norm_map] using hB'ball hx
    · intro f hf
      obtain ⟨x, hxB, hfx⟩ := hB'norms (d f) ⟨f, hf, rfl⟩
      exact ⟨e x, ⟨x, hxB, rfl⟩, hfx⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨by simpa [← map_add, e.norm_map] using (hB'y' x hx).1,
        by simpa [← map_sub, e.norm_map] using (hB'y' x hx).2⟩
  · let A' : Set (StrongDual ℝ Y) := d.symm '' A
    have hA' : A' ⊆ Metric.sphere 0 1 := by
      rintro _ ⟨f, hf, rfl⟩
      have hf1 : ‖f‖ = 1 := by simpa using hA hf
      simp [d.symm.norm_map, hf1]
    have hA'card : #A' = #A := Cardinal.mk_image_eq d.symm.injective
    obtain ⟨B', y', hB'ball, hB'norms, hy'ball, hB'y', hy'norm⟩ :=
      hY A' hA' (hA'card ▸ hAcard) ε hε
    refine ⟨e.symm '' B', e.symm y', ?_, ?_, by simpa [e.symm.norm_map] using hy'ball, ?_,
      by simpa [e.symm.norm_map] using hy'norm⟩
    · rintro _ ⟨x, hx, rfl⟩; simpa [e.symm.norm_map] using hB'ball hx
    · intro f hf
      obtain ⟨x, hxB, hfx⟩ := hB'norms (d.symm f) ⟨f, hf, rfl⟩
      dsimp [d, precompDualEquiv] at hfx
      exact ⟨e.symm x, ⟨x, hxB, rfl⟩, hfx⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨by simpa [← map_add, e.symm.norm_map] using (hB'y' x hx).1,
        by simpa [← map_sub, e.symm.norm_map] using (hB'y' x hx).2⟩

/-- Linear isometric equivalences preserve $\mathrm{1\text{-}ASSD2P}_\kappa$. -/
theorem LinearIsometryEquiv.hasTransfiniteASSD2P_iff (e : X ≃ₗᵢ[ℝ] Y) (κ : Cardinal.{u}) :
    HasTransfiniteASSD2P X κ ↔ HasTransfiniteASSD2P Y κ := by
  let d := precompDualEquiv e
  refine ⟨fun hX A hA hAcard ↦ ?_, fun hY A hA hAcard ↦ ?_⟩
  · let A' : Set (StrongDual ℝ X) := d '' A
    have hA' : A' ⊆ Metric.sphere 0 1 := by
      rintro _ ⟨f, hf, rfl⟩
      have hf1 : ‖f‖ = 1 := by simpa using hA hf
      simp [d.norm_map, hf1]
    have hA'card : #A' = #A := Cardinal.mk_image_eq d.injective
    obtain ⟨B', y', hB'sph, hB'norms, hy'sph, hB'y'⟩ := hX A' hA' (hA'card ▸ hAcard)
    refine ⟨e '' B', e y', ?_, ?_, by simpa [e.norm_map] using hy'sph, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩; simpa [e.norm_map] using hB'sph hx
    · intro r hr f hf
      obtain ⟨x, hxB, hfx⟩ := hB'norms r hr (d f) ⟨f, hf, rfl⟩
      exact ⟨e x, ⟨x, hxB, rfl⟩, hfx⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨by simpa [← map_add, e.norm_map] using (hB'y' x hx).1,
        by simpa [← map_sub, e.norm_map] using (hB'y' x hx).2⟩
  · let A' : Set (StrongDual ℝ Y) := d.symm '' A
    have hA' : A' ⊆ Metric.sphere 0 1 := by
      rintro _ ⟨f, hf, rfl⟩
      have hf1 : ‖f‖ = 1 := by simpa using hA hf
      simp [d.symm.norm_map, hf1]
    have hA'card : #A' = #A := Cardinal.mk_image_eq d.symm.injective
    obtain ⟨B', y', hB'sph, hB'norms, hy'sph, hB'y'⟩ := hY A' hA' (hA'card ▸ hAcard)
    refine ⟨e.symm '' B', e.symm y', ?_, ?_, by simpa [e.symm.norm_map] using hy'sph, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩; simpa [e.symm.norm_map] using hB'sph hx
    · intro r hr f hf
      obtain ⟨x, hxB, hfx⟩ := hB'norms r hr (d.symm f) ⟨f, hf, rfl⟩
      dsimp [d, precompDualEquiv] at hfx
      exact ⟨e.symm x, ⟨x, hxB, rfl⟩, hfx⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨by simpa [← map_add, e.symm.norm_map] using (hB'y' x hx).1,
        by simpa [← map_sub, e.symm.norm_map] using (hB'y' x hx).2⟩

end Invariance

/-! ### Implication diagram (`\label{section: introduction}`, Figure 1) -/

section Implications

variable {X : Type u} [NormedAddCommGroup X]

/-- Every $\mathrm{SQ}_\kappa$ normed space is $\mathrm{ASQ}_\kappa$ (Figure 1, left vertical
arrow). -/
theorem IsTransfiniteSQ.isTransfiniteASQ {κ : Cardinal.{u}} (h : IsTransfiniteSQ X κ) :
    IsTransfiniteASQ X κ := by
  intro A hA hAcard ε hε
  obtain ⟨y, hyS, hy⟩ := h A hA hAcard
  exact ⟨y, hyS, fun x hx ↦ ⟨(hy x hx).1.trans (by linarith), (hy x hx).2.trans (by linarith)⟩⟩

variable [NormedSpace ℝ X]

/-- Every $\mathrm{1\text{-}ASSD2P}_\kappa$ normed space is $\mathrm{SSD2P}_\kappa$ (Figure 1,
middle vertical arrow). -/
theorem HasTransfiniteASSD2P.hasTransfiniteSSD2P {κ : Cardinal.{u}}
    (h : HasTransfiniteASSD2P X κ) : HasTransfiniteSSD2P X κ := by
  intro A hA hAcard ε hε
  obtain ⟨B, y, hBsph, hBnorms, hySph, hBySph⟩ := h A hA hAcard
  have hBball : B ⊆ Metric.closedBall 0 1 := hBsph.trans Metric.sphere_subset_closedBall
  have hyBall : y ∈ Metric.closedBall 0 1 := Metric.sphere_subset_closedBall hySph
  have hyNorm : 1 - ε ≤ ‖y‖ := by
    have : ‖y‖ = 1 := by simpa using hySph
    linarith
  have hByBall : ∀ x ∈ B, x + y ∈ Metric.closedBall 0 1 ∧ x - y ∈ Metric.closedBall 0 1 :=
    fun x hx ↦ ⟨Metric.sphere_subset_closedBall (hBySph x hx).1,
      Metric.sphere_subset_closedBall (hBySph x hx).2⟩
  refine ⟨B, y, hBball, ?_, hyBall, hByBall, hyNorm⟩
  by_cases hε1 : ε < 1
  · exact hBnorms (1 - ε) ⟨by linarith, by linarith⟩
  · push Not at hε1
    intro xStar hxStar
    obtain ⟨x, hxB, hrx⟩ := hBnorms (1 / 2) ⟨by norm_num, by norm_num⟩ xStar hxStar
    exact ⟨x, hxB, by linarith⟩

/-- Every $\mathrm{1\text{-}ASD2P}_\kappa$ normed space is $\mathrm{SD2P}_\kappa$ (Figure 1,
right vertical arrow). -/
theorem HasTransfiniteASD2P.hasTransfiniteSD2P {κ : Cardinal.{u}}
    (h : HasTransfiniteASD2P X κ) : HasTransfiniteSD2P X κ := by
  intro A hA hAcard ε hε
  obtain ⟨B, xStar, hBsph, hBnorms, hxStarSph, hBxStar⟩ := h A hA hAcard
  refine ⟨B, xStar, hBsph.trans Metric.sphere_subset_closedBall, ?_,
    Metric.sphere_subset_closedBall hxStarSph, fun x hx ↦ by rw [hBxStar x hx]; linarith⟩
  by_cases hε1 : ε < 1
  · exact hBnorms (1 - ε) ⟨by linarith, by linarith⟩
  · push Not at hε1
    intro f hf
    obtain ⟨x, hxB, hrx⟩ := hBnorms (1 / 2) ⟨by norm_num, by norm_num⟩ f hf
    exact ⟨x, hxB, by linarith⟩

private lemma exists_sphere_eval_ge {xStar : StrongDual ℝ X} (hxStar : ‖xStar‖ = 1)
    {r : ℝ} (hr : r < 1) :
    ∃ x ∈ Metric.sphere (0 : X) 1, r ≤ xStar x := by
  let r' : ℝ := max r 0
  have hr'0 : 0 ≤ r' := le_max_right r 0
  have hr'1 : r' < ‖xStar‖ := by rw [hxStar]; exact max_lt hr zero_lt_one
  obtain ⟨w, hw⟩ := xStar.exists_mul_lt_of_lt_opNorm hr'0 hr'1
  have hw_pos : 0 < ‖w‖ := by
    by_contra hle
    have hw0 : ‖w‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg w)
    rw [hw0, norm_eq_zero.mp hw0, map_zero, norm_zero, mul_zero] at hw
    exact lt_irrefl 0 hw
  let sgn : ℝ := if 0 ≤ xStar w then 1 else -1
  have hsgn_abs : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  let x : X := (sgn * ‖w‖⁻¹) • w
  refine ⟨x, ?_, ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_mul, Real.norm_eq_abs, hsgn_abs, one_mul,
      Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
  · have hmul : sgn * xStar w = |xStar w| := by
      dsimp [sgn]
      split_ifs with h0
      · rw [one_mul, abs_of_nonneg h0]
      · rw [neg_one_mul, abs_of_neg (not_le.mp h0)]
    have hxx : xStar x = |xStar w| * ‖w‖⁻¹ := by
      dsimp [x]; rw [map_smul, smul_eq_mul, mul_comm sgn ‖w‖⁻¹, mul_assoc, hmul, mul_comm]
    have hlt : r' < |xStar w| * ‖w‖⁻¹ := by
      rw [← Real.norm_eq_abs]; exact (lt_mul_inv_iff₀ hw_pos).mpr hw
    exact (le_max_left r 0).trans (hxx ▸ hlt.le)

private lemma norm_add_sub_eq_one_of_le_one {x y : X} (hx : ‖x‖ = 1)
    (hadd : ‖x + y‖ ≤ 1) (hsub : ‖x - y‖ ≤ 1) :
    ‖x + y‖ = 1 ∧ ‖x - y‖ = 1 := by
  have h2 : (2 : ℝ) ≤ ‖x + y‖ + ‖x - y‖ := by
    calc (2 : ℝ) = ‖(2 : ℝ) • x‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num), hx, mul_one]
      _ = ‖(x + y) + (x - y)‖ := by
          congr 1; rw [two_smul]; abel
      _ ≤ ‖x + y‖ + ‖x - y‖ := norm_add_le _ _
  exact ⟨by linarith, by linarith⟩

/-- Every $\mathrm{ASQ}_\kappa$ normed space has $\mathrm{SSD2P}_\kappa$ (Figure 1, bottom-left
horizontal arrow). -/
theorem IsTransfiniteASQ.hasTransfiniteSSD2P {κ : Cardinal.{u}} (h : IsTransfiniteASQ X κ) :
    HasTransfiniteSSD2P X κ := by
  classical
  intro A hA hAcard ε hε
  by_cases hε1 : 1 ≤ ε
  · refine ⟨{0}, 0, by simp, fun f _ ↦ ⟨0, mem_singleton 0, by simp; linarith⟩,
      by simp, fun x hx ↦ by simp [mem_singleton_iff.mp hx], by simp; linarith⟩
  push Not at hε1
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have h1δ : 1 - δ < 1 := by linarith
  choose x0 hx0_sph hx0_eval using fun f : A ↦
    exists_sphere_eval_ge (by simpa using hA f.2) h1δ
  let S : Set X := Set.range x0
  have hSsph : S ⊆ Metric.sphere 0 1 := by rintro _ ⟨f, rfl⟩; exact hx0_sph f
  have hScard : #S < κ := (Cardinal.mk_range_le).trans_lt hAcard
  obtain ⟨y0, hy0_sph, hy0_asq⟩ := h S hSsph hScard δ hδ
  let c : ℝ := (1 + δ)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (by linarith)
  have hc_le : c ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  let B : Set X := (fun z ↦ c • z) '' S
  let y : X := c • y0
  have hy0_norm : ‖y0‖ = 1 := by simpa using hy0_sph
  refine ⟨B, y, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hzS, rfl⟩
    have hz1 : ‖z‖ = 1 := by simpa using hSsph hzS
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hc_pos.le, hz1, mul_one]
    exact hc_le
  · intro f hf
    refine ⟨c • x0 ⟨f, hf⟩, ⟨x0 ⟨f, hf⟩, ⟨⟨f, hf⟩, rfl⟩, rfl⟩, ?_⟩
    rw [map_smul, smul_eq_mul]
    have hprod : 1 - ε ≤ c * (1 - δ) := by
      dsimp [c, δ]
      rw [inv_mul_eq_div, le_div_iff₀ (by linarith)]
      nlinarith
    exact hprod.trans (mul_le_mul_of_nonneg_left (hx0_eval ⟨f, hf⟩) hc_pos.le)
  · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hc_pos.le, hy0_norm, mul_one]
    exact hc_le
  · rintro _ ⟨z, hzS, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff, ← smul_add, norm_smul, Real.norm_of_nonneg hc_pos.le,
        inv_mul_le_iff₀ (by linarith), mul_one]
      exact (hy0_asq z hzS).1
    · rw [mem_closedBall_zero_iff, ← smul_sub, norm_smul, Real.norm_of_nonneg hc_pos.le,
        inv_mul_le_iff₀ (by linarith), mul_one]
      exact (hy0_asq z hzS).2
  · rw [norm_smul, Real.norm_of_nonneg hc_pos.le, hy0_norm, mul_one]
    dsimp [c, δ]
    rw [inv_eq_one_div, le_div_iff₀ (by linarith)]
    nlinarith

/-- Every $\mathrm{SQ}_\kappa$ normed space with uncountable `κ` (`ℵ₀ < κ`) has
$\mathrm{1\text{-}ASSD2P}_\kappa$ (Figure 1, top-left horizontal arrow). -/
theorem IsTransfiniteSQ.hasTransfiniteASSD2P {κ : Cardinal.{u}} (hκ : ℵ₀ < κ)
    (h : IsTransfiniteSQ X κ) : HasTransfiniteASSD2P X κ := by
  classical
  intro A hA hAcard
  let rSeq : ℕ → ℝ := fun n ↦ 1 - ((n + 2 : ℝ))⁻¹
  have hrSeq_lt : ∀ n : ℕ, rSeq n < 1 := fun n ↦ by
    dsimp [rSeq]; have : (0 : ℝ) < ((n + 2 : ℝ))⁻¹ := by positivity
    linarith
  choose x0 hx0_sph hx0_eval using fun p : ℕ × A ↦
    exists_sphere_eval_ge (by simpa using hA p.2.2) (hrSeq_lt p.1)
  let B : Set X := Set.range x0
  have hBsph : B ⊆ Metric.sphere 0 1 := by rintro _ ⟨p, rfl⟩; exact hx0_sph p
  have hBcard : #B < κ := by
    calc #B ≤ #(ℕ × A) := Cardinal.mk_range_le
      _ = Cardinal.lift.{u, 0} #ℕ * Cardinal.lift.{0, u} #A := Cardinal.mk_prod ℕ A
      _ = ℵ₀ * #A := by simp
      _ < κ := Cardinal.mul_lt_of_lt hκ.le hκ hAcard
  obtain ⟨y, hySph, hySq⟩ := h B hBsph hBcard
  refine ⟨B, y, hBsph, ?_, hySph, fun x hxB ↦ ?_⟩
  · intro r hr f hf
    obtain ⟨n, hn⟩ := exists_nat_gt (1 - r)⁻¹
    have h1r : 0 < 1 - r := sub_pos.mpr hr.2
    have hn_pos : (0 : ℝ) < n + 2 := by positivity
    have hle : r ≤ rSeq n := by
      dsimp [rSeq]
      have hinv : ((n + 2 : ℝ))⁻¹ < 1 - r := by
        rw [inv_lt_comm₀ hn_pos h1r]
        linarith
      linarith
    exact ⟨x0 (n, ⟨f, hf⟩), ⟨(n, ⟨f, hf⟩), rfl⟩, hle.trans (hx0_eval (n, ⟨f, hf⟩))⟩
  · obtain ⟨h1, h2⟩ := norm_add_sub_eq_one_of_le_one (by simpa using hBsph hxB)
      (hySq x hxB).1 (hySq x hxB).2
    exact ⟨by simpa using h1, by simpa using h2⟩

/-- Every $\mathrm{1\text{-}ASSD2P}_\kappa$ normed space has
$\mathrm{1\text{-}ASD2P}_\kappa$ (Figure 1, top-right horizontal arrow). -/
theorem HasTransfiniteASSD2P.hasTransfiniteASD2P {κ : Cardinal.{u}}
    (h : HasTransfiniteASSD2P X κ) : HasTransfiniteASD2P X κ := by
  intro A hA hAcard
  obtain ⟨B, y, hBsph, hBnorms, hySph, hBySph⟩ := h A hA hAcard
  have hy_norm : ‖y‖ = 1 := by simpa using hySph
  obtain ⟨xStar, hxStar_norm, hxStar_y⟩ :=
    exists_dual_vector ℝ y (by rw [hy_norm]; exact one_ne_zero)
  simp only [hy_norm, RCLike.ofReal_real_eq_id, id_eq] at hxStar_y
  let B' : Set X := (fun x ↦ x + y) '' B
  refine ⟨B', xStar, ?_, ?_, by simpa using hxStar_norm, ?_⟩
  · rintro _ ⟨x, hxB, rfl⟩; exact (hBySph x hxB).1
  · intro r hr f hf
    have hf_norm : ‖f‖ = 1 := by simpa using hA hf
    have hfy : f y = 0 := by
      refine le_antisymm ?_ ?_
      · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
        let r' : ℝ := max (1 - δ) (1 / 2)
        obtain ⟨x, hxB, hfx⟩ :=
          hBnorms r' ⟨by positivity, max_lt (by linarith) (by norm_num)⟩ f hf
        have hadd1 : f x + f y ≤ 1 := by
          have hb : ‖x + y‖ ≤ 1 := by rw [show ‖x + y‖ = 1 by simpa using (hBySph x hxB).1]
          calc f x + f y = f (x + y) := (map_add f x y).symm
            _ ≤ ‖f (x + y)‖ := Real.le_norm_self _
            _ ≤ ‖f‖ * ‖x + y‖ := f.le_opNorm _
            _ ≤ 1 * 1 := by rw [hf_norm]; exact mul_le_mul_of_nonneg_left hb zero_le_one
            _ = 1 := mul_one 1
        have h1δ : 1 - δ ≤ f x := (le_max_left _ _).trans hfx
        linarith
      · refine le_of_forall_sub_le fun δ hδ ↦ ?_
        let r' : ℝ := max (1 - δ) (1 / 2)
        obtain ⟨x, hxB, hfx⟩ :=
          hBnorms r' ⟨by positivity, max_lt (by linarith) (by norm_num)⟩ f hf
        have hsub1 : f x - f y ≤ 1 := by
          have hb : ‖x - y‖ ≤ 1 := by rw [show ‖x - y‖ = 1 by simpa using (hBySph x hxB).2]
          calc f x - f y = f (x - y) := (map_sub f x y).symm
            _ ≤ ‖f (x - y)‖ := Real.le_norm_self _
            _ ≤ ‖f‖ * ‖x - y‖ := f.le_opNorm _
            _ ≤ 1 * 1 := by rw [hf_norm]; exact mul_le_mul_of_nonneg_left hb zero_le_one
            _ = 1 := mul_one 1
        have h1δ : 1 - δ ≤ f x := (le_max_left _ _).trans hfx
        linarith
    obtain ⟨x, hxB, hfx⟩ := hBnorms r hr f hf
    exact ⟨x + y, ⟨x, hxB, rfl⟩, by rw [map_add, hfy, add_zero]; exact hfx⟩
  · rintro _ ⟨x, hxB, rfl⟩
    have hadd1 : xStar x + xStar y ≤ 1 := by
      have hb : ‖x + y‖ ≤ 1 := by rw [show ‖x + y‖ = 1 by simpa using (hBySph x hxB).1]
      calc xStar x + xStar y = xStar (x + y) := (map_add xStar x y).symm
        _ ≤ ‖xStar (x + y)‖ := Real.le_norm_self _
        _ ≤ ‖xStar‖ * ‖x + y‖ := xStar.le_opNorm _
        _ ≤ 1 * 1 := by rw [hxStar_norm]; exact mul_le_mul_of_nonneg_left hb zero_le_one
        _ = 1 := mul_one 1
    have hsub1 : -1 ≤ xStar x - xStar y := by
      have hb : ‖x - y‖ ≤ 1 := by rw [show ‖x - y‖ = 1 by simpa using (hBySph x hxB).2]
      have hneg : -(xStar (x - y)) ≤ 1 := calc
        -(xStar (x - y)) ≤ |xStar (x - y)| := neg_le_abs _
        _ = ‖xStar (x - y)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖xStar‖ * ‖x - y‖ := xStar.le_opNorm _
        _ ≤ 1 * 1 := by rw [hxStar_norm]; exact mul_le_mul_of_nonneg_left hb zero_le_one
        _ = 1 := mul_one 1
      rw [map_sub] at hneg
      linarith
    change xStar (x + y) = 1
    rw [map_add, hxStar_y]
    rw [hxStar_y] at hadd1 hsub1
    linarith

/-- Every $\mathrm{SSD2P}_\kappa$ normed space has $\mathrm{SD2P}_\kappa$ (Figure 1,
bottom-right horizontal arrow). -/
theorem HasTransfiniteSSD2P.hasTransfiniteSD2P {κ : Cardinal.{u}}
    (h : HasTransfiniteSSD2P X κ) : HasTransfiniteSD2P X κ := by
  intro A hA hAcard ε hε
  obtain ⟨B, y, hBball, hBnorms, _, hByBall, hyNorm⟩ := h A hA hAcard (ε / 2) (half_pos hε)
  obtain ⟨xStar, hxStar_norm, hxStar_y⟩ := exists_dual_vector'' ℝ y
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hxStar_y
  let B' : Set X := (fun x ↦ x + y) '' B
  refine ⟨B', xStar, ?_, ?_, by simpa using hxStar_norm, ?_⟩
  · rintro _ ⟨x, hxB, rfl⟩; exact (hByBall x hxB).1
  · intro f hf
    have hf_norm : ‖f‖ = 1 := by simpa using hA hf
    obtain ⟨x, hxB, hfx⟩ := hBnorms f hf
    have hsub1 : f x - f y ≤ 1 := by
      have hb : ‖x - y‖ ≤ 1 := by simpa using (hByBall x hxB).2
      calc f x - f y = f (x - y) := (map_sub f x y).symm
        _ ≤ ‖f (x - y)‖ := Real.le_norm_self _
        _ ≤ ‖f‖ * ‖x - y‖ := f.le_opNorm _
        _ ≤ 1 * 1 := by rw [hf_norm]; exact mul_le_mul_of_nonneg_left hb zero_le_one
        _ = 1 := mul_one 1
    exact ⟨x + y, ⟨x, hxB, rfl⟩, by rw [map_add]; linarith⟩
  · rintro _ ⟨x, hxB, rfl⟩
    have hsub1 : -1 ≤ xStar x - xStar y := by
      have hb : ‖x - y‖ ≤ 1 := by simpa using (hByBall x hxB).2
      have hneg : -(xStar (x - y)) ≤ 1 := calc
        -(xStar (x - y)) ≤ |xStar (x - y)| := neg_le_abs _
        _ = ‖xStar (x - y)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖xStar‖ * ‖x - y‖ := xStar.le_opNorm _
        _ ≤ 1 * 1 := mul_le_mul hxStar_norm hb (norm_nonneg _) zero_le_one
        _ = 1 := mul_one 1
      rw [map_sub] at hneg
      linarith
    change 1 - ε ≤ xStar (x + y)
    rw [map_add, hxStar_y]
    rw [hxStar_y] at hsub1
    linarith

/-- $\mathrm{SSD2P}_{\aleph_0}$ coincides with the classical $\mathrm{SSD2P}$. -/
theorem hasTransfiniteSSD2P_aleph0_iff_hasSSD2P :
    HasTransfiniteSSD2P X ℵ₀ ↔ HasSSD2P X := by
  classical
  refine ⟨fun h n xStar ε hε hxStar ↦ ?_, fun h A hA hAcard ε hε ↦ ?_⟩
  · obtain ⟨B, y, hBball, hBnorms, hyBall, hByBall, hyNorm⟩ :=
      h (Set.range xStar) (by rintro _ ⟨i, rfl⟩; exact hxStar i)
        (Cardinal.lt_aleph0_iff_set_finite.mpr (Set.finite_range xStar)) ε hε
    choose x hxB hxEval using fun i : Fin n ↦ hBnorms (xStar i) ⟨i, rfl⟩
    exact ⟨x, y, fun i ↦ hBball (hxB i), hyBall, hyNorm, fun i ↦ hByBall (x i) (hxB i), hxEval⟩
  · have hAfin : A.Finite := Cardinal.lt_aleph0_iff_set_finite.mp hAcard
    let e : Fin (Fintype.card hAfin.toFinset) ≃ hAfin.toFinset := (Fintype.equivFin _).symm
    obtain ⟨x, y, hxBall, hyBall, hyNorm, hxyBall, hxEval⟩ :=
      h (Fintype.card hAfin.toFinset) (fun i ↦ (e i).1) ε hε
        (fun i ↦ hA (hAfin.mem_toFinset.mp (e i).2))
    refine ⟨Set.range x, y, by rintro _ ⟨i, rfl⟩; exact hxBall i, ?_, hyBall,
      by rintro _ ⟨i, rfl⟩; exact hxyBall i, hyNorm⟩
    intro f hf
    let idx : Fin (Fintype.card hAfin.toFinset) := e.symm ⟨f, hAfin.mem_toFinset.mpr hf⟩
    have hidx : (e idx).1 = f := congrArg Subtype.val (e.apply_symm_apply _)
    exact ⟨x idx, ⟨idx, rfl⟩, hidx ▸ hxEval idx⟩

end Implications

end Papers.arxiv_2302_14414
