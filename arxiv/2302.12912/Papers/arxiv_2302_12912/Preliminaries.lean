module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. B. Assunção, O. P. Ferreira, L. F.
   Prudente, "A generalized conditional gradient method for multiobjective composite
   optimization problems", arXiv:2302.12912 (v1), https://arxiv.org/abs/2302.12912. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.Multiobjective.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Semicontinuity.Basic
public import TauCeti.Analysis.Convex.EffectiveDomain

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Data.EReal.Operations

/-!
# Preliminaries for Multiobjective Composite Conditional Gradient Optimization

This module formalizes Section 2 of P. B. Assunção, O. P. Ferreira, and L. F. Prudente,
*A generalized conditional gradient method for multiobjective composite optimization problems*
(`arXiv:2302.12912v1`):

- Orthant orderings (`orthantLe`, `orthantLt`, `erealOrthantLe`, `erealOrthantLt`) and the vector
  of ones `onesVec` on `Fin m → ℝ` and `Fin m → EReal`.
- Effective domains (`effDom`, `vecEffDom`), Definition 1 sequential upper and lower
  semicontinuity equivalences (`upperSemicontinuousAt_iff_seq`, `lowerSemicontinuousAt_iff_seq`),
  and proper convex lower semicontinuous functions (`IsProperConvexLsc`).
- Extended-real directional derivatives (`erealDirDeriv`), monotonicity of difference quotients for
  convex functions, directional-derivative sum rules with gradients, and the characterization of
  weak Pareto optimality via Pareto criticality in the convex case.
- The Polyak quadratic recurrence lemma (`polyak_quadratic_recurrence`) with a counterexample to
  the unguarded lower index bound in the source statement (`polyak_rate_counterexample`), and
  Beck's diminishing-step recurrence lemma (`beck_diminishing_rate`) together with a strengthened
  variant without global nonnegativity (`beck_diminishing_rate_general_part_ii`).

## Main declarations

- `Papers.arxiv_2302_12912.onesVec`, `Papers.arxiv_2302_12912.orthantLe`,
  `Papers.arxiv_2302_12912.orthantLt`, `Papers.arxiv_2302_12912.erealOrthantLe`,
  `Papers.arxiv_2302_12912.erealOrthantLt`.
- `Papers.arxiv_2302_12912.effDom`, `Papers.arxiv_2302_12912.vecEffDom`,
  `Papers.arxiv_2302_12912.upperSemicontinuousAt_iff_seq`,
  `Papers.arxiv_2302_12912.lowerSemicontinuousAt_iff_seq`,
  `Papers.arxiv_2302_12912.IsProperConvexLsc`, `Papers.arxiv_2302_12912.erealDirDeriv`.
- `Papers.arxiv_2302_12912.secant_mono_of_convex`,
  `Papers.arxiv_2302_12912.erealDirDeriv_le_sub_of_convex`,
  `Papers.arxiv_2302_12912.erealDirDeriv_add_hasGradientAt`.
- `Papers.arxiv_2302_12912.IsParetoOptimal`, `Papers.arxiv_2302_12912.IsWeaklyParetoOptimal`,
  `Papers.arxiv_2302_12912.IsParetoCritical`,
  `Papers.arxiv_2302_12912.isWeaklyParetoOptimal_of_isParetoCritical`.
- `Papers.arxiv_2302_12912.polyak_quadratic_recurrence`,
  `Papers.arxiv_2302_12912.polyak_rate_counterexample`,
  `Papers.arxiv_2302_12912.beck_diminishing_rate`,
  `Papers.arxiv_2302_12912.beck_diminishing_rate_part_i`,
  `Papers.arxiv_2302_12912.beck_diminishing_rate_general_part_ii`.

## Source correspondence

Read against `CondGradMethMutiOptSumTwo13Fev2023.tex` (`Section 2`):

- `\label{sec:Preliminares}` & `Definition 1` (lines 164–168): orthant relations, effective
  domains, `upperSemicontinuousAt_iff_seq`, `lowerSemicontinuousAt_iff_seq`,
  `lowerSemicontinuousAt_iff_neg_upperSemicontinuousAt`, directional derivatives.
- `\label{mono.der.direc.}`: `secant_mono_of_convex`, `secant_le_sub_of_convex`,
  `tendsto_secant_erealDirDeriv`, `erealDirDeriv_eq_iInf_of_convex`,
  `erealDirDeriv_le_sub_of_convex`.
- `\label{eq:CondCPoint22}`, `\label{l:convex}`: `IsParetoOptimal`, `IsWeaklyParetoOptimal`,
  `IsParetoCritical`, `isWeaklyParetoOptimal_of_isParetoCritical`.
- `\label{taxa2}`: `polyak_quadratic_recurrence`, `polyak_rate_counterexample`.
- `\label{2taxe convv}`: `beck_diminishing_rate`, `beck_diminishing_rate_part_i`,
  `beck_diminishing_rate_general_part_ii`.

## Formalization Notes

- In `\label{taxa2}`, the recurrence `\Gamma a_k^2 \le a_k - a_{k+1}` is stated for
  `k = 1, \ldots, \ell` rather than `k = 0, \ldots, \ell - 1` (and `\ell \ge 1` is tacit).
  `polyak_rate_counterexample` refutes the `k \in \{1, \ldots, \ell\}` formulation, and
  `polyak_quadratic_recurrence` proves the repaired `k < \ell`, `\ell \ge 1` statement.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2302_12912

/-! ### Orthant orderings and all-ones vector -/

section Orthant

/-- The vector of all ones `e = (1, ..., 1)ᵀ ∈ ℝ^m`. -/
def onesVec (m : ℕ) : Fin m → ℝ := fun _ ↦ 1

/-- Definitional formula for `onesVec`. -/
theorem onesVec_def (m : ℕ) : onesVec m = fun _ ↦ (1 : ℝ) := rfl

/-- Evaluation of `onesVec` at any coordinate. -/
@[simp, grind =]
theorem onesVec_apply (m : ℕ) (j : Fin m) : onesVec m j = 1 := rfl

/-- Non-strict orthant ordering `u ⪯ v` on `ℝ^m`. -/
def orthantLe {m : ℕ} (u v : Fin m → ℝ) : Prop := ∀ j, u j ≤ v j

/-- Definitional formula for `orthantLe`. -/
theorem orthantLe_def {m : ℕ} (u v : Fin m → ℝ) : orthantLe u v = (∀ j, u j ≤ v j) := rfl

/-- Logical characterization of `orthantLe`. -/
@[simp, grind =]
theorem orthantLe_iff {m : ℕ} {u v : Fin m → ℝ} : orthantLe u v ↔ ∀ j, u j ≤ v j := Iff.rfl

/-- Equivalence between `orthantLe` and the product preorder on `Fin m → ℝ`. -/
theorem orthantLe_iff_le {m : ℕ} {u v : Fin m → ℝ} : orthantLe u v ↔ u ≤ v := Iff.rfl

/-- Strict orthant ordering `u ≺ v` on `ℝ^m`. -/
def orthantLt {m : ℕ} (u v : Fin m → ℝ) : Prop := ∀ j, u j < v j

/-- Definitional formula for `orthantLt`. -/
theorem orthantLt_def {m : ℕ} (u v : Fin m → ℝ) : orthantLt u v = (∀ j, u j < v j) := rfl

/-- Logical characterization of `orthantLt`. -/
@[simp, grind =]
theorem orthantLt_iff {m : ℕ} {u v : Fin m → ℝ} : orthantLt u v ↔ ∀ j, u j < v j := Iff.rfl

/-- Equivalence between `orthantLt` and `Multiobjective.StronglyDominates`. -/
theorem orthantLt_iff_stronglyDominates {m : ℕ} {u v : Fin m → ℝ} :
    orthantLt u v ↔ Multiobjective.StronglyDominates u v := Iff.rfl

/-- Non-strict orthant ordering `u ⪯ v` on `(ℝ ∪ {+∞})^m`. -/
def erealOrthantLe {m : ℕ} (u v : Fin m → EReal) : Prop := ∀ j, u j ≤ v j

/-- Definitional formula for `erealOrthantLe`. -/
theorem erealOrthantLe_def {m : ℕ} (u v : Fin m → EReal) :
    erealOrthantLe u v = (∀ j, u j ≤ v j) := rfl

/-- Logical characterization of `erealOrthantLe`. -/
@[simp, grind =]
theorem erealOrthantLe_iff {m : ℕ} {u v : Fin m → EReal} :
    erealOrthantLe u v ↔ ∀ j, u j ≤ v j := Iff.rfl

/-- Strict orthant ordering `u ≺ v` on `(ℝ ∪ {+∞})^m`. -/
def erealOrthantLt {m : ℕ} (u v : Fin m → EReal) : Prop := ∀ j, u j < v j

/-- Definitional formula for `erealOrthantLt`. -/
theorem erealOrthantLt_def {m : ℕ} (u v : Fin m → EReal) :
    erealOrthantLt u v = (∀ j, u j < v j) := rfl

/-- Logical characterization of `erealOrthantLt`. -/
@[simp, grind =]
theorem erealOrthantLt_iff {m : ℕ} {u v : Fin m → EReal} :
    erealOrthantLt u v ↔ ∀ j, u j < v j := Iff.rfl

end Orthant

/-! ### Effective domains and proper convex lower semicontinuous functions -/

section EffectiveDomain

/-- Effective domain `{x | ψ x ≠ ⊤}` of an extended-real function `ψ : E → EReal`. -/
def effDom {E : Type*} (ψ : E → EReal) : Set E := {x | ψ x ≠ ⊤}

/-- Definitional formula for `effDom`. -/
theorem effDom_def {E : Type*} (ψ : E → EReal) : effDom ψ = {x | ψ x ≠ ⊤} := rfl

/-- Membership characterization for `effDom`. -/
@[simp, grind =]
theorem mem_effDom_iff {E : Type*} {ψ : E → EReal} {x : E} : x ∈ effDom ψ ↔ ψ x ≠ ⊤ := Iff.rfl

/-- Membership in `effDom` as `< ⊤`. -/
theorem mem_effDom_iff_lt_top {E : Type*} {ψ : E → EReal} {x : E} : x ∈ effDom ψ ↔ ψ x < ⊤ :=
  lt_top_iff_ne_top.symm

/-- Effective domain `{x | ∀ j, Ψ x j ≠ ⊤}` of a vector-valued extended-real map. -/
def vecEffDom {E : Type*} {m : ℕ} (Ψ : E → Fin m → EReal) : Set E := {x | ∀ j, Ψ x j ≠ ⊤}

/-- Definitional formula for `vecEffDom`. -/
theorem vecEffDom_def {E : Type*} {m : ℕ} (Ψ : E → Fin m → EReal) :
    vecEffDom Ψ = {x | ∀ j, Ψ x j ≠ ⊤} := rfl

/-- Membership characterization for `vecEffDom`. -/
@[simp, grind =]
theorem mem_vecEffDom_iff {E : Type*} {m : ℕ} {Ψ : E → Fin m → EReal} {x : E} :
    x ∈ vecEffDom Ψ ↔ ∀ j, Ψ x j ≠ ⊤ := Iff.rfl

/-- `vecEffDom Ψ` is the intersection of the coordinate effective domains. -/
theorem mem_vecEffDom_iff_forall_mem_effDom {E : Type*} {m : ℕ} {Ψ : E → Fin m → EReal}
    {x : E} : x ∈ vecEffDom Ψ ↔ ∀ j, x ∈ effDom (fun y ↦ Ψ y j) := Iff.rfl

/-- An extended-real function `ψ : E → EReal` is proper, convex, and lower semicontinuous. -/
def IsProperConvexLsc {E : Type*} [AddCommMonoid E] [SMul ℝ E] [TopologicalSpace E]
    (ψ : E → EReal) : Prop :=
  TauCeti.IsProper ψ ∧ Convex ℝ {p : E × ℝ | ψ p.1 ≤ p.2} ∧ LowerSemicontinuous ψ

/-- Definitional formula for `IsProperConvexLsc`. -/
theorem isProperConvexLsc_def {E : Type*} [AddCommMonoid E] [SMul ℝ E] [TopologicalSpace E]
    (ψ : E → EReal) :
    IsProperConvexLsc ψ =
      (TauCeti.IsProper ψ ∧ Convex ℝ {p : E × ℝ | ψ p.1 ≤ p.2} ∧ LowerSemicontinuous ψ) := rfl

/-- Logical characterization of `IsProperConvexLsc`. -/
@[simp, grind =]
theorem isProperConvexLsc_iff {E : Type*} [AddCommMonoid E] [SMul ℝ E] [TopologicalSpace E]
    {ψ : E → EReal} :
    IsProperConvexLsc ψ ↔
      TauCeti.IsProper ψ ∧ Convex ℝ {p : E × ℝ | ψ p.1 ≤ p.2} ∧ LowerSemicontinuous ψ := Iff.rfl

namespace IsProperConvexLsc

variable {E : Type*} [AddCommMonoid E] [SMul ℝ E] [TopologicalSpace E] {ψ : E → EReal}

/-- Properness projection from `IsProperConvexLsc`. -/
theorem isProper (h : IsProperConvexLsc ψ) : TauCeti.IsProper ψ := h.1

/-- A proper convex lower semicontinuous function never takes the value `⊥`. -/
theorem ne_bot (h : IsProperConvexLsc ψ) (x : E) : ψ x ≠ ⊥ := h.1.ne_bot x

/-- Convexity of the real epigraph from `IsProperConvexLsc`. -/
theorem convex_epigraph (h : IsProperConvexLsc ψ) : Convex ℝ {p : E × ℝ | ψ p.1 ≤ p.2} := h.2.1

/-- Lower semicontinuity from `IsProperConvexLsc`. -/
theorem lowerSemicontinuous (h : IsProperConvexLsc ψ) : LowerSemicontinuous ψ := h.2.2

/-- The effective domain of a proper convex l.s.c. function is convex. -/
theorem convex_effDom (h : IsProperConvexLsc ψ) : Convex ℝ (effDom ψ) :=
  TauCeti.convex_setOf_ne_top h.convex_epigraph

/-- The real representative `x ↦ (ψ x).toReal` is convex on `effDom ψ`. -/
theorem convexOn_toReal (h : IsProperConvexLsc ψ) : ConvexOn ℝ (effDom ψ) (fun x ↦ (ψ x).toReal) :=
  TauCeti.convexOn_toReal h.convex_epigraph h.ne_bot

/-- Lower semicontinuity of `x ↦ (ψ x).toReal` on `effDom ψ`. -/
theorem lowerSemicontinuousOn_toReal (h : IsProperConvexLsc ψ) :
    LowerSemicontinuousOn (fun x ↦ (ψ x).toReal) (effDom ψ) := by
  intro x hx y hy
  have hlt : (y : EReal) < ψ x := by
    change (ψ x).toReal > y at hy
    rw [← EReal.coe_toReal hx (h.ne_bot x), EReal.coe_lt_coe_iff]
    exact hy
  have h1 : ∀ᶠ z in 𝓝[effDom ψ] x, (y : EReal) < ψ z :=
    (nhdsWithin_le_nhds : 𝓝[effDom ψ] x ≤ 𝓝 x)
      (h.lowerSemicontinuous.lowerSemicontinuousAt x (y : EReal) hlt)
  filter_upwards [h1, self_mem_nhdsWithin] with z hzx hz_dom
  change y < (ψ z).toReal
  rw [← EReal.coe_toReal hz_dom (h.ne_bot z), EReal.coe_lt_coe_iff] at hzx
  exact hzx

end IsProperConvexLsc

/-- **Definition 1 (sequential upper semicontinuity)**: on a first-countable space `E`, `ψ` is
upper semicontinuous at `x` if and only if `limsup (ψ ∘ s) atTop ≤ ψ x` for every sequence
`s : ℕ → E` converging to `x`. -/
theorem upperSemicontinuousAt_iff_seq {E : Type*} [TopologicalSpace E] [FirstCountableTopology E]
    {ψ : E → EReal} {x : E} :
    UpperSemicontinuousAt ψ x ↔
      ∀ s : ℕ → E, Tendsto s atTop (𝓝 x) → Filter.limsup (fun k ↦ ψ (s k)) atTop ≤ ψ x := by
  rw [upperSemicontinuousAt_iff_limsup_le]
  refine ⟨fun h s hs ↦ ?_, fun h ↦ ?_⟩
  · have hle : map s atTop ≤ 𝓝 x := hs
    exact (Filter.limsup_le_limsup_of_le (h := hle)).trans h
  · obtain ⟨s, hs_lim, hs_x⟩ := exists_seq_tendsto_limsup (f := 𝓝 x) (u := ψ)
    rw [← hs_lim.limsup_eq]
    exact h s hs_x

/-- **Definition 1 (`-ψ` duality)**: `ψ : E → EReal` is lower semicontinuous at `x` if and only if
`-ψ` is upper semicontinuous at `x`. -/
theorem lowerSemicontinuousAt_iff_neg_upperSemicontinuousAt {E : Type*} [TopologicalSpace E]
    {ψ : E → EReal} {x : E} :
    LowerSemicontinuousAt ψ x ↔ UpperSemicontinuousAt (fun z ↦ -ψ z) x := by
  refine ⟨fun h y hy ↦ ?_, fun h y hy ↦ ?_⟩
  · have hlt : -y < ψ x := by simpa only [neg_neg] using EReal.neg_lt_neg_iff.2 hy
    filter_upwards [h (-y) hlt] with z hz
    simpa only [neg_neg] using EReal.neg_lt_neg_iff.2 hz
  · have hlt : -ψ x < -y := EReal.neg_lt_neg_iff.2 hy
    filter_upwards [h (-y) hlt] with z hz
    exact EReal.neg_lt_neg_iff.1 hz

/-- **Definition 1 (sequential lower semicontinuity)**: on a first-countable space `E`, `ψ` is
lower semicontinuous at `x` if and only if `ψ x ≤ liminf (ψ ∘ s) atTop` for every sequence
`s : ℕ → E` converging to `x`. -/
theorem lowerSemicontinuousAt_iff_seq {E : Type*} [TopologicalSpace E] [FirstCountableTopology E]
    {ψ : E → EReal} {x : E} :
    LowerSemicontinuousAt ψ x ↔
      ∀ s : ℕ → E, Tendsto s atTop (𝓝 x) → ψ x ≤ Filter.liminf (fun k ↦ ψ (s k)) atTop := by
  rw [lowerSemicontinuousAt_iff_le_liminf]
  refine ⟨fun h s hs ↦ ?_, fun h ↦ ?_⟩
  · have hle : map s atTop ≤ 𝓝 x := hs
    exact h.trans (Filter.liminf_le_liminf_of_le (h := hle))
  · obtain ⟨s, hs_lim, hs_x⟩ := exists_seq_tendsto_liminf (f := 𝓝 x) (u := ψ)
    rw [← hs_lim.liminf_eq]
    exact h s hs_x

end EffectiveDomain

/-! ### Extended-real directional derivatives and Lemma 1 (`mono.der.direc.`) -/

section DirectionalDerivative

/-- Extended-real right-hand directional derivative `ψ'(x; d)` defined as the `liminf` of
secant slopes `α⁻¹ * (ψ (x + α • d) - ψ x)` as `α → 0⁺`. -/
def erealDirDeriv {E : Type*} [AddCommMonoid E] [SMul ℝ E] (ψ : E → EReal) (x d : E) : EReal :=
  Filter.liminf (fun α : ℝ ↦ ((α⁻¹ : ℝ) : EReal) * (ψ (x + α • d) - ψ x)) (𝓝[>] 0)

/-- Definitional formula for `erealDirDeriv`. -/
theorem erealDirDeriv_def {E : Type*} [AddCommMonoid E] [SMul ℝ E] (ψ : E → EReal) (x d : E) :
    erealDirDeriv ψ x d =
      Filter.liminf (fun α : ℝ ↦ ((α⁻¹ : ℝ) : EReal) * (ψ (x + α • d) - ψ x)) (𝓝[>] 0) :=
  rfl

/-- If the extended-real difference quotients tend to `L` as `α → 0⁺`, then `erealDirDeriv`
equals `L`. -/
theorem erealDirDeriv_eq_of_tendsto {E : Type*} [AddCommMonoid E] [SMul ℝ E] {ψ : E → EReal}
    {x d : E} {L : EReal}
    (h : Tendsto (fun α : ℝ ↦ ((α⁻¹ : ℝ) : EReal) * (ψ (x + α • d) - ψ x)) (𝓝[>] 0) (𝓝 L)) :
    erealDirDeriv ψ x d = L :=
  Filter.Tendsto.liminf_eq h

/-- **Monotonicity of convex secant slopes** (`mono.der.direc.`): for convex `ψ` avoiding `⊥`
with `ψ x ≠ ⊤`, the function `α ↦ α⁻¹ * (ψ (x + α • d) - ψ x)` is nondecreasing on `(0, +∞)`. -/
theorem secant_mono_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E] {ψ : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | ψ p.1 ≤ p.2}) (hbot : ∀ z, ψ z ≠ ⊥)
    {x d : E} (hx : ψ x ≠ ⊤) {μ ν : ℝ} (hμ : 0 < μ) (hμν : μ ≤ ν) :
    ((μ⁻¹ : ℝ) : EReal) * (ψ (x + μ • d) - ψ x) ≤ ((ν⁻¹ : ℝ) : EReal) * (ψ (x + ν • d) - ψ x) := by
  by_cases hν_top : ψ (x + ν • d) = ⊤
  · have hν_pos : (0 : EReal) < ((ν⁻¹ : ℝ) : EReal) := by exact_mod_cast inv_pos.2 (hμ.trans_le hμν)
    have hsub : ψ (x + ν • d) - ψ x = ⊤ := by
      rw [hν_top, ← EReal.coe_toReal hx (hbot x)]
      exact EReal.top_sub_coe _
    rw [hsub, EReal.mul_top_of_pos hν_pos]
    exact le_top
  · have hν : 0 < ν := hμ.trans_le hμν
    let a : ℝ := μ / ν
    let b : ℝ := 1 - μ / ν
    have ha : 0 ≤ a := div_nonneg hμ.le hν.le
    have hb : 0 ≤ b := sub_nonneg.2 ((div_le_one hν).2 hμν)
    have hab : a + b = 1 := add_sub_cancel _ _
    have hpt : a • (x + ν • d) + b • x = x + μ • d := by
      dsimp only [a, b]
      rw [smul_add, smul_smul, div_mul_cancel₀ _ hν.ne', add_comm ((μ / ν) • x), add_assoc,
        ← add_smul, add_sub_cancel, one_smul, add_comm]
    have hle := TauCeti.le_coe_of_convex_epigraph hconv hν_top hx ha hb hab
    rw [hpt] at hle
    have hx_coe : ψ x = ((ψ x).toReal : EReal) := (EReal.coe_toReal hx (hbot x)).symm
    have hsub_coe : ψ (x + μ • d) - ψ x ≤
        ((a * ((ψ (x + ν • d)).toReal - (ψ x).toReal) : ℝ) : EReal) := by
      calc
        ψ (x + μ • d) - ψ x ≤
            ((a * (ψ (x + ν • d)).toReal + b * (ψ x).toReal : ℝ) : EReal) -
              ((ψ x).toReal : EReal) := by
          rw [hx_coe]; exact EReal.sub_le_sub hle le_rfl
        _ = ((a * ((ψ (x + ν • d)).toReal - (ψ x).toReal) : ℝ) : EReal) := by
          rw [← EReal.coe_sub]; congr 1; dsimp only [b]; ring
    have hμ_inv_pos : (0 : ℝ) < μ⁻¹ := inv_pos.2 hμ
    have hmul : ((μ⁻¹ : ℝ) : EReal) * (ψ (x + μ • d) - ψ x) ≤
        ((μ⁻¹ : ℝ) : EReal) * ((a * ((ψ (x + ν • d)).toReal - (ψ x).toReal) : ℝ) : EReal) :=
      mul_le_mul_of_nonneg_left hsub_coe (by exact_mod_cast hμ_inv_pos.le)
    have hrhs : ((μ⁻¹ : ℝ) : EReal) *
          ((a * ((ψ (x + ν • d)).toReal - (ψ x).toReal) : ℝ) : EReal) =
        ((ν⁻¹ : ℝ) : EReal) * (ψ (x + ν • d) - ψ x) := by
      rw [← EReal.coe_mul, show μ⁻¹ * (a * ((ψ (x + ν • d)).toReal - (ψ x).toReal)) =
          ν⁻¹ * ((ψ (x + ν • d)).toReal - (ψ x).toReal) by
        dsimp only [a]; field_simp [hμ.ne', hν.ne']]
      rw [EReal.coe_mul, EReal.coe_sub, ← hx_coe, EReal.coe_toReal hν_top (hbot _)]
    exact hmul.trans_eq hrhs

/-- Particular secant bound on `(0, 1]`: `λ⁻¹ * (ψ (x + λ • d) - ψ x) ≤ ψ (x + d) - ψ x`. -/
theorem secant_le_sub_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E] {ψ : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | ψ p.1 ≤ p.2}) (hbot : ∀ z, ψ z ≠ ⊥)
    {x d : E} (hx : ψ x ≠ ⊤) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    ((lam⁻¹ : ℝ) : EReal) * (ψ (x + lam • d) - ψ x) ≤ ψ (x + d) - ψ x := by
  have h := secant_mono_of_convex hconv hbot hx hlam0 hlam1 (d := d)
  simpa using h

/-- For convex `ψ` avoiding `⊥` with `ψ x ≠ ⊤`, the secant quotient converges in `EReal` to its
infimum over `α > 0` as `α → 0⁺`. -/
theorem tendsto_secant_iInf_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E] {ψ : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | ψ p.1 ≤ p.2}) (hbot : ∀ z, ψ z ≠ ⊥)
    {x d : E} (hx : ψ x ≠ ⊤) :
    Tendsto (fun α : ℝ ↦ ((α⁻¹ : ℝ) : EReal) * (ψ (x + α • d) - ψ x)) (𝓝[>] 0)
      (𝓝 (⨅ α : Ioi (0 : ℝ), (((α : ℝ)⁻¹ : ℝ) : EReal) * (ψ (x + (α : ℝ) • d) - ψ x))) := by
  let q : ℝ → EReal := fun α ↦ ((α⁻¹ : ℝ) : EReal) * (ψ (x + α • d) - ψ x)
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    exact ha.trans_le (iInf_le (fun t : Ioi (0 : ℝ) ↦ q t) ⟨α, hα⟩)
  · obtain ⟨α₀, hα₀⟩ := iInf_lt_iff.1 hb
    filter_upwards [Ioo_mem_nhdsGT α₀.2] with α hα
    exact (secant_mono_of_convex hconv hbot hx hα.1 hα.2.le).trans_lt hα₀

/-- For convex `ψ` avoiding `⊥` with `ψ x ≠ ⊤`, `erealDirDeriv` equals the infimum of secants
over `α > 0`. -/
theorem erealDirDeriv_eq_iInf_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E] {ψ : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | ψ p.1 ≤ p.2}) (hbot : ∀ z, ψ z ≠ ⊥)
    {x d : E} (hx : ψ x ≠ ⊤) :
    erealDirDeriv ψ x d =
      ⨅ α : Ioi (0 : ℝ), (((α : ℝ)⁻¹ : ℝ) : EReal) * (ψ (x + (α : ℝ) • d) - ψ x) :=
  erealDirDeriv_eq_of_tendsto (tendsto_secant_iInf_of_convex hconv hbot hx)

/-- For convex `ψ` avoiding `⊥` with `ψ x ≠ ⊤`, the secant quotient converges to
`erealDirDeriv ψ x d` as `α → 0⁺`. -/
theorem tendsto_secant_erealDirDeriv {E : Type*} [AddCommGroup E] [Module ℝ E] {ψ : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | ψ p.1 ≤ p.2}) (hbot : ∀ z, ψ z ≠ ⊥)
    {x d : E} (hx : ψ x ≠ ⊤) :
    Tendsto (fun α : ℝ ↦ ((α⁻¹ : ℝ) : EReal) * (ψ (x + α • d) - ψ x)) (𝓝[>] 0)
      (𝓝 (erealDirDeriv ψ x d)) := by
  rw [erealDirDeriv_eq_iInf_of_convex hconv hbot hx]
  exact tendsto_secant_iInf_of_convex hconv hbot hx

/-- Consequently (`mono.der.direc.`), `ψ'(x; d) ≤ ψ (x + d) - ψ x`. -/
theorem erealDirDeriv_le_sub_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E] {ψ : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | ψ p.1 ≤ p.2}) (hbot : ∀ z, ψ z ≠ ⊥)
    {x d : E} (hx : ψ x ≠ ⊤) :
    erealDirDeriv ψ x d ≤ ψ (x + d) - ψ x := by
  rw [erealDirDeriv_eq_iInf_of_convex hconv hbot hx]
  let q : Ioi (0 : ℝ) → EReal :=
    fun α ↦ (((α : ℝ)⁻¹ : ℝ) : EReal) * (ψ (x + (α : ℝ) • d) - ψ x)
  simpa [q] using iInf_le q ⟨1, zero_lt_one⟩

private lemma tendsto_ereal_coe_add_right {α : Type*} {l : Filter α} {f : α → ℝ} {g : α → EReal}
    {r : ℝ} {L : EReal} (hf : Tendsto f l (𝓝 r)) (hg : Tendsto g l (𝓝 L)) :
    Tendsto (fun a ↦ (f a : EReal) + g a) l (𝓝 ((r : EReal) + L)) := by
  have hcomp : Tendsto (fun a ↦ ((f a : EReal), g a)) l (𝓝 ((r : EReal), L)) :=
    (continuous_coe_real_ereal.tendsto r |>.comp hf).prodMk_nhds hg
  have hcont : ContinuousAt (fun p : EReal × EReal ↦ p.1 + p.2) ((r : EReal), L) :=
    EReal.continuousAt_add (Or.inl (EReal.coe_ne_top r)) (Or.inl (EReal.coe_ne_bot r))
  exact hcont.tendsto.comp hcomp

private lemma tendsto_secant_hasGradientAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {h : E → ℝ} {g : E} {x : E}
    (hh : HasGradientAt h g x) (d : E) :
    Tendsto (fun α : ℝ ↦ (h (x + α • d) - h x) / α) (𝓝[>] (0 : ℝ)) (𝓝 (inner ℝ g d)) := by
  have hline : HasDerivAt (fun t : ℝ ↦ h (x + t • d)) (inner ℝ g d) 0 := by
    have hp : HasDerivAt (fun t : ℝ ↦ x + t • d) d 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add x
    have hf : HasFDerivAt h (InnerProductSpace.toDual ℝ E g) (x + (0 : ℝ) • d) := by
      simpa only [zero_smul, add_zero] using hh.hasFDerivAt
    have hcomp := hf.comp_hasDerivAt 0 hp
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hcomp
  have hslope := (hasDerivAt_iff_tendsto_slope_zero.1 hline).mono_left
    (nhdsWithin_mono 0 (show Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) from fun _ ht ↦ ne_of_gt ht))
  refine hslope.congr fun t ↦ ?_
  simp [smul_eq_mul, div_eq_inv_mul]

/-- Directional derivative sum rule for `h + ψ` when `h` has gradient `g` at `x` and `ψ` is
convex, avoiding `⊥`, with `ψ x ≠ ⊤`. -/
theorem tendsto_secant_add_hasGradientAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {h : E → ℝ} {g : E} {ψ : E → EReal}
    {x : E} (hh : HasGradientAt h g x) (hconv : Convex ℝ {p : E × ℝ | ψ p.1 ≤ p.2})
    (hbot : ∀ z, ψ z ≠ ⊥) (hx : ψ x ≠ ⊤) (d : E) :
    Tendsto (fun α : ℝ ↦ ((α⁻¹ : ℝ) : EReal) *
        (((h (x + α • d) : EReal) + ψ (x + α • d)) - ((h x : EReal) + ψ x)))
      (𝓝[>] (0 : ℝ)) (𝓝 (((inner ℝ g d : ℝ) : EReal) + erealDirDeriv ψ x d)) := by
  have hlim := tendsto_ereal_coe_add_right (tendsto_secant_hasGradientAt hh d)
    (tendsto_secant_erealDirDeriv hconv hbot hx (d := d))
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
  have h_eq : ((α⁻¹ : ℝ) : EReal) *
      (((h (x + α • d) : EReal) + ψ (x + α • d)) - ((h x : EReal) + ψ x)) =
      (((h (x + α • d) - h x) / α : ℝ) : EReal) +
        ((α⁻¹ : ℝ) : EReal) * (ψ (x + α • d) - ψ x) := by
    rw [← EReal.coe_toReal hx (hbot x), ← EReal.coe_add]
    have hsplit : ((h (x + α • d) : EReal) + ψ (x + α • d)) -
          (((h x + (ψ x).toReal : ℝ) : EReal)) =
        ((h (x + α • d) - h x : ℝ) : EReal) + (ψ (x + α • d) - ((ψ x).toReal : EReal)) := by
      rcases eq_or_ne (ψ (x + α • d)) ⊤ with htop | hntop
      · rw [htop, EReal.coe_add_top, EReal.top_sub_coe, EReal.top_sub_coe, EReal.coe_add_top]
      · have hnb : ψ (x + α • d) ≠ ⊥ := hbot _
        rw [← EReal.coe_toReal hntop hnb, ← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_sub,
          ← EReal.coe_add]
        congr 1
        ring
    rw [hsplit]
    have hα_pos : (0 : ℝ) < α⁻¹ := inv_pos.2 hα
    rw [EReal.left_distrib_of_nonneg_of_ne_top (by exact_mod_cast hα_pos.le) (EReal.coe_ne_top _)]
    rw [← EReal.coe_mul, div_eq_inv_mul]
  exact h_eq.symm

/-- Directional derivative of `h + ψ` equals `⟪g, d⟫ + erealDirDeriv ψ x d` when `h` has gradient
`g` at `x` and `ψ` is convex proper at `x`. -/
theorem erealDirDeriv_add_hasGradientAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {h : E → ℝ} {g : E} {ψ : E → EReal}
    {x : E} (hh : HasGradientAt h g x) (hconv : Convex ℝ {p : E × ℝ | ψ p.1 ≤ p.2})
    (hbot : ∀ z, ψ z ≠ ⊥) (hx : ψ x ≠ ⊤) (d : E) :
    erealDirDeriv (fun y ↦ (h y : EReal) + ψ y) x d =
      ((inner ℝ g d : ℝ) : EReal) + erealDirDeriv ψ x d :=
  erealDirDeriv_eq_of_tendsto (tendsto_secant_add_hasGradientAt hh hconv hbot hx d)

end DirectionalDerivative

/-! ### Pareto optimality, stationarity, and Lemma 2 (`l:convex`) -/

section Pareto

/-- `xStar` is a Pareto optimal point of `Ψ : E → Fin m → EReal` if `xStar ∈ dom(Ψ)` and no
`x` satisfies `Ψ x ⪯ Ψ xStar` with `Ψ x ≠ Ψ xStar`. -/
def IsParetoOptimal {E : Type*} {m : ℕ} (Ψ : E → Fin m → EReal) (xStar : E) : Prop :=
  xStar ∈ vecEffDom Ψ ∧ ∀ x, erealOrthantLe (Ψ x) (Ψ xStar) → Ψ x = Ψ xStar

/-- Definitional formula for `IsParetoOptimal`. -/
theorem isParetoOptimal_def {E : Type*} {m : ℕ} (Ψ : E → Fin m → EReal) (xStar : E) :
    IsParetoOptimal Ψ xStar =
      (xStar ∈ vecEffDom Ψ ∧ ∀ x, erealOrthantLe (Ψ x) (Ψ xStar) → Ψ x = Ψ xStar) := rfl

/-- Logical characterization of `IsParetoOptimal`. -/
@[simp, grind =]
theorem isParetoOptimal_iff {E : Type*} {m : ℕ} {Ψ : E → Fin m → EReal} {xStar : E} :
    IsParetoOptimal Ψ xStar ↔
      xStar ∈ vecEffDom Ψ ∧ ∀ x, erealOrthantLe (Ψ x) (Ψ xStar) → Ψ x = Ψ xStar := Iff.rfl

/-- Bridge between `IsParetoOptimal` and `Multiobjective.IsEfficient` on `vecEffDom Ψ`. -/
theorem isParetoOptimal_iff_isEfficient {E : Type*} {m : ℕ} {Ψ : E → Fin m → EReal}
    (hbot : ∀ x j, Ψ x j ≠ ⊥) {xStar : E} :
    IsParetoOptimal Ψ xStar ↔
      Multiobjective.IsEfficient (vecEffDom Ψ) (fun x j ↦ (Ψ x j).toReal) xStar := by
  rw [isParetoOptimal_iff, Multiobjective.isEfficient_iff_eq_of_le]
  refine and_congr_right fun hxStar ↦ ⟨fun h x hx hle ↦ ?_, fun h x hle ↦ ?_⟩
  · have hele : erealOrthantLe (Ψ x) (Ψ xStar) := fun j ↦ by
      rw [← EReal.coe_toReal (hx j) (hbot x j), ← EReal.coe_toReal (hxStar j) (hbot xStar j)]
      exact EReal.coe_le_coe_iff.2 (hle j)
    exact funext fun j ↦ congrArg EReal.toReal (congrFun (h x hele) j)
  · have hx : x ∈ vecEffDom Ψ := fun j ↦ ne_top_of_le_ne_top (hxStar j) (hle j)
    have hreal : (fun j ↦ (Ψ x j).toReal) ≤ (fun j ↦ (Ψ xStar j).toReal) := fun j ↦ by
      have := hle j
      rwa [← EReal.coe_toReal (hx j) (hbot x j), ← EReal.coe_toReal (hxStar j) (hbot xStar j),
        EReal.coe_le_coe_iff] at this
    have heq := h x hx hreal
    exact funext fun j ↦ by
      rw [← EReal.coe_toReal (hx j) (hbot x j), ← EReal.coe_toReal (hxStar j) (hbot xStar j),
        congrFun heq j]

/-- `xStar` is a weakly Pareto optimal point of `Ψ : E → Fin m → EReal` if `xStar ∈ dom(Ψ)` and
no `x` satisfies `Ψ x ≺ Ψ xStar`. -/
def IsWeaklyParetoOptimal {E : Type*} {m : ℕ} (Ψ : E → Fin m → EReal) (xStar : E) : Prop :=
  xStar ∈ vecEffDom Ψ ∧ ∀ x, ¬ erealOrthantLt (Ψ x) (Ψ xStar)

/-- Definitional formula for `IsWeaklyParetoOptimal`. -/
theorem isWeaklyParetoOptimal_def {E : Type*} {m : ℕ} (Ψ : E → Fin m → EReal) (xStar : E) :
    IsWeaklyParetoOptimal Ψ xStar =
      (xStar ∈ vecEffDom Ψ ∧ ∀ x, ¬ erealOrthantLt (Ψ x) (Ψ xStar)) := rfl

/-- Logical characterization of `IsWeaklyParetoOptimal`. -/
@[simp, grind =]
theorem isWeaklyParetoOptimal_iff {E : Type*} {m : ℕ} {Ψ : E → Fin m → EReal} {xStar : E} :
    IsWeaklyParetoOptimal Ψ xStar ↔
      xStar ∈ vecEffDom Ψ ∧ ∀ x, ¬ erealOrthantLt (Ψ x) (Ψ xStar) := Iff.rfl

/-- Bridge between `IsWeaklyParetoOptimal` and `Multiobjective.IsWeaklyEfficient` on
`vecEffDom Ψ`. -/
theorem isWeaklyParetoOptimal_iff_isWeaklyEfficient {E : Type*} {m : ℕ} {Ψ : E → Fin m → EReal}
    (hbot : ∀ x j, Ψ x j ≠ ⊥) {xStar : E} :
    IsWeaklyParetoOptimal Ψ xStar ↔
      Multiobjective.IsWeaklyEfficient (vecEffDom Ψ) (fun x j ↦ (Ψ x j).toReal) xStar := by
  rw [isWeaklyParetoOptimal_iff, Multiobjective.isWeaklyEfficient_iff]
  refine and_congr_right fun hxStar ↦ ⟨fun h x hx hlt ↦ h x fun j ↦ ?_,
    fun h x hlt ↦ ?_⟩
  · rw [← EReal.coe_toReal (hx j) (hbot x j), ← EReal.coe_toReal (hxStar j) (hbot xStar j)]
    exact EReal.coe_lt_coe_iff.2 (hlt j)
  · have hx : x ∈ vecEffDom Ψ := fun j ↦ ne_top_of_lt (lt_of_lt_of_le (hlt j) (le_of_lt
      (lt_top_iff_ne_top.2 (hxStar j))))
    refine h x hx fun j ↦ ?_
    have := hlt j
    rwa [← EReal.coe_toReal (hx j) (hbot x j), ← EReal.coe_toReal (hxStar j) (hbot xStar j),
      EReal.coe_lt_coe_iff] at this

/-- `xBar` is a Pareto critical (stationary) point of `Ψ` if `xBar ∈ dom(Ψ)` and for every
direction `d`, `max_j ψ_j'(xBar; d) ≥ 0` (equivalently `∃ j, 0 ≤ ψ_j'(xBar; d)`). -/
def IsParetoCritical {E : Type*} [AddCommMonoid E] [SMul ℝ E] {m : ℕ}
    (Ψ : E → Fin m → EReal) (xBar : E) : Prop :=
  xBar ∈ vecEffDom Ψ ∧ ∀ d : E, ∃ j : Fin m, (0 : EReal) ≤ erealDirDeriv (fun x ↦ Ψ x j) xBar d

/-- Definitional formula for `IsParetoCritical`. -/
theorem isParetoCritical_def {E : Type*} [AddCommMonoid E] [SMul ℝ E] {m : ℕ}
    (Ψ : E → Fin m → EReal) (xBar : E) :
    IsParetoCritical Ψ xBar =
      (xBar ∈ vecEffDom Ψ ∧
        ∀ d : E, ∃ j : Fin m, (0 : EReal) ≤ erealDirDeriv (fun x ↦ Ψ x j) xBar d) := rfl

/-- Logical characterization of `IsParetoCritical`. -/
@[simp, grind =]
theorem isParetoCritical_iff {E : Type*} [AddCommMonoid E] [SMul ℝ E] {m : ℕ}
    {Ψ : E → Fin m → EReal} {xBar : E} :
    IsParetoCritical Ψ xBar ↔
      xBar ∈ vecEffDom Ψ ∧
        ∀ d : E, ∃ j : Fin m, (0 : EReal) ≤ erealDirDeriv (fun x ↦ Ψ x j) xBar d := Iff.rfl

/-- Characterization of `IsParetoCritical` via `Finset.univ.sup'` over `j : Fin m`. -/
theorem isParetoCritical_iff_sup' {E : Type*} [AddCommMonoid E] [SMul ℝ E] {m : ℕ} [NeZero m]
    {Ψ : E → Fin m → EReal} {xBar : E} :
    IsParetoCritical Ψ xBar ↔
      xBar ∈ vecEffDom Ψ ∧ ∀ d : E,
        (0 : EReal) ≤ Finset.univ.sup' Finset.univ_nonempty
          (fun j ↦ erealDirDeriv (fun x ↦ Ψ x j) xBar d) := by
  simp only [isParetoCritical_iff, Finset.le_sup'_iff, Finset.mem_univ, true_and]

/-- **Pareto criticality implies weak Pareto optimality in the convex case** (`l:convex`):
if every coordinate `Ψ · j` is convex and avoids `⊥`, then any Pareto critical point is weakly
Pareto optimal. -/
theorem isWeaklyParetoOptimal_of_isParetoCritical {E : Type*} [AddCommGroup E] [Module ℝ E]
    {m : ℕ} {Ψ : E → Fin m → EReal}
    (hconv : ∀ j, Convex ℝ {p : E × ℝ | Ψ p.1 j ≤ p.2})
    (hbot : ∀ x j, Ψ x j ≠ ⊥) {xBar : E} (hcrit : IsParetoCritical Ψ xBar) :
    IsWeaklyParetoOptimal Ψ xBar := by
  refine ⟨hcrit.1, fun x hlt ↦ ?_⟩
  obtain ⟨j, hj⟩ := hcrit.2 (x - xBar)
  have hle :=
    erealDirDeriv_le_sub_of_convex (hconv j) (fun z ↦ hbot z j) (hcrit.1 j) (d := x - xBar)
  rw [add_sub_cancel] at hle
  have hsub_neg : Ψ x j - Ψ xBar j < 0 := by
    have hxj_top : Ψ x j ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le (hlt j) le_top)
    rw [← EReal.coe_toReal hxj_top (hbot x j), ← EReal.coe_toReal (hcrit.1 j) (hbot xBar j),
      ← EReal.coe_sub]
    have hreal : (Ψ x j).toReal < (Ψ xBar j).toReal := by
      have := hlt j
      rwa [← EReal.coe_toReal hxj_top (hbot x j), ← EReal.coe_toReal (hcrit.1 j) (hbot xBar j),
        EReal.coe_lt_coe_iff] at this
    exact_mod_cast sub_neg.2 hreal
  exact not_le_of_gt (lt_of_le_of_lt hle hsub_neg) hj

end Pareto

/-! ### Convergence-rate recurrence lemmas (`taxa2` and `2taxe convv`) -/

section Recurrences

/-- Counterexample to the source index range `k ∈ {1, ..., ℓ}` in the Polyak recurrence lemma
(`taxa2`). With `a 0 = 1/2`, `a 1 = 1`, `a (k + 2) = 0`, `Γ = 1`, and `ℓ = 1`, the recurrence
holds for all `k ∈ {1, ..., ℓ}`, yet both `a 1 ≤ a 0 / (1 + ℓ * Γ * a 0)` and `a 1 < 1 / (Γ * ℓ)`
fail. -/
theorem polyak_rate_counterexample :
    let a : ℕ → ℝ := fun k ↦ if k = 0 then 1 / 2 else if k = 1 then 1 else 0
    (∀ k, 0 ≤ a k) ∧
      (∀ k ∈ Finset.Icc 1 1, (1 : ℝ) * a k ^ 2 ≤ a k - a (k + 1)) ∧
      ¬ (a 1 ≤ a 0 / (1 + (1 : ℝ) * 1 * a 0)) ∧
      ¬ (a 1 < 1 / ((1 : ℝ) * 1)) := by
  dsimp only
  refine ⟨fun k ↦ ?_, fun k hk ↦ ?_, ?_, ?_⟩
  · split_ifs <;> norm_num
  · rw [Finset.mem_Icc] at hk
    have hk1 : k = 1 := le_antisymm hk.2 hk.1
    subst hk1
    norm_num
  · norm_num
  · norm_num

/-- **Repaired Polyak quadratic recurrence lemma** (`taxa2`): if `0 < Γ`, `1 ≤ ℓ`, `0 ≤ a k` for
all `k ≤ ℓ`, and `Γ * a k ^ 2 ≤ a k - a (k + 1)` for all `k < ℓ`, then
`a ℓ ≤ a 0 / (1 + ℓ * Γ * a 0)` and `a ℓ < 1 / (Γ * ℓ)`. -/
theorem polyak_quadratic_recurrence {a : ℕ → ℝ} {Γ : ℝ} {ℓ : ℕ}
    (hΓ : 0 < Γ) (hℓ : 1 ≤ ℓ) (hnn : ∀ k ≤ ℓ, 0 ≤ a k)
    (hstep : ∀ k < ℓ, Γ * a k ^ 2 ≤ a k - a (k + 1)) :
    a ℓ ≤ a 0 / (1 + (ℓ : ℝ) * Γ * a 0) ∧ a ℓ < 1 / (Γ * (ℓ : ℝ)) := by
  have hmul : ∀ m ≤ ℓ, a m * (1 + (m : ℝ) * Γ * a 0) ≤ a 0 := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ k ih =>
      intro hkℓ
      have hk_le : k ≤ ℓ := Nat.le_of_succ_le hkℓ
      have ih' := ih hk_le
      have hkk : k < ℓ := hkℓ
      have hak := hnn k hk_le
      have hak1 := hnn (k + 1) hkℓ
      have hs := hstep k hkk
      have ha0 := hnn 0 (Nat.zero_le ℓ)
      have hcast : 1 + ((k + 1 : ℕ) : ℝ) * Γ * a 0 = (1 + (k : ℝ) * Γ * a 0) + Γ * a 0 := by
        push_cast; ring
      rw [hcast]
      rcases eq_or_lt_of_le hak with hk0 | hkpos
      · have hak1_zero : a (k + 1) = 0 := le_antisymm (by rw [← hk0] at hs; linarith) hak1
        rw [hak1_zero, zero_mul]
        exact ha0
      · have hD : 0 < 1 + (k : ℝ) * Γ * a 0 := by positivity
        have h1cx : 0 ≤ 1 - Γ * a k := by nlinarith
        have hprod := mul_le_mul_of_nonneg_right (show a (k + 1) ≤ a k - Γ * a k ^ 2 by linarith)
          (by positivity : 0 ≤ (1 + (k : ℝ) * Γ * a 0) + Γ * a 0)
        have hid : a 0 - (a k - Γ * a k ^ 2) * ((1 + (k : ℝ) * Γ * a 0) + Γ * a 0) =
            (a 0 - a k * (1 + (k : ℝ) * Γ * a 0)) * (1 - Γ * a k) +
              Γ ^ 2 * a 0 * a k ^ 2 := by ring
        nlinarith [mul_nonneg (sub_nonneg.2 ih') h1cx,
          mul_nonneg (mul_nonneg (sq_nonneg Γ) ha0) (sq_nonneg (a k))]
  have ha0 : 0 ≤ a 0 := hnn 0 (Nat.zero_le ℓ)
  have hden : 0 < 1 + (ℓ : ℝ) * Γ * a 0 := by positivity
  have h1 : a ℓ ≤ a 0 / (1 + (ℓ : ℝ) * Γ * a 0) := (le_div_iff₀ hden).2 (hmul ℓ le_rfl)
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
  refine ⟨h1, ?_⟩
  rcases eq_or_lt_of_le ha0 with ha0_zero | ha0_pos
  · rw [← ha0_zero, zero_div] at h1
    exact h1.trans_lt (by positivity)
  · refine h1.trans_lt ?_
    rw [div_lt_div_iff₀ hden (by positivity)]
    nlinarith [mul_pos hΓ hℓ_pos]

/-- Part (i) of Beck's Lemma 13.13 (`2taxe convv`), proved without requiring global nonnegativity
of `a k`: if `0 < A`, `a k ≤ b k`, and
`a (k + 1) ≤ a k - b k * (2 / (k + 2)) + (A / 2) * (2 / (k + 2)) ^ 2`
for all `k`, then `a k ≤ 2 * A / k` for all `k ≥ 1`. -/
theorem beck_diminishing_rate_part_i {a b : ℕ → ℝ} {A : ℝ}
    (hA : 0 < A) (hle : ∀ k, a k ≤ b k)
    (hstep : ∀ k, a (k + 1) ≤ a k - b k * (2 / ((k : ℝ) + 2)) +
      (A / 2) * (2 / ((k : ℝ) + 2)) ^ 2) :
    ∀ k : ℕ, 1 ≤ k → a k ≤ 2 * A / (k : ℝ) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    have h0 := hstep 0
    have hle0 := hle 0
    norm_num at h0 ⊢
    linarith
  | succ m hm ih =>
    have hstepm := hstep m
    have hlem := hle m
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
    have hm2_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hβ_nonneg : (0 : ℝ) ≤ 2 / ((m : ℝ) + 2) := by positivity
    have h1β_nonneg : (0 : ℝ) ≤ 1 - 2 / ((m : ℝ) + 2) := by
      rw [sub_nonneg, div_le_one hm2_pos]
      linarith
    have hrec1 : a (m + 1) ≤ (1 - 2 / ((m : ℝ) + 2)) * a m + (A / 2) * (2 / ((m : ℝ) + 2)) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hlem hβ_nonneg
      linarith
    have hrec2 : (1 - 2 / ((m : ℝ) + 2)) * a m + (A / 2) * (2 / ((m : ℝ) + 2)) ^ 2 ≤
        (1 - 2 / ((m : ℝ) + 2)) * (2 * A / (m : ℝ)) + (A / 2) * (2 / ((m : ℝ) + 2)) ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_left ih h1β_nonneg) le_rfl
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    have halg : (1 - 2 / ((m : ℝ) + 2)) * (2 * A / (m : ℝ)) +
        (A / 2) * (2 / ((m : ℝ) + 2)) ^ 2 ≤ 2 * A / ((m : ℝ) + 1) := by
      have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have heq : (1 - 2 / ((m : ℝ) + 2)) * (2 * A / (m : ℝ)) +
          (A / 2) * (2 / ((m : ℝ) + 2)) ^ 2 =
          2 * A * ((m : ℝ) + 3) / ((m : ℝ) + 2) ^ 2 := by
        field_simp [hm_pos.ne', hm2_pos.ne']
        ring
      rw [heq, div_le_div_iff₀ (by positivity) hm1_pos]
      nlinarith [hA]
    exact hrec1.trans (hrec2.trans halg)

private lemma sum_inv_sq_le_telescoping (M k : ℕ) (hMk : M ≤ k) :
    ∑ ℓ ∈ Finset.Icc M k, (1 : ℝ) / ((ℓ : ℝ) + 2) ^ 2 ≤
      1 / ((M : ℝ) + 1) - 1 / ((k : ℝ) + 2) := by
  have hterm : ∀ ℓ : ℕ, (1 : ℝ) / ((ℓ : ℝ) + 2) ^ 2 ≤
      1 / ((ℓ : ℝ) + 1) - 1 / ((ℓ : ℝ) + 2) := fun ℓ ↦ by
    have h1 : (0 : ℝ) < (ℓ : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (ℓ : ℝ) + 2 := by positivity
    rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (sq_pos_of_pos h2) (mul_pos h1 h2)]
    nlinarith
  have hle : ∑ ℓ ∈ Finset.Icc M k, (1 : ℝ) / ((ℓ : ℝ) + 2) ^ 2 ≤
      ∑ ℓ ∈ Finset.Icc M k, (1 / ((ℓ : ℝ) + 1) - 1 / ((ℓ : ℝ) + 2)) :=
    Finset.sum_le_sum fun ℓ _ ↦ hterm ℓ
  have htel : ∑ ℓ ∈ Finset.Icc M k, (1 / ((ℓ : ℝ) + 1) - 1 / ((ℓ : ℝ) + 2)) =
      1 / ((M : ℝ) + 1) - 1 / ((k : ℝ) + 2) := by
    clear hle hterm
    induction k, hMk using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      push_cast
      ring
  exact hle.trans_eq htel

/-- The index interval `[k / 2 + 2, k]` is nonempty for `k ≥ 3`. -/
lemma finset_icc_nonempty_half_add_two {k : ℕ} (hk : 3 ≤ k) :
    (Finset.Icc (k / 2 + 2) k).Nonempty := by
  have hle : k / 2 + 2 ≤ k := by omega
  exact ⟨k, Finset.mem_Icc.2 ⟨hle, le_rfl⟩⟩

/-- General part (ii) of Beck's Lemma 13.13 (`2taxe convv`), proved under the tail lower bound
`-a (k + 1) ≤ 2 * A / (k + 2)` rather than global nonnegativity `0 ≤ a k`. -/
theorem beck_diminishing_rate_general_part_ii {a b : ℕ → ℝ} {A : ℝ}
    (hA : 0 < A) (hb_nn : ∀ k, 0 ≤ b k) (hle : ∀ k, a k ≤ b k)
    (hstep : ∀ k, a (k + 1) ≤ a k - b k * (2 / ((k : ℝ) + 2)) +
      (A / 2) * (2 / ((k : ℝ) + 2)) ^ 2)
    (hneg : ∀ k ≥ 3, -a (k + 1) ≤ 2 * A / ((k : ℝ) + 2)) :
    ∀ k : ℕ, ∀ hk : 3 ≤ k,
      (Finset.Icc (k / 2 + 2) k).inf' (finset_icc_nonempty_half_add_two hk) b ≤
        8 * A / ((k : ℝ) - 2) := by
  intro k hk
  let M : ℕ := k / 2 + 2
  have hMk : M ≤ k := by dsimp only [M]; omega
  let S : Finset ℕ := Finset.Icc M k
  have hS_ne : S.Nonempty := finset_icc_nonempty_half_add_two hk
  let m0 : ℝ := S.inf' hS_ne b
  have hm0_le : ∀ ℓ ∈ S, m0 ≤ b ℓ := fun ℓ hℓ ↦ Finset.inf'_le b hℓ
  have hsum_step : ∑ ℓ ∈ S, b ℓ * (2 / ((ℓ : ℝ) + 2)) ≤
      a M - a (k + 1) + (A / 2) * ∑ ℓ ∈ S, (2 / ((ℓ : ℝ) + 2)) ^ 2 := by
    have h1 : ∑ ℓ ∈ S, b ℓ * (2 / ((ℓ : ℝ) + 2)) ≤
        ∑ ℓ ∈ S, (a ℓ - a (ℓ + 1) + (A / 2) * (2 / ((ℓ : ℝ) + 2)) ^ 2) :=
      Finset.sum_le_sum fun ℓ _ ↦ by linarith [hstep ℓ]
    have htel : ∑ ℓ ∈ S, (a ℓ - a (ℓ + 1)) = a M - a (k + 1) := by
      dsimp only [S]
      clear h1 hm0_le hS_ne m0 hk
      induction k, hMk using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        rw [Finset.sum_Icc_succ_top (by omega), ih]
        ring
    rw [Finset.sum_add_distrib, htel, ← Finset.mul_sum] at h1
    exact h1
  have hsum_sq : (A / 2) * ∑ ℓ ∈ S, (2 / ((ℓ : ℝ) + 2)) ^ 2 ≤
      2 * A / ((M : ℝ) + 1) - 2 * A / ((k : ℝ) + 2) := by
    have hsq_eq : (A / 2) * ∑ ℓ ∈ S, (2 / ((ℓ : ℝ) + 2)) ^ 2 =
        (2 * A) * ∑ ℓ ∈ S, (1 : ℝ) / ((ℓ : ℝ) + 2) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      have hℓ2 : ((ℓ : ℝ) + 2) ≠ 0 := by positivity
      rw [div_pow, div_eq_mul_inv, div_eq_mul_inv]
      field_simp [hℓ2]
    have htel := mul_le_mul_of_nonneg_left (sum_inv_sq_le_telescoping M k hMk)
      (by positivity : 0 ≤ 2 * A)
    have hsub : (2 * A) * (1 / ((M : ℝ) + 1) - 1 / ((k : ℝ) + 2)) =
        2 * A / ((M : ℝ) + 1) - 2 * A / ((k : ℝ) + 2) := by ring
    linarith
  have haM : a M ≤ 2 * A / (M : ℝ) :=
    beck_diminishing_rate_part_i hA hle hstep M (by dsimp only [M]; omega)
  have h_neg_a : -a (k + 1) ≤ 2 * A / ((k : ℝ) + 2) := hneg k hk
  have h2M : (k : ℝ) + 3 ≤ 2 * (M : ℝ) := by
    have hnat : k + 3 ≤ 2 * M := by dsimp only [M]; omega
    exact_mod_cast hnat
  have hM_pos : (0 : ℝ) < (M : ℝ) := by dsimp only [M]; positivity
  have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hk3_pos : (0 : ℝ) < (k : ℝ) + 3 := by positivity
  have hk5_pos : (0 : ℝ) < (k : ℝ) + 5 := by positivity
  have hrhs_bound : a M - a (k + 1) + (A / 2) * ∑ ℓ ∈ S, (2 / ((ℓ : ℝ) + 2)) ^ 2 ≤
      8 * A / ((k : ℝ) + 2) := by
    have hM_bound : 2 * A / (M : ℝ) ≤ 4 * A / ((k : ℝ) + 3) := by
      rw [div_le_div_iff₀ hM_pos hk3_pos]
      nlinarith [hA]
    have hM1_bound : 2 * A / ((M : ℝ) + 1) ≤ 4 * A / ((k : ℝ) + 5) := by
      rw [div_le_div_iff₀ (by positivity) hk5_pos]
      nlinarith [hA]
    have hfrac : 4 * A / ((k : ℝ) + 3) + 4 * A / ((k : ℝ) + 5) ≤ 8 * A / ((k : ℝ) + 2) := by
      have heq : 4 * A / ((k : ℝ) + 3) + 4 * A / ((k : ℝ) + 5) =
          8 * A * ((k : ℝ) + 4) / (((k : ℝ) + 3) * ((k : ℝ) + 5)) := by
        field_simp [hk3_pos.ne', hk5_pos.ne']
        ring
      rw [heq, div_le_div_iff₀ (mul_pos hk3_pos hk5_pos) hk2_pos]
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith [hA]
    linarith
  have hsum_beta : ((k : ℝ) - 2) / ((k : ℝ) + 2) ≤ ∑ ℓ ∈ S, (2 / ((ℓ : ℝ) + 2)) := by
    have hcard : ((k : ℝ) - 2) / 2 ≤ (S.card : ℝ) := by
      have hcard_nat : S.card = k + 1 - M := by
        dsimp only [S]
        rw [Nat.card_Icc]
      have h2c : k - 2 ≤ 2 * (k + 1 - M) := by dsimp only [M]; omega
      have h2c_real : (k : ℝ) - 2 ≤ 2 * ((k + 1 - M : ℕ) : ℝ) := by
        have hk_ge : 2 ≤ k := by omega
        have hcast : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := Nat.cast_sub hk_ge
        rw [← hcast]
        exact_mod_cast h2c
      rw [hcard_nat]
      linarith
    have hterm_ge : ∀ ℓ ∈ S, 2 / ((k : ℝ) + 2) ≤ 2 / ((ℓ : ℝ) + 2) := fun ℓ hℓ ↦ by
      rw [Finset.mem_Icc] at hℓ
      refine div_le_div_of_nonneg_left zero_le_two (by positivity) ?_
      have : (ℓ : ℝ) ≤ (k : ℝ) := Nat.cast_le.2 hℓ.2
      linarith
    have hconst : (S.card : ℝ) * (2 / ((k : ℝ) + 2)) ≤ ∑ ℓ ∈ S, (2 / ((ℓ : ℝ) + 2)) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum hterm_ge
    calc
      ((k : ℝ) - 2) / ((k : ℝ) + 2) = (((k : ℝ) - 2) / 2) * (2 / ((k : ℝ) + 2)) := by ring
      _ ≤ (S.card : ℝ) * (2 / ((k : ℝ) + 2)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ ∑ ℓ ∈ S, (2 / ((ℓ : ℝ) + 2)) := hconst
  have hm0_nonneg : 0 ≤ m0 := by
    obtain ⟨ℓ, _, hℓ_eq⟩ := Finset.exists_mem_eq_inf' hS_ne b
    have h_eq : m0 = b ℓ := hℓ_eq
    rw [h_eq]
    exact hb_nn ℓ
  have hlhs : m0 * (((k : ℝ) - 2) / ((k : ℝ) + 2)) ≤ ∑ ℓ ∈ S, b ℓ * (2 / ((ℓ : ℝ) + 2)) := by
    calc
      m0 * (((k : ℝ) - 2) / ((k : ℝ) + 2)) ≤ m0 * ∑ ℓ ∈ S, (2 / ((ℓ : ℝ) + 2)) :=
        mul_le_mul_of_nonneg_left hsum_beta hm0_nonneg
      _ = ∑ ℓ ∈ S, m0 * (2 / ((ℓ : ℝ) + 2)) := Finset.mul_sum _ _ _
      _ ≤ ∑ ℓ ∈ S, b ℓ * (2 / ((ℓ : ℝ) + 2)) :=
        Finset.sum_le_sum fun ℓ hℓ ↦ mul_le_mul_of_nonneg_right (hm0_le ℓ hℓ) (by positivity)
  have hk_sub2_pos : (0 : ℝ) < (k : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hcombined : m0 * (((k : ℝ) - 2) / ((k : ℝ) + 2)) ≤ 8 * A / ((k : ℝ) + 2) :=
    hlhs.trans (hsum_step.trans hrhs_bound)
  rw [le_div_iff₀ hk_sub2_pos]
  have hmul_k2 := mul_le_mul_of_nonneg_right hcombined hk2_pos.le
  have hlhs_simp : m0 * (((k : ℝ) - 2) / ((k : ℝ) + 2)) * ((k : ℝ) + 2) = m0 * ((k : ℝ) - 2) := by
    field_simp [hk2_pos.ne']
  have hrhs_simp : 8 * A / ((k : ℝ) + 2) * ((k : ℝ) + 2) = 8 * A := by
    field_simp [hk2_pos.ne']
  rw [hlhs_simp, hrhs_simp] at hmul_k2
  exact hmul_k2

/-- **Beck's Lemma 13.13** (`2taxe convv`): for nonnegative sequences `(a_k)`, `(b_k)` with
`a_k ≤ b_k` and `a_{k+1} ≤ a_k - b_k β_k + (A/2) β_k^2` where `β_k = 2/(k+2)` and `A > 0`,
`(i)` `a_k ≤ 2A/k` for `k ≥ 1`, and `(ii)` `min_{ℓ ∈ {⌊k/2⌋+2, ..., k}} b_ℓ ≤ 8A/(k-2)` for
`k ≥ 3`. -/
theorem beck_diminishing_rate {a b : ℕ → ℝ} {A : ℝ}
    (hA : 0 < A) (ha_nn : ∀ k, 0 ≤ a k) (hb_nn : ∀ k, 0 ≤ b k) (hle : ∀ k, a k ≤ b k)
    (hstep : ∀ k, a (k + 1) ≤ a k - b k * (2 / ((k : ℝ) + 2)) +
      (A / 2) * (2 / ((k : ℝ) + 2)) ^ 2) :
    (∀ k : ℕ, 1 ≤ k → a k ≤ 2 * A / (k : ℝ)) ∧
      (∀ k : ℕ, ∀ hk : 3 ≤ k,
        (Finset.Icc (k / 2 + 2) k).inf' (finset_icc_nonempty_half_add_two hk) b ≤
          8 * A / ((k : ℝ) - 2)) :=
  ⟨beck_diminishing_rate_part_i hA hle hstep,
    beck_diminishing_rate_general_part_ii hA hb_nn hle hstep fun k _ ↦
      (neg_nonpos.2 (ha_nn (k + 1))).trans (by positivity)⟩

end Recurrences

end Papers.arxiv_2302_12912
