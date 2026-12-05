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

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2302_12912.Preliminaries

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Multiobjective Composite Problem, Assumptions `(A1)`–`(A6)`, and Gap Function

This module formalizes Section 3 and Subsection 3.1 of P. B. Assunção, O. P. Ferreira, and L. F.
Prudente, *A generalized conditional gradient method for multiobjective composite optimization
problems* (`arXiv:2302.12912v1`):

- Problem formulation `(eq:Problem1)` on a real Hilbert space `E` (generalizing `ℝ^n`):
  `F(x) = G(x) + H(x)` (`erealCompositeObjVec`, `compositeObjVec`), where `H : E → Fin m → ℝ` and
  `G : E → Fin m → EReal`.
- Standing and additional assumptions `(A1)`–`(A6)`:
  - `HasDiffSmoothPart` (`(A1)`): each `h_j` is continuously differentiable (`ContDiff ℝ 1`, as
    introduced in Section 1 and Section 4 where continuous gradients are used).
  - `HasProperConvexLscPart` (`(A2)`): each `g_j` is proper, convex, and lower semicontinuous.
  - `HasConvexCompactDom` (`(A3)`): `dom(G)` is nonempty, convex, and compact.
  - `HasLipschitzPart` (`(A4)`): each `g_j` is Lipschitz continuous on `dom(g_j)` with `L_gj > 0`.
  - `HasLipschitzGradPart` (`(A5)`): each `∇h_j` is Lipschitz continuous with `L_j > 0`, and
    `maxLipGrad = sup_j L_j`.
  - `HasConvexSmoothPart` (`(A6)`): each `h_j` is convex.
- Gap subproblem `(sb.prob.solu1)` and gap function `(eq:gapFunc)`: existence of a minimizer
  `gapMinimizer H hG hDom x ∈ dom(G)` (`exists_gapMinimizer`), exact value `gapFun H G x`
  (`gapFun_eq_iInf_ereal`, `gapFun_eq_gapSubObj_gapMinimizer`), search direction
  `gapDir H hG hDom x := gapMinimizer H hG hDom x - x`, nonpositivity, Pareto criticality
  equivalence, and upper semicontinuity (**Lemma 5**), plus the
  composite quadratic descent lemma (**Lemma 6**) and objective summaries
  `(eq:finf)` (`coordInfObj`, `maxInitObj`, `minInfObj`).

## Main declarations

- `Papers.arxiv_2302_12912.erealCompositeObjVec`, `Papers.arxiv_2302_12912.compositeObjVec`.
- `Papers.arxiv_2302_12912.HasDiffSmoothPart`,
  `Papers.arxiv_2302_12912.HasProperConvexLscPart`,
  `Papers.arxiv_2302_12912.HasConvexCompactDom`,
  `Papers.arxiv_2302_12912.HasLipschitzPart`,
  `Papers.arxiv_2302_12912.HasLipschitzGradPart`,
  `Papers.arxiv_2302_12912.HasConvexSmoothPart`,
  `Papers.arxiv_2302_12912.DiamBound`.
- `Papers.arxiv_2302_12912.gapSubObj`, `Papers.arxiv_2302_12912.exists_gapMinimizer`,
  `Papers.arxiv_2302_12912.gapMinimizer`, `Papers.arxiv_2302_12912.gapDir`,
  `Papers.arxiv_2302_12912.gapFun`, `Papers.arxiv_2302_12912.gapFun_nonpos`,
  `Papers.arxiv_2302_12912.gapFun_eq_zero_iff_isParetoCritical`,
  `Papers.arxiv_2302_12912.upperSemicontinuousOn_gapFun`,
  `Papers.arxiv_2302_12912.erealCompositeObjVec_step_le`,
  `Papers.arxiv_2302_12912.coordInfObj`, `Papers.arxiv_2302_12912.maxInitObj`,
  `Papers.arxiv_2302_12912.minInfObj`.

## Source correspondence

Read against `CondGradMethMutiOptSumTwo13Fev2023.tex`
(`Section 3`, `Subsection 3.1`):

- `\label{eq:Problem1}`, `\label{section of hipotesys}`: `erealCompositeObjVec`,
  `compositeObjVec`, `HasDiffSmoothPart` (`(A1)`), `HasProperConvexLscPart` (`(A2)`),
  `HasConvexCompactDom` (`(A3)`), `HasLipschitzPart` (`(A4)`), `HasLipschitzGradPart` (`(A5)`),
  `HasConvexSmoothPart` (`(A6)`), `maxLipNonSmooth`, `maxLipGrad`, `DiamBound`, `gradSupNorm`.
- `\label{functiongap}`,
  `\label{eq:OptVal}`: `gapSubObj`, `exists_gapMinimizer`, `gapMinimizer`, `gapDir`, `gapFun`,
  `gapFun_eq_iInf_ereal`, `gapFun_eq_gapSubObj_gapMinimizer`, `gapFun_le_gapSubObj`,
  `gapDir_ne_zero_of_gapFun_lt_zero`.
- `\label{optmalit.theta}`: `gapFun_nonpos`, `gapFun_eq_zero_iff_isParetoCritical`,
  `upperSemicontinuousOn_gapFun`.
- `\label{lemma.desc.}`: `compositeObjVec_step_le`, `erealCompositeObjVec_step_le`.

## Formalization Notes

- Assumption `(A1)` states differentiability of `h_j`, whereas Section 1 and Section 4 require
  continuous differentiability (`C¹`) so `∇h_j` is continuous (`HasDiffSmoothPart`).
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2302_12912

/-! ### Multiobjective composite objectives `(eq:Problem1)` -/

section CompositeObjectives

variable {E : Type*} {m : ℕ}

/-- Extended-real multiobjective composite function `F(x) := G(x) + H(x) ∈ (ℝ ∪ {+∞})^m`. -/
def erealCompositeObjVec (H : E → Fin m → ℝ) (G : E → Fin m → EReal) (x : E) : Fin m → EReal :=
  fun j ↦ TauCeti.erealCompositeObj (fun y ↦ H y j) (fun y ↦ G y j) x

/-- Definitional formula for `erealCompositeObjVec`. -/
theorem erealCompositeObjVec_def (H : E → Fin m → ℝ) (G : E → Fin m → EReal) (x : E) :
    erealCompositeObjVec H G x =
      fun j ↦ TauCeti.erealCompositeObj (fun y ↦ H y j) (fun y ↦ G y j) x := rfl

/-- Evaluation formula for `erealCompositeObjVec`. -/
@[simp, grind =]
theorem erealCompositeObjVec_apply (H : E → Fin m → ℝ) (G : E → Fin m → EReal) (x : E)
    (j : Fin m) : erealCompositeObjVec H G x j = (H x j : EReal) + G x j := rfl

/-- Real representative `x ↦ (h_j x + (g_j x).toReal)_j` on `dom(G)`. -/
def compositeObjVec (H : E → Fin m → ℝ) (G : E → Fin m → EReal) (x : E) : Fin m → ℝ :=
  fun j ↦ TauCeti.compositeObj (fun y ↦ H y j) (fun y ↦ G y j) x

/-- Definitional formula for `compositeObjVec`. -/
theorem compositeObjVec_def (H : E → Fin m → ℝ) (G : E → Fin m → EReal) (x : E) :
    compositeObjVec H G x = fun j ↦ TauCeti.compositeObj (fun y ↦ H y j) (fun y ↦ G y j) x := rfl

/-- Evaluation formula for `compositeObjVec`. -/
@[simp, grind =]
theorem compositeObjVec_apply (H : E → Fin m → ℝ) (G : E → Fin m → EReal) (x : E) (j : Fin m) :
    compositeObjVec H G x j = H x j + (G x j).toReal := rfl

/-- On `vecEffDom G`, `erealCompositeObjVec` coincides with the coercion of `compositeObjVec`
when `G` avoids `⊥`. -/
theorem erealCompositeObjVec_eq_coe {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    (hbot : ∀ y j, G y j ≠ ⊥) {x : E} (hx : x ∈ vecEffDom G) (j : Fin m) :
    erealCompositeObjVec H G x j = ((compositeObjVec H G x j : ℝ) : EReal) :=
  TauCeti.erealCompositeObj_eq_coe_compositeObj (hbot x j) (hx j)

/-- The effective domain of `erealCompositeObjVec H G` equals `vecEffDom G`. -/
@[simp, grind =]
theorem vecEffDom_erealCompositeObjVec (H : E → Fin m → ℝ) (G : E → Fin m → EReal) :
    vecEffDom (erealCompositeObjVec H G) = vecEffDom G := by
  ext x
  simp [vecEffDom_def, erealCompositeObjVec_apply]

/-- When `G` avoids `⊥`, `erealCompositeObjVec H G` also avoids `⊥`. -/
theorem erealCompositeObjVec_ne_bot {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    (hbot : ∀ y j, G y j ≠ ⊥) (x : E) (j : Fin m) : erealCompositeObjVec H G x j ≠ ⊥ :=
  TauCeti.erealCompositeObj_ne_bot (fun y ↦ hbot y j) x

end CompositeObjectives

/-! ### Assumptions `(A1)`–`(A6)` -/

section Assumptions

/-- **Assumption `(A1)`**: every smooth component `h_j : E → ℝ` is continuously differentiable
(`C¹`, matching Section 1 and Section 3/4 where continuous gradients are used). -/
structure HasDiffSmoothPart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (H : E → Fin m → ℝ) : Prop where
  /-- Each coordinate function `x ↦ H x j` is continuously differentiable (`C¹`). -/
  contDiff : ∀ j : Fin m, ContDiff ℝ 1 (fun x ↦ H x j)

/-- **Assumption `(A2)`**: every nonsmooth component `g_j : E → EReal` is proper, convex, and
lower semicontinuous. -/
structure HasProperConvexLscPart {E : Type*} [AddCommMonoid E] [SMul ℝ E] [TopologicalSpace E]
    {m : ℕ} (G : E → Fin m → EReal) : Prop where
  /-- Each coordinate function `x ↦ G x j` is proper, convex, and lower semicontinuous. -/
  properConvexLsc : ∀ j : Fin m, IsProperConvexLsc (fun x ↦ G x j)

/-- **Assumption `(A3)`**: `dom(G)` is nonempty, convex, and compact. -/
structure HasConvexCompactDom {E : Type*} [AddCommMonoid E] [SMul ℝ E] [TopologicalSpace E]
    {m : ℕ} (G : E → Fin m → EReal) : Prop where
  /-- The vector effective domain `vecEffDom G` is nonempty. -/
  nonempty : (vecEffDom G).Nonempty
  /-- The vector effective domain `vecEffDom G` is convex. -/
  convex : Convex ℝ (vecEffDom G)
  /-- The vector effective domain `vecEffDom G` is compact. -/
  compact : IsCompact (vecEffDom G)

/-- **Assumption `(A4)`**: each `g_j` is Lipschitz continuous with constant `L_gj > 0` on
`effDom (g_j)`. -/
structure HasLipschitzPart {E : Type*} [PseudoMetricSpace E] {m : ℕ}
    (G : E → Fin m → EReal) where
  /-- Coordinatewise Lipschitz constants `L_{g_j}` for `j ∈ Fin m`. -/
  lg : Fin m → ℝ
  /-- Strict positivity of each Lipschitz constant `L_{g_j}`. -/
  lg_pos : ∀ j : Fin m, 0 < lg j
  /-- Lipschitz condition for `(G · j).toReal` on `effDom (G · j)`. -/
  lip : ∀ j : Fin m, ∀ x ∈ effDom (fun z ↦ G z j), ∀ y ∈ effDom (fun z ↦ G z j),
    |(G x j).toReal - (G y j).toReal| ≤ lg j * dist x y

/-- **Assumption `(A5)`**: each gradient `∇h_j` is Lipschitz continuous with constant `L_j > 0`. -/
structure HasLipschitzGradPart {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {m : ℕ} (H : E → Fin m → ℝ) where
  /-- Coordinatewise gradient Lipschitz constants `L_j` for `j ∈ Fin m`. -/
  lipConst : Fin m → ℝ
  /-- Strict positivity of each gradient Lipschitz constant `L_j`. -/
  lipConst_pos : ∀ j : Fin m, 0 < lipConst j
  /-- Gradient Lipschitz smoothness of each coordinate `h_j`. -/
  lipschitzGrad : ∀ j : Fin m,
    TauCeti.HasLipschitzGrad (lipConst j) (fun x ↦ H x j) (fun x ↦ gradient (fun y ↦ H y j) x)

/-- **Assumption `(A6)`**: each smooth component `h_j` is convex on `E`. -/
structure HasConvexSmoothPart {E : Type*} [AddCommMonoid E] [SMul ℝ E] {m : ℕ}
    (H : E → Fin m → ℝ) : Prop where
  /-- Each coordinate `x ↦ H x j` is convex on `univ`. -/
  convexOn : ∀ j : Fin m, ConvexOn ℝ univ (fun x ↦ H x j)

namespace HasDiffSmoothPart

section Normed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ} {H : E → Fin m → ℝ}

/-- Differentiability of `h_j` at every point from `HasDiffSmoothPart`. -/
theorem differentiableAt (hH : HasDiffSmoothPart H) (j : Fin m) (x : E) :
    DifferentiableAt ℝ (fun y ↦ H y j) x :=
  (hH.contDiff j).differentiable one_ne_zero x

/-- Continuity of `h_j` from `HasDiffSmoothPart`. -/
theorem continuous (hH : HasDiffSmoothPart H) (j : Fin m) : Continuous (fun x ↦ H x j) :=
  (hH.contDiff j).continuous

end Normed

section Inner
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {m : ℕ}
  {H : E → Fin m → ℝ}

/-- `HasGradientAt` for `h_j` at every point from `HasDiffSmoothPart`. -/
theorem hasGradientAt (hH : HasDiffSmoothPart H) (j : Fin m) (x : E) :
    HasGradientAt (fun y ↦ H y j) (gradient (fun y ↦ H y j) x) x :=
  ((hH.contDiff j).differentiable one_ne_zero x).hasGradientAt

/-- Continuity of `x ↦ gradient (fun y ↦ H y j) x` from `HasDiffSmoothPart`. -/
theorem continuous_gradient (hH : HasDiffSmoothPart H) (j : Fin m) :
    Continuous (fun x ↦ gradient (fun y ↦ H y j) x) := by
  have heq : (fun x ↦ gradient (fun y ↦ H y j) x) =
      (InnerProductSpace.toDual ℝ E).symm ∘ fderiv ℝ (fun y ↦ H y j) := by
    ext x
    simp [gradient]
  rw [heq]
  exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp
    ((hH.contDiff j).continuous_fderiv one_ne_zero)

end Inner

end HasDiffSmoothPart

namespace HasProperConvexLscPart

section General
variable {E : Type*} [AddCommMonoid E] [SMul ℝ E] [TopologicalSpace E] {m : ℕ}
  {G : E → Fin m → EReal}

/-- `G x j ≠ ⊥` for all `x, j` under `HasProperConvexLscPart`. -/
theorem ne_bot (hG : HasProperConvexLscPart G) (x : E) (j : Fin m) : G x j ≠ ⊥ :=
  (hG.properConvexLsc j).ne_bot x

/-- Epigraph convexity of `g_j` under `HasProperConvexLscPart`. -/
theorem convex_epigraph (hG : HasProperConvexLscPart G) (j : Fin m) :
    Convex ℝ {p : E × ℝ | G p.1 j ≤ p.2} :=
  (hG.properConvexLsc j).convex_epigraph

/-- Lower semicontinuity of `g_j` under `HasProperConvexLscPart`. -/
theorem lowerSemicontinuous (hG : HasProperConvexLscPart G) (j : Fin m) :
    LowerSemicontinuous (fun x ↦ G x j) :=
  (hG.properConvexLsc j).lowerSemicontinuous

/-- Convexity of `vecEffDom G` under `HasProperConvexLscPart`. -/
theorem convex_vecEffDom (hG : HasProperConvexLscPart G) : Convex ℝ (vecEffDom G) := by
  intro x hx y hy a b ha hb hab i
  exact TauCeti.convex_setOf_ne_top (f := fun z ↦ G z i) (hG.convex_epigraph i)
    (hx i) (hy i) ha hb hab

/-- Convexity of `x ↦ (G x j).toReal` on `vecEffDom G` under `HasProperConvexLscPart`. -/
theorem convexOn_toReal (hG : HasProperConvexLscPart G) (j : Fin m) :
    ConvexOn ℝ (vecEffDom G) (fun x ↦ (G x j).toReal) :=
  (hG.properConvexLsc j).convexOn_toReal.subset (fun _ hx ↦ hx j) hG.convex_vecEffDom

/-- Lower semicontinuity of `x ↦ (G x j).toReal` on `vecEffDom G`. -/
theorem lowerSemicontinuousOn_toReal (hG : HasProperConvexLscPart G) (j : Fin m) :
    LowerSemicontinuousOn (fun x ↦ (G x j).toReal) (vecEffDom G) :=
  (hG.properConvexLsc j).lowerSemicontinuousOn_toReal.mono (fun _ hx ↦ hx j)

end General

section CompositeConvex
variable {E : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E] {m : ℕ}
  {H : E → Fin m → ℝ} {G : E → Fin m → EReal}

/-- `compositeObjVec H G` is coordinatewise convex on `vecEffDom G` under `(A2)` and `(A6)`. -/
theorem convexOn_compositeObjVec
    (hG : HasProperConvexLscPart G) (hHconv : HasConvexSmoothPart H)
    (hDom_conv : Convex ℝ (vecEffDom G)) (j : Fin m) :
    ConvexOn ℝ (vecEffDom G) (fun x ↦ compositeObjVec H G x j) :=
  ((hHconv.convexOn j).subset (subset_univ _) hDom_conv).add
    ((hG.properConvexLsc j).convexOn_toReal.subset (fun _ hx ↦ hx j) hDom_conv)

/-- Under `(A2)`, `erealCompositeObjVec H G` is coordinatewise convex in epigraph form when `(A6)`
holds. -/
theorem convex_epigraph_erealCompositeObjVec
    (hG : HasProperConvexLscPart G) (hHconv : HasConvexSmoothPart H) (j : Fin m) :
    Convex ℝ {p : E × ℝ | erealCompositeObjVec H G p.1 j ≤ p.2} := by
  intro p hp q hq a b ha hb hab
  simp only [mem_ofPred_eq, erealCompositeObjVec_apply] at hp hq ⊢
  have hp_top : G p.1 j ≠ ⊤ := by
    intro htop
    rw [htop, EReal.coe_add_top, top_le_iff] at hp
    exact (EReal.coe_ne_top p.2) hp
  have hq_top : G q.1 j ≠ ⊤ := by
    intro htop
    rw [htop, EReal.coe_add_top, top_le_iff] at hq
    exact (EReal.coe_ne_top q.2) hq
  have hp_le : H p.1 j + (G p.1 j).toReal ≤ p.2 := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_toReal hp_top (hG.ne_bot p.1 j)]
    exact hp
  have hq_le : H q.1 j + (G q.1 j).toReal ≤ q.2 := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_toReal hq_top (hG.ne_bot q.1 j)]
    exact hq
  have hg_conv := TauCeti.le_coe_of_convex_epigraph (f := fun z ↦ G z j) (hG.convex_epigraph j)
    hp_top hq_top ha hb hab
  have hh_conv : H (a • p.1 + b • q.1) j ≤ a * H p.1 j + b * H q.1 j :=
    (hHconv.convexOn j).2 (mem_univ p.1) (mem_univ q.1) ha hb hab
  have hcomb : ((H (a • p.1 + b • q.1) j : ℝ) : EReal) + G (a • p.1 + b • q.1) j ≤
      ((a * p.2 + b * q.2 : ℝ) : EReal) := by
    calc
      ((H (a • p.1 + b • q.1) j : ℝ) : EReal) + G (a • p.1 + b • q.1) j
          ≤ ((a * H p.1 j + b * H q.1 j : ℝ) : EReal) +
              ((a * (G p.1 j).toReal + b * (G q.1 j).toReal : ℝ) : EReal) :=
        add_le_add (EReal.coe_le_coe_iff.2 hh_conv) hg_conv
      _ = ((a * (H p.1 j + (G p.1 j).toReal) + b * (H q.1 j + (G q.1 j).toReal) : ℝ) : EReal) := by
        rw [← EReal.coe_add]
        congr 1
        ring
      _ ≤ ((a * p.2 + b * q.2 : ℝ) : EReal) := by
        exact_mod_cast add_le_add (mul_le_mul_of_nonneg_left hp_le ha)
          (mul_le_mul_of_nonneg_left hq_le hb)
  simpa only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] using hcomb

end CompositeConvex

end HasProperConvexLscPart

/-- `L_G := max_{j} L_{g_j} > 0` from `(eq:lm)`. -/
def maxLipNonSmooth {E : Type*} [PseudoMetricSpace E] {m : ℕ} [NeZero m]
    {G : E → Fin m → EReal} (hLip : HasLipschitzPart G) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty hLip.lg

/-- Definitional formula for `maxLipNonSmooth`. -/
theorem maxLipNonSmooth_def {E : Type*} [PseudoMetricSpace E] {m : ℕ} [NeZero m]
    {G : E → Fin m → EReal} (hLip : HasLipschitzPart G) :
    maxLipNonSmooth hLip = Finset.univ.sup' Finset.univ_nonempty hLip.lg := rfl

/-- Positivity of `maxLipNonSmooth`. -/
theorem maxLipNonSmooth_pos {E : Type*} [PseudoMetricSpace E] {m : ℕ} [NeZero m]
    {G : E → Fin m → EReal} (hLip : HasLipschitzPart G) : 0 < maxLipNonSmooth hLip :=
  lt_of_lt_of_le (hLip.lg_pos 0) (Finset.le_sup' hLip.lg (Finset.mem_univ (0 : Fin m)))

/-- Uniform Lipschitz bound on `(G · j).toReal` over `vecEffDom G` using `maxLipNonSmooth`. -/
theorem abs_toReal_sub_le_maxLipNonSmooth {E : Type*} [PseudoMetricSpace E] {m : ℕ} [NeZero m]
    {G : E → Fin m → EReal} (hLip : HasLipschitzPart G) (j : Fin m)
    {x y : E} (hx : x ∈ vecEffDom G) (hy : y ∈ vecEffDom G) :
    |(G x j).toReal - (G y j).toReal| ≤ maxLipNonSmooth hLip * dist x y :=
  (hLip.lip j x (hx j) y (hy j)).trans
    (mul_le_mul_of_nonneg_right (Finset.le_sup' hLip.lg (Finset.mem_univ j)) dist_nonneg)

/-- `L := max_{j} L_j > 0` from `(A5)`. -/
def maxLipGrad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {m : ℕ} [NeZero m] {H : E → Fin m → ℝ} (hLip : HasLipschitzGradPart H) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty hLip.lipConst

/-- Definitional formula for `maxLipGrad`. -/
theorem maxLipGrad_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {m : ℕ} [NeZero m] {H : E → Fin m → ℝ} (hLip : HasLipschitzGradPart H) :
    maxLipGrad hLip = Finset.univ.sup' Finset.univ_nonempty hLip.lipConst := rfl

/-- Positivity of `maxLipGrad`. -/
theorem maxLipGrad_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {m : ℕ} [NeZero m] {H : E → Fin m → ℝ} (hLip : HasLipschitzGradPart H) :
    0 < maxLipGrad hLip :=
  lt_of_lt_of_le (hLip.lipConst_pos 0)
    (Finset.le_sup' hLip.lipConst (Finset.mem_univ (0 : Fin m)))

/-- `h_j` is `maxLipGrad`-smooth for every coordinate `j`. -/
theorem hasLipschitzGrad_maxLipGrad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {m : ℕ} [NeZero m] {H : E → Fin m → ℝ} (hLip : HasLipschitzGradPart H)
    (j : Fin m) :
    TauCeti.HasLipschitzGrad (maxLipGrad hLip) (fun x ↦ H x j)
      (fun x ↦ gradient (fun y ↦ H y j) x) :=
  (hLip.lipschitzGrad j).mono (Finset.le_sup' hLip.lipConst (Finset.mem_univ j))

/-- A uniform diameter upper bound `Ω > 0` satisfies `Metric.diam (vecEffDom G) ≤ Ω` and
`0 < Ω` as in `(eq:diam)`. -/
structure DiamBound {E : Type*} [PseudoMetricSpace E] {m : ℕ} (G : E → Fin m → EReal)
    (Ω : ℝ) : Prop where
  /-- Strict positivity `0 < Ω`. -/
  pos : 0 < Ω
  /-- Diameter upper bound `diam (vecEffDom G) ≤ Ω`. -/
  diam_le : Metric.diam (vecEffDom G) ≤ Ω

/-- Under `(A3)` (or on any pseudometric space), there exists a positive diameter upper bound
`Ω > 0` satisfying `DiamBound G Ω`. -/
theorem exists_diamBound {E : Type*} [PseudoMetricSpace E] {m : ℕ} (G : E → Fin m → EReal) :
    ∃ Ω : ℝ, DiamBound G Ω :=
  ⟨Metric.diam (vecEffDom G) + 1, by positivity [Metric.diam_nonneg (s := vecEffDom G)],
    by linarith⟩

/-- Under `(A3)` and `DiamBound G Ω`, `dist x y ≤ Ω` for all `x, y ∈ vecEffDom G`. -/
theorem DiamBound.dist_le {E : Type*} [PseudoMetricSpace E] {m : ℕ} {G : E → Fin m → EReal}
    {Ω : ℝ} (hΩ : DiamBound G Ω) (hc : IsCompact (vecEffDom G)) {x y : E}
    (hx : x ∈ vecEffDom G) (hy : y ∈ vecEffDom G) : dist x y ≤ Ω :=
  (Metric.dist_le_diam_of_mem hc.isBounded hx hy).trans hΩ.diam_le

/-- `ρ := sup {‖∇h_j x‖ | x ∈ dom(G), j ∈ J}` from `(eq:omegarho)`. -/
def gradSupNorm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {m : ℕ} (H : E → Fin m → ℝ) (G : E → Fin m → EReal) : ℝ :=
  sSup {r : ℝ | ∃ x ∈ vecEffDom G, ∃ j : Fin m, r = ‖gradient (fun y ↦ H y j) x‖}

/-- Definitional formula for `gradSupNorm`. -/
theorem gradSupNorm_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {m : ℕ} (H : E → Fin m → ℝ) (G : E → Fin m → EReal) :
    gradSupNorm H G =
      sSup {r : ℝ | ∃ x ∈ vecEffDom G, ∃ j : Fin m, r = ‖gradient (fun y ↦ H y j) x‖} := rfl

/-- On `(A1)` and `(A3)`, `gradSupNorm H G` is bounded below by `0` and upper-bounds every
`‖∇h_j x‖` for `x ∈ vecEffDom G`. -/
theorem norm_gradient_le_gradSupNorm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {m : ℕ} [NeZero m] {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    (hH : HasDiffSmoothPart H) (hDom : HasConvexCompactDom G) {x : E} (hx : x ∈ vecEffDom G)
    (j : Fin m) : ‖gradient (fun y ↦ H y j) x‖ ≤ gradSupNorm H G := by
  have hbdd_i : ∀ i : Fin m, BddAbove ((fun y ↦ ‖gradient (fun z ↦ H z i) y‖) '' vecEffDom G) :=
    fun i ↦ (hDom.compact.image (hH.continuous_gradient i).norm).bddAbove
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦
    sSup ((fun y ↦ ‖gradient (fun z ↦ H z i) y‖) '' vecEffDom G)
  have hbdd : BddAbove
      {r : ℝ | ∃ y ∈ vecEffDom G, ∃ i : Fin m, r = ‖gradient (fun z ↦ H z i) y‖} := by
    refine ⟨M, ?_⟩
    rintro r ⟨y, hy, i, rfl⟩
    exact (le_csSup (hbdd_i i) ⟨y, hy, rfl⟩).trans
      (Finset.le_sup' (f := fun k ↦ sSup ((fun z ↦ ‖gradient (fun w ↦ H w k) z‖) '' vecEffDom G))
        (Finset.mem_univ i))
  exact le_csSup hbdd ⟨x, hx, j, rfl⟩

/-- Nonnegativity of `gradSupNorm H G` under `(A1)`, `(A3)` with `[NeZero m]`. -/
theorem gradSupNorm_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {m : ℕ} [NeZero m] {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    (hH : HasDiffSmoothPart H) (hDom : HasConvexCompactDom G) : 0 ≤ gradSupNorm H G := by
  obtain ⟨x, hx⟩ := hDom.nonempty
  exact (norm_nonneg _).trans (norm_gradient_le_gradSupNorm hH hDom hx 0)

end Assumptions

/-! ### The gap subproblem and gap function (Subsection 3.1) -/

section GapFunction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {m : ℕ} [NeZero m]

/-- The objective of the conditional-gradient subproblem `(sb.prob.solu1)` at `x ∈ dom(G)`:
`u ↦ max_{j ∈ J} (g_j(u) - g_j(x) + ⟪∇h_j(x), u - x⟫)` for `u ∈ dom(G)`. -/
def gapSubObj (H : E → Fin m → ℝ) (G : E → Fin m → EReal) (x u : E) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    fun j ↦ (G u j).toReal - (G x j).toReal + ⟪gradient (fun y ↦ H y j) x, u - x⟫

/-- Definitional formula for `gapSubObj`. -/
theorem gapSubObj_def (H : E → Fin m → ℝ) (G : E → Fin m → EReal) (x u : E) :
    gapSubObj H G x u = Finset.univ.sup' Finset.univ_nonempty
      fun j ↦ (G u j).toReal - (G x j).toReal + ⟪gradient (fun y ↦ H y j) x, u - x⟫ := rfl

/-- Evaluation of `gapSubObj` at `u = x` is `0`. -/
@[simp, grind =]
theorem gapSubObj_self (H : E → Fin m → ℝ) (G : E → Fin m → EReal) (x : E) :
    gapSubObj H G x x = 0 := by
  simp [gapSubObj_def]

/-- Characterization of `gapSubObj H G x u ≤ τ` coordinatewise. -/
theorem gapSubObj_le_iff {H : E → Fin m → ℝ} {G : E → Fin m → EReal} {x u : E} {τ : ℝ} :
    gapSubObj H G x u ≤ τ ↔
      ∀ j : Fin m, (G u j).toReal - (G x j).toReal + ⟪gradient (fun y ↦ H y j) x, u - x⟫ ≤ τ :=
  by simp [gapSubObj_def]

/-- Lower bound on `gapSubObj H G x u` by each coordinate `j`. -/
theorem le_gapSubObj (H : E → Fin m → ℝ) (G : E → Fin m → EReal) (x u : E) (j : Fin m) :
    (G u j).toReal - (G x j).toReal + ⟪gradient (fun y ↦ H y j) x, u - x⟫ ≤
      gapSubObj H G x u :=
  Finset.le_sup' (f := fun i ↦ (G u i).toReal - (G x i).toReal +
    ⟪gradient (fun y ↦ H y i) x, u - x⟫) (Finset.mem_univ j)

private lemma lowerSemicontinuousOn_sup' {α : Type*} [TopologicalSpace α] {ι : Type*}
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (D : Set α)
    (hf : ∀ i ∈ s, LowerSemicontinuousOn (f i) D) :
    LowerSemicontinuousOn (fun x ↦ s.sup' hs (fun i ↦ f i x)) D := by
  intro x hx y hy
  change s.sup' hs (fun i ↦ f i x) > y at hy
  obtain ⟨i, hi, hyi⟩ := (Finset.lt_sup'_iff hs).1 hy
  have hi_lsc : ∀ᶠ z in 𝓝[D] x, y < f i z := hf i hi x hx y hyi
  filter_upwards [hi_lsc] with z hzi
  exact hzi.trans_le (Finset.le_sup' (fun k ↦ f k z) hi)

/-- Lower semicontinuity of `u ↦ gapSubObj H G x u` on `vecEffDom G` under `(A2)`. -/
theorem lowerSemicontinuousOn_gapSubObj {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    (hG : HasProperConvexLscPart G) (x : E) :
    LowerSemicontinuousOn (gapSubObj H G x) (vecEffDom G) := by
  refine lowerSemicontinuousOn_sup' Finset.univ Finset.univ_nonempty _ _ fun j _ ↦ ?_
  have hg_lsc : LowerSemicontinuousOn (fun u ↦ (G u j).toReal) (vecEffDom G) :=
    hG.lowerSemicontinuousOn_toReal j
  have hlin_cont : Continuous (fun u : E ↦ -(G x j).toReal +
      ⟪gradient (fun y ↦ H y j) x, u - x⟫) :=
    continuous_const.add (continuous_const.inner (continuous_id.sub continuous_const))
  have heq : (fun u ↦ (G u j).toReal - (G x j).toReal + ⟪gradient (fun y ↦ H y j) x, u - x⟫) =
      fun u ↦ (G u j).toReal + (-(G x j).toReal + ⟪gradient (fun y ↦ H y j) x, u - x⟫) := by
    ext u
    ring
  rw [heq]
  exact hg_lsc.add hlin_cont.continuousOn.lowerSemicontinuousOn

/-- **Existence of a subproblem minimizer** (`cnd.subp`): under `(A2)` and `(A3)`, `gapSubObj H G x`
attains its minimum on `vecEffDom G`. -/
theorem exists_gapMinimizer (H : E → Fin m → ℝ) {G : E → Fin m → EReal}
    (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G) (x : E) :
    ∃ p ∈ vecEffDom G, IsMinOn (gapSubObj H G x) (vecEffDom G) p :=
  (lowerSemicontinuousOn_gapSubObj hG x).exists_isMinOn hDom.nonempty hDom.compact

/-- Canonical selector `p(x) ∈ dom(G)` solving `(cnd.subp)`. -/
def gapMinimizer (H : E → Fin m → ℝ) {G : E → Fin m → EReal}
    (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G) (x : E) : E :=
  Classical.choose (exists_gapMinimizer H hG hDom x)

/-- Membership specification `gapMinimizer H hG hDom x ∈ vecEffDom G`. -/
theorem gapMinimizer_mem {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G) (x : E) :
    gapMinimizer H hG hDom x ∈ vecEffDom G :=
  (Classical.choose_spec (exists_gapMinimizer H hG hDom x)).1

/-- Optimality specification for `gapMinimizer` on `vecEffDom G`. -/
theorem isMinOn_gapMinimizer {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G) (x : E) :
    IsMinOn (gapSubObj H G x) (vecEffDom G) (gapMinimizer H hG hDom x) :=
  (Classical.choose_spec (exists_gapMinimizer H hG hDom x)).2

/-- Search direction `d(x) := p(x) - x` from `\label{eq:sdir}`. -/
def gapDir (H : E → Fin m → ℝ) {G : E → Fin m → EReal}
    (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G) (x : E) : E :=
  gapMinimizer H hG hDom x - x

/-- Definitional formula for `gapDir`. -/
theorem gapDir_def (H : E → Fin m → ℝ) {G : E → Fin m → EReal}
    (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G) (x : E) :
    gapDir H hG hDom x = gapMinimizer H hG hDom x - x := rfl

/-- The **gap function** `θ(x) := inf_{u ∈ dom(G)} gapSubObj H G x u` from `(eq:gapFunc)`. -/
def gapFun (H : E → Fin m → ℝ) (G : E → Fin m → EReal) (x : E) : ℝ :=
  sInf (gapSubObj H G x '' vecEffDom G)

/-- Definitional formula for `gapFun`. -/
theorem gapFun_def (H : E → Fin m → ℝ) (G : E → Fin m → EReal) (x : E) :
    gapFun H G x = sInf (gapSubObj H G x '' vecEffDom G) := rfl

/-- For any `u ∈ vecEffDom G`, `gapFun H G x ≤ gapSubObj H G x u`. -/
theorem gapFun_le_gapSubObj {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G) (x : E)
    {u : E} (hu : u ∈ vecEffDom G) :
    gapFun H G x ≤ gapSubObj H G x u := by
  obtain ⟨p, _, hp_min⟩ := exists_gapMinimizer H hG hDom x
  have hbdd : BddBelow (gapSubObj H G x '' vecEffDom G) :=
    ⟨gapSubObj H G x p, fun _ ⟨v, hv, hveq⟩ ↦ hveq ▸ hp_min hv⟩
  exact csInf_le hbdd ⟨u, hu, rfl⟩

/-- Realization of `gapFun H G x` by any minimizer `p ∈ vecEffDom G` of `gapSubObj H G x`. -/
theorem gapFun_eq_of_isMinOn {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    {x p : E} (hp : p ∈ vecEffDom G) (hp_min : IsMinOn (gapSubObj H G x) (vecEffDom G) p) :
    gapFun H G x = gapSubObj H G x p := by
  have hne : (gapSubObj H G x '' vecEffDom G).Nonempty :=
    ⟨gapSubObj H G x p, p, hp, rfl⟩
  have hbdd : BddBelow (gapSubObj H G x '' vecEffDom G) :=
    ⟨gapSubObj H G x p, fun _ ⟨v, hv, hveq⟩ ↦ hveq ▸ hp_min hv⟩
  exact le_antisymm (csInf_le hbdd ⟨p, hp, rfl⟩)
    (le_csInf hne fun _ ⟨v, hv, hveq⟩ ↦ hveq ▸ hp_min hv)

/-- Formula `\label{eq:OptVal}`: `θ(x) = gapSubObj H G x (p(x))`. -/
theorem gapFun_eq_gapSubObj_gapMinimizer {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G) (x : E) :
    gapFun H G x = gapSubObj H G x (gapMinimizer H hG hDom x) :=
  gapFun_eq_of_isMinOn (gapMinimizer_mem hG hDom x) (isMinOn_gapMinimizer hG hDom x)

/-- At `gapMinimizer`, every coordinate `j` of the linearized objective is bounded above by
`gapFun H G x`. -/
theorem coord_le_gapFun_gapMinimizer {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G) (x : E) (j : Fin m) :
    (G (gapMinimizer H hG hDom x) j).toReal - (G x j).toReal +
      ⟪gradient (fun y ↦ H y j) x, gapDir H hG hDom x⟫ ≤ gapFun H G x := by
  rw [gapFun_eq_gapSubObj_gapMinimizer hG hDom x, gapDir_def]
  exact le_gapSubObj H G x (gapMinimizer H hG hDom x) j

/-- **Lemma 5(i)**: `θ(x) ≤ 0` for all `x ∈ dom(G)`. -/
theorem gapFun_nonpos {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G) {x : E}
    (hx : x ∈ vecEffDom G) : gapFun H G x ≤ 0 := by
  simpa using gapFun_le_gapSubObj hG hDom x hx

/-- Whenever `θ(x) < 0` on `x ∈ dom(G)`, the search direction `gapDir H hG hDom x ≠ 0`. -/
theorem gapDir_ne_zero_of_gapFun_lt_zero {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G) {x : E}
    (hθ : gapFun H G x < 0) : gapDir H hG hDom x ≠ 0 := by
  intro hd
  rw [gapFun_eq_gapSubObj_gapMinimizer hG hDom x] at hθ
  have hp : gapMinimizer H hG hDom x = x := sub_eq_zero.1 hd
  rw [hp, gapSubObj_self] at hθ
  exact lt_irrefl 0 hθ

/-- **Lemma 5(ii)**: for `x ∈ dom(G)` under `(A1)`–`(A3)`,
`θ(x) = 0` if and only if `x` is a Pareto critical point of `erealCompositeObjVec H G`. -/
theorem gapFun_eq_zero_iff_isParetoCritical {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    (hH : HasDiffSmoothPart H) (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G)
    {x : E} (hx : x ∈ vecEffDom G) :
    gapFun H G x = 0 ↔ IsParetoCritical (erealCompositeObjVec H G) x := by
  have hx_f : x ∈ vecEffDom (erealCompositeObjVec H G) := by
    simpa [vecEffDom_erealCompositeObjVec] using hx
  have hdd : ∀ (j : Fin m) (d : E),
      erealDirDeriv (fun y ↦ erealCompositeObjVec H G y j) x d =
        ((⟪gradient (fun y ↦ H y j) x, d⟫ : ℝ) : EReal) +
          erealDirDeriv (fun y ↦ G y j) x d := fun j d ↦ by
    simpa only [erealCompositeObjVec_apply] using
      erealDirDeriv_add_hasGradientAt (hH.hasGradientAt j x) (hG.convex_epigraph j)
        (fun z ↦ hG.ne_bot z j) (hx j) d
  constructor
  · intro hθ
    rw [isParetoCritical_iff]
    refine ⟨hx_f, fun d ↦ ?_⟩
    have hnonneg : ∀ α : ℝ, 0 < α →
        (0 : ℝ) ≤ Finset.univ.sup' Finset.univ_nonempty fun j : Fin m ↦
          if G (x + α • d) j = ⊤ then (1 : ℝ) else
            ((G (x + α • d) j).toReal - (G x j).toReal) / α +
              ⟪gradient (fun y ↦ H y j) x, d⟫ := by
      intro α hα
      by_cases hdom : x + α • d ∈ vecEffDom G
      · have hle : 0 ≤ gapSubObj H G x (x + α • d) := by
          rw [← hθ]
          exact gapFun_le_gapSubObj hG hDom x hdom
        obtain ⟨j, _, hj⟩ := (Finset.le_sup'_iff Finset.univ_nonempty).1 hle
        refine (Finset.le_sup'_iff Finset.univ_nonempty).2 ⟨j, Finset.mem_univ j, ?_⟩
        rw [ite_eq_right_iff.2 fun h ↦ absurd h (hdom j)]
        have hj' : 0 ≤ ((G (x + α • d) j).toReal - (G x j).toReal) +
            α * ⟪gradient (fun y ↦ H y j) x, d⟫ := by
          simpa [add_sub_cancel_left, inner_smul_right] using hj
        have hdiv : 0 ≤ (((G (x + α • d) j).toReal - (G x j).toReal) +
            α * ⟪gradient (fun y ↦ H y j) x, d⟫) / α := div_nonneg hj' hα.le
        rwa [add_div, mul_div_cancel_left₀ _ hα.ne'] at hdiv
      · simp only [vecEffDom_def, mem_ofPred_eq, not_forall, not_ne_iff] at hdom
        obtain ⟨j, hj⟩ := hdom
        refine (Finset.le_sup'_iff Finset.univ_nonempty).2 ⟨j, Finset.mem_univ j, ?_⟩
        rw [ite_eq_left_iff.2 fun h ↦ absurd hj h]
        norm_num
    by_contra hnot
    push Not at hnot
    have hlt_ereal : ∀ j : Fin m,
        erealDirDeriv (fun y ↦ erealCompositeObjVec H G y j) x d < 0 := hnot
    have hev : ∀ j : Fin m, ∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ),
        ((α⁻¹ : ℝ) : EReal) * (G (x + α • d) j - G x j) +
          ((⟪gradient (fun y ↦ H y j) x, d⟫ : ℝ) : EReal) < 0 := by
      intro j
      let c : ℝ := ⟪gradient (fun y ↦ H y j) x, d⟫
      have hsec := tendsto_secant_erealDirDeriv (ψ := fun y ↦ G y j) (hG.convex_epigraph j)
        (fun z ↦ hG.ne_bot z j) (hx j) (d := d)
      have hcont : ContinuousAt (fun p : EReal × EReal ↦ p.1 + p.2)
          ((c : EReal), erealDirDeriv (fun y ↦ G y j) x d) :=
        EReal.continuousAt_add (Or.inl (EReal.coe_ne_top c)) (Or.inl (EReal.coe_ne_bot c))
      have hlim : Tendsto (fun α : ℝ ↦ (c : EReal) +
            ((α⁻¹ : ℝ) : EReal) * (G (x + α • d) j - G x j))
          (𝓝[>] (0 : ℝ)) (𝓝 ((c : EReal) + erealDirDeriv (fun y ↦ G y j) x d)) :=
        hcont.tendsto.comp (tendsto_const_nhds.prodMk_nhds hsec)
      have hlt_j : (c : EReal) + erealDirDeriv (fun y ↦ G y j) x d < 0 := by
        dsimp only [c]
        rw [← hdd j d]
        exact hlt_ereal j
      have h_ev := hlim.eventually (Iio_mem_nhds hlt_j)
      filter_upwards [h_ev] with α hα
      rwa [add_comm]
    have hev_all : ∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ), ∀ j : Fin m,
        ((α⁻¹ : ℝ) : EReal) * (G (x + α • d) j - G x j) +
          ((⟪gradient (fun y ↦ H y j) x, d⟫ : ℝ) : EReal) < 0 :=
      eventually_all.2 hev
    obtain ⟨α, ⟨hα_all, hα_pos⟩⟩ := (hev_all.and self_mem_nhdsWithin).exists
    have hneg_all : ∀ j : Fin m,
        (if G (x + α • d) j = ⊤ then (1 : ℝ) else
          ((G (x + α • d) j).toReal - (G x j).toReal) / α +
            ⟪gradient (fun y ↦ H y j) x, d⟫) < 0 := by
      intro j
      have hj := hα_all j
      have hαp : (0 : ℝ) < α := hα_pos
      by_cases htop : G (x + α • d) j = ⊤
      · exfalso
        have hpos_inv : (0 : EReal) < ((α⁻¹ : ℝ) : EReal) := by exact_mod_cast inv_pos.2 hαp
        have hsub_top : G (x + α • d) j - G x j = ⊤ := by
          rw [htop, ← EReal.coe_toReal (hx j) (hG.ne_bot x j)]
          exact EReal.top_sub_coe _
        rw [hsub_top, EReal.mul_top_of_pos hpos_inv, EReal.top_add_coe] at hj
        exact not_top_lt hj
      · rw [ite_eq_right_iff.2 fun h ↦ absurd h htop]
        rw [← EReal.coe_toReal htop (hG.ne_bot _ j),
          ← EReal.coe_toReal (hx j) (hG.ne_bot x j), ← EReal.coe_sub, ← EReal.coe_mul,
          ← EReal.coe_add, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hj
        simpa [div_eq_inv_mul] using hj
    have hsup_neg := (Finset.sup'_lt_iff Finset.univ_nonempty).2 fun j _ ↦ hneg_all j
    exact not_le_of_gt hsup_neg (hnonneg α hα_pos)
  · intro hcrit
    refine le_antisymm (gapFun_nonpos hG hDom hx) ?_
    rw [gapFun_eq_gapSubObj_gapMinimizer hG hDom x]
    obtain ⟨j, hj⟩ := hcrit.2 (gapDir H hG hDom x)
    rw [hdd j (gapDir H hG hDom x)] at hj
    have hmono := erealDirDeriv_le_sub_of_convex (hG.convex_epigraph j)
      (fun z ↦ hG.ne_bot z j) (hx j) (d := gapDir H hG hDom x)
    have hsub_d : x + gapDir H hG hDom x = gapMinimizer H hG hDom x := by
      simp [gapDir_def]
    rw [hsub_d] at hmono
    have hp_mem : gapMinimizer H hG hDom x ∈ vecEffDom G := gapMinimizer_mem hG hDom x
    have hj_le : (0 : EReal) ≤
        ((⟪gradient (fun y ↦ H y j) x, gapDir H hG hDom x⟫ : ℝ) : EReal) +
          (G (gapMinimizer H hG hDom x) j - G x j) :=
      hj.trans (add_le_add le_rfl hmono)
    rw [← EReal.coe_toReal (hp_mem j) (hG.ne_bot _ j),
      ← EReal.coe_toReal (hx j) (hG.ne_bot x j), ← EReal.coe_sub, ← EReal.coe_add] at hj_le
    have hj_real : 0 ≤ (G (gapMinimizer H hG hDom x) j).toReal - (G x j).toReal +
        ⟪gradient (fun y ↦ H y j) x, gapDir H hG hDom x⟫ := by
      have : (0 : ℝ) ≤ ⟪gradient (fun y ↦ H y j) x, gapDir H hG hDom x⟫ +
          ((G (gapMinimizer H hG hDom x) j).toReal - (G x j).toReal) := by
        exact_mod_cast hj_le
      linarith
    rw [gapDir_def] at hj_real
    exact hj_real.trans (le_gapSubObj H G x (gapMinimizer H hG hDom x) j)

/-- **Lemma 5(iii)**: `gapFun H G` is upper semicontinuous on
`vecEffDom G` under `(A1)`–`(A3)`. -/
theorem upperSemicontinuousOn_gapFun {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    (hH : HasDiffSmoothPart H) (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G) :
    UpperSemicontinuousOn (gapFun H G) (vecEffDom G) := by
  intro x _ y hy
  change gapFun H G x < y at hy
  let p := gapMinimizer H hG hDom x
  have hp_mem : p ∈ vecEffDom G := gapMinimizer_mem hG hDom x
  have hθ_eq : gapFun H G x = gapSubObj H G x p := gapFun_eq_gapSubObj_gapMinimizer hG hDom x
  have hmax_lt : ∀ j : Fin m,
      (G p j).toReal - (G x j).toReal + ⟪gradient (fun z ↦ H z j) x, p - x⟫ < y := by
    intro j
    exact (le_gapSubObj H G x p j).trans_lt (hθ_eq ▸ hy)
  have hev_j : ∀ j : Fin m, ∀ᶠ z in 𝓝[vecEffDom G] x,
      (G p j).toReal - (G z j).toReal + ⟪gradient (fun w ↦ H w j) z, p - z⟫ < y := by
    intro j
    have hupper_neg : UpperSemicontinuousWithinAt (fun z ↦ -(G z j).toReal) (vecEffDom G) x :=
      (hG.lowerSemicontinuousOn_toReal j).neg x (by assumption)
    have hcont : ContinuousWithinAt
        (fun z ↦ (G p j).toReal + ⟪gradient (fun w ↦ H w j) z, p - z⟫) (vecEffDom G) x :=
      (continuous_const.add ((hH.continuous_gradient j).inner
        (continuous_const.sub continuous_id))).continuousWithinAt
    have hupper_sum : UpperSemicontinuousWithinAt
        (fun z ↦ -(G z j).toReal + ((G p j).toReal + ⟪gradient (fun w ↦ H w j) z, p - z⟫))
        (vecEffDom G) x :=
      hupper_neg.add hcont.upperSemicontinuousWithinAt
    have hlt_sum :
        -(G x j).toReal + ((G p j).toReal + ⟪gradient (fun w ↦ H w j) x, p - x⟫) < y := by
      linarith [hmax_lt j]
    filter_upwards [hupper_sum y hlt_sum] with z hz
    linarith
  filter_upwards [eventually_all.2 hev_j, self_mem_nhdsWithin] with z hz hzx
  have hsub_lt : gapSubObj H G z p < y :=
    (Finset.sup'_lt_iff Finset.univ_nonempty).2 fun j _ ↦ hz j
  exact (gapFun_le_gapSubObj hG hDom z hp_mem).trans_lt hsub_lt

/-! ### Composite smoothness descent lemma (Lemma 6) -/

/-- **Lemma 6** in real representative form on `vecEffDom G`:
under `(A2)`, `(A3)`, `(A5)`, for `x ∈ dom(G)` and `λ ∈ [0, 1]`,
`f_j(x + λ(p(x) - x)) ≤ f_j(x) + λ θ(x) + (L / 2) ‖p(x) - x‖^2 λ^2` for all `j`. -/
theorem compositeObjVec_step_le {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G)
    (hLip : HasLipschitzGradPart H) {x : E} (hx : x ∈ vecEffDom G) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (j : Fin m) :
    compositeObjVec H G (x + lam • gapDir H hG hDom x) j ≤
      compositeObjVec H G x j + lam * gapFun H G x +
        (maxLipGrad hLip / 2) * ‖gapDir H hG hDom x‖ ^ 2 * lam ^ 2 := by
  let p := gapMinimizer H hG hDom x
  let d := gapDir H hG hDom x
  have hp : p ∈ vecEffDom G := gapMinimizer_mem hG hDom x
  have hpt : x + lam • d = (1 - lam) • x + lam • p := by
    dsimp only [d, p, gapDir_def]
    rw [smul_sub, sub_smul, one_smul]
    abel
  have hg_conv :
      (G (x + lam • d) j).toReal ≤ (1 - lam) * (G x j).toReal + lam * (G p j).toReal := by
    rw [hpt]
    simpa [smul_eq_mul] using (hG.convexOn_toReal j).2 hx hp (sub_nonneg.2 hlam1) hlam0
      (sub_add_cancel 1 lam)
  have hh_lip := (hasLipschitzGrad_maxLipGrad hLip j).apply_le_add_inner_add_div_norm_sq x
    (x + lam • d)
  rw [add_sub_cancel_left] at hh_lip
  have htheta_j := coord_le_gapFun_gapMinimizer hG hDom (H := H) x j
  have hh_bound : H (x + lam • d) j ≤ H x j + lam * ⟪gradient (fun y ↦ H y j) x, d⟫ +
      (maxLipGrad hLip / 2) * ‖d‖ ^ 2 * lam ^ 2 := by
    have hnorm : maxLipGrad hLip / 2 * ‖lam • d‖ ^ 2 =
        maxLipGrad hLip / 2 * ‖d‖ ^ 2 * lam ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg hlam0, mul_pow]
      ring
    have hinner : ⟪gradient (fun y ↦ H y j) x, lam • d⟫ =
        lam * ⟪gradient (fun y ↦ H y j) x, d⟫ := inner_smul_right _ _ _
    linarith
  have hcomp_le : compositeObjVec H G (x + lam • d) j ≤ compositeObjVec H G x j +
      lam * ((G p j).toReal - (G x j).toReal + ⟪gradient (fun y ↦ H y j) x, d⟫) +
        (maxLipGrad hLip / 2) * ‖d‖ ^ 2 * lam ^ 2 := by
    simp only [compositeObjVec_apply]
    linarith
  have hmul_theta : lam * ((G p j).toReal - (G x j).toReal +
      ⟪gradient (fun y ↦ H y j) x, d⟫) ≤ lam * gapFun H G x :=
    mul_le_mul_of_nonneg_left htheta_j hlam0
  linarith

/-- **Lemma 6** in extended-real orthant form:
`F(x + λ d(x)) ⪯ F(x) + (λ θ(x) + (L / 2) ‖d(x)‖^2 λ^2) e`. -/
theorem erealCompositeObjVec_step_le {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G)
    (hLip : HasLipschitzGradPart H) {x : E} (hx : x ∈ vecEffDom G) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    erealOrthantLe (erealCompositeObjVec H G (x + lam • gapDir H hG hDom x))
      (fun j ↦ erealCompositeObjVec H G x j +
        ((lam * gapFun H G x +
          (maxLipGrad hLip / 2) * ‖gapDir H hG hDom x‖ ^ 2 * lam ^ 2 : ℝ) : EReal)) := by
  intro j
  have hp : gapMinimizer H hG hDom x ∈ vecEffDom G := gapMinimizer_mem hG hDom x
  have hpt : x + lam • gapDir H hG hDom x =
      (1 - lam) • x + lam • gapMinimizer H hG hDom x := by
    rw [gapDir_def, smul_sub, sub_smul, one_smul]
    abel
  have hnext : x + lam • gapDir H hG hDom x ∈ vecEffDom G := by
    rw [hpt]
    exact hDom.convex hx hp (sub_nonneg.2 hlam1) hlam0 (sub_add_cancel 1 lam)
  dsimp only
  rw [erealCompositeObjVec_eq_coe (H := H) hG.ne_bot hnext j,
    erealCompositeObjVec_eq_coe (H := H) hG.ne_bot hx j, ← EReal.coe_add, EReal.coe_le_coe_iff,
    ← add_assoc]
  exact compositeObjVec_step_le hG hDom hLip hx hlam0 hlam1 j

/-- Equivalence between `gapFun H G x` and the full-space extended-real infimum over `u : E` in
`(eq:gapFunc)`. -/
theorem gapFun_eq_iInf_ereal {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G) {x : E}
    (hx : x ∈ vecEffDom G) :
    (gapFun H G x : EReal) =
      ⨅ u : E, Finset.univ.sup' Finset.univ_nonempty
        (fun j ↦ G u j - G x j + ((⟪gradient (fun y ↦ H y j) x, u - x⟫ : ℝ) : EReal)) := by
  let φ : E → EReal := fun u ↦ Finset.univ.sup' Finset.univ_nonempty
    (fun j ↦ G u j - G x j + ((⟪gradient (fun y ↦ H y j) x, u - x⟫ : ℝ) : EReal))
  change (gapFun H G x : EReal) = ⨅ u : E, φ u
  have hmem_eq : ∀ {u : E}, u ∈ vecEffDom G → φ u = (gapSubObj H G x u : EReal) :=
      fun {u} hu ↦ by
    have hcoord : ∀ j : Fin m,
        G u j - G x j + ((⟪gradient (fun y ↦ H y j) x, u - x⟫ : ℝ) : EReal) =
          (((G u j).toReal - (G x j).toReal +
            ⟪gradient (fun y ↦ H y j) x, u - x⟫ : ℝ) : EReal) := fun j ↦ by
      rw [EReal.coe_add, EReal.coe_sub, EReal.coe_toReal (hu j) (hG.ne_bot u j),
        EReal.coe_toReal (hx j) (hG.ne_bot x j)]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le Finset.univ_nonempty _ fun j hj ↦ ?_
      rw [hcoord j, EReal.coe_le_coe_iff]
      exact le_gapSubObj H G x u j
    · obtain ⟨j0, hj0, hsup⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun j ↦ (G u j).toReal - (G x j).toReal + ⟪gradient (fun y ↦ H y j) x, u - x⟫)
      rw [gapSubObj_def, hsup, ← hcoord j0]
      exact Finset.le_sup' (fun j ↦
        G u j - G x j + ((⟪gradient (fun y ↦ H y j) x, u - x⟫ : ℝ) : EReal)) hj0
  have hnot_mem : ∀ {u : E}, u ∉ vecEffDom G → φ u = ⊤ := fun {u} hu ↦ by
    simp only [vecEffDom_def, mem_ofPred_eq, not_forall, not_ne_iff] at hu
    obtain ⟨j, hj⟩ := hu
    refine top_le_iff.1 (le_trans ?_ (Finset.le_sup' (f := fun i ↦
      G u i - G x i + ((⟪gradient (fun y ↦ H y i) x, u - x⟫ : ℝ) : EReal)) (Finset.mem_univ j)))
    rw [hj, ← EReal.coe_toReal (hx j) (hG.ne_bot x j), EReal.top_sub_coe, EReal.top_add_coe]
  let p := gapMinimizer H hG hDom x
  have hp := gapMinimizer_mem (H := H) hG hDom x
  have hθ_eq := gapFun_eq_gapSubObj_gapMinimizer (H := H) hG hDom x
  refine le_antisymm ?_ ?_
  · refine le_iInf fun u ↦ ?_
    by_cases hu : u ∈ vecEffDom G
    · rw [hmem_eq hu, EReal.coe_le_coe_iff]
      exact gapFun_le_gapSubObj hG hDom x hu
    · rw [hnot_mem hu]
      exact le_top
  · exact (iInf_le φ p).trans_eq (by rw [hmem_eq hp, ← hθ_eq])

end GapFunction

/-! ### Shared objective summaries `(eq:finf)` and lower semicontinuity -/

section ObjectiveSummaries

/-- Each objective coordinate `x ↦ f_j(x)` is lower semicontinuous on `vecEffDom G` under `(A1)`
and `(A2)`. -/
theorem lowerSemicontinuousOn_compositeObjVec {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℕ} {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    (hH : HasDiffSmoothPart H) (hG : HasProperConvexLscPart G) (j : Fin m) :
    LowerSemicontinuousOn (fun x ↦ compositeObjVec H G x j) (vecEffDom G) := by
  have heq : (fun x ↦ compositeObjVec H G x j) = fun x ↦ H x j + (G x j).toReal := by
    ext x
    simp [compositeObjVec_apply]
  rw [heq]
  exact (hH.continuous j).continuousOn.lowerSemicontinuousOn.add (hG.lowerSemicontinuousOn_toReal j)

/-- Under `(A1)`–`(A3)`, every coordinate `x ↦ f_j(x)` is bounded below on `vecEffDom G`. -/
theorem bddBelow_compositeObjVec_image {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    (hH : HasDiffSmoothPart H) (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G)
    (j : Fin m) : BddBelow ((fun x ↦ compositeObjVec H G x j) '' vecEffDom G) := by
  obtain ⟨xMin, _, hxMin⟩ :=
    (lowerSemicontinuousOn_compositeObjVec hH hG j).exists_isMinOn hDom.nonempty hDom.compact
  exact ⟨compositeObjVec H G xMin j, fun _ ⟨x, hx, hy⟩ ↦ hy ▸ hxMin hx⟩

/-- Under `(A2)`, `(A3)`, `(A5)`, every coordinate `x ↦ f_j(x)` is bounded below on
`vecEffDom G`. -/
theorem bddBelow_compositeObjVec_image_of_lip {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {m : ℕ} {H : E → Fin m → ℝ}
    {G : E → Fin m → EReal} (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G)
    (hLip : HasLipschitzGradPart H) (j : Fin m) :
    BddBelow ((fun x ↦ compositeObjVec H G x j) '' vecEffDom G) := by
  have hlsc : LowerSemicontinuousOn (fun x ↦ compositeObjVec H G x j) (vecEffDom G) := by
    have heq : (fun x ↦ compositeObjVec H G x j) = fun x ↦ H x j + (G x j).toReal := by
      ext x
      simp [compositeObjVec_apply]
    rw [heq]
    exact ((hLip.lipschitzGrad j).continuous.continuousOn).lowerSemicontinuousOn.add
      (hG.lowerSemicontinuousOn_toReal j)
  obtain ⟨xMin, _, hxMin⟩ := hlsc.exists_isMinOn hDom.nonempty hDom.compact
  exact ⟨compositeObjVec H G xMin j, fun _ ⟨x, hx, hy⟩ ↦ hy ▸ hxMin hx⟩

/-- Coordinate infimum `f_j^* := inf {f_j(x) | x ∈ dom(G)}`. -/
def coordInfObj {E : Type*} {m : ℕ} (H : E → Fin m → ℝ) (G : E → Fin m → EReal) (j : Fin m) :
    ℝ :=
  sInf ((fun x ↦ compositeObjVec H G x j) '' vecEffDom G)

/-- Definitional formula for `coordInfObj`. -/
theorem coordInfObj_def {E : Type*} {m : ℕ} (H : E → Fin m → ℝ) (G : E → Fin m → EReal)
    (j : Fin m) :
    coordInfObj H G j = sInf ((fun x ↦ compositeObjVec H G x j) '' vecEffDom G) := rfl

/-- Maximum coordinate objective `f_{j*}(x^0) := max_j f_j(x^0)` at the initial point. -/
def maxInitObj {E : Type*} {m : ℕ} [NeZero m] (H : E → Fin m → ℝ) (G : E → Fin m → EReal)
    (x0 : E) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j ↦ compositeObjVec H G x0 j

/-- Definitional formula for `maxInitObj`. -/
theorem maxInitObj_def {E : Type*} {m : ℕ} [NeZero m] (H : E → Fin m → ℝ)
    (G : E → Fin m → EReal) (x0 : E) :
    maxInitObj H G x0 =
      Finset.univ.sup' Finset.univ_nonempty fun j ↦ compositeObjVec H G x0 j := rfl

/-- Every coordinate at `x0` is bounded above by `maxInitObj H G x0`. -/
theorem compositeObjVec_le_maxInitObj {E : Type*} {m : ℕ} [NeZero m] (H : E → Fin m → ℝ)
    (G : E → Fin m → EReal) (x0 : E) (j : Fin m) :
    compositeObjVec H G x0 j ≤ maxInitObj H G x0 :=
  Finset.le_sup' (fun i ↦ compositeObjVec H G x0 i) (Finset.mem_univ j)

/-- Minimum coordinatewise infimum `f_{j*}^{inf} := min_j f_j^*`. -/
def minInfObj {E : Type*} {m : ℕ} [NeZero m] (H : E → Fin m → ℝ) (G : E → Fin m → EReal) :
    ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun j ↦ coordInfObj H G j

/-- Definitional formula for `minInfObj`. -/
theorem minInfObj_def {E : Type*} {m : ℕ} [NeZero m] (H : E → Fin m → ℝ)
    (G : E → Fin m → EReal) :
    minInfObj H G = Finset.univ.inf' Finset.univ_nonempty fun j ↦ coordInfObj H G j := rfl

/-- `coordInfObj` lower-bounds `f_j(x)` on `vecEffDom G` under `(A1)`–`(A3)`. -/
theorem coordInfObj_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    (hH : HasDiffSmoothPart H) (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G)
    (j : Fin m) {x : E} (hx : x ∈ vecEffDom G) :
    coordInfObj H G j ≤ compositeObjVec H G x j :=
  csInf_le (bddBelow_compositeObjVec_image hH hG hDom j) ⟨x, hx, rfl⟩

/-- `coordInfObj` lower-bounds `f_j(x)` on `vecEffDom G` under `(A2)`, `(A3)`, `(A5)`. -/
theorem coordInfObj_le_of_lip {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {m : ℕ} {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G)
    (hLip : HasLipschitzGradPart H) (j : Fin m) {x : E} (hx : x ∈ vecEffDom G) :
    coordInfObj H G j ≤ compositeObjVec H G x j :=
  csInf_le (bddBelow_compositeObjVec_image_of_lip hG hDom hLip j) ⟨x, hx, rfl⟩

/-- `minInfObj` lower-bounds every coordinate `f_j(x)` on `vecEffDom G` under `(A1)`–`(A3)`. -/
theorem minInfObj_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ} [NeZero m]
    {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    (hH : HasDiffSmoothPart H) (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G)
    (j : Fin m) {x : E} (hx : x ∈ vecEffDom G) :
    minInfObj H G ≤ compositeObjVec H G x j :=
  (Finset.inf'_le (fun i ↦ coordInfObj H G i) (Finset.mem_univ j)).trans
    (coordInfObj_le hH hG hDom j hx)

/-- `minInfObj` lower-bounds every coordinate `f_j(x)` on `vecEffDom G` under `(A2)`, `(A3)`,
`(A5)`. -/
theorem minInfObj_le_of_lip {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {m : ℕ} [NeZero m] {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G)
    (hLip : HasLipschitzGradPart H) (j : Fin m) {x : E} (hx : x ∈ vecEffDom G) :
    minInfObj H G ≤ compositeObjVec H G x j :=
  (Finset.inf'_le (fun i ↦ coordInfObj H G i) (Finset.mem_univ j)).trans
    (coordInfObj_le_of_lip hG hDom hLip j hx)

/-- `minInfObj H G ≤ maxInitObj H G x0` for any `x0 ∈ vecEffDom G` under `(A1)`–`(A3)`. -/
theorem minInfObj_le_maxInitObj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    [NeZero m] {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    (hH : HasDiffSmoothPart H) (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G)
    {x0 : E} (hx0 : x0 ∈ vecEffDom G) : minInfObj H G ≤ maxInitObj H G x0 :=
  (minInfObj_le hH hG hDom 0 hx0).trans (compositeObjVec_le_maxInitObj H G x0 0)

/-- `minInfObj H G ≤ maxInitObj H G x0` for any `x0 ∈ vecEffDom G` under `(A2)`, `(A3)`,
`(A5)`. -/
theorem minInfObj_le_maxInitObj_of_lip {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {m : ℕ} [NeZero m] {H : E → Fin m → ℝ}
    {G : E → Fin m → EReal} (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G)
    (hLip : HasLipschitzGradPart H) {x0 : E} (hx0 : x0 ∈ vecEffDom G) :
    minInfObj H G ≤ maxInitObj H G x0 :=
  (minInfObj_le_of_lip hG hDom hLip 0 hx0).trans (compositeObjVec_le_maxInitObj H G x0 0)

end ObjectiveSummaries

end Papers.arxiv_2302_12912
