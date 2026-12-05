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

public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import Papers.arxiv_2302_12912.CompositeProblem

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Indicator Regularizer, Generalized Conditional Gradient Algorithm, and Armijo Step Sizes

Formalization of Section 4 (algorithmic framework and Armijo line search) and Remark 1 of
P. B. Assunção, O. P. Ferreira, and L. F. Prudente, *A generalized conditional gradient method for
multiobjective composite optimization problems* (`arXiv:2302.12912v1`):

- Multiobjective indicator regularizer `indicatorVec` (**Remark 1**, built coordinatewise from
  `VariationalAnalysis.charIndicator`), verification of `(A2)`–`(A4)` (`indicatorVec_assumptions`),
  and reduction of the composite problem and gap subproblem to the constrained smooth problem
  `(eq:ProblemV2)`.
- Armijo acceptance criterion `IsArmijoStep` and **Proposition 7** (`exists_armijo_step_interval`,
  `exists_armijo_step_interval_ereal`).
- Backtracking Armijo line search `IsArmijoLineSearchStep`, infinite Armijo trajectories
  `IsArmijoTraj`, finite termination of backtracking (`exists_isArmijoLineSearchStep`), and the
  execution dichotomy (**Algorithm 1**, `exists_armijoTraj_or_paretoCritical`).

## Main declarations

- `Papers.arxiv_2302_12912.indicatorVec`,
  `Papers.arxiv_2302_12912.indicatorVec_assumptions`,
  `Papers.arxiv_2302_12912.gapSubObj_indicatorVec`.
- `Papers.arxiv_2302_12912.IsArmijoStep`,
  `Papers.arxiv_2302_12912.exists_armijo_step_interval`,
  `Papers.arxiv_2302_12912.exists_armijo_step_interval_ereal`.
- `Papers.arxiv_2302_12912.IsArmijoLineSearchStep`,
  `Papers.arxiv_2302_12912.exists_isArmijoLineSearchStep`.
- `Papers.arxiv_2302_12912.IsArmijoTraj`,
  `Papers.arxiv_2302_12912.exists_armijoTraj_or_paretoCritical`.

## Source correspondence

Read against `CondGradMethMutiOptSumTwo13Fev2023.tex`
(`arXiv:2302.12912v1`, `Section 1`, `Section 4`, lines 113–117 and 367–476):

- `eq:ProblemV2`, `Remark 1` (lines 401–403): `indicatorVec`,
  `hasProperConvexLscPart_indicatorVec`, `hasConvexCompactDom_indicatorVec`,
  `indicatorVecHasLipschitzPart`, `indicatorVec_assumptions`, `compositeObjVec_indicatorVec`,
  `erealCompositeObjVec_indicatorVec`, `gapSubObj_indicatorVec`.
- `Algorithm 1`, Armijo line search, `Proposition 7` (`\label{eq.de arm.}`, lines 380–476):
  `IsArmijoStep`, `exists_armijo_step_interval`, `exists_armijo_step_interval_ereal`,
  `IsArmijoLineSearchStep`, `IsArmijoTraj`, `exists_isArmijoLineSearchStep`,
  `exists_armijoTraj_or_paretoCritical`.

## Formalization Notes

- In `Remark 1` (`arXiv:2302.12912v1`), `C` is tacitly nonempty, convex, and compact under `(A3)`
  so that `indicatorVec C` satisfies `(A2)`–`(A4)`.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2302_12912

/-! ### Indicator regularizer (`Remark 1` and `(eq:ProblemV2)`) -/

section IndicatorRegularizer

/-- Multiobjective indicator vector `G_C : E → Fin m → EReal` built coordinatewise from
`VariationalAnalysis.charIndicator C`, taking `0` on `C` and `⊤` off `C`. -/
def indicatorVec {E : Type*} {m : ℕ} (C : Set E) (x : E) : Fin m → EReal :=
  fun _ ↦ VariationalAnalysis.charIndicator C x

/-- Definitional formula for `indicatorVec` in terms of `VariationalAnalysis.charIndicator`. -/
theorem indicatorVec_def {E : Type*} {m : ℕ} (C : Set E) (x : E) :
    indicatorVec (m := m) C x = fun _ ↦ VariationalAnalysis.charIndicator C x := rfl

/-- Coordinatewise bridge `indicatorVec C x j = VariationalAnalysis.charIndicator C x`. -/
theorem indicatorVec_apply {E : Type*} {m : ℕ} (C : Set E) (x : E) (j : Fin m) :
    indicatorVec C x j = VariationalAnalysis.charIndicator C x := rfl

/-- Evaluation of `indicatorVec` at a member of `C`. -/
@[simp, grind =]
theorem indicatorVec_of_mem {E : Type*} {m : ℕ} {C : Set E} {x : E} (hx : x ∈ C) (j : Fin m) :
    indicatorVec C x j = 0 :=
  VariationalAnalysis.charIndicator_of_mem hx

/-- Evaluation of `indicatorVec` outside `C`. -/
@[simp, grind =]
theorem indicatorVec_of_notMem {E : Type*} {m : ℕ} {C : Set E} {x : E} (hx : x ∉ C)
    (j : Fin m) : indicatorVec C x j = ⊤ :=
  VariationalAnalysis.charIndicator_of_notMem hx

/-- `indicatorVec` never takes the value `⊥`. -/
theorem indicatorVec_ne_bot {E : Type*} {m : ℕ} (C : Set E) (x : E) (j : Fin m) :
    indicatorVec C x j ≠ ⊥ :=
  VariationalAnalysis.charIndicator_ne_bot C x

/-- Each coordinate effective domain of `indicatorVec C` equals `C`. -/
@[simp]
theorem effDom_indicatorVec {E : Type*} {m : ℕ} (C : Set E) (j : Fin m) :
    effDom (fun x ↦ indicatorVec C x j) = C :=
  VariationalAnalysis.setOf_charIndicator_ne_top C

/-- The vector effective domain of `indicatorVec C` equals `C` when `m ≠ 0`. -/
@[simp]
theorem vecEffDom_indicatorVec {E : Type*} {m : ℕ} [NeZero m] (C : Set E) :
    vecEffDom (indicatorVec (m := m) C) = C := by
  ext x; by_cases hx : x ∈ C <;> simp [hx]

/-- On `C`, `compositeObjVec H (indicatorVec C) x` coincides with `H x`. -/
theorem compositeObjVec_indicatorVec {E : Type*} {m : ℕ} (H : E → Fin m → ℝ) {C : Set E}
    {x : E} (hx : x ∈ C) :
    compositeObjVec H (indicatorVec C) x = H x := by
  ext j
  simp [compositeObjVec_apply, hx]

/-- On `C`, `erealCompositeObjVec H (indicatorVec C) x` coincides with `(H x · : EReal)`. -/
theorem erealCompositeObjVec_indicatorVec {E : Type*} {m : ℕ} (H : E → Fin m → ℝ) {C : Set E}
    {x : E} (hx : x ∈ C) (j : Fin m) :
    erealCompositeObjVec H (indicatorVec C) x j = (H x j : EReal) := by
  simp [erealCompositeObjVec_apply, hx]

/-- For `x, u ∈ C`, the gap subproblem objective `gapSubObj H (indicatorVec C) x u` reduces to
`max_j ⟪∇h_j(x), u - x⟫` (`Remark 1`). -/
theorem gapSubObj_indicatorVec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {m : ℕ} [NeZero m] (H : E → Fin m → ℝ) {C : Set E}
    {x u : E} (hx : x ∈ C) (hu : u ∈ C) :
    gapSubObj H (indicatorVec C) x u =
      Finset.univ.sup' Finset.univ_nonempty fun j ↦ ⟪gradient (fun y ↦ H y j) x, u - x⟫ := by
  simp [gapSubObj_def, hx, hu]

/-- The multiobjective indicator of a nonempty closed convex set satisfies properness, convexity,
and lower semicontinuity in every coordinate. -/
theorem hasProperConvexLscPart_indicatorVec {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    [TopologicalSpace E] {m : ℕ} {C : Set E} (hne : C.Nonempty) (hconv : Convex ℝ C)
    (hclosed : IsClosed C) : HasProperConvexLscPart (indicatorVec (m := m) C) :=
  ⟨fun j ↦ ⟨TauCeti.isProper_iff.2 ⟨fun x ↦ indicatorVec_ne_bot C x j,
      hne.elim fun x₀ hx₀ ↦ ⟨x₀, by simp [hx₀]⟩⟩,
    VariationalAnalysis.convex_epigraph_charIndicator_iff.2 hconv,
    VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.2 hclosed⟩⟩

/-- In a Hausdorff space, the indicator of a nonempty compact convex set is coordinatewise proper,
convex, and lower semicontinuous. -/
theorem hasProperConvexLscPart_indicatorVec_of_compact {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    [TopologicalSpace E] [T2Space E] {m : ℕ} {C : Set E} (hne : C.Nonempty)
    (hconv : Convex ℝ C) (hcomp : IsCompact C) :
    HasProperConvexLscPart (indicatorVec (m := m) C) :=
  hasProperConvexLscPart_indicatorVec hne hconv hcomp.isClosed

/-- The multiobjective indicator of a nonempty convex compact set has a nonempty convex compact
effective domain when `m ≠ 0`. -/
theorem hasConvexCompactDom_indicatorVec {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    [TopologicalSpace E] {m : ℕ} [NeZero m] {C : Set E} (hne : C.Nonempty)
    (hconv : Convex ℝ C) (hcomp : IsCompact C) :
    HasConvexCompactDom (indicatorVec (m := m) C) where
  nonempty := by simpa [vecEffDom_indicatorVec] using hne
  convex := by simpa [vecEffDom_indicatorVec] using hconv
  compact := by simpa [vecEffDom_indicatorVec] using hcomp

/-- Explicit Lipschitz witness on effective domains for `indicatorVec` with constants `1`. -/
def indicatorVecHasLipschitzPart {E : Type*} [PseudoMetricSpace E] (m : ℕ) (C : Set E) :
    HasLipschitzPart (indicatorVec (m := m) C) where
  lg := fun _ ↦ 1
  lg_pos := fun _ ↦ zero_lt_one
  lip := fun j x hx y hy ↦ by
    have hxC : x ∈ C := by simpa using hx
    have hyC : y ∈ C := by simpa using hy
    simp [indicatorVec_of_mem hxC, indicatorVec_of_mem hyC, dist_nonneg]

/-- Every coordinate Lipschitz constant of `indicatorVecHasLipschitzPart` equals `1`. -/
@[simp]
theorem indicatorVecHasLipschitzPart_lg {E : Type*} [PseudoMetricSpace E] (m : ℕ) (C : Set E)
    (j : Fin m) : (indicatorVecHasLipschitzPart m C).lg j = 1 := rfl

/-- The uniform nonsmooth Lipschitz constant of `indicatorVecHasLipschitzPart` equals `1`. -/
@[simp]
theorem maxLipNonSmooth_indicatorVec {E : Type*} [PseudoMetricSpace E] (m : ℕ) [NeZero m]
    (C : Set E) : maxLipNonSmooth (indicatorVecHasLipschitzPart m C) = 1 := by
  rw [maxLipNonSmooth_def]
  exact le_antisymm
    (Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ (indicatorVecHasLipschitzPart_lg m C j).le)
    ((indicatorVecHasLipschitzPart_lg m C 0).symm.le.trans
      (Finset.le_sup' (fun j ↦ (indicatorVecHasLipschitzPart m C).lg j) (Finset.mem_univ 0)))

/-- The indicator vector of a nonempty convex compact set satisfies the proper convex l.s.c.,
convex compact domain, and Lipschitz domain assumptions when `m ≠ 0`. -/
theorem indicatorVec_assumptions {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} [NeZero m] {C : Set E} (hne : C.Nonempty) (hconv : Convex ℝ C)
    (hcomp : IsCompact C) :
    HasProperConvexLscPart (indicatorVec (m := m) C) ∧
      HasConvexCompactDom (indicatorVec (m := m) C) ∧
      Nonempty (HasLipschitzPart (indicatorVec (m := m) C)) :=
  ⟨hasProperConvexLscPart_indicatorVec_of_compact hne hconv hcomp,
    hasConvexCompactDom_indicatorVec hne hconv hcomp,
    ⟨indicatorVecHasLipschitzPart m C⟩⟩

end IndicatorRegularizer

/-! ### Armijo step size, well-definedness, and line search trajectories -/

section ArmijoStepSize

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {m : ℕ} [NeZero m]

/-- Armijo acceptance criterion for step size `lam` at `x`: `0 < ζ < 1`, `0 < lam ≤ 1`, and
`f_j(x + lam d(x)) ≤ f_j(x) - ζ lam |θ(x)|` for every `j`. -/
def IsArmijoStep (H : E → Fin m → ℝ) (G : E → Fin m → EReal)
    (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G) (ζ : ℝ) (x : E) (lam : ℝ) :
    Prop :=
  0 < ζ ∧ ζ < 1 ∧ 0 < lam ∧ lam ≤ 1 ∧
    ∀ j : Fin m,
      compositeObjVec H G (x + lam • gapDir H hG hDom x) j ≤
        compositeObjVec H G x j - ζ * lam * |gapFun H G x|

/-- Definitional formula for `IsArmijoStep`. -/
theorem isArmijoStep_def (H : E → Fin m → ℝ) (G : E → Fin m → EReal)
    (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G) (ζ : ℝ) (x : E) (lam : ℝ) :
    IsArmijoStep H G hG hDom ζ x lam = (0 < ζ ∧ ζ < 1 ∧ 0 < lam ∧ lam ≤ 1 ∧
      ∀ j : Fin m, compositeObjVec H G (x + lam • gapDir H hG hDom x) j ≤
        compositeObjVec H G x j - ζ * lam * |gapFun H G x|) := rfl

/-- Logical characterization of `IsArmijoStep`. -/
@[simp, grind =]
theorem isArmijoStep_iff {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    {hG : HasProperConvexLscPart G} {hDom : HasConvexCompactDom G} {ζ : ℝ} {x : E} {lam : ℝ} :
    IsArmijoStep H G hG hDom ζ x lam ↔ (0 < ζ ∧ ζ < 1 ∧ 0 < lam ∧ lam ≤ 1 ∧
      ∀ j : Fin m, compositeObjVec H G (x + lam • gapDir H hG hDom x) j ≤
        compositeObjVec H G x j - ζ * lam * |gapFun H G x|) := Iff.rfl

private lemma step_mem_vecEffDom_of_unit {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G)
    {x : E} (hx : x ∈ vecEffDom G) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    x + lam • gapDir H hG hDom x ∈ vecEffDom G := by
  have hpt : x + lam • gapDir H hG hDom x = (1 - lam) • x + lam • gapMinimizer H hG hDom x := by
    rw [gapDir_def, smul_sub, sub_smul, one_smul]; abel
  rw [hpt]
  exact hDom.convex hx (gapMinimizer_mem hG hDom x) (sub_nonneg.2 hlam1) hlam0
    (sub_add_cancel 1 lam)

/-- An accepted Armijo step keeps the iterate inside `vecEffDom G`. -/
theorem IsArmijoStep.step_mem_vecEffDom {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    {hG : HasProperConvexLscPart G} {hDom : HasConvexCompactDom G} {ζ : ℝ} {x : E} {lam : ℝ}
    (h : IsArmijoStep H G hG hDom ζ x lam) (hx : x ∈ vecEffDom G) :
    x + lam • gapDir H hG hDom x ∈ vecEffDom G :=
  step_mem_vecEffDom_of_unit hG hDom hx h.2.2.1.le h.2.2.2.1

/-- On `vecEffDom G`, an Armijo step gives `f_j(x + lam d(x)) ≤ f_j(x) + ζ lam θ(x)`. -/
theorem IsArmijoStep.coord_le_add_gapFun {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    {hG : HasProperConvexLscPart G} {hDom : HasConvexCompactDom G} {ζ : ℝ} {x : E} {lam : ℝ}
    (h : IsArmijoStep H G hG hDom ζ x lam) (hx : x ∈ vecEffDom G) (j : Fin m) :
    compositeObjVec H G (x + lam • gapDir H hG hDom x) j ≤
      compositeObjVec H G x j + ζ * lam * gapFun H G x := by
  have hj := h.2.2.2.2 j
  rw [abs_of_nonpos (gapFun_nonpos hG hDom hx)] at hj
  linarith

/-- Equivalence between `IsArmijoStep` and the extended-real orthant inequality on
`vecEffDom G`. -/
theorem isArmijoStep_iff_erealOrthantLe {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    {hG : HasProperConvexLscPart G} {hDom : HasConvexCompactDom G}
    {ζ : ℝ} {x : E} (hx : x ∈ vecEffDom G) {lam : ℝ} :
    IsArmijoStep H G hG hDom ζ x lam ↔
      0 < ζ ∧ ζ < 1 ∧ 0 < lam ∧ lam ≤ 1 ∧
        erealOrthantLe (erealCompositeObjVec H G (x + lam • gapDir H hG hDom x))
          (fun j ↦ erealCompositeObjVec H G x j - ((ζ * lam * |gapFun H G x| : ℝ) : EReal)) := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun hlam0 ↦
    and_congr_right fun hlam1 ↦ ?_
  have hnext := step_mem_vecEffDom_of_unit (H := H) hG hDom hx hlam0.le hlam1
  simp only [erealOrthantLe_iff]
  refine forall_congr' fun j ↦ ?_
  rw [erealCompositeObjVec_eq_coe (H := H) hG.ne_bot hnext j,
    erealCompositeObjVec_eq_coe (H := H) hG.ne_bot hx j, ← EReal.coe_sub, EReal.coe_le_coe_iff]

/-- **Well-definedness of the Armijo step size** (**Proposition 7**): for `0 < ζ < 1`,
`x ∈ vecEffDom G`, and `θ(x) < 0`, there exists `0 < ηBar ≤ 1` such that every `η ∈ (0, ηBar]`
satisfies the Armijo criterion at `x`. -/
theorem exists_armijo_step_interval {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    (hH : HasDiffSmoothPart H) (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G)
    {ζ : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1) {x : E} (hx : x ∈ vecEffDom G)
    (hθ : gapFun H G x < 0) :
    ∃ ηBar : ℝ, 0 < ηBar ∧ ηBar ≤ 1 ∧ ∀ η ∈ Set.Ioc 0 ηBar, IsArmijoStep H G hG hDom ζ x η := by
  let p := gapMinimizer H hG hDom x; let d := gapDir H hG hDom x
  have hp : p ∈ vecEffDom G := gapMinimizer_mem hG hDom x
  have hgap_pos : 0 < (1 - ζ) * (-gapFun H G x) := mul_pos (sub_pos.2 hζ1) (neg_pos.2 hθ)
  have hev_j : ∀ j : Fin m, ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ),
      (H (x + η • d) j - H x j) / η ≤
        ⟪gradient (fun y ↦ H y j) x, d⟫ + (1 - ζ) * (-gapFun H G x) := fun j ↦ by
    have hp_d : HasDerivAt (fun t : ℝ ↦ x + t • d) d 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add x
    have hf : HasFDerivAt (fun y ↦ H y j)
        (InnerProductSpace.toDual ℝ E (gradient (fun y ↦ H y j) x)) (x + (0 : ℝ) • d) := by
      simpa only [zero_smul, add_zero] using (hH.hasGradientAt j x).hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ ↦ H (x + t • d) j)
        ⟪gradient (fun y ↦ H y j) x, d⟫ 0 := by
      simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
        hf.comp_hasDerivAt 0 hp_d
    have hslope : Tendsto (fun η : ℝ ↦ (H (x + η • d) j - H x j) / η) (𝓝[>] (0 : ℝ))
        (𝓝 ⟪gradient (fun y ↦ H y j) x, d⟫) := by
      refine ((hasDerivAt_iff_tendsto_slope_zero.1 hline).mono_left
        (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)).congr fun t ↦ ?_
      simp [smul_eq_mul, div_eq_inv_mul]
    exact (hslope.eventually (Iio_mem_nhds (by linarith))).mono fun _ ↦ le_of_lt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.1 (eventually_all.2 hev_j)
  refine ⟨min 1 (δ / 2), lt_min zero_lt_one (half_pos hδ_pos), min_le_left _ _, fun η hη ↦ ?_⟩
  have hη_pos : 0 < η := hη.1
  have hη1 : η ≤ 1 := hη.2.trans (min_le_left _ _)
  have hη_lt : η < δ := (hη.2.trans (min_le_right _ _)).trans_lt (half_lt_self hδ_pos)
  have hH_bound := hδ ⟨by rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hη_pos], hη_pos⟩
  refine ⟨hζ0, hζ1, hη_pos, hη1, fun j ↦ ?_⟩
  have hpt : x + η • d = (1 - η) • x + η • p := by
    dsimp only [d, p, gapDir_def]; rw [smul_sub, sub_smul, one_smul]; abel
  have hg_conv : (G (x + η • d) j).toReal ≤ (1 - η) * (G x j).toReal + η * (G p j).toReal := by
    rw [hpt]; simpa [smul_eq_mul] using
      (hG.convexOn_toReal j).2 hx hp (sub_nonneg.2 hη1) hη_pos.le (sub_add_cancel 1 η)
  have hh_sub : H (x + η • d) j - H x j ≤
      η * (⟪gradient (fun y ↦ H y j) x, d⟫ + (1 - ζ) * (-gapFun H G x)) := by
    have := (div_le_iff₀ hη_pos).1 (hH_bound j); linarith
  have hη_coord := mul_le_mul_of_nonneg_left
    (coord_le_gapFun_gapMinimizer hG hDom (H := H) x j) hη_pos.le
  simp only [compositeObjVec_apply]; rw [abs_of_neg hθ]; nlinarith

/-- Extended-real orthant formulation of the Armijo interval existence result. -/
theorem exists_armijo_step_interval_ereal {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    (hH : HasDiffSmoothPart H) (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G)
    {ζ : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1) {x : E} (hx : x ∈ vecEffDom G)
    (hθ : gapFun H G x < 0) :
    ∃ ηBar : ℝ, 0 < ηBar ∧ ηBar ≤ 1 ∧ ∀ η ∈ Set.Ioc 0 ηBar,
      erealOrthantLe (erealCompositeObjVec H G (x + η • gapDir H hG hDom x))
        (fun j ↦ erealCompositeObjVec H G x j - ((ζ * η * |gapFun H G x| : ℝ) : EReal)) := by
  obtain ⟨ηBar, hpos, hle, hstep⟩ := exists_armijo_step_interval hH hG hDom hζ0 hζ1 hx hθ
  exact ⟨ηBar, hpos, hle, fun η hη ↦ ((isArmijoStep_iff_erealOrthantLe hx).1 (hstep η hη)).2.2.2.2⟩

/-- Backtracking Armijo line-search step with inner iteration count `ℓ` and trial sequence `η`
satisfying `η 0 = 1`, `η (i + 1) ∈ [ω₁ * η i, ω₂ * η i]`, failure before `ℓ`, and acceptance at `ℓ`.
-/
def IsArmijoLineSearchStep (H : E → Fin m → ℝ) (G : E → Fin m → EReal)
    (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G)
    (ζ ω₁ ω₂ : ℝ) (x : E) (lam : ℝ) (ℓ : ℕ) : Prop :=
  0 < ω₁ ∧ ω₁ < ω₂ ∧ ω₂ < 1 ∧ ∃ η : ℕ → ℝ, η 0 = 1 ∧
    (∀ i < ℓ, ω₁ * η i ≤ η (i + 1) ∧ η (i + 1) ≤ ω₂ * η i) ∧
    (∀ i < ℓ, ¬ IsArmijoStep H G hG hDom ζ x (η i)) ∧
    IsArmijoStep H G hG hDom ζ x (η ℓ) ∧ lam = η ℓ

/-- Definitional formula for `IsArmijoLineSearchStep`. -/
theorem isArmijoLineSearchStep_def (H : E → Fin m → ℝ) (G : E → Fin m → EReal)
    (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G)
    (ζ ω₁ ω₂ : ℝ) (x : E) (lam : ℝ) (ℓ : ℕ) :
    IsArmijoLineSearchStep H G hG hDom ζ ω₁ ω₂ x lam ℓ =
      (0 < ω₁ ∧ ω₁ < ω₂ ∧ ω₂ < 1 ∧ ∃ η : ℕ → ℝ, η 0 = 1 ∧
        (∀ i < ℓ, ω₁ * η i ≤ η (i + 1) ∧ η (i + 1) ≤ ω₂ * η i) ∧
        (∀ i < ℓ, ¬ IsArmijoStep H G hG hDom ζ x (η i)) ∧
        IsArmijoStep H G hG hDom ζ x (η ℓ) ∧ lam = η ℓ) := rfl

/-- An Armijo line-search step satisfies `IsArmijoStep`. -/
theorem IsArmijoLineSearchStep.isArmijoStep {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    {hG : HasProperConvexLscPart G} {hDom : HasConvexCompactDom G} {ζ ω₁ ω₂ : ℝ}
    {x : E} {lam : ℝ} {ℓ : ℕ} (h : IsArmijoLineSearchStep H G hG hDom ζ ω₁ ω₂ x lam ℓ) :
    IsArmijoStep H G hG hDom ζ x lam := by
  rcases h with ⟨_, _, _, η, _, _, _, hacc, rfl⟩; exact hacc

/-- Positivity of the accepted line-search step size. -/
theorem IsArmijoLineSearchStep.lam_pos {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    {hG : HasProperConvexLscPart G} {hDom : HasConvexCompactDom G} {ζ ω₁ ω₂ : ℝ}
    {x : E} {lam : ℝ} {ℓ : ℕ} (h : IsArmijoLineSearchStep H G hG hDom ζ ω₁ ω₂ x lam ℓ) :
    0 < lam := h.isArmijoStep.2.2.1

/-- Upper bound `lam ≤ 1` for an accepted line-search step size. -/
theorem IsArmijoLineSearchStep.lam_le_one {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    {hG : HasProperConvexLscPart G} {hDom : HasConvexCompactDom G} {ζ ω₁ ω₂ : ℝ}
    {x : E} {lam : ℝ} {ℓ : ℕ} (h : IsArmijoLineSearchStep H G hG hDom ζ ω₁ ω₂ x lam ℓ) :
    lam ≤ 1 := h.isArmijoStep.2.2.2.1

private lemma trail_bounds {ω₁ ω₂ : ℝ} (hω1 : 0 < ω₁) (hω2 : 0 < ω₂) {ℓ : ℕ} {η : ℕ → ℝ}
    (h0 : η 0 = 1) (hstep : ∀ i < ℓ, ω₁ * η i ≤ η (i + 1) ∧ η (i + 1) ≤ ω₂ * η i) :
    ∀ i ≤ ℓ, 0 < η i ∧ η i ≤ ω₂ ^ i := by
  intro i; induction i with
  | zero => intro _; rw [h0, pow_zero]; exact ⟨zero_lt_one, le_rfl⟩
  | succ k ih =>
    intro hkℓ
    obtain ⟨hk_pos, hk_le⟩ := ih (Nat.le_of_succ_le hkℓ)
    obtain ⟨h1, h2⟩ := hstep k hkℓ
    rw [pow_succ']
    exact ⟨(mul_pos hω1 hk_pos).trans_le h1, h2.trans (mul_le_mul_of_nonneg_left hk_le hω2.le)⟩

/-- The accepted Armijo step size satisfies `lam ≤ ω₂ ^ ℓ`. -/
theorem IsArmijoLineSearchStep.lam_le_pow {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    {hG : HasProperConvexLscPart G} {hDom : HasConvexCompactDom G} {ζ ω₁ ω₂ : ℝ}
    {x : E} {lam : ℝ} {ℓ : ℕ} (h : IsArmijoLineSearchStep H G hG hDom ζ ω₁ ω₂ x lam ℓ) :
    lam ≤ ω₂ ^ ℓ := by
  rcases h with ⟨hω1, hω12, _, η, h0, hstep, _, _, rfl⟩
  exact (trail_bounds hω1 (hω1.trans hω12) h0 hstep ℓ le_rfl).2

/-- Zero inner backtracking steps yield `lam = 1`. -/
theorem IsArmijoLineSearchStep.eq_one_of_steps_eq_zero {H : E → Fin m → ℝ}
    {G : E → Fin m → EReal} {hG : HasProperConvexLscPart G} {hDom : HasConvexCompactDom G}
    {ζ ω₁ ω₂ : ℝ} {x : E} {lam : ℝ} {ℓ : ℕ}
    (h : IsArmijoLineSearchStep H G hG hDom ζ ω₁ ω₂ x lam ℓ) (hℓ : ℓ = 0) : lam = 1 := by
  rcases h with ⟨_, _, _, η, h0, _, _, _, rfl⟩; rw [hℓ, h0]

/-- Whenever `lam < 1`, the preceding trial step `lamBar ∈ (0, min 1 (lam / ω₁)]` fails the
Armijo test in at least one objective coordinate. -/
theorem IsArmijoLineSearchStep.exists_failed_prev_of_lt_one {H : E → Fin m → ℝ}
    {G : E → Fin m → EReal} {hG : HasProperConvexLscPart G} {hDom : HasConvexCompactDom G}
    {ζ ω₁ ω₂ : ℝ} {x : E} {lam : ℝ} {ℓ : ℕ}
    (h : IsArmijoLineSearchStep H G hG hDom ζ ω₁ ω₂ x lam ℓ) (hlam : lam < 1) :
    ∃ lamBar : ℝ, 0 < lamBar ∧ lamBar ≤ min 1 (lam / ω₁) ∧
      ¬ IsArmijoStep H G hG hDom ζ x lamBar ∧
      ∃ j : Fin m, compositeObjVec H G x j - ζ * lamBar * |gapFun H G x| <
        compositeObjVec H G (x + lamBar • gapDir H hG hDom x) j := by
  have hℓ : 1 ≤ ℓ := by by_contra hnot; linarith [h.eq_one_of_steps_eq_zero (by omega)]
  rcases h with ⟨hω1, hω12, hω2_lt, η, h0, hstep, hfail, hacc, rfl⟩
  let k : ℕ := ℓ - 1; have hk_lt : k < ℓ := by omega
  obtain ⟨hk_pos, hk_le_pow⟩ := trail_bounds hω1 (hω1.trans hω12) h0 hstep k hk_lt.le
  have hk_le_one := hk_le_pow.trans (pow_le_one₀ (hω1.trans hω12).le hω2_lt.le)
  have hlow := (hstep k hk_lt).1; rw [show k + 1 = ℓ by omega] at hlow
  have hex : ∃ j : Fin m, compositeObjVec H G x j - ζ * η k * |gapFun H G x| <
      compositeObjVec H G (x + η k • gapDir H hG hDom x) j := by
    by_contra hnot
    push Not at hnot
    exact hfail k hk_lt ⟨hacc.1, hacc.2.1, hk_pos, hk_le_one, hnot⟩
  exact ⟨η k, hk_pos, le_min hk_le_one ((le_div_iff₀ hω1).2 (by linarith)), hfail k hk_lt, hex⟩

/-- Finite termination of the Armijo backtracking loop for any valid shrinking rule `shrink`
satisfying `ω₁ s ≤ shrink s ≤ ω₂ s` for `s > 0`. -/
theorem exists_isArmijoLineSearchStep {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    (hH : HasDiffSmoothPart H) (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G)
    {ζ ω₁ ω₂ : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hω1 : 0 < ω₁) (hω12 : ω₁ < ω₂)
    (hω2_lt : ω₂ < 1) {x : E} (hx : x ∈ vecEffDom G) (hθ : gapFun H G x < 0)
    (shrink : ℝ → ℝ) (hshrink : ∀ s : ℝ, 0 < s → ω₁ * s ≤ shrink s ∧ shrink s ≤ ω₂ * s) :
    ∃ lam : ℝ, ∃ ℓ : ℕ, IsArmijoLineSearchStep H G hG hDom ζ ω₁ ω₂ x lam ℓ := by
  classical
  obtain ⟨ηBar, hηBar0, _, hηBar_step⟩ := exists_armijo_step_interval hH hG hDom hζ0 hζ1 hx hθ
  let η : ℕ → ℝ := fun i ↦ shrink^[i] 1
  have hη_bounds : ∀ i : ℕ, 0 < η i ∧ η i ≤ ω₂ ^ i := fun i ↦ by
    induction i with
    | zero => rw [pow_zero]; exact ⟨zero_lt_one, le_rfl⟩
    | succ k ih =>
      obtain ⟨hlow, hupp⟩ := hshrink (η k) ih.1
      rw [show η (k + 1) = shrink (η k) from Function.iterate_succ_apply' shrink k 1, pow_succ']
      exact ⟨(mul_pos hω1 ih.1).trans_le hlow,
        hupp.trans (mul_le_mul_of_nonneg_left ih.2 (hω1.trans hω12).le)⟩
  obtain ⟨N, hN⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (hω1.trans hω12).le hω2_lt).eventually
    (Iic_mem_nhds hηBar0)).exists
  have hex : ∃ i : ℕ, IsArmijoStep H G hG hDom ζ x (η i) :=
    ⟨N, hηBar_step (η N) ⟨(hη_bounds N).1, (hη_bounds N).2.trans hN⟩⟩
  let ℓ : ℕ := Nat.find hex
  refine ⟨η ℓ, ℓ, hω1, hω12, hω2_lt, η, rfl, fun i _ ↦ ?_, fun i hi ↦ Nat.find_min hex hi,
    Nat.find_spec hex, rfl⟩
  rw [show η (i + 1) = shrink (η i) from Function.iterate_succ_apply' shrink i 1]
  exact hshrink (η i) (hη_bounds i).1

/-- Predicate characterizing an infinite trajectory `(x^k, λ_k, ℓ_k)` generated by the
generalized conditional gradient method with Armijo step sizes. -/
structure IsArmijoTraj (H : E → Fin m → ℝ) (G : E → Fin m → EReal)
    (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G)
    (ζ ω₁ ω₂ : ℝ) (x : ℕ → E) (lam : ℕ → ℝ) (innerSteps : ℕ → ℕ) : Prop where
  /-- Sufficient-decrease parameter lower bound `0 < ζ`. -/
  hζ0 : 0 < ζ
  /-- Sufficient-decrease parameter upper bound `ζ < 1`. -/
  hζ1 : ζ < 1
  /-- Lower backtracking contraction factor `0 < ω₁`. -/
  hω1_pos : 0 < ω₁
  /-- Strict ordering `ω₁ < ω₂` of backtracking contraction factors. -/
  hω12 : ω₁ < ω₂
  /-- Upper backtracking contraction factor `ω₂ < 1`. -/
  hω2_lt : ω₂ < 1
  /-- Initial iterate `x 0` belongs to `vecEffDom G`. -/
  x0_mem : x 0 ∈ vecEffDom G
  /-- Non-termination assumption `θ(x^k) < 0` for all `k` along an infinite trajectory. -/
  gap_neg : ∀ k : ℕ, gapFun H G (x k) < 0
  /-- Conditional-gradient update `x^{k+1} = x^k + λ_k (p(x^k) - x^k)`. -/
  step_eq : ∀ k : ℕ, x (k + 1) = x k + lam k • gapDir H hG hDom (x k)
  /-- Each step size `λ_k` is obtained via Armijo backtracking with `innerSteps k` trials. -/
  lineSearch : ∀ k : ℕ, IsArmijoLineSearchStep H G hG hDom ζ ω₁ ω₂ (x k) (lam k) (innerSteps k)

namespace IsArmijoTraj

/-- Every iterate of an Armijo trajectory lies in `vecEffDom G`. -/
theorem mem_vecEffDom {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    {hG : HasProperConvexLscPart G} {hDom : HasConvexCompactDom G} {ζ ω₁ ω₂ : ℝ}
    {x : ℕ → E} {lam : ℕ → ℝ} {innerSteps : ℕ → ℕ}
    (hTraj : IsArmijoTraj H G hG hDom ζ ω₁ ω₂ x lam innerSteps) : ∀ k : ℕ, x k ∈ vecEffDom G := by
  intro k; induction k with
  | zero => exact hTraj.x0_mem
  | succ k ih => rw [hTraj.step_eq k]; exact (hTraj.lineSearch k).isArmijoStep.step_mem_vecEffDom ih

/-- Each step of an Armijo trajectory satisfies `IsArmijoStep`. -/
theorem isArmijoStep {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    {hG : HasProperConvexLscPart G} {hDom : HasConvexCompactDom G} {ζ ω₁ ω₂ : ℝ}
    {x : ℕ → E} {lam : ℕ → ℝ} {innerSteps : ℕ → ℕ}
    (hTraj : IsArmijoTraj H G hG hDom ζ ω₁ ω₂ x lam innerSteps) (k : ℕ) :
    IsArmijoStep H G hG hDom ζ (x k) (lam k) := (hTraj.lineSearch k).isArmijoStep

/-- Step sizes along an Armijo trajectory satisfy `0 < lam k`. -/
theorem lam_pos {H : E → Fin m → ℝ} {G : E → Fin m → EReal} {hG : HasProperConvexLscPart G}
    {hDom : HasConvexCompactDom G} {ζ ω₁ ω₂ : ℝ} {x : ℕ → E} {lam : ℕ → ℝ}
    {innerSteps : ℕ → ℕ} (hTraj : IsArmijoTraj H G hG hDom ζ ω₁ ω₂ x lam innerSteps) (k : ℕ) :
    0 < lam k := (hTraj.lineSearch k).lam_pos

/-- Step sizes along an Armijo trajectory satisfy `lam k ≤ 1`. -/
theorem lam_le_one {H : E → Fin m → ℝ} {G : E → Fin m → EReal} {hG : HasProperConvexLscPart G}
    {hDom : HasConvexCompactDom G} {ζ ω₁ ω₂ : ℝ} {x : ℕ → E} {lam : ℕ → ℝ}
    {innerSteps : ℕ → ℕ} (hTraj : IsArmijoTraj H G hG hDom ζ ω₁ ω₂ x lam innerSteps) (k : ℕ) :
    lam k ≤ 1 := (hTraj.lineSearch k).lam_le_one

/-- Coordinatewise Armijo decrease along the trajectory:
`0 < ζ * lam k * |θ(x^k)| ≤ f_j(x^k) - f_j(x^{k+1})`. -/
theorem armijo_decrease {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    {hG : HasProperConvexLscPart G} {hDom : HasConvexCompactDom G} {ζ ω₁ ω₂ : ℝ}
    {x : ℕ → E} {lam : ℕ → ℝ} {innerSteps : ℕ → ℕ}
    (hTraj : IsArmijoTraj H G hG hDom ζ ω₁ ω₂ x lam innerSteps) (k : ℕ) (j : Fin m) :
    0 < ζ * lam k * |gapFun H G (x k)| ∧
      ζ * lam k * |gapFun H G (x k)| ≤
        compositeObjVec H G (x k) j - compositeObjVec H G (x (k + 1)) j := by
  have hle := (hTraj.isArmijoStep k).2.2.2.2 j
  rw [← hTraj.step_eq k] at hle
  exact ⟨mul_pos (mul_pos hTraj.hζ0 (hTraj.lam_pos k)) (abs_pos.2 (hTraj.gap_neg k).ne),
    by linarith⟩

/-- Each objective component `k ↦ f_j(x^k)` is monotone nonincreasing along an Armijo trajectory.
-/
theorem antitone_compositeObjVec {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    {hG : HasProperConvexLscPart G} {hDom : HasConvexCompactDom G} {ζ ω₁ ω₂ : ℝ}
    {x : ℕ → E} {lam : ℕ → ℝ} {innerSteps : ℕ → ℕ}
    (hTraj : IsArmijoTraj H G hG hDom ζ ω₁ ω₂ x lam innerSteps) (j : Fin m) :
    Antitone (fun k ↦ compositeObjVec H G (x k) j) :=
  antitone_nat_of_succ_le fun k ↦ by
    linarith [(hTraj.armijo_decrease k j).1, (hTraj.armijo_decrease k j).2]

end IsArmijoTraj

/-- Concrete execution witness of the generalized conditional gradient method with Armijo steps:
starting from any `x0 ∈ vecEffDom G` with any valid shrinking function `shrink`, the recursive
sequence either reaches a Pareto critical point after finitely many valid Armijo steps or generates
an infinite `IsArmijoTraj`. -/
theorem exists_armijoTraj_or_paretoCritical {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    (hH : HasDiffSmoothPart H) (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G)
    {ζ ω₁ ω₂ : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hω1 : 0 < ω₁) (hω12 : ω₁ < ω₂)
    (hω2_lt : ω₂ < 1) {x0 : E} (hx0 : x0 ∈ vecEffDom G)
    (shrink : ℝ → ℝ) (hshrink : ∀ s : ℝ, 0 < s → ω₁ * s ≤ shrink s ∧ shrink s ≤ ω₂ * s) :
    ∃ x : ℕ → E, ∃ lam : ℕ → ℝ, ∃ innerSteps : ℕ → ℕ, x 0 = x0 ∧
      ((∃ k : ℕ, IsParetoCritical (erealCompositeObjVec H G) (x k) ∧
          (∀ i < k, gapFun H G (x i) < 0 ∧
            x (i + 1) = x i + lam i • gapDir H hG hDom (x i) ∧
            IsArmijoLineSearchStep H G hG hDom ζ ω₁ ω₂ (x i) (lam i) (innerSteps i))) ∨
        IsArmijoTraj H G hG hDom ζ ω₁ ω₂ x lam innerSteps) := by
  classical
  let DomPt := {y : E // y ∈ vecEffDom G}
  let stepDom : DomPt → DomPt × ℝ × ℕ := fun y ↦
    if hθ : gapFun H G y.1 < 0 then
      let ex := exists_isArmijoLineSearchStep hH hG hDom hζ0 hζ1 hω1 hω12 hω2_lt
        y.2 hθ shrink hshrink
      let lam := Classical.choose ex
      let ℓ := Classical.choose (Classical.choose_spec ex)
      (⟨y.1 + lam • gapDir H hG hDom y.1,
        (Classical.choose_spec (Classical.choose_spec ex)).isArmijoStep.step_mem_vecEffDom y.2⟩,
        lam, ℓ)
    else (y, 1, 0)
  let seq : ℕ → DomPt := Nat.rec ⟨x0, hx0⟩ fun _ y ↦ (stepDom y).1
  let x : ℕ → E := fun k ↦ (seq k).1
  let lam : ℕ → ℝ := fun k ↦ (stepDom (seq k)).2.1
  let innerSteps : ℕ → ℕ := fun k ↦ (stepDom (seq k)).2.2
  have hstep_good : ∀ k, gapFun H G (x k) < 0 →
      x (k + 1) = x k + lam k • gapDir H hG hDom (x k) ∧
        IsArmijoLineSearchStep H G hG hDom ζ ω₁ ω₂ (x k) (lam k) (innerSteps k) := by
    intro k hk
    have hstep_eq : stepDom (seq k) =
        (let ex := exists_isArmijoLineSearchStep hH hG hDom hζ0 hζ1 hω1 hω12 hω2_lt
          (seq k).2 hk shrink hshrink
        let lam0 := Classical.choose ex
        let ℓ0 := Classical.choose (Classical.choose_spec ex)
        (⟨(seq k).1 + lam0 • gapDir H hG hDom (seq k).1,
          (Classical.choose_spec (Classical.choose_spec ex)).isArmijoStep.step_mem_vecEffDom
            (seq k).2⟩, lam0, ℓ0)) := dite_eq_left hk
    refine ⟨?_, ?_⟩
    · change (stepDom (seq k)).1.1 = x k + (stepDom (seq k)).2.1 • gapDir H hG hDom (x k)
      rw [hstep_eq]
    · change IsArmijoLineSearchStep H G hG hDom ζ ω₁ ω₂ (seq k).1 (stepDom (seq k)).2.1
        (stepDom (seq k)).2.2
      rw [hstep_eq]
      exact Classical.choose_spec (Classical.choose_spec (exists_isArmijoLineSearchStep hH hG hDom
        hζ0 hζ1 hω1 hω12 hω2_lt (seq k).2 hk shrink hshrink))
  refine ⟨x, lam, innerSteps, rfl, ?_⟩
  by_cases hall : ∀ k : ℕ, gapFun H G (x k) < 0
  · exact Or.inr ⟨hζ0, hζ1, hω1, hω12, hω2_lt, hx0, hall,
      fun k ↦ (hstep_good k (hall k)).1, fun k ↦ (hstep_good k (hall k)).2⟩
  · push Not at hall
    let K : ℕ := Nat.find hall
    have hK_eq := le_antisymm (gapFun_nonpos hG hDom (seq K).2) (Nat.find_spec hall)
    refine Or.inl ⟨K, (gapFun_eq_zero_iff_isParetoCritical hH hG hDom (seq K).2).1 hK_eq,
      fun i hi ↦ ?_⟩
    have hi_neg := lt_of_not_ge (Nat.find_min hall hi)
    exact ⟨hi_neg, (hstep_good i hi_neg).1, (hstep_good i hi_neg).2⟩

end ArmijoStepSize

end Papers.arxiv_2302_12912
