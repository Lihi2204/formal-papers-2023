module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Chlumsky-Harttmann, Marie Schmidt,
   and Anita Schöbel, "Approaches for Biobjective Integer Linear Robust Optimization",
   arXiv:2311.01883 (v1), https://arxiv.org/abs/2311.01883. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2311_01883.Preliminaries
public import PaperLib.Optimization.Multiobjective.ExtremeSupported

/-!
# Multiobjective Optimization–Pessimization Theory

This module formalizes the theoretical foundation of multiobjective optimization–pessimization
from Section `\label{sec:OptPess-multiobjective}` of Chlumsky-Harttmann, Schmidt, and Schöbel,
*Approaches for Biobjective Integer Linear Robust Optimization* (`arXiv:2311.01883v1`), covering
upper setless frontier bounds, worst-case inclusion, convergence under representative sets and
extreme supported representative sets, the lower convex hull representation for compact objective
images with finitely many extreme supported nondominated points, and a mixed-integer `(BRO)`
joint-satisfiability witness.

## Main declarations

- **Worst-case inclusion**: `Papers.arxiv_2311_01883.HasWorstCaseIncluded`,
  `Papers.arxiv_2311_01883.hasWorstCaseIncluded_def`,
  `Papers.arxiv_2311_01883.hasWorstCaseIncluded_iff`,
  `Papers.arxiv_2311_01883.hasWorstCaseIncluded_iff_forall_robustObj`,
  `Papers.arxiv_2311_01883.hasWorstCaseIncluded_iff_forall_sSup`,
  `Papers.arxiv_2311_01883.hasWorstCaseIncluded_of_forall_exists_mem`,
  `Papers.arxiv_2311_01883.exists_eq_robustObj_of_hasWorstCaseIncluded_of_isCompact`,
  `Papers.arxiv_2311_01883.exists_eq_robustObj_of_hasWorstCaseIncluded_of_finite`.
- **Upper setless bounds**: `Papers.arxiv_2311_01883.lem_upperSetlessBounds`,
  `Papers.arxiv_2311_01883.lem_upperSetlessBounds_of_isCompact`,
  `Papers.arxiv_2311_01883.lem_upperSetlessBounds_of_isCompact_isCompact`.
- **Convergence under Pareto efficiency**:
  `Papers.arxiv_2311_01883.thm_konvergenzaussage_of_hasWorstCaseIncluded`,
  `Papers.arxiv_2311_01883.thm_konvergenzaussage`,
  `Papers.arxiv_2311_01883.thm_konvergenzaussage_verstaerkt`.
- **Lower convex hull and extreme supported convergence**:
  `Papers.arxiv_2311_01883.lem_weaklyDomByNontrivConvCombOfESN`,
  `Papers.arxiv_2311_01883.cor_weaklyDomByNontrivConvCombOfESN`,
  `Papers.arxiv_2311_01883.thm_konvergenzaussage_verstaerkt_esn`,
  `Papers.arxiv_2311_01883.thm_konvergenzaussage_verstaerkt_esn_of_isCompact`,
  `Papers.arxiv_2311_01883.thm_konvergenzaussage_verstaerkt_esn_of_isBRO`.
- **Concrete witness**: `Papers.arxiv_2311_01883.exists_nontrivial_multiObjOptPess_witness`.

## Source correspondence

Anchored to `arXiv:2311.01883` file
`ChlumskySchmidtSchoebel_ApproachesForBiobjective_arxive.tex`, Section
`\label{sec:OptPess-multiobjective}`:

- `\eqref{eq:P_U'}` and `\eqref{eq:Pess(x)}`: optimization problem `P(U')` with objective
  `Multiobjective.robustObj f U'` on `X` and pessimization evaluation
  `Multiobjective.robustObj f U x`.
- `\label{lem:upper-setless-bounds}` (`\eqref{helper2}`):
  `Papers.arxiv_2311_01883.lem_upperSetlessBounds`,
  `Papers.arxiv_2311_01883.lem_upperSetlessBounds_of_isCompact`,
  `Papers.arxiv_2311_01883.lem_upperSetlessBounds_of_isCompact_isCompact`.
- `\eqref{eq:WCincluded}`: `Papers.arxiv_2311_01883.HasWorstCaseIncluded`.
- `\label{thm:Konvergenzaussage}`:
  `Papers.arxiv_2311_01883.thm_konvergenzaussage_of_hasWorstCaseIncluded` and
  `Papers.arxiv_2311_01883.thm_konvergenzaussage`.
- `\label{thm:Konvergenzaussage_verstaerkt}`:
  `Papers.arxiv_2311_01883.thm_konvergenzaussage_verstaerkt`.
- `\label{lem:WeaklyDomByNontrivConvCombOfESN}`:
  `Papers.arxiv_2311_01883.lem_weaklyDomByNontrivConvCombOfESN`.
- `\label{cor:WeaklyDomByNontrivConvCombOfESN}`:
  `Papers.arxiv_2311_01883.cor_weaklyDomByNontrivConvCombOfESN`.
- `\label{thm:Konvergenzaussage_verstaerkt-esn}`:
  `Papers.arxiv_2311_01883.thm_konvergenzaussage_verstaerkt_esn`,
  `Papers.arxiv_2311_01883.thm_konvergenzaussage_verstaerkt_esn_of_isCompact`,
  `Papers.arxiv_2311_01883.thm_konvergenzaussage_verstaerkt_esn_of_isBRO`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_01883

open Multiobjective Set
open scoped Pointwise

/-! ### Worst-case inclusion predicate -/

section WorstCaseIncluded

/-- The worst-case inclusion property at decision `x` for uncertainty sets `U'` and `U`:
`robustObj f U' x = robustObj f U x`, i.e., `sup_{ξ ∈ U'} f x ξ i = sup_{ξ ∈ U} f x ξ i` for
every objective `i`. -/
@[expose] def HasWorstCaseIncluded {U_dec Ξ ι : Type*} (f : U_dec → Ξ → ι → ℝ)
    (U' U : Set Ξ) (x : U_dec) : Prop :=
  robustObj f U' x = robustObj f U x

/-- Definitional equality for `Papers.arxiv_2311_01883.HasWorstCaseIncluded`. -/
theorem hasWorstCaseIncluded_def {U_dec Ξ ι : Type*} (f : U_dec → Ξ → ι → ℝ) (U' U : Set Ξ)
    (x : U_dec) :
    HasWorstCaseIncluded f U' U x = (robustObj f U' x = robustObj f U x) := rfl

/-- Logical characterization of `Papers.arxiv_2311_01883.HasWorstCaseIncluded`. -/
@[simp, grind =]
theorem hasWorstCaseIncluded_iff {U_dec Ξ ι : Type*} {f : U_dec → Ξ → ι → ℝ} {U' U : Set Ξ}
    {x : U_dec} :
    HasWorstCaseIncluded f U' U x ↔ robustObj f U' x = robustObj f U x := Iff.rfl

/-- Coordinatewise `robustObj` characterization of `HasWorstCaseIncluded`. -/
theorem hasWorstCaseIncluded_iff_forall_robustObj {U_dec Ξ ι : Type*} {f : U_dec → Ξ → ι → ℝ}
    {U' U : Set Ξ} {x : U_dec} :
    HasWorstCaseIncluded f U' U x ↔ ∀ i, robustObj f U' x i = robustObj f U x i := by
  simp only [hasWorstCaseIncluded_iff, funext_iff]

/-- Coordinatewise `sSup` characterization of `HasWorstCaseIncluded`. -/
theorem hasWorstCaseIncluded_iff_forall_sSup {U_dec Ξ ι : Type*} {f : U_dec → Ξ → ι → ℝ}
    {U' U : Set Ξ} {x : U_dec} :
    HasWorstCaseIncluded f U' U x ↔
      ∀ i, sSup ((fun ξ ↦ f x ξ i) '' U') = sSup ((fun ξ ↦ f x ξ i) '' U) := by
  simp only [hasWorstCaseIncluded_iff_forall_robustObj, robustObj_apply]

/-- Equality projection for `HasWorstCaseIncluded`. -/
theorem HasWorstCaseIncluded.eq {U_dec Ξ ι : Type*} {f : U_dec → Ξ → ι → ℝ} {U' U : Set Ξ}
    {x : U_dec} (h : HasWorstCaseIncluded f U' U x) :
    robustObj f U' x = robustObj f U x := h

/-- Coordinatewise equality projection for `HasWorstCaseIncluded`. -/
theorem HasWorstCaseIncluded.apply {U_dec Ξ ι : Type*} {f : U_dec → Ξ → ι → ℝ} {U' U : Set Ξ}
    {x : U_dec} (h : HasWorstCaseIncluded f U' U x) (i : ι) :
    robustObj f U' x i = robustObj f U x i := congrFun h i

/-- Sufficiency for `HasWorstCaseIncluded` under `U' ⊆ U`: if `f x · i` is bounded above on
`U` for every `i` and each coordinate `robustObj f U x i` is attained (or exceeded) at some
scenario `ξ ∈ U'`, then `HasWorstCaseIncluded f U' U x` holds. -/
theorem hasWorstCaseIncluded_of_forall_exists_mem {U_dec Ξ ι : Type*} {f : U_dec → Ξ → ι → ℝ}
    {U' U : Set Ξ} {x : U_dec} (hsub : U' ⊆ U)
    (hbdd : ∀ i, BddAbove ((fun ξ ↦ f x ξ i) '' U))
    (hatt : ∀ i, ∃ ξ ∈ U', robustObj f U x i ≤ f x ξ i) :
    HasWorstCaseIncluded f U' U x := by
  rw [hasWorstCaseIncluded_iff]
  funext i
  obtain ⟨ξ, hξ, hle⟩ := hatt i
  have h1 : robustObj f U' x i ≤ robustObj f U x i :=
    robustObj_le_of_subset hsub ⟨ξ, hξ⟩ (hbdd i)
  have hbdd' : BddAbove ((fun η ↦ f x η i) '' U') := (hbdd i).mono (Set.image_mono hsub)
  have h2 : robustObj f U x i ≤ robustObj f U' x i :=
    hle.trans (le_robustObj_of_mem hbdd' hξ)
  exact le_antisymm h1 h2

/-- If `U'` is nonempty and compact, `f x · i` is continuous on `U'`, and
`HasWorstCaseIncluded f U' U x` holds, then every coordinate worst-case value `robustObj f U x i`
is attained at some `ξ ∈ U'`. -/
theorem exists_eq_robustObj_of_hasWorstCaseIncluded_of_isCompact {U_dec Ξ ι : Type*}
    [TopologicalSpace Ξ] {f : U_dec → Ξ → ι → ℝ} {U' U : Set Ξ} {x : U_dec}
    (hU' : U'.Nonempty) (hU'_comp : IsCompact U')
    (hcont : ∀ i, ContinuousOn (fun ξ ↦ f x ξ i) U')
    (hwc : HasWorstCaseIncluded f U' U x) (i : ι) :
    ∃ ξ ∈ U', f x ξ i = robustObj f U x i := by
  have hpi : ContinuousOn (fun ξ ↦ f x ξ) U' := continuousOn_pi.mpr hcont
  obtain ⟨ξ, hξ, heq⟩ := exists_eq_robustObj_of_isCompact hU' hU'_comp hpi i
  exact ⟨ξ, hξ, heq.trans (hwc.apply i)⟩

/-- If `U'` is nonempty and finite and `HasWorstCaseIncluded f U' U x` holds, then every
coordinate worst-case value `robustObj f U x i` is attained at some `ξ ∈ U'`. -/
theorem exists_eq_robustObj_of_hasWorstCaseIncluded_of_finite {U_dec Ξ ι : Type*}
    {f : U_dec → Ξ → ι → ℝ} {U' U : Set Ξ} {x : U_dec}
    (hU' : U'.Nonempty) (hU'_fin : U'.Finite) (hwc : HasWorstCaseIncluded f U' U x) (i : ι) :
    ∃ ξ ∈ U', f x ξ i = robustObj f U x i := by
  obtain ⟨ξ, hξ, heq⟩ := exists_eq_robustObj_of_finite hU'_fin hU' x i
  exact ⟨ξ, hξ, heq.trans (hwc.apply i)⟩

end WorstCaseIncluded

/-! ### Upper setless bounds for optimization and pessimization -/

section UpperSetlessBounds

/-- Two-sided upper setless bounds comparing the Pareto frontier of the relaxed problem
`P(U')`, the Pareto frontier of `P(U)`, and the pessimization image of
`paretoSet X (robustObj f U')` under `robustObj f U`. -/
theorem lem_upperSetlessBounds {U_dec Ξ ι : Type*} {f : U_dec → Ξ → ι → ℝ} {X : Set U_dec}
    {U' U : Set Ξ} (hsub : U' ⊆ U) (hU' : U'.Nonempty)
    (hbdd : ∀ x ∈ X, ∀ i, BddAbove ((fun ξ ↦ f x ξ i) '' U))
    (hdom' : HasDominationProperty X (robustObj f U'))
    (hdom : HasDominationProperty X (robustObj f U)) :
    UpperSetlessLe (robustObj f U' '' paretoSet X (robustObj f U'))
        (paretoFront X (robustObj f U)) ∧
      UpperSetlessLe (paretoFront X (robustObj f U))
        (robustObj f U '' paretoSet X (robustObj f U')) :=
  upperSetlessLe_robustObj_bounds hsub hU' hbdd hdom' hdom

/-- Compact-`U` corollary of `lem_upperSetlessBounds`: upper boundedness of `f x · i` on `U` is
derived automatically from compactness of `U` and continuity in `ξ`. -/
theorem lem_upperSetlessBounds_of_isCompact {U_dec Ξ ι : Type*} [TopologicalSpace Ξ]
    {f : U_dec → Ξ → ι → ℝ} {X : Set U_dec} {U' U : Set Ξ} (hsub : U' ⊆ U)
    (hU' : U'.Nonempty) (hU_comp : IsCompact U)
    (hcont : ∀ x ∈ X, ∀ i, ContinuousOn (fun ξ ↦ f x ξ i) U)
    (hdom' : HasDominationProperty X (robustObj f U'))
    (hdom : HasDominationProperty X (robustObj f U)) :
    UpperSetlessLe (robustObj f U' '' paretoSet X (robustObj f U'))
        (paretoFront X (robustObj f U)) ∧
      UpperSetlessLe (paretoFront X (robustObj f U))
        (robustObj f U '' paretoSet X (robustObj f U')) :=
  lem_upperSetlessBounds hsub hU'
    (fun x hx i ↦ hU_comp.bddAbove_image (hcont x hx i)) hdom' hdom

/-- Full compact-continuous corollary of `lem_upperSetlessBounds`: when `X`, `U'`, `U` are
compact (`U'` nonempty), `ι` is finite, and `f` is jointly continuous on `X ×ˢ U`, both
domination properties and upper boundedness hold automatically. -/
theorem lem_upperSetlessBounds_of_isCompact_isCompact {U_dec Ξ ι : Type*}
    [TopologicalSpace U_dec] [TopologicalSpace Ξ] [Finite ι] {f : U_dec → Ξ → ι → ℝ}
    {X : Set U_dec} {U' U : Set Ξ} (hsub : U' ⊆ U) (hU' : U'.Nonempty)
    (hX_comp : IsCompact X) (hU'_comp : IsCompact U') (hU_comp : IsCompact U)
    (hcont : ContinuousOn (fun p : U_dec × Ξ ↦ f p.1 p.2) (X ×ˢ U)) :
    UpperSetlessLe (robustObj f U' '' paretoSet X (robustObj f U'))
        (paretoFront X (robustObj f U)) ∧
      UpperSetlessLe (paretoFront X (robustObj f U))
        (robustObj f U '' paretoSet X (robustObj f U')) := by
  have hcont' : ContinuousOn (fun p : U_dec × Ξ ↦ f p.1 p.2) (X ×ˢ U') :=
    hcont.mono (Set.prod_mono_right hsub)
  have hdom' : HasDominationProperty X (robustObj f U') :=
    hasDominationProperty_robustObj_of_isCompact_isCompact hX_comp hU' hU'_comp hcont'
  have hdom : HasDominationProperty X (robustObj f U) :=
    hasDominationProperty_robustObj_of_isCompact_isCompact hX_comp (hU'.mono hsub) hU_comp hcont
  have hcoord : ∀ x ∈ X, ∀ i, ContinuousOn (fun ξ ↦ f x ξ i) U := fun x hx i ↦
    (continuous_apply i).comp_continuousOn
      (hcont.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hξ ↦ ⟨hx, hξ⟩)
  exact lem_upperSetlessBounds_of_isCompact hsub hU' hU_comp hcoord hdom' hdom

end UpperSetlessBounds

/-! ### Convergence results for Pareto-efficient solutions and representative sets -/

section ParetoConvergence

/-- First part of the convergence theorem: if `U' ⊆ U` is nonempty, `f x' · i` is bounded above
on `U` for all `x' ∈ X`, and `x ∈ X` satisfies `HasWorstCaseIncluded f U' U x`, then Pareto
efficiency of `x` for `P(U')` implies Pareto efficiency of `x` for `P(U)`. -/
theorem thm_konvergenzaussage_of_hasWorstCaseIncluded {U_dec Ξ ι : Type*}
    {f : U_dec → Ξ → ι → ℝ} {X : Set U_dec} {U' U : Set Ξ} {x : U_dec} (hsub : U' ⊆ U)
    (hU' : U'.Nonempty) (hbdd : ∀ x' ∈ X, ∀ i, BddAbove ((fun ξ ↦ f x' ξ i) '' U))
    (hx : x ∈ X) (hwc : HasWorstCaseIncluded f U' U x)
    (heff' : IsEfficient X (robustObj f U') x) :
    IsEfficient X (robustObj f U) x := by
  refine ⟨hx, fun x' hx' hlt ↦ ?_⟩
  have hle : robustObj f U' x' ≤ robustObj f U x' :=
    robustObj_le_robustObj_of_subset hsub hU' (hbdd x' hx')
  have hlt' : robustObj f U' x' < robustObj f U' x :=
    (hle.trans_lt hlt).trans_eq hwc.eq.symm
  exact heff'.not_lt hx' hlt'

/-- Second part of the convergence theorem: if `U' ⊆ U` is nonempty, `f x' · i` is bounded
above on `U` for all `x' ∈ X`, `P(U')` satisfies the domination property, and every efficient
solution `x' ∈ X` of `P(U')` satisfies `HasWorstCaseIncluded f U' U x'`, then efficiency for
`P(U')` and efficiency for `P(U)` coincide at `x ∈ X`. -/
theorem thm_konvergenzaussage {U_dec Ξ ι : Type*} {f : U_dec → Ξ → ι → ℝ} {X : Set U_dec}
    {U' U : Set Ξ} {x : U_dec} (hsub : U' ⊆ U) (hU' : U'.Nonempty)
    (hbdd : ∀ x' ∈ X, ∀ i, BddAbove ((fun ξ ↦ f x' ξ i) '' U)) (hx : x ∈ X)
    (hdom' : HasDominationProperty X (robustObj f U'))
    (hwc : ∀ x' ∈ X, IsEfficient X (robustObj f U') x' → HasWorstCaseIncluded f U' U x') :
    IsEfficient X (robustObj f U') x ↔ IsEfficient X (robustObj f U) x := by
  constructor
  · intro heff'
    exact thm_konvergenzaussage_of_hasWorstCaseIncluded hsub hU' hbdd hx (hwc x hx heff') heff'
  · intro heff
    by_contra hnot
    have hnotpf : robustObj f U' x ∉ paretoFront X (robustObj f U') := by
      intro hpf
      obtain ⟨x', hx'_eff, hx'_eq⟩ := mem_paretoFront_iff.mp hpf
      exact hnot ⟨hx, fun u hu hlt ↦ hx'_eff.not_lt hu (hx'_eq ▸ hlt)⟩
    obtain ⟨y', hy', hlt'⟩ := hdom' (robustObj f U' x) ⟨⟨x, hx, rfl⟩, hnotpf⟩
    obtain ⟨x', hx'_eff, rfl⟩ := mem_paretoFront_iff.mp hy'
    have hwc' : HasWorstCaseIncluded f U' U x' := hwc x' hx'_eff.mem hx'_eff
    have hle : robustObj f U' x ≤ robustObj f U x :=
      robustObj_le_robustObj_of_subset hsub hU' (hbdd x hx)
    have hlt : robustObj f U x' < robustObj f U x := by
      rw [← hwc'.eq]
      exact hlt'.trans_le hle
    exact heff.not_lt hx'_eff.mem hlt

/-- Strengthened convergence theorem using a representative set `R'` of efficient solutions for
`P(U')`: if both `P(U)` and `P(U')` satisfy the domination property and every `x ∈ R'` satisfies
`HasWorstCaseIncluded f U' U x`, then (i) every `x ∈ R'` is efficient for `P(U)`, (ii) every
efficient solution `x ∈ X` of `P(U)` is efficient for `P(U')`, and (iii) `R'` is a representative
set of efficient solutions for `P(U)`. -/
theorem thm_konvergenzaussage_verstaerkt {U_dec Ξ ι : Type*} {f : U_dec → Ξ → ι → ℝ}
    {X : Set U_dec} {U' U : Set Ξ} {R' : Set U_dec} (hsub : U' ⊆ U) (hU' : U'.Nonempty)
    (hbdd : ∀ x ∈ X, ∀ i, BddAbove ((fun ξ ↦ f x ξ i) '' U))
    (hdom : HasDominationProperty X (robustObj f U))
    (hdom' : HasDominationProperty X (robustObj f U'))
    (hrep' : IsRepresentativeSet X (robustObj f U') R')
    (hwc : ∀ x ∈ R', HasWorstCaseIncluded f U' U x) :
    (∀ x ∈ R', IsEfficient X (robustObj f U) x) ∧
      (∀ x ∈ X, IsEfficient X (robustObj f U) x → IsEfficient X (robustObj f U') x) ∧
      IsRepresentativeSet X (robustObj f U) R' := by
  have hi : ∀ x ∈ R', IsEfficient X (robustObj f U) x := fun x hxR ↦
    thm_konvergenzaussage_of_hasWorstCaseIncluded hsub hU' hbdd (hrep'.subset hxR) (hwc x hxR)
      (hrep'.isEfficient_of_mem hxR)
  have hii : ∀ x ∈ X, IsEfficient X (robustObj f U) x → IsEfficient X (robustObj f U') x := by
    intro x hx heff
    by_contra hnot
    have hnotpf : robustObj f U' x ∉ paretoFront X (robustObj f U') := by
      intro hpf
      obtain ⟨x', hx'_eff, hx'_eq⟩ := mem_paretoFront_iff.mp hpf
      exact hnot ⟨hx, fun u hu hlt ↦ hx'_eff.not_lt hu (hx'_eq ▸ hlt)⟩
    obtain ⟨y', hy', hlt'⟩ := hdom' (robustObj f U' x) ⟨⟨x, hx, rfl⟩, hnotpf⟩
    rw [← hrep'.image_eq] at hy'
    obtain ⟨x', hx'R, rfl⟩ := hy'
    have hle : robustObj f U' x ≤ robustObj f U x :=
      robustObj_le_robustObj_of_subset hsub hU' (hbdd x hx)
    have hlt : robustObj f U x' < robustObj f U x := by
      rw [← (hwc x' hx'R).eq]
      exact hlt'.trans_le hle
    exact heff.not_lt (hrep'.subset hx'R) hlt
  have hiii : IsRepresentativeSet X (robustObj f U) R' := by
    refine ⟨hrep'.subset, Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨x, hxR, rfl⟩
      exact mem_paretoFront_iff.mpr ⟨x, hi x hxR, rfl⟩
    · intro y hy
      obtain ⟨y', hy', hy'_le⟩ := (lem_upperSetlessBounds hsub hU' hbdd hdom' hdom).1 y hy
      rw [← paretoFront_def, ← hrep'.image_eq] at hy'
      obtain ⟨x', hx'R, rfl⟩ := hy'
      obtain ⟨x, hx_eff, rfl⟩ := mem_paretoFront_iff.mp hy
      have hle : robustObj f U x' ≤ robustObj f U x := by
        rw [← (hwc x' hx'R).eq]
        exact hy'_le
      have heq : robustObj f U x' = robustObj f U x :=
        eq_of_le_of_not_lt hle (hx_eff.not_lt (hrep'.subset hx'R))
      exact ⟨x', hx'R, heq⟩
  exact ⟨hi, hii, hiii⟩

end ParetoConvergence

/-! ### Lower convex hull and extreme supported convergence -/

section ExtremeSupportedConvergence

/-- For any compact objective image `Y ⊆ ι → ℝ` (`[Finite ι]`) with finite nonempty extreme
supported nondominated set `extremeSupportedNondominatedSet Y`, every `y ∈ Y` lies in
`convexHull ℝ (extremeSupportedNondominatedSet Y) + {d | 0 ≤ d}`. -/
theorem lem_weaklyDomByNontrivConvCombOfESN {ι : Type*} [Finite ι] {Y : Set (ι → ℝ)}
    (hY_comp : IsCompact Y) (hESN_fin : (extremeSupportedNondominatedSet Y).Finite)
    (hESN_ne : (extremeSupportedNondominatedSet Y).Nonempty) :
    Y ⊆ convexHull ℝ (extremeSupportedNondominatedSet Y) + {d : ι → ℝ | (0 : ι → ℝ) ≤ d} :=
  subset_convexHull_extremeSupportedNondominatedSet_add_orthant hY_comp hESN_fin hESN_ne

/-- Under the hypotheses of `lem_weaklyDomByNontrivConvCombOfESN`, every point
`y ∈ Y \ extremeSupportedNondominatedSet Y` is weakly dominated by a convex combination of
points in `extremeSupportedNondominatedSet Y \ {y}`. -/
theorem cor_weaklyDomByNontrivConvCombOfESN {ι : Type*} [Finite ι] {Y : Set (ι → ℝ)}
    (hY_comp : IsCompact Y) (hESN_fin : (extremeSupportedNondominatedSet Y).Finite)
    (hESN_ne : (extremeSupportedNondominatedSet Y).Nonempty) {y : ι → ℝ}
    (hy : y ∈ Y \ extremeSupportedNondominatedSet Y) :
    ∃ (m : ℕ) (_ : 1 ≤ m) (α : Fin m → ℝ) (v : Fin m → ι → ℝ),
      (∀ k, 0 ≤ α k) ∧ ∑ k, α k = 1 ∧
        (∀ k, v k ∈ extremeSupportedNondominatedSet Y \ {y}) ∧ ∑ k, α k • v k ≤ y :=
  exists_fin_convex_comb_extremeSupportedNondominatedSet_le hY_comp hESN_fin hESN_ne hy

/-- Strengthened convergence theorem for extreme supported efficient solutions: under
domination properties for `P(U)` and `P(U')`, compactness of `robustObj f U' '' X`, and a finite
extreme supported representative set `R'` for `P(U')` satisfying `HasWorstCaseIncluded f U' U x`
for all `x ∈ R'`, we obtain (i) every `x ∈ R'` is extreme supported efficient for `P(U)`,
(ii) every extreme supported efficient solution `x ∈ X` for `P(U)` is extreme supported efficient
for `P(U')`, and (iii) `R'` is an extreme supported representative set for `P(U)`. -/
theorem thm_konvergenzaussage_verstaerkt_esn {U_dec Ξ ι : Type*} [Finite ι]
    {f : U_dec → Ξ → ι → ℝ} {X : Set U_dec} {U' U : Set Ξ} {R' : Set U_dec} (hsub : U' ⊆ U)
    (hU' : U'.Nonempty) (hbdd : ∀ x ∈ X, ∀ i, BddAbove ((fun ξ ↦ f x ξ i) '' U))
    (hdom : HasDominationProperty X (robustObj f U))
    (hdom' : HasDominationProperty X (robustObj f U'))
    (hY'_comp : IsCompact (robustObj f U' '' X)) (hR'_fin : R'.Finite)
    (hrep' : IsExtremeSupportedRepresentativeSet X (robustObj f U') R')
    (hwc : ∀ x ∈ R', HasWorstCaseIncluded f U' U x) :
    (∀ x ∈ R', IsExtremeSupportedEfficient X (robustObj f U) x) ∧
      (∀ x ∈ X,
        IsExtremeSupportedEfficient X (robustObj f U) x →
          IsExtremeSupportedEfficient X (robustObj f U') x) ∧
      IsExtremeSupportedRepresentativeSet X (robustObj f U) R' := by
  have hi : ∀ x ∈ R', IsExtremeSupportedEfficient X (robustObj f U) x := by
    intro x hxR
    have hx : x ∈ X := hrep'.subset hxR
    have hx_ese' : IsExtremeSupportedEfficient X (robustObj f U') x :=
      hrep'.isExtremeSupportedEfficient_of_mem hxR
    have hx_eff : IsEfficient X (robustObj f U) x :=
      thm_konvergenzaussage_of_hasWorstCaseIncluded hsub hU' hbdd hx (hwc x hxR)
        hx_ese'.isEfficient
    refine ⟨hx, ?_⟩
    rw [isExtremeSupportedNondominated_iff_not_exists_fin]
    have hx_pf : robustObj f U x ∈ paretoFrontSet (robustObj f U '' X) := by
      rw [← paretoFront_eq_paretoFrontSet]
      exact mem_paretoFront_iff.mpr ⟨x, hx_eff, rfl⟩
    refine ⟨hx_pf, ?_⟩
    rintro ⟨m, hm, α, v, hα₀, hα₁, hv, hle⟩
    have hv_ex : ∀ k : Fin m, ∃ xk, IsEfficient X (robustObj f U) xk ∧ robustObj f U xk = v k :=
      fun k ↦ by
        have hmem : v k ∈ paretoFront X (robustObj f U) := by
          rw [paretoFront_eq_paretoFrontSet]
          exact (hv k).1
        exact mem_paretoFront_iff.mp hmem
    choose x' hx'_eff hx'_eq using hv_ex
    by_cases heq_some : ∃ k : Fin m, robustObj f U' (x' k) = robustObj f U' x
    · obtain ⟨k, hk⟩ := heq_some
      have hle_k : robustObj f U x ≤ robustObj f U (x' k) := by
        rw [(hwc x hxR).eq.symm, ← hk]
        exact robustObj_le_robustObj_of_subset hsub hU' (hbdd (x' k) (hx'_eff k).mem)
      have heq_k : robustObj f U x = robustObj f U (x' k) :=
        eq_of_le_of_not_lt hle_k ((hx'_eff k).not_lt hx)
      exact (hv k).2 ((hx'_eq k).symm.trans heq_k.symm)
    · push Not at heq_some
      have hch_mem :
          ∑ k : Fin m, α k • robustObj f U' (x' k) ∈
            convexHull ℝ (robustObj f U' '' X \ {robustObj f U' x}) :=
        (convex_convexHull ℝ _).sum_mem (fun k _ ↦ hα₀ k) hα₁ fun k _ ↦
          subset_convexHull ℝ _ ⟨⟨x' k, (hx'_eff k).mem, rfl⟩, heq_some k⟩
      have hch_le : ∑ k : Fin m, α k • robustObj f U' (x' k) ≤ robustObj f U' x := by
        intro i
        have hterm :
            ∀ k : Fin m, α k * robustObj f U' (x' k) i ≤ α k * robustObj f U (x' k) i :=
          fun k ↦ mul_le_mul_of_nonneg_left
            (robustObj_le_robustObj_of_subset hsub hU' (hbdd (x' k) (hx'_eff k).mem) i) (hα₀ k)
        calc
          (∑ k : Fin m, α k • robustObj f U' (x' k)) i =
              ∑ k : Fin m, α k * robustObj f U' (x' k) i := by
                simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          _ ≤ ∑ k : Fin m, α k * robustObj f U (x' k) i := Finset.sum_le_sum fun k _ ↦ hterm k
          _ = (∑ k : Fin m, α k • v k) i := by
                simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hx'_eq]
          _ ≤ robustObj f U x i := hle i
          _ = robustObj f U' x i := (hwc x hxR).apply i |>.symm
      have hdom_u' :
          UpperSetlessLe (paretoFrontSet (robustObj f U' '' X)) (robustObj f U' '' X) :=
        hasDominationProperty_iff_upperSetlessLe_paretoFrontSet.mp hdom'
      have hnot_ex :=
        ((isExtremeSupportedNondominated_iff_not_exists_le_convexHull hdom_u').mp
          hx_ese'.isExtremeSupportedNondominated).2
      exact hnot_ex ⟨_, hch_mem, hch_le⟩
  have hii :
      ∀ x ∈ X,
        IsExtremeSupportedEfficient X (robustObj f U) x →
          IsExtremeSupportedEfficient X (robustObj f U') x := by
    intro x hx hx_ese
    by_contra hnot
    have hy_mem :
        robustObj f U' x ∈
          (robustObj f U' '' X) \ extremeSupportedNondominatedSet (robustObj f U' '' X) := by
      refine ⟨⟨x, hx, rfl⟩, fun hes ↦ hnot ⟨hx, hes⟩⟩
    have hESN'_fin : (extremeSupportedNondominatedSet (robustObj f U' '' X)).Finite := by
      rw [← hrep'.image_eq]
      exact hR'_fin.image (robustObj f U')
    have hESN'_ne : (extremeSupportedNondominatedSet (robustObj f U' '' X)).Nonempty :=
      exists_mem_extremeSupportedNondominatedSet_of_isCompact ⟨robustObj f U' x, x, hx, rfl⟩
        hY'_comp
    obtain ⟨m, hm, α, v, hα₀, hα₁, hv, hle⟩ :=
      cor_weaklyDomByNontrivConvCombOfESN hY'_comp hESN'_fin hESN'_ne hy_mem
    have hv_ex : ∀ k : Fin m, ∃ xk ∈ R', robustObj f U' xk = v k := fun k ↦ by
      have hmem : v k ∈ robustObj f U' '' R' := by
        rw [hrep'.image_eq]
        exact (hv k).1
      exact hmem
    choose x' hx'R hx'_eq using hv_ex
    by_cases heq_some : ∃ k : Fin m, robustObj f U (x' k) = robustObj f U x
    · obtain ⟨k, hk⟩ := heq_some
      have hx'_eff' : IsEfficient X (robustObj f U') (x' k) :=
        (hrep'.isExtremeSupportedEfficient_of_mem (hx'R k)).isEfficient
      have hle_k : robustObj f U' x ≤ robustObj f U' (x' k) := by
        calc
          robustObj f U' x ≤ robustObj f U x :=
            robustObj_le_robustObj_of_subset hsub hU' (hbdd x hx)
          _ = robustObj f U (x' k) := hk.symm
          _ = robustObj f U' (x' k) := (hwc (x' k) (hx'R k)).eq.symm
      have heq_k : robustObj f U' x = robustObj f U' (x' k) :=
        eq_of_le_of_not_lt hle_k (hx'_eff'.not_lt hx)
      exact (hv k).2 ((hx'_eq k).symm.trans heq_k.symm)
    · push Not at heq_some
      have hch_mem :
          ∑ k : Fin m, α k • robustObj f U (x' k) ∈
            convexHull ℝ (robustObj f U '' X \ {robustObj f U x}) :=
        (convex_convexHull ℝ _).sum_mem (fun k _ ↦ hα₀ k) hα₁ fun k _ ↦
          subset_convexHull ℝ _ ⟨⟨x' k, hrep'.subset (hx'R k), rfl⟩, heq_some k⟩
      have hch_le : ∑ k : Fin m, α k • robustObj f U (x' k) ≤ robustObj f U x := by
        intro i
        have hconv_le : (∑ k : Fin m, α k • v k) i ≤ robustObj f U' x i := hle i
        calc
          (∑ k : Fin m, α k • robustObj f U (x' k)) i =
              ∑ k : Fin m, α k * robustObj f U (x' k) i := by
                simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          _ = ∑ k : Fin m, α k * robustObj f U' (x' k) i := by
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [(hwc (x' k) (hx'R k)).apply i]
          _ = (∑ k : Fin m, α k • v k) i := by
                simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hx'_eq]
          _ ≤ robustObj f U' x i := hconv_le
          _ ≤ robustObj f U x i := robustObj_le_robustObj_of_subset hsub hU' (hbdd x hx) i
      have hdom_u : UpperSetlessLe (paretoFrontSet (robustObj f U '' X)) (robustObj f U '' X) :=
        hasDominationProperty_iff_upperSetlessLe_paretoFrontSet.mp hdom
      have hnot_ex :=
        ((isExtremeSupportedNondominated_iff_not_exists_le_convexHull hdom_u).mp
          hx_ese.isExtremeSupportedNondominated).2
      exact hnot_ex ⟨_, hch_mem, hch_le⟩
  have hiii : IsExtremeSupportedRepresentativeSet X (robustObj f U) R' := by
    refine ⟨hrep'.subset, Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨x, hxR, rfl⟩
      exact (hi x hxR).isExtremeSupportedNondominated
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := extremeSupportedNondominatedSet_subset _ hy
      have hx_ese : IsExtremeSupportedEfficient X (robustObj f U) x := ⟨hx, hy⟩
      have hx_ese' : IsExtremeSupportedEfficient X (robustObj f U') x := hii x hx hx_ese
      have hy' : robustObj f U' x ∈ extremeSupportedNondominatedSet (robustObj f U' '' X) :=
        hx_ese'.isExtremeSupportedNondominated
      rw [← hrep'.image_eq] at hy'
      obtain ⟨x', hx'R, hx'eq⟩ := hy'
      have hle : robustObj f U x' ≤ robustObj f U x := by
        rw [← (hwc x' hx'R).eq, hx'eq]
        exact robustObj_le_robustObj_of_subset hsub hU' (hbdd x hx)
      have heq : robustObj f U x' = robustObj f U x :=
        eq_of_le_of_not_lt hle (hx_ese.isEfficient.not_lt (hrep'.subset hx'R))
      exact ⟨x', hx'R, heq⟩
  exact ⟨hi, hii, hiii⟩

/-- Compact-continuous corollary of `thm_konvergenzaussage_verstaerkt_esn`: when `X`, `U'`, `U`
are compact (`U'` nonempty), `ι` is finite, and `f` is jointly continuous on `X ×ˢ U`,
`IsCompact (robustObj f U' '' X)` and both domination properties hold automatically. -/
theorem thm_konvergenzaussage_verstaerkt_esn_of_isCompact {U_dec Ξ ι : Type*}
    [TopologicalSpace U_dec] [TopologicalSpace Ξ] [Finite ι] {f : U_dec → Ξ → ι → ℝ}
    {X : Set U_dec} {U' U : Set Ξ} {R' : Set U_dec} (hsub : U' ⊆ U) (hU' : U'.Nonempty)
    (hX_comp : IsCompact X) (hU'_comp : IsCompact U') (hU_comp : IsCompact U)
    (hcont : ContinuousOn (fun p : U_dec × Ξ ↦ f p.1 p.2) (X ×ˢ U)) (hR'_fin : R'.Finite)
    (hrep' : IsExtremeSupportedRepresentativeSet X (robustObj f U') R')
    (hwc : ∀ x ∈ R', HasWorstCaseIncluded f U' U x) :
    (∀ x ∈ R', IsExtremeSupportedEfficient X (robustObj f U) x) ∧
      (∀ x ∈ X,
        IsExtremeSupportedEfficient X (robustObj f U) x →
          IsExtremeSupportedEfficient X (robustObj f U') x) ∧
      IsExtremeSupportedRepresentativeSet X (robustObj f U) R' := by
  have hcont' : ContinuousOn (fun p : U_dec × Ξ ↦ f p.1 p.2) (X ×ˢ U') :=
    hcont.mono (Set.prod_mono_right hsub)
  have hbdd : ∀ x ∈ X, ∀ i, BddAbove ((fun ξ ↦ f x ξ i) '' U) := fun x hx i ↦
    hU_comp.bddAbove_image
      ((continuous_apply i).comp_continuousOn
        (hcont.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hξ ↦ ⟨hx, hξ⟩))
  have hdom : HasDominationProperty X (robustObj f U) :=
    hasDominationProperty_robustObj_of_isCompact_isCompact hX_comp (hU'.mono hsub) hU_comp hcont
  have hdom' : HasDominationProperty X (robustObj f U') :=
    hasDominationProperty_robustObj_of_isCompact_isCompact hX_comp hU' hU'_comp hcont'
  have hY'_comp : IsCompact (robustObj f U' '' X) :=
    hX_comp.image_of_continuousOn (continuousOn_robustObj_of_isCompact hU' hU'_comp hcont')
  exact thm_konvergenzaussage_verstaerkt_esn hsub hU' hbdd hdom hdom' hY'_comp hR'_fin hrep' hwc

/-- `(BRO)` corollary of `thm_konvergenzaussage_verstaerkt_esn`: for any `(BRO)` instance
`IsBRO P k U f` and any nonempty finite subset `U' ⊆ U`, compactness of `robustObj f U' '' X` and
both domination properties follow automatically from `Preliminaries`. -/
theorem thm_konvergenzaussage_verstaerkt_esn_of_isBRO {n m : ℕ} {P : Set (Fin n → ℝ)} {k : ℕ}
    {U U' : Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ}
    {R' : Set (Fin n → ℝ)} (hbro : IsBRO P k U f) (hsub : U' ⊆ U) (hU'_fin : U'.Finite)
    (hU'_ne : U'.Nonempty) (hR'_fin : R'.Finite)
    (hrep' : IsExtremeSupportedRepresentativeSet (broFeasibleSet P k) (robustObj f U') R')
    (hwc : ∀ x ∈ R', HasWorstCaseIncluded f U' U x) :
    (∀ x ∈ R', IsExtremeSupportedEfficient (broFeasibleSet P k) (robustObj f U) x) ∧
      (∀ x ∈ broFeasibleSet P k,
        IsExtremeSupportedEfficient (broFeasibleSet P k) (robustObj f U) x →
          IsExtremeSupportedEfficient (broFeasibleSet P k) (robustObj f U') x) ∧
      IsExtremeSupportedRepresentativeSet (broFeasibleSet P k) (robustObj f U) R' := by
  have hf := hbro.isBROFiniteObj
  have hjoint : ContinuousOn (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ f p.1 p.2)
      (broFeasibleSet P k ×ˢ U) :=
    continuousOn_prod_of_isLinearMap_continuousOn hf.1 hf.2
  exact thm_konvergenzaussage_verstaerkt_esn_of_isCompact hsub hU'_ne hbro.isCompact_feasible
    hU'_fin.isCompact hbro.isCompact_U hjoint hR'_fin hrep' hwc

end ExtremeSupportedConvergence

/-! ### Concrete mixed-integer `(BRO)` witness -/

section Witness

private lemma isCompactPolyhedron_Icc {n : ℕ} {a b : Fin n → ℝ} (hab : a ≤ b) :
    Convex.IsCompactPolyhedron (Set.Icc a b) := by
  have hne : (Set.Icc a b).Nonempty := ⟨a, Set.left_mem_Icc.mpr hab⟩
  have hcomp : IsCompact (Set.Icc a b) := by
    rw [← Set.pi_univ_Icc]
    exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  let l : Fin (n + n) → StrongDual ℝ (Fin n → ℝ) := fun r ↦
    Sum.elim (fun i ↦ ContinuousLinearMap.proj i) (fun i ↦ -ContinuousLinearMap.proj i)
      (finSumFinEquiv.symm r)
  let c : Fin (n + n) → ℝ := fun r ↦ Sum.elim b (-a) (finSumFinEquiv.symm r)
  have heq : Set.Icc a b = ⋂ r : Fin (n + n), (l r).supportingHalfspace (c r) := by
    ext x
    simp only [Set.mem_Icc, Set.mem_iInter, ContinuousLinearMap.mem_supportingHalfspace_iff,
      Pi.le_def]
    constructor
    · intro ⟨ha, hb⟩ r
      cases hr : finSumFinEquiv.symm r with
      | inl i => simp [l, c, hr, hb i]
      | inr i => simp [l, c, hr, ha i]
    · intro h
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · have hi := h (finSumFinEquiv (Sum.inr i))
        dsimp only [l, c] at hi
        rw [Equiv.symm_apply_apply] at hi
        simpa using hi
      · have hi := h (finSumFinEquiv (Sum.inl i))
        dsimp only [l, c] at hi
        rw [Equiv.symm_apply_apply] at hi
        simpa using hi
  exact Convex.isCompactPolyhedron_iff_exists_halfspace.mpr ⟨hne, hcomp, n + n, l, c, heq⟩

/-- Concrete non-degenerate mixed-integer `(BRO)` witness verifying joint satisfiability of
`IsBRO`, strict uncertainty-set inclusion `U' ⊊ U`, `HasWorstCaseIncluded`,
`lem_upperSetlessBounds`, and `thm_konvergenzaussage_verstaerkt_esn_of_isBRO`: with
`X = {1, 2} × [0, 1]`, `U = [-1, 1]`, `U' = {-1, 1}`, and bilinear objectives attaining distinct
worst-case scenarios `-1` and `1`, the 3-point set `R' = {![1, 1], ![1, 0], ![2, 0]}` is an
extreme supported representative set for both `P(U')` and `P(U)`. -/
theorem exists_nontrivial_multiObjOptPess_witness :
    ∃ (P : Set (Fin 2 → ℝ)) (U U' : Set (Fin 1 → ℝ))
      (f : (Fin 2 → ℝ) → (Fin 1 → ℝ) → Fin 2 → ℝ) (R' : Set (Fin 2 → ℝ)),
      let X := broFeasibleSet P 1
      U' ⊆ U ∧
      (fun _ : Fin 1 ↦ (0 : ℝ)) ∈ U \ U' ∧
      IsBRO P 1 U f ∧
      (![(1 : ℝ), 1 / 2] ∈ X \ R') ∧
      (![(2 : ℝ), 1] ∈ X \ R') ∧
      R'.Finite ∧
      IsExtremeSupportedRepresentativeSet X (robustObj f U') R' ∧
      (∀ x ∈ R', HasWorstCaseIncluded f U' U x) ∧
      (UpperSetlessLe (robustObj f U' '' paretoSet X (robustObj f U'))
          (paretoFront X (robustObj f U)) ∧
        UpperSetlessLe (paretoFront X (robustObj f U))
          (robustObj f U '' paretoSet X (robustObj f U'))) ∧
      IsExtremeSupportedRepresentativeSet X (robustObj f U) R' := by
  let aP : Fin 2 → ℝ := ![1, 0]
  let bP : Fin 2 → ℝ := ![2, 1]
  let P : Set (Fin 2 → ℝ) := Set.Icc aP bP
  let X : Set (Fin 2 → ℝ) := broFeasibleSet P 1
  let U : Set (Fin 1 → ℝ) := Set.Icc (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (1 : ℝ))
  let xiNeg : Fin 1 → ℝ := fun _ ↦ -1
  let xiPos : Fin 1 → ℝ := fun _ ↦ 1
  let U' : Set (Fin 1 → ℝ) := {xiNeg, xiPos}
  let f : (Fin 2 → ℝ) → (Fin 1 → ℝ) → Fin 2 → ℝ := fun x ξ i ↦
    if i = 0 then x 0 - x 1 - (1 / 2) * ξ 0 * x 1
    else -x 0 + 3 * x 1 + (1 / 2) * ξ 0 * x 1
  let g : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x ↦ ![x 0 - x 1 / 2, -x 0 + 7 * x 1 / 2]
  let xA : Fin 2 → ℝ := ![1, 1]
  let xB : Fin 2 → ℝ := ![1, 0]
  let xC : Fin 2 → ℝ := ![2, 0]
  let R' : Set (Fin 2 → ℝ) := {xA, xB, xC}
  have hP : Convex.IsCompactPolyhedron P := isCompactPolyhedron_Icc (fun i ↦ by
    fin_cases i <;> norm_num [aP, bP])
  have hU : Convex.IsCompactPolyhedron U := isCompactPolyhedron_Icc (fun _ ↦ by norm_num)
  have hsub : U' ⊆ U := by
    intro ξ hξ
    rcases hξ with rfl | rfl <;> exact ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
  have hU'_fin : U'.Finite := (Set.finite_singleton xiPos).insert xiNeg
  have hU'_ne : U'.Nonempty := ⟨xiNeg, Set.mem_insert xiNeg _⟩
  have hzero_U : (fun _ : Fin 1 ↦ (0 : ℝ)) ∈ U \ U' := by
    refine ⟨⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩, fun h ↦ ?_⟩
    rcases h with h | h
    · have h0 := congrFun h 0; simp [xiNeg] at h0
    · have h0 := congrFun h 0; simp [xiPos] at h0
  have hX_char :
      ∀ x, x ∈ X ↔ (x 0 = 1 ∨ x 0 = 2) ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 := fun x ↦ by
    simp only [X, mem_broFeasibleSet_iff, P, Set.mem_Icc, Pi.le_def, Fin.forall_fin_two]
    constructor
    · rintro ⟨⟨ha, hb⟩, hint⟩
      obtain ⟨z, hz⟩ := hint.1 (by decide)
      have hz1 : (1 : ℤ) ≤ z := by exact_mod_cast (hz ▸ ha.1 : (1 : ℝ) ≤ z)
      have hz2 : z ≤ (2 : ℤ) := by exact_mod_cast (hz ▸ hb.1 : (z : ℝ) ≤ 2)
      rcases (by omega : z = 1 ∨ z = 2) with rfl | rfl
      · exact ⟨Or.inl (by simpa using hz.symm), ha.2, hb.2⟩
      · exact ⟨Or.inr (by simpa using hz.symm), ha.2, hb.2⟩
    · rintro ⟨hx0, hx1_0, hx1_1⟩
      refine ⟨⟨⟨?_, hx1_0⟩, ⟨?_, hx1_1⟩⟩, ⟨fun _ ↦ ?_, fun h ↦ absurd h (by decide)⟩⟩
      · rcases hx0 with h | h <;> norm_num [aP, h]
      · rcases hx0 with h | h <;> norm_num [bP, h]
      · rcases hx0 with h | h
        · exact ⟨1, by simpa using h.symm⟩
        · exact ⟨2, by simpa using h.symm⟩
  have hxA_X : xA ∈ X := (hX_char xA).mpr ⟨Or.inl rfl, by norm_num [xA], by norm_num [xA]⟩
  have hxB_X : xB ∈ X := (hX_char xB).mpr ⟨Or.inl rfl, by norm_num [xB], by norm_num [xB]⟩
  have hxC_X : xC ∈ X := (hX_char xC).mpr ⟨Or.inr rfl, by norm_num [xC], by norm_num [xC]⟩
  have hmid_X : ![(1 : ℝ), 1 / 2] ∈ X \ R' := by
    refine ⟨(hX_char _).mpr ⟨Or.inl rfl, by norm_num, by norm_num⟩, fun h ↦ ?_⟩
    rcases h with h | h | h
    · have h1 := congrFun h 1; simp [xA] at h1
    · have h1 := congrFun h 1; simp [xB] at h1
    · have h0 := congrFun h 0; simp [xC] at h0
  have hdom_X : ![(2 : ℝ), 1] ∈ X \ R' := by
    refine ⟨(hX_char _).mpr ⟨Or.inr rfl, by norm_num, by norm_num⟩, fun h ↦ ?_⟩
    rcases h with h | h | h
    · have h0 := congrFun h 0; simp [xA] at h0
    · have h0 := congrFun h 0; simp [xB] at h0
    · have h1 := congrFun h 1; simp [xC] at h1
  have hlin_f : ∀ ξ ∈ U, ∀ i, IsLinearMap ℝ (fun x ↦ f x ξ i) := fun ξ _ i ↦ by
    fin_cases i <;> exact
      { map_add := fun x y ↦ by simp [f]; ring
        map_smul := fun c x ↦ by simp [f]; ring }
  have hqc_f : ∀ x ∈ X, ∀ i, QuasiconvexOn ℝ (convexHull ℝ U) (fun ξ ↦ f x ξ i) := by
    intro x _ i
    rw [quasiconvexOn_iff_le_max]
    refine ⟨convex_convexHull ℝ U, fun ξ₁ _ ξ₂ _ a b ha hb hab ↦ ?_⟩
    have haff : f x (a • ξ₁ + b • ξ₂) i = a * f x ξ₁ i + b * f x ξ₂ i := by
      have hb' : b = 1 - a := by linarith
      subst hb'
      fin_cases i <;> (simp [f]; ring)
    rw [haff]
    calc
      a * f x ξ₁ i + b * f x ξ₂ i
          ≤ a * max (f x ξ₁ i) (f x ξ₂ i) + b * max (f x ξ₁ i) (f x ξ₂ i) :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
              (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
      _ = (a + b) * max (f x ξ₁ i) (f x ξ₂ i) := (add_mul a b _).symm
      _ = max (f x ξ₁ i) (f x ξ₂ i) := by rw [hab, one_mul]
  have hcont_f : ∀ x ∈ X, ∀ i, ContinuousOn (fun ξ ↦ f x ξ i) (convexHull ℝ U) := fun x _ i ↦ by
    have hcont : Continuous (fun ξ : Fin 1 → ℝ ↦ f x ξ i) := by
      fin_cases i <;> (dsimp [f]; fun_prop)
    exact hcont.continuousOn
  have hbro : IsBRO P 1 U f := by
    rw [isBRO_iff]
    exact ⟨hP, by omega, ⟨xA, hxA_X⟩,
      Or.inr ⟨hU, isBROPolytopeObj_iff.mpr ⟨hlin_f, fun x hx i ↦ ⟨hqc_f x hx i, hcont_f x hx i⟩⟩⟩⟩
  have hrob_U : Set.EqOn (robustObj f U) g X := by
    intro x hx
    have hx1 : 0 ≤ x 1 := ((hX_char x).mp hx).2.1
    ext i
    rw [robustObj_apply]
    fin_cases i
    · refine IsGreatest.csSup_eq ⟨⟨xiNeg, hsub (Set.mem_insert xiNeg _), ?_⟩, ?_⟩
      · dsimp [f, g, xiNeg]; ring
      · rintro _ ⟨ξ, hξ, rfl⟩
        have hξ0 : -1 ≤ ξ 0 := hξ.1 0
        dsimp [f, g]; nlinarith
    · refine IsGreatest.csSup_eq ⟨⟨xiPos, hsub (Set.mem_insert_of_mem _ rfl), ?_⟩, ?_⟩
      · dsimp [f, g, xiPos]; ring
      · rintro _ ⟨ξ, hξ, rfl⟩
        have hξ0 : ξ 0 ≤ 1 := hξ.2 0
        dsimp [f, g]; nlinarith
  have hrob_U' : Set.EqOn (robustObj f U') g X := by
    intro x hx
    have hx1 : 0 ≤ x 1 := ((hX_char x).mp hx).2.1
    ext i
    rw [robustObj_apply]
    fin_cases i
    · refine IsGreatest.csSup_eq ⟨⟨xiNeg, Set.mem_insert xiNeg _, ?_⟩, ?_⟩
      · dsimp [f, g, xiNeg]; ring
      · rintro _ ⟨ξ, hξ, rfl⟩
        rcases hξ with rfl | rfl <;> dsimp [f, g, xiNeg, xiPos] <;> nlinarith
    · refine IsGreatest.csSup_eq ⟨⟨xiPos, Set.mem_insert_of_mem _ rfl, ?_⟩, ?_⟩
      · dsimp [f, g, xiPos]; ring
      · rintro _ ⟨ξ, hξ, rfl⟩
        rcases hξ with rfl | rfl <;> dsimp [f, g, xiNeg, xiPos] <;> nlinarith
  have himg_eq : robustObj f U' '' X = g '' X := Set.EqOn.image_eq hrob_U'
  have hR'_sub : R' ⊆ X := fun x hx ↦ by
    rcases hx with rfl | rfl | rfl <;> assumption
  have hwc : ∀ x ∈ R', HasWorstCaseIncluded f U' U x := fun x hxR ↦ by
    rw [hasWorstCaseIncluded_iff, hrob_U' (hR'_sub hxR), hrob_U (hR'_sub hxR)]
  have hA_esn : g xA ∈ extremeSupportedNondominatedSet (g '' X) := by
    refine isExtremeSupportedNondominated_of_strictMinOn_weighted (w := ![8, 1])
      ⟨xA, hxA_X, rfl⟩ (fun i ↦ by fin_cases i <;> norm_num) ?_
    rintro _ ⟨x, hx, rfl⟩ hne
    obtain ⟨hx0, _, hx1_1⟩ := (hX_char x).mp hx
    have hvalA : ∑ i : Fin 2, (![8, 1] : Fin 2 → ℝ) i * g xA i = 13 / 2 := by
      simp [Fin.sum_univ_two, g, xA]; norm_num
    have hval : ∑ i : Fin 2, (![8, 1] : Fin 2 → ℝ) i * g x i = 7 * x 0 - x 1 / 2 := by
      simp [Fin.sum_univ_two, g]; ring
    rw [hvalA, hval]
    rcases hx0 with hx0_1 | hx0_2
    · rcases lt_or_eq_of_le hx1_1 with hx1_lt | hx1_eq
      · linarith
      · exact absurd (by ext i; fin_cases i <;> simp [g, xA, hx0_1, hx1_eq]) hne
    · linarith
  have hB_esn : g xB ∈ extremeSupportedNondominatedSet (g '' X) := by
    refine isExtremeSupportedNondominated_of_strictMinOn_weighted (w := ![2, 1])
      ⟨xB, hxB_X, rfl⟩ (fun i ↦ by fin_cases i <;> norm_num) ?_
    rintro _ ⟨x, hx, rfl⟩ hne
    obtain ⟨hx0, hx1_0, _⟩ := (hX_char x).mp hx
    have hvalB : ∑ i : Fin 2, (![2, 1] : Fin 2 → ℝ) i * g xB i = 1 := by
      simp [Fin.sum_univ_two, g, xB]; norm_num
    have hval : ∑ i : Fin 2, (![2, 1] : Fin 2 → ℝ) i * g x i = x 0 + 5 * x 1 / 2 := by
      simp [Fin.sum_univ_two, g]; ring
    rw [hvalB, hval]
    rcases hx0 with hx0_1 | hx0_2
    · rcases lt_or_eq_of_le hx1_0 with hx1_gt | hx1_eq
      · linarith
      · exact absurd (by ext i; fin_cases i <;> simp [g, xB, hx0_1, ← hx1_eq]) hne
    · linarith
  have hC_esn : g xC ∈ extremeSupportedNondominatedSet (g '' X) := by
    refine isExtremeSupportedNondominated_of_strictMinOn_weighted (w := ![1 / 2, 1])
      ⟨xC, hxC_X, rfl⟩ (fun i ↦ by fin_cases i <;> norm_num) ?_
    rintro _ ⟨x, hx, rfl⟩ hne
    obtain ⟨hx0, hx1_0, _⟩ := (hX_char x).mp hx
    have hvalC : ∑ i : Fin 2, (![1 / 2, 1] : Fin 2 → ℝ) i * g xC i = -1 := by
      simp [Fin.sum_univ_two, g, xC]; norm_num
    have hval : ∑ i : Fin 2, (![1 / 2, 1] : Fin 2 → ℝ) i * g x i = -x 0 / 2 + 13 * x 1 / 4 := by
      simp [Fin.sum_univ_two, g]; ring
    rw [hvalC, hval]
    rcases hx0 with hx0_1 | hx0_2
    · linarith
    · rcases lt_or_eq_of_le hx1_0 with hx1_gt | hx1_eq
      · linarith
      · exact absurd (by ext i; fin_cases i <;> simp [g, xC, hx0_2, ← hx1_eq]) hne
  have hA_pf : g xA ∈ paretoFrontSet (g '' X) :=
    extremeSupportedNondominatedSet_subset_paretoFrontSet _ hA_esn
  have hB_pf : g xB ∈ paretoFrontSet (g '' X) :=
    extremeSupportedNondominatedSet_subset_paretoFrontSet _ hB_esn
  have hC_pf : g xC ∈ paretoFrontSet (g '' X) :=
    extremeSupportedNondominatedSet_subset_paretoFrontSet _ hC_esn
  have hrep' : IsExtremeSupportedRepresentativeSet X (robustObj f U') R' := by
    refine ⟨hR'_sub, Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨x, hxR, rfl⟩
      rw [himg_eq, hrob_U' (hR'_sub hxR)]
      rcases hxR with rfl | rfl | rfl
      · exact hA_esn
      · exact hB_esn
      · exact hC_esn
    · intro y hy
      rw [himg_eq] at hy
      obtain ⟨x, hx, rfl⟩ := extremeSupportedNondominatedSet_subset _ hy
      obtain ⟨hx0, hx1_0, hx1_1⟩ := (hX_char x).mp hx
      have hy_not_ch : ∀ u ∈ convexHull ℝ (paretoFrontSet (g '' X) \ {g x}), ¬ u ≤ g x := hy.2
      rcases hx0 with hx0_1 | hx0_2
      · rcases eq_or_lt_of_le hx1_0 with hx1_eq0 | hx1_pos
        · refine ⟨xB, Set.mem_insert_of_mem _ (Set.mem_insert xB _), ?_⟩
          rw [hrob_U' hxB_X]
          ext i; fin_cases i <;> simp [g, xB, hx0_1, ← hx1_eq0]
        · rcases eq_or_lt_of_le hx1_1 with hx1_eq1 | hx1_lt1
          · refine ⟨xA, Set.mem_insert xA _, ?_⟩
            rw [hrob_U' hxA_X]
            ext i; fin_cases i <;> simp [g, xA, hx0_1, hx1_eq1]
          · exfalso
            have hneA : g xA ≠ g x := fun h ↦ by
              have := congrFun h 0; simp [g, xA, hx0_1] at this; linarith
            have hneB : g xB ≠ g x := fun h ↦ by
              have := congrFun h 0; simp [g, xB, hx0_1] at this; linarith
            let S : Set (Fin 2 → ℝ) := paretoFrontSet (g '' X) \ {g x}
            have hu_ch : x 1 • g xA + (1 - x 1) • g xB ∈ convexHull ℝ S :=
              (convex_convexHull ℝ S) (subset_convexHull ℝ S ⟨hA_pf, hneA⟩)
                (subset_convexHull ℝ S ⟨hB_pf, hneB⟩) hx1_pos.le (sub_nonneg.mpr hx1_lt1.le)
                (add_sub_cancel _ _)
            have hu_le : x 1 • g xA + (1 - x 1) • g xB ≤ g x := fun i ↦ by
              fin_cases i <;> simp [g, xA, xB, hx0_1] <;> ring_nf <;> linarith
            exact hy_not_ch _ hu_ch hu_le
      · rcases eq_or_lt_of_le hx1_0 with hx1_eq0 | hx1_pos
        · refine ⟨xC, Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl), ?_⟩
          rw [hrob_U' hxC_X]
          ext i; fin_cases i <;> simp [g, xC, hx0_2, ← hx1_eq0]
        · exfalso
          let α : ℝ := x 1 / 2
          have hα0 : 0 ≤ α := by dsimp [α]; linarith
          have h1α0 : 0 ≤ 1 - α := by dsimp [α]; linarith
          have hneB : g xB ≠ g x := fun h ↦ by
            have := congrFun h 0; simp [g, xB, hx0_2] at this; linarith
          have hneC : g xC ≠ g x := fun h ↦ by
            have := congrFun h 0; simp [g, xC, hx0_2] at this; linarith
          let S : Set (Fin 2 → ℝ) := paretoFrontSet (g '' X) \ {g x}
          have hu_ch : α • g xB + (1 - α) • g xC ∈ convexHull ℝ S :=
            (convex_convexHull ℝ S) (subset_convexHull ℝ S ⟨hB_pf, hneB⟩)
              (subset_convexHull ℝ S ⟨hC_pf, hneC⟩) hα0 h1α0 (add_sub_cancel _ _)
          have hu_le : α • g xB + (1 - α) • g xC ≤ g x := fun i ↦ by
            fin_cases i
            · dsimp [α, g, xB, xC]; rw [hx0_2]; linarith
            · dsimp [α, g, xB, xC]; rw [hx0_2]; linarith
          exact hy_not_ch _ hu_ch hu_le
  have hR'_fin : R'.Finite := ((Set.finite_singleton xC).insert xB).insert xA
  have hjoint : ContinuousOn (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ f p.1 p.2) (X ×ˢ U) :=
    continuousOn_prod_of_isLinearMap_continuousOn hlin_f hbro.isBROFiniteObj.2
  have hbounds := lem_upperSetlessBounds_of_isCompact_isCompact hsub hU'_ne
    hbro.isCompact_feasible hU'_fin.isCompact hbro.isCompact_U hjoint
  have hconv := thm_konvergenzaussage_verstaerkt_esn_of_isBRO hbro hsub hU'_fin hU'_ne hR'_fin
    hrep' hwc
  exact ⟨P, U, U', f, R', hsub, hzero_U, hbro, hmid_X, hdom_X, hR'_fin, hrep', hwc, hbounds,
    hconv.2.2⟩

end Witness

end Papers.arxiv_2311_01883
