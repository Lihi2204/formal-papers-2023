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
public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import Mathlib.Data.Set.Card

import Mathlib.Analysis.Convex.Strict.Extreme

/-!
# Single-Objective Optimization-Pessimization

This module formalizes Section 4.1 of Chlumsky-Harttmann, Schmidt,
and Schöbel, *Approaches for Biobjective Integer Linear Robust Optimization*
(`arXiv:2311.01883v1`), covering `P^single(U)`, `\eqref{eq:lower}`, `\eqref{eq:upper}`,
`\eqref{eq:OptPess-LBSequence}`, `\eqref{eq:bounds-kth-iteration}`,
`algo:OptPess-single-objective` (`fig:Opt-Pess-Scheme`), `lem:OptPessSingleObjective`,
existence of terminating runs, and a concrete multi-step witness.

## Main declarations

- **Robust objective and bounds**: `Papers.arxiv_2311_01883.singleRobustObj`,
  `Papers.arxiv_2311_01883.singleOptVal`, `singleRobustObj_eq_robustObj`,
  `singleRobustObj_le_of_subset`, `singleRobustObj_eq_extremePoints_of_quasiconvexOn`,
  `exists_eq_singleRobustObj_of_isCompact`, `exists_eq_singleRobustObj_of_finite`,
  `singleOptVal_le_of_subset`, `singleOptVal_le_singleRobustObj`,
  `singleOptVal_bounds_kth_iteration`.
- **Algorithm and lemma**: `IsSingleOptPessStep`, `IsSingleOptPessRun`,
  `IsSingleOptPessExtremeRun`, `IsSingleOptPessRun.singleOptVal_seq_mono`,
  `lem_optPessSingleObjective_optimal`, `lem_optPessSingleObjective_finite`,
  `lem_optPessSingleObjective_extreme_bound`,
  `lem_optPessSingleObjective_extreme_bound_of_inter_nonempty`,
  `lem_optPessSingleObjective_polytope`, `lem_optPessSingleObjective_finite_extreme`,
  `exists_singleOptPessRun_of_finite`, `exists_singleOptPessExtremeRun_of_quasiconvexOn`,
  `exists_singleOptPessRun`, `exists_singleOptPessRun_of_isCompact`,
  `exists_nontrivial_singleOptPess_witness`.

## Source correspondence

Anchored to `ChlumskySchmidtSchoebel_ApproachesForBiobjective_arxive.tex`
(`arXiv:2311.01883`): `\eqref{eq:MinSupProblem}`,
`\eqref{eq:lower}`, `\eqref{eq:upper}`, `\eqref{eq:OptPess-LBSequence}`,
`\eqref{eq:bounds-kth-iteration}`, `fig:Opt-Pess-Scheme`, `algo:OptPess-single-objective`,
and `\label{lem:OptPessSingleObjective}`.

## Formalization Notes

In `arXiv:2311.01883v1`, Lemma `\label{lem:OptPessSingleObjective}`(ii) claims at most
`|\ext(\cU)|` iterations without requiring `\cU^{(0)} \cap \ext(\cU) \neq \emptyset`; when
`\cU^{(0)} \cap \ext(\cU) = \emptyset`, a run can take `|\ext(\cU)| + 1` iterations. Both the
sharp general bound `K + 1 ≤ (U.extremePoints ℝ).ncard + 1` and the `|\ext(\cU)|` bound under
`(U₀ ∩ U.extremePoints ℝ).Nonempty` are proved below.
-/

public section

namespace Papers.arxiv_2311_01883

open Multiobjective Set

/-! ### Single-objective robust objective and attainment -/

section SingleRobustObj

variable {U_dec Ξ : Type*}

/-- Single-objective robust counterpart objective `h^Uset(x) = sup_{ξ ∈ Uset} h x ξ`. -/
noncomputable def singleRobustObj (h : U_dec → Ξ → ℝ) (Uset : Set Ξ) (x : U_dec) : ℝ :=
  sSup ((fun ξ ↦ h x ξ) '' Uset)

/-- Function-level definitional equality for `Papers.arxiv_2311_01883.singleRobustObj`. -/
theorem singleRobustObj_def (h : U_dec → Ξ → ℝ) (Uset : Set Ξ) :
    singleRobustObj h Uset = fun x ↦ sSup ((fun ξ ↦ h x ξ) '' Uset) := by rfl

/-- Evaluation lemma for `Papers.arxiv_2311_01883.singleRobustObj`. -/
@[simp, grind =]
theorem singleRobustObj_apply (h : U_dec → Ξ → ℝ) (Uset : Set Ξ) (x : U_dec) :
    singleRobustObj h Uset x = sSup ((fun ξ ↦ h x ξ) '' Uset) := by rfl

/-- Connection between `singleRobustObj` and `Multiobjective.robustObj` with `Unit` index. -/
theorem singleRobustObj_eq_robustObj (h : U_dec → Ξ → ℝ) (Uset : Set Ξ) (x : U_dec) :
    singleRobustObj h Uset x = robustObj (fun u ξ (_ : Unit) ↦ h u ξ) Uset x () := by
  rw [singleRobustObj_apply, robustObj_apply]

/-- Each coordinate of `Multiobjective.robustObj` equals `singleRobustObj` of that coordinate. -/
theorem robustObj_apply_eq_singleRobustObj {ι : Type*} (f : U_dec → Ξ → ι → ℝ)
    (Uset : Set Ξ) (x : U_dec) (i : ι) :
    robustObj f Uset x i = singleRobustObj (fun u ξ ↦ f u ξ i) Uset x := by
  rw [robustObj_apply, singleRobustObj_apply]

/-- Upper-bound property of `singleRobustObj` under `BddAbove`. -/
theorem le_singleRobustObj_of_mem {h : U_dec → Ξ → ℝ} {Uset : Set Ξ} {x : U_dec}
    (hbdd : BddAbove ((fun ξ ↦ h x ξ) '' Uset)) {ξ : Ξ} (hξ : ξ ∈ Uset) :
    h x ξ ≤ singleRobustObj h Uset x := by
  rw [singleRobustObj_apply]; exact le_csSup hbdd ⟨ξ, hξ, rfl⟩

/-- Guarded characterization of `singleRobustObj h Uset x ≤ t` for nonempty `Uset`. -/
theorem singleRobustObj_le_iff {h : U_dec → Ξ → ℝ} {Uset : Set Ξ} {x : U_dec}
    (hne : Uset.Nonempty) (hbdd : BddAbove ((fun ξ ↦ h x ξ) '' Uset)) {t : ℝ} :
    singleRobustObj h Uset x ≤ t ↔ ∀ ξ ∈ Uset, h x ξ ≤ t := by
  rw [singleRobustObj_apply, csSup_le_iff hbdd (hne.image _)]
  simp only [Set.forall_mem_image]

/-- If `ξ ∈ Uset` maximizes `h x ·` on `Uset`, then `singleRobustObj h Uset x = h x ξ`. -/
theorem singleRobustObj_eq_of_isMaxOn {h : U_dec → Ξ → ℝ} {Uset : Set Ξ} {x : U_dec} {ξ : Ξ}
    (hξ : ξ ∈ Uset) (hmax : IsMaxOn (fun η ↦ h x η) Uset ξ) :
    singleRobustObj h Uset x = h x ξ := by
  have hgreat : IsGreatest ((fun η ↦ h x η) '' Uset) (h x ξ) :=
    ⟨⟨ξ, hξ, rfl⟩, by rintro _ ⟨η, hη, rfl⟩; exact hmax hη⟩
  rw [singleRobustObj_apply]; exact hgreat.csSup_eq

/-- Under `BddAbove`, maximizing `h x ·` at `ξ ∈ Uset` is equivalent to attaining
`singleRobustObj h Uset x`. -/
theorem isMaxOn_iff_eq_singleRobustObj {h : U_dec → Ξ → ℝ} {Uset : Set Ξ} {x : U_dec}
    (hbdd : BddAbove ((fun η ↦ h x η) '' Uset)) {ξ : Ξ} (hξ : ξ ∈ Uset) :
    IsMaxOn (fun η ↦ h x η) Uset ξ ↔ h x ξ = singleRobustObj h Uset x := by
  refine ⟨fun hmax ↦ (singleRobustObj_eq_of_isMaxOn hξ hmax).symm, fun heq η hη ↦ ?_⟩
  change h x η ≤ h x ξ
  rw [heq]; exact le_singleRobustObj_of_mem hbdd hη

/-- Monotonicity of `singleRobustObj` with respect to uncertainty-set inclusion. -/
theorem singleRobustObj_le_of_subset {h : U_dec → Ξ → ℝ} {U' Uset : Set Ξ} {x : U_dec}
    (hsub : U' ⊆ Uset) (hU' : U'.Nonempty) (hbdd : BddAbove ((fun ξ ↦ h x ξ) '' Uset)) :
    singleRobustObj h U' x ≤ singleRobustObj h Uset x := by
  rw [singleRobustObj_apply, singleRobustObj_apply]
  exact csSup_le_csSup hbdd (hU'.image _) (Set.image_mono hsub)

/-- Monotonicity of `singleRobustObj` under `U' ⊆ Uset` when `Uset` is compact and `h x ·` is
continuous on `Uset`. -/
theorem singleRobustObj_le_of_subset_of_isCompact [TopologicalSpace Ξ] {h : U_dec → Ξ → ℝ}
    {U' Uset : Set Ξ} {x : U_dec} (hsub : U' ⊆ Uset) (hU' : U'.Nonempty)
    (hU_comp : IsCompact Uset) (hcont : ContinuousOn (fun ξ ↦ h x ξ) Uset) :
    singleRobustObj h U' x ≤ singleRobustObj h Uset x :=
  singleRobustObj_le_of_subset hsub hU' (hU_comp.bddAbove_image hcont)

/-- Continuity of `singleRobustObj h Uset` on `X` when `Uset` is nonempty and finite and
`x ↦ h x ξ` is continuous on `X` for every `ξ ∈ Uset`. -/
theorem continuousOn_singleRobustObj_of_finite [TopologicalSpace U_dec] {h : U_dec → Ξ → ℝ}
    {X : Set U_dec} {Uset : Set Ξ} (hU_fin : Uset.Finite) (hU_ne : Uset.Nonempty)
    (hcont : ∀ ξ ∈ Uset, ContinuousOn (fun x ↦ h x ξ) X) :
    ContinuousOn (singleRobustObj h Uset) X := by
  have hcont' : ContinuousOn (robustObj (fun u ξ (_ : Unit) ↦ h u ξ) Uset) X :=
    continuousOn_robustObj_of_finite hU_fin hU_ne fun ξ hξ ↦ by
      rw [continuousOn_pi]; exact fun _ ↦ hcont ξ hξ
  rw [show singleRobustObj h Uset = fun x ↦ robustObj (fun u ξ (_ : Unit) ↦ h u ξ) Uset x () from
    funext fun x ↦ singleRobustObj_eq_robustObj h Uset x]
  exact (continuous_apply ()).comp_continuousOn hcont'

/-- Extreme-point reduction of `singleRobustObj` for a quasiconvex function on a compact convex
polyhedron `U`. -/
theorem singleRobustObj_eq_extremePoints_of_quasiconvexOn {U_dec E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {h : U_dec → E → ℝ} {U : Set E} (hU : Convex.IsCompactPolyhedron U)
    {x : U_dec} (hqc : QuasiconvexOn ℝ U (fun ξ ↦ h x ξ)) :
    singleRobustObj h U x = singleRobustObj h (U.extremePoints ℝ) x := by
  simpa only [singleRobustObj_eq_robustObj] using
    robustObj_apply_eq_extremePoints_of_quasiconvexOn hU (i := ()) hqc

private lemma isCompactPolyhedron_convexHull_of_finite_or_polytope {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {U : Set E}
    (hU : (U.Finite ∧ U.Nonempty) ∨ Convex.IsCompactPolyhedron U) :
    Convex.IsCompactPolyhedron (convexHull ℝ U) := by
  rcases hU with ⟨hU_fin, hU_ne⟩ | hU_poly
  · refine Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr
      ⟨hU_ne.mono (subset_convexHull ℝ U), hU_fin.toFinset, ?_⟩
    simp [Set.Finite.coe_toFinset]
  · simpa only [hU_poly.convex.convexHull_eq] using hU_poly

/-- For a finite nonempty set or compact convex polyhedron `U`, any function quasiconvex on
`convexHull ℝ U` attains its maximum over `U` at an extreme point of `U`. -/
theorem exists_mem_extremePoints_isMaxOn_single_of_quasiconvexOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} {g : E → ℝ} (hU : (U.Finite ∧ U.Nonempty) ∨ Convex.IsCompactPolyhedron U)
    (hqc : QuasiconvexOn ℝ (convexHull ℝ U) g) : ∃ ξ ∈ U.extremePoints ℝ, IsMaxOn g U ξ := by
  obtain ⟨ξ, hξ_ext, hmax⟩ := exists_mem_extremePoints_isMaxOn_of_quasiconvexOn
    (isCompactPolyhedron_convexHull_of_finite_or_polytope hU) hqc
  have hξ_extU : ξ ∈ U.extremePoints ℝ := inter_extremePoints_subset_extremePoints_of_subset
    (subset_convexHull ℝ U) ⟨extremePoints_convexHull_subset hξ_ext, hξ_ext⟩
  exact ⟨ξ, hξ_extU, fun η hη ↦ hmax (subset_convexHull ℝ U hη)⟩

/-- Extreme-point reduction of `singleRobustObj` for finite nonempty or polytopal `U` when
`h x ·` is quasiconvex on `convexHull ℝ U`. -/
theorem singleRobustObj_eq_extremePoints_of_convexHull_quasiconvexOn {U_dec E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {h : U_dec → E → ℝ} {U : Set E}
    (hU : (U.Finite ∧ U.Nonempty) ∨ Convex.IsCompactPolyhedron U)
    {x : U_dec} (hqc : QuasiconvexOn ℝ (convexHull ℝ U) (fun ξ ↦ h x ξ)) :
    singleRobustObj h U x = singleRobustObj h (U.extremePoints ℝ) x := by
  obtain ⟨ξ, hξ_ext, hmax⟩ := exists_mem_extremePoints_isMaxOn_single_of_quasiconvexOn hU hqc
  rw [singleRobustObj_eq_of_isMaxOn (extremePoints_subset hξ_ext) hmax,
    singleRobustObj_eq_of_isMaxOn hξ_ext fun η hη ↦ hmax (extremePoints_subset hη)]

/-- Attainment of `singleRobustObj h Uset x` on a nonempty compact set `Uset` when `h x ·` is
continuous on `Uset`. -/
theorem exists_eq_singleRobustObj_of_isCompact {U_dec Ξ : Type*} [TopologicalSpace Ξ]
    {h : U_dec → Ξ → ℝ} {Uset : Set Ξ} (hU_ne : Uset.Nonempty) (hU_comp : IsCompact Uset)
    {x : U_dec} (hcont : ContinuousOn (fun ξ ↦ h x ξ) Uset) :
    ∃ ξ ∈ Uset, h x ξ = singleRobustObj h Uset x := by
  have hcont' : ContinuousOn (fun ξ (_ : Unit) ↦ h x ξ) Uset :=
    continuousOn_pi.mpr fun _ ↦ hcont
  simpa only [singleRobustObj_eq_robustObj] using
    exists_eq_robustObj_of_isCompact (f := fun u ξ (_ : Unit) ↦ h u ξ)
      hU_ne hU_comp (x := x) hcont' ()

/-- Maximizer attainment on a nonempty compact set `Uset` for continuous `h x ·`. -/
theorem exists_isMaxOn_of_isCompact {U_dec Ξ : Type*} [TopologicalSpace Ξ]
    {h : U_dec → Ξ → ℝ} {Uset : Set Ξ} (hU_ne : Uset.Nonempty) (hU_comp : IsCompact Uset)
    {x : U_dec} (hcont : ContinuousOn (fun ξ ↦ h x ξ) Uset) :
    ∃ ξ ∈ Uset, IsMaxOn (fun η ↦ h x η) Uset ξ := by
  obtain ⟨ξ, hξ, heq⟩ := exists_eq_singleRobustObj_of_isCompact hU_ne hU_comp hcont
  exact ⟨ξ, hξ, (isMaxOn_iff_eq_singleRobustObj (hU_comp.bddAbove_image hcont) hξ).mpr heq⟩

/-- Attainment of `singleRobustObj h Uset x` on a nonempty finite set `Uset`. -/
theorem exists_eq_singleRobustObj_of_finite {U_dec Ξ : Type*}
    {h : U_dec → Ξ → ℝ} {Uset : Set Ξ} (hU_fin : Uset.Finite) (hU_ne : Uset.Nonempty)
    (x : U_dec) : ∃ ξ ∈ Uset, h x ξ = singleRobustObj h Uset x := by
  simpa only [singleRobustObj_eq_robustObj] using
    exists_eq_robustObj_of_finite (f := fun u ξ (_ : Unit) ↦ h u ξ) hU_fin hU_ne x ()

/-- Maximizer attainment on a nonempty finite set `Uset`. -/
theorem exists_isMaxOn_of_finite {U_dec Ξ : Type*}
    {h : U_dec → Ξ → ℝ} {Uset : Set Ξ} (hU_fin : Uset.Finite) (hU_ne : Uset.Nonempty)
    (x : U_dec) : ∃ ξ ∈ Uset, IsMaxOn (fun η ↦ h x η) Uset ξ := by
  obtain ⟨ξ, hξ, heq⟩ := exists_eq_singleRobustObj_of_finite hU_fin hU_ne x
  exact ⟨ξ, hξ, (isMaxOn_iff_eq_singleRobustObj (hU_fin.image _).bddAbove hξ).mpr heq⟩

end SingleRobustObj

/-! ### Optimal objective value `z(U)` and relaxation / pessimization bounds -/

section SingleOptBounds

variable {U_dec Ξ : Type*}

/-- Optimal objective value `z(Uset) = inf_{x ∈ X} h^{Uset}(x)` of `P^single(Uset)`. -/
noncomputable def singleOptVal (X : Set U_dec) (Uset : Set Ξ) (h : U_dec → Ξ → ℝ) : ℝ :=
  sInf (singleRobustObj h Uset '' X)

/-- Definitional equality for `Papers.arxiv_2311_01883.singleOptVal`. -/
theorem singleOptVal_def (X : Set U_dec) (Uset : Set Ξ) (h : U_dec → Ξ → ℝ) :
    singleOptVal X Uset h = sInf (singleRobustObj h Uset '' X) := by rfl

/-- Evaluation lemma for `Papers.arxiv_2311_01883.singleOptVal`. -/
@[simp, grind =]
theorem singleOptVal_apply (X : Set U_dec) (Uset : Set Ξ) (h : U_dec → Ξ → ℝ) :
    singleOptVal X Uset h = sInf (singleRobustObj h Uset '' X) := by rfl

/-- If `x ∈ X` minimizes `singleRobustObj h Uset` on `X`, then `singleRobustObj h Uset '' X`
is bounded below. -/
theorem bddBelow_singleRobustObj_image_of_isMinOn {X : Set U_dec} {Uset : Set Ξ}
    {h : U_dec → Ξ → ℝ} {x : U_dec} (hmin : IsMinOn (singleRobustObj h Uset) X x) :
    BddBelow (singleRobustObj h Uset '' X) :=
  ⟨singleRobustObj h Uset x, by rintro _ ⟨y, hy, rfl⟩; exact hmin hy⟩

/-- If `x ∈ X` minimizes `singleRobustObj h Uset` on `X`, then
`singleOptVal X Uset h = singleRobustObj h Uset x`. -/
theorem singleOptVal_eq_of_isMinOn {X : Set U_dec} {Uset : Set Ξ} {h : U_dec → Ξ → ℝ}
    {x : U_dec} (hx : x ∈ X) (hmin : IsMinOn (singleRobustObj h Uset) X x) :
    singleOptVal X Uset h = singleRobustObj h Uset x := by
  have hleast : IsLeast (singleRobustObj h Uset '' X) (singleRobustObj h Uset x) :=
    ⟨⟨x, hx, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hmin hy⟩
  rw [singleOptVal_apply]; exact hleast.csInf_eq

/-- Upper bound `\eqref{eq:upper}`: any `x ∈ X` satisfies `z(Uset) ≤ h^{Uset}(x)` when
`singleRobustObj h Uset '' X` is bounded below. -/
theorem singleOptVal_le_singleRobustObj {X : Set U_dec} {Uset : Set Ξ} {h : U_dec → Ξ → ℝ}
    (hbdd : BddBelow (singleRobustObj h Uset '' X)) {x : U_dec} (hx : x ∈ X) :
    singleOptVal X Uset h ≤ singleRobustObj h Uset x := by
  rw [singleOptVal_apply]; exact csInf_le hbdd ⟨x, hx, rfl⟩

/-- Relaxation lower bound `\eqref{eq:lower}`: for nonempty `U' ⊆ U` and nonempty `X`,
if `singleRobustObj h U' '' X` is bounded below and `h x ·` is bounded above on `U` for all
`x ∈ X`, then `z(U') ≤ z(U)`. -/
theorem singleOptVal_le_of_subset {X : Set U_dec} {U' U : Set Ξ} {h : U_dec → Ξ → ℝ}
    (hX : X.Nonempty) (hsub : U' ⊆ U) (hU' : U'.Nonempty)
    (hbdd_below : BddBelow (singleRobustObj h U' '' X))
    (hbdd_above : ∀ x ∈ X, BddAbove ((fun ξ ↦ h x ξ) '' U)) :
    singleOptVal X U' h ≤ singleOptVal X U h := by
  rw [singleOptVal_apply]
  refine le_csInf (hX.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact (singleOptVal_le_singleRobustObj hbdd_below hx).trans
    (singleRobustObj_le_of_subset hsub hU' (hbdd_above x hx))

/-- Combined $k$-th iteration bounds `\eqref{eq:bounds-kth-iteration}`:
`z(U') ≤ z(U) ≤ h^U(x)` for any `x ∈ X` and nonempty `U' ⊆ U`. -/
theorem singleOptVal_bounds_kth_iteration {X : Set U_dec} {U' U : Set Ξ} {h : U_dec → Ξ → ℝ}
    (hX : X.Nonempty) (hsub : U' ⊆ U) (hU' : U'.Nonempty)
    (hbdd_below' : BddBelow (singleRobustObj h U' '' X))
    (hbdd_above : ∀ y ∈ X, BddAbove ((fun ξ ↦ h y ξ) '' U))
    {x : U_dec} (hx : x ∈ X) :
    singleOptVal X U' h ≤ singleOptVal X U h ∧
      singleOptVal X U h ≤ singleRobustObj h U x := by
  have hle := singleOptVal_le_of_subset hX hsub hU' hbdd_below' hbdd_above
  have hbdd_U : BddBelow (singleRobustObj h U '' X) := by
    refine ⟨singleOptVal X U' h, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (singleOptVal_le_singleRobustObj hbdd_below' hy).trans
      (singleRobustObj_le_of_subset hsub hU' (hbdd_above y hy))
  exact ⟨hle, singleOptVal_le_singleRobustObj hbdd_U hx⟩

end SingleOptBounds

/-! ### Single-objective optimization-pessimization algorithm (`algo:OptPess-single-objective`) -/

section Algorithm

/-- One iteration of Algorithm `algo:OptPess-single-objective` (`fig:Opt-Pess-Scheme`):
from scenario subset `U_k`, find an optimal solution `x_k ∈ X` for `P^single(U_k)`, find a
worst-case scenario `ξ_k ∈ U` for `x_k`, and update `U_next = insert ξ_k U_k`. -/
def IsSingleOptPessStep {U_dec Ξ : Type*} (X : Set U_dec) (U : Set Ξ)
    (h : U_dec → Ξ → ℝ) (U_k U_next : Set Ξ) (x_k : U_dec) (ξ_k : Ξ) : Prop :=
  x_k ∈ X ∧ IsMinOn (singleRobustObj h U_k) X x_k ∧
    ξ_k ∈ U ∧ IsMaxOn (fun ξ ↦ h x_k ξ) U ξ_k ∧ U_next = insert ξ_k U_k

/-- Definitional equality for `Papers.arxiv_2311_01883.IsSingleOptPessStep`. -/
theorem isSingleOptPessStep_def {U_dec Ξ : Type*} (X : Set U_dec) (U : Set Ξ)
    (h : U_dec → Ξ → ℝ) (U_k U_next : Set Ξ) (x_k : U_dec) (ξ_k : Ξ) :
    IsSingleOptPessStep X U h U_k U_next x_k ξ_k =
      (x_k ∈ X ∧ IsMinOn (singleRobustObj h U_k) X x_k ∧
        ξ_k ∈ U ∧ IsMaxOn (fun ξ ↦ h x_k ξ) U ξ_k ∧ U_next = insert ξ_k U_k) := by rfl

/-- Logical characterization of `Papers.arxiv_2311_01883.IsSingleOptPessStep`. -/
@[simp, grind =]
theorem isSingleOptPessStep_iff {U_dec Ξ : Type*} {X : Set U_dec} {U : Set Ξ}
    {h : U_dec → Ξ → ℝ} {U_k U_next : Set Ξ} {x_k : U_dec} {ξ_k : Ξ} :
    IsSingleOptPessStep X U h U_k U_next x_k ξ_k ↔
      x_k ∈ X ∧ IsMinOn (singleRobustObj h U_k) X x_k ∧
        ξ_k ∈ U ∧ IsMaxOn (fun ξ ↦ h x_k ξ) U ξ_k ∧ U_next = insert ξ_k U_k := by exact Iff.rfl

/-- A terminating `0`-indexed run `(U_seq, x_seq, ξ_seq)` of length `K + 1` (iterations
`0, ..., K`) of `algo:OptPess-single-objective` starting from a nonempty finite `U₀ ⊆ U`:
each step `k ≤ K` satisfies `IsSingleOptPessStep`, every `k < K` satisfies
`h^{U_k}(x_k) < h^U(x_k)`, and termination occurs at `K` with `h^U(x_K) = h^{U_K}(x_K)`. -/
def IsSingleOptPessRun {U_dec Ξ : Type*} (X : Set U_dec) (U : Set Ξ)
    (h : U_dec → Ξ → ℝ) (U₀ : Set Ξ) (U_seq : ℕ → Set Ξ)
    (x_seq : ℕ → U_dec) (ξ_seq : ℕ → Ξ) (K : ℕ) : Prop :=
  U_seq 0 = U₀ ∧ U₀.Finite ∧ U₀.Nonempty ∧ U₀ ⊆ U ∧
    (∀ k ≤ K, IsSingleOptPessStep X U h (U_seq k) (U_seq (k + 1)) (x_seq k) (ξ_seq k)) ∧
    (∀ k < K, singleRobustObj h (U_seq k) (x_seq k) < singleRobustObj h U (x_seq k)) ∧
    singleRobustObj h U (x_seq K) = singleRobustObj h (U_seq K) (x_seq K)

/-- Definitional equality for `Papers.arxiv_2311_01883.IsSingleOptPessRun`. -/
theorem isSingleOptPessRun_def {U_dec Ξ : Type*} (X : Set U_dec) (U : Set Ξ)
    (h : U_dec → Ξ → ℝ) (U₀ : Set Ξ) (U_seq : ℕ → Set Ξ)
    (x_seq : ℕ → U_dec) (ξ_seq : ℕ → Ξ) (K : ℕ) :
    IsSingleOptPessRun X U h U₀ U_seq x_seq ξ_seq K =
      (U_seq 0 = U₀ ∧ U₀.Finite ∧ U₀.Nonempty ∧ U₀ ⊆ U ∧
        (∀ k ≤ K, IsSingleOptPessStep X U h (U_seq k) (U_seq (k + 1)) (x_seq k) (ξ_seq k)) ∧
        (∀ k < K, singleRobustObj h (U_seq k) (x_seq k) < singleRobustObj h U (x_seq k)) ∧
        singleRobustObj h U (x_seq K) = singleRobustObj h (U_seq K) (x_seq K)) := by rfl

/-- Logical characterization of `Papers.arxiv_2311_01883.IsSingleOptPessRun`. -/
@[simp, grind =]
theorem isSingleOptPessRun_iff {U_dec Ξ : Type*} {X : Set U_dec} {U : Set Ξ}
    {h : U_dec → Ξ → ℝ} {U₀ : Set Ξ} {U_seq : ℕ → Set Ξ}
    {x_seq : ℕ → U_dec} {ξ_seq : ℕ → Ξ} {K : ℕ} :
    IsSingleOptPessRun X U h U₀ U_seq x_seq ξ_seq K ↔
      U_seq 0 = U₀ ∧ U₀.Finite ∧ U₀.Nonempty ∧ U₀ ⊆ U ∧
        (∀ k ≤ K, IsSingleOptPessStep X U h (U_seq k) (U_seq (k + 1)) (x_seq k) (ξ_seq k)) ∧
        (∀ k < K, singleRobustObj h (U_seq k) (x_seq k) < singleRobustObj h U (x_seq k)) ∧
        singleRobustObj h U (x_seq K) = singleRobustObj h (U_seq K) (x_seq K) := by
  exact Iff.rfl

/-- A terminating run of `algo:OptPess-single-objective` in which every pessimization call
returns an extreme point `ξ_seq k ∈ U.extremePoints ℝ`. -/
def IsSingleOptPessExtremeRun {U_dec E : Type*} [AddCommGroup E] [Module ℝ E]
    (X : Set U_dec) (U : Set E) (h : U_dec → E → ℝ) (U₀ : Set E)
    (U_seq : ℕ → Set E) (x_seq : ℕ → U_dec) (ξ_seq : ℕ → E) (K : ℕ) : Prop :=
  IsSingleOptPessRun X U h U₀ U_seq x_seq ξ_seq K ∧ ∀ k ≤ K, ξ_seq k ∈ U.extremePoints ℝ

/-- Definitional equality for `Papers.arxiv_2311_01883.IsSingleOptPessExtremeRun`. -/
theorem isSingleOptPessExtremeRun_def {U_dec E : Type*} [AddCommGroup E] [Module ℝ E]
    (X : Set U_dec) (U : Set E) (h : U_dec → E → ℝ) (U₀ : Set E)
    (U_seq : ℕ → Set E) (x_seq : ℕ → U_dec) (ξ_seq : ℕ → E) (K : ℕ) :
    IsSingleOptPessExtremeRun X U h U₀ U_seq x_seq ξ_seq K =
      (IsSingleOptPessRun X U h U₀ U_seq x_seq ξ_seq K ∧
        ∀ k ≤ K, ξ_seq k ∈ U.extremePoints ℝ) := by rfl

/-- Logical characterization of `Papers.arxiv_2311_01883.IsSingleOptPessExtremeRun`. -/
@[simp, grind =]
theorem isSingleOptPessExtremeRun_iff {U_dec E : Type*} [AddCommGroup E] [Module ℝ E]
    {X : Set U_dec} {U : Set E} {h : U_dec → E → ℝ} {U₀ : Set E}
    {U_seq : ℕ → Set E} {x_seq : ℕ → U_dec} {ξ_seq : ℕ → E} {K : ℕ} :
    IsSingleOptPessExtremeRun X U h U₀ U_seq x_seq ξ_seq K ↔
      IsSingleOptPessRun X U h U₀ U_seq x_seq ξ_seq K ∧
        ∀ k ≤ K, ξ_seq k ∈ U.extremePoints ℝ := by exact Iff.rfl

namespace IsSingleOptPessRun

variable {U_dec Ξ : Type*} {X : Set U_dec} {U : Set Ξ} {h : U_dec → Ξ → ℝ}
  {U₀ : Set Ξ} {U_seq : ℕ → Set Ξ} {x_seq : ℕ → U_dec} {ξ_seq : ℕ → Ξ} {K : ℕ}

/-- Along any run `IsSingleOptPessRun`, every `U_seq k` (`k ≤ K + 1`) is contained in `U`. -/
theorem subset_U (hrun : IsSingleOptPessRun X U h U₀ U_seq x_seq ξ_seq K) :
    ∀ k ≤ K + 1, U_seq k ⊆ U := by
  intro k hk
  induction k with
  | zero => rw [hrun.1]; exact hrun.2.2.2.1
  | succ k ih =>
    have hk_le : k ≤ K := Nat.le_of_lt_succ hk
    have hstep := hrun.2.2.2.2.1 k hk_le
    rw [hstep.2.2.2.2]
    exact Set.insert_subset_iff.mpr ⟨hstep.2.2.1, ih (Nat.le_succ_of_le hk_le)⟩

/-- Along any run `IsSingleOptPessRun`, every `U_seq k` (`k ≤ K + 1`) is finite. -/
theorem finite (hrun : IsSingleOptPessRun X U h U₀ U_seq x_seq ξ_seq K) :
    ∀ k ≤ K + 1, (U_seq k).Finite := by
  intro k hk
  induction k with
  | zero => rw [hrun.1]; exact hrun.2.1
  | succ k ih =>
    have hk_le : k ≤ K := Nat.le_of_lt_succ hk
    have hstep := hrun.2.2.2.2.1 k hk_le
    rw [hstep.2.2.2.2]
    exact (ih (Nat.le_succ_of_le hk_le)).insert (ξ_seq k)

/-- Along any run `IsSingleOptPessRun`, every `U_seq k` (`k ≤ K + 1`) is nonempty. -/
theorem nonempty (hrun : IsSingleOptPessRun X U h U₀ U_seq x_seq ξ_seq K) :
    ∀ k ≤ K + 1, (U_seq k).Nonempty := by
  intro k hk
  induction k with
  | zero => rw [hrun.1]; exact hrun.2.2.1
  | succ k ih =>
    have hk_le : k ≤ K := Nat.le_of_lt_succ hk
    have hstep := hrun.2.2.2.2.1 k hk_le
    rw [hstep.2.2.2.2]
    exact (ih (Nat.le_succ_of_le hk_le)).mono (Set.subset_insert _ _)

/-- Monotonicity of `U_seq k₁ ⊆ U_seq k₂` for `k₁ ≤ k₂ ≤ K + 1`. -/
theorem mono (hrun : IsSingleOptPessRun X U h U₀ U_seq x_seq ξ_seq K) :
    ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → k₂ ≤ K + 1 → U_seq k₁ ⊆ U_seq k₂ := by
  intro k₁ k₂ h12 h2
  induction k₂ with
  | zero =>
    have hk₁ : k₁ = 0 := Nat.eq_zero_of_le_zero h12
    subst hk₁; exact Subset.rfl
  | succ k₂ ih =>
    rcases Nat.eq_or_lt_of_le h12 with rfl | hlt
    · exact Subset.rfl
    · have hk₂_le : k₂ ≤ K := Nat.le_of_lt_succ h2
      have hstep := hrun.2.2.2.2.1 k₂ hk₂_le
      refine (ih (Nat.le_of_lt_succ hlt) (Nat.le_succ_of_le hk₂_le)).trans ?_
      rw [hstep.2.2.2.2]; exact Set.subset_insert _ _

/-- At every iteration `k ≤ K`, `h^{U_k}(x_k) ≤ h^U(x_k)`. -/
theorem singleRobustObj_le (hrun : IsSingleOptPessRun X U h U₀ U_seq x_seq ξ_seq K)
    {k : ℕ} (hk : k ≤ K) :
    singleRobustObj h (U_seq k) (x_seq k) ≤ singleRobustObj h U (x_seq k) := by
  have hstep := hrun.2.2.2.2.1 k hk
  have hbdd : BddAbove ((fun ξ ↦ h (x_seq k) ξ) '' U) :=
    ⟨h (x_seq k) (ξ_seq k), by rintro _ ⟨η, hη, rfl⟩; exact hstep.2.2.2.1 hη⟩
  exact singleRobustObj_le_of_subset
    (hrun.subset_U k (Nat.le_succ_of_le hk)) (hrun.nonempty k (Nat.le_succ_of_le hk)) hbdd

/-- Before termination (`k < K`), the scenario `ξ_seq k` is strictly new: `ξ_seq k ∉ U_seq k`. -/
theorem notMem_of_lt (hrun : IsSingleOptPessRun X U h U₀ U_seq x_seq ξ_seq K)
    {k : ℕ} (hk : k < K) : ξ_seq k ∉ U_seq k := by
  intro hmem
  have hstep := hrun.2.2.2.2.1 k hk.le
  have hlt := hrun.2.2.2.2.2.1 k hk
  have hU_eq : singleRobustObj h U (x_seq k) = h (x_seq k) (ξ_seq k) :=
    singleRobustObj_eq_of_isMaxOn hstep.2.2.1 hstep.2.2.2.1
  have hbdd_k : BddAbove ((fun ξ ↦ h (x_seq k) ξ) '' U_seq k) :=
    ((hrun.finite k (Nat.le_succ_of_le hk.le)).image _).bddAbove
  have hle : h (x_seq k) (ξ_seq k) ≤ singleRobustObj h (U_seq k) (x_seq k) :=
    le_singleRobustObj_of_mem hbdd_k hmem
  linarith

/-- Cardinality of `U_seq k` grows by `1` at each strict step `0 ≤ j < k ≤ K`. -/
theorem ncard_eq (hrun : IsSingleOptPessRun X U h U₀ U_seq x_seq ξ_seq K) :
    ∀ k ≤ K, (U_seq k).ncard = U₀.ncard + k := by
  intro k hk
  induction k with
  | zero => rw [hrun.1, Nat.add_zero]
  | succ k ih =>
    have hk_lt : k < K := hk
    have hstep := hrun.2.2.2.2.1 k hk_lt.le
    rw [hstep.2.2.2.2,
      Set.ncard_insert_of_notMem (hrun.notMem_of_lt hk_lt)
        (hrun.finite k (Nat.le_succ_of_le hk_lt.le)),
      ih hk_lt.le, Nat.add_assoc]

/-- Cardinality of `U_seq k ∩ S` grows by `1` at each strict step when `ξ_seq j ∈ S`
for all `j < K` and `S` is finite. -/
theorem ncard_inter_eq (hrun : IsSingleOptPessRun X U h U₀ U_seq x_seq ξ_seq K)
    {S : Set Ξ} (hS_fin : S.Finite) (hξ_S : ∀ k < K, ξ_seq k ∈ S) :
    ∀ k ≤ K, (U_seq k ∩ S).ncard = (U₀ ∩ S).ncard + k := by
  intro k hk
  induction k with
  | zero => rw [hrun.1, Nat.add_zero]
  | succ k ih =>
    have hk_lt : k < K := hk
    have hstep := hrun.2.2.2.2.1 k hk_lt.le
    have hinter : U_seq (k + 1) ∩ S = insert (ξ_seq k) (U_seq k ∩ S) := by
      rw [hstep.2.2.2.2]; exact Set.insert_inter_of_mem (hξ_S k hk_lt)
    have hnot : ξ_seq k ∉ U_seq k ∩ S := fun hm ↦ hrun.notMem_of_lt hk_lt hm.1
    rw [hinter, Set.ncard_insert_of_notMem hnot (hS_fin.subset Set.inter_subset_right),
      ih hk_lt.le, Nat.add_assoc]

/-- Monotonicity of `\eqref{eq:OptPess-LBSequence}` and $k$-th iteration bounds
`\eqref{eq:bounds-kth-iteration}` along a run `IsSingleOptPessRun`. -/
theorem singleOptVal_seq_mono (hrun : IsSingleOptPessRun X U h U₀ U_seq x_seq ξ_seq K)
    (hbdd : ∀ x ∈ X, BddAbove ((fun ξ ↦ h x ξ) '' U))
    {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (h2 : k₂ ≤ K) :
    singleOptVal X (U_seq k₁) h ≤ singleOptVal X (U_seq k₂) h ∧
      singleOptVal X (U_seq k₂) h ≤ singleOptVal X U h ∧
      singleOptVal X U h ≤ singleRobustObj h U (x_seq k₂) := by
  have hstep₁ := hrun.2.2.2.2.1 k₁ (h12.trans h2)
  have hstep₂ := hrun.2.2.2.2.1 k₂ h2
  have hX_ne : X.Nonempty := ⟨x_seq k₁, hstep₁.1⟩
  have hbdd₁ := bddBelow_singleRobustObj_image_of_isMinOn hstep₁.2.1
  have hbdd₂ := bddBelow_singleRobustObj_image_of_isMinOn hstep₂.2.1
  have h12_val : singleOptVal X (U_seq k₁) h ≤ singleOptVal X (U_seq k₂) h :=
    singleOptVal_le_of_subset hX_ne (hrun.mono h12 (Nat.le_succ_of_le h2))
      (hrun.nonempty k₁ (Nat.le_succ_of_le (h12.trans h2))) hbdd₁
      fun x hx ↦ (hbdd x hx).mono (Set.image_mono (hrun.subset_U k₂ (Nat.le_succ_of_le h2)))
  have hbounds := singleOptVal_bounds_kth_iteration hX_ne
    (hrun.subset_U k₂ (Nat.le_succ_of_le h2)) (hrun.nonempty k₂ (Nat.le_succ_of_le h2))
    hbdd₂ hbdd hstep₂.1
  exact ⟨h12_val, hbounds.1, hbounds.2⟩

end IsSingleOptPessRun

end Algorithm

/-! ### Correctness, finite termination bounds (`lem:OptPessSingleObjective`), and existence -/

section LemmaAndExistence

/-- Optimality at termination of `algo:OptPess-single-objective`: when `h^U(x_K) = h^{U_K}(x_K)`
and `h x ·` is bounded above on `U` for all `x ∈ X`, `x_K` minimizes `singleRobustObj h U` on `X`
and attains `singleOptVal X U h`. -/
theorem lem_optPessSingleObjective_optimal {U_dec Ξ : Type*}
    {X : Set U_dec} {U : Set Ξ} {h : U_dec → Ξ → ℝ} {U₀ : Set Ξ}
    {U_seq : ℕ → Set Ξ} {x_seq : ℕ → U_dec} {ξ_seq : ℕ → Ξ} {K : ℕ}
    (hrun : IsSingleOptPessRun X U h U₀ U_seq x_seq ξ_seq K)
    (hbdd : ∀ x ∈ X, BddAbove ((fun ξ ↦ h x ξ) '' U)) :
    x_seq K ∈ X ∧ IsMinOn (singleRobustObj h U) X (x_seq K) ∧
      singleOptVal X U h = singleRobustObj h U (x_seq K) := by
  have hstepK := hrun.2.2.2.2.1 K le_rfl
  have hmin : IsMinOn (singleRobustObj h U) X (x_seq K) := fun x hx ↦ calc
    singleRobustObj h U (x_seq K) = singleRobustObj h (U_seq K) (x_seq K) := hrun.2.2.2.2.2.2
    _ ≤ singleRobustObj h (U_seq K) x := hstepK.2.1 hx
    _ ≤ singleRobustObj h U x := singleRobustObj_le_of_subset
      (hrun.subset_U K (Nat.le_succ K)) (hrun.nonempty K (Nat.le_succ K)) (hbdd x hx)
  exact ⟨hstepK.1, hmin, singleOptVal_eq_of_isMinOn hstepK.1 hmin⟩

/-- Part (i) of Lemma `lem:OptPessSingleObjective`: when `U` is finite, any terminating run
returns an optimal solution in at most `U.ncard` iterations (`K + 1 ≤ U.ncard`). -/
theorem lem_optPessSingleObjective_finite {U_dec Ξ : Type*}
    {X : Set U_dec} {U : Set Ξ} {h : U_dec → Ξ → ℝ} {U₀ : Set Ξ}
    {U_seq : ℕ → Set Ξ} {x_seq : ℕ → U_dec} {ξ_seq : ℕ → Ξ} {K : ℕ}
    (hU_fin : U.Finite) (hrun : IsSingleOptPessRun X U h U₀ U_seq x_seq ξ_seq K) :
    x_seq K ∈ X ∧ IsMinOn (singleRobustObj h U) X (x_seq K) ∧
      singleOptVal X U h = singleRobustObj h U (x_seq K) ∧ K + 1 ≤ U.ncard := by
  have hopt := lem_optPessSingleObjective_optimal hrun fun x _ ↦ (hU_fin.image _).bddAbove
  have hpos : 1 ≤ U₀.ncard := (Set.ncard_pos hrun.2.1).mpr hrun.2.2.1
  have hcardK : (U_seq K).ncard = U₀.ncard + K := hrun.ncard_eq K le_rfl
  have hle_U : (U_seq K).ncard ≤ U.ncard :=
    Set.ncard_le_ncard (hrun.subset_U K (Nat.le_succ K)) hU_fin
  exact ⟨hopt.1, hopt.2.1, hopt.2.2, by omega⟩

/-- Sharp general iteration bound for Part (ii) of Lemma `lem:OptPessSingleObjective`:
when `(U.extremePoints ℝ).Finite`, any extreme-point run terminates in at most
`(U.extremePoints ℝ).ncard + 1` iterations (`K + 1 ≤ (U.extremePoints ℝ).ncard + 1`). -/
theorem lem_optPessSingleObjective_extreme_bound {U_dec E : Type*}
    [AddCommGroup E] [Module ℝ E]
    {X : Set U_dec} {U : Set E} {h : U_dec → E → ℝ} {U₀ : Set E}
    {U_seq : ℕ → Set E} {x_seq : ℕ → U_dec} {ξ_seq : ℕ → E} {K : ℕ}
    (hExt_fin : (U.extremePoints ℝ).Finite)
    (hrun : IsSingleOptPessExtremeRun X U h U₀ U_seq x_seq ξ_seq K) :
    K + 1 ≤ (U.extremePoints ℝ).ncard + 1 := by
  have hcardK := hrun.1.ncard_inter_eq hExt_fin (fun k hk ↦ hrun.2 k hk.le) K le_rfl
  have hle : (U_seq K ∩ U.extremePoints ℝ).ncard ≤ (U.extremePoints ℝ).ncard :=
    Set.ncard_le_ncard Set.inter_subset_right hExt_fin
  omega

/-- Refined iteration bound for Part (ii) of Lemma `lem:OptPessSingleObjective`: when
`U₀` meets `U.extremePoints ℝ`, any extreme-point run terminates in at most
`(U.extremePoints ℝ).ncard` iterations (`K + 1 ≤ (U.extremePoints ℝ).ncard`). -/
theorem lem_optPessSingleObjective_extreme_bound_of_inter_nonempty {U_dec E : Type*}
    [AddCommGroup E] [Module ℝ E]
    {X : Set U_dec} {U : Set E} {h : U_dec → E → ℝ} {U₀ : Set E}
    {U_seq : ℕ → Set E} {x_seq : ℕ → U_dec} {ξ_seq : ℕ → E} {K : ℕ}
    (hExt_fin : (U.extremePoints ℝ).Finite) (hU₀_ext : (U₀ ∩ U.extremePoints ℝ).Nonempty)
    (hrun : IsSingleOptPessExtremeRun X U h U₀ U_seq x_seq ξ_seq K) :
    K + 1 ≤ (U.extremePoints ℝ).ncard := by
  have hpos : 1 ≤ (U₀ ∩ U.extremePoints ℝ).ncard :=
    (Set.ncard_pos (hExt_fin.subset Set.inter_subset_right)).mpr hU₀_ext
  have hcardK := hrun.1.ncard_inter_eq hExt_fin (fun k hk ↦ hrun.2 k hk.le) K le_rfl
  have hle : (U_seq K ∩ U.extremePoints ℝ).ncard ≤ (U.extremePoints ℝ).ncard :=
    Set.ncard_le_ncard Set.inter_subset_right hExt_fin
  omega

/-- Part (ii) of Lemma `lem:OptPessSingleObjective` in the polytopal case: for a compact convex
polyhedron `U` with continuous `h x ·` on `convexHull ℝ U`, any extreme-point run terminates at
an optimal solution in at most `(U.extremePoints ℝ).ncard + 1` iterations, and in at most
`(U.extremePoints ℝ).ncard` iterations when `(U₀ ∩ U.extremePoints ℝ).Nonempty`. -/
theorem lem_optPessSingleObjective_polytope {U_dec E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Set U_dec} {U : Set E} {h : U_dec → E → ℝ} {U₀ : Set E}
    {U_seq : ℕ → Set E} {x_seq : ℕ → U_dec} {ξ_seq : ℕ → E} {K : ℕ}
    (hU : Convex.IsCompactPolyhedron U)
    (hcont : ∀ x ∈ X, ContinuousOn (fun ξ ↦ h x ξ) (convexHull ℝ U))
    (hrun : IsSingleOptPessExtremeRun X U h U₀ U_seq x_seq ξ_seq K) :
    x_seq K ∈ X ∧ IsMinOn (singleRobustObj h U) X (x_seq K) ∧
      singleOptVal X U h = singleRobustObj h U (x_seq K) ∧
      K + 1 ≤ (U.extremePoints ℝ).ncard + 1 ∧
      ((U₀ ∩ U.extremePoints ℝ).Nonempty → K + 1 ≤ (U.extremePoints ℝ).ncard) := by
  have hExt_fin : (U.extremePoints ℝ).Finite :=
    (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp hU).2.extremePoints_finite
  have hbdd : ∀ x ∈ X, BddAbove ((fun ξ ↦ h x ξ) '' U) := fun x hx ↦
    hU.isCompact.bddAbove_image ((hcont x hx).mono (subset_convexHull ℝ U))
  have hopt := lem_optPessSingleObjective_optimal hrun.1 hbdd
  exact ⟨hopt.1, hopt.2.1, hopt.2.2,
    lem_optPessSingleObjective_extreme_bound hExt_fin hrun,
    fun hne ↦ lem_optPessSingleObjective_extreme_bound_of_inter_nonempty hExt_fin hne hrun⟩

/-- Part (ii) of Lemma `lem:OptPessSingleObjective` in the finite case with extreme-point
pessimization. -/
theorem lem_optPessSingleObjective_finite_extreme {U_dec E : Type*}
    [AddCommGroup E] [Module ℝ E]
    {X : Set U_dec} {U : Set E} {h : U_dec → E → ℝ} {U₀ : Set E}
    {U_seq : ℕ → Set E} {x_seq : ℕ → U_dec} {ξ_seq : ℕ → E} {K : ℕ}
    (hU_fin : U.Finite) (hrun : IsSingleOptPessExtremeRun X U h U₀ U_seq x_seq ξ_seq K) :
    x_seq K ∈ X ∧ IsMinOn (singleRobustObj h U) X (x_seq K) ∧
      singleOptVal X U h = singleRobustObj h U (x_seq K) ∧
      K + 1 ≤ (U.extremePoints ℝ).ncard + 1 ∧
      ((U₀ ∩ U.extremePoints ℝ).Nonempty → K + 1 ≤ (U.extremePoints ℝ).ncard) := by
  have hExt_fin : (U.extremePoints ℝ).Finite := hU_fin.subset extremePoints_subset
  have hopt := lem_optPessSingleObjective_optimal hrun.1 fun x _ ↦ (hU_fin.image _).bddAbove
  exact ⟨hopt.1, hopt.2.1, hopt.2.2,
    lem_optPessSingleObjective_extreme_bound hExt_fin hrun,
    fun hne ↦ lem_optPessSingleObjective_extreme_bound_of_inter_nonempty hExt_fin hne hrun⟩

private lemma exists_singleOptPessRun_in_finite_pessSet {U_dec Ξ : Type*}
    {X : Set U_dec} {U S : Set Ξ} {h : U_dec → Ξ → ℝ} {U₀ : Set Ξ}
    (hS_sub : S ⊆ U) (hS_fin : S.Finite)
    (hU₀_fin : U₀.Finite) (hU₀_ne : U₀.Nonempty) (hU₀_sub : U₀ ⊆ U)
    (hopt_sub : ∀ U' ⊆ U, U'.Finite → U'.Nonempty →
      ∃ x ∈ X, IsMinOn (singleRobustObj h U') X x)
    (hpess : ∀ x ∈ X, ∃ ξ ∈ S, IsMaxOn (fun η ↦ h x η) U ξ) :
    ∃ (U_seq : ℕ → Set Ξ) (x_seq : ℕ → U_dec) (ξ_seq : ℕ → Ξ) (K : ℕ),
      IsSingleOptPessRun X U h U₀ U_seq x_seq ξ_seq K ∧ ∀ k ≤ K, ξ_seq k ∈ S := by
  classical
  let Sub := {W : Set Ξ // W ⊆ U ∧ W.Finite ∧ W.Nonempty}
  let step : Sub → Sub × U_dec × Ξ := fun W ↦
    let x := (hopt_sub W.1 W.2.1 W.2.2.1 W.2.2.2).choose
    let hx := (hopt_sub W.1 W.2.1 W.2.2.1 W.2.2.2).choose_spec
    let ξ := (hpess x hx.1).choose
    let hξ := (hpess x hx.1).choose_spec
    (⟨insert ξ W.1, Set.insert_subset_iff.mpr ⟨hS_sub hξ.1, W.2.1⟩,
      W.2.2.1.insert ξ, W.2.2.2.mono (Set.subset_insert _ _)⟩, x, ξ)
  let W_seq : ℕ → Sub := Nat.rec ⟨U₀, hU₀_sub, hU₀_fin, hU₀_ne⟩ fun _ W ↦ (step W).1
  let U_seq : ℕ → Set Ξ := fun k ↦ (W_seq k).1
  let x_seq : ℕ → U_dec := fun k ↦ (step (W_seq k)).2.1
  let ξ_seq : ℕ → Ξ := fun k ↦ (step (W_seq k)).2.2
  have hstep_all : ∀ k : ℕ,
      IsSingleOptPessStep X U h (U_seq k) (U_seq (k + 1)) (x_seq k) (ξ_seq k) ∧
      ξ_seq k ∈ S := fun k ↦ by
    have hx := (hopt_sub (W_seq k).1 (W_seq k).2.1 (W_seq k).2.2.1 (W_seq k).2.2.2).choose_spec
    have hξ := (hpess (x_seq k) hx.1).choose_spec
    exact ⟨⟨hx.1, hx.2, hS_sub hξ.1, hξ.2, rfl⟩, hξ.1⟩
  have hle_all : ∀ k : ℕ,
      singleRobustObj h (U_seq k) (x_seq k) ≤ singleRobustObj h U (x_seq k) := fun k ↦ by
    have hs := (hstep_all k).1
    have hbdd : BddAbove ((fun η ↦ h (x_seq k) η) '' U) :=
      ⟨h (x_seq k) (ξ_seq k), by rintro _ ⟨η, hη, rfl⟩; exact hs.2.2.2.1 hη⟩
    exact singleRobustObj_le_of_subset (W_seq k).2.1 (W_seq k).2.2.2 hbdd
  have hex_term : ∃ k : ℕ,
      singleRobustObj h U (x_seq k) = singleRobustObj h (U_seq k) (x_seq k) := by
    by_contra hno
    push Not at hno
    have hlt_all : ∀ k : ℕ,
        singleRobustObj h (U_seq k) (x_seq k) < singleRobustObj h U (x_seq k) :=
      fun k ↦ lt_of_le_of_ne (hle_all k) (Ne.symm (hno k))
    have hcard : ∀ k : ℕ, (U_seq k ∩ S).ncard = (U₀ ∩ S).ncard + k := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        have hs := hstep_all k
        have hnot : ξ_seq k ∉ U_seq k := fun hm ↦ by
          have hU_eq := singleRobustObj_eq_of_isMaxOn hs.1.2.2.1 hs.1.2.2.2.1
          have hbdd_k : BddAbove ((fun η ↦ h (x_seq k) η) '' U_seq k) :=
            ((W_seq k).2.2.1.image _).bddAbove
          have hle := le_singleRobustObj_of_mem hbdd_k hm
          linarith [hlt_all k]
        have hinter : U_seq (k + 1) ∩ S = insert (ξ_seq k) (U_seq k ∩ S) := by
          rw [hs.1.2.2.2.2]; exact Set.insert_inter_of_mem hs.2
        have hnot_inter : ξ_seq k ∉ U_seq k ∩ S := fun hm ↦ hnot hm.1
        rw [hinter, Set.ncard_insert_of_notMem hnot_inter (hS_fin.subset Set.inter_subset_right),
          ih, Nat.add_assoc]
    have hle_S : (U_seq (S.ncard + 1) ∩ S).ncard ≤ S.ncard :=
      Set.ncard_le_ncard Set.inter_subset_right hS_fin
    have heq_S := hcard (S.ncard + 1)
    omega
  let K : ℕ := Nat.find hex_term
  exact ⟨U_seq, x_seq, ξ_seq, K,
    ⟨rfl, hU₀_fin, hU₀_ne, hU₀_sub, fun k _ ↦ (hstep_all k).1,
      fun k hk ↦ lt_of_le_of_ne (hle_all k) (Ne.symm (Nat.find_min hex_term hk)),
      Nat.find_spec hex_term⟩,
    fun k _ ↦ (hstep_all k).2⟩

/-- Existence of a terminating run of `algo:OptPess-single-objective` for any finite `U` when
every finite nonempty subproblem `P^single(U')` attains its minimum on `X`. -/
theorem exists_singleOptPessRun_of_finite {U_dec Ξ : Type*}
    {X : Set U_dec} {U : Set Ξ} {h : U_dec → Ξ → ℝ} {U₀ : Set Ξ}
    (hU_fin : U.Finite) (hU₀_fin : U₀.Finite) (hU₀_ne : U₀.Nonempty) (hU₀_sub : U₀ ⊆ U)
    (hopt_sub : ∀ U' ⊆ U, U'.Finite → U'.Nonempty →
      ∃ x ∈ X, IsMinOn (singleRobustObj h U') X x) :
    ∃ (U_seq : ℕ → Set Ξ) (x_seq : ℕ → U_dec) (ξ_seq : ℕ → Ξ) (K : ℕ),
      IsSingleOptPessRun X U h U₀ U_seq x_seq ξ_seq K ∧
      x_seq K ∈ X ∧ IsMinOn (singleRobustObj h U) X (x_seq K) ∧
      singleOptVal X U h = singleRobustObj h U (x_seq K) ∧ K + 1 ≤ U.ncard := by
  have hU_ne : U.Nonempty := hU₀_ne.mono hU₀_sub
  obtain ⟨U_seq, x_seq, ξ_seq, K, hrun, -⟩ :=
    exists_singleOptPessRun_in_finite_pessSet Subset.rfl hU_fin hU₀_fin hU₀_ne hU₀_sub hopt_sub
      fun x _ ↦ exists_isMaxOn_of_finite hU_fin hU_ne x
  have hres := lem_optPessSingleObjective_finite hU_fin hrun
  exact ⟨U_seq, x_seq, ξ_seq, K, hrun, hres.1, hres.2.1, hres.2.2.1, hres.2.2.2⟩

/-- Existence of a terminating extreme-point run of `algo:OptPess-single-objective` when `U` is
finite nonempty or a compact convex polyhedron, `h x ·` is quasiconvex on `convexHull ℝ U` for
all `x ∈ X`, and every finite nonempty subproblem `P^single(U')` attains its minimum on `X`. -/
theorem exists_singleOptPessExtremeRun_of_quasiconvexOn {U_dec E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Set U_dec} {U : Set E} {h : U_dec → E → ℝ} {U₀ : Set E}
    (hU : (U.Finite ∧ U.Nonempty) ∨ Convex.IsCompactPolyhedron U)
    (hqc : ∀ x ∈ X, QuasiconvexOn ℝ (convexHull ℝ U) (fun ξ ↦ h x ξ))
    (hU₀_fin : U₀.Finite) (hU₀_ne : U₀.Nonempty) (hU₀_sub : U₀ ⊆ U)
    (hopt_sub : ∀ U' ⊆ U, U'.Finite → U'.Nonempty →
      ∃ x ∈ X, IsMinOn (singleRobustObj h U') X x) :
    ∃ (U_seq : ℕ → Set E) (x_seq : ℕ → U_dec) (ξ_seq : ℕ → E) (K : ℕ),
      IsSingleOptPessExtremeRun X U h U₀ U_seq x_seq ξ_seq K ∧
      x_seq K ∈ X ∧ IsMinOn (singleRobustObj h U) X (x_seq K) ∧
      singleOptVal X U h = singleRobustObj h U (x_seq K) ∧
      K + 1 ≤ (U.extremePoints ℝ).ncard + 1 ∧
      ((U₀ ∩ U.extremePoints ℝ).Nonempty → K + 1 ≤ (U.extremePoints ℝ).ncard) := by
  have hExt_fin : (U.extremePoints ℝ).Finite := by
    rcases hU with ⟨hU_fin, -⟩ | hU_poly
    · exact hU_fin.subset extremePoints_subset
    · exact (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp
        hU_poly).2.extremePoints_finite
  obtain ⟨U_seq, x_seq, ξ_seq, K, hrun, hξ_ext⟩ := exists_singleOptPessRun_in_finite_pessSet
    extremePoints_subset hExt_fin hU₀_fin hU₀_ne hU₀_sub hopt_sub
    fun x hx ↦ exists_mem_extremePoints_isMaxOn_single_of_quasiconvexOn hU (hqc x hx)
  have hbdd : ∀ x ∈ X, BddAbove ((fun ξ ↦ h x ξ) '' U) := fun x hx ↦ by
    obtain ⟨ξ, -, hmax⟩ := exists_mem_extremePoints_isMaxOn_single_of_quasiconvexOn hU (hqc x hx)
    exact ⟨h x ξ, by rintro _ ⟨η, hη, rfl⟩; exact hmax hη⟩
  have hopt := lem_optPessSingleObjective_optimal hrun hbdd
  have hextrun : IsSingleOptPessExtremeRun X U h U₀ U_seq x_seq ξ_seq K := ⟨hrun, hξ_ext⟩
  exact ⟨U_seq, x_seq, ξ_seq, K, hextrun, hopt.1, hopt.2.1, hopt.2.2,
    lem_optPessSingleObjective_extreme_bound hExt_fin hextrun,
    fun hne ↦ lem_optPessSingleObjective_extreme_bound_of_inter_nonempty hExt_fin hne hextrun⟩

/-- Existence of a terminating run of `algo:OptPess-single-objective` under the standing
assumptions of Section 4.1 (`U` finite or polytopal with continuous quasiconvex `h x ·`), when
every finite nonempty subproblem `P^single(U')` attains its minimum on `X`. -/
theorem exists_singleOptPessRun {U_dec E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Set U_dec} {U : Set E} {h : U_dec → E → ℝ} {U₀ : Set E}
    (hU : U.Finite ∨ (Convex.IsCompactPolyhedron U ∧
      ∀ x ∈ X, ContinuousOn (fun ξ ↦ h x ξ) (convexHull ℝ U) ∧
        QuasiconvexOn ℝ (convexHull ℝ U) (fun ξ ↦ h x ξ)))
    (hU₀_fin : U₀.Finite) (hU₀_ne : U₀.Nonempty) (hU₀_sub : U₀ ⊆ U)
    (hopt_sub : ∀ U' ⊆ U, U'.Finite → U'.Nonempty →
      ∃ x ∈ X, IsMinOn (singleRobustObj h U') X x) :
    ∃ (U_seq : ℕ → Set E) (x_seq : ℕ → U_dec) (ξ_seq : ℕ → E) (K : ℕ),
      IsSingleOptPessRun X U h U₀ U_seq x_seq ξ_seq K ∧
      x_seq K ∈ X ∧ IsMinOn (singleRobustObj h U) X (x_seq K) ∧
      singleOptVal X U h = singleRobustObj h U (x_seq K) := by
  rcases hU with hU_fin | ⟨hU_poly, hreg⟩
  · obtain ⟨U_seq, x_seq, ξ_seq, K, hrun, hxK, hmin, hval, -⟩ :=
      exists_singleOptPessRun_of_finite hU_fin hU₀_fin hU₀_ne hU₀_sub hopt_sub
    exact ⟨U_seq, x_seq, ξ_seq, K, hrun, hxK, hmin, hval⟩
  · obtain ⟨U_seq, x_seq, ξ_seq, K, hextrun, hxK, hmin, hval, -, -⟩ :=
      exists_singleOptPessExtremeRun_of_quasiconvexOn (Or.inr hU_poly)
        (fun x hx ↦ (hreg x hx).2) hU₀_fin hU₀_ne hU₀_sub hopt_sub
    exact ⟨U_seq, x_seq, ξ_seq, K, hextrun.1, hxK, hmin, hval⟩

/-- Compact-feasible-set specialization: if `X` is nonempty and compact and `x ↦ h x ξ` is
continuous on `X` for every `ξ ∈ U`, then every finite nonempty subproblem `P^single(U')`
attains its minimum on `X`, so a terminating run exists. -/
theorem exists_singleOptPessRun_of_isCompact {U_dec E : Type*}
    [TopologicalSpace U_dec] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Set U_dec} {U : Set E} {h : U_dec → E → ℝ} {U₀ : Set E}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (hcont_x : ∀ ξ ∈ U, ContinuousOn (fun x ↦ h x ξ) X)
    (hU : U.Finite ∨ (Convex.IsCompactPolyhedron U ∧
      ∀ x ∈ X, ContinuousOn (fun ξ ↦ h x ξ) (convexHull ℝ U) ∧
        QuasiconvexOn ℝ (convexHull ℝ U) (fun ξ ↦ h x ξ)))
    (hU₀_fin : U₀.Finite) (hU₀_ne : U₀.Nonempty) (hU₀_sub : U₀ ⊆ U) :
    ∃ (U_seq : ℕ → Set E) (x_seq : ℕ → U_dec) (ξ_seq : ℕ → E) (K : ℕ),
      IsSingleOptPessRun X U h U₀ U_seq x_seq ξ_seq K ∧
      x_seq K ∈ X ∧ IsMinOn (singleRobustObj h U) X (x_seq K) ∧
      singleOptVal X U h = singleRobustObj h U (x_seq K) := by
  refine exists_singleOptPessRun hU hU₀_fin hU₀_ne hU₀_sub fun U' hU'_sub hU'_fin hU'_ne ↦
    hX_comp.exists_isMinOn hX_ne
      (continuousOn_singleRobustObj_of_finite hU'_fin hU'_ne fun ξ hξ ↦ hcont_x ξ (hU'_sub hξ))

end LemmaAndExistence

/-! ### Non-degenerate multi-step witness -/

section Witness

/-- Concrete non-degenerate multi-step witness of `algo:OptPess-single-objective` with
polytopal uncertainty `U = [-1, 1]`, feasible set `X = [-1, 1]`, bilinear objective
`h x ξ = x * ξ`, and initial extreme point `U₀ = {-1}`: the run performs `K + 1 = 2` iterations
(`x_seq 0 = 1`, `ξ_seq 0 = 1`, `x_seq 1 = 0`, `ξ_seq 1 = 1`), attaining the unique robust
optimum `x* = 0` with `singleOptVal X U h = 0` within `(U.extremePoints ℝ).ncard = 2`. -/
theorem exists_nontrivial_singleOptPess_witness :
    ∃ (X U U₀ : Set ℝ) (h : ℝ → ℝ → ℝ)
      (U_seq : ℕ → Set ℝ) (x_seq ξ_seq : ℕ → ℝ),
      X = Set.Icc (-1 : ℝ) 1 ∧ U = Set.Icc (-1 : ℝ) 1 ∧ U₀ = {(-1 : ℝ)} ∧
      Convex.IsCompactPolyhedron U ∧ (U₀ ∩ U.extremePoints ℝ).Nonempty ∧
      IsSingleOptPessExtremeRun X U h U₀ U_seq x_seq ξ_seq 1 ∧
      x_seq 0 = 1 ∧ x_seq 1 = 0 ∧ IsMinOn (singleRobustObj h U) X (x_seq 1) ∧
      singleOptVal X U h = 0 ∧ 1 + 1 ≤ (U.extremePoints ℝ).ncard := by
  let X : Set ℝ := Set.Icc (-1 : ℝ) 1
  let U : Set ℝ := Set.Icc (-1 : ℝ) 1
  let U₀ : Set ℝ := {(-1 : ℝ)}
  let h : ℝ → ℝ → ℝ := fun x ξ ↦ x * ξ
  let U_seq : ℕ → Set ℝ := fun k ↦ if k = 0 then {(-1 : ℝ)} else {(1 : ℝ), -1}
  let x_seq : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 0
  let ξ_seq : ℕ → ℝ := fun _ ↦ 1
  have hU_poly : Convex.IsCompactPolyhedron U := by
    have h0 : (0 : ℝ) ∈ U := by norm_num [U]
    refine Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr ⟨⟨0, h0⟩, {(-1 : ℝ), 1}, ?_⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, convexHull_pair,
      segment_eq_Icc (show (-1 : ℝ) ≤ 1 by norm_num), U]
  have hExt_eq : U.extremePoints ℝ = {(-1 : ℝ), 1} := Set.extremePoints_Icc (by norm_num)
  have hU₀_ext : (U₀ ∩ U.extremePoints ℝ).Nonempty := ⟨-1, rfl, hExt_eq ▸ Or.inl rfl⟩
  have h1U : (1 : ℝ) ∈ U := by norm_num [U]
  have hstep0 : IsSingleOptPessStep X U h (U_seq 0) (U_seq 1) (x_seq 0) (ξ_seq 0) := by
    refine ⟨by norm_num [X, x_seq], fun x hx ↦ ?_, h1U, fun ξ hξ ↦ ?_, by simp [U_seq, ξ_seq]⟩
    · change singleRobustObj h (U_seq 0) (x_seq 0) ≤ singleRobustObj h (U_seq 0) x
      have hsingle (y : ℝ) : singleRobustObj h {(-1 : ℝ)} y = -y := by
        simp [singleRobustObj_apply, h]
      have hU0 : U_seq 0 = {(-1 : ℝ)} := by simp [U_seq]
      have hx_le : x ≤ 1 := hx.2
      rw [hU0, hsingle, hsingle]; simp only [x_seq, ↓reduceIte]; linarith
    · change h (x_seq 0) ξ ≤ h (x_seq 0) (ξ_seq 0)
      have hξ_le : ξ ≤ 1 := hξ.2
      simp only [x_seq, ↓reduceIte, ξ_seq, h, one_mul]; exact hξ_le
  have hstep1 : IsSingleOptPessStep X U h (U_seq 1) (U_seq 2) (x_seq 1) (ξ_seq 1) := by
    refine ⟨by norm_num [X, x_seq], fun x _ ↦ ?_, h1U, fun ξ _ ↦ by simp [x_seq, ξ_seq, h], ?_⟩
    · change singleRobustObj h (U_seq 1) (x_seq 1) ≤ singleRobustObj h (U_seq 1) x
      have h0 : singleRobustObj h {(1 : ℝ), -1} 0 = 0 := by
        have hIm : (fun ξ ↦ h 0 ξ) '' {(1 : ℝ), -1} = {0} := by ext r; simp [h]
        rw [singleRobustObj_apply, hIm, csSup_singleton]
      have hx1 : x ≤ singleRobustObj h {(1 : ℝ), -1} x := by simp [h]
      have hx2 : -x ≤ singleRobustObj h {(1 : ℝ), -1} x := by simp [h]
      simp only [U_seq, x_seq, one_ne_zero, ↓reduceIte]; rw [h0]; linarith
    · ext r; simp only [U_seq, OfNat.ofNat_ne_zero, ↓reduceIte, one_ne_zero, ξ_seq,
        Set.mem_insert_iff]; tauto
  have hlt0 : singleRobustObj h (U_seq 0) (x_seq 0) < singleRobustObj h U (x_seq 0) := by
    have h0 : singleRobustObj h (U_seq 0) (x_seq 0) = -1 := by
      simp [U_seq, x_seq, singleRobustObj_apply, h]
    have h1 : singleRobustObj h U (x_seq 0) = 1 :=
      (singleRobustObj_eq_of_isMaxOn h1U fun ξ hξ ↦ by
        change h (x_seq 0) ξ ≤ h (x_seq 0) 1
        have hξ_le : ξ ≤ 1 := hξ.2
        simp only [x_seq, ↓reduceIte, h, one_mul]; exact hξ_le).trans (by simp [x_seq, h])
    linarith
  have hImU1 : (fun ξ ↦ h (x_seq 1) ξ) '' U = {0} := by
    ext r
    simp only [x_seq, one_ne_zero, ↓reduceIte, h, zero_mul, Set.mem_image, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦ ⟨0, by norm_num [U], hr.symm⟩⟩
  have hterm1 : singleRobustObj h U (x_seq 1) = singleRobustObj h (U_seq 1) (x_seq 1) := by
    have hIm1 : (fun ξ ↦ h (x_seq 1) ξ) '' U_seq 1 = {0} := by ext r; simp [U_seq, x_seq, h]
    rw [singleRobustObj_apply, singleRobustObj_apply, hImU1, hIm1]
  have hrun : IsSingleOptPessRun X U h U₀ U_seq x_seq ξ_seq 1 := by
    refine ⟨rfl, Set.finite_singleton _, Set.singleton_nonempty _, by norm_num [U₀, U],
      fun k hk ↦ ?_, fun k hk ↦ ?_, hterm1⟩
    · rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> [exact hstep0; exact hstep1]
    · have hk0 : k = 0 := by omega
      subst hk0; exact hlt0
  have hextrun : IsSingleOptPessExtremeRun X U h U₀ U_seq x_seq ξ_seq 1 :=
    ⟨hrun, fun _ _ ↦ hExt_eq ▸ Or.inr rfl⟩
  have hopt := lem_optPessSingleObjective_optimal hrun fun x _ ↦
    hU_poly.isCompact.bddAbove_image (by fun_prop : Continuous fun ξ ↦ h x ξ).continuousOn
  have hval0 : singleOptVal X U h = 0 := by
    rw [hopt.2.2, singleRobustObj_apply, hImU1, csSup_singleton]
  have hcard_ext : (U.extremePoints ℝ).ncard = 2 := by rw [hExt_eq, Set.ncard_pair (by norm_num)]
  exact ⟨X, U, U₀, h, U_seq, x_seq, ξ_seq, rfl, rfl, rfl, hU_poly, hU₀_ext,
    hextrun, rfl, rfl, hopt.2.1, hval0, by omega⟩

end Witness

end Papers.arxiv_2311_01883
