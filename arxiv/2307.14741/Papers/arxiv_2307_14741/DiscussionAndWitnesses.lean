module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Cros, Pierre-Olivier Amblard,
   Christophe Prieur, Jean-François Da Rocha, "Optimality of Split Covariance Intersection
   Fusion", arXiv:2307.14741, https://arxiv.org/abs/2307.14741. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_14741.BarShalom
public import Papers.arxiv_2307_14741.Model
public import Papers.arxiv_2307_14741.SCICalculus
public import Papers.arxiv_2307_14741.TightnessAndOptimality
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Analysis.Convex.Deriv
import Papers.arxiv_2307_14741.MatrixCalculus
import Papers.arxiv_2307_14741.MinimalVolume
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Discussion, Special Cases, Bounded Correlation, and Concrete Witnesses

This module formalizes Section 7 (Discussion), Appendix A.5 (Convexity of Trace), concrete
`Fin 2` numerical witnesses for Figures 1–4, joint Problem 1 satisfiability witnesses, and the
Case 1 Woodbury sign erratum witness from `cros_optimality_2023.tex` (`arXiv:2307.14741`).

## Main declarations

* `Papers.arxiv_2307_14741.IsProblem12Solution`,
  `Papers.arxiv_2307_14741.isProblem12Solution_iff_isProblem1Solution`,
  `Papers.arxiv_2307_14741.sInf_problem1_eq_sInf_problem12`: scalarization reduction of
  Problem 1 to the 1D optimization Problem 12 over `ω ∈ [0, 1]`.
* `Papers.arxiv_2307_14741.hasDerivAt_trace_sciBound`,
  `Papers.arxiv_2307_14741.hasDerivAt_trace_sciBoundDeriv`,
  `Papers.arxiv_2307_14741.trace_sciBoundSecondDeriv_pos`,
  `Papers.arxiv_2307_14741.convexOn_trace_sciBound`,
  `Papers.arxiv_2307_14741.strictConvexOn_trace_sciBound`: convexity and strict convexity of
  `ω ↦ trace (sciBound P_A Q_A P_B Q_B ω)` on `[0, 1]`.
* `Papers.arxiv_2307_14741.sciBound_one_half_eq`,
  `Papers.arxiv_2307_14741.sciBound_one_half_le`,
  `Papers.arxiv_2307_14741.tightlyCircumscribes_one_iff_eq_half`,
  `Papers.arxiv_2307_14741.tightlyCircumscribes_one_iff`,
  `Papers.arxiv_2307_14741.isProblem1Solution_one_iff_eq`: unique tightness and universal
  optimality of `(3 / 2) • 1` at `ω = 1 / 2` for `P_A = P_B = Q_A = Q_B = 1`.
* `Papers.arxiv_2307_14741.sciPrecision_zero_right`,
  `Papers.arxiv_2307_14741.admissibleSplit_zero_zero`,
  `Papers.arxiv_2307_14741.sciPrecision_zero_left`,
  `Papers.arxiv_2307_14741.sciBound_zero_left`,
  `Papers.arxiv_2307_14741.isProblem1Solution_if`,
  `Papers.arxiv_2307_14741.minimalVolume_zero_left`: CI (`Q_A = Q_B = 0`) and Information
  Filter (`P_A = P_B = 0`) limits of SCI.
* `Papers.arxiv_2307_14741.wuWeight`, `Papers.arxiv_2307_14741.sciPrecision_boundedCorr_eq`,
  `Papers.arxiv_2307_14741.sciBound_boundedCorr_def_eq`,
  `Papers.arxiv_2307_14741.sciPrecision_boundedCorr_gamma_eq`,
  `Papers.arxiv_2307_14741.isProblem1Solution_boundedCorr_iff`,
  `Papers.arxiv_2307_14741.exists_wu_isProblem1Solution`,
  `Papers.arxiv_2307_14741.admissibleBoundedCorr_mono`,
  `Papers.arxiv_2307_14741.minimalVolume_boundedCorr_mono`,
  `Papers.arxiv_2307_14741.iInter_ciBound_eq_inter`,
  `Papers.arxiv_2307_14741.minimalVolume_boundedCorr_subset_inter_ci`: Wu bounded-correlation
  family, universal optimality for `ρ ∈ (0, 1)`, and monotonicity of the minimal volume in `ρ`.
* `Papers.arxiv_2307_14741.mat2`, `Papers.arxiv_2307_14741.figPA`,
  `Papers.arxiv_2307_14741.figQA`, `Papers.arxiv_2307_14741.figPB`,
  `Papers.arxiv_2307_14741.figQB`, `Papers.arxiv_2307_14741.figPAB0`,
  `Papers.arxiv_2307_14741.fig_conservative_bound`,
  `Papers.arxiv_2307_14741.exists_fig_splitEstimators`,
  `Papers.arxiv_2307_14741.exists_fig_problem1_solution_trace`,
  `Papers.arxiv_2307_14741.exists_fig_problem1_solution_det`,
  `Papers.arxiv_2307_14741.case1_woodbury_printed_ne_witness`: concrete `Fin 2` witnesses for
  Figs. 1–4, intended-domain probabilistic and Problem 1 witnesses, and the Case 1 Woodbury
  erratum witness.

## Source correspondence

* Section 7, Problem 12: `IsProblem12Solution`, `isProblem12Solution_iff_isProblem1Solution`,
  `sInf_problem1_eq_sInf_problem12`.
* Section 7, Lemma 13 and Appendix A.5:
  `hasDerivAt_trace_sciBound`, `hasDerivAt_trace_sciBoundDeriv`,
  `trace_sciBoundSecondDeriv_pos`, `convexOn_trace_sciBound`, `strictConvexOn_trace_sciBound`.
* Section 7, unit covariance example `P_A = P_B = Q_A = Q_B = I`: `sciBound_one_half_eq`,
  `sciBound_one_half_le`, `tightlyCircumscribes_one_iff_eq_half`, `tightlyCircumscribes_one_iff`,
  `sciBound_one_half_le_of_isConservativeFusion`, `isProblem1Solution_one_iff_eq`.
* Section 7, CI and Information Filter limits (`eqs. (28a)–(28b)`): `sciPrecision_zero_right`,
  `sciBound_zero_right`, `sciGainA_zero_right`, `sciGainB_zero_right`,
  `admissibleSplit_eq_admissibleGeneral`, `admissibleSplit_zero_zero`, `sciPrecision_zero_left`,
  `sciBound_zero_left`, `sciGainA_zero_left`, `sciGainB_zero_left`, `isProblem1Solution_if`,
  `minimalVolume_zero_left`.
* Section 7, Wu bounded-correlation family (`eqs. (29a)–(29c)`, `(30a)–(30c)`) and Fig. 5:
  `wuWeight`, `sciPrecision_boundedCorr_eq`, `sciBound_boundedCorr_def_eq`,
  `sciGainA_boundedCorr_eq`, `sciGainB_boundedCorr_eq`, `sciPrecision_boundedCorr_gamma_eq`,
  `sciGainA_boundedCorr_gamma_eq`, `sciGainB_boundedCorr_gamma_eq`,
  `isProblem1Solution_boundedCorr_iff`, `exists_wu_isProblem1Solution`,
  `admissibleBoundedCorr_mono`, `minimalVolume_boundedCorr_mono`, `iInter_ciBound_eq_inter`,
  `minimalVolume_boundedCorr_subset_inter_ci`.
* Figs. 1–4 (`cros_optimality_2023.tex`): `figPA`, `figQA`, `figPB`, `figQB`, `figPAB0`,
  `fig_conservative_bound`, `fig_sciPrecisionDeriv_zero_posDef`, `fig_case2_witness`,
  `fig_case3_witness`, `exists_fig_splitEstimators`, `exists_fig_problem1_solution_trace`,
  `exists_fig_problem1_solution_det`.

## Formalization Notes

* Proof of Theorem 8, Case 1 (`cros_optimality_2023.tex`,
  `arXiv:2307.14741`): the displayed Woodbury formula for `M_F^*(P_AB)` writes a `-` sign before
  `(I - B(1) P_AB^T) R_B⁻¹ (I - P_AB B(1))` instead of `+`. The true identity is proved in
  `barShalomInfo_eq_woodbury_B`, and `case1_woodbury_printed_ne_witness` provides `Fin 2`
  positive-definite witnesses both at `P_A = P_B = Q_A = Q_B = 1, P_AB = 0` and at Case 1's
  constructed `P_AB^* = mat2 2 0 0 0` for `P_A = 9 • 1, Q_A = P_B = Q_B = 1`.
-/

@[expose] public section

namespace Papers.arxiv_2307_14741

open MeasureTheory Matrix Topology
open scoped MatrixOrder

noncomputable section

section Problem12AndTraceConvexity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Scalarized 1D optimization problem: `ω ∈ [0, 1]` minimizes `J (sciBound P_A Q_A P_B Q_B ω)`
over `[0, 1]`. -/
def IsProblem12Solution (P_A Q_A P_B Q_B : Matrix ι ι ℝ) (J : Matrix ι ι ℝ → ℝ)
    (ω : ℝ) : Prop :=
  ω ∈ Set.Icc 0 1 ∧ IsMinOn (fun w ↦ J (sciBound P_A Q_A P_B Q_B w)) (Set.Icc 0 1) ω

theorem isProblem12Solution_def (P_A Q_A P_B Q_B : Matrix ι ι ℝ) (J : Matrix ι ι ℝ → ℝ)
    (ω : ℝ) :
    IsProblem12Solution P_A Q_A P_B Q_B J ω ↔
      ω ∈ Set.Icc 0 1 ∧
        IsMinOn (fun w ↦ J (sciBound P_A Q_A P_B Q_B w)) (Set.Icc 0 1) ω := Iff.rfl

@[simp, grind =]
theorem isProblem12Solution_iff (P_A Q_A P_B Q_B : Matrix ι ι ℝ) (J : Matrix ι ι ℝ → ℝ)
    (ω : ℝ) :
    IsProblem12Solution P_A Q_A P_B Q_B J ω ↔
      ω ∈ Set.Icc 0 1 ∧
        IsMinOn (fun w ↦ J (sciBound P_A Q_A P_B Q_B w)) (Set.Icc 0 1) ω := Iff.rfl

/-- Equivalence between 1D scalarized optimality (`IsProblem12Solution`) and full split-covariance
optimality (`IsProblem1Solution`) for SCI gains and bounds. -/
theorem isProblem12Solution_iff_isProblem1Solution
    {P_A Q_A P_B Q_B : Matrix ι ι ℝ} {J : Matrix ι ι ℝ → ℝ} {ω : ℝ}
    (hPA : P_A.PosDef) (hQA : Q_A.PosDef) (hPB : P_B.PosDef) (hQB : Q_B.PosDef)
    (hJ : LoewnerIncreasing J) :
    IsProblem12Solution P_A Q_A P_B Q_B J ω ↔
      ω ∈ Set.Icc 0 1 ∧
        IsProblem1Solution P_A Q_A P_B Q_B J
          (sciGainA P_A Q_A P_B Q_B ω) (sciGainB P_A Q_A P_B Q_B ω)
          (sciBound P_A Q_A P_B Q_B ω) := by
  constructor
  · rintro ⟨hω, hMin⟩
    exact ⟨hω, sci_isProblem1Solution_of_isMinOn hPA hQA hPB hQB hJ hω hMin⟩
  · rintro ⟨hω, hSol⟩
    have hCons := isConservativeFusion_sci hPA hQA.posSemidef hPB hQB.posSemidef hω
    obtain ⟨ωstar, hωstar, hMin, hEq⟩ :=
      (isProblem1Solution_iff_sci hPA hQA hPB hQB hJ hCons).mp hSol
    refine ⟨hω, fun w hw ↦ ?_⟩
    change J (sciBound P_A Q_A P_B Q_B ω) ≤ J (sciBound P_A Q_A P_B Q_B w)
    rw [hEq]
    exact hMin hw

/-- Equality of optimal infima between the matrix fusion optimization problem and the 1D
scalarized SCI optimization problem over `[0, 1]`, requiring no continuity hypothesis on `J`. -/
theorem sInf_problem1_eq_sInf_problem12
    {P_A Q_A P_B Q_B : Matrix ι ι ℝ} {J : Matrix ι ι ℝ → ℝ}
    (hPA : P_A.PosDef) (hQA : Q_A.PosDef) (hPB : P_B.PosDef) (hQB : Q_B.PosDef)
    (hJ : LoewnerIncreasing J) :
    sInf (J '' {B_F | ∃ K_A K_B, IsConservativeFusion P_A Q_A P_B Q_B K_A K_B B_F}) =
      sInf ((fun ω ↦ J (sciBound P_A Q_A P_B Q_B ω)) '' Set.Icc 0 1) := by
  let S₁ : Set ℝ := J '' {B_F | ∃ K_A K_B, IsConservativeFusion P_A Q_A P_B Q_B K_A K_B B_F}
  let S₂ : Set ℝ := (fun ω ↦ J (sciBound P_A Q_A P_B Q_B ω)) '' Set.Icc 0 1
  have hsub : S₂ ⊆ S₁ := by
    rintro _ ⟨ω, hω, rfl⟩
    exact ⟨sciBound P_A Q_A P_B Q_B ω,
      ⟨sciGainA P_A Q_A P_B Q_B ω, sciGainB P_A Q_A P_B Q_B ω,
        isConservativeFusion_sci hPA hQA.posSemidef hPB hQB.posSemidef hω⟩, rfl⟩
  have hS₂_ne : S₂.Nonempty := ⟨_, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have h0 : (0 : Matrix ι ι ℝ) ∈ admissibleSplit P_A P_B :=
    zero_mem_admissibleSplit hPA.posSemidef hPB.posSemidef
  let L : Matrix ι ι ℝ := barShalomMSE (P_A + Q_A) (P_B + Q_B) 0
  have hL : L.PosDef := barShalomMSE_posDef_of_split hQA hQB h0
  have hS₁_bdd : BddBelow S₁ := by
    refine ⟨J L, ?_⟩
    rintro _ ⟨B_F, ⟨K_A, K_B, hCons⟩, rfl⟩
    have hL_le : L ≤ B_F :=
      (barShalomMSE_le_fusedMSE_of_posDef_split hQA hQB h0 hCons.1).trans (hCons.2.2 0 h0)
    exact hJ.le_of_le hL hCons.2.1 hL_le
  refine le_antisymm (csInf_le_csInf hS₁_bdd hS₂_ne hsub) ?_
  refine le_csInf (hS₂_ne.mono hsub) ?_
  rintro _ ⟨B_F, ⟨K_A, K_B, hCons⟩, rfl⟩
  obtain ⟨ω₁, hω₁, hle⟩ := exists_sciBound_le_of_isConservativeFusion hPA hQA hPB hQB hCons
  have hSCI_pos : (sciBound P_A Q_A P_B Q_B ω₁).PosDef :=
    sciBound_posDef hPA hQA.posSemidef hPB hQB.posSemidef hω₁
  exact (csInf_le (hS₁_bdd.mono hsub) ⟨ω₁, hω₁, rfl⟩).trans (hJ.le_of_le hSCI_pos hCons.2.1 hle)

/-- First derivative of `ω ↦ (sciBound P_A Q_A P_B Q_B ω).trace`. -/
theorem hasDerivAt_trace_sciBound
    {P_A Q_A P_B Q_B : Matrix ι ι ℝ} {ω : ℝ}
    (hA : (P_A + ω • Q_A).det ≠ 0) (hB : (P_B + (1 - ω) • Q_B).det ≠ 0)
    (hH : (sciPrecision P_A Q_A P_B Q_B ω).det ≠ 0) :
    HasDerivAt (fun w ↦ (sciBound P_A Q_A P_B Q_B w).trace)
      (sciBoundDeriv P_A Q_A P_B Q_B ω).trace ω :=
  hasDerivAt_matrix_trace (hasDerivAt_sciBound hA hB hH)

/-- Second derivative `HasDerivAt` for `ω ↦ (sciBoundDeriv P_A Q_A P_B Q_B ω).trace`. -/
theorem hasDerivAt_trace_sciBoundDeriv
    {P_A Q_A P_B Q_B : Matrix ι ι ℝ} {ω : ℝ}
    (hA : (P_A + ω • Q_A).det ≠ 0) (hB : (P_B + (1 - ω) • Q_B).det ≠ 0)
    (hH : (sciPrecision P_A Q_A P_B Q_B ω).det ≠ 0) :
    HasDerivAt (fun w ↦ (sciBoundDeriv P_A Q_A P_B Q_B w).trace)
      (sciBoundSecondDeriv P_A Q_A P_B Q_B ω).trace ω :=
  hasDerivAt_matrix_trace (hasDerivAt_sciBoundDeriv hA hB hH)

omit [DecidableEq ι] in
private lemma posDef_trace_pos [Nonempty ι] {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    0 < M.trace := by
  classical
  refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
  let e : ι → ℝ := Pi.single i 1
  have he : e ≠ 0 := fun h ↦ by
    have hi := congrFun h i
    simp [e] at hi
  have hpos : 0 < e ⬝ᵥ M *ᵥ e := by
    simpa only [star_trivial] using hM.dotProduct_mulVec_pos he
  have hdot : e ⬝ᵥ M *ᵥ e = M i i := by
    simp [e]
  rwa [hdot] at hpos

/-- Strict positivity of the second derivative of `ω ↦ (sciBound P_A Q_A P_B Q_B ω).trace` on
`[0, 1]` when the index type is nonempty and `P_A, Q_A, P_B, Q_B` are positive definite. -/
theorem trace_sciBoundSecondDeriv_pos [Nonempty ι]
    {P_A Q_A P_B Q_B : Matrix ι ι ℝ}
    (hPA : P_A.PosDef) (hQA : Q_A.PosDef) (hPB : P_B.PosDef) (hQB : Q_B.PosDef)
    {ω : ℝ} (hω : ω ∈ Set.Icc 0 1) :
    0 < (sciBoundSecondDeriv P_A Q_A P_B Q_B ω).trace :=
  posDef_trace_pos (sciBoundSecondDeriv_posDef hPA hQA hPB hQB hω)

private lemma hasDerivAt_trace_sciBound_of_posDef
    {P_A Q_A P_B Q_B : Matrix ι ι ℝ}
    (hPA : P_A.PosDef) (hQA : Q_A.PosDef) (hPB : P_B.PosDef) (hQB : Q_B.PosDef)
    {ω : ℝ} (hω : ω ∈ Set.Icc 0 1) :
    HasDerivAt (fun w ↦ (sciBound P_A Q_A P_B Q_B w).trace)
      (sciBoundDeriv P_A Q_A P_B Q_B ω).trace ω :=
  hasDerivAt_trace_sciBound
    (hPA.add_posSemidef (hQA.posSemidef.smul hω.1)).det_pos.ne'
    (hPB.add_posSemidef (hQB.posSemidef.smul (sub_nonneg.mpr hω.2))).det_pos.ne'
    (sciPrecision_posDef hPA hQA.posSemidef hPB hQB.posSemidef hω).det_pos.ne'

private lemma hasDerivAt_trace_sciBoundDeriv_of_posDef
    {P_A Q_A P_B Q_B : Matrix ι ι ℝ}
    (hPA : P_A.PosDef) (hQA : Q_A.PosDef) (hPB : P_B.PosDef) (hQB : Q_B.PosDef)
    {ω : ℝ} (hω : ω ∈ Set.Icc 0 1) :
    HasDerivAt (fun w ↦ (sciBoundDeriv P_A Q_A P_B Q_B w).trace)
      (sciBoundSecondDeriv P_A Q_A P_B Q_B ω).trace ω :=
  hasDerivAt_trace_sciBoundDeriv
    (hPA.add_posSemidef (hQA.posSemidef.smul hω.1)).det_pos.ne'
    (hPB.add_posSemidef (hQB.posSemidef.smul (sub_nonneg.mpr hω.2))).det_pos.ne'
    (sciPrecision_posDef hPA hQA.posSemidef hPB hQB.posSemidef hω).det_pos.ne'

/-- Convexity of `ω ↦ (sciBound P_A Q_A P_B Q_B ω).trace` on `[0, 1]` for positive-definite split
covariances. -/
theorem convexOn_trace_sciBound
    {P_A Q_A P_B Q_B : Matrix ι ι ℝ}
    (hPA : P_A.PosDef) (hQA : Q_A.PosDef) (hPB : P_B.PosDef) (hQB : Q_B.PosDef) :
    ConvexOn ℝ (Set.Icc 0 1) (fun ω ↦ (sciBound P_A Q_A P_B Q_B ω).trace) := by
  refine convexOn_Icc_of_hasDerivAt2_nonneg
    (fun w hw ↦ (hasDerivAt_trace_sciBound_of_posDef hPA hQA hPB hQB hw).continuousAt
      |>.continuousWithinAt)
    (fun w hw ↦ hasDerivAt_trace_sciBound_of_posDef hPA hQA hPB hQB ⟨hw.1.le, hw.2.le⟩)
    (fun w hw ↦ hasDerivAt_trace_sciBoundDeriv_of_posDef hPA hQA hPB hQB ⟨hw.1.le, hw.2.le⟩)
    fun w hw ↦ ?_
  exact (sciBoundSecondDeriv_posDef hPA hQA hPB hQB ⟨hw.1.le, hw.2.le⟩).posSemidef.trace_nonneg

/-- Strict convexity of `ω ↦ (sciBound P_A Q_A P_B Q_B ω).trace` on `[0, 1]` when the index type
is nonempty and `P_A, Q_A, P_B, Q_B` are positive definite. -/
theorem strictConvexOn_trace_sciBound [Nonempty ι]
    {P_A Q_A P_B Q_B : Matrix ι ι ℝ}
    (hPA : P_A.PosDef) (hQA : Q_A.PosDef) (hPB : P_B.PosDef) (hQB : Q_B.PosDef) :
    StrictConvexOn ℝ (Set.Icc 0 1) (fun ω ↦ (sciBound P_A Q_A P_B Q_B ω).trace) := by
  let f : ℝ → ℝ := fun ω ↦ (sciBound P_A Q_A P_B Q_B ω).trace
  let f' : ℝ → ℝ := fun ω ↦ (sciBoundDeriv P_A Q_A P_B Q_B ω).trace
  have hcont : ContinuousOn f (Set.Icc 0 1) := fun w hw ↦
    (hasDerivAt_trace_sciBound_of_posDef hPA hQA hPB hQB hw).continuousAt.continuousWithinAt
  refine strictConvexOn_of_deriv2_pos (convex_Icc 0 1) hcont fun w hw ↦ ?_
  rw [interior_Icc] at hw
  have heq : Set.EqOn (deriv f) f' (Set.Ioo 0 1) :=
    deriv_eqOn isOpen_Ioo fun y hy ↦
      (hasDerivAt_trace_sciBound_of_posDef hPA hQA hPB hQB ⟨hy.1.le, hy.2.le⟩).hasDerivWithinAt
  have hev : deriv f =ᶠ[𝓝 w] f' := heq.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hw)
  change 0 < deriv (deriv f) w
  rw [hev.deriv_eq,
    (hasDerivAt_trace_sciBoundDeriv_of_posDef hPA hQA hPB hQB ⟨hw.1.le, hw.2.le⟩).deriv]
  exact trace_sciBoundSecondDeriv_pos hPA hQA hPB hQB ⟨hw.1.le, hw.2.le⟩

end Problem12AndTraceConvexity

section UnitCovariances

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma inv_smul_one_eq {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix ι ι ℝ))⁻¹ = c⁻¹ • (1 : Matrix ι ι ℝ) := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul]

private lemma sciPrecision_one_eq {ω : ℝ} (hω : ω ∈ Set.Icc 0 1) :
    sciPrecision (1 : Matrix ι ι ℝ) 1 1 1 ω =
      (ω / (1 + ω) + (1 - ω) / (2 - ω)) • (1 : Matrix ι ι ℝ) := by
  have h1 : 1 + ω ≠ 0 := by linarith [hω.1]
  have h2 : 2 - ω ≠ 0 := by linarith [hω.2]
  have hA : sciA (1 : Matrix ι ι ℝ) 1 ω = (1 + ω)⁻¹ • (1 : Matrix ι ι ℝ) := by
    rw [sciA_def, show (1 : Matrix ι ι ℝ) + ω • 1 = (1 + ω) • 1 by
      rw [add_smul, one_smul], inv_smul_one_eq h1]
  have hB : sciB (1 : Matrix ι ι ℝ) 1 (1 - ω) = (2 - ω)⁻¹ • (1 : Matrix ι ι ℝ) := by
    rw [sciB_def, show (1 : Matrix ι ι ℝ) + (1 - ω) • 1 = (2 - ω) • 1 by
      nth_rw 1 [← one_smul ℝ (1 : Matrix ι ι ℝ)]
      rw [← add_smul, show (1 : ℝ) + (1 - ω) = 2 - ω by ring], inv_smul_one_eq h2]
  rw [sciPrecision_def, hA, hB, smul_smul, smul_smul, ← add_smul, div_eq_mul_inv, div_eq_mul_inv]

private lemma unitWeight_pos {ω : ℝ} (hω : ω ∈ Set.Icc 0 1) :
    0 < ω / (1 + ω) + (1 - ω) / (2 - ω) := by
  have h1 : 0 < 1 + ω := by linarith [hω.1]
  have h2 : 0 < 2 - ω := by linarith [hω.2]
  have hnum : 0 < ω * (2 - ω) + (1 + ω) * (1 - ω) := by nlinarith [hω.1, hω.2]
  rw [div_add_div _ _ h1.ne' h2.ne']
  exact div_pos hnum (mul_pos h1 h2)

/-- At `P_A = P_B = Q_A = Q_B = 1` and `ω = 1 / 2`, the SCI bound equals `(3 / 2) • 1`. -/
theorem sciBound_one_half_eq :
    sciBound (1 : Matrix ι ι ℝ) 1 1 1 (1 / 2) = (3 / 2 : ℝ) • (1 : Matrix ι ι ℝ) := by
  rw [sciBound_def, sciPrecision_one_eq ⟨by norm_num, by norm_num⟩]
  have hc : ((1 / 2 : ℝ) / (1 + 1 / 2) + (1 - 1 / 2) / (2 - 1 / 2)) = 2 / 3 := by norm_num
  rw [hc, inv_smul_one_eq (by norm_num)]
  norm_num

/-- At `P_A = P_B = Q_A = Q_B = 1`, `sciBound 1 1 1 1 (1 / 2)` is the Loewner minimum of
`sciBound 1 1 1 1 ω` over `ω ∈ [0, 1]`. -/
theorem sciBound_one_half_le {ω : ℝ} (hω : ω ∈ Set.Icc 0 1) :
    sciBound (1 : Matrix ι ι ℝ) 1 1 1 (1 / 2) ≤ sciBound 1 1 1 1 ω := by
  have h1 : 0 < 1 + ω := by linarith [hω.1]
  have h2 : 0 < 2 - ω := by linarith [hω.2]
  have hc_pos : 0 < ω / (1 + ω) + (1 - ω) / (2 - ω) := unitWeight_pos hω
  have hdiff : (2 / 3 : ℝ) - (ω / (1 + ω) + (1 - ω) / (2 - ω)) =
      (2 * ω - 1) ^ 2 / (3 * (1 + ω) * (2 - ω)) := by
    field_simp [h1.ne', h2.ne']
    ring
  have hc_le : ω / (1 + ω) + (1 - ω) / (2 - ω) ≤ 2 / 3 := by
    rw [← sub_nonneg, hdiff]
    positivity
  have hinv_le : (3 / 2 : ℝ) ≤ (ω / (1 + ω) + (1 - ω) / (2 - ω))⁻¹ := by
    calc (3 / 2 : ℝ) = (2 / 3 : ℝ)⁻¹ := by norm_num
      _ ≤ (ω / (1 + ω) + (1 - ω) / (2 - ω))⁻¹ :=
          inv_anti₀ hc_pos hc_le
  rw [sciBound_one_half_eq, sciBound_def, sciPrecision_one_eq hω, inv_smul_one_eq hc_pos.ne']
  rw [Matrix.le_iff, ← sub_smul]
  exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hinv_le)

/-- Strict inequality in `sciBound_one_half_le` whenever the index type is nonempty and
`ω ≠ 1 / 2`. -/
theorem sciBound_one_half_ne [Nonempty ι] {ω : ℝ} (hω : ω ∈ Set.Icc 0 1) (hne : ω ≠ 1 / 2) :
    sciBound (1 : Matrix ι ι ℝ) 1 1 1 (1 / 2) ≠ sciBound 1 1 1 1 ω := by
  have h1 : 0 < 1 + ω := by linarith [hω.1]
  have h2 : 0 < 2 - ω := by linarith [hω.2]
  have hc_pos : 0 < ω / (1 + ω) + (1 - ω) / (2 - ω) := unitWeight_pos hω
  have hdiff : (2 / 3 : ℝ) - (ω / (1 + ω) + (1 - ω) / (2 - ω)) =
      (2 * ω - 1) ^ 2 / (3 * (1 + ω) * (2 - ω)) := by
    field_simp [h1.ne', h2.ne']
    ring
  have hsq : 0 < (2 * ω - 1) ^ 2 := sq_pos_of_ne_zero (by intro h; apply hne; linarith)
  have hc_lt : ω / (1 + ω) + (1 - ω) / (2 - ω) < 2 / 3 := by
    rw [← sub_pos, hdiff]
    exact div_pos hsq (by positivity)
  have hinv_lt : (3 / 2 : ℝ) < (ω / (1 + ω) + (1 - ω) / (2 - ω))⁻¹ := by
    calc (3 / 2 : ℝ) = (2 / 3 : ℝ)⁻¹ := by norm_num
      _ < (ω / (1 + ω) + (1 - ω) / (2 - ω))⁻¹ :=
          inv_strictAnti₀ hc_pos hc_lt
  rw [sciBound_one_half_eq, sciBound_def, sciPrecision_one_eq hω, inv_smul_one_eq hc_pos.ne']
  intro hEq
  let i₀ := Classical.arbitrary ι
  have hi := congrFun (congrFun hEq i₀) i₀
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hi
  linarith

/-- Strict Loewner inequality at `P_A = P_B = Q_A = Q_B = 1` when `ι` is nonempty and
`ω ≠ 1 / 2`. -/
theorem sciBound_one_half_lt [Nonempty ι] {ω : ℝ} (hω : ω ∈ Set.Icc 0 1) (hne : ω ≠ 1 / 2) :
    sciBound (1 : Matrix ι ι ℝ) 1 1 1 (1 / 2) < sciBound 1 1 1 1 ω :=
  lt_of_le_of_ne (sciBound_one_half_le hω) (sciBound_one_half_ne hω hne)

/-- For `P_A = P_B = Q_A = Q_B = 1` on a nonempty index type, `sciBound 1 1 1 1 ω` tightly
circumscribes `minimalVolume 1 1 1 1` if and only if `ω = 1 / 2`. -/
theorem tightlyCircumscribes_one_iff_eq_half [Nonempty ι] {ω : ℝ} (hω : ω ∈ Set.Icc 0 1) :
    TightlyCircumscribes (1 : Matrix ι ι ℝ) 1 1 1 (sciBound 1 1 1 1 ω) ↔ ω = 1 / 2 := by
  have h1 : (1 : Matrix ι ι ℝ).PosDef := Matrix.PosDef.one
  constructor
  · intro hTight
    have hhalf : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
    have hB2 := sciBound_posDef h1 h1.posSemidef h1 h1.posSemidef hhalf
    have hV2 := minimalVolume_subset_ellipsoid h1.posSemidef h1.posSemidef h1 h1
      (isConservativeFusion_sci h1 h1.posSemidef h1 h1.posSemidef hhalf)
    have hE := (ellipsoid_subset_ellipsoid_iff hB2 hTight.1).mpr (sciBound_one_half_le hω)
    have hEq := hTight.2.2 _ hB2 hV2 hE
    by_contra hne
    exact sciBound_one_half_ne hω hne hEq.symm
  · rintro rfl
    have hhalf : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
    have hB := sciBound_posDef h1 h1.posSemidef h1 h1.posSemidef hhalf
    have hV := minimalVolume_subset_ellipsoid h1.posSemidef h1.posSemidef h1 h1
      (isConservativeFusion_sci h1 h1.posSemidef h1 h1.posSemidef hhalf)
    refine ⟨hB, hV, fun Q hQ hVQ hQE ↦ ?_⟩
    obtain ⟨P, hTightP, _, hPQ⟩ :=
      exists_tightlyCircumscribes_le h1.posSemidef h1.posSemidef h1 h1 hQ hVQ
    obtain ⟨ω₂, hω₂, rfl⟩ := exists_eq_sciBound_of_tightlyCircumscribes h1 h1 h1 h1 hTightP
    have hle1 : sciBound (1 : Matrix ι ι ℝ) 1 1 1 (1 / 2) ≤ Q :=
      (sciBound_one_half_le hω₂).trans hPQ
    have hle2 : Q ≤ sciBound (1 : Matrix ι ι ℝ) 1 1 1 (1 / 2) :=
      (ellipsoid_subset_ellipsoid_iff hQ hB).mp hQE
    exact le_antisymm hle1 hle2

/-- For `P_A = P_B = Q_A = Q_B = 1` on a nonempty index type, `B` tightly circumscribes
`minimalVolume 1 1 1 1` if and only if `B = (3 / 2) • 1`. -/
theorem tightlyCircumscribes_one_iff [Nonempty ι] {B : Matrix ι ι ℝ} :
    TightlyCircumscribes (1 : Matrix ι ι ℝ) 1 1 1 B ↔ B = (3 / 2 : ℝ) • 1 := by
  have h1 : (1 : Matrix ι ι ℝ).PosDef := Matrix.PosDef.one
  constructor
  · intro hTight
    obtain ⟨ω₁, hω₁, rfl⟩ := exists_eq_sciBound_of_tightlyCircumscribes h1 h1 h1 h1 hTight
    have hEq := (tightlyCircumscribes_one_iff_eq_half hω₁).mp hTight
    rw [hEq, sciBound_one_half_eq]
  · rintro rfl
    rw [← sciBound_one_half_eq]
    exact (tightlyCircumscribes_one_iff_eq_half ⟨by norm_num, by norm_num⟩).mpr rfl

/-- Every conservative bound for `P_A = P_B = Q_A = Q_B = 1` dominates `(3 / 2) • 1` in the
Loewner order. -/
theorem sciBound_one_half_le_of_isConservativeFusion
    {K_A K_B B_F : Matrix ι ι ℝ}
    (hCons : IsConservativeFusion (1 : Matrix ι ι ℝ) 1 1 1 K_A K_B B_F) :
    (3 / 2 : ℝ) • 1 ≤ B_F := by
  have h1 : (1 : Matrix ι ι ℝ).PosDef := Matrix.PosDef.one
  obtain ⟨ω₁, hω₁, hle⟩ := exists_sciBound_le_of_isConservativeFusion h1 h1 h1 h1 hCons
  rw [← sciBound_one_half_eq]
  exact (sciBound_one_half_le hω₁).trans hle

theorem sciGainA_one_half_eq :
    sciGainA (1 : Matrix ι ι ℝ) 1 1 1 (1 / 2) = (1 / 2 : ℝ) • (1 : Matrix ι ι ℝ) := by
  have hA : sciA (1 : Matrix ι ι ℝ) 1 (1 / 2) = (2 / 3 : ℝ) • (1 : Matrix ι ι ℝ) := by
    rw [sciA_def, show (1 : Matrix ι ι ℝ) + (1 / 2 : ℝ) • 1 = (3 / 2 : ℝ) • 1 by
      nth_rw 1 [← one_smul ℝ (1 : Matrix ι ι ℝ)]
      rw [← add_smul]
      norm_num, inv_smul_one_eq (by norm_num)]
    norm_num
  rw [sciGainA_def, sciBound_one_half_eq, hA, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    smul_smul, smul_smul]
  norm_num

theorem sciGainB_one_half_eq :
    sciGainB (1 : Matrix ι ι ℝ) 1 1 1 (1 / 2) = (1 / 2 : ℝ) • (1 : Matrix ι ι ℝ) := by
  have hB : sciB (1 : Matrix ι ι ℝ) 1 (1 - 1 / 2) = (2 / 3 : ℝ) • (1 : Matrix ι ι ℝ) := by
    rw [sciB_def, show (1 : Matrix ι ι ℝ) + (1 - (1 / 2 : ℝ)) • 1 = (3 / 2 : ℝ) • 1 by
      nth_rw 1 [← one_smul ℝ (1 : Matrix ι ι ℝ)]
      rw [← add_smul]
      norm_num, inv_smul_one_eq (by norm_num)]
    norm_num
  rw [sciGainB_def, sciBound_one_half_eq, hB, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    smul_smul, smul_smul]
  norm_num

theorem isConservativeFusion_one_half :
    IsConservativeFusion (1 : Matrix ι ι ℝ) 1 1 1 ((1 / 2 : ℝ) • 1) ((1 / 2 : ℝ) • 1)
      ((3 / 2 : ℝ) • 1) := by
  have h1 : (1 : Matrix ι ι ℝ).PosDef := Matrix.PosDef.one
  have h := isConservativeFusion_sci h1 h1.posSemidef h1 h1.posSemidef
    (ω := 1 / 2) ⟨by norm_num, by norm_num⟩
  rwa [sciGainA_one_half_eq, sciGainB_one_half_eq, sciBound_one_half_eq] at h

/-- Universal `IsProblem1Solution` optimality for `P_A = P_B = Q_A = Q_B = 1`: across every
Loewner-increasing cost `J`, a conservative fusion `(K_A, K_B, B_F)` is optimal if and only if
`B_F = (3 / 2) • 1`. -/
theorem isProblem1Solution_one_iff_eq
    {J : Matrix ι ι ℝ → ℝ} {K_A K_B B_F : Matrix ι ι ℝ}
    (hJ : LoewnerIncreasing J)
    (hCons : IsConservativeFusion (1 : Matrix ι ι ℝ) 1 1 1 K_A K_B B_F) :
    IsProblem1Solution (1 : Matrix ι ι ℝ) 1 1 1 J K_A K_B B_F ↔ B_F = (3 / 2 : ℝ) • 1 := by
  have h32 : ((3 / 2 : ℝ) • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul (by norm_num)
  constructor
  · intro hSol
    have hle := sciBound_one_half_le_of_isConservativeFusion hCons
    have hJle := hSol.le_of_isConservativeFusion isConservativeFusion_one_half
    by_contra hne
    exact absurd (hJ.lt_of_le_of_ne h32 hCons.2.1 hle (Ne.symm hne)) (not_lt_of_ge hJle)
  · rintro rfl
    refine ⟨hCons, fun K_A' K_B' B_F' hCons' ↦ ?_⟩
    exact hJ.le_of_le h32 hCons'.2.1 (sciBound_one_half_le_of_isConservativeFusion hCons')

theorem isProblem1Solution_one_half {J : Matrix ι ι ℝ → ℝ} (hJ : LoewnerIncreasing J) :
    IsProblem1Solution (1 : Matrix ι ι ℝ) 1 1 1 J ((1 / 2 : ℝ) • 1) ((1 / 2 : ℝ) • 1)
      ((3 / 2 : ℝ) • 1) :=
  (isProblem1Solution_one_iff_eq hJ isConservativeFusion_one_half).mpr rfl

end UnitCovariances

section CIAndIFLimits

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma inv_smul_matrix {c : ℝ} (hc : c ≠ 0) {B : Matrix ι ι ℝ} (hB : IsUnit B) :
    (c • B)⁻¹ = c⁻¹ • B⁻¹ := by
  let _ : Invertible B := hB.invertible
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
    Matrix.mul_inv_of_invertible]

/-- When `Q_A = Q_B = 0`, `sciPrecision` reduces to `ciPrecision`. -/
theorem sciPrecision_zero_right (C_A C_B : Matrix ι ι ℝ) (ω : ℝ) :
    sciPrecision C_A 0 C_B 0 ω = ciPrecision C_A C_B ω := by
  rw [sciPrecision_def, sciA_def, sciB_def, ciPrecision_def, smul_zero, add_zero, smul_zero,
    add_zero]

/-- When `Q_A = Q_B = 0`, `sciBound` reduces to `ciBound`. -/
theorem sciBound_zero_right (C_A C_B : Matrix ι ι ℝ) (ω : ℝ) :
    sciBound C_A 0 C_B 0 ω = ciBound C_A C_B ω := by
  rw [sciBound_def, ciBound_def, sciPrecision_zero_right]

/-- When `Q_A = Q_B = 0`, `sciGainA` reduces to `ciGainA`. -/
theorem sciGainA_zero_right (C_A C_B : Matrix ι ι ℝ) (ω : ℝ) :
    sciGainA C_A 0 C_B 0 ω = ciGainA C_A C_B ω := by
  rw [sciGainA_def, sciA_def, ciGainA_def, sciBound_zero_right, smul_zero, add_zero]

/-- When `Q_A = Q_B = 0`, `sciGainB` reduces to `ciGainB`. -/
theorem sciGainB_zero_right (C_A C_B : Matrix ι ι ℝ) (ω : ℝ) :
    sciGainB C_A 0 C_B 0 ω = ciGainB C_A C_B ω := by
  rw [sciGainB_def, sciB_def, ciGainB_def, sciBound_zero_right, smul_zero, add_zero]

omit [Fintype ι] [DecidableEq ι] in
/-- When `Q_A = Q_B = 0`, `admissibleSplit` coincides with `admissibleGeneral`. -/
theorem admissibleSplit_eq_admissibleGeneral (C_A C_B : Matrix ι ι ℝ) :
    admissibleSplit C_A C_B = admissibleGeneral C_A C_B := rfl

omit [Fintype ι] [DecidableEq ι] in
/-- When `P_A = P_B = 0`, the split admissible set is the singleton `{0}`. -/
theorem admissibleSplit_zero_zero [Finite ι] :
    admissibleSplit (0 : Matrix ι ι ℝ) 0 = {0} := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  ext P_AB
  constructor
  · intro hP
    rw [mem_admissibleSplit_iff] at hP
    ext i j
    have hns := Matrix.PosSemidef.normSq_le hP (Sum.inl i) (Sum.inr j)
    have hsq : ‖P_AB i j‖ ^ 2 ≤ 0 := by
      simpa [RCLike.normSq_eq_def'] using hns
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
  · rintro rfl
    exact zero_mem_admissibleSplit Matrix.PosSemidef.zero Matrix.PosSemidef.zero

/-- In the Information Filter limit `P_A = P_B = 0`, `sciPrecision` equals `C_A⁻¹ + C_B⁻¹` for all
`ω ∈ (0, 1)`. -/
theorem sciPrecision_zero_left {C_A C_B : Matrix ι ι ℝ}
    (hCA : C_A.PosDef) (hCB : C_B.PosDef) {ω : ℝ} (hω : ω ∈ Set.Ioo 0 1) :
    sciPrecision 0 C_A 0 C_B ω = C_A⁻¹ + C_B⁻¹ := by
  have h1 : 1 - ω ≠ 0 := sub_ne_zero.mpr hω.2.ne'
  rw [sciPrecision_def, sciA_def, sciB_def, zero_add, zero_add,
    inv_smul_matrix hω.1.ne' hCA.isUnit, inv_smul_matrix h1 hCB.isUnit,
    smul_smul, smul_smul, mul_inv_cancel₀ hω.1.ne', mul_inv_cancel₀ h1, one_smul, one_smul]

/-- In the Information Filter limit `P_A = P_B = 0`, `sciBound` equals `barShalomMSE C_A C_B 0` for
all `ω ∈ (0, 1)`. -/
theorem sciBound_zero_left {C_A C_B : Matrix ι ι ℝ}
    (hCA : C_A.PosDef) (hCB : C_B.PosDef) {ω : ℝ} (hω : ω ∈ Set.Ioo 0 1) :
    sciBound 0 C_A 0 C_B ω = barShalomMSE C_A C_B 0 := by
  rw [sciBound_def, sciPrecision_zero_left hCA hCB hω, barShalomMSE_zero_eq hCA hCB]

private lemma inv_add_inv_mul_inv_left {C_A C_B : Matrix ι ι ℝ}
    (hCA : C_A.PosDef) (hCB : C_B.PosDef) :
    (C_A⁻¹ + C_B⁻¹)⁻¹ * C_A⁻¹ = barShalomGainA C_A C_B 0 := by
  let _ : Invertible C_A := hCA.isUnit.invertible
  rw [← hCA.parallelSum_eq_inv_add_inv hCB, hCA.parallelSum_comm hCB,
    Matrix.parallelSum_def, add_comm C_B C_A, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.mul_inv_of_invertible, Matrix.mul_one, barShalomGainA_def, barShalomR_def,
    Matrix.transpose_zero, sub_zero, sub_zero, sub_zero]

private lemma inv_add_inv_mul_inv_right {C_A C_B : Matrix ι ι ℝ}
    (hCA : C_A.PosDef) (hCB : C_B.PosDef) :
    (C_A⁻¹ + C_B⁻¹)⁻¹ * C_B⁻¹ = barShalomGainB C_A C_B 0 := by
  let _ : Invertible C_B := hCB.isUnit.invertible
  rw [← hCA.parallelSum_eq_inv_add_inv hCB, Matrix.parallelSum_def, Matrix.mul_assoc,
    Matrix.mul_inv_of_invertible, Matrix.mul_one, barShalomGainB_def, barShalomR_def,
    Matrix.transpose_zero, sub_zero, sub_zero, sub_zero]

/-- In the Information Filter limit `P_A = P_B = 0`, `sciGainA` equals `barShalomGainA C_A C_B 0`
for all `ω ∈ (0, 1)`. -/
theorem sciGainA_zero_left {C_A C_B : Matrix ι ι ℝ}
    (hCA : C_A.PosDef) (hCB : C_B.PosDef) {ω : ℝ} (hω : ω ∈ Set.Ioo 0 1) :
    sciGainA 0 C_A 0 C_B ω = barShalomGainA C_A C_B 0 := by
  rw [sciGainA_def, sciBound_zero_left hCA hCB hω, barShalomMSE_zero_eq hCA hCB, sciA_def,
    zero_add, inv_smul_matrix hω.1.ne' hCA.isUnit, Matrix.mul_smul, smul_smul,
    mul_inv_cancel₀ hω.1.ne', one_smul, inv_add_inv_mul_inv_left hCA hCB]

/-- In the Information Filter limit `P_A = P_B = 0`, `sciGainB` equals `barShalomGainB C_A C_B 0`
for all `ω ∈ (0, 1)`. -/
theorem sciGainB_zero_left {C_A C_B : Matrix ι ι ℝ}
    (hCA : C_A.PosDef) (hCB : C_B.PosDef) {ω : ℝ} (hω : ω ∈ Set.Ioo 0 1) :
    sciGainB 0 C_A 0 C_B ω = barShalomGainB C_A C_B 0 := by
  have h1 : 1 - ω ≠ 0 := sub_ne_zero.mpr hω.2.ne'
  rw [sciGainB_def, sciBound_zero_left hCA hCB hω, barShalomMSE_zero_eq hCA hCB, sciB_def,
    zero_add, inv_smul_matrix h1 hCB.isUnit, Matrix.mul_smul, smul_smul,
    mul_inv_cancel₀ h1, one_smul, inv_add_inv_mul_inv_right hCA hCB]

/-- Universal `IsProblem1Solution` optimality of Information Filter fusion in the `P_A = P_B = 0`
limit. -/
theorem isProblem1Solution_if {C_A C_B : Matrix ι ι ℝ} {J : Matrix ι ι ℝ → ℝ}
    (hCA : C_A.PosDef) (hCB : C_B.PosDef) (hJ : LoewnerIncreasing J) :
    IsProblem1Solution 0 C_A 0 C_B J
      (barShalomGainA C_A C_B 0) (barShalomGainB C_A C_B 0) (barShalomMSE C_A C_B 0) := by
  have h0 : (0 : Matrix ι ι ℝ) ∈ admissibleSplit 0 0 :=
    zero_mem_admissibleSplit Matrix.PosSemidef.zero Matrix.PosSemidef.zero
  have hR : (barShalomR C_A C_B 0).PosDef := by
    simpa [barShalomR_def] using hCA.add hCB
  have hMSE_pos : (barShalomMSE C_A C_B 0).PosDef := by
    simpa only [zero_add] using barShalomMSE_posDef_of_split hCA hCB h0
  have hCons : IsConservativeFusion 0 C_A 0 C_B
      (barShalomGainA C_A C_B 0) (barShalomGainB C_A C_B 0) (barShalomMSE C_A C_B 0) := by
    refine ⟨isUnbiasedGains_barShalomGains hR.isUnit, hMSE_pos, fun P_AB hPAB ↦ ?_⟩
    rw [admissibleSplit_zero_zero, Set.mem_singleton_iff] at hPAB
    subst hPAB
    rw [zero_add, zero_add, ← barShalomMSE_def]
  refine ⟨hCons, fun K_A' K_B' B_F' hCons' ↦ ?_⟩
  have hle1 : barShalomMSE C_A C_B 0 ≤ fusedMSE C_A C_B 0 K_A' K_B' := by
    simpa only [zero_add] using barShalomMSE_le_fusedMSE_of_posDef_split hCA hCB h0 hCons'.1
  have hle2 : fusedMSE C_A C_B 0 K_A' K_B' ≤ B_F' := by
    simpa only [zero_add] using hCons'.2.2 0 h0
  exact hJ.le_of_le hMSE_pos hCons'.2.1 (hle1.trans hle2)

/-- In the `P_A = P_B = 0` limit, the minimal volume collapses to the single Information Filter
ellipsoid. -/
theorem minimalVolume_zero_left (C_A C_B : Matrix ι ι ℝ) :
    minimalVolume (0 : Matrix ι ι ℝ) C_A 0 C_B = ellipsoid (barShalomMSE C_A C_B 0) := by
  simp [minimalVolume_def, admissibleSplit_zero_zero]

end CIAndIFLimits

section BoundedCorrelationWu

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Scalar weight `ω / (ρ + ω (1 - ρ))` appearing in the bounded-correlation SCI reduction. -/
def wuWeight (ρ ω : ℝ) : ℝ := ω / (ρ + ω * (1 - ρ))

theorem wuWeight_def (ρ ω : ℝ) : wuWeight ρ ω = ω / (ρ + ω * (1 - ρ)) := rfl

omit [Fintype ι] [DecidableEq ι] in
private lemma smul_add_one_sub_smul (C : Matrix ι ι ℝ) (ρ ω : ℝ) :
    ρ • C + ω • ((1 - ρ) • C) = (ρ + ω * (1 - ρ)) • C := by
  rw [smul_smul, ← add_smul]

/-- Precision matrix reduction of SCI for the bounded-correlation split `(ρ C_A, (1 - ρ) C_A,
ρ C_B, (1 - ρ) C_B)`. -/
theorem sciPrecision_boundedCorr_eq {C_A C_B : Matrix ι ι ℝ} {ρ ω : ℝ}
    (hCA : C_A.PosDef) (hCB : C_B.PosDef)
    (h1 : 0 < ρ + ω * (1 - ρ)) (h2 : 0 < ρ + (1 - ω) * (1 - ρ)) :
    sciPrecision (ρ • C_A) ((1 - ρ) • C_A) (ρ • C_B) ((1 - ρ) • C_B) ω =
      wuWeight ρ ω • C_A⁻¹ + wuWeight ρ (1 - ω) • C_B⁻¹ := by
  have hA : sciA (ρ • C_A) ((1 - ρ) • C_A) ω = (ρ + ω * (1 - ρ))⁻¹ • C_A⁻¹ := by
    rw [sciA_def, smul_add_one_sub_smul, inv_smul_matrix h1.ne' hCA.isUnit]
  have hB : sciB (ρ • C_B) ((1 - ρ) • C_B) (1 - ω) =
      (ρ + (1 - ω) * (1 - ρ))⁻¹ • C_B⁻¹ := by
    rw [sciB_def, smul_add_one_sub_smul, inv_smul_matrix h2.ne' hCB.isUnit]
  rw [sciPrecision_def, hA, hB, smul_smul, smul_smul, wuWeight_def, wuWeight_def, div_eq_mul_inv,
    div_eq_mul_inv]

/-- Covariance bound reduction of SCI for the bounded-correlation split. -/
theorem sciBound_boundedCorr_def_eq {C_A C_B : Matrix ι ι ℝ} {ρ ω : ℝ}
    (hCA : C_A.PosDef) (hCB : C_B.PosDef)
    (h1 : 0 < ρ + ω * (1 - ρ)) (h2 : 0 < ρ + (1 - ω) * (1 - ρ)) :
    sciBound (ρ • C_A) ((1 - ρ) • C_A) (ρ • C_B) ((1 - ρ) • C_B) ω =
      (wuWeight ρ ω • C_A⁻¹ + wuWeight ρ (1 - ω) • C_B⁻¹)⁻¹ := by
  rw [sciBound_def, sciPrecision_boundedCorr_eq hCA hCB h1 h2]

/-- First SCI gain formula for the bounded-correlation split. -/
theorem sciGainA_boundedCorr_eq {C_A C_B : Matrix ι ι ℝ} {ρ ω : ℝ}
    (hCA : C_A.PosDef) (h1 : 0 < ρ + ω * (1 - ρ)) :
    sciGainA (ρ • C_A) ((1 - ρ) • C_A) (ρ • C_B) ((1 - ρ) • C_B) ω =
      wuWeight ρ ω •
        (sciBound (ρ • C_A) ((1 - ρ) • C_A) (ρ • C_B) ((1 - ρ) • C_B) ω * C_A⁻¹) := by
  have hA : sciA (ρ • C_A) ((1 - ρ) • C_A) ω = (ρ + ω * (1 - ρ))⁻¹ • C_A⁻¹ := by
    rw [sciA_def, smul_add_one_sub_smul, inv_smul_matrix h1.ne' hCA.isUnit]
  rw [sciGainA_def, hA, Matrix.mul_smul, smul_smul, wuWeight_def, div_eq_mul_inv]

/-- Second SCI gain formula for the bounded-correlation split. -/
theorem sciGainB_boundedCorr_eq {C_A C_B : Matrix ι ι ℝ} {ρ ω : ℝ}
    (hCB : C_B.PosDef) (h2 : 0 < ρ + (1 - ω) * (1 - ρ)) :
    sciGainB (ρ • C_A) ((1 - ρ) • C_A) (ρ • C_B) ((1 - ρ) • C_B) ω =
      wuWeight ρ (1 - ω) •
        (sciBound (ρ • C_A) ((1 - ρ) • C_A) (ρ • C_B) ((1 - ρ) • C_B) ω * C_B⁻¹) := by
  have hB : sciB (ρ • C_B) ((1 - ρ) • C_B) (1 - ω) =
      (ρ + (1 - ω) * (1 - ρ))⁻¹ • C_B⁻¹ := by
    rw [sciB_def, smul_add_one_sub_smul, inv_smul_matrix h2.ne' hCB.isUnit]
  rw [sciGainB_def, hB, Matrix.mul_smul, smul_smul, wuWeight_def, div_eq_mul_inv]

private lemma wuWeight_inv_one_add {ρ γ : ℝ} (h1γ : 1 + γ ≠ 0) (h1 : 1 + γ * ρ ≠ 0) :
    wuWeight ρ (1 + γ)⁻¹ = (1 + γ * ρ)⁻¹ := by
  have hd : ρ + (1 + γ)⁻¹ * (1 - ρ) = (1 + γ * ρ) / (1 + γ) := by
    field_simp [h1γ]
    ring
  rw [wuWeight_def, hd]
  field_simp [h1γ, h1]

private lemma wuWeight_one_sub_inv_one_add {ρ γ : ℝ} (hγ : 0 < γ) (h2 : ρ + γ ≠ 0) :
    wuWeight ρ (1 - (1 + γ)⁻¹) = (1 + γ⁻¹ * ρ)⁻¹ := by
  have h1γ : 1 + γ ≠ 0 := by linarith
  have hn : 1 - (1 + γ)⁻¹ = γ / (1 + γ) := by
    field_simp [h1γ]
    ring
  have hd : ρ + (1 - (1 + γ)⁻¹) * (1 - ρ) = (ρ + γ) / (1 + γ) := by
    field_simp [h1γ]
    ring
  have hinv : (1 + γ⁻¹ * ρ)⁻¹ = γ / (ρ + γ) := by
    have hmul : (1 + γ⁻¹ * ρ) * (γ / (ρ + γ)) = 1 := by
      field_simp [hγ.ne', h2]
      ring
    exact inv_eq_of_mul_eq_one_right hmul
  rw [wuWeight_def, hd, hn, div_div_div_cancel_right₀ h1γ, hinv]

private lemma gamma_denomA_pos {ρ γ : ℝ} (hρ : ρ ∈ Set.Icc 0 1) (hγ : 0 < γ) :
    0 < ρ + (1 + γ)⁻¹ * (1 - ρ) := by
  have h1γ : 0 < 1 + γ := by linarith
  have hnum : 0 < 1 + γ * ρ := by nlinarith [hρ.1]
  have heq : ρ + (1 + γ)⁻¹ * (1 - ρ) = (1 + γ * ρ) / (1 + γ) := by
    field_simp [h1γ.ne']
    ring
  rw [heq]
  exact div_pos hnum h1γ

private lemma gamma_denomB_pos {ρ γ : ℝ} (hρ : ρ ∈ Set.Icc 0 1) (hγ : 0 < γ) :
    0 < ρ + (1 - (1 + γ)⁻¹) * (1 - ρ) := by
  have h1γ : 0 < 1 + γ := by linarith
  have hnum : 0 < ρ + γ := by linarith [hρ.1]
  have heq : ρ + (1 - (1 + γ)⁻¹) * (1 - ρ) = (ρ + γ) / (1 + γ) := by
    field_simp [h1γ.ne']
    ring
  rw [heq]
  exact div_pos hnum h1γ

/-- Precision matrix under the Wu parameter change `ω = (1 + γ)⁻¹` (`0 < γ`). -/
theorem sciPrecision_boundedCorr_gamma_eq {C_A C_B : Matrix ι ι ℝ} {ρ γ : ℝ}
    (hCA : C_A.PosDef) (hCB : C_B.PosDef) (hρ : ρ ∈ Set.Icc 0 1) (hγ : 0 < γ) :
    sciPrecision (ρ • C_A) ((1 - ρ) • C_A) (ρ • C_B) ((1 - ρ) • C_B) (1 + γ)⁻¹ =
      (1 + γ * ρ)⁻¹ • C_A⁻¹ + (1 + γ⁻¹ * ρ)⁻¹ • C_B⁻¹ := by
  have h1γ : 1 + γ ≠ 0 := by linarith
  have h1 : 1 + γ * ρ ≠ 0 := by nlinarith [hρ.1]
  have h2 : ρ + γ ≠ 0 := by linarith [hρ.1]
  rw [sciPrecision_boundedCorr_eq hCA hCB (gamma_denomA_pos hρ hγ) (gamma_denomB_pos hρ hγ),
    wuWeight_inv_one_add h1γ h1, wuWeight_one_sub_inv_one_add hγ h2]

/-- First gain under the Wu parameter change `ω = (1 + γ)⁻¹` (`0 < γ`). -/
theorem sciGainA_boundedCorr_gamma_eq {C_A C_B : Matrix ι ι ℝ} {ρ γ : ℝ}
    (hCA : C_A.PosDef) (hρ : ρ ∈ Set.Icc 0 1) (hγ : 0 < γ) :
    sciGainA (ρ • C_A) ((1 - ρ) • C_A) (ρ • C_B) ((1 - ρ) • C_B) (1 + γ)⁻¹ =
      (1 + γ * ρ)⁻¹ •
        (sciBound (ρ • C_A) ((1 - ρ) • C_A) (ρ • C_B) ((1 - ρ) • C_B) (1 + γ)⁻¹ * C_A⁻¹) := by
  have h1γ : 1 + γ ≠ 0 := by linarith
  have h1 : 1 + γ * ρ ≠ 0 := by nlinarith [hρ.1]
  rw [sciGainA_boundedCorr_eq hCA (gamma_denomA_pos hρ hγ), wuWeight_inv_one_add h1γ h1]

/-- Second gain under the Wu parameter change `ω = (1 + γ)⁻¹` (`0 < γ`). -/
theorem sciGainB_boundedCorr_gamma_eq {C_A C_B : Matrix ι ι ℝ} {ρ γ : ℝ}
    (hCB : C_B.PosDef) (hρ : ρ ∈ Set.Icc 0 1) (hγ : 0 < γ) :
    sciGainB (ρ • C_A) ((1 - ρ) • C_A) (ρ • C_B) ((1 - ρ) • C_B) (1 + γ)⁻¹ =
      (1 + γ⁻¹ * ρ)⁻¹ •
        (sciBound (ρ • C_A) ((1 - ρ) • C_A) (ρ • C_B) ((1 - ρ) • C_B) (1 + γ)⁻¹ * C_B⁻¹) := by
  have h2 : ρ + γ ≠ 0 := by linarith [hρ.1]
  rw [sciGainB_boundedCorr_eq hCB (gamma_denomB_pos hρ hγ),
    wuWeight_one_sub_inv_one_add hγ h2]

/-- Conservativeness for the split `(ρ • C_A, (1 - ρ) • C_A, ρ • C_B, (1 - ρ) • C_B)` is
identical to conservativeness over `admissibleBoundedCorr C_A C_B ρ`. -/
theorem isConservativeFusion_boundedCorr_iff {C_A C_B K_A K_B B_F : Matrix ι ι ℝ} (ρ : ℝ) :
    IsConservativeFusion (ρ • C_A) ((1 - ρ) • C_A) (ρ • C_B) ((1 - ρ) • C_B) K_A K_B B_F ↔
      IsUnbiasedGains K_A K_B ∧ B_F.PosDef ∧
        ∀ C_AB ∈ admissibleBoundedCorr C_A C_B ρ,
          fusedMSE C_A C_B C_AB K_A K_B ≤ B_F := by
  have hA : ρ • C_A + (1 - ρ) • C_A = C_A := by rw [← add_smul]; simp
  have hB : ρ • C_B + (1 - ρ) • C_B = C_B := by rw [← add_smul]; simp
  simp only [isConservativeFusion_iff, admissibleBoundedCorr_def, hA, hB]

private lemma boundedCorr_denomA_pos {ρ ω : ℝ} (hρ : ρ ∈ Set.Ioo 0 1) (hω : ω ∈ Set.Icc 0 1) :
    0 < ρ + ω * (1 - ρ) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ.2
  linarith [hρ.1, mul_nonneg hω.1 h1ρ.le]

private lemma boundedCorr_denomB_pos {ρ ω : ℝ} (hρ : ρ ∈ Set.Ioo 0 1) (hω : ω ∈ Set.Icc 0 1) :
    0 < ρ + (1 - ω) * (1 - ρ) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ.2
  linarith [hρ.1, mul_nonneg (sub_nonneg.mpr hω.2) h1ρ.le]

/-- Characterization of `IsProblem1Solution` for the bounded-correlation set
`admissibleBoundedCorr C_A C_B ρ` (`ρ ∈ (0, 1)`) in terms of the Wu family for every
Loewner-increasing cost `J`. -/
theorem isProblem1Solution_boundedCorr_iff
    {C_A C_B K_A K_B B_F : Matrix ι ι ℝ} {J : Matrix ι ι ℝ → ℝ} {ρ : ℝ}
    (hCA : C_A.PosDef) (hCB : C_B.PosDef) (hρ : ρ ∈ Set.Ioo 0 1)
    (hJ : LoewnerIncreasing J)
    (hCons : IsConservativeFusion (ρ • C_A) ((1 - ρ) • C_A)
      (ρ • C_B) ((1 - ρ) • C_B) K_A K_B B_F) :
    IsProblem1Solution (ρ • C_A) ((1 - ρ) • C_A) (ρ • C_B) ((1 - ρ) • C_B) J K_A K_B B_F ↔
      ∃ ωstar ∈ Set.Icc (0 : ℝ) 1,
        IsMinOn (fun ω ↦ J (wuWeight ρ ω • C_A⁻¹ + wuWeight ρ (1 - ω) • C_B⁻¹)⁻¹)
          (Set.Icc 0 1) ωstar ∧
        B_F = (wuWeight ρ ωstar • C_A⁻¹ + wuWeight ρ (1 - ωstar) • C_B⁻¹)⁻¹ := by
  have hPA := hCA.smul hρ.1
  have hQA := hCA.smul (sub_pos.mpr hρ.2)
  have hPB := hCB.smul hρ.1
  have hQB := hCB.smul (sub_pos.mpr hρ.2)
  rw [isProblem1Solution_iff_sci hPA hQA hPB hQB hJ hCons]
  have hcongr : ∀ ω ∈ Set.Icc (0 : ℝ) 1,
      sciBound (ρ • C_A) ((1 - ρ) • C_A) (ρ • C_B) ((1 - ρ) • C_B) ω =
        (wuWeight ρ ω • C_A⁻¹ + wuWeight ρ (1 - ω) • C_B⁻¹)⁻¹ := fun ω hω ↦
    sciBound_boundedCorr_def_eq hCA hCB (boundedCorr_denomA_pos hρ hω)
      (boundedCorr_denomB_pos hρ hω)
  constructor
  · rintro ⟨ωstar, hωstar, hMin, rfl⟩
    refine ⟨ωstar, hωstar, fun ω hω ↦ ?_, hcongr ωstar hωstar⟩
    change J (wuWeight ρ ωstar • C_A⁻¹ + wuWeight ρ (1 - ωstar) • C_B⁻¹)⁻¹ ≤
      J (wuWeight ρ ω • C_A⁻¹ + wuWeight ρ (1 - ω) • C_B⁻¹)⁻¹
    rw [← hcongr ωstar hωstar, ← hcongr ω hω]
    exact hMin hω
  · rintro ⟨ωstar, hωstar, hMin, rfl⟩
    refine ⟨ωstar, hωstar, fun ω hω ↦ ?_, (hcongr ωstar hωstar).symm⟩
    change J (sciBound (ρ • C_A) ((1 - ρ) • C_A) (ρ • C_B) ((1 - ρ) • C_B) ωstar) ≤
      J (sciBound (ρ • C_A) ((1 - ρ) • C_A) (ρ • C_B) ((1 - ρ) • C_B) ω)
    rw [hcongr ωstar hωstar, hcongr ω hω]
    exact hMin hω

/-- Existence of a Wu bounded-correlation `IsProblem1Solution` for every `ρ ∈ (0, 1)`,
positive-definite `C_A, C_B`, and continuous Loewner-increasing cost `J`. -/
theorem exists_wu_isProblem1Solution
    {C_A C_B : Matrix ι ι ℝ} {J : Matrix ι ι ℝ → ℝ} {ρ : ℝ}
    (hCA : C_A.PosDef) (hCB : C_B.PosDef) (hρ : ρ ∈ Set.Ioo 0 1)
    (hJ : LoewnerIncreasing J)
    (hJcont : ContinuousOn J {P : Matrix ι ι ℝ | P.PosDef}) :
    ∃ ωstar ∈ Set.Icc (0 : ℝ) 1,
      let B_F := (wuWeight ρ ωstar • C_A⁻¹ + wuWeight ρ (1 - ωstar) • C_B⁻¹)⁻¹
      let K_A := wuWeight ρ ωstar • (B_F * C_A⁻¹)
      let K_B := wuWeight ρ (1 - ωstar) • (B_F * C_B⁻¹)
      IsProblem1Solution (ρ • C_A) ((1 - ρ) • C_A) (ρ • C_B) ((1 - ρ) • C_B) J K_A K_B B_F := by
  have hPA := hCA.smul hρ.1
  have hQA := hCA.smul (sub_pos.mpr hρ.2)
  have hPB := hCB.smul hρ.1
  have hQB := hCB.smul (sub_pos.mpr hρ.2)
  obtain ⟨ωstar, hωstar, hSol⟩ := exists_sci_isProblem1Solution hPA hQA hPB hQB hJ hJcont
  have h1 := boundedCorr_denomA_pos hρ hωstar
  have h2 := boundedCorr_denomB_pos hρ hωstar
  refine ⟨ωstar, hωstar, ?_⟩
  dsimp only
  rwa [← sciBound_boundedCorr_def_eq hCA hCB h1 h2,
    ← sciGainA_boundedCorr_eq hCA h1, ← sciGainB_boundedCorr_eq hCB h2]

omit [Fintype ι] [DecidableEq ι] in
/-- Monotonicity of the bounded-correlation admissible cross-covariance set `admissibleBoundedCorr`
with respect to the correlation bound `ρ`. -/
theorem admissibleBoundedCorr_mono [Finite ι] {C_A C_B : Matrix ι ι ℝ}
    (hCA : C_A.PosSemidef) (hCB : C_B.PosSemidef) {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) :
    admissibleBoundedCorr C_A C_B ρ₁ ⊆ admissibleBoundedCorr C_A C_B ρ₂ := by
  have hA : ρ₁ • C_A ≤ ρ₂ • C_A := by
    rw [Matrix.le_iff, ← sub_smul]
    exact hCA.smul (sub_nonneg.mpr hρ)
  have hB : ρ₁ • C_B ≤ ρ₂ • C_B := by
    rw [Matrix.le_iff, ← sub_smul]
    exact hCB.smul (sub_nonneg.mpr hρ)
  exact admissibleSplit_subset_admissibleGeneral hA hB

/-- Monotonicity of the bounded-correlation minimal volume in the correlation bound `ρ`. -/
theorem minimalVolume_boundedCorr_mono {C_A C_B : Matrix ι ι ℝ}
    (hCA : C_A.PosSemidef) (hCB : C_B.PosSemidef) {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) :
    minimalVolume (ρ₁ • C_A) ((1 - ρ₁) • C_A) (ρ₁ • C_B) ((1 - ρ₁) • C_B) ⊆
      minimalVolume (ρ₂ • C_A) ((1 - ρ₂) • C_A) (ρ₂ • C_B) ((1 - ρ₂) • C_B) := by
  have hA1 : ρ₁ • C_A + (1 - ρ₁) • C_A = C_A := by rw [← add_smul]; simp
  have hB1 : ρ₁ • C_B + (1 - ρ₁) • C_B = C_B := by rw [← add_smul]; simp
  have hA2 : ρ₂ • C_A + (1 - ρ₂) • C_A = C_A := by rw [← add_smul]; simp
  have hB2 : ρ₂ • C_B + (1 - ρ₂) • C_B = C_B := by rw [← add_smul]; simp
  rw [minimalVolume_def, minimalVolume_def, hA1, hB1, hA2, hB2]
  exact Set.biUnion_subset_biUnion_left (admissibleBoundedCorr_mono hCA hCB hρ)

private lemma ciPrecision_posDef {C_A C_B : Matrix ι ι ℝ}
    (hCA : C_A.PosDef) (hCB : C_B.PosDef) {ω : ℝ} (hω : ω ∈ Set.Icc 0 1) :
    (ciPrecision C_A C_B ω).PosDef := by
  simpa only [sciPrecision_zero_right] using
    sciPrecision_posDef hCA Matrix.PosSemidef.zero hCB Matrix.PosSemidef.zero hω

/-- Intersection of all CI ellipsoids equals the intersection `ellipsoid C_A ∩ ellipsoid C_B`. -/
theorem iInter_ciBound_eq_inter {C_A C_B : Matrix ι ι ℝ}
    (hCA : C_A.PosDef) (hCB : C_B.PosDef) :
    (⋂ ω ∈ Set.Icc (0 : ℝ) 1, ellipsoid (ciBound C_A C_B ω)) =
      ellipsoid C_A ∩ ellipsoid C_B := by
  ext x
  simp only [Set.mem_iInter, Set.mem_inter_iff, mem_ellipsoid_iff]
  constructor
  · intro h
    have h1 := h 1 ⟨zero_le_one, le_rfl⟩
    have h0 := h 0 ⟨le_rfl, zero_le_one⟩
    have hB1 : (ciBound C_A C_B 1)⁻¹ = C_A⁻¹ := by
      let _ : Invertible (ciPrecision C_A C_B 1) :=
        (ciPrecision_posDef hCA hCB ⟨zero_le_one, le_rfl⟩).isUnit.invertible
      rw [ciBound_def, Matrix.inv_inv_of_invertible, ciPrecision_def, one_smul, sub_self,
        zero_smul, add_zero]
    have hB0 : (ciBound C_A C_B 0)⁻¹ = C_B⁻¹ := by
      let _ : Invertible (ciPrecision C_A C_B 0) :=
        (ciPrecision_posDef hCA hCB ⟨le_rfl, zero_le_one⟩).isUnit.invertible
      rw [ciBound_def, Matrix.inv_inv_of_invertible, ciPrecision_def, zero_smul, zero_add,
        sub_zero, one_smul]
    rw [hB1] at h1
    rw [hB0] at h0
    exact ⟨h1, h0⟩
  · rintro ⟨hxA, hxB⟩ ω hω
    let _ : Invertible (ciPrecision C_A C_B ω) := (ciPrecision_posDef hCA hCB hω).isUnit.invertible
    rw [ciBound_def, Matrix.inv_inv_of_invertible, ciPrecision_def, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul]
    nlinarith [hω.1, hω.2]

/-- For every `ρ ∈ [0, 1)`, the bounded-correlation minimal volume is contained in the CI
intersection `ellipsoid C_A ∩ ellipsoid C_B`. -/
theorem minimalVolume_boundedCorr_subset_inter_ci {C_A C_B : Matrix ι ι ℝ}
    (hCA : C_A.PosDef) (hCB : C_B.PosDef) {ρ : ℝ} (hρ : ρ ∈ Set.Ico 0 1) :
    minimalVolume (ρ • C_A) ((1 - ρ) • C_A) (ρ • C_B) ((1 - ρ) • C_B) ⊆
      ellipsoid C_A ∩ ellipsoid C_B := by
  rw [← iInter_ciBound_eq_inter hCA hCB, Set.subset_iInter₂_iff]
  intro ω hω
  have hPA : (ρ • C_A).PosSemidef := hCA.posSemidef.smul hρ.1
  have hPB : (ρ • C_B).PosSemidef := hCB.posSemidef.smul hρ.1
  have hQA : ((1 - ρ) • C_A).PosDef := hCA.smul (sub_pos.mpr hρ.2)
  have hQB : ((1 - ρ) • C_B).PosDef := hCB.smul (sub_pos.mpr hρ.2)
  have hci := isConservativeFusion_ci hCA hCB hω
  have hCons : IsConservativeFusion (ρ • C_A) ((1 - ρ) • C_A) (ρ • C_B) ((1 - ρ) • C_B)
      (ciGainA C_A C_B ω) (ciGainB C_A C_B ω) (ciBound C_A C_B ω) := by
    rw [isConservativeFusion_boundedCorr_iff]
    refine ⟨hci.1, hci.2.1, fun C_AB hC_AB ↦ hci.2.2 C_AB ?_⟩
    exact admissibleBoundedCorr_subset_admissibleGeneral hCA.posSemidef hCB.posSemidef hρ.2.le
      hC_AB
  exact minimalVolume_subset_ellipsoid hPA hPB hQA hQB hCons

end BoundedCorrelationWu

section ConcreteWitnessesAndErrata

/-- Explicit `2 × 2` real matrix builder avoiding 2D matrix literals. -/
def mat2 (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)

@[simp]
theorem mat2_apply (a b c d : ℝ) (i j : Fin 2) :
    mat2 a b c d i j =
      if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d) := rfl

private lemma mat2_mulVec (a b c d : ℝ) (x : Fin 2 → ℝ) :
    mat2 a b c d *ᵥ x = ![a * x 0 + b * x 1, c * x 0 + d * x 1] := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mat2_apply]

private lemma dotProduct_fin2 (u v : Fin 2 → ℝ) :
    u ⬝ᵥ v = u 0 * v 0 + u 1 * v 1 := by
  simp [dotProduct, Fin.sum_univ_two]

private lemma posDef_mat2 {a b d : ℝ} (ha : 0 < a) (hdet : 0 < a * d - b ^ 2) :
    (mat2 a b b d).PosDef := by
  have hsym : (mat2 a b b d).IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mat2]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsym fun x hx ↦ ?_
  rw [star_trivial]
  have hquad : x ⬝ᵥ mat2 a b b d *ᵥ x =
      a * (x 0 + (b / a) * x 1) ^ 2 + ((a * d - b ^ 2) / a) * x 1 ^ 2 := by
    rw [mat2_mulVec, dotProduct_fin2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [ha.ne']
    ring
  rw [hquad]
  by_cases hx1 : x 1 = 0
  · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i <;> assumption)
    rw [hx1]
    have hpos : 0 < a * x 0 ^ 2 := mul_pos ha (sq_pos_of_ne_zero hx0)
    simpa using hpos
  · have h1 : 0 ≤ a * (x 0 + (b / a) * x 1) ^ 2 := mul_nonneg ha.le (sq_nonneg _)
    have h2 : 0 < ((a * d - b ^ 2) / a) * x 1 ^ 2 :=
      mul_pos (div_pos hdet ha) (sq_pos_of_ne_zero hx1)
    linarith

private lemma posSemidef_mat2 {a b d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hdet : 0 ≤ a * d - b ^ 2) : (mat2 a b b d).PosSemidef := by
  have hsym : (mat2 a b b d).IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mat2]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsym fun x ↦ ?_
  rw [star_trivial]
  have hquad : x ⬝ᵥ mat2 a b b d *ᵥ x = a * x 0 ^ 2 + 2 * b * x 0 * x 1 + d * x 1 ^ 2 := by
    rw [mat2_mulVec, dotProduct_fin2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hquad]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb : b = 0 := by nlinarith [sq_nonneg b]
    subst hb
    nlinarith [sq_nonneg (x 1)]
  · have hcomp : a * x 0 ^ 2 + 2 * b * x 0 * x 1 + d * x 1 ^ 2 =
        a * (x 0 + (b / a) * x 1) ^ 2 + ((a * d - b ^ 2) / a) * x 1 ^ 2 := by
      field_simp [ha_pos.ne']
      ring
    rw [hcomp]
    exact add_nonneg (mul_nonneg ha (sq_nonneg _))
      (mul_nonneg (div_nonneg hdet ha_pos.le) (sq_nonneg _))

private lemma inv_mat2_eq {a b c d e f g h : ℝ}
    (h00 : a * e + b * g = 1) (h01 : a * f + b * h = 0)
    (h10 : c * e + d * g = 0) (h11 : c * f + d * h = 1) :
    (mat2 a b c d)⁻¹ = mat2 e f g h := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, mat2_apply, h00, h01, h10, h11]

/-- Benchmark `P_A` matrix from the running `2 × 2` example. -/
def figPA : Matrix (Fin 2) (Fin 2) ℝ := mat2 1 (-1) (-1) 4
theorem figPA_def : figPA = mat2 1 (-1) (-1) 4 := rfl

/-- Benchmark `Q_A` matrix from the running `2 × 2` example. -/
def figQA : Matrix (Fin 2) (Fin 2) ℝ := mat2 1 0 0 4
theorem figQA_def : figQA = mat2 1 0 0 4 := rfl

/-- Benchmark `P_B` matrix from the running `2 × 2` example. -/
def figPB : Matrix (Fin 2) (Fin 2) ℝ := mat2 9 2 2 1
theorem figPB_def : figPB = mat2 9 2 2 1 := rfl

/-- Benchmark `Q_B` matrix from the running `2 × 2` example. -/
def figQB : Matrix (Fin 2) (Fin 2) ℝ := mat2 4 0 0 2
theorem figQB_def : figQB = mat2 4 0 0 2 := rfl

/-- Benchmark cross-covariance `P_AB^0` from the running `2 × 2` example. -/
def figPAB0 : Matrix (Fin 2) (Fin 2) ℝ := mat2 2 0 (-9 / 2) (-1)
theorem figPAB0_def : figPAB0 = mat2 2 0 (-9 / 2) (-1) := rfl

theorem figPA_posDef : figPA.PosDef := posDef_mat2 (by norm_num) (by norm_num)
theorem figQA_posDef : figQA.PosDef := posDef_mat2 (by norm_num) (by norm_num)
theorem figPB_posDef : figPB.PosDef := posDef_mat2 (by norm_num) (by norm_num)
theorem figQB_posDef : figQB.PosDef := posDef_mat2 (by norm_num) (by norm_num)

/-- Admissibility of `figPAB0 ∈ admissibleSplit figPA figPB`. -/
theorem figPAB0_mem_admissibleSplit : figPAB0 ∈ admissibleSplit figPA figPB := by
  rw [mem_admissibleSplit_iff, posSemidef_fromBlocks_iff_mul_inv_transpose_le figPB_posDef,
    Matrix.le_iff]
  have hPBinv : figPB⁻¹ = mat2 (1 / 5) (-2 / 5) (-2 / 5) (9 / 5) :=
    inv_mat2_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hschur : figPA - figPAB0 * figPB⁻¹ * figPAB0ᵀ = mat2 (1 / 5) 0 0 (7 / 4) := by
    rw [hPBinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [figPA, figPAB0, Matrix.mul_apply, Fin.sum_univ_two, mat2_apply] <;> norm_num
  rw [hschur]
  exact posSemidef_mat2 (by norm_num) (by norm_num) (by norm_num)

/-- Conservativeness of `(K_A = I/2, K_B = I/2, B_F = 6 I)` on the benchmark `2 × 2` example. -/
theorem fig_conservative_bound :
    IsConservativeFusion figPA figQA figPB figQB ((1 / 2 : ℝ) • 1) ((1 / 2 : ℝ) • 1)
      ((6 : ℝ) • 1) := by
  have hK : IsUnbiasedGains ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      ((1 / 2 : ℝ) • 1) := by
    rw [isUnbiasedGains_iff, ← add_smul]
    norm_num
  have hBF : ((6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num)
  refine ⟨hK, hBF, fun P_AB hPAB ↦ ?_⟩
  have hBlk := (mem_admissibleSplit_iff figPA figPB P_AB).mp hPAB
  have hCAs : (figPA + figQA).IsSymm :=
    (figPA_posDef.add figQA_posDef).isHermitian.isSymm
  have hCBs : (figPB + figQB).IsSymm :=
    (figPB_posDef.add figQB_posDef).isHermitian.isSymm
  have hFs : (fusedMSE (figPA + figQA) (figPB + figQB) P_AB ((1 / 2 : ℝ) • 1)
      ((1 / 2 : ℝ) • 1)).IsSymm := fusedMSE_symm hCAs hCBs
  have h6s : ((6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).IsSymm := Matrix.isSymm_one.smul 6
  rw [le_iff_dotProduct_mulVec_of_isSymm hFs h6s]
  intro x
  have hPT : x ⬝ᵥ P_ABᵀ *ᵥ x = x ⬝ᵥ P_AB *ᵥ x := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  have hcross : 2 * (x ⬝ᵥ P_AB *ᵥ x) ≤
      3 * (x ⬝ᵥ figPA *ᵥ x) + 3⁻¹ * (x ⬝ᵥ figPB *ᵥ x) := by
    have hnn := hBlk.dotProduct_mulVec_nonneg (Sum.elim (3 • x) (-x))
    rw [star_trivial, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr] at hnn
    have hblock_dot :
        (Sum.elim (3 • x) (-x)) ⬝ᵥ
          Sum.elim (figPA *ᵥ (3 • x) + P_AB *ᵥ (-x)) (P_ABᵀ *ᵥ (3 • x) + figPB *ᵥ (-x)) =
          9 * (x ⬝ᵥ figPA *ᵥ x) - 6 * (x ⬝ᵥ P_AB *ᵥ x) + x ⬝ᵥ figPB *ᵥ x := by
      rw [Matrix.dotProduct_block]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec_smul, Matrix.mulVec_neg,
        smul_dotProduct, dotProduct_add, dotProduct_smul, dotProduct_neg, neg_dotProduct, hPT]
      ring
    rw [hblock_dot] at hnn
    linarith
  have hFquad : x ⬝ᵥ fusedMSE (figPA + figQA) (figPB + figQB) P_AB
      ((1 / 2 : ℝ) • 1) ((1 / 2 : ℝ) • 1) *ᵥ x =
      (1 / 4 : ℝ) * (x ⬝ᵥ (figPA + figQA) *ᵥ x + 2 * (x ⬝ᵥ P_AB *ᵥ x) +
        x ⬝ᵥ (figPB + figQB) *ᵥ x) := by
    simp only [fusedMSE_def, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul,
      Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul, hPT]
    ring
  have hSlack : 0 ≤ x ⬝ᵥ ((24 : ℝ) • 1 -
      ((4 : ℝ) • figPA + figQA + (4 / 3 : ℝ) • figPB + figQB)) *ᵥ x := by
    have hmat_eq : (24 : ℝ) • 1 - ((4 : ℝ) • figPA + figQA + (4 / 3 : ℝ) • figPB + figQB) =
        mat2 3 (4 / 3) (4 / 3) (2 / 3) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [figPA, figQA, figPB, figQB, mat2_apply] <;> norm_num
    rw [hmat_eq]
    simpa only [star_trivial] using
      (posSemidef_mat2 (by norm_num) (by norm_num) (by norm_num)).dotProduct_mulVec_nonneg x
  have hMquad : x ⬝ᵥ ((4 : ℝ) • figPA + figQA + (4 / 3 : ℝ) • figPB + figQB) *ᵥ x ≤
      24 * (x ⬝ᵥ x) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, sub_nonneg] at hSlack
    exact hSlack
  have hbound : x ⬝ᵥ (figPA + figQA) *ᵥ x +
      (3 * (x ⬝ᵥ figPA *ᵥ x) + 3⁻¹ * (x ⬝ᵥ figPB *ᵥ x)) +
      x ⬝ᵥ (figPB + figQB) *ᵥ x ≤ 24 * (x ⬝ᵥ x) := by
    have hexpand : x ⬝ᵥ (figPA + figQA) *ᵥ x +
        (3 * (x ⬝ᵥ figPA *ᵥ x) + 3⁻¹ * (x ⬝ᵥ figPB *ᵥ x)) +
        x ⬝ᵥ (figPB + figQB) *ᵥ x =
        x ⬝ᵥ ((4 : ℝ) • figPA + figQA + (4 / 3 : ℝ) • figPB + figQB) *ᵥ x := by
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul]
      ring
    rw [hexpand]
    exact hMquad
  have h6rhs : x ⬝ᵥ ((6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ x = 6 * (x ⬝ᵥ x) := by
    simp [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  rw [hFquad, h6rhs]
  linarith

/-- Positive definiteness of `sciPrecisionDeriv` at `ω = 0` on the benchmark `2 × 2` example,
showing that the negative-derivative branch at `ω = 0` never occurs on this example. -/
theorem fig_sciPrecisionDeriv_zero_posDef :
    (sciPrecisionDeriv figPA figQA figPB figQB 0).PosDef := by
  have hPAinv : figPA⁻¹ = mat2 (4 / 3) (1 / 3) (1 / 3) (1 / 3) :=
    inv_mat2_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hCB : figPB + figQB = mat2 13 2 2 3 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [figPB, figQB] <;> norm_num
  have hCBinv : (figPB + figQB)⁻¹ = mat2 (3 / 35) (-2 / 35) (-2 / 35) (13 / 35) := by
    rw [hCB]
    exact inv_mat2_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have heq : sciPrecisionDeriv figPA figQA figPB figQB 0 =
      mat2 (4717 / 3675) (1207 / 3675) (1207 / 3675) (922 / 3675) := by
    rw [sciPrecisionDeriv_zero figPA_posDef.isUnit, hPAinv, hCBinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [figPB, Matrix.mul_apply, Fin.sum_univ_two, mat2_apply] <;> norm_num
  rw [heq]
  exact posDef_mat2 (by norm_num) (by norm_num)

/-- Concrete upper-endpoint witness (`0 < x ⬝ᵥ sciPrecisionDeriv ... 1 *ᵥ x`) at `x = ![1, 0]`
for the benchmark `2 × 2` example. -/
theorem fig_case2_witness :
    let x : Fin 2 → ℝ := ![1, 0]
    x ≠ 0 ∧ 0 < x ⬝ᵥ sciPrecisionDeriv figPA figQA figPB figQB 1 *ᵥ x := by
  intro x
  have hx : x ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    simp [x] at h0
  have hCA : figPA + figQA = mat2 2 (-1) (-1) 8 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [figPA, figQA] <;> norm_num
  have hCAinv : (figPA + figQA)⁻¹ = mat2 (8 / 15) (1 / 15) (1 / 15) (2 / 15) := by
    rw [hCA]
    exact inv_mat2_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hPBinv : figPB⁻¹ = mat2 (1 / 5) (-2 / 5) (-2 / 5) (9 / 5) :=
    inv_mat2_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hval : x ⬝ᵥ sciPrecisionDeriv figPA figQA figPB figQB 1 *ᵥ x = 7 / 225 := by
    rw [sciPrecisionDeriv_one figPB_posDef.isUnit, hCAinv, hPBinv]
    simp only [x, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.sub_apply, Matrix.mul_apply, figPA, mat2_apply]
    norm_num
  exact ⟨hx, by rw [hval]; norm_num⟩

/-- Concrete interior stationary-point witness at `x = ![0, 1]` for the benchmark `2 × 2`
example. -/
theorem fig_case3_witness :
    let x : Fin 2 → ℝ := ![0, 1]
    x ≠ 0 ∧
      0 < x ⬝ᵥ sciPrecisionDeriv figPA figQA figPB figQB 0 *ᵥ x ∧
      x ⬝ᵥ sciPrecisionDeriv figPA figQA figPB figQB 1 *ᵥ x < 0 ∧
      ∃! ω₀, ω₀ ∈ Set.Icc 0 1 ∧
        x ⬝ᵥ sciPrecisionDeriv figPA figQA figPB figQB ω₀ *ᵥ x = 0 ∧
        minQuadForm figPA figQA figPB figQB x =
          x ⬝ᵥ sciPrecision figPA figQA figPB figQB ω₀ *ᵥ x := by
  intro x
  have hx : x ≠ 0 := fun h ↦ by
    have h1 := congrFun h 1
    simp [x] at h1
  have h0 : 0 < x ⬝ᵥ sciPrecisionDeriv figPA figQA figPB figQB 0 *ᵥ x := by
    simpa only [star_trivial] using fig_sciPrecisionDeriv_zero_posDef.dotProduct_mulVec_pos hx
  have hCA : figPA + figQA = mat2 2 (-1) (-1) 8 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [figPA, figQA] <;> norm_num
  have hCAinv : (figPA + figQA)⁻¹ = mat2 (8 / 15) (1 / 15) (1 / 15) (2 / 15) := by
    rw [hCA]
    exact inv_mat2_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hPBinv : figPB⁻¹ = mat2 (1 / 5) (-2 / 5) (-2 / 5) (9 / 5) :=
    inv_mat2_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1val : x ⬝ᵥ sciPrecisionDeriv figPA figQA figPB figQB 1 *ᵥ x = -392 / 225 := by
    rw [sciPrecisionDeriv_one figPB_posDef.isUnit, hCAinv, hPBinv]
    simp only [x, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.sub_apply, Matrix.mul_apply, figPA, mat2_apply]
    norm_num
  have h1 : x ⬝ᵥ sciPrecisionDeriv figPA figQA figPB figQB 1 *ᵥ x < 0 := by
    rw [h1val]
    norm_num
  obtain ⟨hexh, _, _, _, _, _, hcase3⟩ :=
    expression_of_minQuadForm figPA_posDef figQA_posDef figPB_posDef figQB_posDef hx
  rcases hexh with hc1 | hc2 | ⟨ω₀, ⟨hω₀, hz⟩, huniq⟩
  · exact absurd h0 (not_lt_of_gt hc1)
  · exact absurd h1 (not_lt_of_gt hc2)
  · refine ⟨hx, h0, h1, ω₀, ⟨hω₀, hz, (hcase3 ω₀ hω₀ hz).2⟩, ?_⟩
    rintro ω₁ ⟨hω₁, hz₁, _⟩
    exact huniq ω₁ ⟨hω₁, hz₁⟩

/-- Intended-domain probabilistic realization of the benchmark `2 × 2` covariances together with
the conservative MSE bound `TauCeti.covMatrix ≤ 6 • 1` at `K_A = K_B = I / 2`. -/
theorem exists_fig_splitEstimators :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (s : SplitEstimators Ω μ (Fin 2)),
      s.covA₁ = figPA ∧ s.covA₂ = figQA ∧ s.covB₁ = figPB ∧ s.covB₂ = figQB ∧
        s.crossCov₁ = figPAB0 ∧
        TauCeti.covMatrix (μ.map (s.fusedErr ((1 / 2 : ℝ) • 1) ((1 / 2 : ℝ) • 1))) ≤
          (6 : ℝ) • 1 := by
  obtain ⟨Ω, mΩ, μ, hprob, s, hA1, hA2, hB1, hB2, hAB⟩ :=
    exists_splitEstimators_of_admissibleSplit figQA_posDef.posSemidef figQB_posDef.posSemidef
      figPAB0_mem_admissibleSplit
  refine ⟨Ω, mΩ, μ, hprob, s, hA1, hA2, hB1, hB2, hAB, ?_⟩
  have hcov := s.covMatrix_fusedErr_eq (fig_conservative_bound.1)
  rw [hcov, hA1, hA2, hB1, hB2, hAB]
  exact fig_conservative_bound.2.2 figPAB0 figPAB0_mem_admissibleSplit

/-- Joint `IsProblem1Solution` satisfiability witness on the benchmark `2 × 2` example for
`Matrix.trace`. -/
theorem exists_fig_problem1_solution_trace :
    ∃ ωstar ∈ Set.Icc (0 : ℝ) 1,
      IsProblem1Solution figPA figQA figPB figQB Matrix.trace
        (sciGainA figPA figQA figPB figQB ωstar)
        (sciGainB figPA figQA figPB figQB ωstar)
        (sciBound figPA figQA figPB figQB ωstar) := by
  have hcont : Continuous (Matrix.trace : Matrix (Fin 2) (Fin 2) ℝ → ℝ) := by
    change Continuous fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ ∑ i : Fin 2, M i i
    rw [show (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ ∑ i : Fin 2, M i i) =
        fun M ↦ M 0 0 + M 1 1 by ext M; simp [Fin.sum_univ_two]]
    have h00 : Continuous fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0 :=
      (continuous_apply (0 : Fin 2)).comp (continuous_apply (0 : Fin 2))
    have h11 : Continuous fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1 :=
      (continuous_apply (1 : Fin 2)).comp (continuous_apply (1 : Fin 2))
    exact h00.add h11
  exact exists_sci_isProblem1Solution figPA_posDef figQA_posDef figPB_posDef figQB_posDef
    loewnerIncreasing_trace hcont.continuousOn

/-- Joint `IsProblem1Solution` satisfiability witness on the benchmark `2 × 2` example for
`Matrix.det`. -/
theorem exists_fig_problem1_solution_det :
    ∃ ωstar ∈ Set.Icc (0 : ℝ) 1,
      IsProblem1Solution figPA figQA figPB figQB Matrix.det
        (sciGainA figPA figQA figPB figQB ωstar)
        (sciGainB figPA figQA figPB figQB ωstar)
        (sciBound figPA figQA figPB figQB ωstar) :=
  exists_sci_isProblem1Solution figPA_posDef figQA_posDef figPB_posDef figQB_posDef
    loewnerIncreasing_det continuous_id.matrix_det.continuousOn

/-- Concrete `2 × 2` positive-definite witnesses exhibiting the Woodbury sign discrepancy in
the lower-endpoint information-matrix calculation both at `P_A = P_B = Q_A = Q_B = 1, P_AB = 0`
and at the rank-1 witness `P_AB^* = mat2 2 0 0 0` for `P_A = 9 • 1, Q_A = P_B = Q_B = 1`. -/
theorem case1_woodbury_printed_ne_witness :
    (let I : Matrix (Fin 2) (Fin 2) ℝ := 1
     let R_B := (I + I) - 0 * (I + I)⁻¹ * (0 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ
     I.PosDef ∧ (0 : Matrix (Fin 2) (Fin 2) ℝ) ∈ admissibleSplit I I ∧ R_B.PosDef ∧
       barShalomInfo (I + I) (I + I) 0 ≠
         (I + I)⁻¹ - (1 - (I + I)⁻¹ * (0 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ) * R_B⁻¹ *
           (1 - 0 * (I + I)⁻¹)) ∧
    (let P_A : Matrix (Fin 2) (Fin 2) ℝ := (9 : ℝ) • 1
     let Q_A : Matrix (Fin 2) (Fin 2) ℝ := 1
     let P_B : Matrix (Fin 2) (Fin 2) ℝ := 1
     let Q_B : Matrix (Fin 2) (Fin 2) ℝ := 1
     let P_AB : Matrix (Fin 2) (Fin 2) ℝ := mat2 2 0 0 0
     let x : Fin 2 → ℝ := ![1, 0]
     let C_A := P_A + Q_A
     let C_B := P_B + Q_B
     let R_B := C_A - P_AB * C_B⁻¹ * P_ABᵀ
     P_A.PosDef ∧ Q_A.PosDef ∧ P_B.PosDef ∧ Q_B.PosDef ∧
       x ≠ 0 ∧ x ⬝ᵥ sciPrecisionDeriv P_A Q_A P_B Q_B 0 *ᵥ x < 0 ∧
       P_AB ∈ admissibleSplit P_A P_B ∧ R_B.PosDef ∧
       barShalomInfo C_A C_B P_AB ≠
         C_B⁻¹ - (1 - C_B⁻¹ * P_ABᵀ) * R_B⁻¹ * (1 - P_AB * C_B⁻¹)) := by
  constructor
  · intro I R_B
    have hI : I.PosDef := Matrix.PosDef.one
    have h0 : (0 : Matrix (Fin 2) (Fin 2) ℝ) ∈ admissibleSplit I I :=
      zero_mem_admissibleSplit hI.posSemidef hI.posSemidef
    have h2 : (I + I) = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [two_smul]
    have h2inv : (I + I)⁻¹ = (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [h2]
      exact inv_smul_one_eq (by norm_num)
    obtain ⟨hRB, hwood⟩ := barShalomInfo_eq_woodbury_B hI hI h0
    refine ⟨hI, h0, hRB, ?_⟩
    rw [hwood]
    intro hEq
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hEq
    have hRB_eq : R_B = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      simp [R_B, h2]
    have hRBinv : R_B⁻¹ = (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [hRB_eq]
      exact inv_smul_one_eq (by norm_num)
    simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, sub_zero, Matrix.one_mul,
      hRBinv, h2inv, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one] at h00
    norm_num at h00
  · intro P_A Q_A P_B Q_B P_AB x C_A C_B R_B
    have hPA : P_A.PosDef := Matrix.PosDef.one.smul (by norm_num)
    have hQA : Q_A.PosDef := Matrix.PosDef.one
    have hPB : P_B.PosDef := Matrix.PosDef.one
    have hQB : Q_B.PosDef := Matrix.PosDef.one
    have hx : x ≠ 0 := fun h ↦ by
      have h0 := congrFun h 0
      simp [x] at h0
    have hPAinv : P_A⁻¹ = (9⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
      inv_smul_one_eq (by norm_num)
    have hCB : C_B = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      simp [C_B, P_B, Q_B, two_smul]
    have hCBinv : C_B⁻¹ = (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [hCB]
      exact inv_smul_one_eq (by norm_num)
    have hderiv : x ⬝ᵥ sciPrecisionDeriv P_A Q_A P_B Q_B 0 *ᵥ x < 0 := by
      rw [sciPrecisionDeriv_zero hPA.isUnit, show P_B + Q_B = C_B from rfl, hPAinv, hCBinv]
      simp only [P_B, Matrix.mul_smul, Matrix.mul_one, smul_smul, ← sub_smul,
        Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      have hxx : x ⬝ᵥ x = 1 := by simp [x, dotProduct]
      rw [hxx]
      norm_num
    have hPAB : P_AB ∈ admissibleSplit P_A P_B := by
      rw [mem_admissibleSplit_iff, posSemidef_fromBlocks_iff_mul_inv_transpose_le hPB,
        Matrix.le_iff]
      have hschur : P_A - P_AB * P_B⁻¹ * P_ABᵀ = mat2 5 0 0 9 := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [P_A, P_B, P_AB, Matrix.mul_apply, mat2_apply]; norm_num
      rw [hschur]
      exact posSemidef_mat2 (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨hRB, hwood⟩ := barShalomInfo_eq_woodbury_B hQA hQB hPAB
    refine ⟨hPA, hQA, hPB, hQB, hx, hderiv, hPAB, hRB, ?_⟩
    rw [hwood]
    intro hEq
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) hEq
    have hRB_eq : R_B = mat2 8 0 0 10 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [R_B, C_A, P_A, Q_A, P_AB, hCBinv, Matrix.mul_apply, mat2_apply] <;> norm_num
    have hRBinv : R_B⁻¹ = mat2 (1 / 8) 0 0 (1 / 10) := by
      rw [hRB_eq]
      exact inv_mat2_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [hRBinv, hCBinv] at h11
    simp only [P_AB, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.one_apply, Matrix.smul_apply, Matrix.transpose_apply,
      mat2_apply, smul_eq_mul] at h11
    norm_num at h11

end ConcreteWitnessesAndErrata

end

end Papers.arxiv_2307_14741
