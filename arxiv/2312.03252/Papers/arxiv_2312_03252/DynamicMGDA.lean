module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanhu Wang, Shuaishuai Guo, Yiqin Deng,
   Haixia Zhang, Yuguang Fang, "Privacy-Preserving Task-Oriented Semantic Communications Against
   Model Inversion Attacks", arXiv:2312.03252 (v1), https://arxiv.org/abs/2312.03252. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.LocalCriticality
public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Dynamic-Channel KKT Stationarity and Exact Two-Point MGDA Solver

Formalization of Section III.C and Appendix B (`\label{KKT}`, `\label{obj5}`, `\label{obj6}`,
Algorithms 3 and 4) of Wang, Guo, Deng, Zhang, and Fang, *Privacy-Preserving Task-Oriented Semantic
Communications Against Model Inversion Attacks* (`arXiv:2312.03252v1`).

## Main declarations

- `Papers.arxiv_2312_03252.IsIBALDKktStationary`: KKT Pareto stationarity condition
  $\lambda \boldsymbol{\Theta} + (1 - \lambda) \overline{\boldsymbol{\Theta}} = 0$ with
  $\lambda \in [0, 1]$ (Eq. (21)) and its bridge `isParetoCritical_of_isIBALDKktStationary` to
  `Multiobjective.IsParetoCritical`.
- `Papers.arxiv_2312_03252.mgdaSegmentObj`: minimum-norm convex-hull objective
  $\lambda \mapsto \|\lambda \boldsymbol{\Theta} + (1 - \lambda) \overline{\boldsymbol{\Theta}}\|^2$
  (Eq. (22) / Eq. (35)) over any real inner product space.
- `Papers.arxiv_2312_03252.mgdaWeight`, `Papers.arxiv_2312_03252.mgdaDir`: closed-form
  minimizer $\lambda^*$ (Algorithm 3) and resulting minimum-norm convex combination vector.
- `Papers.arxiv_2312_03252.mgdaWeight_mem_Icc`, `Papers.arxiv_2312_03252.mgdaWeight_isMinOn`,
  `Papers.arxiv_2312_03252.mgdaWeight_unique_minimizer`: feasibility in `[0, 1]`, global
  minimality on `[0, 1]`, and strict uniqueness when
  $\boldsymbol{\Theta} \ne \overline{\boldsymbol{\Theta}}$.
- `Papers.arxiv_2312_03252.mgda_kkt_or_common_descent`: Désidéri / Sener–Koltun dichotomy
  showing that either $d^* = 0$ (KKT Pareto stationarity) or $-d^*$ is a simultaneous strict
  descent direction for both gradients.
- `Papers.arxiv_2312_03252.frankWolfeTwoVertexStep`,
  `Papers.arxiv_2312_03252.frankWolfeTwoVertexStep_mem_Icc_and_optimal`: single-step exactness
  of the two-vertex Frank–Wolfe procedure (Algorithm 4).

## Source correspondence

- `Main.tex` (`\label{KKT}`, Eq. (21)): `IsIBALDKktStationary`,
  `isParetoCritical_of_isIBALDKktStationary`.
- `Main.tex` (`\label{obj5}`, Eq. (22); `\label{obj6}`, Eq. (35); Algorithm `\ref{minalgorithm}`):
  `mgdaSegmentObj`, `mgdaWeight`, `mgdaDir`, `mgdaWeight_mem_Icc`, `mgdaWeight_isMinOn`,
  `mgdaWeight_unique_minimizer`, `mgda_kkt_or_common_descent`.
- `Main.tex` (Algorithm `\ref{FWS}`): `frankWolfeTwoVertexStep`,
  `frankWolfeTwoVertexStep_mem_Icc_and_optimal`.
-/

@[expose] public section

namespace Papers.arxiv_2312_03252

open Real Set
open scoped RealInnerProductSpace

/-! ### KKT Pareto stationarity condition (Eq. (21)) -/

/-- KKT Pareto stationarity condition (Eq. (21)) for the two-objective IBAL-D problem with
gradients `Θ = ∇_θ L̄_VIB` and `Θbar = -∇_θ ((1 + σ²)⁻¹ L_MSE)` in a real vector space:
there exists `λ ∈ [0, 1]` such that `λ • Θ + (1 - λ) • Θbar = 0`. -/
def IsIBALDKktStationary {E : Type*} [AddCommGroup E] [Module ℝ E] (Θ Θbar : E) : Prop :=
  ∃ lam : ℝ, lam ∈ Set.Icc (0 : ℝ) 1 ∧ lam • Θ + (1 - lam) • Θbar = 0

/-- Definitional characterization of `IsIBALDKktStationary`. -/
@[simp, grind =]
theorem isIBALDKktStationary_iff {E : Type*} [AddCommGroup E] [Module ℝ E] (Θ Θbar : E) :
    IsIBALDKktStationary Θ Θbar ↔
      ∃ lam : ℝ, lam ∈ Set.Icc (0 : ℝ) 1 ∧ lam • Θ + (1 - lam) • Θbar = 0 :=
  Iff.rfl

/-- If `θ` satisfies the IBAL-D KKT condition `IsIBALDKktStationary (gradient J₁ θ) (gradient J₂ θ)`
for two Fréchet-differentiable objectives `J₁, J₂ : E → ℝ` on a real Hilbert space `E`, then `θ` is
Pareto critical (`Multiobjective.IsParetoCritical`) for `u ↦ ![J₁ u, J₂ u]`. -/
theorem isParetoCritical_of_isIBALDKktStationary {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {J₁ J₂ : E → ℝ} {θ : E}
    (h₁ : DifferentiableAt ℝ J₁ θ) (h₂ : DifferentiableAt ℝ J₂ θ)
    (hkkt : IsIBALDKktStationary (gradient J₁ θ) (gradient J₂ θ)) :
    Multiobjective.IsParetoCritical (fun u : E ↦ (![J₁ u, J₂ u] : Fin 2 → ℝ)) θ := by
  obtain ⟨lam, hlam, hzero⟩ := hkkt
  refine Multiobjective.isParetoCritical_of_fderiv_weightedObj_eq_zero
    (w := ![lam, 1 - lam]) (J := fun u : E ↦ (![J₁ u, J₂ u] : Fin 2 → ℝ)) (x := θ)
    (fun i ↦ by fin_cases i <;> simp [hlam.1, hlam.2])
    (by
      have hsum : (∑ i : Fin 2, (![lam, 1 - lam] : Fin 2 → ℝ) i) = 1 := by
        simp [Fin.sum_univ_two]
      exact hsum)
    (fun i ↦ by fin_cases i <;> [exact h₁; exact h₂]) ?_
  ext v
  simp only [zero_apply]
  have hobj : (Multiobjective.weightedObj ![lam, 1 - lam] fun u : E ↦ (![J₁ u, J₂ u] : Fin 2 → ℝ)) =
      fun u ↦ lam * J₁ u + (1 - lam) * J₂ u := by
    ext u
    simp [Multiobjective.weightedObj_apply, Fin.sum_univ_two]
  rw [hobj]
  have hcomb : HasFDerivAt (fun u ↦ lam * J₁ u + (1 - lam) * J₂ u)
      (lam • fderiv ℝ J₁ θ + (1 - lam) • fderiv ℝ J₂ θ) θ :=
    (h₁.hasFDerivAt.const_smul lam).add (h₂.hasFDerivAt.const_smul (1 - lam))
  unfold gradient at hzero
  rw [hcomb.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, ← InnerProductSpace.toDual_symm_apply,
    ← real_inner_smul_left, ← inner_add_left, hzero, inner_zero_left]

/-! ### Exact closed-form two-point MGDA solver (Eq. (35), Algorithm 3) -/

section MGDASolver

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Minimum-norm convex-hull quadratic objective
$\lambda \mapsto \|\lambda \boldsymbol{\Theta} + (1 - \lambda) \overline{\boldsymbol{\Theta}}\|^2$
(Eq. (22) / Eq. (35)). -/
def mgdaSegmentObj (Θ Θbar : E) (lam : ℝ) : ℝ :=
  ‖lam • Θ + (1 - lam) • Θbar‖ ^ 2

/-- Definitional unfolding of `mgdaSegmentObj`. -/
theorem mgdaSegmentObj_def (Θ Θbar : E) (lam : ℝ) :
    mgdaSegmentObj Θ Θbar lam = ‖lam • Θ + (1 - lam) • Θbar‖ ^ 2 := rfl

/-- Closed-form two-point MGDA minimizer $\lambda^* \in [0, 1]$ (Algorithm 3, Appendix B):
- `1` if `⟪Θ, Θbar⟫ ≥ ‖Θ‖ ^ 2`;
- `0` else if `⟪Θ, Θbar⟫ ≥ ‖Θbar‖ ^ 2`;
- `⟪Θbar - Θ, Θbar⟫ / ‖Θ - Θbar‖ ^ 2` otherwise. -/
noncomputable def mgdaWeight (Θ Θbar : E) : ℝ :=
  if ‖Θ‖ ^ 2 ≤ ⟪Θ, Θbar⟫ then 1
  else if ‖Θbar‖ ^ 2 ≤ ⟪Θ, Θbar⟫ then 0
  else ⟪Θbar - Θ, Θbar⟫ / ‖Θ - Θbar‖ ^ 2

/-- Convex combination direction $d^* = \lambda^* \boldsymbol{\Theta} + (1 - \lambda^*)
\overline{\boldsymbol{\Theta}}$ selected by `mgdaWeight`. -/
noncomputable def mgdaDir (Θ Θbar : E) : E :=
  mgdaWeight Θ Θbar • Θ + (1 - mgdaWeight Θ Θbar) • Θbar

/-- Helper quadratic expansion of `mgdaSegmentObj Θ Θbar lam`. -/
private lemma mgdaSegmentObj_expand (Θ Θbar : E) (lam : ℝ) :
    mgdaSegmentObj Θ Θbar lam =
      ‖Θbar‖ ^ 2 - 2 * lam * ⟪Θbar - Θ, Θbar⟫ + lam ^ 2 * ‖Θ - Θbar‖ ^ 2 := by
  rw [mgdaSegmentObj_def,
    show lam • Θ + (1 - lam) • Θbar = Θbar - lam • (Θbar - Θ) by module,
    norm_sub_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_right,
    real_inner_comm Θbar (Θbar - Θ), norm_sub_rev Θbar Θ]
  nlinarith [sq_abs lam]

/-- Helper identity relating `‖Θ - Θbar‖ ^ 2` to inner products. -/
private lemma norm_sub_sq_expand (Θ Θbar : E) :
    ‖Θ - Θbar‖ ^ 2 = ‖Θ‖ ^ 2 - 2 * ⟪Θ, Θbar⟫ + ‖Θbar‖ ^ 2 :=
  norm_sub_sq_real Θ Θbar

/-- Helper: when neither boundary condition holds, `0 < ‖Θ - Θbar‖ ^ 2` and the interior ratio
lies strictly in `(0, 1)`. -/
private lemma mgdaWeight_interior_bounds {Θ Θbar : E}
    (h1 : ¬ ‖Θ‖ ^ 2 ≤ ⟪Θ, Θbar⟫) (h2 : ¬ ‖Θbar‖ ^ 2 ≤ ⟪Θ, Θbar⟫) :
    0 < ‖Θ - Θbar‖ ^ 2 ∧
      0 < ⟪Θbar - Θ, Θbar⟫ / ‖Θ - Θbar‖ ^ 2 ∧
      ⟪Θbar - Θ, Θbar⟫ / ‖Θ - Θbar‖ ^ 2 < 1 := by
  push Not at h1 h2
  have hnum_pos : 0 < ⟪Θbar - Θ, Θbar⟫ := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
    linarith
  have hother_pos : 0 < ⟪Θ - Θbar, Θ⟫ := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm]
    linarith
  have hden_pos : 0 < ‖Θ - Θbar‖ ^ 2 := by
    rw [norm_sub_sq_expand]
    linarith
  refine ⟨hden_pos, div_pos hnum_pos hden_pos, (div_lt_one hden_pos).mpr ?_⟩
  rw [norm_sub_sq_expand, inner_sub_left, real_inner_self_eq_norm_sq]
  linarith

/-- The closed-form MGDA weight `mgdaWeight Θ Θbar` always lies in `[0, 1]`. -/
theorem mgdaWeight_mem_Icc (Θ Θbar : E) :
    mgdaWeight Θ Θbar ∈ Set.Icc (0 : ℝ) 1 := by
  unfold mgdaWeight
  split_ifs with h1 h2
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩
  · obtain ⟨_, hpos, hlt⟩ := mgdaWeight_interior_bounds h1 h2
    exact ⟨hpos.le, hlt.le⟩

/-- **Global optimality of Algorithm 3**: `mgdaWeight Θ Θbar` minimizes `mgdaSegmentObj Θ Θbar`
over the entire interval `[0, 1]`, with an explicit quadratic excess identity. -/
theorem mgdaSegmentObj_sub_mgdaWeight_eq (Θ Θbar : E) (lam : ℝ) :
    mgdaSegmentObj Θ Θbar lam - mgdaSegmentObj Θ Θbar (mgdaWeight Θ Θbar) =
      (lam - mgdaWeight Θ Θbar) ^ 2 * ‖Θ - Θbar‖ ^ 2 +
        2 * (lam - mgdaWeight Θ Θbar) *
          (mgdaWeight Θ Θbar * ‖Θ - Θbar‖ ^ 2 - ⟪Θbar - Θ, Θbar⟫) := by
  rw [mgdaSegmentObj_expand Θ Θbar lam, mgdaSegmentObj_expand Θ Θbar (mgdaWeight Θ Θbar)]
  ring

private lemma mgdaWeight_firstOrder_nonneg (Θ Θbar : E) {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (lam - mgdaWeight Θ Θbar) *
      (mgdaWeight Θ Θbar * ‖Θ - Θbar‖ ^ 2 - ⟪Θbar - Θ, Θbar⟫) := by
  unfold mgdaWeight
  split_ifs with h1 h2
  · have hslope : ⟪Θbar - Θ, Θbar⟫ - 1 * ‖Θ - Θbar‖ ^ 2 ≥ 0 := by
      rw [norm_sub_sq_expand, inner_sub_left, real_inner_self_eq_norm_sq]
      linarith
    have hnonpos : lam - 1 ≤ 0 := by linarith [hlam.2]
    nlinarith
  · have hslope : 0 * ‖Θ - Θbar‖ ^ 2 - ⟪Θbar - Θ, Θbar⟫ ≥ 0 := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq]
      linarith
    have hnonneg : 0 ≤ lam - 0 := by linarith [hlam.1]
    nlinarith
  · obtain ⟨hden_pos, _, _⟩ := mgdaWeight_interior_bounds h1 h2
    rw [div_mul_cancel₀ _ hden_pos.ne', sub_self, mul_zero]

/-- `mgdaWeight Θ Θbar` is a global minimizer of `mgdaSegmentObj Θ Θbar` on `[0, 1]`. -/
theorem mgdaWeight_isMinOn (Θ Θbar : E) :
    IsMinOn (mgdaSegmentObj Θ Θbar) (Set.Icc (0 : ℝ) 1) (mgdaWeight Θ Θbar) := by
  intro lam hlam
  change mgdaSegmentObj Θ Θbar (mgdaWeight Θ Θbar) ≤ mgdaSegmentObj Θ Θbar lam
  rw [← sub_nonneg, mgdaSegmentObj_sub_mgdaWeight_eq]
  have hsq : 0 ≤ (lam - mgdaWeight Θ Θbar) ^ 2 * ‖Θ - Θbar‖ ^ 2 :=
    mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hfo := mgdaWeight_firstOrder_nonneg Θ Θbar hlam
  linarith

/-- Whenever `Θ ≠ Θbar`, `mgdaWeight Θ Θbar` is the **unique** minimizer of `mgdaSegmentObj`
on `[0, 1]`. -/
theorem mgdaWeight_unique_minimizer {Θ Θbar : E} (hne : Θ ≠ Θbar) {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    (hmin : mgdaSegmentObj Θ Θbar lam ≤ mgdaSegmentObj Θ Θbar (mgdaWeight Θ Θbar)) :
    lam = mgdaWeight Θ Θbar := by
  have heq : mgdaSegmentObj Θ Θbar lam - mgdaSegmentObj Θ Θbar (mgdaWeight Θ Θbar) = 0 :=
    le_antisymm (sub_nonpos.mpr hmin) (sub_nonneg.mpr (mgdaWeight_isMinOn Θ Θbar hlam))
  rw [mgdaSegmentObj_sub_mgdaWeight_eq] at heq
  have hfo := mgdaWeight_firstOrder_nonneg Θ Θbar hlam
  have hden_pos : 0 < ‖Θ - Θbar‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hne)
  have hsq_zero : (lam - mgdaWeight Θ Θbar) ^ 2 = 0 := by nlinarith
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)

/-- First-order variational inequality for `mgdaDir Θ Θbar` on `[0, 1]`: for every `lam ∈ [0, 1]`,
`⟪mgdaDir Θ Θbar, lam • Θ + (1 - lam) • Θbar - mgdaDir Θ Θbar⟫ ≥ 0`. -/
theorem mgdaDir_variational_ineq (Θ Θbar : E) {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ ⟪mgdaDir Θ Θbar, lam • Θ + (1 - lam) • Θbar - mgdaDir Θ Θbar⟫ := by
  set lamStar := mgdaWeight Θ Θbar
  have hdiff :
      lam • Θ + (1 - lam) • Θbar - mgdaDir Θ Θbar = (lam - lamStar) • (Θ - Θbar) := by
    simp only [mgdaDir, lamStar]
    module
  have hinner :
      ⟪mgdaDir Θ Θbar, Θ - Θbar⟫ =
        lamStar * ‖Θ - Θbar‖ ^ 2 - ⟪Θbar - Θ, Θbar⟫ := by
    have hdir : mgdaDir Θ Θbar = Θbar + lamStar • (Θ - Θbar) := by
      simp only [mgdaDir, lamStar]
      module
    rw [hdir, inner_add_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, ← neg_sub Θbar Θ, inner_neg_right, real_inner_comm Θbar _]
    ring
  rw [hdiff, inner_smul_right, hinner]
  exact mgdaWeight_firstOrder_nonneg Θ Θbar hlam

/-- **MGDA KKT / common-descent dichotomy** (Section III.C, lines 637–639):
for `d* = mgdaDir Θ Θbar`, either
1. `d* = 0`, in which case `(Θ, Θbar)` is KKT Pareto stationary (`IsIBALDKktStationary Θ Θbar`), or
2. `d* ≠ 0`, in which case `-d*` is a simultaneous strict descent direction for both objectives:
   `⟪Θ, -d*⟫ ≤ -‖d*‖ ^ 2 < 0` and `⟪Θbar, -d*⟫ ≤ -‖d*‖ ^ 2 < 0`. -/
theorem mgda_kkt_or_common_descent (Θ Θbar : E) :
    (mgdaDir Θ Θbar = 0 ∧ IsIBALDKktStationary Θ Θbar) ∨
      (mgdaDir Θ Θbar ≠ 0 ∧
        ⟪Θ, -mgdaDir Θ Θbar⟫ ≤ -‖mgdaDir Θ Θbar‖ ^ 2 ∧
        ⟪Θbar, -mgdaDir Θ Θbar⟫ ≤ -‖mgdaDir Θ Θbar‖ ^ 2 ∧
        -‖mgdaDir Θ Θbar‖ ^ 2 < 0) := by
  by_cases hd : mgdaDir Θ Θbar = 0
  · exact Or.inl ⟨hd, ⟨mgdaWeight Θ Θbar, mgdaWeight_mem_Icc Θ Θbar, hd⟩⟩
  · refine Or.inr ⟨hd, ?_, ?_, neg_lt_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr hd))⟩
    · have hv1 := mgdaDir_variational_ineq Θ Θbar (lam := 1) ⟨zero_le_one, le_rfl⟩
      simp only [one_smul, sub_self, zero_smul, add_zero, inner_sub_right,
        real_inner_self_eq_norm_sq] at hv1
      rw [inner_neg_right, real_inner_comm]
      linarith
    · have hv0 := mgdaDir_variational_ineq Θ Θbar (lam := 0) ⟨le_rfl, zero_le_one⟩
      simp only [zero_smul, sub_zero, one_smul, zero_add, inner_sub_right,
        real_inner_self_eq_norm_sq] at hv0
      rw [inner_neg_right, real_inner_comm]
      linarith

/-! ### Frank-Wolfe two-vertex exact line search (Algorithm 4) -/

/-- One exact Frank–Wolfe step (Algorithm 4) starting from `lam₀ ∈ [0, 1]`:
evaluates the directional gradient `⟪Θ - Θbar, lam₀ • Θ + (1 - lam₀) • Θbar⟫` to select the
active simplex vertex (`e₀` when `≤ 0`, `e₁` otherwise) and solves the exact line search along
the segment to that vertex via `mgdaWeight`. -/
noncomputable def frankWolfeTwoVertexStep (Θ Θbar : E) (lam₀ : ℝ) : ℝ :=
  let d₀ := lam₀ • Θ + (1 - lam₀) • Θbar
  if ⟪Θ - Θbar, d₀⟫ ≤ 0 then
    let alpha := mgdaWeight Θ d₀
    alpha + (1 - alpha) * lam₀
  else
    let alpha := mgdaWeight Θbar d₀
    (1 - alpha) * lam₀

/-- **One-step exactness of Algorithm 4**: starting from any `lam₀ ∈ [0, 1]`, a single exact
Frank–Wolfe step produces a weight `lam₁ ∈ [0, 1]` whose objective value equals the global
minimum `mgdaSegmentObj Θ Θbar (mgdaWeight Θ Θbar)`. -/
theorem frankWolfeTwoVertexStep_mem_Icc_and_optimal (Θ Θbar : E) {lam₀ : ℝ}
    (hlam₀ : lam₀ ∈ Set.Icc (0 : ℝ) 1) :
    frankWolfeTwoVertexStep Θ Θbar lam₀ ∈ Set.Icc (0 : ℝ) 1 ∧
      mgdaSegmentObj Θ Θbar (frankWolfeTwoVertexStep Θ Θbar lam₀) =
        mgdaSegmentObj Θ Θbar (mgdaWeight Θ Θbar) := by
  dsimp only [frankWolfeTwoVertexStep]
  set d₀ := lam₀ • Θ + (1 - lam₀) • Θbar
  split_ifs with hdir
  · set alpha := mgdaWeight Θ d₀
    have halpha : alpha ∈ Set.Icc (0 : ℝ) 1 := mgdaWeight_mem_Icc Θ d₀
    have hmem : alpha + (1 - alpha) * lam₀ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by nlinarith [halpha.1, halpha.2, hlam₀.1], by nlinarith [halpha.1, halpha.2, hlam₀.2]⟩
    refine ⟨hmem, le_antisymm ?_ (mgdaWeight_isMinOn Θ Θbar hmem)⟩
    have hcomb :
        (alpha + (1 - alpha) * lam₀) • Θ + (1 - (alpha + (1 - alpha) * lam₀)) • Θbar =
          alpha • Θ + (1 - alpha) • d₀ := by
      dsimp only [d₀]
      module
    by_cases hge : lam₀ ≤ mgdaWeight Θ Θbar
    · rcases eq_or_lt_of_le (show lam₀ ≤ 1 from hlam₀.2) with h1eq_lam | hlt1
      · have hle1 : mgdaSegmentObj Θ d₀ alpha ≤ mgdaSegmentObj Θ d₀ 1 :=
          mgdaWeight_isMinOn Θ d₀ ⟨zero_le_one, le_rfl⟩
        have heq1 : mgdaSegmentObj Θ d₀ 1 = mgdaSegmentObj Θ Θbar 1 := by
          simp [mgdaSegmentObj_def]
        have h1eq : mgdaWeight Θ Θbar = 1 :=
          le_antisymm (mgdaWeight_mem_Icc Θ Θbar).2 (h1eq_lam ▸ hge)
        rw [mgdaSegmentObj_def, hcomb]
        change mgdaSegmentObj Θ d₀ alpha ≤ mgdaSegmentObj Θ Θbar (mgdaWeight Θ Θbar)
        rw [h1eq]
        exact hle1.trans_eq heq1
      · set t := (mgdaWeight Θ Θbar - lam₀) / (1 - lam₀)
        have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (sub_nonneg.mpr hge) (sub_nonneg.mpr hlam₀.2),
            (div_le_one (sub_pos.mpr hlt1)).mpr (by linarith [(mgdaWeight_mem_Icc Θ Θbar).2])⟩
        have ht_comb : t • Θ + (1 - t) • d₀ =
            mgdaWeight Θ Θbar • Θ + (1 - mgdaWeight Θ Θbar) • Θbar := by
          have h1sub : 1 - lam₀ ≠ 0 := (sub_pos.mpr hlt1).ne'
          have h1 : 1 - t = (1 - mgdaWeight Θ Θbar) / (1 - lam₀) := by
            dsimp only [t]; field_simp [h1sub]; ring
          have h2 : t + (1 - t) * lam₀ = mgdaWeight Θ Θbar := by
            dsimp only [t]; field_simp [h1sub]; ring
          have h3 : (1 - t) * (1 - lam₀) = 1 - mgdaWeight Θ Θbar := by
            dsimp only [t]; field_simp [h1sub]; ring
          dsimp only [d₀]
          calc
            t • Θ + (1 - t) • (lam₀ • Θ + (1 - lam₀) • Θbar)
                = (t + (1 - t) * lam₀) • Θ + ((1 - t) * (1 - lam₀)) • Θbar := by module
            _ = mgdaWeight Θ Θbar • Θ + (1 - mgdaWeight Θ Θbar) • Θbar := by rw [h2, h3]
        rw [mgdaSegmentObj_def, hcomb]
        change mgdaSegmentObj Θ d₀ alpha ≤ mgdaSegmentObj Θ Θbar (mgdaWeight Θ Θbar)
        calc
          mgdaSegmentObj Θ d₀ alpha ≤ mgdaSegmentObj Θ d₀ t := mgdaWeight_isMinOn Θ d₀ ht
          _ = mgdaSegmentObj Θ Θbar (mgdaWeight Θ Θbar) := by
            simp only [mgdaSegmentObj_def, ht_comb]
    · push Not at hge
      have hvar := mgdaDir_variational_ineq Θ Θbar hlam₀
      have hd :
          lam₀ • Θ + (1 - lam₀) • Θbar - mgdaDir Θ Θbar =
            (lam₀ - mgdaWeight Θ Θbar) • (Θ - Θbar) := by
        simp [mgdaDir]; module
      rw [hd, inner_smul_right] at hvar
      have hpos : 0 < lam₀ - mgdaWeight Θ Θbar := sub_pos.mpr hge
      have hge0 : 0 ≤ ⟪Θ - Θbar, mgdaDir Θ Θbar⟫ := by
        rw [real_inner_comm]
        exact nonneg_of_mul_nonneg_right hvar hpos
      have hd0_eq : d₀ = mgdaDir Θ Θbar + (lam₀ - mgdaWeight Θ Θbar) • (Θ - Θbar) := by
        simp [d₀, mgdaDir]; module
      rw [hd0_eq, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at hdir
      have hprod_le : (lam₀ - mgdaWeight Θ Θbar) * ‖Θ - Θbar‖ ^ 2 ≤ 0 := by linarith
      have hsq0 : ‖Θ - Θbar‖ ^ 2 ≤ 0 := by nlinarith
      have heq : Θ = Θbar := sub_eq_zero.mp (norm_eq_zero.mp
        (le_antisymm (by nlinarith [norm_nonneg (Θ - Θbar)]) (norm_nonneg _)))
      subst heq
      simp [mgdaSegmentObj_def]
  · push Not at hdir
    set alpha := mgdaWeight Θbar d₀
    have halpha : alpha ∈ Set.Icc (0 : ℝ) 1 := mgdaWeight_mem_Icc Θbar d₀
    have hmem : (1 - alpha) * lam₀ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg (sub_nonneg.mpr halpha.2) hlam₀.1,
        by nlinarith [halpha.1, halpha.2, hlam₀.1, hlam₀.2]⟩
    refine ⟨hmem, le_antisymm ?_ (mgdaWeight_isMinOn Θ Θbar hmem)⟩
    have hcomb :
        ((1 - alpha) * lam₀) • Θ + (1 - (1 - alpha) * lam₀) • Θbar =
          alpha • Θbar + (1 - alpha) • d₀ := by
      dsimp only [d₀]
      module
    by_cases hle : mgdaWeight Θ Θbar ≤ lam₀
    · rcases eq_or_lt_of_le (show 0 ≤ lam₀ from hlam₀.1) with h0 | hpos0
      · have hw0 : mgdaWeight Θ Θbar = 0 :=
          le_antisymm (h0 ▸ hle) (mgdaWeight_mem_Icc Θ Θbar).1
        rw [mgdaSegmentObj_def, hcomb, hw0]
        change mgdaSegmentObj Θbar d₀ alpha ≤ mgdaSegmentObj Θ Θbar 0
        have heq0 : mgdaSegmentObj Θbar d₀ 1 = mgdaSegmentObj Θ Θbar 0 := by
          simp [mgdaSegmentObj_def]
        exact (mgdaWeight_isMinOn Θbar d₀ ⟨zero_le_one, le_rfl⟩).trans_eq heq0
      · set t := (lam₀ - mgdaWeight Θ Θbar) / lam₀
        have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (sub_nonneg.mpr hle) hpos0.le,
            (div_le_one hpos0).mpr (by linarith [(mgdaWeight_mem_Icc Θ Θbar).1])⟩
        have ht_comb : t • Θbar + (1 - t) • d₀ =
            mgdaWeight Θ Θbar • Θ + (1 - mgdaWeight Θ Θbar) • Θbar := by
          have h1 : (1 - t) * lam₀ = mgdaWeight Θ Θbar := by
            dsimp only [t]; field_simp [hpos0.ne']; ring
          have h2 : t + (1 - t) * (1 - lam₀) = 1 - mgdaWeight Θ Θbar := by
            dsimp only [t]; field_simp [hpos0.ne']; ring
          dsimp only [d₀]
          calc
            t • Θbar + (1 - t) • (lam₀ • Θ + (1 - lam₀) • Θbar)
                = ((1 - t) * lam₀) • Θ + (t + (1 - t) * (1 - lam₀)) • Θbar := by module
            _ = mgdaWeight Θ Θbar • Θ + (1 - mgdaWeight Θ Θbar) • Θbar := by rw [h1, h2]
        rw [mgdaSegmentObj_def, hcomb]
        change mgdaSegmentObj Θbar d₀ alpha ≤ mgdaSegmentObj Θ Θbar (mgdaWeight Θ Θbar)
        calc
          mgdaSegmentObj Θbar d₀ alpha ≤ mgdaSegmentObj Θbar d₀ t :=
            mgdaWeight_isMinOn Θbar d₀ ht
          _ = mgdaSegmentObj Θ Θbar (mgdaWeight Θ Θbar) := by
            simp only [mgdaSegmentObj_def, ht_comb]
    · push Not at hle
      have hvar := mgdaDir_variational_ineq Θ Θbar hlam₀
      have hd :
          lam₀ • Θ + (1 - lam₀) • Θbar - mgdaDir Θ Θbar =
            (mgdaWeight Θ Θbar - lam₀) • (Θbar - Θ) := by
        simp [mgdaDir]; module
      rw [hd, inner_smul_right, ← neg_sub Θ Θbar, inner_neg_right] at hvar
      have hpos : 0 < mgdaWeight Θ Θbar - lam₀ := sub_pos.mpr hle
      have hle0 : ⟪Θ - Θbar, mgdaDir Θ Θbar⟫ ≤ 0 := by
        rw [real_inner_comm]
        nlinarith
      have hd0_eq : d₀ = mgdaDir Θ Θbar - (mgdaWeight Θ Θbar - lam₀) • (Θ - Θbar) := by
        simp [d₀, mgdaDir]; module
      rw [hd0_eq, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq] at hdir
      have hprod_lt : (mgdaWeight Θ Θbar - lam₀) * ‖Θ - Θbar‖ ^ 2 < 0 := by linarith
      have hsq0 : ‖Θ - Θbar‖ ^ 2 ≤ 0 := by nlinarith
      have heq : Θ = Θbar := sub_eq_zero.mp (norm_eq_zero.mp
        (le_antisymm (by nlinarith [norm_nonneg (Θ - Θbar)]) (norm_nonneg _)))
      subst heq
      simp [mgdaSegmentObj_def]

end MGDASolver

/-! ### Non-vacuity and three-branch witnesses on `EuclideanSpace ℝ (Fin 2)` -/

/-- Concrete witnesses on `EuclideanSpace ℝ (Fin 2)` demonstrating all three branches of
`mgdaWeight`: boundary `λ* = 1`, boundary `λ* = 0`, and interior `λ* = 1/2`. -/
theorem mgdaWeight_three_branches_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let twoE₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    mgdaWeight e₀ twoE₀ = 1 ∧
      mgdaWeight twoE₀ e₀ = 0 ∧
      mgdaWeight e₀ e₁ = 1 / 2 := by
  dsimp only
  have h1 : mgdaWeight (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))
      (WithLp.toLp 2 ![2, 0]) = 1 := by
    unfold mgdaWeight
    rw [ite_eq_left]
    simp [EuclideanSpace.norm_sq_eq, PiLp.inner_apply]
  have h0 : mgdaWeight (WithLp.toLp 2 ![2, 0] : EuclideanSpace ℝ (Fin 2))
      (WithLp.toLp 2 ![1, 0]) = 0 := by
    unfold mgdaWeight
    rw [ite_eq_right, ite_eq_left]
    · simp [EuclideanSpace.norm_sq_eq, PiLp.inner_apply]
    · simp [EuclideanSpace.norm_sq_eq, PiLp.inner_apply]
      norm_num
  have hmid : mgdaWeight (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))
      (WithLp.toLp 2 ![0, 1]) = 1 / 2 := by
    unfold mgdaWeight
    rw [ite_eq_right, ite_eq_right]
    · simp [EuclideanSpace.norm_sq_eq, PiLp.inner_apply]
      norm_num
    · simp [EuclideanSpace.norm_sq_eq, PiLp.inner_apply]
    · simp [EuclideanSpace.norm_sq_eq, PiLp.inner_apply]
  exact ⟨h1, h0, hmid⟩

end Papers.arxiv_2312_03252
