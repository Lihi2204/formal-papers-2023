module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Beneduci, Giovanni Mascali,
   "Forest fire spreading: a nonlinear stochastic model continuous in space and time",
   arXiv:2309.00660 (v1), https://arxiv.org/abs/2309.00660. Original paper copyright (c) 2023
   Roberto Beneduci, Giovanni Mascali, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2309_00660.BanachFieldSpace
public import Papers.arxiv_2309_00660.MemorylessModel
public import Papers.arxiv_2309_00660.MemoryModel
public import Papers.arxiv_2309_00660.MemoryOperators
public import Papers.arxiv_2309_00660.MemoryInvariance
public import Papers.arxiv_2309_00660.MemoryWindowContraction
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Global Existence and Uniqueness of Solutions for the Memory Forest-Fire Model

Formalization in Lean 4 (under standard Lean axioms) of step-by-step global continuation and
Theorem 4.3 in Appendix Subsection "Existence and uniqueness of solutions II" of Roberto Beneduci
and Giovanni Mascali, *Forest fire spreading: a nonlinear stochastic model continuous in space
and time* (`arXiv:2309.00660v1`).

## Main declarations

* `Papers.arxiv_2309_00660.MemoryGlobalAssumptions`,
  `Papers.arxiv_2309_00660.MemoryGlobalAssumptions.isFiniteMeasure`:
  global model assumptions on the spatial measure $\mu$, spreading kernel $W$, survival
  probability $\pi$, spatially varying mass bound $M$, and initial datum $(\psi^F_0, \psi^G_0)$.
* `Papers.arxiv_2309_00660.memoryStepSize`,
  `Papers.arxiv_2309_00660.memoryGlobalStep`:
  explicit contraction step size $\overline{t} > 0$ satisfying
  $2 \overline{M}\,\mu.\mathrm{real}(X)\,\overline{W}\,\overline{t} < 1$.
* `Papers.arxiv_2309_00660.memoryPrefixF`,
  `Papers.arxiv_2309_00660.memoryPrefixG`,
  `Papers.arxiv_2309_00660.memoryPrefix_properties`:
  inductive local-to-global continuation on $[0, (n + 1)\overline{t}]$ via shifted Banach fixed
  points.
* `Papers.arxiv_2309_00660.memoryGlobalSolF`,
  `Papers.arxiv_2309_00660.memoryGlobalSolG`,
  `Papers.arxiv_2309_00660.memoryGlobalSol`:
  global-in-time solution $(\psi^F, \psi^G)$ on $[0, \infty) \times X$.
* `Papers.arxiv_2309_00660.memoryGlobalSol_admissible`,
  `Papers.arxiv_2309_00660.memoryGlobalSol_isSolution`,
  `Papers.arxiv_2309_00660.memoryGlobalSol_isFixedPt_memoryOperatorT`,
  `Papers.arxiv_2309_00660.memoryGlobalSol_unique`,
  `Papers.arxiv_2309_00660.memory_global_solution_existsUnique`,
  `Papers.arxiv_2309_00660.memory_global_solution_existsUnique_of_admissible_init`:
  admissibility, global integral-equation satisfaction, fixed-point property for $\mathcal{T}$,
  and global uniqueness in $S$ (Theorem 4.3).

## Source correspondence

- `Beneduci_Mascali_Manuscript_Arxiv.tex`, Appendix Subsection "Existence and uniqueness of
  solutions II" (lines 1320–1325):
  - Step-by-step global continuation from $[0, \overline{t}]$ to
    $[n\overline{t}, (n+1)\overline{t}]$ (lines 1320–1322): `memoryStepSize`, `memoryGlobalStep`,
    `memoryPrefixF`, `memoryPrefixG`, `memoryPrefix_properties`.
  - Theorem 4.3 (`\label{teor_esist_unic_2}`, lines 1323–1325):
    `memoryGlobalSol_admissible`, `memoryGlobalSol_isSolution`,
    `memoryGlobalSol_isFixedPt_memoryOperatorT`, `memoryGlobalSol_unique`,
    `memory_global_solution_existsUnique`, `memory_global_solution_existsUnique_of_admissible_init`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Filter Set Function
open scoped Topology Interval NNReal ENNReal BoundedContinuousFunction

namespace Papers.arxiv_2309_00660

/-! ### 1. Global Assumptions and Contraction Step Size -/

section GlobalAssumptions

variable {X : Type*} [MeasurableSpace X]

/-- Global assumptions on the spatial measure $\mu$, spreading kernel $W$, survival probability
$\pi$, spatially varying mass bound $M$, uniform bounds $(\overline{M}, \overline{W})$, and
initial datum $(\psi^F_0, \psi^G_0)$ for global-in-time existence and uniqueness of the memory
forest-fire model. -/
structure MemoryGlobalAssumptions (μ : Measure X) (W : ℝ → X → X → ℝ) (pi : ℝ → ℝ)
    (M : X → ℝ) (M_bar W_bar : ℝ) (psiF0 psiG0 : X → ℝ) : Prop where
  /-- Nonnegativity of the uniform spatial mass bound $\overline{M}$. -/
  M_bar_nonneg : 0 ≤ M_bar
  /-- Nonnegativity of the uniform kernel bound $\overline{W}$. -/
  W_bar_nonneg : 0 ≤ W_bar
  /-- Finiteness of the total spatial measure $\mu(X) < \infty$. -/
  univ_ne_top : μ Set.univ ≠ ⊤
  /-- Pointwise nonnegativity of the spatial mass bound $M(\mathbf{x})$. -/
  M_nonneg : ∀ x, 0 ≤ M x
  /-- Uniform upper bound $M(\mathbf{x}) \le \overline{M}$. -/
  M_le : ∀ x, M x ≤ M_bar
  /-- Spatial measurability of $M$. -/
  M_meas : Measurable M
  /-- Pointwise nonnegativity of the initial firing-tree density $\psi^F_0(\mathbf{x})$. -/
  psiF0_nonneg : ∀ x, 0 ≤ psiF0 x
  /-- Pointwise nonnegativity of the initial green-tree density $\psi^G_0(\mathbf{x})$. -/
  psiG0_nonneg : ∀ x, 0 ≤ psiG0 x
  /-- Initial total density balance
  $\psi^F_0(\mathbf{x}) + \psi^G_0(\mathbf{x}) = M(\mathbf{x})$. -/
  init_sum : ∀ x, psiF0 x + psiG0 x = M x
  /-- Spatial measurability of $\psi^F_0$. -/
  psiF0_meas : Measurable psiF0
  /-- Spatial measurability of $\psi^G_0$. -/
  psiG0_meas : Measurable psiG0
  /-- Nonnegativity and uniform bound $0 \le W(t, \mathbf{x}, \mathbf{y}) \le \overline{W}$
  for all $t \ge 0$. -/
  W_bounds : ∀ t ≥ 0, ∀ x y, 0 ≤ W t x y ∧ W t x y ≤ W_bar
  /-- Joint measurability of $W$ on $\mathbb{R} \times X \times X$. -/
  W_meas : Measurable (fun p : ℝ × X × X ↦ W p.1 p.2.1 p.2.2)
  /-- Continuity of the survival probability $\pi$ on $\mathbb{R}$. -/
  pi_cont : Continuous pi
  /-- Initial survival normalization $\pi(0) = 1$. -/
  pi_zero : pi 0 = 1
  /-- Survival probability bounds $0 \le \pi(s) \le 1$ for $s \ge 0$. -/
  pi_bounds : ∀ s ≥ 0, 0 ≤ pi s ∧ pi s ≤ 1

/-- Finiteness of `μ` deduced from `MemoryGlobalAssumptions.univ_ne_top`. -/
theorem MemoryGlobalAssumptions.isFiniteMeasure {μ : Measure X} {W : ℝ → X → X → ℝ}
    {pi : ℝ → ℝ} {M : X → ℝ} {M_bar W_bar : ℝ} {psiF0 psiG0 : X → ℝ}
    (hg : MemoryGlobalAssumptions μ W pi M M_bar W_bar psiF0 psiG0) :
    IsFiniteMeasure μ :=
  ⟨hg.univ_ne_top.lt_top⟩

/-- Canonical contraction step size
$\overline{t} = (4 \max(\overline{M}, 1)\max(\mathrm{area}, 1)\max(\overline{W}, 1))^{-1} > 0$. -/
noncomputable def memoryStepSize (M_bar area W_bar : ℝ) : ℝ :=
  1 / (4 * max M_bar 1 * max area 1 * max W_bar 1)

/-- Definitional unfolding of `memoryStepSize`. -/
theorem memoryStepSize_def (M_bar area W_bar : ℝ) :
    memoryStepSize M_bar area W_bar =
      1 / (4 * max M_bar 1 * max area 1 * max W_bar 1) := by rfl

/-- Positivity of `memoryStepSize`. -/
theorem memoryStepSize_pos (M_bar area W_bar : ℝ) :
    0 < memoryStepSize M_bar area W_bar := by
  rw [memoryStepSize_def]
  have h1 : (0 : ℝ) < max M_bar 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have h2 : (0 : ℝ) < max area 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have h3 : (0 : ℝ) < max W_bar 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  positivity

/-- Strict contraction inequality $2 \overline{M} \cdot \mathrm{area} \cdot \overline{W} \cdot
\mathrm{memoryStepSize}(\overline{M}, \mathrm{area}, \overline{W}) < 1$ for nonnegative
area and kernel bounds. -/
theorem two_mul_memoryStepSize_lt_one {M_bar area W_bar : ℝ}
    (hA : 0 ≤ area) (hW : 0 ≤ W_bar) :
    2 * M_bar * area * W_bar * memoryStepSize M_bar area W_bar < 1 := by
  rw [memoryStepSize_def]
  set M' := max M_bar 1
  set A' := max area 1
  set W' := max W_bar 1
  have hM' : 1 ≤ M' := le_max_right _ _
  have hA' : 1 ≤ A' := le_max_right _ _
  have hW' : 1 ≤ W' := le_max_right _ _
  have hden : 0 < 4 * M' * A' * W' := by positivity
  have hprod : M_bar * area * W_bar ≤ M' * A' * W' :=
    mul_le_mul (mul_le_mul (le_max_left _ _) (le_max_left _ _) hA (by positivity))
      (le_max_left _ _) hW (by positivity)
  calc 2 * M_bar * area * W_bar * (1 / (4 * M' * A' * W'))
      = (2 * (M_bar * area * W_bar)) / (4 * M' * A' * W') := by ring
    _ ≤ (2 * (M' * A' * W')) / (4 * M' * A' * W') := by
        gcongr
    _ < 1 := by
        rw [div_lt_one hden]
        have h1 : 1 ≤ M' * A' * W' :=
          one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM' hA') hW'
        nlinarith

/-- Canonical contraction step size $\overline{t}$ associated with `MemoryGlobalAssumptions`. -/
noncomputable def memoryGlobalStep {μ : Measure X} {W : ℝ → X → X → ℝ}
    {pi : ℝ → ℝ} {M : X → ℝ} {M_bar W_bar : ℝ} {psiF0 psiG0 : X → ℝ}
    (_hg : MemoryGlobalAssumptions μ W pi M M_bar W_bar psiF0 psiG0) : ℝ :=
  memoryStepSize M_bar (μ.real Set.univ) W_bar

/-- Definitional unfolding of `memoryGlobalStep`. -/
theorem memoryGlobalStep_def {μ : Measure X} {W : ℝ → X → X → ℝ}
    {pi : ℝ → ℝ} {M : X → ℝ} {M_bar W_bar : ℝ} {psiF0 psiG0 : X → ℝ}
    (hg : MemoryGlobalAssumptions μ W pi M M_bar W_bar psiF0 psiG0) :
    memoryGlobalStep hg = memoryStepSize M_bar (μ.real Set.univ) W_bar := by rfl

/-- Positivity of `memoryGlobalStep hg`. -/
theorem memoryGlobalStep_pos {μ : Measure X} {W : ℝ → X → X → ℝ}
    {pi : ℝ → ℝ} {M : X → ℝ} {M_bar W_bar : ℝ} {psiF0 psiG0 : X → ℝ}
    (hg : MemoryGlobalAssumptions μ W pi M M_bar W_bar psiF0 psiG0) :
    0 < memoryGlobalStep hg :=
  memoryStepSize_pos M_bar (μ.real Set.univ) W_bar

/-- Strict short-step contraction bound for `memoryGlobalStep hg`. -/
theorem memoryGlobalStep_contraction {μ : Measure X} {W : ℝ → X → X → ℝ}
    {pi : ℝ → ℝ} {M : X → ℝ} {M_bar W_bar : ℝ} {psiF0 psiG0 : X → ℝ}
    (hg : MemoryGlobalAssumptions μ W pi M M_bar W_bar psiF0 psiG0) :
    2 * M_bar * μ.real Set.univ * W_bar * memoryGlobalStep hg < 1 :=
  two_mul_memoryStepSize_lt_one ENNReal.toReal_nonneg hg.W_bar_nonneg

end GlobalAssumptions

/-! ### 2. Finite-Horizon Flux Regularity and Continuation History Helpers -/

section ContinuationHelpers

variable {X : Type*} [MeasurableSpace X]

private def clampHorizon (T_hor : ℝ) (psi : ℝ → X → ℝ) (t : ℝ) (x : X) : ℝ :=
  psi (max 0 (min t T_hor)) x

private lemma clampHorizon_mem {T_hor : ℝ} (hT : 0 ≤ T_hor) (t : ℝ) :
    max 0 (min t T_hor) ∈ Icc 0 T_hor :=
  ⟨le_max_left 0 _, max_le hT (min_le_right t T_hor)⟩

omit [MeasurableSpace X] in
private lemma clampHorizon_eq_of_mem {T_hor : ℝ} (psi : ℝ → X → ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 T_hor) (x : X) :
    clampHorizon T_hor psi t x = psi t x := by
  dsimp [clampHorizon]
  rw [min_eq_left ht.2, max_eq_right ht.1]

private lemma isMemoryAdmissible_clampHorizon {M psiF0 psiG0 : X → ℝ} {T_hor : ℝ}
    (hT : 0 ≤ T_hor) {F G : ℝ → X → ℝ}
    (hS : IsMemoryAdmissibleOn M psiF0 psiG0 T_hor F G) :
    IsMemoryAdmissible M psiF0 psiG0 (clampHorizon T_hor F) (clampHorizon T_hor G) := by
  have hclamp_cont : Continuous (fun t : ℝ ↦ max 0 (min t T_hor)) :=
    continuous_const.max (continuous_id.min continuous_const)
  have hclamp_zero : max (0 : ℝ) (min 0 T_hor) = 0 := by
    rw [min_eq_left hT, max_eq_right le_rfl]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact (hS.continuousOn_F x).comp hclamp_cont.continuousOn fun t _ ↦ clampHorizon_mem hT t
  · intro x
    exact (hS.continuousOn_G x).comp hclamp_cont.continuousOn fun t _ ↦ clampHorizon_mem hT t
  · intro t _
    exact hS.measurable_F _ (clampHorizon_mem hT t)
  · intro t _
    exact hS.measurable_G _ (clampHorizon_mem hT t)
  · intro x t1 _ t2 _ hle
    exact hS.antitoneOn_G x (clampHorizon_mem hT t1) (clampHorizon_mem hT t2)
      (max_le_max (le_refl (0 : ℝ)) (min_le_min hle (le_refl T_hor)))
  · intro t _ x
    exact hS.bounds_F _ (clampHorizon_mem hT t) x
  · intro t _ x
    exact hS.bounds_G _ (clampHorizon_mem hT t) x
  · intro x
    dsimp [clampHorizon]; rw [hclamp_zero]; exact hS.init_F x
  · intro x
    dsimp [clampHorizon]; rw [hclamp_zero]; exact hS.init_G x
  · intro x
    dsimp [clampHorizon]; rw [hclamp_zero]; exact hS.init_sum x

private lemma fireSpreadingFlux_clampHorizon_eq {μ : Measure X} {W : ℝ → X → X → ℝ}
    {T_hor : ℝ} {F G : ℝ → X → ℝ} {tau : ℝ} (htau : tau ∈ Icc 0 T_hor) (x : X) :
    fireSpreadingFlux μ (clampHorizon T_hor G) W (clampHorizon T_hor F) tau x =
      fireSpreadingFlux μ G W F tau x := by
  rw [fireSpreadingFlux_def, fireSpreadingFlux_def]
  congr 1; ext y
  rw [clampHorizon_eq_of_mem G htau x, clampHorizon_eq_of_mem F htau y]

private lemma intervalIntegrable_fireSpreadingFlux_on {μ : Measure X} {W : ℝ → X → X → ℝ}
    {pi : ℝ → ℝ} {M : X → ℝ} {M_bar W_bar : ℝ} {psiF0 psiG0 : X → ℝ}
    (hg : MemoryGlobalAssumptions μ W pi M M_bar W_bar psiF0 psiG0)
    {T_hor : ℝ} (hT : 0 ≤ T_hor) {F G : ℝ → X → ℝ}
    (hS : IsMemoryAdmissibleOn M psiF0 psiG0 T_hor F G) (x : X)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T_hor) :
    IntervalIntegrable (fun tau ↦ fireSpreadingFlux μ G W F tau x) volume a b := by
  have : IsFiniteMeasure μ := hg.isFiniteMeasure
  have hS' := isMemoryAdmissible_clampHorizon hT hS
  have hint := (intervalIntegrable_fireSpreadingFlux_of_admissible (μ := μ) hS' hg.M_le
    hg.W_bounds hg.W_meas x (ha.trans hab)).mono_set (by
      rw [uIcc_of_le hab, uIcc_of_le (ha.trans hab)]; exact Icc_subset_Icc ha le_rfl)
  exact hint.congr fun tau htau ↦ by
    rw [uIoc_of_le hab] at htau
    exact fireSpreadingFlux_clampHorizon_eq ⟨ha.trans htau.1.le, htau.2.trans hb⟩ x

private noncomputable def continuationHistory (μ : Measure X) (W : ℝ → X → X → ℝ)
    (pi : ℝ → ℝ) (psiF0 : X → ℝ) (T_hor : ℝ) (F G : ℝ → X → ℝ) (t : ℝ) (x : X) : ℝ :=
  psiF0 x * pi t + ∫ tau in (0 : ℝ)..T_hor, fireSpreadingFlux μ G W F tau x * pi (t - tau)

private lemma continuationHistory_cont {μ : Measure X} {W : ℝ → X → X → ℝ}
    {pi : ℝ → ℝ} {M : X → ℝ} {M_bar W_bar : ℝ} {psiF0 psiG0 : X → ℝ}
    (hg : MemoryGlobalAssumptions μ W pi M M_bar W_bar psiF0 psiG0)
    {T_hor b : ℝ} (hT : 0 ≤ T_hor) {F G : ℝ → X → ℝ}
    (hS : IsMemoryAdmissibleOn M psiF0 psiG0 T_hor F G) (x : X) :
    ContinuousOn (fun t ↦ continuationHistory μ W pi psiF0 T_hor F G t x) (Icc T_hor b) := by
  have : IsFiniteMeasure μ := hg.isFiniteMeasure
  have hS' := isMemoryAdmissible_clampHorizon hT hS
  have ha'_meas : Measurable (fun tau ↦
      fireSpreadingFlux μ (clampHorizon T_hor G) W (clampHorizon T_hor F) (max 0 tau) x) :=
    (measurable_uncurry_fireSpreadingFlux_max_zero (μ := μ) hS' hg.W_meas).comp
      (measurable_id.prodMk measurable_const)
  have ha_aem : AEStronglyMeasurable (fun tau ↦ fireSpreadingFlux μ G W F tau x)
      (volume.restrict (Ioc 0 T_hor)) :=
    ha'_meas.aestronglyMeasurable.congr
      (ae_restrict_of_forall_mem measurableSet_Ioc fun tau htau ↦ by
        dsimp only; rw [max_eq_right htau.1.le]
        exact fireSpreadingFlux_clampHorizon_eq ⟨htau.1.le, htau.2⟩ x)
  have hint_cont : ContinuousOn
      (fun t ↦ ∫ tau in Ioc 0 T_hor, fireSpreadingFlux μ G W F tau x * pi (t - tau))
      (Icc T_hor b) := by
    refine MeasureTheory.continuousOn_of_dominated
      (bound := fun _ ↦ M_bar * (M_bar * μ.real Set.univ * W_bar)) ?_ ?_ (integrable_const _) ?_
    · intro t _
      exact ha_aem.mul
        ((hg.pi_cont.comp (continuous_const.sub continuous_id)).measurable.aestronglyMeasurable)
    · intro t ht
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun tau htau ↦ ?_
      have htau_cc : tau ∈ Icc 0 T_hor := ⟨htau.1.le, htau.2⟩
      have ha_nn : 0 ≤ fireSpreadingFlux μ G W F tau x :=
        fireSpreadingFlux_nonneg (hS.bounds_G tau htau_cc x).1
          (fun y ↦ (hg.W_bounds tau htau_cc.1 x y).1)
          (fun y ↦ (hS.bounds_F tau htau_cc y).1)
      have ha_le : fireSpreadingFlux μ G W F tau x ≤ M_bar * (M_bar * μ.real Set.univ * W_bar) := by
        have hmul := fireSpreadingFlux_le_mul (μ := μ) (hS.bounds_G tau htau_cc x).1
          (fun y ↦ hg.W_bounds tau htau_cc.1 x y)
          (fun y ↦ ⟨(hS.bounds_F tau htau_cc y).1,
            (hS.bounds_F tau htau_cc y).2.trans (hg.M_le y)⟩)
        rw [Measure.real_def]
        exact hmul.trans (mul_le_mul_of_nonneg_right
          ((hS.bounds_G tau htau_cc x).2.trans (hg.M_le x))
          (mul_nonneg (mul_nonneg hg.M_bar_nonneg ENNReal.toReal_nonneg) hg.W_bar_nonneg))
      have hpi_b := hg.pi_bounds (t - tau) (sub_nonneg.mpr (htau.2.trans ht.1))
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha_nn hpi_b.1)]
      exact mul_le_of_le_one_right ha_nn hpi_b.2 |>.trans ha_le
    · refine Filter.Eventually.of_forall fun tau ↦ ?_
      exact continuousOn_const.mul
        (hg.pi_cont.comp (continuous_id.sub continuous_const)).continuousOn
  have hcongr : ContinuousOn
      (fun t ↦ ∫ tau in (0 : ℝ)..T_hor, fireSpreadingFlux μ G W F tau x * pi (t - tau))
      (Icc T_hor b) :=
    hint_cont.congr fun t _ ↦ intervalIntegral.integral_of_le hT
  exact (continuousOn_const.mul hg.pi_cont.continuousOn).add hcongr

private lemma continuationHistory_meas {μ : Measure X} {W : ℝ → X → X → ℝ}
    {pi : ℝ → ℝ} {M : X → ℝ} {M_bar W_bar : ℝ} {psiF0 psiG0 : X → ℝ}
    (hg : MemoryGlobalAssumptions μ W pi M M_bar W_bar psiF0 psiG0)
    {T_hor : ℝ} (hT : 0 ≤ T_hor) {F G : ℝ → X → ℝ}
    (hS : IsMemoryAdmissibleOn M psiF0 psiG0 T_hor F G) (t : ℝ) :
    Measurable (fun x ↦ continuationHistory μ W pi psiF0 T_hor F G t x) := by
  have : IsFiniteMeasure μ := hg.isFiniteMeasure
  have hS' := isMemoryAdmissible_clampHorizon hT hS
  have ha'_joint := measurable_uncurry_fireSpreadingFlux_max_zero (μ := μ) hS' hg.W_meas
  have hpi_joint : Measurable (fun p : ℝ × X ↦ pi (t - p.1)) :=
    ((hg.pi_cont.comp (continuous_const.sub continuous_id)).measurable).comp measurable_fst
  have hint_congr :
      (fun x ↦ ∫ tau in (0 : ℝ)..T_hor, fireSpreadingFlux μ G W F tau x * pi (t - tau)) =
      (fun x ↦ ∫ tau in Ioc 0 T_hor,
        fireSpreadingFlux μ (clampHorizon T_hor G) W (clampHorizon T_hor F) (max 0 tau) x *
          pi (t - tau)) := by
    ext x
    rw [intervalIntegral.integral_of_le hT]
    refine setIntegral_congr_fun measurableSet_Ioc fun tau htau ↦ ?_
    rw [max_eq_right htau.1.le, fireSpreadingFlux_clampHorizon_eq ⟨htau.1.le, htau.2⟩ x]
  have hint_meas : Measurable (fun x ↦
      ∫ tau in (0 : ℝ)..T_hor, fireSpreadingFlux μ G W F tau x * pi (t - tau)) := by
    rw [hint_congr]
    exact (ha'_joint.mul hpi_joint).stronglyMeasurable.integral_prod_left.measurable
  exact (hg.psiF0_meas.mul measurable_const).add hint_meas

private lemma continuationHistory_bounds_and_seam {μ : Measure X} {W : ℝ → X → X → ℝ}
    {pi : ℝ → ℝ} {M : X → ℝ} {M_bar W_bar : ℝ} {psiF0 psiG0 : X → ℝ}
    (hg : MemoryGlobalAssumptions μ W pi M M_bar W_bar psiF0 psiG0)
    {T_hor b : ℝ} (hT : 0 ≤ T_hor) {F G : ℝ → X → ℝ}
    (hS : IsMemoryAdmissibleOn M psiF0 psiG0 T_hor F G)
    (hSol : IsMemoryIntegralSolutionOn μ W pi psiF0 psiG0 T_hor F G) :
    (∀ t ∈ Icc T_hor b, ∀ x, 0 ≤ continuationHistory μ W pi psiF0 T_hor F G t x) ∧
    (∀ t ∈ Icc T_hor b, ∀ x,
      continuationHistory μ W pi psiF0 T_hor F G t x + G T_hor x ≤ M x) ∧
    (∀ x, continuationHistory μ W pi psiF0 T_hor F G T_hor x = F T_hor x) := by
  have : IsFiniteMeasure μ := hg.isFiniteMeasure
  have hT_mem : T_hor ∈ Icc 0 T_hor := ⟨hT, le_rfl⟩
  have ha_nn : ∀ x, ∀ tau ∈ Icc 0 T_hor, 0 ≤ fireSpreadingFlux μ G W F tau x :=
    fun x tau htau ↦ fireSpreadingFlux_nonneg (hS.bounds_G tau htau x).1
      (fun y ↦ (hg.W_bounds tau htau.1 x y).1) (fun y ↦ (hS.bounds_F tau htau y).1)
  have ha_int : ∀ x, IntervalIntegrable
      (fun tau ↦ fireSpreadingFlux μ G W F tau x) volume 0 T_hor :=
    fun x ↦ intervalIntegrable_fireSpreadingFlux_on hg hT hS x le_rfl hT le_rfl
  refine ⟨?_, ?_, ?_⟩
  · intro t ht x
    dsimp [continuationHistory]
    have hpi_t := hg.pi_bounds t (hT.trans ht.1)
    have hint_nn : 0 ≤ ∫ tau in (0 : ℝ)..T_hor,
        fireSpreadingFlux μ G W F tau x * pi (t - tau) :=
      intervalIntegral.integral_nonneg hT fun tau htau ↦
        mul_nonneg (ha_nn x tau htau)
          (hg.pi_bounds (t - tau) (sub_nonneg.mpr (htau.2.trans ht.1))).1
    linarith [mul_nonneg (hg.psiF0_nonneg x) hpi_t.1]
  · intro t ht x
    dsimp [continuationHistory]
    have hpi_t := hg.pi_bounds t (hT.trans ht.1)
    have hpi_on : ContinuousOn (fun tau ↦ pi (t - tau)) (uIcc 0 T_hor) :=
      (hg.pi_cont.comp (continuous_const.sub continuous_id)).continuousOn
    have hint_le : (∫ tau in (0 : ℝ)..T_hor,
        fireSpreadingFlux μ G W F tau x * pi (t - tau)) ≤
        ∫ tau in (0 : ℝ)..T_hor, fireSpreadingFlux μ G W F tau x :=
      intervalIntegral.integral_mono_on hT ((ha_int x).mul_continuousOn hpi_on) (ha_int x)
        fun tau htau ↦ mul_le_of_le_one_right (ha_nn x tau htau)
          (hg.pi_bounds (t - tau) (sub_nonneg.mpr (htau.2.trans ht.1))).2
    have hG_eq := hSol.eq_G T_hor hT_mem x
    rw [hSol.init_G x, cumulativeIgnitedDensity_def] at hG_eq
    have hF0_le : psiF0 x * pi t ≤ psiF0 x :=
      mul_le_of_le_one_right (hg.psiF0_nonneg x) hpi_t.2
    linarith [hg.init_sum x]
  · intro x
    dsimp [continuationHistory]
    have hF_eq := hSol.eq_F T_hor hT_mem x
    rw [hSol.init_F x, memorySurvivingIgnited_def] at hF_eq
    exact hF_eq.symm

end ContinuationHelpers

/-! ### 3. Inductive Prefix Continuation on $[0, (n + 1)\overline{t}]$ -/

section InductiveContinuation

variable {X : Type*} [MeasurableSpace X]

private theorem memoryWindowAssumptionsZero {μ : Measure X} {W : ℝ → X → X → ℝ}
    {pi : ℝ → ℝ} {M : X → ℝ} {M_bar W_bar : ℝ} {psiF0 psiG0 : X → ℝ}
    (hg : MemoryGlobalAssumptions μ W pi M M_bar W_bar psiF0 psiG0) :
    MemoryWindowAssumptions μ W pi M 0 (memoryGlobalStep hg) M_bar W_bar
      (fun t x ↦ psiF0 x * pi t) psiG0 where
  a_nonneg := le_rfl
  a_lt_b := memoryGlobalStep_pos hg
  M_bar_nonneg := hg.M_bar_nonneg
  W_bar_nonneg := hg.W_bar_nonneg
  univ_ne_top := hg.univ_ne_top
  M_nonneg := hg.M_nonneg
  M_le := hg.M_le
  M_meas := hg.M_meas
  ga_nonneg := hg.psiG0_nonneg
  ga_meas := hg.psiG0_meas
  HF_cont := fun _ ↦ continuousOn_const.mul hg.pi_cont.continuousOn
  HF_meas := fun _ _ ↦ hg.psiF0_meas.mul measurable_const
  HF_nonneg := fun t ht x ↦ mul_nonneg (hg.psiF0_nonneg x) (hg.pi_bounds t ht.1).1
  HF_add_ga_le := fun t ht x ↦ by
    linarith [mul_le_of_le_one_right (hg.psiF0_nonneg x) (hg.pi_bounds t ht.1).2, hg.init_sum x]
  W_nonneg := fun tau htau x y ↦ (hg.W_bounds tau htau.1 x y).1
  W_le := fun tau htau x y ↦ (hg.W_bounds tau htau.1 x y).2
  W_meas := hg.W_meas
  pi_cont := hg.pi_cont
  pi_zero := hg.pi_zero
  pi_bounds := hg.pi_bounds
  step_contraction := by
    rw [sub_zero]
    exact memoryGlobalStep_contraction hg

private theorem memoryWindowAssumptionsStep {μ : Measure X} {W : ℝ → X → X → ℝ}
    {pi : ℝ → ℝ} {M : X → ℝ} {M_bar W_bar : ℝ} {psiF0 psiG0 : X → ℝ}
    (hg : MemoryGlobalAssumptions μ W pi M M_bar W_bar psiF0 psiG0)
    (T_hor : ℝ) (hT : 0 ≤ T_hor) (F G : ℝ → X → ℝ)
    (hS : IsMemoryAdmissibleOn M psiF0 psiG0 T_hor F G)
    (hSol : IsMemoryIntegralSolutionOn μ W pi psiF0 psiG0 T_hor F G) :
    MemoryWindowAssumptions μ W pi M T_hor (T_hor + memoryGlobalStep hg) M_bar W_bar
      (continuationHistory μ W pi psiF0 T_hor F G) (G T_hor) where
  a_nonneg := hT
  a_lt_b := lt_add_of_pos_right T_hor (memoryGlobalStep_pos hg)
  M_bar_nonneg := hg.M_bar_nonneg
  W_bar_nonneg := hg.W_bar_nonneg
  univ_ne_top := hg.univ_ne_top
  M_nonneg := hg.M_nonneg
  M_le := hg.M_le
  M_meas := hg.M_meas
  ga_nonneg := fun x ↦ (hS.bounds_G T_hor ⟨hT, le_rfl⟩ x).1
  ga_meas := hS.measurable_G T_hor ⟨hT, le_rfl⟩
  HF_cont := fun x ↦ continuationHistory_cont hg hT hS x
  HF_meas := fun t _ ↦ continuationHistory_meas hg hT hS t
  HF_nonneg := (continuationHistory_bounds_and_seam hg hT hS hSol).1
  HF_add_ga_le := (continuationHistory_bounds_and_seam hg hT hS hSol).2.1
  W_nonneg := fun tau htau x y ↦ (hg.W_bounds tau (hT.trans htau.1) x y).1
  W_le := fun tau htau x y ↦ (hg.W_bounds tau (hT.trans htau.1) x y).2
  W_meas := hg.W_meas
  pi_cont := hg.pi_cont
  pi_zero := hg.pi_zero
  pi_bounds := hg.pi_bounds
  step_contraction := by
    rw [add_sub_cancel_left]
    exact memoryGlobalStep_contraction hg

private lemma windowFixedPt_zero_properties {μ : Measure X} {W : ℝ → X → X → ℝ}
    {pi : ℝ → ℝ} {M : X → ℝ} {M_bar W_bar : ℝ} {psiF0 psiG0 : X → ℝ}
    (hg : MemoryGlobalAssumptions μ W pi M M_bar W_bar psiF0 psiG0) :
    IsMemoryAdmissibleOn M psiF0 psiG0 (memoryGlobalStep hg)
        (boundedTimeFieldExtend (memoryWindowAssumptionsZero hg).a_lt_b.le
          (memoryWindowFixedPt (memoryWindowAssumptionsZero hg)).1.1)
        (boundedTimeFieldExtend (memoryWindowAssumptionsZero hg).a_lt_b.le
          (memoryWindowFixedPt (memoryWindowAssumptionsZero hg)).1.2) ∧
      IsMemoryIntegralSolutionOn μ W pi psiF0 psiG0 (memoryGlobalStep hg)
        (boundedTimeFieldExtend (memoryWindowAssumptionsZero hg).a_lt_b.le
          (memoryWindowFixedPt (memoryWindowAssumptionsZero hg)).1.1)
        (boundedTimeFieldExtend (memoryWindowAssumptionsZero hg).a_lt_b.le
          (memoryWindowFixedPt (memoryWindowAssumptionsZero hg)).1.2) := by
  let hp := memoryWindowAssumptionsZero hg
  let w := memoryWindowFixedPt hp
  let F := boundedTimeFieldExtend hp.a_lt_b.le w.1.1
  let G := boundedTimeFieldExtend hp.a_lt_b.le w.1.2
  have hw_mem := (mem_memoryWindowInvariantSet_iff 0 (memoryGlobalStep hg) M psiG0 w.1).mp w.2
  have hF_cont : ∀ x, ContinuousOn (fun t ↦ F t x) (Icc 0 (memoryGlobalStep hg)) :=
    fun x ↦ (continuous_boundedTimeFieldExtend hp.a_lt_b.le w.1.1 x).continuousOn
  have hG_cont : ∀ x, ContinuousOn (fun t ↦ G t x) (Icc 0 (memoryGlobalStep hg)) :=
    fun x ↦ (continuous_boundedTimeFieldExtend hp.a_lt_b.le w.1.2 x).continuousOn
  have hF_meas : ∀ t ∈ Icc 0 (memoryGlobalStep hg), Measurable (F t) := fun t ht ↦ by
    have hcongr : F t = fun x ↦ w.1.1 x ⟨t, ht⟩ := by
      ext x; exact boundedTimeFieldExtend_of_mem hp.a_lt_b.le w.1.1 ht x
    rw [hcongr]; exact hw_mem.2.2.2.1 ⟨t, ht⟩
  have hG_meas : ∀ t ∈ Icc 0 (memoryGlobalStep hg), Measurable (G t) := fun t ht ↦ by
    have hcongr : G t = fun x ↦ w.1.2 x ⟨t, ht⟩ := by
      ext x; exact boundedTimeFieldExtend_of_mem hp.a_lt_b.le w.1.2 ht x
    rw [hcongr]; exact hw_mem.2.2.2.2 ⟨t, ht⟩
  have hG_anti : ∀ x, AntitoneOn (fun t ↦ G t x) (Icc 0 (memoryGlobalStep hg)) :=
    fun x t1 ht1 t2 ht2 hle ↦ by
      dsimp only [G]
      rw [boundedTimeFieldExtend_of_mem hp.a_lt_b.le w.1.2 ht1 x,
        boundedTimeFieldExtend_of_mem hp.a_lt_b.le w.1.2 ht2 x]
      exact hw_mem.2.1 x hle
  have hF_bdd : ∀ t ∈ Icc 0 (memoryGlobalStep hg), ∀ x, 0 ≤ F t x ∧ F t x ≤ M x :=
    fun t ht x ↦ by
      dsimp only [F]
      rw [boundedTimeFieldExtend_of_mem hp.a_lt_b.le w.1.1 ht x]
      exact hw_mem.2.2.1 ⟨t, ht⟩ x
  have hG_bdd : ∀ t ∈ Icc 0 (memoryGlobalStep hg), ∀ x, 0 ≤ G t x ∧ G t x ≤ M x :=
    fun t ht x ↦ by
      dsimp only [G]
      rw [boundedTimeFieldExtend_of_mem hp.a_lt_b.le w.1.2 ht x]
      obtain ⟨h1, h2⟩ := hw_mem.1 ⟨t, ht⟩ x
      exact ⟨h1, h2.trans (by linarith [hg.psiF0_nonneg x, hg.init_sum x])⟩
  have h0_mem : (0 : ℝ) ∈ Icc 0 (memoryGlobalStep hg) := ⟨le_rfl, (memoryGlobalStep_pos hg).le⟩
  have hF0 : ∀ x, F 0 x = psiF0 x := fun x ↦ by
    have heq := (memoryWindowFixedPt_eq hp h0_mem x).1
    rw [memoryWindowOpF_def, hg.pi_zero, mul_one, intervalIntegral.integral_same, add_zero] at heq
    exact heq
  have hG0 : ∀ x, G 0 x = psiG0 x := fun x ↦ by
    have heq := (memoryWindowFixedPt_eq hp h0_mem x).2
    rw [memoryWindowOpG_def, intervalIntegral.integral_same, sub_zero] at heq
    exact heq
  refine ⟨⟨hF_cont, hG_cont, hF_meas, hG_meas, hG_anti, hF_bdd, hG_bdd, hF0, hG0,
    fun x ↦ by change F 0 x + G 0 x = M x; rw [hF0 x, hG0 x]; exact hg.init_sum x⟩,
    ⟨hF0, hG0, fun t ht x ↦ ?_, fun t ht x ↦ ?_⟩⟩
  · have heq := (memoryWindowFixedPt_eq hp ht x).1
    rw [memoryWindowOpF_def] at heq
    change F t x = psiF0 x * pi t +
      ∫ tau in (0 : ℝ)..t, fireSpreadingFlux μ G W F tau x * pi (t - tau) at heq
    change F t x = F 0 x * pi t + memorySurvivingIgnited μ G W F pi t x
    rw [memorySurvivingIgnited_def, hF0 x]
    exact heq
  · have heq := (memoryWindowFixedPt_eq hp ht x).2
    rw [memoryWindowOpG_def] at heq
    change G t x = psiG0 x - ∫ tau in (0 : ℝ)..t, fireSpreadingFlux μ G W F tau x at heq
    change G t x = G 0 x - cumulativeIgnitedDensity μ G W F t x
    rw [cumulativeIgnitedDensity_def, hG0 x]
    exact heq

private lemma windowFixedPt_step_glue {μ : Measure X} {W : ℝ → X → X → ℝ}
    {pi : ℝ → ℝ} {M : X → ℝ} {M_bar W_bar : ℝ} {psiF0 psiG0 : X → ℝ}
    (hg : MemoryGlobalAssumptions μ W pi M M_bar W_bar psiF0 psiG0)
    {T_hor : ℝ} (hT : 0 ≤ T_hor) {F G : ℝ → X → ℝ}
    (hS : IsMemoryAdmissibleOn M psiF0 psiG0 T_hor F G)
    (hSol : IsMemoryIntegralSolutionOn μ W pi psiF0 psiG0 T_hor F G) :
    IsMemoryAdmissibleOn M psiF0 psiG0 (T_hor + memoryGlobalStep hg)
        (fun t x ↦ if t ≤ T_hor then F t x else boundedTimeFieldExtend
          (memoryWindowAssumptionsStep hg T_hor hT F G hS hSol).a_lt_b.le
          (memoryWindowFixedPt (memoryWindowAssumptionsStep hg T_hor hT F G hS hSol)).1.1 t x)
        (fun t x ↦ if t ≤ T_hor then G t x else boundedTimeFieldExtend
          (memoryWindowAssumptionsStep hg T_hor hT F G hS hSol).a_lt_b.le
          (memoryWindowFixedPt (memoryWindowAssumptionsStep hg T_hor hT F G hS hSol)).1.2 t x) ∧
      IsMemoryIntegralSolutionOn μ W pi psiF0 psiG0 (T_hor + memoryGlobalStep hg)
        (fun t x ↦ if t ≤ T_hor then F t x else boundedTimeFieldExtend
          (memoryWindowAssumptionsStep hg T_hor hT F G hS hSol).a_lt_b.le
          (memoryWindowFixedPt (memoryWindowAssumptionsStep hg T_hor hT F G hS hSol)).1.1 t x)
        (fun t x ↦ if t ≤ T_hor then G t x else boundedTimeFieldExtend
          (memoryWindowAssumptionsStep hg T_hor hT F G hS hSol).a_lt_b.le
          (memoryWindowFixedPt (memoryWindowAssumptionsStep hg T_hor hT F G hS hSol)).1.2 t x) := by
  let b := T_hor + memoryGlobalStep hg
  let hp := memoryWindowAssumptionsStep hg T_hor hT F G hS hSol
  let w := memoryWindowFixedPt hp
  let F_next : ℝ → X → ℝ := fun t x ↦
    if t ≤ T_hor then F t x else boundedTimeFieldExtend hp.a_lt_b.le w.1.1 t x
  let G_next : ℝ → X → ℝ := fun t x ↦
    if t ≤ T_hor then G t x else boundedTimeFieldExtend hp.a_lt_b.le w.1.2 t x
  have hw_mem := (mem_memoryWindowInvariantSet_iff T_hor b M (G T_hor) w.1).mp w.2
  have hTb : T_hor ≤ b := le_add_of_nonneg_right (memoryGlobalStep_pos hg).le
  have h0b : 0 ≤ b := hT.trans hTb
  have hT_mem : T_hor ∈ Icc T_hor b := ⟨le_rfl, hTb⟩
  have hT_left_mem : T_hor ∈ Icc 0 T_hor := ⟨hT, le_rfl⟩
  have hseam_F : ∀ x, boundedTimeFieldExtend hp.a_lt_b.le w.1.1 T_hor x = F T_hor x := fun x ↦ by
    have heq := (memoryWindowFixedPt_eq hp hT_mem x).1
    rw [memoryWindowOpF_def, intervalIntegral.integral_same, add_zero] at heq
    exact heq.trans ((continuationHistory_bounds_and_seam (b := b) hg hT hS hSol).2.2 x)
  have hseam_G : ∀ x, boundedTimeFieldExtend hp.a_lt_b.le w.1.2 T_hor x = G T_hor x := fun x ↦ by
    have heq := (memoryWindowFixedPt_eq hp hT_mem x).2
    rw [memoryWindowOpG_def, intervalIntegral.integral_same, sub_zero] at heq
    exact heq
  have hleft : ∀ t ∈ Icc 0 T_hor, ∀ x, F_next t x = F t x ∧ G_next t x = G t x :=
    fun t ht x ↦ ⟨ite_eq_left_iff.mpr fun hnot ↦ absurd ht.2 hnot,
      ite_eq_left_iff.mpr fun hnot ↦ absurd ht.2 hnot⟩
  have hright : ∀ t ∈ Icc T_hor b, ∀ x,
      F_next t x = boundedTimeFieldExtend hp.a_lt_b.le w.1.1 t x ∧
      G_next t x = boundedTimeFieldExtend hp.a_lt_b.le w.1.2 t x := by
    intro t ht x
    rcases eq_or_lt_of_le ht.1 with rfl | hgt
    · exact ⟨by dsimp [F_next]; simp only [le_rfl, ↓reduceIte, hseam_F x],
        by dsimp [G_next]; simp only [le_rfl, ↓reduceIte, hseam_G x]⟩
    · have hnot : ¬ t ≤ T_hor := not_le.mpr hgt
      exact ⟨by dsimp [F_next]; simp only [hnot, ↓reduceIte],
        by dsimp [G_next]; simp only [hnot, ↓reduceIte]⟩
  have hunion : Icc 0 b = Icc 0 T_hor ∪ Icc T_hor b := (Icc_union_Icc_eq_Icc hT hTb).symm
  have hF_cont : ∀ x, ContinuousOn (fun t ↦ F_next t x) (Icc 0 b) := fun x ↦ by
    rw [hunion]
    exact ((hS.continuousOn_F x).congr fun t ht ↦ (hleft t ht x).1).union_of_isClosed
      (((continuous_boundedTimeFieldExtend hp.a_lt_b.le w.1.1 x).continuousOn).congr
        fun t ht ↦ (hright t ht x).1)
      isClosed_Icc isClosed_Icc
  have hG_cont : ∀ x, ContinuousOn (fun t ↦ G_next t x) (Icc 0 b) := fun x ↦ by
    rw [hunion]
    exact ((hS.continuousOn_G x).congr fun t ht ↦ (hleft t ht x).2).union_of_isClosed
      (((continuous_boundedTimeFieldExtend hp.a_lt_b.le w.1.2 x).continuousOn).congr
        fun t ht ↦ (hright t ht x).2)
      isClosed_Icc isClosed_Icc
  have hF_meas : ∀ t ∈ Icc 0 b, Measurable (F_next t) := fun t ht ↦ by
    by_cases htT : t ≤ T_hor
    · have hcongr : F_next t = F t := funext fun x ↦ (hleft t ⟨ht.1, htT⟩ x).1
      rw [hcongr]; exact hS.measurable_F t ⟨ht.1, htT⟩
    · have htR : t ∈ Icc T_hor b := ⟨(not_le.mp htT).le, ht.2⟩
      have hcongr : F_next t = fun x ↦ w.1.1 x ⟨t, htR⟩ := funext fun x ↦ by
        rw [(hright t htR x).1, boundedTimeFieldExtend_of_mem hp.a_lt_b.le w.1.1 htR x]
      rw [hcongr]; exact hw_mem.2.2.2.1 ⟨t, htR⟩
  have hG_meas : ∀ t ∈ Icc 0 b, Measurable (G_next t) := fun t ht ↦ by
    by_cases htT : t ≤ T_hor
    · have hcongr : G_next t = G t := funext fun x ↦ (hleft t ⟨ht.1, htT⟩ x).2
      rw [hcongr]; exact hS.measurable_G t ⟨ht.1, htT⟩
    · have htR : t ∈ Icc T_hor b := ⟨(not_le.mp htT).le, ht.2⟩
      have hcongr : G_next t = fun x ↦ w.1.2 x ⟨t, htR⟩ := funext fun x ↦ by
        rw [(hright t htR x).2, boundedTimeFieldExtend_of_mem hp.a_lt_b.le w.1.2 htR x]
      rw [hcongr]; exact hw_mem.2.2.2.2 ⟨t, htR⟩
  have hG_anti : ∀ x, AntitoneOn (fun t ↦ G_next t x) (Icc 0 b) := fun x t1 ht1 t2 ht2 hle ↦ by
    dsimp only
    by_cases ht2T : t2 ≤ T_hor
    · rw [(hleft t1 ⟨ht1.1, hle.trans ht2T⟩ x).2, (hleft t2 ⟨ht2.1, ht2T⟩ x).2]
      exact hS.antitoneOn_G x ⟨ht1.1, hle.trans ht2T⟩ ⟨ht2.1, ht2T⟩ hle
    · have ht2R : t2 ∈ Icc T_hor b := ⟨(not_le.mp ht2T).le, ht2.2⟩
      by_cases ht1T : t1 ≤ T_hor
      · rw [(hleft t1 ⟨ht1.1, ht1T⟩ x).2, (hright t2 ht2R x).2,
          boundedTimeFieldExtend_of_mem hp.a_lt_b.le w.1.2 ht2R x]
        have h1 : w.1.2 x ⟨t2, ht2R⟩ ≤ G T_hor x := (hw_mem.1 ⟨t2, ht2R⟩ x).2
        have h2 : G T_hor x ≤ G t1 x :=
          hS.antitoneOn_G x ⟨ht1.1, ht1T⟩ hT_left_mem ht1T
        exact h1.trans h2
      · have ht1R : t1 ∈ Icc T_hor b := ⟨(not_le.mp ht1T).le, ht1.2⟩
        rw [(hright t1 ht1R x).2, (hright t2 ht2R x).2,
          boundedTimeFieldExtend_of_mem hp.a_lt_b.le w.1.2 ht1R x,
          boundedTimeFieldExtend_of_mem hp.a_lt_b.le w.1.2 ht2R x]
        exact hw_mem.2.1 x hle
  have hF_bdd : ∀ t ∈ Icc 0 b, ∀ x, 0 ≤ F_next t x ∧ F_next t x ≤ M x := fun t ht x ↦ by
    by_cases htT : t ≤ T_hor
    · rw [(hleft t ⟨ht.1, htT⟩ x).1]; exact hS.bounds_F t ⟨ht.1, htT⟩ x
    · have htR : t ∈ Icc T_hor b := ⟨(not_le.mp htT).le, ht.2⟩
      rw [(hright t htR x).1, boundedTimeFieldExtend_of_mem hp.a_lt_b.le w.1.1 htR x]
      exact hw_mem.2.2.1 ⟨t, htR⟩ x
  have hG_bdd : ∀ t ∈ Icc 0 b, ∀ x, 0 ≤ G_next t x ∧ G_next t x ≤ M x := fun t ht x ↦ by
    by_cases htT : t ≤ T_hor
    · rw [(hleft t ⟨ht.1, htT⟩ x).2]; exact hS.bounds_G t ⟨ht.1, htT⟩ x
    · have htR : t ∈ Icc T_hor b := ⟨(not_le.mp htT).le, ht.2⟩
      rw [(hright t htR x).2, boundedTimeFieldExtend_of_mem hp.a_lt_b.le w.1.2 htR x]
      obtain ⟨h1, h2⟩ := hw_mem.1 ⟨t, htR⟩ x
      exact ⟨h1, h2.trans (hS.bounds_G T_hor hT_left_mem x).2⟩
  have h0_mem : (0 : ℝ) ∈ Icc 0 T_hor := ⟨le_rfl, hT⟩
  have hF0 : ∀ x, F_next 0 x = psiF0 x := fun x ↦ by
    rw [(hleft 0 h0_mem x).1]; exact hS.init_F x
  have hG0 : ∀ x, G_next 0 x = psiG0 x := fun x ↦ by
    rw [(hleft 0 h0_mem x).2]; exact hS.init_G x
  have hS_next : IsMemoryAdmissibleOn M psiF0 psiG0 b F_next G_next :=
    ⟨hF_cont, hG_cont, hF_meas, hG_meas, hG_anti, hF_bdd, hG_bdd, hF0, hG0,
      fun x ↦ by rw [hF0 x, hG0 x]; exact hg.init_sum x⟩
  have hflux_left : ∀ tau ∈ Icc 0 T_hor, ∀ x,
      fireSpreadingFlux μ G_next W F_next tau x = fireSpreadingFlux μ G W F tau x := by
    intro tau htau x
    rw [fireSpreadingFlux_def, fireSpreadingFlux_def]
    congr 1; ext y
    rw [(hleft tau htau x).2, (hleft tau htau y).1]
  have hflux_right : ∀ tau ∈ Icc T_hor b, ∀ x,
      fireSpreadingFlux μ G_next W F_next tau x =
        fireSpreadingFlux μ (boundedTimeFieldExtend hp.a_lt_b.le w.1.2) W
          (boundedTimeFieldExtend hp.a_lt_b.le w.1.1) tau x := by
    intro tau htau x
    rw [fireSpreadingFlux_def, fireSpreadingFlux_def]
    congr 1; ext y
    rw [(hright tau htau x).2, (hright tau htau y).1]
  change IsMemoryAdmissibleOn M psiF0 psiG0 b F_next G_next ∧
    IsMemoryIntegralSolutionOn μ W pi psiF0 psiG0 b F_next G_next
  refine ⟨hS_next, ⟨hF0, hG0, fun t ht x ↦ ?_, fun t ht x ↦ ?_⟩⟩
  · by_cases htT : t ≤ T_hor
    · rw [(hleft t ⟨ht.1, htT⟩ x).1, hF0 x, memorySurvivingIgnited_def]
      have hprev := hSol.eq_F t ⟨ht.1, htT⟩ x
      rw [hSol.init_F x, memorySurvivingIgnited_def] at hprev
      rw [hprev]
      congr 1
      refine intervalIntegral.integral_congr fun tau htau ↦ ?_
      rw [uIcc_of_le ht.1] at htau
      rw [hflux_left tau ⟨htau.1, htau.2.trans htT⟩ x]
    · have htR : t ∈ Icc T_hor b := ⟨(not_le.mp htT).le, ht.2⟩
      have hfix := (memoryWindowFixedPt_eq hp htR x).1
      rw [memoryWindowOpF_def] at hfix
      change boundedTimeFieldExtend hp.a_lt_b.le w.1.1 t x =
        continuationHistory μ W pi psiF0 T_hor F G t x +
          ∫ tau in T_hor..t,
            fireSpreadingFlux μ (boundedTimeFieldExtend hp.a_lt_b.le w.1.2) W
              (boundedTimeFieldExtend hp.a_lt_b.le w.1.1) tau x * pi (t - tau) at hfix
      rw [(hright t htR x).1, hfix, hF0 x, memorySurvivingIgnited_def]
      dsimp [continuationHistory]
      rw [add_assoc]
      congr 1
      have hpi_sub : Continuous (fun tau ↦ pi (t - tau)) :=
        hg.pi_cont.comp (continuous_const.sub continuous_id)
      have hint1 : IntervalIntegrable
          (fun tau ↦ fireSpreadingFlux μ G_next W F_next tau x * pi (t - tau)) volume 0 T_hor :=
        (intervalIntegrable_fireSpreadingFlux_on hg h0b hS_next x le_rfl hT hTb).mul_continuousOn
          hpi_sub.continuousOn
      have hint2 : IntervalIntegrable
          (fun tau ↦ fireSpreadingFlux μ G_next W F_next tau x * pi (t - tau)) volume T_hor t :=
        (intervalIntegrable_fireSpreadingFlux_on hg h0b hS_next x hT htR.1 ht.2).mul_continuousOn
          hpi_sub.continuousOn
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      congr 1
      · refine intervalIntegral.integral_congr fun tau htau ↦ ?_
        rw [uIcc_of_le hT] at htau
        rw [hflux_left tau htau x]
      · refine intervalIntegral.integral_congr fun tau htau ↦ ?_
        rw [uIcc_of_le htR.1] at htau
        rw [hflux_right tau ⟨htau.1, htau.2.trans ht.2⟩ x]
  · by_cases htT : t ≤ T_hor
    · rw [(hleft t ⟨ht.1, htT⟩ x).2, hG0 x, cumulativeIgnitedDensity_def]
      have hprev := hSol.eq_G t ⟨ht.1, htT⟩ x
      rw [hSol.init_G x, cumulativeIgnitedDensity_def] at hprev
      rw [hprev]
      congr 1
      refine intervalIntegral.integral_congr fun tau htau ↦ ?_
      rw [uIcc_of_le ht.1] at htau
      rw [hflux_left tau ⟨htau.1, htau.2.trans htT⟩ x]
    · have htR : t ∈ Icc T_hor b := ⟨(not_le.mp htT).le, ht.2⟩
      have hfix := (memoryWindowFixedPt_eq hp htR x).2
      rw [memoryWindowOpG_def] at hfix
      change boundedTimeFieldExtend hp.a_lt_b.le w.1.2 t x =
        G T_hor x -
          ∫ tau in T_hor..t,
            fireSpreadingFlux μ (boundedTimeFieldExtend hp.a_lt_b.le w.1.2) W
              (boundedTimeFieldExtend hp.a_lt_b.le w.1.1) tau x at hfix
      have hprev := hSol.eq_G T_hor hT_left_mem x
      rw [hSol.init_G x, cumulativeIgnitedDensity_def] at hprev
      rw [(hright t htR x).2, hfix, hprev, hG0 x, cumulativeIgnitedDensity_def]
      have hint1 := intervalIntegrable_fireSpreadingFlux_on hg h0b hS_next x le_rfl hT hTb
      have hint2 := intervalIntegrable_fireSpreadingFlux_on hg h0b hS_next x hT htR.1 ht.2
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      have h1_eq : (∫ tau in (0 : ℝ)..T_hor, fireSpreadingFlux μ G W F tau x) =
          ∫ tau in (0 : ℝ)..T_hor, fireSpreadingFlux μ G_next W F_next tau x := by
        refine intervalIntegral.integral_congr fun tau htau ↦ ?_
        rw [uIcc_of_le hT] at htau
        rw [hflux_left tau htau x]
      have h2_eq : (∫ tau in T_hor..t,
          fireSpreadingFlux μ (boundedTimeFieldExtend hp.a_lt_b.le w.1.2) W
            (boundedTimeFieldExtend hp.a_lt_b.le w.1.1) tau x) =
          ∫ tau in T_hor..t, fireSpreadingFlux μ G_next W F_next tau x := by
        refine intervalIntegral.integral_congr fun tau htau ↦ ?_
        rw [uIcc_of_le htR.1] at htau
        rw [hflux_right tau ⟨htau.1, htau.2.trans ht.2⟩ x]
      rw [h1_eq, h2_eq]
      ring

private noncomputable def memoryPrefixBundle {μ : Measure X} {W : ℝ → X → X → ℝ}
    {pi : ℝ → ℝ} {M : X → ℝ} {M_bar W_bar : ℝ} {psiF0 psiG0 : X → ℝ}
    (hg : MemoryGlobalAssumptions μ W pi M M_bar W_bar psiF0 psiG0) :
    (n : ℕ) →
      { fg : (ℝ → X → ℝ) × (ℝ → X → ℝ) //
        IsMemoryAdmissibleOn M psiF0 psiG0 (((n + 1 : ℕ) : ℝ) * memoryGlobalStep hg) fg.1 fg.2 ∧
        IsMemoryIntegralSolutionOn μ W pi psiF0 psiG0
          (((n + 1 : ℕ) : ℝ) * memoryGlobalStep hg) fg.1 fg.2 }
  | 0 =>
    let hp := memoryWindowAssumptionsZero hg
    let w := memoryWindowFixedPt hp
    ⟨(boundedTimeFieldExtend hp.a_lt_b.le w.1.1, boundedTimeFieldExtend hp.a_lt_b.le w.1.2), by
      have h0 : ((0 + 1 : ℕ) : ℝ) * memoryGlobalStep hg = memoryGlobalStep hg := by norm_num
      rw [h0]
      exact windowFixedPt_zero_properties hg⟩
  | n + 1 =>
    let prev := memoryPrefixBundle hg n
    let T_n : ℝ := ((n + 1 : ℕ) : ℝ) * memoryGlobalStep hg
    have hTn : 0 ≤ T_n := mul_nonneg (Nat.cast_nonneg _) (memoryGlobalStep_pos hg).le
    have hTsucc : ((n + 2 : ℕ) : ℝ) * memoryGlobalStep hg = T_n + memoryGlobalStep hg := by
      dsimp [T_n]; push_cast; ring
    let hp := memoryWindowAssumptionsStep hg T_n hTn prev.1.1 prev.1.2 prev.2.1 prev.2.2
    let w := memoryWindowFixedPt hp
    ⟨(fun t x ↦ if t ≤ T_n then prev.1.1 t x else boundedTimeFieldExtend hp.a_lt_b.le w.1.1 t x,
      fun t x ↦ if t ≤ T_n then prev.1.2 t x else boundedTimeFieldExtend hp.a_lt_b.le w.1.2 t x),
      by
        rw [hTsucc]
        exact windowFixedPt_step_glue hg hTn prev.2.1 prev.2.2⟩

/-- Firing-tree density prefix solution on $[0, (n + 1)\overline{t}]$ built by inductive
shifted Banach fixed-point continuation. -/
noncomputable def memoryPrefixF {μ : Measure X} {W : ℝ → X → X → ℝ}
    {pi : ℝ → ℝ} {M : X → ℝ} {M_bar W_bar : ℝ} {psiF0 psiG0 : X → ℝ}
    (hg : MemoryGlobalAssumptions μ W pi M M_bar W_bar psiF0 psiG0) (n : ℕ) : ℝ → X → ℝ :=
  (memoryPrefixBundle hg n).1.1

/-- Green-tree density prefix solution on $[0, (n + 1)\overline{t}]$ built by inductive
shifted Banach fixed-point continuation. -/
noncomputable def memoryPrefixG {μ : Measure X} {W : ℝ → X → X → ℝ}
    {pi : ℝ → ℝ} {M : X → ℝ} {M_bar W_bar : ℝ} {psiF0 psiG0 : X → ℝ}
    (hg : MemoryGlobalAssumptions μ W pi M M_bar W_bar psiF0 psiG0) (n : ℕ) : ℝ → X → ℝ :=
  (memoryPrefixBundle hg n).1.2

/-- Admissibility and finite-horizon integral-equation satisfaction of `(memoryPrefixF hg n,
memoryPrefixG hg n)` on $[0, (n + 1)\overline{t}]$. -/
theorem memoryPrefix_properties {μ : Measure X} {W : ℝ → X → X → ℝ}
    {pi : ℝ → ℝ} {M : X → ℝ} {M_bar W_bar : ℝ} {psiF0 psiG0 : X → ℝ}
    (hg : MemoryGlobalAssumptions μ W pi M M_bar W_bar psiF0 psiG0) (n : ℕ) :
    IsMemoryAdmissibleOn M psiF0 psiG0 (((n + 1 : ℕ) : ℝ) * memoryGlobalStep hg)
        (memoryPrefixF hg n) (memoryPrefixG hg n) ∧
      IsMemoryIntegralSolutionOn μ W pi psiF0 psiG0
        (((n + 1 : ℕ) : ℝ) * memoryGlobalStep hg) (memoryPrefixF hg n) (memoryPrefixG hg n) :=
  (memoryPrefixBundle hg n).2

/-- Prefix consistency: for any $m \le n$ and $t \in [0, (m + 1)\overline{t}]$, the $n$-th and
$m$-th prefix solutions coincide at $(t, \mathbf{x})$. -/
theorem memoryPrefix_eq_of_le {μ : Measure X} {W : ℝ → X → X → ℝ}
    {pi : ℝ → ℝ} {M : X → ℝ} {M_bar W_bar : ℝ} {psiF0 psiG0 : X → ℝ}
    (hg : MemoryGlobalAssumptions μ W pi M M_bar W_bar psiF0 psiG0)
    {m n : ℕ} (hmn : m ≤ n) {t : ℝ}
    (ht : t ∈ Icc 0 (((m + 1 : ℕ) : ℝ) * memoryGlobalStep hg)) (x : X) :
    memoryPrefixF hg n t x = memoryPrefixF hg m t x ∧
      memoryPrefixG hg n t x = memoryPrefixG hg m t x := by
  induction hmn with
  | refl => exact ⟨rfl, rfl⟩
  | @step k hmk ih =>
    have hk_le : ((m + 1 : ℕ) : ℝ) * memoryGlobalStep hg ≤
        ((k + 1 : ℕ) : ℝ) * memoryGlobalStep hg :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.add_le_add_right hmk 1))
        (memoryGlobalStep_pos hg).le
    have ht_k : t ∈ Icc 0 (((k + 1 : ℕ) : ℝ) * memoryGlobalStep hg) := ⟨ht.1, ht.2.trans hk_le⟩
    refine ⟨?_, ?_⟩
    · change (if t ≤ ((k + 1 : ℕ) : ℝ) * memoryGlobalStep hg then memoryPrefixF hg k t x else _) = _
      simp only [ht_k.2, ↓reduceIte]
      exact ih.1
    · change (if t ≤ ((k + 1 : ℕ) : ℝ) * memoryGlobalStep hg then memoryPrefixG hg k t x else _) = _
      simp only [ht_k.2, ↓reduceIte]
      exact ih.2

end InductiveContinuation

/-! ### 4. Global-in-Time Solution and Theorem 4.3 -/

section GlobalSolution

variable {X : Type*} [MeasurableSpace X]

/-- Global firing-tree density solution $\psi^F : \mathbb{R} \times X \to \mathbb{R}$ obtained by
evaluating the inductive prefix solution on the window containing $\max(t, 0)$. -/
noncomputable def memoryGlobalSolF {μ : Measure X} {W : ℝ → X → X → ℝ}
    {pi : ℝ → ℝ} {M : X → ℝ} {M_bar W_bar : ℝ} {psiF0 psiG0 : X → ℝ}
    (hg : MemoryGlobalAssumptions μ W pi M M_bar W_bar psiF0 psiG0)
    (t : ℝ) (x : X) : ℝ :=
  if 0 ≤ t then memoryPrefixF hg (Nat.floor (t / memoryGlobalStep hg)) t x else psiF0 x

/-- Global green-tree density solution $\psi^G : \mathbb{R} \times X \to \mathbb{R}$ obtained by
evaluating the inductive prefix solution on the window containing $\max(t, 0)$. -/
noncomputable def memoryGlobalSolG {μ : Measure X} {W : ℝ → X → X → ℝ}
    {pi : ℝ → ℝ} {M : X → ℝ} {M_bar W_bar : ℝ} {psiF0 psiG0 : X → ℝ}
    (hg : MemoryGlobalAssumptions μ W pi M M_bar W_bar psiF0 psiG0)
    (t : ℝ) (x : X) : ℝ :=
  if 0 ≤ t then memoryPrefixG hg (Nat.floor (t / memoryGlobalStep hg)) t x else psiG0 x

/-- Coupled global-in-time solution pair $(\psi^F, \psi^G)$ of the memory forest-fire system. -/
noncomputable def memoryGlobalSol {μ : Measure X} {W : ℝ → X → X → ℝ}
    {pi : ℝ → ℝ} {M : X → ℝ} {M_bar W_bar : ℝ} {psiF0 psiG0 : X → ℝ}
    (hg : MemoryGlobalAssumptions μ W pi M M_bar W_bar psiF0 psiG0) :
    (ℝ → X → ℝ) × (ℝ → X → ℝ) :=
  (memoryGlobalSolF hg, memoryGlobalSolG hg)

/-- First projection of `memoryGlobalSol`. -/
@[simp, grind =]
theorem memoryGlobalSol_fst {μ : Measure X} {W : ℝ → X → X → ℝ}
    {pi : ℝ → ℝ} {M : X → ℝ} {M_bar W_bar : ℝ} {psiF0 psiG0 : X → ℝ}
    (hg : MemoryGlobalAssumptions μ W pi M M_bar W_bar psiF0 psiG0) :
    (memoryGlobalSol hg).1 = memoryGlobalSolF hg := by rfl

/-- Second projection of `memoryGlobalSol`. -/
@[simp, grind =]
theorem memoryGlobalSol_snd {μ : Measure X} {W : ℝ → X → X → ℝ}
    {pi : ℝ → ℝ} {M : X → ℝ} {M_bar W_bar : ℝ} {psiF0 psiG0 : X → ℝ}
    (hg : MemoryGlobalAssumptions μ W pi M M_bar W_bar psiF0 psiG0) :
    (memoryGlobalSol hg).2 = memoryGlobalSolG hg := by rfl

private lemma mem_floor_horizon {μ : Measure X} {W : ℝ → X → X → ℝ}
    {pi : ℝ → ℝ} {M : X → ℝ} {M_bar W_bar : ℝ} {psiF0 psiG0 : X → ℝ}
    (hg : MemoryGlobalAssumptions μ W pi M M_bar W_bar psiF0 psiG0)
    {t : ℝ} (ht : 0 ≤ t) :
    t ∈ Icc 0 (((Nat.floor (t / memoryGlobalStep hg) + 1 : ℕ) : ℝ) * memoryGlobalStep hg) := by
  refine ⟨ht, ?_⟩
  have hlt : t / memoryGlobalStep hg < (Nat.floor (t / memoryGlobalStep hg) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hlt' : t < ((Nat.floor (t / memoryGlobalStep hg) : ℝ) + 1) * memoryGlobalStep hg :=
    (div_lt_iff₀ (memoryGlobalStep_pos hg)).mp hlt
  push_cast
  exact hlt'.le

/-- For any $n \in \mathbb{N}$, `memoryGlobalSolF hg` and `memoryGlobalSolG hg` agree with
`memoryPrefixF hg n` and `memoryPrefixG hg n` everywhere on $[0, (n + 1)\overline{t}]$. -/
theorem memoryGlobalSol_eq_prefix {μ : Measure X} {W : ℝ → X → X → ℝ}
    {pi : ℝ → ℝ} {M : X → ℝ} {M_bar W_bar : ℝ} {psiF0 psiG0 : X → ℝ}
    (hg : MemoryGlobalAssumptions μ W pi M M_bar W_bar psiF0 psiG0)
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 (((n + 1 : ℕ) : ℝ) * memoryGlobalStep hg)) (x : X) :
    memoryGlobalSolF hg t x = memoryPrefixF hg n t x ∧
      memoryGlobalSolG hg t x = memoryPrefixG hg n t x := by
  dsimp [memoryGlobalSolF, memoryGlobalSolG]
  simp only [ht.1, ↓reduceIte]
  set k := Nat.floor (t / memoryGlobalStep hg)
  let m := max k n
  obtain ⟨hFk, hGk⟩ := memoryPrefix_eq_of_le hg (le_max_left k n) (mem_floor_horizon hg ht.1) x
  obtain ⟨hFn, hGn⟩ := memoryPrefix_eq_of_le hg (le_max_right k n) ht x
  exact ⟨hFk.symm.trans hFn, hGk.symm.trans hGn⟩

/-- Initial values of `memoryGlobalSolF` and `memoryGlobalSolG` at $t = 0$. -/
@[simp]
theorem memoryGlobalSol_zero {μ : Measure X} {W : ℝ → X → X → ℝ}
    {pi : ℝ → ℝ} {M : X → ℝ} {M_bar W_bar : ℝ} {psiF0 psiG0 : X → ℝ}
    (hg : MemoryGlobalAssumptions μ W pi M M_bar W_bar psiF0 psiG0) (x : X) :
    memoryGlobalSolF hg 0 x = psiF0 x ∧ memoryGlobalSolG hg 0 x = psiG0 x := by
  have h0_mem : (0 : ℝ) ∈ Icc 0 (((0 + 1 : ℕ) : ℝ) * memoryGlobalStep hg) :=
    ⟨le_rfl, mul_nonneg (Nat.cast_nonneg _) (memoryGlobalStep_pos hg).le⟩
  obtain ⟨hF, hG⟩ := memoryGlobalSol_eq_prefix hg 0 h0_mem x
  rw [hF, hG]
  exact ⟨(memoryPrefix_properties hg 0).1.init_F x, (memoryPrefix_properties hg 0).1.init_G x⟩

/-- The global solution $(\psi^F, \psi^G)$ belongs to the global admissible function set $S$. -/
theorem memoryGlobalSol_admissible {μ : Measure X} {W : ℝ → X → X → ℝ}
    {pi : ℝ → ℝ} {M : X → ℝ} {M_bar W_bar : ℝ} {psiF0 psiG0 : X → ℝ}
    (hg : MemoryGlobalAssumptions μ W pi M M_bar W_bar psiF0 psiG0) :
    IsMemoryAdmissible M psiF0 psiG0 (memoryGlobalSolF hg) (memoryGlobalSolG hg) := by
  have hcover : ∀ t ≥ 0, ∃ n : ℕ,
      t ∈ Ioo (-1) (((n + 1 : ℕ) : ℝ) * memoryGlobalStep hg) := fun t ht ↦
    ⟨Nat.floor (t / memoryGlobalStep hg), by linarith,
      by
        have hlt : t / memoryGlobalStep hg < (Nat.floor (t / memoryGlobalStep hg) : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have hlt' := (div_lt_iff₀ (memoryGlobalStep_pos hg)).mp hlt
        push_cast; exact hlt'⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x t ht
    obtain ⟨n, hmem⟩ := hcover t ht
    have hnhds : Icc 0 (((n + 1 : ℕ) : ℝ) * memoryGlobalStep hg) ∈ 𝓝[Ici 0] t := by
      rw [← Ici_inter_Iic]
      exact inter_mem_nhdsWithin _ (Iic_mem_nhds hmem.2)
    have hcont_n := ((memoryPrefix_properties hg n).1.continuousOn_F x t
      ⟨ht, hmem.2.le⟩).mono_of_mem_nhdsWithin hnhds
    exact hcont_n.congr_of_eventuallyEq
      (Filter.eventually_of_mem hnhds fun s hs ↦ (memoryGlobalSol_eq_prefix hg n hs x).1)
      (memoryGlobalSol_eq_prefix hg n ⟨ht, hmem.2.le⟩ x).1
  · intro x t ht
    obtain ⟨n, hmem⟩ := hcover t ht
    have hnhds : Icc 0 (((n + 1 : ℕ) : ℝ) * memoryGlobalStep hg) ∈ 𝓝[Ici 0] t := by
      rw [← Ici_inter_Iic]
      exact inter_mem_nhdsWithin _ (Iic_mem_nhds hmem.2)
    have hcont_n := ((memoryPrefix_properties hg n).1.continuousOn_G x t
      ⟨ht, hmem.2.le⟩).mono_of_mem_nhdsWithin hnhds
    exact hcont_n.congr_of_eventuallyEq
      (Filter.eventually_of_mem hnhds fun s hs ↦ (memoryGlobalSol_eq_prefix hg n hs x).2)
      (memoryGlobalSol_eq_prefix hg n ⟨ht, hmem.2.le⟩ x).2
  · intro t ht
    let n := Nat.floor (t / memoryGlobalStep hg)
    have hmem := mem_floor_horizon hg ht
    have hcongr : memoryGlobalSolF hg t = memoryPrefixF hg n t :=
      funext fun x ↦ (memoryGlobalSol_eq_prefix hg n hmem x).1
    rw [hcongr]; exact (memoryPrefix_properties hg n).1.measurable_F t hmem
  · intro t ht
    let n := Nat.floor (t / memoryGlobalStep hg)
    have hmem := mem_floor_horizon hg ht
    have hcongr : memoryGlobalSolG hg t = memoryPrefixG hg n t :=
      funext fun x ↦ (memoryGlobalSol_eq_prefix hg n hmem x).2
    rw [hcongr]; exact (memoryPrefix_properties hg n).1.measurable_G t hmem
  · intro x t1 ht1 t2 ht2 hle
    dsimp only
    let n := Nat.floor (t2 / memoryGlobalStep hg)
    have hmem2 := mem_floor_horizon hg ht2
    have hmem1 : t1 ∈ Icc 0 (((n + 1 : ℕ) : ℝ) * memoryGlobalStep hg) := ⟨ht1, hle.trans hmem2.2⟩
    rw [(memoryGlobalSol_eq_prefix hg n hmem2 x).2, (memoryGlobalSol_eq_prefix hg n hmem1 x).2]
    exact (memoryPrefix_properties hg n).1.antitoneOn_G x hmem1 hmem2 hle
  · intro t ht x
    let n := Nat.floor (t / memoryGlobalStep hg)
    have hmem := mem_floor_horizon hg ht
    rw [(memoryGlobalSol_eq_prefix hg n hmem x).1]
    exact (memoryPrefix_properties hg n).1.bounds_F t hmem x
  · intro t ht x
    let n := Nat.floor (t / memoryGlobalStep hg)
    have hmem := mem_floor_horizon hg ht
    rw [(memoryGlobalSol_eq_prefix hg n hmem x).2]
    exact (memoryPrefix_properties hg n).1.bounds_G t hmem x
  · exact fun x ↦ (memoryGlobalSol_zero hg x).1
  · exact fun x ↦ (memoryGlobalSol_zero hg x).2
  · exact fun x ↦ by
      rw [(memoryGlobalSol_zero hg x).1, (memoryGlobalSol_zero hg x).2]
      exact hg.init_sum x

/-- The global solution $(\psi^F, \psi^G)$ satisfies the nonlinear memory integral equations on
all of $[0, \infty) \times X$. -/
theorem memoryGlobalSol_isSolution {μ : Measure X} {W : ℝ → X → X → ℝ}
    {pi : ℝ → ℝ} {M : X → ℝ} {M_bar W_bar : ℝ} {psiF0 psiG0 : X → ℝ}
    (hg : MemoryGlobalAssumptions μ W pi M M_bar W_bar psiF0 psiG0) :
    IsMemoryIntegralSolution μ W pi psiF0 psiG0 (memoryGlobalSolF hg) (memoryGlobalSolG hg) := by
  refine ⟨fun x ↦ (memoryGlobalSol_zero hg x).1, fun x ↦ (memoryGlobalSol_zero hg x).2,
    fun t ht x ↦ ?_, fun t ht x ↦ ?_⟩
  · let n := Nat.floor (t / memoryGlobalStep hg)
    have hmem := mem_floor_horizon hg ht
    have hprev := (memoryPrefix_properties hg n).2.eq_F t hmem x
    rw [(memoryGlobalSol_eq_prefix hg n hmem x).1, (memoryGlobalSol_zero hg x).1,
      ← (memoryPrefix_properties hg n).1.init_F x, hprev,
      memorySurvivingIgnited_def, memorySurvivingIgnited_def]
    congr 1
    refine intervalIntegral.integral_congr fun tau htau ↦ ?_
    rw [uIcc_of_le ht] at htau
    have htau_mem : tau ∈ Icc 0 (((n + 1 : ℕ) : ℝ) * memoryGlobalStep hg) :=
      ⟨htau.1, htau.2.trans hmem.2⟩
    congr 1
    rw [fireSpreadingFlux_def, fireSpreadingFlux_def]
    congr 1; ext y
    rw [(memoryGlobalSol_eq_prefix hg n htau_mem x).2,
      (memoryGlobalSol_eq_prefix hg n htau_mem y).1]
  · let n := Nat.floor (t / memoryGlobalStep hg)
    have hmem := mem_floor_horizon hg ht
    have hprev := (memoryPrefix_properties hg n).2.eq_G t hmem x
    rw [(memoryGlobalSol_eq_prefix hg n hmem x).2, (memoryGlobalSol_zero hg x).2,
      ← (memoryPrefix_properties hg n).1.init_G x, hprev,
      cumulativeIgnitedDensity_def, cumulativeIgnitedDensity_def]
    congr 1
    refine intervalIntegral.integral_congr fun tau htau ↦ ?_
    rw [uIcc_of_le ht] at htau
    have htau_mem : tau ∈ Icc 0 (((n + 1 : ℕ) : ℝ) * memoryGlobalStep hg) :=
      ⟨htau.1, htau.2.trans hmem.2⟩
    rw [fireSpreadingFlux_def, fireSpreadingFlux_def]
    congr 1; ext y
    rw [(memoryGlobalSol_eq_prefix hg n htau_mem x).2,
      (memoryGlobalSol_eq_prefix hg n htau_mem y).1]

/-- The global solution $(\psi^F, \psi^G)$ is a fixed point of the cutoff memory operator
$\mathcal{T}$ on $[0, \infty) \times X$. -/
theorem memoryGlobalSol_isFixedPt_memoryOperatorT {μ : Measure X} {W : ℝ → X → X → ℝ}
    {pi : ℝ → ℝ} {M : X → ℝ} {M_bar W_bar : ℝ} {psiF0 psiG0 : X → ℝ}
    (hg : MemoryGlobalAssumptions μ W pi M M_bar W_bar psiF0 psiG0) :
    ∀ t ≥ 0, ∀ x,
      memoryOperatorTF μ W pi (memoryGlobalSolF hg) (memoryGlobalSolG hg) t x =
        memoryGlobalSolF hg t x ∧
      memoryOperatorTG μ W (memoryGlobalSolF hg) (memoryGlobalSolG hg) t x =
        memoryGlobalSolG hg t x := by
  have : IsFiniteMeasure μ := hg.isFiniteMeasure
  have hS := memoryGlobalSol_admissible hg
  have ha_int : ∀ x, ∀ s ≥ 0, IntervalIntegrable
      (fun tau ↦ fireSpreadingFlux μ (memoryGlobalSolG hg) W (memoryGlobalSolF hg) tau x)
      volume 0 s :=
    fun x _ hs ↦ intervalIntegrable_fireSpreadingFlux_of_admissible hS hg.M_le
      hg.W_bounds hg.W_meas x hs
  exact (isMemoryIntegralSolution_iff_isFixedPt_memoryOperatorT hS
    (fun t ht x y ↦ (hg.W_bounds t ht x y).1) ha_int hg.pi_cont).mp
    (memoryGlobalSol_isSolution hg)

private lemma sol_eq_prefix_of_admissible {μ : Measure X} {W : ℝ → X → X → ℝ}
    {pi : ℝ → ℝ} {M : X → ℝ} {M_bar W_bar : ℝ} {psiF0 psiG0 : X → ℝ}
    (hg : MemoryGlobalAssumptions μ W pi M M_bar W_bar psiF0 psiG0)
    {psiF psiG : ℝ → X → ℝ}
    (hS : IsMemoryAdmissible M psiF0 psiG0 psiF psiG)
    (hSol : IsMemoryIntegralSolution μ W pi psiF0 psiG0 psiF psiG)
    (n : ℕ) :
    ∀ t ∈ Icc 0 (((n + 1 : ℕ) : ℝ) * memoryGlobalStep hg), ∀ x,
      psiF t x = memoryPrefixF hg n t x ∧ psiG t x = memoryPrefixG hg n t x := by
  have : IsFiniteMeasure μ := hg.isFiniteMeasure
  induction n with
  | zero =>
    let hp := memoryWindowAssumptionsZero hg
    have hF_bdd : ∀ t ∈ Icc 0 (memoryGlobalStep hg), ∀ x, |psiF t x| ≤ M_bar := fun t ht x ↦ by
      rw [abs_of_nonneg (hS.bounds_F t ht.1 x).1]
      exact (hS.bounds_F t ht.1 x).2.trans (hg.M_le x)
    have hG_bdd : ∀ t ∈ Icc 0 (memoryGlobalStep hg), ∀ x, |psiG t x| ≤ M_bar := fun t ht x ↦ by
      rw [abs_of_nonneg (hS.bounds_G t ht.1 x).1]
      exact (hS.bounds_G t ht.1 x).2.trans (hg.M_le x)
    let uF := boundedTimeFieldMk psiF
      (fun x ↦ (hS.continuousOn_F x).mono Icc_subset_Ici_self) M_bar hF_bdd
    let uG := boundedTimeFieldMk psiG
      (fun x ↦ (hS.continuousOn_G x).mono Icc_subset_Ici_self) M_bar hG_bdd
    have hu_mem : (uF, uG) ∈ memoryWindowInvariantSet 0 (memoryGlobalStep hg) M psiG0 := by
      refine (mem_memoryWindowInvariantSet_iff 0 (memoryGlobalStep hg) M psiG0 (uF, uG)).mpr
        ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro t x
        dsimp [uG]
        exact ⟨(hS.bounds_G t t.2.1 x).1, hS.init_G x ▸ hS.psiG_le_zero t.2.1 x⟩
      · intro x t1 t2 hle
        dsimp [uG]
        exact hS.antitoneOn_G x t1.2.1 t2.2.1 hle
      · intro t x
        dsimp [uF]
        exact hS.bounds_F t t.2.1 x
      · intro t
        have hcongr : (fun x ↦ uF x t) = psiF t := funext fun x ↦ boundedTimeFieldMk_apply ..
        rw [hcongr]; exact hS.measurable_F t t.2.1
      · intro t
        have hcongr : (fun x ↦ uG x t) = psiG t := funext fun x ↦ boundedTimeFieldMk_apply ..
        rw [hcongr]; exact hS.measurable_G t t.2.1
    have hext_F : ∀ t ∈ Icc 0 (memoryGlobalStep hg), ∀ x,
        boundedTimeFieldExtend hp.a_lt_b.le uF t x = psiF t x := fun t ht x ↦ by
      rw [boundedTimeFieldExtend_of_mem hp.a_lt_b.le uF ht x]
      exact boundedTimeFieldMk_apply psiF _ M_bar hF_bdd x ⟨t, ht⟩
    have hext_G : ∀ t ∈ Icc 0 (memoryGlobalStep hg), ∀ x,
        boundedTimeFieldExtend hp.a_lt_b.le uG t x = psiG t x := fun t ht x ↦ by
      rw [boundedTimeFieldExtend_of_mem hp.a_lt_b.le uG ht x]
      exact boundedTimeFieldMk_apply psiG _ M_bar hG_bdd x ⟨t, ht⟩
    have hfix : IsFixedPt (memoryWindowMap hp) ⟨(uF, uG), hu_mem⟩ := by
      refine Subtype.ext (Prod.ext ?_ ?_)
      · ext x t
        rw [memoryWindowMap_fst_apply, memoryWindowOpF_def, boundedTimeFieldMk_apply]
        have heq := hSol.eq_F t t.2.1 x
        rw [hSol.init_F x, memorySurvivingIgnited_def] at heq
        rw [heq]
        congr 1
        refine intervalIntegral.integral_congr fun tau htau ↦ ?_
        rw [uIcc_of_le t.2.1] at htau
        have htau_mem : tau ∈ Icc 0 (memoryGlobalStep hg) := ⟨htau.1, htau.2.trans t.2.2⟩
        congr 1
        rw [fireSpreadingFlux_def, fireSpreadingFlux_def]
        congr 1; ext y
        rw [hext_G tau htau_mem x, hext_F tau htau_mem y]
      · ext x t
        rw [memoryWindowMap_snd_apply, memoryWindowOpG_def, boundedTimeFieldMk_apply]
        have heq := hSol.eq_G t t.2.1 x
        rw [hSol.init_G x, cumulativeIgnitedDensity_def] at heq
        rw [heq]
        congr 1
        refine intervalIntegral.integral_congr fun tau htau ↦ ?_
        rw [uIcc_of_le t.2.1] at htau
        have htau_mem : tau ∈ Icc 0 (memoryGlobalStep hg) := ⟨htau.1, htau.2.trans t.2.2⟩
        rw [fireSpreadingFlux_def, fireSpreadingFlux_def]
        congr 1; ext y
        rw [hext_G tau htau_mem x, hext_F tau htau_mem y]
    have huniq := congr_arg Subtype.val (memoryWindowFixedPt_unique hp hfix)
    intro t ht x
    have h0 : ((0 + 1 : ℕ) : ℝ) * memoryGlobalStep hg = memoryGlobalStep hg := by norm_num
    have ht0 : t ∈ Icc 0 (memoryGlobalStep hg) := h0 ▸ ht
    have huF_eq : uF = (memoryWindowFixedPt hp).1.1 := congr_arg Prod.fst huniq
    have huG_eq : uG = (memoryWindowFixedPt hp).1.2 := congr_arg Prod.snd huniq
    refine ⟨?_, ?_⟩
    · change psiF t x = boundedTimeFieldExtend hp.a_lt_b.le (memoryWindowFixedPt hp).1.1 t x
      rw [← huF_eq, hext_F t ht0 x]
    · change psiG t x = boundedTimeFieldExtend hp.a_lt_b.le (memoryWindowFixedPt hp).1.2 t x
      rw [← huG_eq, hext_G t ht0 x]
  | succ k ih =>
    let T_k : ℝ := ((k + 1 : ℕ) : ℝ) * memoryGlobalStep hg
    let b : ℝ := T_k + memoryGlobalStep hg
    have hTk : 0 ≤ T_k := mul_nonneg (Nat.cast_nonneg _) (memoryGlobalStep_pos hg).le
    have hTb : T_k ≤ b := le_add_of_nonneg_right (memoryGlobalStep_pos hg).le
    have hTsucc : ((k + 2 : ℕ) : ℝ) * memoryGlobalStep hg = b := by
      dsimp [b, T_k]; push_cast; ring
    have hS_k := (memoryPrefix_properties hg k).1
    have hSol_k := (memoryPrefix_properties hg k).2
    let hp := memoryWindowAssumptionsStep hg T_k hTk
      (memoryPrefixF hg k) (memoryPrefixG hg k) hS_k hSol_k
    have hF_bdd : ∀ t ∈ Icc T_k b, ∀ x, |psiF t x| ≤ M_bar := fun t ht x ↦ by
      rw [abs_of_nonneg (hS.bounds_F t (hTk.trans ht.1) x).1]
      exact (hS.bounds_F t (hTk.trans ht.1) x).2.trans (hg.M_le x)
    have hG_bdd : ∀ t ∈ Icc T_k b, ∀ x, |psiG t x| ≤ M_bar := fun t ht x ↦ by
      rw [abs_of_nonneg (hS.bounds_G t (hTk.trans ht.1) x).1]
      exact (hS.bounds_G t (hTk.trans ht.1) x).2.trans (hg.M_le x)
    let uF := boundedTimeFieldMk psiF
      (fun x ↦ (hS.continuousOn_F x).mono fun _ hx ↦ hTk.trans hx.1) M_bar hF_bdd
    let uG := boundedTimeFieldMk psiG
      (fun x ↦ (hS.continuousOn_G x).mono fun _ hx ↦ hTk.trans hx.1) M_bar hG_bdd
    have hTk_mem : T_k ∈ Icc 0 T_k := ⟨hTk, le_rfl⟩
    have hG_Tk : ∀ x, psiG T_k x = memoryPrefixG hg k T_k x :=
      fun x ↦ (ih T_k hTk_mem x).2
    have hu_mem : (uF, uG) ∈ memoryWindowInvariantSet T_k b M (memoryPrefixG hg k T_k) := by
      refine (mem_memoryWindowInvariantSet_iff T_k b M (memoryPrefixG hg k T_k) (uF, uG)).mpr
        ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro t x
        dsimp [uG]
        rw [← hG_Tk x]
        exact ⟨(hS.bounds_G t (hTk.trans t.2.1) x).1,
          hS.antitoneOn_G x hTk (hTk.trans t.2.1) t.2.1⟩
      · intro x t1 t2 hle
        dsimp [uG]
        exact hS.antitoneOn_G x (hTk.trans t1.2.1) (hTk.trans t2.2.1) hle
      · intro t x
        dsimp [uF]
        exact hS.bounds_F t (hTk.trans t.2.1) x
      · intro t
        have hcongr : (fun x ↦ uF x t) = psiF t := funext fun x ↦ boundedTimeFieldMk_apply ..
        rw [hcongr]; exact hS.measurable_F t (hTk.trans t.2.1)
      · intro t
        have hcongr : (fun x ↦ uG x t) = psiG t := funext fun x ↦ boundedTimeFieldMk_apply ..
        rw [hcongr]; exact hS.measurable_G t (hTk.trans t.2.1)
    have hext_F : ∀ t ∈ Icc T_k b, ∀ x,
        boundedTimeFieldExtend hp.a_lt_b.le uF t x = psiF t x := fun t ht x ↦ by
      rw [boundedTimeFieldExtend_of_mem hp.a_lt_b.le uF ht x]
      exact boundedTimeFieldMk_apply psiF _ M_bar hF_bdd x ⟨t, ht⟩
    have hext_G : ∀ t ∈ Icc T_k b, ∀ x,
        boundedTimeFieldExtend hp.a_lt_b.le uG t x = psiG t x := fun t ht x ↦ by
      rw [boundedTimeFieldExtend_of_mem hp.a_lt_b.le uG ht x]
      exact boundedTimeFieldMk_apply psiG _ M_bar hG_bdd x ⟨t, ht⟩
    have ha_int : ∀ x, ∀ s ≥ 0,
        IntervalIntegrable (fun tau ↦ fireSpreadingFlux μ psiG W psiF tau x) volume 0 s :=
      fun x _ hs ↦ intervalIntegrable_fireSpreadingFlux_of_admissible hS hg.M_le
        hg.W_bounds hg.W_meas x hs
    have hflux_ih : ∀ tau ∈ Icc 0 T_k, ∀ x,
        fireSpreadingFlux μ psiG W psiF tau x =
          fireSpreadingFlux μ (memoryPrefixG hg k) W (memoryPrefixF hg k) tau x := by
      intro tau htau x
      rw [fireSpreadingFlux_def, fireSpreadingFlux_def]
      congr 1; ext y
      rw [(ih tau htau x).2, (ih tau htau y).1]
    have hfix : IsFixedPt (memoryWindowMap hp) ⟨(uF, uG), hu_mem⟩ := by
      refine Subtype.ext (Prod.ext ?_ ?_)
      · ext x t
        rw [memoryWindowMap_fst_apply, memoryWindowOpF_def, boundedTimeFieldMk_apply]
        dsimp [continuationHistory]
        have heq := hSol.eq_F t (hTk.trans t.2.1) x
        rw [hSol.init_F x, memorySurvivingIgnited_def] at heq
        have hpi_sub : Continuous (fun tau ↦ pi (t - tau)) :=
          hg.pi_cont.comp (continuous_const.sub continuous_id)
        have hint1 : IntervalIntegrable
            (fun tau ↦ fireSpreadingFlux μ psiG W psiF tau x * pi (t - tau)) volume 0 T_k :=
          (ha_int x T_k hTk).mul_continuousOn hpi_sub.continuousOn
        have hint2 : IntervalIntegrable
            (fun tau ↦ fireSpreadingFlux μ psiG W psiF tau x * pi (t - tau)) volume T_k t :=
          ((ha_int x t (hTk.trans t.2.1)).mono_set (by
            rw [uIcc_of_le t.2.1, uIcc_of_le (hTk.trans t.2.1)]
            exact Icc_subset_Icc hTk le_rfl)).mul_continuousOn hpi_sub.continuousOn
        rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, ← add_assoc] at heq
        rw [heq]
        congr 1
        · congr 1
          refine intervalIntegral.integral_congr fun tau htau ↦ ?_
          rw [uIcc_of_le hTk] at htau
          rw [hflux_ih tau htau x]
        · refine intervalIntegral.integral_congr fun tau htau ↦ ?_
          rw [uIcc_of_le t.2.1] at htau
          have htau_mem : tau ∈ Icc T_k b := ⟨htau.1, htau.2.trans t.2.2⟩
          congr 1
          rw [fireSpreadingFlux_def, fireSpreadingFlux_def]
          congr 1; ext y
          rw [hext_G tau htau_mem x, hext_F tau htau_mem y]
      · ext x t
        rw [memoryWindowMap_snd_apply, memoryWindowOpG_def, boundedTimeFieldMk_apply]
        have heq := hSol.eq_G t (hTk.trans t.2.1) x
        rw [hSol.init_G x, cumulativeIgnitedDensity_def] at heq
        have heq_Tk := hSol.eq_G T_k hTk x
        rw [hSol.init_G x, cumulativeIgnitedDensity_def, hG_Tk x] at heq_Tk
        have hint1 := ha_int x T_k hTk
        have hint2 : IntervalIntegrable
            (fun tau ↦ fireSpreadingFlux μ psiG W psiF tau x) volume T_k t :=
          (ha_int x t (hTk.trans t.2.1)).mono_set (by
            rw [uIcc_of_le t.2.1, uIcc_of_le (hTk.trans t.2.1)]
            exact Icc_subset_Icc hTk le_rfl)
        rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2] at heq
        have h2_eq : (∫ tau in T_k..t, fireSpreadingFlux μ psiG W psiF tau x) =
            ∫ tau in T_k..t,
              fireSpreadingFlux μ (boundedTimeFieldExtend hp.a_lt_b.le uG) W
                (boundedTimeFieldExtend hp.a_lt_b.le uF) tau x := by
          refine intervalIntegral.integral_congr fun tau htau ↦ ?_
          rw [uIcc_of_le t.2.1] at htau
          have htau_mem : tau ∈ Icc T_k b := ⟨htau.1, htau.2.trans t.2.2⟩
          rw [fireSpreadingFlux_def, fireSpreadingFlux_def]
          congr 1; ext y
          rw [hext_G tau htau_mem x, hext_F tau htau_mem y]
        linarith
    have huniq := congr_arg Subtype.val (memoryWindowFixedPt_unique hp hfix)
    have huF_eq : uF = (memoryWindowFixedPt hp).1.1 := congr_arg Prod.fst huniq
    have huG_eq : uG = (memoryWindowFixedPt hp).1.2 := congr_arg Prod.snd huniq
    intro t ht x
    rw [hTsucc] at ht
    by_cases htTk : t ≤ T_k
    · refine ⟨?_, ?_⟩
      · change psiF t x = if t ≤ T_k then memoryPrefixF hg k t x else _
        simp only [htTk, ↓reduceIte]
        exact (ih t ⟨ht.1, htTk⟩ x).1
      · change psiG t x = if t ≤ T_k then memoryPrefixG hg k t x else _
        simp only [htTk, ↓reduceIte]
        exact (ih t ⟨ht.1, htTk⟩ x).2
    · have htR : t ∈ Icc T_k b := ⟨(not_le.mp htTk).le, ht.2⟩
      refine ⟨?_, ?_⟩
      · change psiF t x =
          if t ≤ T_k then memoryPrefixF hg k t x else
            boundedTimeFieldExtend hp.a_lt_b.le (memoryWindowFixedPt hp).1.1 t x
        simp only [htTk, ↓reduceIte]
        rw [← huF_eq, hext_F t htR x]
      · change psiG t x =
          if t ≤ T_k then memoryPrefixG hg k t x else
            boundedTimeFieldExtend hp.a_lt_b.le (memoryWindowFixedPt hp).1.2 t x
        simp only [htTk, ↓reduceIte]
        rw [← huG_eq, hext_G t htR x]

/-- Global uniqueness in $S$: every admissible global solution $(\psi^F, \psi^G) \in S$ of the
nonlinear memory integral system agrees with `(memoryGlobalSolF hg, memoryGlobalSolG hg)` for
all $t \ge 0$ and $\mathbf{x} \in X$. -/
theorem memoryGlobalSol_unique {μ : Measure X} {W : ℝ → X → X → ℝ}
    {pi : ℝ → ℝ} {M : X → ℝ} {M_bar W_bar : ℝ} {psiF0 psiG0 : X → ℝ}
    (hg : MemoryGlobalAssumptions μ W pi M M_bar W_bar psiF0 psiG0)
    {psiF psiG : ℝ → X → ℝ}
    (hS : IsMemoryAdmissible M psiF0 psiG0 psiF psiG)
    (hSol : IsMemoryIntegralSolution μ W pi psiF0 psiG0 psiF psiG)
    {t : ℝ} (ht : 0 ≤ t) (x : X) :
    psiF t x = memoryGlobalSolF hg t x ∧ psiG t x = memoryGlobalSolG hg t x := by
  let n := Nat.floor (t / memoryGlobalStep hg)
  have hmem := mem_floor_horizon hg ht
  obtain ⟨hF1, hG1⟩ := sol_eq_prefix_of_admissible hg hS hSol n t hmem x
  obtain ⟨hF2, hG2⟩ := memoryGlobalSol_eq_prefix hg n hmem x
  exact ⟨hF1.trans hF2.symm, hG1.trans hG2.symm⟩

/-- Global existence and uniqueness for the nonlinear memory forest-fire model: under
`MemoryGlobalAssumptions`, there exists a global-in-time solution $(\psi^F, \psi^G) \in S$
satisfying the memory integral system on $[0, \infty) \times X$, and any two global solutions in
$S$ coincide everywhere on $[0, \infty) \times X$. -/
theorem memory_global_solution_existsUnique {μ : Measure X} {W : ℝ → X → X → ℝ}
    {pi : ℝ → ℝ} {M : X → ℝ} {M_bar W_bar : ℝ} {psiF0 psiG0 : X → ℝ}
    (hg : MemoryGlobalAssumptions μ W pi M M_bar W_bar psiF0 psiG0) :
    ∃ psi : (ℝ → X → ℝ) × (ℝ → X → ℝ),
      psi ∈ memoryAdmissibleSet M psiF0 psiG0 ∧
      IsMemoryIntegralSolution μ W pi psiF0 psiG0 psi.1 psi.2 ∧
      ∀ phi : (ℝ → X → ℝ) × (ℝ → X → ℝ),
        phi ∈ memoryAdmissibleSet M psiF0 psiG0 →
        IsMemoryIntegralSolution μ W pi psiF0 psiG0 phi.1 phi.2 →
        ∀ t ≥ 0, ∀ x, phi.1 t x = psi.1 t x ∧ phi.2 t x = psi.2 t x := by
  refine ⟨memoryGlobalSol hg,
    (mem_memoryAdmissibleSet_iff M psiF0 psiG0 (memoryGlobalSol hg)).mpr
      (memoryGlobalSol_admissible hg),
    memoryGlobalSol_isSolution hg, ?_⟩
  intro phi hphi_S hphi_sol t ht x
  exact memoryGlobalSol_unique hg
    ((mem_memoryAdmissibleSet_iff M psiF0 psiG0 phi).mp hphi_S) hphi_sol ht x

/-- Global existence and uniqueness stated directly for any initial datum belonging to the
admissible set $S$: if $(\mathrm{init}^F, \mathrm{init}^G) \in S$ defines the initial data
$(\psi^F_0, \psi^G_0) = (\mathrm{init}^F(0, \cdot), \mathrm{init}^G(0, \cdot))$, then the
nonlinear memory forest-fire system admits a global solution $(\psi^F, \psi^G) \in S$ with
initial data $(\psi^F_0, \psi^G_0)$, unique on $[0, \infty) \times X$. -/
theorem memory_global_solution_existsUnique_of_admissible_init {μ : Measure X}
    {W : ℝ → X → X → ℝ} {pi : ℝ → ℝ} {M : X → ℝ} {M_bar W_bar : ℝ}
    {psiF0 psiG0 : X → ℝ} {init : (ℝ → X → ℝ) × (ℝ → X → ℝ)}
    (hinit : init ∈ memoryAdmissibleSet M psiF0 psiG0)
    (hM_bar_nn : 0 ≤ M_bar) (hW_bar_nn : 0 ≤ W_bar) (huniv : μ Set.univ ≠ ⊤)
    (hM_nonneg : ∀ x, 0 ≤ M x) (hM_le : ∀ x, M x ≤ M_bar) (hM_meas : Measurable M)
    (hW_bounds : ∀ t ≥ 0, ∀ x y, 0 ≤ W t x y ∧ W t x y ≤ W_bar)
    (hW_meas : Measurable (fun p : ℝ × X × X ↦ W p.1 p.2.1 p.2.2))
    (hpi_cont : Continuous pi) (hpi_zero : pi 0 = 1)
    (hpi_bounds : ∀ s ≥ 0, 0 ≤ pi s ∧ pi s ≤ 1) :
    ∃ psi : (ℝ → X → ℝ) × (ℝ → X → ℝ),
      psi ∈ memoryAdmissibleSet M psiF0 psiG0 ∧
      IsMemoryIntegralSolution μ W pi psiF0 psiG0 psi.1 psi.2 ∧
      ∀ phi : (ℝ → X → ℝ) × (ℝ → X → ℝ),
        phi ∈ memoryAdmissibleSet M psiF0 psiG0 →
        IsMemoryIntegralSolution μ W pi psiF0 psiG0 phi.1 phi.2 →
        ∀ t ≥ 0, ∀ x, phi.1 t x = psi.1 t x ∧ phi.2 t x = psi.2 t x := by
  have hadm := (mem_memoryAdmissibleSet_iff M psiF0 psiG0 init).mp hinit
  have hg : MemoryGlobalAssumptions μ W pi M M_bar W_bar psiF0 psiG0 :=
    { M_bar_nonneg := hM_bar_nn
      W_bar_nonneg := hW_bar_nn
      univ_ne_top := huniv
      M_nonneg := hM_nonneg
      M_le := hM_le
      M_meas := hM_meas
      psiF0_nonneg := fun x ↦ hadm.init_F x ▸ (hadm.bounds_F 0 le_rfl x).1
      psiG0_nonneg := fun x ↦ hadm.init_G x ▸ (hadm.bounds_G 0 le_rfl x).1
      init_sum := fun x ↦ by rw [← hadm.init_F x, ← hadm.init_G x]; exact hadm.init_sum x
      psiF0_meas := by
        have hcongr : psiF0 = init.1 0 := funext fun x ↦ (hadm.init_F x).symm
        rw [hcongr]; exact hadm.measurable_F 0 le_rfl
      psiG0_meas := by
        have hcongr : psiG0 = init.2 0 := funext fun x ↦ (hadm.init_G x).symm
        rw [hcongr]; exact hadm.measurable_G 0 le_rfl
      W_bounds := hW_bounds
      W_meas := hW_meas
      pi_cont := hpi_cont
      pi_zero := hpi_zero
      pi_bounds := hpi_bounds }
  exact memory_global_solution_existsUnique hg

/-- Global existence and uniqueness stated directly on any finite-measure spatial domain for an
initial datum belonging to $S$ and bounded capacity $M$ (`BddAbove (Set.range M)`), deducing
nonnegativity and measurability of $M$ and $\overline{M} = \sup (\{0\} \cup \mathrm{range}\,M)$
automatically from membership in $S$. -/
theorem memory_global_solution_existsUnique_of_bddAbove {μ : Measure X} [IsFiniteMeasure μ]
    {W : ℝ → X → X → ℝ} {pi : ℝ → ℝ} {M : X → ℝ} {W_bar : ℝ}
    {psiF0 psiG0 : X → ℝ} {init : (ℝ → X → ℝ) × (ℝ → X → ℝ)}
    (hinit : init ∈ memoryAdmissibleSet M psiF0 psiG0)
    (hM_bdd : BddAbove (Set.range M))
    (hW_bounds : ∀ t ≥ 0, ∀ x y, 0 ≤ W t x y ∧ W t x y ≤ W_bar)
    (hW_meas : Measurable (fun p : ℝ × X × X ↦ W p.1 p.2.1 p.2.2))
    (hpi_cont : Continuous pi) (hpi_zero : pi 0 = 1)
    (hpi_bounds : ∀ s ≥ 0, 0 ≤ pi s ∧ pi s ≤ 1) :
    ∃ psi : (ℝ → X → ℝ) × (ℝ → X → ℝ),
      psi ∈ memoryAdmissibleSet M psiF0 psiG0 ∧
      IsMemoryIntegralSolution μ W pi psiF0 psiG0 psi.1 psi.2 ∧
      ∀ phi : (ℝ → X → ℝ) × (ℝ → X → ℝ),
        phi ∈ memoryAdmissibleSet M psiF0 psiG0 →
        IsMemoryIntegralSolution μ W pi psiF0 psiG0 phi.1 phi.2 →
        ∀ t ≥ 0, ∀ x, phi.1 t x = psi.1 t x ∧ phi.2 t x = psi.2 t x := by
  have hadm := (mem_memoryAdmissibleSet_iff M psiF0 psiG0 init).mp hinit
  let M_sup : ℝ := sSup (insert 0 (Set.range M))
  have hM_sup_nn : 0 ≤ M_sup := le_csSup (hM_bdd.insert 0) (Set.mem_insert 0 _)
  have hM_le_sup : ∀ x, M x ≤ M_sup := fun x ↦
    le_csSup (hM_bdd.insert 0) (Set.mem_insert_of_mem 0 (Set.mem_range_self x))
  have hM_nn : ∀ x, 0 ≤ M x := fun x ↦ by
    rw [← hadm.init_sum x]
    exact add_nonneg (hadm.bounds_F 0 le_rfl x).1 (hadm.bounds_G 0 le_rfl x).1
  have hM_meas : Measurable M := by
    have hM_eq : M = fun x ↦ init.1 0 x + init.2 0 x := funext fun x ↦ (hadm.init_sum x).symm
    rw [hM_eq]; exact (hadm.measurable_F 0 le_rfl).add (hadm.measurable_G 0 le_rfl)
  exact memory_global_solution_existsUnique_of_admissible_init hinit hM_sup_nn
    (le_max_right W_bar 0) (measure_ne_top μ Set.univ) hM_nn hM_le_sup hM_meas
    (fun t ht x y ↦ ⟨(hW_bounds t ht x y).1, (hW_bounds t ht x y).2.trans (le_max_left W_bar 0)⟩)
    hW_meas hpi_cont hpi_zero hpi_bounds

end GlobalSolution

end Papers.arxiv_2309_00660

end
