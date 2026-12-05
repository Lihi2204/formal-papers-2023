module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto De Marchi, "Implicit augmented
   Lagrangian and generalized optimization", arXiv:2302.00363, https://arxiv.org/abs/2302.00363v1,
   DOI: https://doi.org/10.23952/jano.6.2024.2.08. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2302_00363.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Papers.arxiv_2302_00363.Stationarity

/-!
# Academic Problem with Vanishing Constraints

Formalization of the two-dimensional academic mathematical program with vanishing constraints
(MPVC) from truss topology optimization, its vanishing-constraint set $D_{\mathrm{VC}}$,
feasible-set geometry, global and strict local minimizers, and three equivalent generalized
programming formulations (implicit, intermediate, and explicit) wired to `GeneralizedProgram`,
`StandingAssumptions`, and `IsAKKTStationary`.

## Main declarations

- `Papers.arxiv_2302_00363.vanishingConstraintSet`, `nonempty_vanishingConstraintSet`,
  `isClosed_vanishingConstraintSet`, `not_convex_vanishingConstraintSet`,
  `exists_nonunique_metricProjection_vanishingConstraintSet`.
- `Papers.arxiv_2302_00363.mpvcObj`, `mpvcFeasibleLogical`, `mpvcFeasibleAlgebraic`,
  `mpvcFeasibleLogical_eq_mpvcFeasibleAlgebraic`, `mpvcFeasible_eq_union`,
  `isUniqueGlobalMin_mpvcObj_zero`, `isIsolated_zero_mpvcFeasible`,
  `isStrictLocalMin_mpvcObj_zero_five`.
- `Papers.arxiv_2302_00363.cImpl`, `gImpl`, `mpvcImplicitProgram`,
  `standingAssumptions_mpvcImplicitProgram`, `isGlobalMin_mpvcImplicitProgram_zero`,
  `isLocalMin_mpvcImplicitProgram_zero_five`, `isAKKTStationary_mpvcImplicitProgram_zero`,
  `isAKKTStationary_mpvcImplicitProgram_zero_five`.
- `Papers.arxiv_2302_00363.cInte`, `gInte`, `mpvcIntermediateProgram`,
  `standingAssumptions_mpvcIntermediateProgram`, `cExpl`, `gExpl`, `mpvcExplicitProgram`,
  `standingAssumptions_mpvcExplicitProgram`.

## Source correspondence

Anchored to `arXiv:2302.00363v1` (`TeX/Text/NumericalRes/AcademicMPVC.tex`,
, ):
- Vanishing-constraint set $D_{\mathrm{VC}}$: `vanishingConstraintSet` and its closedness,
  nonconvexity, and non-unique metric projection theorems.
- Academic MPVC  and optimality of $x^\star = (0, 0)$ and $x^\diamond = (0, 5)$:
  `mpvcObj`, `mpvcFeasibleLogical`, `mpvcFeasibleAlgebraic`, `mpvcFeasible_eq_union`,
  `isUniqueGlobalMin_mpvcObj_zero`, `isIsolated_zero_mpvcFeasible`,
  `isStrictLocalMin_mpvcObj_zero_five`.
- Implicit $(2, 4)$, intermediate $(4, 6)$, and explicit $(6, 8)$ generalized-program formulations:
  `mpvcImplicitProgram`, `mpvcIntermediateProgram`, `mpvcExplicitProgram`, their
  `StandingAssumptions` theorems, and optimality / AKKT-stationarity at $(0, 0)$ and $(0, 5)$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_00363

open Set Metric VariationalAnalysis
open scoped NNReal

/-! ### Helper constructors and regularity lemmas -/

private noncomputable abbrev vec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, b]

private lemma norm_sq_fin2 (p : EuclideanSpace ℝ (Fin 2)) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma dist_sq_fin2 (p q : EuclideanSpace ℝ (Fin 2)) :
    ‖p - q‖ ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by rw [norm_sq_fin2]; simp

private lemma charIndicator_preimage_eq {E F : Type*} (f : E → F) (S : Set F) (x : E) :
    charIndicator S (f x) = charIndicator (f ⁻¹' S) x := by
  by_cases hx : f x ∈ S
  · rw [charIndicator_of_mem hx, charIndicator_of_mem (mem_preimage.2 hx)]
  · rw [charIndicator_of_notMem hx, charIndicator_of_notMem (by rwa [mem_preimage])]

private lemma continuous_pair2 {d : ℕ} (i j : Fin d) :
    Continuous (fun c : EuclideanSpace ℝ (Fin d) ↦ WithLp.toLp 2 ![c i, c j]) := by
  rw [← (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).comp_continuous_iff, continuous_pi_iff]
  intro k; fin_cases k
  · exact PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i
  · exact PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j

private lemma isClosed_coord_zero {d : ℕ} (i : Fin d) :
    IsClosed ((fun c : EuclideanSpace ℝ (Fin d) ↦ c i) ⁻¹' ({0} : Set ℝ)) :=
  isClosed_singleton.preimage (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)

private lemma isHighOrderProxBounded_of_nonneg {E : Type*} [SeminormedAddCommGroup E]
    {φ : E → EReal} (hφ : ∀ y, 0 ≤ φ y) : IsHighOrderProxBounded φ 2 := by
  rw [isHighOrderProxBounded_iff_exists_rpow_lower_bound (by norm_num : (1 : ℝ) < 2)]
  exact ⟨0, le_rfl, 0, fun y ↦ by simpa using hφ y⟩

private lemma contDiff_linear_fin {d : ℕ} (i j : Fin d) :
    ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin d) ↦ 4 * x i + 2 * x j) :=
  (contDiff_const.mul (contDiff_piLp_apply 2)).add (contDiff_const.mul (contDiff_piLp_apply 2))

/-! ### The vanishing-constraint set `D_VC` -/

/-- The vanishing-constraint set $D_{\mathrm{VC}} := \{(a, b) \in \mathbb{R}^2 \mid a \ge 0,\;
ab \ge 0\}$. -/
def vanishingConstraintSet : Set (EuclideanSpace ℝ (Fin 2)) := {p | 0 ≤ p 0 ∧ 0 ≤ p 0 * p 1}

/-- Definitional unfolding of `vanishingConstraintSet`. -/
theorem vanishingConstraintSet_def :
    vanishingConstraintSet = {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p 0 ∧ 0 ≤ p 0 * p 1} := by rfl

@[simp, grind =] theorem mem_vanishingConstraintSet_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ vanishingConstraintSet ↔ 0 ≤ p 0 ∧ 0 ≤ p 0 * p 1 := by rfl

/-- The vanishing-constraint set $D_{\mathrm{VC}}$ is nonempty. -/
theorem nonempty_vanishingConstraintSet : vanishingConstraintSet.Nonempty := ⟨0, by simp⟩

/-- The vanishing-constraint set $D_{\mathrm{VC}}$ is closed in $\mathbb{R}^2$. -/
theorem isClosed_vanishingConstraintSet : IsClosed vanishingConstraintSet := by
  have h0 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have h1 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  exact (isClosed_le continuous_const h0).inter (isClosed_le continuous_const (h0.mul h1))

/-- The vanishing-constraint set $D_{\mathrm{VC}}$ is not convex. -/
theorem not_convex_vanishingConstraintSet : ¬ Convex ℝ vanishingConstraintSet := fun hconv ↦ by
  have hmid := hconv (by simp : vec2 1 0 ∈ vanishingConstraintSet)
    (by simp : vec2 0 (-1) ∈ vanishingConstraintSet)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [mem_vanishingConstraintSet_iff,
    show ((1 / 2 : ℝ) • vec2 1 0 + (1 / 2 : ℝ) • vec2 0 (-1)) 0 = 1 / 2 by simp,
    show ((1 / 2 : ℝ) • vec2 1 0 + (1 / 2 : ℝ) • vec2 0 (-1)) 1 = -(1 / 2) by simp] at hmid
  norm_num at hmid

private lemma dist_sq_vanishing_ge_one (w : EuclideanSpace ℝ (Fin 2))
    (hw : w ∈ vanishingConstraintSet) : 1 ≤ (w 0 - 1) ^ 2 + (w 1 - (-1)) ^ 2 := by
  rw [mem_vanishingConstraintSet_iff] at hw
  rcases eq_or_lt_of_le hw.1 with h0 | hpos
  · rw [← h0]; nlinarith [sq_nonneg (w 1 + 1)]
  · nlinarith [nonneg_of_mul_nonneg_right hw.2 hpos, sq_nonneg (w 0 - 1)]

/-- The metric projection onto $D_{\mathrm{VC}}$ is not single-valued: at $v = (1, -1)$, both
$(1, 0)$ and $(0, -1)$ attain the minimum Euclidean distance $1$ to $D_{\mathrm{VC}}$. -/
theorem exists_nonunique_metricProjection_vanishingConstraintSet :
    ∃ v z₁ z₂ : EuclideanSpace ℝ (Fin 2), z₁ ≠ z₂ ∧
      z₁ ∈ {z ∈ vanishingConstraintSet | ∀ w ∈ vanishingConstraintSet, ‖z - v‖ ≤ ‖w - v‖} ∧
      z₂ ∈ {z ∈ vanishingConstraintSet | ∀ w ∈ vanishingConstraintSet, ‖z - v‖ ≤ ‖w - v‖} := by
  refine ⟨vec2 1 (-1), vec2 1 0, vec2 0 (-1), ?_, ?_, ?_⟩
  · intro h; have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h; simp at h0
  · refine ⟨by simp, fun w hw ↦ le_of_sq_le_sq ?_ (norm_nonneg _)⟩
    rw [dist_sq_fin2, dist_sq_fin2]; have := dist_sq_vanishing_ge_one w hw; norm_num; linarith
  · refine ⟨by simp, fun w hw ↦ le_of_sq_le_sq ?_ (norm_nonneg _)⟩
    rw [dist_sq_fin2, dist_sq_fin2]; have := dist_sq_vanishing_ge_one w hw; norm_num; linarith

/-! ### The 2D academic MPVC problem -/

/-- Objective function $f(x) = 4 x_1 + 2 x_2$ of the two-dimensional academic MPVC problem. -/
def mpvcObj (x : EuclideanSpace ℝ (Fin 2)) : ℝ := 4 * x 0 + 2 * x 1

/-- Definitional unfolding of `mpvcObj`. -/
theorem mpvcObj_def : mpvcObj = fun x : EuclideanSpace ℝ (Fin 2) ↦ 4 * x 0 + 2 * x 1 := by rfl

@[simp, grind =] theorem mpvcObj_apply (x : EuclideanSpace ℝ (Fin 2)) :
    mpvcObj x = 4 * x 0 + 2 * x 1 := by rfl

/-- The objective function `mpvcObj` is $C^1$ on $\mathbb{R}^2$. -/
theorem contDiff_mpvcObj : ContDiff ℝ 1 mpvcObj := contDiff_linear_fin 0 1

/-- Feasible set of the academic MPVC problem specified by its logical vanishing implications:
$x_1 \ge 0$, $x_2 \ge 0$, $x_1 > 0 \Rightarrow x_1 + x_2 \ge 5\sqrt{2}$, and
$x_2 > 0 \Rightarrow x_1 + x_2 \ge 5$. -/
def mpvcFeasibleLogical : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ (0 < x 0 → 5 * Real.sqrt 2 ≤ x 0 + x 1) ∧ (0 < x 1 → 5 ≤ x 0 + x 1)}

/-- Definitional unfolding of `mpvcFeasibleLogical`. -/
theorem mpvcFeasibleLogical_def :
    mpvcFeasibleLogical = {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧
      (0 < x 0 → 5 * Real.sqrt 2 ≤ x 0 + x 1) ∧ (0 < x 1 → 5 ≤ x 0 + x 1)} := by rfl

@[simp, grind =] theorem mem_mpvcFeasibleLogical_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ mpvcFeasibleLogical ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧
      (0 < x 0 → 5 * Real.sqrt 2 ≤ x 0 + x 1) ∧ (0 < x 1 → 5 ≤ x 0 + x 1) := by rfl

/-- Algebraic vanishing-constraint reformulation of the feasible set:
$x_1 \ge 0$, $x_2 \ge 0$, $x_1(x_1 + x_2 - 5\sqrt{2}) \ge 0$, and $x_2(x_1 + x_2 - 5) \ge 0$. -/
def mpvcFeasibleAlgebraic : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 0 * (x 0 + x 1 - 5 * Real.sqrt 2) ∧ 0 ≤ x 1 * (x 0 + x 1 - 5)}

/-- Definitional unfolding of `mpvcFeasibleAlgebraic`. -/
theorem mpvcFeasibleAlgebraic_def :
    mpvcFeasibleAlgebraic = {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧
      0 ≤ x 0 * (x 0 + x 1 - 5 * Real.sqrt 2) ∧ 0 ≤ x 1 * (x 0 + x 1 - 5)} := by rfl

@[simp, grind =] theorem mem_mpvcFeasibleAlgebraic_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ mpvcFeasibleAlgebraic ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧
      0 ≤ x 0 * (x 0 + x 1 - 5 * Real.sqrt 2) ∧ 0 ≤ x 1 * (x 0 + x 1 - 5) := by rfl

/-- Equivalence between the logical implication form and the algebraic product form of the
academic MPVC feasible set. -/
theorem mpvcFeasibleLogical_eq_mpvcFeasibleAlgebraic :
    mpvcFeasibleLogical = mpvcFeasibleAlgebraic := by
  ext x; simp only [mem_mpvcFeasibleLogical_iff, mem_mpvcFeasibleAlgebraic_iff]
  refine ⟨fun ⟨hx0, hx1, h1, h2⟩ ↦ ⟨hx0, hx1, ?_, ?_⟩, fun ⟨hx0, hx1, h1, h2⟩ ↦
    ⟨hx0, hx1, fun hpos ↦ sub_nonneg.1 (nonneg_of_mul_nonneg_right h1 hpos),
      fun hpos ↦ sub_nonneg.1 (nonneg_of_mul_nonneg_right h2 hpos)⟩⟩
  · rcases eq_or_lt_of_le hx0 with h0 | hpos
    · rw [← h0, zero_mul]
    · exact mul_nonneg hx0 (sub_nonneg.2 (h1 hpos))
  · rcases eq_or_lt_of_le hx1 with h0 | hpos
    · rw [← h0, zero_mul]
    · exact mul_nonneg hx1 (sub_nonneg.2 (h2 hpos))

private lemma five_le_five_sqrt_two : (5 : ℝ) ≤ 5 * Real.sqrt 2 := by
  have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  linarith

/-- Geometric decomposition of the academic MPVC feasible set as the union of the unbounded
polyhedron $\{(x_1, x_2) \in \mathbb{R}_+^2 \mid x_1 + x_2 \ge 5\sqrt{2}\}$, the attached line
segment $\{(0, x_2) \mid 5 \le x_2 \le 5\sqrt{2}\}$, and the isolated origin $\{(0, 0)\}$. -/
theorem mpvcFeasible_eq_union :
    mpvcFeasibleLogical =
      {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 5 * Real.sqrt 2 ≤ x 0 + x 1} ∪
      {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0 ∧ 5 ≤ x 1 ∧ x 1 ≤ 5 * Real.sqrt 2} ∪ {0} := by
  ext x; simp only [mem_mpvcFeasibleLogical_iff, mem_union, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨hx0, hx1, h1, h2⟩
    rcases eq_or_lt_of_le hx0 with h0 | hpos0
    · rcases eq_or_lt_of_le hx1 with h01 | hpos1
      · right; ext i; fin_cases i <;> [exact h0.symm; exact h01.symm]
      · have h5 : 5 ≤ x 1 := by simpa [← h0] using h2 hpos1
        rcases le_or_gt (x 1) (5 * Real.sqrt 2) with hle | hgt
        · left; right; exact ⟨h0.symm, h5, hle⟩
        · left; left; exact ⟨hx0, hx1, by linarith⟩
    · left; left; exact ⟨hx0, hx1, h1 hpos0⟩
  · rintro ((⟨hx0, hx1, hsum⟩ | ⟨hx0, h5, hle⟩) | rfl)
    · exact ⟨hx0, hx1, fun _ ↦ hsum, fun _ ↦ five_le_five_sqrt_two.trans hsum⟩
    · exact ⟨by linarith, by linarith, fun _ ↦ by linarith, fun _ ↦ by linarith⟩
    · simp

/-- The origin $x^\star = (0, 0)$ is the unique global minimizer of `mpvcObj` over
`mpvcFeasibleLogical`, attaining optimal value `0`. -/
theorem isUniqueGlobalMin_mpvcObj_zero :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ mpvcFeasibleLogical ∧ mpvcObj 0 = 0 ∧
      ∀ x ∈ mpvcFeasibleLogical, x ≠ 0 → mpvcObj 0 < mpvcObj x := by
  refine ⟨by simp, by simp, fun x hx hne ↦ ?_⟩
  rw [mem_mpvcFeasibleLogical_iff] at hx
  simp only [mpvcObj_apply, PiLp.zero_apply, mul_zero, add_zero]
  by_contra hle; push Not at hle
  apply hne; ext i; fin_cases i <;> simp <;> linarith [hx.1, hx.2.1]

/-- The origin $x^\star = (0, 0)$ is an isolated point of `mpvcFeasibleLogical`: no other
feasible point lies in the open Euclidean ball `Metric.ball 0 5`. -/
theorem isIsolated_zero_mpvcFeasible :
    mpvcFeasibleLogical ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 5 = {0} := by
  ext x; simp only [mem_inter_iff, mem_ball, dist_zero_right, mem_singleton_iff]
  refine ⟨fun ⟨hx, hball⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨by simp, by simp⟩⟩
  rw [mem_mpvcFeasibleLogical_iff] at hx
  have hsq : ‖x‖ ^ 2 < 25 := by nlinarith [norm_nonneg x]
  rcases eq_or_lt_of_le hx.1 with h0 | hpos0
  · rcases eq_or_lt_of_le hx.2.1 with h1 | hpos1
    · ext i; fin_cases i <;> [exact h0.symm; exact h1.symm]
    · exfalso; have h5 : 5 ≤ x 1 := by simpa [← h0] using hx.2.2.2 hpos1
      rw [norm_sq_fin2, ← h0] at hsq; nlinarith
  · exfalso; have h52 : 5 * Real.sqrt 2 ≤ x 0 + x 1 := hx.2.2.1 hpos0
    rw [norm_sq_fin2] at hsq
    have h50 : (50 : ℝ) ≤ (x 0 + x 1) ^ 2 := by
      have hsqrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hge : 0 ≤ 5 * Real.sqrt 2 := by positivity
      nlinarith [sq_nonneg (x 0 + x 1 - 5 * Real.sqrt 2)]
    nlinarith [sq_nonneg (x 0 - x 1)]

/-- The point $x^\diamond = (0, 5)$ is a strict local minimizer of `mpvcObj` on
`mpvcFeasibleLogical` (in fact, the unique minimizer on `mpvcFeasibleLogical \ {0}`), attaining
value `10`. -/
theorem isStrictLocalMin_mpvcObj_zero_five :
    let xDiamond : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 5]
    xDiamond ∈ mpvcFeasibleLogical ∧ mpvcObj xDiamond = 10 ∧
      (∀ x ∈ mpvcFeasibleLogical, x ≠ 0 → x ≠ xDiamond → mpvcObj xDiamond < mpvcObj x) ∧
      ∃ r > (0 : ℝ), ∀ x ∈ mpvcFeasibleLogical ∩ Metric.ball xDiamond r,
        x ≠ xDiamond → mpvcObj xDiamond < mpvcObj x := by
  intro xDiamond
  have hmem : xDiamond ∈ mpvcFeasibleLogical := by
    rw [mem_mpvcFeasibleLogical_iff]
    exact ⟨by simp [xDiamond], by simp [xDiamond], fun h ↦ by simp [xDiamond] at h,
      fun _ ↦ by simp [xDiamond]⟩
  have hval : mpvcObj xDiamond = 10 := by simp [xDiamond]; norm_num
  have hmin_nz : ∀ x ∈ mpvcFeasibleLogical, x ≠ 0 → x ≠ xDiamond →
      mpvcObj xDiamond < mpvcObj x := fun x hx hne0 hneD ↦ by
    rw [mem_mpvcFeasibleLogical_iff] at hx; rw [hval, mpvcObj_apply]
    rcases eq_or_lt_of_le hx.1 with h0 | hpos0
    · have hpos1 : 0 < x 1 := by
        rcases eq_or_lt_of_le hx.2.1 with h1 | h1
        · exfalso; apply hne0; ext i; fin_cases i <;> [exact h0.symm; exact h1.symm]
        · exact h1
      have h5 : 5 ≤ x 1 := by simpa [← h0] using hx.2.2.2 hpos1
      have hne5 : x 1 ≠ 5 := fun h15 ↦ hneD <| by
        ext i; fin_cases i <;> [exact h0.symm; simpa [xDiamond] using h15]
      have hgt5 : 5 < x 1 := lt_of_le_of_ne h5 hne5.symm; linarith
    · have hsum : 5 * Real.sqrt 2 ≤ x 0 + x 1 := hx.2.2.1 hpos0
      have h1 : (1 : ℝ) < Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
  refine ⟨hmem, hval, hmin_nz, 1, zero_lt_one, fun x ⟨hx, hball⟩ hneD ↦ hmin_nz x hx ?_ hneD⟩
  rintro rfl; rw [mem_ball, dist_eq_norm] at hball
  have hsq : ‖(0 : EuclideanSpace ℝ (Fin 2)) - xDiamond‖ ^ 2 < 1 := by
    nlinarith [norm_nonneg ((0 : EuclideanSpace ℝ (Fin 2)) - xDiamond)]
  rw [dist_sq_fin2] at hsq
  simp only [PiLp.zero_apply, xDiamond, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at hsq
  norm_num at hsq

/-! ### Implicit `(2, 4)` formulation -/

/-- Constraint map $c_{\mathrm{impl}} : \mathbb{R}^2 \to \mathbb{R}^4$ for the implicit
generalized-program formulation of the academic MPVC:
$c_{\mathrm{impl}}(x) = (x_1,\; x_1 + x_2 - 5\sqrt{2},\; x_2,\; x_1 + x_2 - 5)^\top$. -/
noncomputable def cImpl (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![x 0, x 0 + x 1 - 5 * Real.sqrt 2, x 1, x 0 + x 1 - 5]

/-- Definitional unfolding of `cImpl`. -/
theorem cImpl_def : cImpl = fun x : EuclideanSpace ℝ (Fin 2) ↦
    WithLp.toLp 2 ![x 0, x 0 + x 1 - 5 * Real.sqrt 2, x 1, x 0 + x 1 - 5] := by rfl

@[simp, grind =] theorem cImpl_apply_zero (x : EuclideanSpace ℝ (Fin 2)) : cImpl x 0 = x 0 := by rfl
@[simp, grind =] theorem cImpl_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    cImpl x 1 = x 0 + x 1 - 5 * Real.sqrt 2 := by rfl
@[simp, grind =] theorem cImpl_apply_two (x : EuclideanSpace ℝ (Fin 2)) : cImpl x 2 = x 1 := by rfl
@[simp, grind =] theorem cImpl_apply_three (x : EuclideanSpace ℝ (Fin 2)) :
    cImpl x 3 = x 0 + x 1 - 5 := by rfl

/-- Nonsmooth penalty functional $g_{\mathrm{impl}} : \mathbb{R}^4 \to \overline{\mathbb{R}}$ for
the implicit formulation:
$g_{\mathrm{impl}}(c) = \delta_{D_{\mathrm{VC}}}(c_1, c_2) + \delta_{D_{\mathrm{VC}}}(c_3, c_4)$. -/
noncomputable def gImpl (c : EuclideanSpace ℝ (Fin 4)) : EReal :=
  charIndicator vanishingConstraintSet (WithLp.toLp 2 ![c 0, c 1]) +
    charIndicator vanishingConstraintSet (WithLp.toLp 2 ![c 2, c 3])

/-- Definitional unfolding of `gImpl`. -/
theorem gImpl_def : gImpl = fun c : EuclideanSpace ℝ (Fin 4) ↦
    charIndicator vanishingConstraintSet (WithLp.toLp 2 ![c 0, c 1]) +
      charIndicator vanishingConstraintSet (WithLp.toLp 2 ![c 2, c 3]) := by rfl

@[simp, grind =] theorem gImpl_apply (c : EuclideanSpace ℝ (Fin 4)) :
    gImpl c = charIndicator vanishingConstraintSet (WithLp.toLp 2 ![c 0, c 1]) +
      charIndicator vanishingConstraintSet (WithLp.toLp 2 ![c 2, c 3]) := by rfl

private lemma gImpl_eq_charIndicator : gImpl = charIndicator
    (((fun c : EuclideanSpace ℝ (Fin 4) ↦ WithLp.toLp 2 ![c 0, c 1]) ⁻¹' vanishingConstraintSet) ∩
     ((fun c : EuclideanSpace ℝ (Fin 4) ↦ WithLp.toLp 2 ![c 2, c 3]) ⁻¹'
        vanishingConstraintSet)) := by
  ext c; rw [charIndicator_inter, Pi.add_apply, ← charIndicator_preimage_eq,
    ← charIndicator_preimage_eq, gImpl_apply]

/-- Domain characterization of `gImpl`: $g_{\mathrm{impl}}(c) \ne +\infty$ iff
$(c_1, c_2), (c_3, c_4) \in D_{\mathrm{VC}}$. -/
theorem gImpl_ne_top_iff {c : EuclideanSpace ℝ (Fin 4)} :
    gImpl c ≠ ⊤ ↔ WithLp.toLp 2 ![c 0, c 1] ∈ vanishingConstraintSet ∧
      WithLp.toLp 2 ![c 2, c 3] ∈ vanishingConstraintSet := by
  rw [gImpl_eq_charIndicator, ne_eq, charIndicator_eq_top_iff, not_not]; rfl

/-- Exact feasibility equivalence for the implicit `(2, 4)` formulation:
$g_{\mathrm{impl}}(c_{\mathrm{impl}}(x)) \ne +\infty \iff x \in \mathrm{mpvcFeasibleLogical}$. -/
theorem gImpl_cImpl_ne_top_iff {x : EuclideanSpace ℝ (Fin 2)} :
    gImpl (cImpl x) ≠ ⊤ ↔ x ∈ mpvcFeasibleLogical := by
  rw [mpvcFeasibleLogical_eq_mpvcFeasibleAlgebraic, gImpl_ne_top_iff,
    mem_vanishingConstraintSet_iff, mem_vanishingConstraintSet_iff, mem_mpvcFeasibleAlgebraic_iff]
  simp only [cImpl_apply_zero, cImpl_apply_one, cImpl_apply_two, cImpl_apply_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; tauto

/-- On feasible points, $g_{\mathrm{impl}}(c_{\mathrm{impl}}(x)) = 0$. -/
theorem gImpl_cImpl_of_mem {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ mpvcFeasibleLogical) :
    gImpl (cImpl x) = 0 := by
  have h := gImpl_ne_top_iff.1 (gImpl_cImpl_ne_top_iff.2 hx)
  rw [gImpl_apply, charIndicator_of_mem h.1, charIndicator_of_mem h.2, add_zero]

/-- The implicit constraint map `cImpl` is continuously differentiable ($C^1$). -/
theorem contDiff_cImpl : ContDiff ℝ 1 cImpl := by
  rw [cImpl_def, contDiff_piLp 2]
  have h (k : Fin 2) : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x k) :=
    contDiff_piLp_apply 2
  intro i; fin_cases i <;>
    [exact h 0; exact (h 0 |>.add (h 1)).sub contDiff_const;
     exact h 1; exact (h 0 |>.add (h 1)).sub contDiff_const]

/-- The implicit penalty functional `gImpl` is lower semicontinuous. -/
theorem lowerSemicontinuous_gImpl : LowerSemicontinuous gImpl := by
  rw [gImpl_eq_charIndicator, lowerSemicontinuous_charIndicator_iff]
  exact (isClosed_vanishingConstraintSet.preimage (continuous_pair2 (0 : Fin 4) 1)).inter
    (isClosed_vanishingConstraintSet.preimage (continuous_pair2 (2 : Fin 4) 3))

/-- The implicit penalty functional `gImpl` is proper. -/
theorem isProperPotential_gImpl : IsProperPotential gImpl := by
  rw [gImpl_eq_charIndicator]; refine ⟨charIndicator_ne_bot _, 0, ?_⟩
  rw [← gImpl_eq_charIndicator, gImpl_ne_top_iff]; exact ⟨by simp, by simp⟩

/-- The implicit penalty functional `gImpl` is quadratically prox-bounded (`p = 2`). -/
theorem isHighOrderProxBounded_gImpl : IsHighOrderProxBounded gImpl 2 := by
  rw [gImpl_eq_charIndicator]; exact isHighOrderProxBounded_of_nonneg (charIndicator_nonneg _)

/-! ### Intermediate `(4, 6)` formulation -/

/-- Constraint map $c_{\mathrm{inte}} : \mathbb{R}^4 \to \mathbb{R}^6$ for the intermediate
formulation: $c_{\mathrm{inte}}(x) = (x_1,\; x_1 + x_2 - 5\sqrt{2} - x_3,\; x_2,\;
x_1 + x_2 - 5 - x_4,\; x_3,\; x_4)^\top$. -/
noncomputable def cInte (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![x 0, x 0 + x 1 - 5 * Real.sqrt 2 - x 2, x 1, x 0 + x 1 - 5 - x 3, x 2, x 3]

/-- Definitional unfolding of `cInte`. -/
theorem cInte_def : cInte = fun x : EuclideanSpace ℝ (Fin 4) ↦
    WithLp.toLp 2 ![x 0, x 0 + x 1 - 5 * Real.sqrt 2 - x 2, x 1, x 0 + x 1 - 5 - x 3,
      x 2, x 3] := by rfl

@[simp, grind =] theorem cInte_apply_zero (x : EuclideanSpace ℝ (Fin 4)) : cInte x 0 = x 0 := by rfl
@[simp, grind =] theorem cInte_apply_one (x : EuclideanSpace ℝ (Fin 4)) :
    cInte x 1 = x 0 + x 1 - 5 * Real.sqrt 2 - x 2 := by rfl
@[simp, grind =] theorem cInte_apply_two (x : EuclideanSpace ℝ (Fin 4)) : cInte x 2 = x 1 := by rfl
@[simp, grind =] theorem cInte_apply_three (x : EuclideanSpace ℝ (Fin 4)) :
    cInte x 3 = x 0 + x 1 - 5 - x 3 := by rfl
@[simp, grind =] theorem cInte_apply_four (x : EuclideanSpace ℝ (Fin 4)) : cInte x 4 = x 2 := by rfl
@[simp, grind =] theorem cInte_apply_five (x : EuclideanSpace ℝ (Fin 4)) : cInte x 5 = x 3 := by rfl

/-- Nonsmooth penalty functional $g_{\mathrm{inte}}(c) = \delta_{D_{\mathrm{VC}}}(c_1, c_5) +
\delta_{D_{\mathrm{VC}}}(c_3, c_6) + \delta_{\{0\}}(c_2) + \delta_{\{0\}}(c_4)$. -/
noncomputable def gInte (c : EuclideanSpace ℝ (Fin 6)) : EReal :=
  charIndicator vanishingConstraintSet (WithLp.toLp 2 ![c 0, c 4]) +
    charIndicator vanishingConstraintSet (WithLp.toLp 2 ![c 2, c 5]) +
    charIndicator ({0} : Set ℝ) (c 1) + charIndicator ({0} : Set ℝ) (c 3)

/-- Definitional unfolding of `gInte`. -/
theorem gInte_def : gInte = fun c : EuclideanSpace ℝ (Fin 6) ↦
    charIndicator vanishingConstraintSet (WithLp.toLp 2 ![c 0, c 4]) +
      charIndicator vanishingConstraintSet (WithLp.toLp 2 ![c 2, c 5]) +
      charIndicator ({0} : Set ℝ) (c 1) + charIndicator ({0} : Set ℝ) (c 3) := by rfl

@[simp, grind =] theorem gInte_apply (c : EuclideanSpace ℝ (Fin 6)) :
    gInte c = charIndicator vanishingConstraintSet (WithLp.toLp 2 ![c 0, c 4]) +
      charIndicator vanishingConstraintSet (WithLp.toLp 2 ![c 2, c 5]) +
      charIndicator ({0} : Set ℝ) (c 1) + charIndicator ({0} : Set ℝ) (c 3) := by rfl

private lemma gInte_eq_charIndicator : gInte = charIndicator
    ((((fun c : EuclideanSpace ℝ (Fin 6) ↦ WithLp.toLp 2 ![c 0, c 4]) ⁻¹'
          vanishingConstraintSet) ∩
      ((fun c : EuclideanSpace ℝ (Fin 6) ↦ WithLp.toLp 2 ![c 2, c 5]) ⁻¹'
          vanishingConstraintSet)) ∩
     ((fun c : EuclideanSpace ℝ (Fin 6) ↦ c 1) ⁻¹' ({0} : Set ℝ)) ∩
     ((fun c : EuclideanSpace ℝ (Fin 6) ↦ c 3) ⁻¹' ({0} : Set ℝ))) := by
  ext c; simp only [charIndicator_inter, Pi.add_apply, ← charIndicator_preimage_eq, gInte_apply]

/-- Domain characterization of `gInte`. -/
theorem gInte_ne_top_iff {c : EuclideanSpace ℝ (Fin 6)} :
    gInte c ≠ ⊤ ↔ WithLp.toLp 2 ![c 0, c 4] ∈ vanishingConstraintSet ∧
      WithLp.toLp 2 ![c 2, c 5] ∈ vanishingConstraintSet ∧ c 1 = 0 ∧ c 3 = 0 := by
  rw [gInte_eq_charIndicator, ne_eq, charIndicator_eq_top_iff, not_not]
  simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]; tauto

/-- Exact feasibility equivalence for the intermediate `(4, 6)` formulation under projection onto
the first two coordinates `(x 0, x 1)`. -/
theorem exists_gInte_cInte_ne_top_iff {u : EuclideanSpace ℝ (Fin 2)} :
    (∃ x : EuclideanSpace ℝ (Fin 4), x 0 = u 0 ∧ x 1 = u 1 ∧ gInte (cInte x) ≠ ⊤) ↔
      u ∈ mpvcFeasibleLogical := by
  rw [mpvcFeasibleLogical_eq_mpvcFeasibleAlgebraic, mem_mpvcFeasibleAlgebraic_iff]
  constructor
  · rintro ⟨x, hx0, hx1, hfeas⟩
    rw [gInte_ne_top_iff, mem_vanishingConstraintSet_iff, mem_vanishingConstraintSet_iff] at hfeas
    simp only [cInte_apply_zero, cInte_apply_one, cInte_apply_two, cInte_apply_three,
      cInte_apply_four, cInte_apply_five, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hfeas
    rcases hfeas with ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩, heq1, heq2⟩
    have hx2 : x 2 = u 0 + u 1 - 5 * Real.sqrt 2 := by linarith
    have hx3 : x 3 = u 0 + u 1 - 5 := by linarith
    rw [hx0] at h1a; rw [hx0, hx2] at h1b; rw [hx1] at h2a; rw [hx1, hx3] at h2b
    exact ⟨h1a, h2a, h1b, h2b⟩
  · rintro ⟨hu0, hu1, h1, h2⟩
    let x : EuclideanSpace ℝ (Fin 4) :=
      WithLp.toLp 2 ![u 0, u 1, u 0 + u 1 - 5 * Real.sqrt 2, u 0 + u 1 - 5]
    have hx0 : x 0 = u 0 := rfl; have hx1 : x 1 = u 1 := rfl
    have hx2 : x 2 = u 0 + u 1 - 5 * Real.sqrt 2 := by simp [x]
    have hx3 : x 3 = u 0 + u 1 - 5 := by simp [x]
    refine ⟨x, hx0, hx1, gInte_ne_top_iff.2 ?_⟩
    rw [mem_vanishingConstraintSet_iff, mem_vanishingConstraintSet_iff]
    simp only [cInte_apply_zero, cInte_apply_one, cInte_apply_two, cInte_apply_three,
      cInte_apply_four, cInte_apply_five, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hx0, hx1, hx2, hx3]
    exact ⟨⟨hu0, h1⟩, ⟨hu1, h2⟩, by ring, by ring⟩

/-- The intermediate constraint map `cInte` is continuously differentiable ($C^1$). -/
theorem contDiff_cInte : ContDiff ℝ 1 cInte := by
  rw [cInte_def, contDiff_piLp 2]
  have h (k : Fin 4) : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 4) ↦ x k) :=
    contDiff_piLp_apply 2
  intro i; fin_cases i <;>
    [exact h 0; exact ((h 0 |>.add (h 1)).sub contDiff_const).sub (h 2); exact h 1;
     exact ((h 0 |>.add (h 1)).sub contDiff_const).sub (h 3); exact h 2; exact h 3]

/-- The intermediate penalty functional `gInte` is lower semicontinuous. -/
theorem lowerSemicontinuous_gInte : LowerSemicontinuous gInte := by
  rw [gInte_eq_charIndicator, lowerSemicontinuous_charIndicator_iff]
  exact (((isClosed_vanishingConstraintSet.preimage (continuous_pair2 (0 : Fin 6) 4)).inter
    (isClosed_vanishingConstraintSet.preimage (continuous_pair2 (2 : Fin 6) 5))).inter
    (isClosed_coord_zero 1)).inter (isClosed_coord_zero 3)

/-- The intermediate penalty functional `gInte` is proper. -/
theorem isProperPotential_gInte : IsProperPotential gInte := by
  rw [gInte_eq_charIndicator]; refine ⟨charIndicator_ne_bot _, 0, ?_⟩
  rw [← gInte_eq_charIndicator, gInte_ne_top_iff]; exact ⟨by simp, by simp, rfl, rfl⟩

/-- The intermediate penalty functional `gInte` is quadratically prox-bounded (`p = 2`). -/
theorem isHighOrderProxBounded_gInte : IsHighOrderProxBounded gInte 2 := by
  rw [gInte_eq_charIndicator]; exact isHighOrderProxBounded_of_nonneg (charIndicator_nonneg _)

/-! ### Explicit `(6, 8)` formulation -/

/-- Constraint map $c_{\mathrm{expl}}(x_1, x_2, z) = (c_{\mathrm{impl}}(x_1, x_2) - z,\; z)$ on
$\mathbb{R}^6 \to \mathbb{R}^8$ for the explicit slack-lifted formulation. -/
noncomputable def cExpl (x : EuclideanSpace ℝ (Fin 6)) : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 ![x 0 - x 2, x 0 + x 1 - 5 * Real.sqrt 2 - x 3, x 1 - x 4,
    x 0 + x 1 - 5 - x 5, x 2, x 3, x 4, x 5]

/-- Definitional unfolding of `cExpl`. -/
theorem cExpl_def : cExpl = fun x : EuclideanSpace ℝ (Fin 6) ↦
    WithLp.toLp 2 ![x 0 - x 2, x 0 + x 1 - 5 * Real.sqrt 2 - x 3, x 1 - x 4,
      x 0 + x 1 - 5 - x 5, x 2, x 3, x 4, x 5] := by rfl

@[simp, grind =] theorem cExpl_apply_zero (x : EuclideanSpace ℝ (Fin 6)) :
    cExpl x 0 = x 0 - x 2 := by rfl
@[simp, grind =] theorem cExpl_apply_one (x : EuclideanSpace ℝ (Fin 6)) :
    cExpl x 1 = x 0 + x 1 - 5 * Real.sqrt 2 - x 3 := by rfl
@[simp, grind =] theorem cExpl_apply_two (x : EuclideanSpace ℝ (Fin 6)) :
    cExpl x 2 = x 1 - x 4 := by rfl
@[simp, grind =] theorem cExpl_apply_three (x : EuclideanSpace ℝ (Fin 6)) :
    cExpl x 3 = x 0 + x 1 - 5 - x 5 := by rfl
@[simp, grind =] theorem cExpl_apply_four (x : EuclideanSpace ℝ (Fin 6)) : cExpl x 4 = x 2 := by rfl
@[simp, grind =] theorem cExpl_apply_five (x : EuclideanSpace ℝ (Fin 6)) : cExpl x 5 = x 3 := by rfl
@[simp, grind =] theorem cExpl_apply_six (x : EuclideanSpace ℝ (Fin 6)) : cExpl x 6 = x 4 := by rfl
@[simp, grind =] theorem cExpl_apply_seven (x : EuclideanSpace ℝ (Fin 6)) :
    cExpl x 7 = x 5 := by rfl

/-- Nonsmooth penalty functional $g_{\mathrm{expl}}(c) = \sum_{i=1}^4 \delta_{\{0\}}(c_i) +
\delta_{D_{\mathrm{VC}}}(c_5, c_6) + \delta_{D_{\mathrm{VC}}}(c_7, c_8)$. -/
noncomputable def gExpl (c : EuclideanSpace ℝ (Fin 8)) : EReal :=
  charIndicator ({0} : Set ℝ) (c 0) + charIndicator ({0} : Set ℝ) (c 1) +
    charIndicator ({0} : Set ℝ) (c 2) + charIndicator ({0} : Set ℝ) (c 3) +
    charIndicator vanishingConstraintSet (WithLp.toLp 2 ![c 4, c 5]) +
    charIndicator vanishingConstraintSet (WithLp.toLp 2 ![c 6, c 7])

/-- Definitional unfolding of `gExpl`. -/
theorem gExpl_def : gExpl = fun c : EuclideanSpace ℝ (Fin 8) ↦
    charIndicator ({0} : Set ℝ) (c 0) + charIndicator ({0} : Set ℝ) (c 1) +
      charIndicator ({0} : Set ℝ) (c 2) + charIndicator ({0} : Set ℝ) (c 3) +
      charIndicator vanishingConstraintSet (WithLp.toLp 2 ![c 4, c 5]) +
      charIndicator vanishingConstraintSet (WithLp.toLp 2 ![c 6, c 7]) := by rfl

@[simp, grind =] theorem gExpl_apply (c : EuclideanSpace ℝ (Fin 8)) :
    gExpl c = charIndicator ({0} : Set ℝ) (c 0) + charIndicator ({0} : Set ℝ) (c 1) +
      charIndicator ({0} : Set ℝ) (c 2) + charIndicator ({0} : Set ℝ) (c 3) +
      charIndicator vanishingConstraintSet (WithLp.toLp 2 ![c 4, c 5]) +
      charIndicator vanishingConstraintSet (WithLp.toLp 2 ![c 6, c 7]) := by rfl

private lemma gExpl_eq_charIndicator : gExpl = charIndicator
    ((((((fun c : EuclideanSpace ℝ (Fin 8) ↦ c 0) ⁻¹' ({0} : Set ℝ)) ∩
        ((fun c : EuclideanSpace ℝ (Fin 8) ↦ c 1) ⁻¹' ({0} : Set ℝ))) ∩
       ((fun c : EuclideanSpace ℝ (Fin 8) ↦ c 2) ⁻¹' ({0} : Set ℝ))) ∩
      ((fun c : EuclideanSpace ℝ (Fin 8) ↦ c 3) ⁻¹' ({0} : Set ℝ))) ∩
     ((fun c : EuclideanSpace ℝ (Fin 8) ↦ WithLp.toLp 2 ![c 4, c 5]) ⁻¹'
        vanishingConstraintSet) ∩
     ((fun c : EuclideanSpace ℝ (Fin 8) ↦ WithLp.toLp 2 ![c 6, c 7]) ⁻¹'
        vanishingConstraintSet)) := by
  ext c; simp only [charIndicator_inter, Pi.add_apply, ← charIndicator_preimage_eq, gExpl_apply]

/-- Domain characterization of `gExpl`. -/
theorem gExpl_ne_top_iff {c : EuclideanSpace ℝ (Fin 8)} :
    gExpl c ≠ ⊤ ↔ c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 ∧ c 3 = 0 ∧
      WithLp.toLp 2 ![c 4, c 5] ∈ vanishingConstraintSet ∧
      WithLp.toLp 2 ![c 6, c 7] ∈ vanishingConstraintSet := by
  rw [gExpl_eq_charIndicator, ne_eq, charIndicator_eq_top_iff, not_not]
  simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]; tauto

/-- Exact feasibility equivalence for the explicit `(6, 8)` formulation under projection onto
the first two coordinates `(x 0, x 1)`. -/
theorem exists_gExpl_cExpl_ne_top_iff {u : EuclideanSpace ℝ (Fin 2)} :
    (∃ x : EuclideanSpace ℝ (Fin 6), x 0 = u 0 ∧ x 1 = u 1 ∧ gExpl (cExpl x) ≠ ⊤) ↔
      u ∈ mpvcFeasibleLogical := by
  rw [mpvcFeasibleLogical_eq_mpvcFeasibleAlgebraic, mem_mpvcFeasibleAlgebraic_iff]
  constructor
  · rintro ⟨x, hx0, hx1, hfeas⟩
    rw [gExpl_ne_top_iff, mem_vanishingConstraintSet_iff, mem_vanishingConstraintSet_iff] at hfeas
    simp only [cExpl_apply_zero, cExpl_apply_one, cExpl_apply_two, cExpl_apply_three,
      cExpl_apply_four, cExpl_apply_five, cExpl_apply_six, cExpl_apply_seven,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hfeas
    rcases hfeas with ⟨heq0, heq1, heq2, heq3, ⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩
    have hx2 : x 2 = u 0 := by linarith
    have hx3 : x 3 = u 0 + u 1 - 5 * Real.sqrt 2 := by linarith
    have hx4 : x 4 = u 1 := by linarith
    have hx5 : x 5 = u 0 + u 1 - 5 := by linarith
    rw [hx2] at h1a; rw [hx2, hx3] at h1b; rw [hx4] at h2a; rw [hx4, hx5] at h2b
    exact ⟨h1a, h2a, h1b, h2b⟩
  · rintro ⟨hu0, hu1, h1, h2⟩
    let x : EuclideanSpace ℝ (Fin 6) :=
      WithLp.toLp 2 ![u 0, u 1, u 0, u 0 + u 1 - 5 * Real.sqrt 2, u 1, u 0 + u 1 - 5]
    have hx0 : x 0 = u 0 := rfl; have hx1 : x 1 = u 1 := rfl
    have hx2 : x 2 = u 0 := by simp [x]
    have hx3 : x 3 = u 0 + u 1 - 5 * Real.sqrt 2 := by simp [x]
    have hx4 : x 4 = u 1 := (by simp [x]); have hx5 : x 5 = u 0 + u 1 - 5 := by simp [x]
    refine ⟨x, hx0, hx1, gExpl_ne_top_iff.2 ?_⟩
    rw [mem_vanishingConstraintSet_iff, mem_vanishingConstraintSet_iff]
    simp only [cExpl_apply_zero, cExpl_apply_one, cExpl_apply_two, cExpl_apply_three,
      cExpl_apply_four, cExpl_apply_five, cExpl_apply_six, cExpl_apply_seven,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      hx0, hx1, hx2, hx3, hx4, hx5]
    exact ⟨by ring, by ring, by ring, by ring, ⟨hu0, h1⟩, ⟨hu1, h2⟩⟩

/-- The explicit constraint map `cExpl` is continuously differentiable ($C^1$). -/
theorem contDiff_cExpl : ContDiff ℝ 1 cExpl := by
  rw [cExpl_def, contDiff_piLp 2]
  have h (k : Fin 6) : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 6) ↦ x k) :=
    contDiff_piLp_apply 2
  intro i; fin_cases i <;>
    [exact (h 0).sub (h 2); exact ((h 0 |>.add (h 1)).sub contDiff_const).sub (h 3);
     exact (h 1).sub (h 4); exact ((h 0 |>.add (h 1)).sub contDiff_const).sub (h 5);
     exact h 2; exact h 3; exact h 4; exact h 5]

/-- The explicit penalty functional `gExpl` is lower semicontinuous. -/
theorem lowerSemicontinuous_gExpl : LowerSemicontinuous gExpl := by
  rw [gExpl_eq_charIndicator, lowerSemicontinuous_charIndicator_iff]
  exact ((((((isClosed_coord_zero 0).inter (isClosed_coord_zero 1)).inter
    (isClosed_coord_zero 2)).inter (isClosed_coord_zero 3)).inter
    (isClosed_vanishingConstraintSet.preimage (continuous_pair2 (4 : Fin 8) 5))).inter
    (isClosed_vanishingConstraintSet.preimage (continuous_pair2 (6 : Fin 8) 7)))

/-- The explicit penalty functional `gExpl` is proper. -/
theorem isProperPotential_gExpl : IsProperPotential gExpl := by
  rw [gExpl_eq_charIndicator]; refine ⟨charIndicator_ne_bot _, 0, ?_⟩
  rw [← gExpl_eq_charIndicator, gExpl_ne_top_iff]; exact ⟨rfl, rfl, rfl, rfl, by simp, by simp⟩

/-- The explicit penalty functional `gExpl` is quadratically prox-bounded (`p = 2`). -/
theorem isHighOrderProxBounded_gExpl : IsHighOrderProxBounded gExpl 2 := by
  rw [gExpl_eq_charIndicator]; exact isHighOrderProxBounded_of_nonneg (charIndicator_nonneg _)

/-! ### GeneralizedProgram Formulations, Standing Assumptions, and Optimality -/

/-- The implicit `(2, 4)` generalized-programming formulation of the academic MPVC problem. -/
noncomputable def mpvcImplicitProgram :
    GeneralizedProgram (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 4)) :=
  { f := mpvcObj, c := cImpl, g := gImpl }

/-- Definitional unfolding of `mpvcImplicitProgram`. -/
theorem mpvcImplicitProgram_def :
    mpvcImplicitProgram = { f := mpvcObj, c := cImpl, g := gImpl } := by rfl

@[simp, grind =] theorem mpvcImplicitProgram_f : mpvcImplicitProgram.f = mpvcObj := by rfl
@[simp, grind =] theorem mpvcImplicitProgram_c : mpvcImplicitProgram.c = cImpl := by rfl
@[simp, grind =] theorem mpvcImplicitProgram_g : mpvcImplicitProgram.g = gImpl := by rfl

/-- Feasibility for `mpvcImplicitProgram` coincides with membership in `mpvcFeasibleLogical`. -/
theorem mpvcImplicitProgram_isFeasible_iff {x : EuclideanSpace ℝ (Fin 2)} :
    mpvcImplicitProgram.IsFeasible x ↔ x ∈ mpvcFeasibleLogical := by
  rw [GeneralizedProgram.isFeasible_iff_g_ne_top, mpvcImplicitProgram_g, mpvcImplicitProgram_c,
    gImpl_cImpl_ne_top_iff]

/-- On feasible points, the composite objective of `mpvcImplicitProgram` equals `mpvcObj x`. -/
theorem mpvcImplicitProgram_obj_of_mem {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ mpvcFeasibleLogical) : mpvcImplicitProgram.obj x = (mpvcObj x : EReal) := by
  rw [GeneralizedProgram.obj_apply, mpvcImplicitProgram_f, mpvcImplicitProgram_c,
    mpvcImplicitProgram_g, gImpl_cImpl_of_mem hx, add_zero]

/-- The intermediate `(4, 6)` generalized-programming formulation of the academic MPVC problem. -/
noncomputable def mpvcIntermediateProgram :
    GeneralizedProgram (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 6)) :=
  { f := fun x ↦ 4 * x 0 + 2 * x 1, c := cInte, g := gInte }

/-- Definitional unfolding of `mpvcIntermediateProgram`. -/
theorem mpvcIntermediateProgram_def : mpvcIntermediateProgram =
    { f := fun x ↦ 4 * x 0 + 2 * x 1, c := cInte, g := gInte } := by rfl

@[simp, grind =] theorem mpvcIntermediateProgram_f (x : EuclideanSpace ℝ (Fin 4)) :
    mpvcIntermediateProgram.f x = 4 * x 0 + 2 * x 1 := by rfl
@[simp, grind =] theorem mpvcIntermediateProgram_c : mpvcIntermediateProgram.c = cInte := by rfl
@[simp, grind =] theorem mpvcIntermediateProgram_g : mpvcIntermediateProgram.g = gInte := by rfl

/-- The explicit `(6, 8)` generalized-programming formulation of the academic MPVC problem. -/
noncomputable def mpvcExplicitProgram :
    GeneralizedProgram (EuclideanSpace ℝ (Fin 6)) (EuclideanSpace ℝ (Fin 8)) :=
  { f := fun x ↦ 4 * x 0 + 2 * x 1, c := cExpl, g := gExpl }

/-- Definitional unfolding of `mpvcExplicitProgram`. -/
theorem mpvcExplicitProgram_def : mpvcExplicitProgram =
    { f := fun x ↦ 4 * x 0 + 2 * x 1, c := cExpl, g := gExpl } := by rfl

@[simp, grind =] theorem mpvcExplicitProgram_f (x : EuclideanSpace ℝ (Fin 6)) :
    mpvcExplicitProgram.f x = 4 * x 0 + 2 * x 1 := by rfl
@[simp, grind =] theorem mpvcExplicitProgram_c : mpvcExplicitProgram.c = cExpl := by rfl
@[simp, grind =] theorem mpvcExplicitProgram_g : mpvcExplicitProgram.g = gExpl := by rfl

private lemma nonneg_mpvcImplicitProgram_obj (x : EuclideanSpace ℝ (Fin 2)) :
    (0 : EReal) ≤ mpvcImplicitProgram.obj x := by
  by_cases hx : x ∈ mpvcFeasibleLogical
  · rw [mpvcImplicitProgram_obj_of_mem hx, EReal.coe_nonneg, mpvcObj_apply]
    rw [mem_mpvcFeasibleLogical_iff] at hx; linarith [hx.1, hx.2.1]
  · rw [GeneralizedProgram.obj_apply, mpvcImplicitProgram_c, mpvcImplicitProgram_g,
      show gImpl (cImpl x) = ⊤ by rwa [← gImpl_cImpl_ne_top_iff, not_not] at hx, EReal.coe_add_top]
    exact le_top

private lemma inf_obj_gt_bot_of_proj {d m : ℕ}
    {P : GeneralizedProgram (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m))}
    (i0 i1 : Fin d) (hf : ∀ x, P.f x = 4 * x i0 + 2 * x i1) (hg : ∀ z, (0 : EReal) ≤ P.g z)
    (hproj : ∀ x, P.g (P.c x) ≠ ⊤ → vec2 (x i0) (x i1) ∈ mpvcFeasibleLogical) :
    (⊥ : EReal) < ⨅ x, P.obj x := by
  refine (EReal.bot_lt_coe 0).trans_le (le_iInf fun x ↦ ?_)
  rw [GeneralizedProgram.obj_apply]
  by_cases htop : P.g (P.c x) = ⊤
  · rw [htop, EReal.coe_add_top]; exact le_top
  · have hmem := (mem_mpvcFeasibleLogical_iff.1 (hproj x htop))
    have h0 : (0 : ℝ) ≤ x i0 := hmem.1
    have h1 : (0 : ℝ) ≤ x i1 := hmem.2.1
    exact add_nonneg (EReal.coe_nonneg.2 (by rw [hf]; linarith)) (hg _)

/-- The implicit `(2, 4)` formulation `mpvcImplicitProgram` satisfies all `StandingAssumptions`. -/
theorem standingAssumptions_mpvcImplicitProgram : mpvcImplicitProgram.StandingAssumptions :=
  ⟨contDiff_mpvcObj, contDiff_cImpl, isProperPotential_gImpl, lowerSemicontinuous_gImpl,
    isHighOrderProxBounded_gImpl,
    (EReal.bot_lt_coe 0).trans_le (le_iInf nonneg_mpvcImplicitProgram_obj),
    (iInf_le mpvcImplicitProgram.obj 0).trans_lt (GeneralizedProgram.isFeasible_iff.1
      (mpvcImplicitProgram_isFeasible_iff.2 isUniqueGlobalMin_mpvcObj_zero.1))⟩

/-- The intermediate `(4, 6)` formulation `mpvcIntermediateProgram` satisfies all
`StandingAssumptions`. -/
theorem standingAssumptions_mpvcIntermediateProgram :
    mpvcIntermediateProgram.StandingAssumptions := by
  refine ⟨contDiff_linear_fin 0 1, contDiff_cInte, isProperPotential_gInte,
    lowerSemicontinuous_gInte, isHighOrderProxBounded_gInte,
    inf_obj_gt_bot_of_proj 0 1 (fun _ ↦ rfl)
      (fun z ↦ by simp only [mpvcIntermediateProgram_g, gInte_eq_charIndicator,
        charIndicator_nonneg])
      (fun x hx ↦ exists_gInte_cInte_ne_top_iff.1 ⟨x, rfl, rfl, hx⟩), ?_⟩
  obtain ⟨x₀, -, -, hx₀⟩ := exists_gInte_cInte_ne_top_iff.2 isUniqueGlobalMin_mpvcObj_zero.1
  exact (iInf_le mpvcIntermediateProgram.obj x₀).trans_lt
    (GeneralizedProgram.isFeasible_iff.1 (GeneralizedProgram.isFeasible_iff_g_ne_top.2 hx₀))

/-- The explicit `(6, 8)` formulation `mpvcExplicitProgram` satisfies all `StandingAssumptions`. -/
theorem standingAssumptions_mpvcExplicitProgram : mpvcExplicitProgram.StandingAssumptions := by
  refine ⟨contDiff_linear_fin 0 1, contDiff_cExpl, isProperPotential_gExpl,
    lowerSemicontinuous_gExpl, isHighOrderProxBounded_gExpl,
    inf_obj_gt_bot_of_proj 0 1 (fun _ ↦ rfl)
      (fun z ↦ by simp only [mpvcExplicitProgram_g, gExpl_eq_charIndicator, charIndicator_nonneg])
      (fun x hx ↦ exists_gExpl_cExpl_ne_top_iff.1 ⟨x, rfl, rfl, hx⟩), ?_⟩
  obtain ⟨x₀, -, -, hx₀⟩ := exists_gExpl_cExpl_ne_top_iff.2 isUniqueGlobalMin_mpvcObj_zero.1
  exact (iInf_le mpvcExplicitProgram.obj x₀).trans_lt
    (GeneralizedProgram.isFeasible_iff.1 (GeneralizedProgram.isFeasible_iff_g_ne_top.2 hx₀))

/-- The origin $x^\star = (0, 0)$ is a global minimizer of `mpvcImplicitProgram`. -/
theorem isGlobalMin_mpvcImplicitProgram_zero : mpvcImplicitProgram.IsGlobalMin 0 := by
  rw [GeneralizedProgram.isGlobalMin_iff]
  refine ⟨mpvcImplicitProgram_isFeasible_iff.2 isUniqueGlobalMin_mpvcObj_zero.1, fun x ↦ ?_⟩
  rw [mpvcImplicitProgram_obj_of_mem isUniqueGlobalMin_mpvcObj_zero.1,
    isUniqueGlobalMin_mpvcObj_zero.2.1, EReal.coe_zero]
  exact nonneg_mpvcImplicitProgram_obj x

/-- The point $x^\diamond = (0, 5)$ is a local minimizer of `mpvcImplicitProgram`. -/
theorem isLocalMin_mpvcImplicitProgram_zero_five :
    mpvcImplicitProgram.IsLocalMin (WithLp.toLp 2 ![0, 5]) := by
  let xDiamond : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 5]
  obtain ⟨hmem, -, -, r, hr_pos, hstrict⟩ := isStrictLocalMin_mpvcObj_zero_five
  rw [GeneralizedProgram.isLocalMin_iff_forall_isFeasible]
  refine ⟨mpvcImplicitProgram_isFeasible_iff.2 hmem, r / 2, half_pos hr_pos,
    fun x hx_ball hx_feas ↦ ?_⟩
  have hx_mem : x ∈ mpvcFeasibleLogical := mpvcImplicitProgram_isFeasible_iff.1 hx_feas
  rw [mpvcImplicitProgram_obj_of_mem hmem, mpvcImplicitProgram_obj_of_mem hx_mem,
    EReal.coe_le_coe_iff]
  by_cases hxeq : x = xDiamond
  · rw [hxeq]
  · exact (hstrict x ⟨hx_mem, lt_of_le_of_lt (Metric.mem_closedBall.1 hx_ball)
      (half_lt_self hr_pos)⟩ hxeq).le

/-- The global minimizer $x^\star = (0, 0)$ is asymptotically KKT-stationary for
`mpvcImplicitProgram`. -/
theorem isAKKTStationary_mpvcImplicitProgram_zero :
    mpvcImplicitProgram.IsAKKTStationary 0 := by
  exact standingAssumptions_mpvcImplicitProgram.isAKKTStationary_of_isLocalMin
    isGlobalMin_mpvcImplicitProgram_zero.isLocalMin

/-- The strict local minimizer $x^\diamond = (0, 5)$ is asymptotically KKT-stationary for
`mpvcImplicitProgram`. -/
theorem isAKKTStationary_mpvcImplicitProgram_zero_five :
    mpvcImplicitProgram.IsAKKTStationary (WithLp.toLp 2 ![0, 5]) := by
  exact standingAssumptions_mpvcImplicitProgram.isAKKTStationary_of_isLocalMin
    isLocalMin_mpvcImplicitProgram_zero_five

end Papers.arxiv_2302_00363
