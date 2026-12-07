module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Mukherjee, Ruikun Zhou, Haocheng
   Chang, Jun Liu, "Harmonic Control Lyapunov Barrier Functions for Constrained Optimal Control
   with Reach-Avoid Specifications", arXiv:2310.02869 (v2), https://arxiv.org/abs/2310.02869.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2310_02869.ExamplesAndSystems

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.LogNorm
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Counterexamples and Sharpness Witnesses for `arXiv:2310.02869v2`

Executable counterexamples and sharpness witnesses documenting the source discrepancies identified
in `root.tex` (for `README.md#formalization-notes`). All proofs
use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2310_02869.thm4_counterexample_uncontrolled_frontier`:
  Theorem 4 (`root.tex` lines 191--199) fails when $\partial\mathcal{S} \not\subseteq
  \mathcal{S}_{\mathrm{unsafe}}$, since $V = c$ on $\partial\mathcal{S} \setminus
  \mathcal{S}_{\mathrm{unsafe}}$ violates $V(s) < c$ on $\mathcal{S} \setminus
  \mathcal{S}_{\mathrm{unsafe}}$.
* `Papers.arxiv_2310_02869.thm4_counterexample_disconnected_component`:
  Theorem 4 fails when $\mathcal{S}_{\mathrm{safe}}^{\circ}$ has a connected component whose
  boundary does not meet $\overline{\mathcal{S}_{\mathrm{goal}}}$, allowing $V \equiv c$ on that
  component.
* `Papers.arxiv_2310_02869.thm4_counterexample_closure_goal_boundary`:
  Theorem 4's strict positivity $0 < V(s)$ holds on $\mathcal{S} \setminus
  \overline{\mathcal{S}_{\mathrm{goal}}}$ rather than $\mathcal{S} \setminus
  \mathcal{S}_{\mathrm{goal}}$ whenever $\partial\mathcal{S}_{\mathrm{goal}} \not\subseteq
  \mathcal{S}_{\mathrm{goal}}$.
* `Papers.arxiv_2310_02869.prop1_counterexample_scaling_nonuniqueness`:
  Proposition 1 (`root.tex` lines 200--213) fails to give uniqueness unless the barrier level
  $c > 0$ is fixed, because rescaling $V \mapsto \alpha V$ ($\alpha > 0$) rescales $c \mapsto
  \alpha c$.
* `Papers.arxiv_2310_02869.prop1_counterexample_overlapping_boundary`:
  Proposition 1 fails to give existence when $\overline{\mathcal{S}_{\mathrm{goal}}} \cap
  \mathcal{S}_{\mathrm{unsafe}} \neq \emptyset$.
* `Papers.arxiv_2310_02869.prop1_counterexample_punctured_disk_no_existence`:
  Proposition 1 fails to give existence on a punctured 2D disk where $\mathcal{S}_{\mathrm{unsafe}}$
  contains an isolated interior point $\{0\}$ (removable singularity / non-regular boundary).
* `Papers.arxiv_2310_02869.thm5_sharpness_noncompact_control`:
  Theorem 5 (`root.tex` lines 259--296) requires attainment of the control infimum (e.g., via
  compactness of $U$ and continuity of $u \mapsto \langle f(x, u), \nabla V(x) \rangle$); for
  $U = \mathbb{R}$, no feedback controller $\pi^*(x) \in U$ attains the infimum.
* `Papers.arxiv_2310_02869.remark1_poisson_minus_six_strict_max_at_zero`,
  `Papers.arxiv_2310_02869.remark1_poisson_plus_six_strict_min_at_zero`:
  Remark 1 (`root.tex` lines 374--376) reverses the sign of Poisson's equation: $\Delta V = -6$
  (superharmonic) permits strict interior maxima rather than minima, whereas $\Delta W = +6$
  (subharmonic) permits strict interior minima.
* `Papers.arxiv_2310_02869.carRobotPaperW`,
  `Papers.arxiv_2310_02869.carRobot_paperFormula_violates_lower_bound`,
  `Papers.arxiv_2310_02869.carRobot_paperFormula_violates_upper_bound`:
  the printed steering-rate formula (`root.tex` line 670) violates the CarRobot control
  constraint $|v| \le |w| \le 1$.
* `Papers.arxiv_2310_02869.problem1Goal_not_isReachAvoidPartition`,
  `Papers.arxiv_2310_02869.problem2Goal_not_isReachAvoidPartition`,
  `Papers.arxiv_2310_02869.quad2dGoal_not_isReachAvoidPartition`,
  `Papers.arxiv_2310_02869.quad2d_not_exists_isHarmonicCLBFWith`:
  Section 4's printed closed goal rectangles (`root.tex` lines 390, 479, 537) violate Section 2's
  `IsOpen SGoal` requirement, and in the 2D Quadrotor benchmark `quad2dGoal` ($= \overline{
  \mathrm{quad2dGoalOpen}}$) overlaps `quad2dUnsafe`.
-/

public section

namespace Papers.arxiv_2310_02869

open InnerProductSpace Metric Set Filter Topology
open scoped RealInnerProductSpace

section Helpers

private lemma harmonicOnNhd_clm_add_const {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L : E →L[ℝ] ℝ) (b : ℝ) (s : Set E) :
    HarmonicOnNhd (fun x ↦ L x + b) s := by
  have hcd : ContDiff ℝ 2 (fun x ↦ L x + b) :=
    (L.contDiff.add contDiff_const).of_le le_top
  have hfd : fderiv ℝ (fun x ↦ L x + b) = fun _ ↦ L := by
    ext x : 1
    exact (L.hasFDerivAt.add_const b).fderiv
  have huniv : HarmonicOnNhd (fun x ↦ L x + b) Set.univ := by
    rw [harmonicOnNhd_iff_contDiffOn_laplacian_eq_zero isOpen_univ]
    refine ⟨hcd.contDiffOn, fun x _ ↦ ?_⟩
    rw [TauCeti.laplacian_eq_traceL, hfd]
    simp
  exact huniv.mono (subset_univ s)

private lemma harmonicOnNhd_coord0_affine (a b : ℝ) (s : Set (EuclideanSpace ℝ (Fin 1))) :
    HarmonicOnNhd (fun x : EuclideanSpace ℝ (Fin 1) ↦ a * x 0 + b) s := by
  have h := harmonicOnNhd_clm_add_const (a • EuclideanSpace.proj (0 : Fin 1)) b s
  convert h using 2
  simp

private lemma continuous_coord0 :
    Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
  (EuclideanSpace.proj (0 : Fin 1)).continuous

private lemma single0_fin1_apply (t : ℝ) :
    (EuclideanSpace.single (0 : Fin 1) t) 0 = t := by
  simp

private lemma norm_eq_abs_coord0 (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private lemma norm_single_fin2 (r : ℝ) :
    ‖EuclideanSpace.single (0 : Fin 2) r‖ = |r| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private lemma coord0_Icc_isCompact (a b : ℝ) :
    IsCompact {x : EuclideanSpace ℝ (Fin 1) | a ≤ x 0 ∧ x 0 ≤ b} := by
  have hcl : IsClosed {x : EuclideanSpace ℝ (Fin 1) | a ≤ x 0 ∧ x 0 ≤ b} := by
    simpa [Set.Icc] using isClosed_Icc.preimage continuous_coord0
  refine Metric.isCompact_of_isClosed_isBounded hcl (isBounded_iff_forall_norm_le.mpr ?_)
  refine ⟨max |a| |b|, fun x hx ↦ ?_⟩
  rw [norm_eq_abs_coord0, abs_le]
  rcases hx with ⟨hxa, hxb⟩
  have ha1 : -max |a| |b| ≤ a := by
    linarith [neg_abs_le a, le_max_left |a| |b|]
  have hb1 : b ≤ max |a| |b| := le_trans (le_abs_self b) (le_max_right |a| |b|)
  exact ⟨by linarith, by linarith⟩

private lemma coord0_Ioo_isOpen (a b : ℝ) :
    IsOpen {x : EuclideanSpace ℝ (Fin 1) | a < x 0 ∧ x 0 < b} := by
  simpa [Set.Ioo] using isOpen_Ioo.preimage continuous_coord0

private lemma coord0_singleton_isCompact (a : ℝ) :
    IsCompact {x : EuclideanSpace ℝ (Fin 1) | x 0 = a} := by
  have heq : {x : EuclideanSpace ℝ (Fin 1) | x 0 = a} = {EuclideanSpace.single 0 a} := by
    ext x
    simp only [mem_ofPred_eq, mem_singleton_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
    ext i
    fin_cases i
    simpa using h
  rw [heq]
  exact isCompact_singleton

private lemma interior_coord0_Icc (a b : ℝ) :
    interior {x : EuclideanSpace ℝ (Fin 1) | a ≤ x 0 ∧ x 0 ≤ b} =
      {x : EuclideanSpace ℝ (Fin 1) | a < x 0 ∧ x 0 < b} := by
  refine Subset.antisymm ?_
    (interior_maximal (fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩) (coord0_Ioo_isOpen a b))
  intro x hx
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
  obtain ⟨r, hr, hball⟩ := hx
  have h1 : x + EuclideanSpace.single 0 (r / 2) ∈ ball x r := by
    rw [mem_ball, dist_self_add_left, norm_eq_abs_coord0, single0_fin1_apply,
      abs_of_pos (half_pos hr)]
    linarith
  have h2 : x - EuclideanSpace.single 0 (r / 2) ∈ ball x r := by
    rw [mem_ball, dist_self_sub_left, norm_eq_abs_coord0, single0_fin1_apply,
      abs_of_pos (half_pos hr)]
    linarith
  have hm1 := hball h1
  have hm2 := hball h2
  simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.sub_apply, single0_fin1_apply] at hm1 hm2
  exact ⟨by linarith [hm2.1], by linarith [hm1.2]⟩

private lemma closure_coord0_Ioo {a b : ℝ} (hab : a < b) :
    closure {x : EuclideanSpace ℝ (Fin 1) | a < x 0 ∧ x 0 < b} =
      {x : EuclideanSpace ℝ (Fin 1) | a ≤ x 0 ∧ x 0 ≤ b} := by
  refine Subset.antisymm
    (closure_minimal (fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩) (coord0_Icc_isCompact a b).isClosed) ?_
  intro x ⟨hxa, hxb⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  let m : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 ((a + b) / 2)
  let θ : ℝ := min (1 / 2) (ε / (2 * (‖m - x‖ + 1)))
  have hden : 0 < 2 * (‖m - x‖ + 1) := by positivity
  have hθpos : 0 < θ := lt_min (by norm_num) (div_pos hε hden)
  have hθlt : θ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let y : EuclideanSpace ℝ (Fin 1) := (1 - θ) • x + θ • m
  have hy0 : y 0 = (1 - θ) * x 0 + θ * ((a + b) / 2) := by
    simp [y, m]
  refine ⟨y, ?_, ?_⟩
  · simp only [mem_ofPred_eq, hy0]
    exact ⟨by nlinarith, by nlinarith⟩
  · have hdiff : y - x = θ • (m - x) := by
      simp only [y]
      module
    rw [dist_comm, dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg hθpos.le]
    have hθle : θ ≤ ε / (2 * (‖m - x‖ + 1)) := min_le_right _ _
    have hmul : θ * (2 * (‖m - x‖ + 1)) ≤ ε := (le_div_iff₀ hden).mp hθle
    nlinarith [norm_nonneg (m - x)]

private lemma frontier_coord0_Icc {a b : ℝ} (hab : a < b) :
    frontier {x : EuclideanSpace ℝ (Fin 1) | a ≤ x 0 ∧ x 0 ≤ b} =
      {x : EuclideanSpace ℝ (Fin 1) | x 0 = a ∨ x 0 = b} := by
  rw [(coord0_Icc_isCompact a b).isClosed.frontier_eq, interior_coord0_Icc]
  ext x
  simp only [Set.mem_sdiff, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, hnot⟩
    by_cases hxa : x 0 = a
    · exact Or.inl hxa
    · right
      have hgt : a < x 0 := lt_of_le_of_ne h1 (Ne.symm hxa)
      by_contra hxb
      exact hnot ⟨hgt, lt_of_le_of_ne h2 hxb⟩
  · rintro (rfl | rfl) <;> refine ⟨⟨by linarith, by linarith⟩, fun h ↦ by linarith [h.1, h.2]⟩

end Helpers

section Theorem4Counterexamples

/-- **Theorem 4 counterexample (uncontrolled domain frontier)**: on $\mathcal{S} = [-1, 1]$,
$\mathcal{S}_{\mathrm{goal}} = (-1/2, 1/2)$, and $\mathcal{S}_{\mathrm{unsafe}} = \emptyset$,
the piecewise-affine function $V(x) = \max(0, 2|x_0| - 1)$ is a harmonic CLBF with barrier level
$c = 1$, yet at $x_1 = 1 \in \partial\mathcal{S} \subseteq \mathcal{S} \setminus
\mathcal{S}_{\mathrm{unsafe}}$ we have $V(x_1) = 1 = c$, violating Theorem 4's claim that
$V(s) < c$ for all $s \in \mathcal{S} \setminus \mathcal{S}_{\mathrm{unsafe}}$. -/
theorem thm4_counterexample_uncontrolled_frontier :
    let S : Set (EuclideanSpace ℝ (Fin 1)) := {x | -1 ≤ x 0 ∧ x 0 ≤ 1}
    let SGoal : Set (EuclideanSpace ℝ (Fin 1)) := {x | -(1 / 2 : ℝ) < x 0 ∧ x 0 < 1 / 2}
    let SUnsafe : Set (EuclideanSpace ℝ (Fin 1)) := ∅
    let V : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ max 0 (2 * |x 0| - 1)
    IsReachAvoidPartition S SGoal SUnsafe ∧
      IsHarmonicCLBFWith S SGoal SUnsafe V 1 ∧
      EuclideanSpace.single 0 1 ∈ S \ SUnsafe ∧
      V (EuclideanSpace.single 0 1) = 1 := by
  intro S SGoal SUnsafe V
  have hpart : IsReachAvoidPartition S SGoal SUnsafe :=
    { isCompact_state := coord0_Icc_isCompact (-1) 1
      goal_subset := fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
      isOpen_goal := coord0_Ioo_isOpen (-(1 / 2)) (1 / 2)
      unsafe_subset := empty_subset _
      isCompact_unsafe := isCompact_empty }
  have hVcont : Continuous V :=
    continuous_const.max
      ((continuous_const.mul (continuous_abs.comp continuous_coord0)).sub continuous_const)
  have hclG : closure SGoal = {x : EuclideanSpace ℝ (Fin 1) | -(1 / 2 : ℝ) ≤ x 0 ∧ x 0 ≤ 1 / 2} :=
    closure_coord0_Ioo (by norm_num)
  have hfrS : frontier S = {x : EuclideanSpace ℝ (Fin 1) | x 0 = -1 ∨ x 0 = 1} :=
    frontier_coord0_Icc (by norm_num)
  have hharm : HarmonicOnNhd V (safeInterior S SGoal SUnsafe) := by
    intro x hx
    rw [mem_safeInterior, interior_coord0_Icc, hclG] at hx
    simp only [SUnsafe, mem_empty_iff_false, not_false_eq_true, and_true, mem_ofPred_eq,
      not_and_or, not_le] at hx
    rcases hx with ⟨⟨hxlo, hxhi⟩, hlt | hgt⟩
    · have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 1) | y 0 < -(1 / 2 : ℝ)} :=
        isOpen_Iio.preimage continuous_coord0
      have hxmem : x ∈ {y : EuclideanSpace ℝ (Fin 1) | y 0 < -(1 / 2 : ℝ)} := hlt
      refine (harmonicAt_congr_nhds ?_).mpr
        (harmonicOnNhd_coord0_affine (-2) (-1) _ x hxmem)
      filter_upwards [hopen.mem_nhds hxmem] with y hy
      have hy0 : y 0 < 0 := by
        change y 0 < -(1 / 2 : ℝ) at hy
        linarith
      simp only [V, abs_of_neg hy0]
      have hle : (0 : ℝ) ≤ 2 * -y 0 - 1 := by
        change y 0 < -(1 / 2 : ℝ) at hy
        linarith
      rw [max_eq_right hle]
      ring
    · have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 1) | (1 / 2 : ℝ) < y 0} :=
        isOpen_Ioi.preimage continuous_coord0
      have hxmem : x ∈ {y : EuclideanSpace ℝ (Fin 1) | (1 / 2 : ℝ) < y 0} := hgt
      refine (harmonicAt_congr_nhds ?_).mpr
        (harmonicOnNhd_coord0_affine 2 (-1) _ x hxmem)
      filter_upwards [hopen.mem_nhds hxmem] with y hy
      have hy0 : 0 < y 0 := by
        change (1 / 2 : ℝ) < y 0 at hy
        linarith
      simp only [V, abs_of_pos hy0]
      have hle : (0 : ℝ) ≤ 2 * y 0 - 1 := by
        change (1 / 2 : ℝ) < y 0 at hy
        linarith
      rw [max_eq_right hle]
      ring
  have hV0 : EqOn V 0 (closure SGoal) := by
    intro x hx
    rw [hclG] at hx
    have habs : |x 0| ≤ 1 / 2 := abs_le.mpr hx
    simp only [V, Pi.zero_apply]
    exact max_eq_left (by linarith)
  have hVc : EqOn V (Function.const _ 1) (frontier S ∪ SUnsafe) := by
    intro x hx
    simp only [hfrS, SUnsafe, union_empty, mem_ofPred_eq] at hx
    rcases hx with h | h <;> (simp [V, h]; norm_num)
  refine ⟨hpart, ⟨zero_lt_one, hVcont.continuousOn, hharm, hV0, hVc⟩, ?_, ?_⟩
  · simp [S, SUnsafe]
  · simp [V]
    norm_num

/-- **Theorem 4 counterexample (disconnected safe interior)**: on $\mathcal{S} = [-3, 3]$,
$\mathcal{S}_{\mathrm{goal}} = (-5/2, -2)$, and $\mathcal{S}_{\mathrm{unsafe}} = \{-3\} \cup
[-1, 1] \cup \{3\}$, all boundary hypotheses $\partial\mathcal{S} \subseteq
\mathcal{S}_{\mathrm{unsafe}}$ and $\overline{\mathcal{S}_{\mathrm{goal}}} \cap
(\partial\mathcal{S} \cup \mathcal{S}_{\mathrm{unsafe}}) = \emptyset$ hold, yet
$\mathcal{S}_{\mathrm{safe}}^{\circ} = (-3, -5/2) \cup (-2, -1) \cup (1, 3)$ is disconnected and
the harmonic CLBF $V$ with $c = 1$ satisfies $V(s) = 1 = c$ throughout $(1, 3) \subseteq
\mathcal{S} \setminus \mathcal{S}_{\mathrm{unsafe}}$. -/
theorem thm4_counterexample_disconnected_component :
    let S : Set (EuclideanSpace ℝ (Fin 1)) := {x | -3 ≤ x 0 ∧ x 0 ≤ 3}
    let SGoal : Set (EuclideanSpace ℝ (Fin 1)) := {x | -(5 / 2 : ℝ) < x 0 ∧ x 0 < -2}
    let SUnsafe : Set (EuclideanSpace ℝ (Fin 1)) :=
      {x | x 0 = -3} ∪ {x | -1 ≤ x 0 ∧ x 0 ≤ 1} ∪ {x | x 0 = 3}
    let V : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦
      if x 0 ≤ -(5 / 2 : ℝ) then -2 * x 0 - 5
      else if x 0 ≤ -2 then 0
      else if x 0 ≤ -1 then x 0 + 2
      else 1
    IsReachAvoidPartition S SGoal SUnsafe ∧
      IsHarmonicCLBFWith S SGoal SUnsafe V 1 ∧
      ∀ s : EuclideanSpace ℝ (Fin 1), 1 < s 0 ∧ s 0 < 3 → s ∈ S \ SUnsafe ∧ V s = 1 := by
  intro S SGoal SUnsafe V
  have hpart : IsReachAvoidPartition S SGoal SUnsafe :=
    { isCompact_state := coord0_Icc_isCompact (-3) 3
      goal_subset := fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
      isOpen_goal := coord0_Ioo_isOpen (-(5 / 2)) (-2)
      unsafe_subset := by
        intro x hx
        rcases hx with (hx | hx) | hx
        · rw [mem_ofPred_eq] at hx
          rw [mem_ofPred_eq, hx]
          norm_num
        · exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
        · rw [mem_ofPred_eq] at hx
          rw [mem_ofPred_eq, hx]
          norm_num
      isCompact_unsafe :=
        ((coord0_singleton_isCompact (-3)).union (coord0_Icc_isCompact (-1) 1)).union
          (coord0_singleton_isCompact 3) }
  have hVcont : Continuous V := by
    have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ -2 * x 0 - 5) :=
      (continuous_const.mul continuous_coord0).sub continuous_const
    have h3 : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 + 2) :=
      continuous_coord0.add continuous_const
    have h23 : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ if x 0 ≤ -1 then x 0 + 2 else 1) :=
      h3.if_le continuous_const continuous_coord0 continuous_const (fun x hx ↦ by
        change x 0 = -1 at hx
        linarith)
    have h123 : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦
        if x 0 ≤ -2 then 0 else if x 0 ≤ -1 then x 0 + 2 else 1) :=
      continuous_const.if_le h23 continuous_coord0 continuous_const (fun x hx ↦ by
        change x 0 = -2 at hx
        rw [hx]
        norm_num)
    exact h1.if_le h123 continuous_coord0 continuous_const (fun x hx ↦ by
      change x 0 = -(5 / 2 : ℝ) at hx
      rw [hx]
      norm_num)
  have hclG : closure SGoal = {x : EuclideanSpace ℝ (Fin 1) | -(5 / 2 : ℝ) ≤ x 0 ∧ x 0 ≤ -2} :=
    closure_coord0_Ioo (by norm_num)
  have hfrS : frontier S = {x : EuclideanSpace ℝ (Fin 1) | x 0 = -3 ∨ x 0 = 3} :=
    frontier_coord0_Icc (by norm_num)
  have hharm : HarmonicOnNhd V (safeInterior S SGoal SUnsafe) := by
    intro x hx
    rw [mem_safeInterior, interior_coord0_Icc, hclG] at hx
    simp only [SUnsafe, mem_union, mem_ofPred_eq, not_or, not_and_or, not_le] at hx
    rcases hx with ⟨⟨hxlo, hxhi⟩, hG, ⟨hxne3, hxmid⟩, hxne3'⟩
    rcases hG with hlt52 | hgt2
    · have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 1) | y 0 < -(5 / 2 : ℝ)} :=
        isOpen_Iio.preimage continuous_coord0
      have hxmem : x ∈ {y : EuclideanSpace ℝ (Fin 1) | y 0 < -(5 / 2 : ℝ)} := hlt52
      refine (harmonicAt_congr_nhds ?_).mpr
        (harmonicOnNhd_coord0_affine (-2) (-5) _ x hxmem)
      filter_upwards [hopen.mem_nhds hxmem] with y hy
      change y 0 < -(5 / 2 : ℝ) at hy
      simp [V, hy.le]
      ring
    · rcases hxmid with hlt1 | hgt1
      · have hopen := coord0_Ioo_isOpen (-2) (-1)
        have hxmem : x ∈ {y : EuclideanSpace ℝ (Fin 1) | -2 < y 0 ∧ y 0 < -1} := ⟨hgt2, hlt1⟩
        refine (harmonicAt_congr_nhds ?_).mpr
          (harmonicOnNhd_coord0_affine 1 2 _ x hxmem)
        filter_upwards [hopen.mem_nhds hxmem] with y ⟨hy1, hy2⟩
        have hn1 : ¬ y 0 ≤ -(5 / 2 : ℝ) := by linarith
        have hn2 : ¬ y 0 ≤ -2 := by linarith
        simp [V, hn1, hn2, hy2.le]
      · have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 1) | (-1 : ℝ) < y 0} :=
          isOpen_Ioi.preimage continuous_coord0
        have hxmem : x ∈ {y : EuclideanSpace ℝ (Fin 1) | (-1 : ℝ) < y 0} := by
          change (-1 : ℝ) < x 0
          linarith
        refine (harmonicAt_congr_nhds ?_).mpr
          (harmonicOnNhd_const (1 : ℝ) x hxmem)
        filter_upwards [hopen.mem_nhds hxmem] with y hy
        change (-1 : ℝ) < y 0 at hy
        have hn1 : ¬ y 0 ≤ -(5 / 2 : ℝ) := by linarith
        have hn2 : ¬ y 0 ≤ -2 := by linarith
        have hn3 : ¬ y 0 ≤ -1 := by linarith
        simp [V, hn1, hn2, hn3]
  have hV0 : EqOn V 0 (closure SGoal) := by
    intro x hx
    rw [hclG] at hx
    rcases hx with ⟨hx1, hx2⟩
    by_cases h52 : x 0 ≤ -(5 / 2 : ℝ)
    · have heq : x 0 = -(5 / 2 : ℝ) := le_antisymm h52 hx1
      simp [V, heq]
      norm_num
    · simp [V, h52, hx2]
  have hVc : EqOn V (Function.const _ 1) (frontier S ∪ SUnsafe) := by
    intro x hx
    rcases hx with hxF | ((hx3 | hxmid) | hx3')
    · rw [hfrS] at hxF
      rcases hxF with h | h <;> (dsimp [V]; rw [h]; norm_num)
    · rw [mem_ofPred_eq] at hx3
      dsimp [V]
      rw [hx3]
      norm_num
    · rw [mem_ofPred_eq] at hxmid
      by_cases h1 : x 0 ≤ -1
      · have heq : x 0 = -1 := le_antisymm h1 hxmid.1
        dsimp [V]
        rw [heq]
        norm_num
      · have hn1 : ¬ x 0 ≤ -(5 / 2 : ℝ) := by linarith [hxmid.1]
        have hn2 : ¬ x 0 ≤ -2 := by linarith [hxmid.1]
        simp [V, hn1, hn2, h1]
    · rw [mem_ofPred_eq] at hx3'
      dsimp [V]
      rw [hx3']
      norm_num
  refine ⟨hpart, ⟨zero_lt_one, hVcont.continuousOn, hharm, hV0, hVc⟩, fun s ⟨hs1, hs3⟩ ↦ ?_⟩
  refine ⟨⟨⟨by linarith, by linarith⟩, ?_⟩, ?_⟩
  · simp only [SUnsafe, mem_union, mem_ofPred_eq, not_or, not_and_or, not_le]
    exact ⟨⟨by linarith, Or.inr hs1⟩, by linarith⟩
  · have hn1 : ¬ s 0 ≤ -(5 / 2 : ℝ) := by linarith
    have hn2 : ¬ s 0 ≤ -2 := by linarith
    have hn3 : ¬ s 0 ≤ -1 := by linarith
    simp [V, hn1, hn2, hn3]

/-- **Theorem 4 counterexample (closure boundary of open goal)**: on $\mathcal{S} = [-2, 2]$,
$\mathcal{S}_{\mathrm{goal}} = (-1, 1)$, and $\mathcal{S}_{\mathrm{unsafe}} = \{-2, 2\}$, the
harmonic CLBF $V(x) = \max(0, |x_0| - 1)$ with $c = 1$ vanishes at $x_1 = 1 \in \partial
\mathcal{S}_{\mathrm{goal}} \subseteq \mathcal{S} \setminus \mathcal{S}_{\mathrm{goal}}$,
violating Theorem 4's literal claim that $0 < V(s)$ on $\mathcal{S} \setminus
\mathcal{S}_{\mathrm{goal}}$. -/
theorem thm4_counterexample_closure_goal_boundary :
    let S : Set (EuclideanSpace ℝ (Fin 1)) := {x | -2 ≤ x 0 ∧ x 0 ≤ 2}
    let SGoal : Set (EuclideanSpace ℝ (Fin 1)) := {x | -1 < x 0 ∧ x 0 < 1}
    let SUnsafe : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 = -2 ∨ x 0 = 2}
    let V : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ max 0 (|x 0| - 1)
    IsReachAvoidPartition S SGoal SUnsafe ∧
      IsHarmonicCLBFWith S SGoal SUnsafe V 1 ∧
      EuclideanSpace.single 0 1 ∈ S \ SGoal ∧
      V (EuclideanSpace.single 0 1) = 0 := by
  intro S SGoal SUnsafe V
  have hpart : IsReachAvoidPartition S SGoal SUnsafe :=
    { isCompact_state := coord0_Icc_isCompact (-2) 2
      goal_subset := fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
      isOpen_goal := coord0_Ioo_isOpen (-1) 1
      unsafe_subset := by
        intro x hx
        rcases hx with h | h <;> simp [S, h]
      isCompact_unsafe := by
        have heq : SUnsafe =
            {x : EuclideanSpace ℝ (Fin 1) | x 0 = -2} ∪ {x | x 0 = 2} := by
          ext x
          rfl
        rw [heq]
        exact (coord0_singleton_isCompact (-2)).union (coord0_singleton_isCompact 2) }
  have hVcont : Continuous V :=
    continuous_const.max ((continuous_abs.comp continuous_coord0).sub continuous_const)
  have hclG : closure SGoal = {x : EuclideanSpace ℝ (Fin 1) | -1 ≤ x 0 ∧ x 0 ≤ 1} :=
    closure_coord0_Ioo (by norm_num)
  have hfrS : frontier S = {x : EuclideanSpace ℝ (Fin 1) | x 0 = -2 ∨ x 0 = 2} :=
    frontier_coord0_Icc (by norm_num)
  have hharm : HarmonicOnNhd V (safeInterior S SGoal SUnsafe) := by
    intro x hx
    rw [mem_safeInterior, interior_coord0_Icc, hclG] at hx
    simp only [SUnsafe, mem_ofPred_eq, not_or, not_and_or, not_le] at hx
    rcases hx with ⟨⟨hxlo, hxhi⟩, hlt | hgt, _⟩
    · have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 1) | y 0 < -1} :=
        isOpen_Iio.preimage continuous_coord0
      have hxmem : x ∈ {y : EuclideanSpace ℝ (Fin 1) | y 0 < -1} := hlt
      refine (harmonicAt_congr_nhds ?_).mpr
        (harmonicOnNhd_coord0_affine (-1) (-1) _ x hxmem)
      filter_upwards [hopen.mem_nhds hxmem] with y hy
      have hy0 : y 0 < 0 := by
        change y 0 < -1 at hy
        linarith
      simp only [V, abs_of_neg hy0]
      have hle : (0 : ℝ) ≤ -y 0 - 1 := by
        change y 0 < -1 at hy
        linarith
      rw [max_eq_right hle]
      ring
    · have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 1) | (1 : ℝ) < y 0} :=
        isOpen_Ioi.preimage continuous_coord0
      have hxmem : x ∈ {y : EuclideanSpace ℝ (Fin 1) | (1 : ℝ) < y 0} := hgt
      refine (harmonicAt_congr_nhds ?_).mpr
        (harmonicOnNhd_coord0_affine 1 (-1) _ x hxmem)
      filter_upwards [hopen.mem_nhds hxmem] with y hy
      have hy0 : 0 < y 0 := by
        change (1 : ℝ) < y 0 at hy
        linarith
      simp only [V, abs_of_pos hy0]
      have hle : (0 : ℝ) ≤ y 0 - 1 := by
        change (1 : ℝ) < y 0 at hy
        linarith
      rw [max_eq_right hle]
      ring
  have hV0 : EqOn V 0 (closure SGoal) := by
    intro x hx
    rw [hclG] at hx
    have habs : |x 0| ≤ 1 := abs_le.mpr hx
    simp only [V, Pi.zero_apply]
    exact max_eq_left (by linarith)
  have hVc : EqOn V (Function.const _ 1) (frontier S ∪ SUnsafe) := by
    intro x hx
    rw [hfrS] at hx
    rcases hx with (h | h) | (h | h) <;> (simp [V, h]; norm_num)
  refine ⟨hpart, ⟨zero_lt_one, hVcont.continuousOn, hharm, hV0, hVc⟩, ?_, ?_⟩
  · simp [S, SGoal]
    norm_num
  · simp [V]

end Theorem4Counterexamples

section Proposition1Counterexamples

/-- **Proposition 1 counterexample (scaling non-uniqueness)**: when the barrier level $c > 0$ is
not fixed in Definition `def:harmonicclbf`, $V_1(x) = \max(0, |x_0| - 1)$ ($c = 1$) and
$V_2(x) = 2 V_1(x)$ ($c = 2$) are two distinct harmonic CLBFs for the same reach-avoid
partition. -/
theorem prop1_counterexample_scaling_nonuniqueness :
    let S : Set (EuclideanSpace ℝ (Fin 1)) := {x | -2 ≤ x 0 ∧ x 0 ≤ 2}
    let SGoal : Set (EuclideanSpace ℝ (Fin 1)) := {x | -1 < x 0 ∧ x 0 < 1}
    let SUnsafe : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 = -2 ∨ x 0 = 2}
    let V₁ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ max 0 (|x 0| - 1)
    let V₂ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 2 * V₁ x
    IsReachAvoidPartition S SGoal SUnsafe ∧
      IsHarmonicCLBF S SGoal SUnsafe V₁ ∧
      IsHarmonicCLBF S SGoal SUnsafe V₂ ∧
      V₁ ≠ V₂ := by
  intro S SGoal SUnsafe V₁ V₂
  obtain ⟨hpart, hV₁, -, -⟩ := thm4_counterexample_closure_goal_boundary
  have hV₂ : IsHarmonicCLBFWith S SGoal SUnsafe V₂ 2 :=
    { c_pos := by norm_num
      continuousOn_state := continuousOn_const.mul hV₁.continuousOn_state
      harmonicOnNhd_safeInterior := hV₁.harmonicOnNhd_safeInterior.const_smul (c := (2 : ℝ))
      eq_zero_closure_goal := fun x hx ↦ by
        have h0 : V₁ x = 0 := hV₁.eq_zero_closure_goal hx
        dsimp [V₂]
        rw [h0]
        norm_num
      eq_c_frontier_union_unsafe := fun x hx ↦ by
        have hc : V₁ x = 1 := hV₁.eq_c_frontier_union_unsafe hx
        dsimp [V₂]
        rw [hc]
        norm_num }
  refine ⟨hpart, hV₁.to_isHarmonicCLBF, hV₂.to_isHarmonicCLBF, fun heq ↦ ?_⟩
  have hval := congrFun heq (EuclideanSpace.single 0 2)
  simp [V₁, V₂] at hval
  linarith

/-- **Proposition 1 counterexample (overlapping goal and unsafe closures)**: when
$\overline{\mathcal{S}_{\mathrm{goal}}} \cap \mathcal{S}_{\mathrm{unsafe}} \neq \emptyset$
(here $0 \in \overline{(-1, 0)} \cap \{-1, 0, 1\}$), any harmonic CLBF would have to satisfy
$V(0) = 0$ and $V(0) = c > 0$ simultaneously, so no harmonic CLBF exists. -/
theorem prop1_counterexample_overlapping_boundary :
    let S : Set (EuclideanSpace ℝ (Fin 1)) := {x | -1 ≤ x 0 ∧ x 0 ≤ 1}
    let SGoal : Set (EuclideanSpace ℝ (Fin 1)) := {x | -1 < x 0 ∧ x 0 < 0}
    let SUnsafe : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 = -1 ∨ x 0 = 0 ∨ x 0 = 1}
    IsReachAvoidPartition S SGoal SUnsafe ∧
      ¬ ∃ V c, IsHarmonicCLBFWith S SGoal SUnsafe V c := by
  intro S SGoal SUnsafe
  have hpart : IsReachAvoidPartition S SGoal SUnsafe :=
    { isCompact_state := coord0_Icc_isCompact (-1) 1
      goal_subset := fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
      isOpen_goal := coord0_Ioo_isOpen (-1) 0
      unsafe_subset := by
        intro x hx
        rcases hx with h | h | h <;> simp [S, h]
      isCompact_unsafe := by
        have heq : SUnsafe =
            {x : EuclideanSpace ℝ (Fin 1) | x 0 = -1} ∪
              ({x | x 0 = 0} ∪ {x | x 0 = 1}) := by
          ext x
          rfl
        rw [heq]
        exact (coord0_singleton_isCompact (-1)).union
          ((coord0_singleton_isCompact 0).union (coord0_singleton_isCompact 1)) }
  refine ⟨hpart, ?_⟩
  rintro ⟨V, c, hV⟩
  have hclG : closure SGoal = {x : EuclideanSpace ℝ (Fin 1) | -1 ≤ x 0 ∧ x 0 ≤ 0} :=
    closure_coord0_Ioo (by norm_num)
  have h0G : (0 : EuclideanSpace ℝ (Fin 1)) ∈ closure SGoal := by
    rw [hclG]
    simp
  have h0U : (0 : EuclideanSpace ℝ (Fin 1)) ∈ SUnsafe := by
    simp [SUnsafe]
  have h1 : V 0 = 0 := hV.eq_zero_closure_goal h0G
  have h2 : V 0 = c := hV.eq_c_unsafe h0U
  linarith [hV.c_pos]

/-- **Proposition 1 counterexample (punctured 2D disk / non-regular boundary)**: in $\mathbb{R}^2$,
let $\mathcal{S} = \overline{B(0, 3)}$, $\mathcal{S}_{\mathrm{goal}} = B(0, 2) \setminus
\overline{B(0, 1)}$, and $\mathcal{S}_{\mathrm{unsafe}} = \partial B(0, 3) \cup \{0\}$. Although
$\overline{\mathcal{S}_{\mathrm{goal}}} \cap (\partial\mathcal{S} \cup
\mathcal{S}_{\mathrm{unsafe}}) = \emptyset$, the isolated unsafe point $\{0\}$ has zero
logarithmic capacity in $\mathbb{R}^2$, so no continuous harmonic CLBF exists. -/
theorem prop1_counterexample_punctured_disk_no_existence :
    let S : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 3
    let SGoal : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 2 \ closedBall 0 1
    let SUnsafe : Set (EuclideanSpace ℝ (Fin 2)) := sphere 0 3 ∪ {0}
    IsReachAvoidPartition S SGoal SUnsafe ∧
      Disjoint (closure SGoal) (frontier S ∪ SUnsafe) ∧
      ¬ ∃ V c, IsHarmonicCLBFWith S SGoal SUnsafe V c := by
  intro S SGoal SUnsafe
  have hpart : IsReachAvoidPartition S SGoal SUnsafe :=
    { isCompact_state := isCompact_closedBall 0 3
      goal_subset := fun x hx ↦ by
        rw [mem_closedBall, dist_zero_right]
        rw [Set.mem_sdiff, mem_ball, dist_zero_right] at hx
        linarith [hx.1]
      isOpen_goal := isOpen_ball.sdiff isClosed_closedBall
      unsafe_subset := union_subset sphere_subset_closedBall
        (singleton_subset_iff.mpr (mem_closedBall_self (by norm_num)))
      isCompact_unsafe := (isCompact_sphere 0 3).union isCompact_singleton }
  have hclG_sub : closure SGoal ⊆ closedBall 0 2 \ ball 0 1 := by
    refine closure_minimal (fun x hx ↦ ?_) (isClosed_closedBall.sdiff isOpen_ball)
    simp only [SGoal, Set.mem_sdiff, mem_ball, mem_closedBall, dist_zero_right, not_le] at hx ⊢
    exact ⟨hx.1.le, not_lt.mpr hx.2.le⟩
  have hfrS : frontier S = sphere 0 3 := frontier_closedBall' (0 : EuclideanSpace ℝ (Fin 2)) 3
  have hdisj : Disjoint (closure SGoal) (frontier S ∪ SUnsafe) := by
    refine Set.disjoint_left.mpr fun x hxG hxFU ↦ ?_
    have hxann := hclG_sub hxG
    simp only [Set.mem_sdiff, mem_closedBall, mem_ball, dist_zero_right, not_lt] at hxann
    rw [hfrS] at hxFU
    rcases hxFU with hx3 | (hx3 | hx0)
    · rw [mem_sphere_zero_iff_norm] at hx3
      linarith [hxann.1]
    · rw [mem_sphere_zero_iff_norm] at hx3
      linarith [hxann.1]
    · rw [mem_singleton_iff] at hx0
      subst hx0
      simp only [norm_zero] at hxann
      linarith [hxann.1]
  refine ⟨hpart, hdisj, ?_⟩
  rintro ⟨V, c, hV⟩
  have hsph1_clG : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ closure SGoal := by
    intro y hy
    rw [mem_sphere_zero_iff_norm] at hy
    rw [Metric.mem_closure_iff]
    intro ε hε
    let t : ℝ := 1 + min (ε / 2) (1 / 2)
    have ht1 : 1 < t := by
      have : 0 < min (ε / 2) (1 / 2) := lt_min (half_pos hε) (by norm_num)
      linarith
    have ht2 : t < 2 := by
      have : min (ε / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
      linarith
    refine ⟨t • y, ?_, ?_⟩
    · simp only [SGoal, Set.mem_sdiff, mem_ball, mem_closedBall, dist_zero_right, norm_smul, hy,
        Real.norm_of_nonneg (by linarith : 0 ≤ t), mul_one, not_le]
      exact ⟨ht2, ht1⟩
    · have hsub : t • y - y = (t - 1) • y := by module
      rw [dist_comm, dist_eq_norm, hsub, norm_smul, hy, mul_one,
        Real.norm_of_nonneg (by linarith)]
      have : min (ε / 2) (1 / 2) ≤ ε / 2 := min_le_left _ _
      linarith
  have hpunct_sub : ball (0 : EuclideanSpace ℝ (Fin 2)) 1 \ {0} ⊆
      safeInterior S SGoal SUnsafe := by
    intro x ⟨hx1, hx0⟩
    rw [mem_ball, dist_zero_right] at hx1
    rw [mem_singleton_iff] at hx0
    rw [mem_safeInterior, interior_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (by norm_num),
      mem_ball, dist_zero_right]
    simp only [SUnsafe, mem_union, mem_sphere_zero_iff_norm, mem_singleton_iff, not_or]
    refine ⟨by linarith, fun hxG ↦ ?_, ⟨by linarith, hx0⟩⟩
    have hxann := hclG_sub hxG
    simp only [Set.mem_sdiff, mem_ball, dist_zero_right, not_lt] at hxann
    linarith [hxann.2]
  let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 / 2)
  have hx₀_norm : ‖x₀‖ = 1 / 2 := by
    dsimp [x₀]
    rw [norm_single_fin2, abs_of_pos (by norm_num)]
  have hx₀_punct : x₀ ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 \ {0} := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_zero_right, hx₀_norm]
      norm_num
    · rw [mem_singleton_iff]
      intro h0
      rw [h0, norm_zero] at hx₀_norm
      norm_num at hx₀_norm
  have hx₀_bounds := hV.bounds_on_closure_safeInterior hpart (subset_closure (hpunct_sub hx₀_punct))
  by_cases hVx₀ : V x₀ = 0
  · let B : Set (EuclideanSpace ℝ (Fin 2)) := ball x₀ (1 / 2)
    have hB_sub : B ⊆ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 \ {0} := by
      intro y hy
      rw [mem_ball, dist_eq_norm] at hy
      refine ⟨?_, ?_⟩
      · rw [mem_ball, dist_zero_right]
        have htri : ‖y‖ ≤ ‖y - x₀‖ + ‖x₀‖ := by
          simpa using norm_add_le (y - x₀) x₀
        linarith
      · rw [mem_singleton_iff]
        intro hy0
        subst hy0
        rw [zero_sub, norm_neg, hx₀_norm] at hy
        linarith
    have hconst : EqOn V (Function.const _ (V x₀)) B :=
      strongMin_of_harmonicOnNhd isOpen_ball Metric.isPreconnected_ball
        (hV.harmonicOnNhd_safeInterior.mono (hB_sub.trans hpunct_sub))
        (mem_ball_self (by norm_num))
        (fun y hy ↦ by
          rw [hVx₀]
          exact (hV.bounds_on_closure_safeInterior hpart
            (subset_closure (hpunct_sub (hB_sub hy)))).1)
    let seq : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦
      EuclideanSpace.single 0 (1 / (n + 3 : ℝ))
    have hseq_B : ∀ n, seq n ∈ B := by
      intro n
      have hpos : (0 : ℝ) < n + 3 := by positivity
      have hlt : 1 / (n + 3 : ℝ) < 1 / 2 := by
        rw [div_lt_div_iff₀ hpos (by norm_num)]
        linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
      have hsub : seq n - x₀ = EuclideanSpace.single 0 (1 / (n + 3 : ℝ) - 1 / 2) := by
        ext i
        fin_cases i <;> simp [seq, x₀]
      rw [mem_ball, dist_eq_norm, hsub, norm_single_fin2, abs_of_neg (by linarith)]
      have : 0 < 1 / (n + 3 : ℝ) := div_pos zero_lt_one hpos
      linarith
    have hseq_tend : Tendsto seq atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨N, fun n hn ↦ ?_⟩
      have hpos : (0 : ℝ) < n + 3 := by positivity
      rw [dist_zero_right]
      dsimp [seq]
      rw [norm_single_fin2, abs_of_pos (div_pos zero_lt_one hpos), div_lt_iff₀ hpos]
      have h1 := (div_lt_iff₀ hε).mp hN
      have hNle : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
      nlinarith
    have hseq_S : ∀ n, seq n ∈ S := fun n ↦
      (safeInterior_subset_safeRegion S SGoal SUnsafe |>.trans
        (safeRegion_subset_state S SGoal SUnsafe)) (hpunct_sub (hB_sub (hseq_B n)))
    have h0S : (0 : EuclideanSpace ℝ (Fin 2)) ∈ S := mem_closedBall_self (by norm_num)
    have htendV : Tendsto (V ∘ seq) atTop (𝓝 (V 0)) :=
      (hV.continuousOn_state.continuousWithinAt h0S).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq hseq_tend
          (Eventually.of_forall hseq_S))
    have htend0 : Tendsto (V ∘ seq) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ by
        simp [Function.comp_apply, hconst (hseq_B n), hVx₀])
    have hV0_zero : V 0 = 0 := tendsto_nhds_unique htendV htend0
    have hV0_c : V 0 = c := hV.eq_c_unsafe (Or.inr (mem_singleton 0))
    linarith [hV.c_pos]
  · have hx₀_pos : 0 < V x₀ := lt_of_le_of_ne hx₀_bounds.1 (Ne.symm hVx₀)
    obtain ⟨N, hN⟩ := exists_nat_gt (c / V x₀)
    let δ : ℝ := (1 / 2 : ℝ) ^ (N + 2)
    have hδpos : 0 < δ := pow_pos (by norm_num) _
    have hδlt : δ < 1 / 2 := by
      have hpow : (1 / 2 : ℝ) ^ (N + 2) < (1 / 2 : ℝ) ^ 1 :=
        pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
      simpa [δ] using hpow
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 1 \ closedBall 0 δ
    have hΩopen : IsOpen Ω := isOpen_ball.sdiff isClosed_closedBall
    have hΩbdd : Bornology.IsBounded Ω := isBounded_ball.subset sdiff_subset
    have hclΩ : closure Ω ⊆ closedBall 0 1 \ ball 0 δ := by
      refine closure_minimal (fun y hy ↦ ?_) (isClosed_closedBall.sdiff isOpen_ball)
      simp only [Ω, Set.mem_sdiff, mem_ball, mem_closedBall, dist_zero_right, not_le] at hy ⊢
      exact ⟨hy.1.le, not_lt.mpr hy.2.le⟩
    have hfrΩ : frontier Ω ⊆ sphere 0 1 ∪ sphere 0 δ := by
      intro y hy
      rw [hΩopen.frontier_eq] at hy
      have hy1 := hclΩ hy.1
      simp only [Set.mem_sdiff, mem_closedBall, mem_ball, dist_zero_right, not_lt] at hy1
      simp only [Ω, Set.mem_sdiff, mem_ball, mem_closedBall, dist_zero_right, not_and_or, not_lt,
        not_le] at hy
      rcases hy.2 with hge1 | hleδ
      · exact Or.inl (mem_sphere_zero_iff_norm.mpr (le_antisymm hy1.1 hge1))
      · exact Or.inr (mem_sphere_zero_iff_norm.mpr (le_antisymm hleδ hy1.2))
    have hlogδ : Real.log δ = (N + 2 : ℝ) * Real.log (1 / 2) := by
      simp [δ, Real.log_pow]
    have hloghalf_neg : Real.log (1 / 2 : ℝ) < 0 :=
      Real.log_neg (by norm_num) (by norm_num)
    have hlogδ_ne : Real.log δ ≠ 0 := by
      rw [hlogδ]
      exact mul_ne_zero (by positivity) hloghalf_neg.ne
    let w : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (c / Real.log δ) * Real.log ‖y‖
    have hw_cont : ContinuousOn w (closure Ω) := by
      refine continuousOn_const.mul (Real.continuousOn_log.comp continuous_norm.continuousOn ?_)
      intro y hy
      have hy1 := hclΩ hy
      simp only [Set.mem_sdiff, mem_ball, dist_zero_right, not_lt] at hy1
      exact ne_of_gt (lt_of_lt_of_le hδpos hy1.2)
    have hw_harm : HarmonicOnNhd w Ω := by
      have hlog_harm : HarmonicOnNhd (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.log ‖y‖) ({0}ᶜ) := by
        simpa using TauCeti.harmonicOnNhd_log_norm_sub_of_finrank_eq_two
          (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) (0 : EuclideanSpace ℝ (Fin 2))
      have hΩ_ne0 : Ω ⊆ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) := by
        intro y hy h0
        simp only [Ω, Set.mem_sdiff, mem_closedBall, dist_zero_right] at hy
        rw [mem_singleton_iff] at h0
        subst h0
        simp only [norm_zero] at hy
        linarith
      exact (hlog_harm.mono hΩ_ne0).const_smul (c := c / Real.log δ)
    have hV_cont : ContinuousOn V (closure Ω) := by
      refine hV.continuousOn_state.mono fun y hy ↦ ?_
      have hy1 := (hclΩ hy).1
      rw [mem_closedBall, dist_zero_right] at hy1 ⊢
      linarith
    have hbdry : ∀ ⦃y⦄, y ∈ frontier Ω → (V - w) y ≤ 0 := by
      intro y hy
      simp only [Pi.sub_apply, sub_nonpos]
      rcases hfrΩ hy with hy1 | hyδ
      · have hVy : V y = 0 := hV.eq_zero_closure_goal (hsph1_clG hy1)
        rw [mem_sphere_zero_iff_norm] at hy1
        simp [w, hVy, hy1]
      · have hVy_le : V y ≤ c := by
          refine (hV.bounds_on_closure_safeInterior hpart (subset_closure (hpunct_sub ?_))).2
          rw [mem_sphere_zero_iff_norm] at hyδ
          refine ⟨?_, ?_⟩
          · rw [mem_ball, dist_zero_right, hyδ]
            linarith
          · rw [mem_singleton_iff]
            intro h0
            rw [h0, norm_zero] at hyδ
            linarith
        rw [mem_sphere_zero_iff_norm] at hyδ
        have hwy : w y = c := by
          simp only [w, hyδ]
          exact div_mul_cancel₀ c hlogδ_ne
        linarith
    have hx₀_Ω : x₀ ∈ Ω := by
      simp only [Ω, Set.mem_sdiff, mem_ball, mem_closedBall, dist_zero_right, hx₀_norm, not_le]
      exact ⟨by norm_num, hδlt⟩
    have hΩ_punct : Ω ⊆ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 \ {0} := by
      intro y hy
      simp only [Ω, Set.mem_sdiff, mem_ball, mem_closedBall, dist_zero_right, not_le] at hy ⊢
      refine ⟨hy.1, ?_⟩
      rw [mem_singleton_iff]
      intro h0
      subst h0
      simp only [norm_zero] at hy
      linarith
    have hle := le_of_harmonicOnNhd_le_frontier hΩopen hΩbdd (hV_cont.sub hw_cont)
      ((hV.harmonicOnNhd_safeInterior.mono (hΩ_punct.trans hpunct_sub)).sub hw_harm)
      hbdry (subset_closure hx₀_Ω)
    simp only [Pi.sub_apply, sub_nonpos, w, hx₀_norm, hlogδ] at hle
    have hdiv : c / ((N + 2 : ℝ) * Real.log (1 / 2)) * Real.log (1 / 2) = c / (N + 2 : ℝ) := by
      have hN2 : (N + 2 : ℝ) ≠ 0 := by positivity
      field_simp [hN2, hloghalf_neg.ne]
    rw [hdiv] at hle
    have hN2_pos : (0 : ℝ) < N + 2 := by positivity
    have hmul : V x₀ * (N + 2 : ℝ) ≤ c := (le_div_iff₀ hN2_pos).mp hle
    have hc_lt := (div_lt_iff₀ hx₀_pos).mp hN
    nlinarith

end Proposition1Counterexamples

section Theorem5Sharpness

/-- **Theorem 5 sharpness (non-compact control set $U = \mathbb{R}$)**: for $U = \mathbb{R}$ and
$f(x, u) = -\frac{u^2}{1 + u^2}\nabla V(x)$ with $\nabla V(x) \neq 0$ and $V(x) > 0$, the exact
infimum of $\frac{\langle f(x, u), \nabla V(x) \rangle}{V(x)}$ over $u \in \mathbb{R}$ equals
$-\frac{\|\nabla V(x)\|^2}{V(x)}$, yet no $u \in \mathbb{R}$ attains that infimum (so no
feedback controller $\pi^*(x) \in U$ satisfies condition (5) at rate $\lambda =
\frac{\|\nabla V(x)\|^2}{V(x)}$). -/
theorem thm5_sharpness_noncompact_control {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {V : E → ℝ} {x : E}
    (hg : gradient V x ≠ 0) (hV : 0 < V x) :
    let U : Set ℝ := Set.univ
    let f : E → ℝ → E := fun y u ↦ (-(u ^ 2 / (1 + u ^ 2))) • gradient V y
    (∀ u ∈ U, -(‖gradient V x‖ ^ 2 / V x) < ⟪f x u, gradient V x⟫_ℝ / V x) ∧
      (∀ u ∈ U, ¬ ⟪gradient V x, f x u⟫_ℝ + (‖gradient V x‖ ^ 2 / V x) * V x ≤ 0) ∧
      sInf (Set.range fun u : ℝ ↦ ⟪f x u, gradient V x⟫_ℝ / V x) =
        -(‖gradient V x‖ ^ 2 / V x) := by
  intro U f
  have hg2 : 0 < ‖gradient V x‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hg)
  have hval : ∀ u : ℝ,
      ⟪f x u, gradient V x⟫_ℝ / V x = -(u ^ 2 / (1 + u ^ 2)) * (‖gradient V x‖ ^ 2 / V x) := by
    intro u
    simp only [f, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    ring
  have hstrict : ∀ u ∈ U, -(‖gradient V x‖ ^ 2 / V x) < ⟪f x u, gradient V x⟫_ℝ / V x := by
    intro u _
    rw [hval]
    have hden : 0 < 1 + u ^ 2 := by positivity
    have hfrac : u ^ 2 / (1 + u ^ 2) < 1 := (div_lt_one hden).mpr (by linarith)
    have hpos : 0 < ‖gradient V x‖ ^ 2 / V x := div_pos hg2 hV
    nlinarith
  refine ⟨hstrict, ?_, ?_⟩
  · intro u hu hle
    have hgt := hstrict u hu
    rw [real_inner_comm, div_mul_cancel₀ _ hV.ne'] at hle
    have hgt' := (lt_div_iff₀ hV).mp hgt
    rw [neg_mul, div_mul_cancel₀ _ hV.ne'] at hgt'
    linarith
  · refine le_antisymm ?_
      (le_csInf (Set.range_nonempty _) (fun _ ⟨u, hu⟩ ↦ hu ▸ le_of_lt (hstrict u trivial)))
    by_contra hlt
    rw [not_le] at hlt
    set S : Set ℝ := Set.range fun u : ℝ ↦ ⟪f x u, gradient V x⟫_ℝ / V x
    set ε : ℝ := sInf S - -(‖gradient V x‖ ^ 2 / V x)
    have hε : 0 < ε := sub_pos.mpr hlt
    obtain ⟨N, hN⟩ := exists_nat_gt ((‖gradient V x‖ ^ 2 / V x) / ε)
    let u : ℝ := (N : ℝ) + 1
    have hbdd : BddBelow S := ⟨-(‖gradient V x‖ ^ 2 / V x), fun _ ⟨v, hv⟩ ↦
      hv ▸ le_of_lt (hstrict v trivial)⟩
    have hmem : ⟪f x u, gradient V x⟫_ℝ / V x ∈ S := ⟨u, rfl⟩
    have hsInf_le : sInf S ≤ ⟪f x u, gradient V x⟫_ℝ / V x := csInf_le hbdd hmem
    rw [hval] at hsInf_le
    have hden : 0 < 1 + u ^ 2 := by positivity
    have hN_pos : (0 : ℝ) < N + 1 := by positivity
    have hN_lt_u2 : (N : ℝ) < 1 + u ^ 2 := by
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      dsimp [u]
      nlinarith
    have hratio : (‖gradient V x‖ ^ 2 / V x) / ε < 1 + u ^ 2 := lt_trans hN hN_lt_u2
    have h1 := (div_lt_iff₀ hε).mp hratio
    have h2 : (1 - u ^ 2 / (1 + u ^ 2)) * (‖gradient V x‖ ^ 2 / V x) =
        (‖gradient V x‖ ^ 2 / V x) / (1 + u ^ 2) := by
      field_simp [hden.ne']
      ring
    have h3 : (‖gradient V x‖ ^ 2 / V x) / (1 + u ^ 2) < ε := (div_lt_iff₀ hden).mpr (by linarith)
    dsimp [ε] at h3
    linarith

end Theorem5Sharpness

section Remark1PoissonSign

/-- **Remark 1 sign counterexample ($\Delta V = -6$ has a strict interior maximum)**: on
$\mathbb{R}^2$, $V(x) = 1 - \frac{3}{2}\|x\|^2$ solves Poisson's equation $\Delta V = -6$
everywhere and attains a strict interior maximum at $0$ ($V(x) < V(0)$ for all $x \neq 0$), not a
minimum; superharmonicity ($\Delta V \le 0$) precludes interior minima, not maxima. -/
theorem remark1_poisson_minus_six_strict_max_at_zero :
    let V : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 1 - (3 / 2 : ℝ) * ‖x‖ ^ 2
    (∀ x : EuclideanSpace ℝ (Fin 2), Laplacian.laplacian V x = -6) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), x ≠ 0 → V x < V 0) := by
  intro V
  have hsq : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) :=
    contDiff_id.norm_sq ℝ
  refine ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
  · have hsub : V = (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) -
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ (3 / 2 : ℝ) * ‖y‖ ^ 2) := rfl
    have hsmul : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (3 / 2 : ℝ) * ‖y‖ ^ 2) =
        (3 / 2 : ℝ) • fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 := by
      ext y
      simp
    rw [hsub]
    have hlap := (contDiffAt_const (c := (1 : ℝ)) (x := x)).laplacian_sub
      ((contDiff_const (c := (3 / 2 : ℝ)).mul hsq).contDiffAt)
    rw [hlap, InnerProductSpace.laplacian_const, hsmul,
      InnerProductSpace.laplacian_smul (3 / 2 : ℝ) hsq.contDiffAt,
      TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin]
    norm_num
  · have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)
    simp only [V, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      sub_zero]
    linarith

/-- **Remark 1 sign counterexample ($\Delta W = +6$ has a strict interior minimum)**: on
$\mathbb{R}^2$, $W(x) = \frac{3}{2}\|x\|^2$ solves Poisson's equation $\Delta W = +6$ everywhere
(subharmonic) and attains a strict interior minimum at $0$ ($W(0) < W(x)$ for all $x \neq 0$). -/
theorem remark1_poisson_plus_six_strict_min_at_zero :
    let W : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (3 / 2 : ℝ) * ‖x‖ ^ 2
    (∀ x : EuclideanSpace ℝ (Fin 2), Laplacian.laplacian W x = 6) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), x ≠ 0 → W 0 < W x) := by
  intro W
  have hsq : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) :=
    contDiff_id.norm_sq ℝ
  refine ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
  · have hsmul : W = (3 / 2 : ℝ) • fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 := by
      ext y
      simp [W]
    rw [hsmul, InnerProductSpace.laplacian_smul (3 / 2 : ℝ) hsq.contDiffAt,
      TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin]
    norm_num
  · have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)
    simp only [W, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    linarith

end Remark1PoissonSign

section CarRobotFormula

/-- Printed CarRobot angular-velocity control law in `root.tex` line 670:
$w = v\,\mathrm{sign}(-V_x\cos\theta + V_y\sin\theta) - \mathrm{sign}(\psi)$ with
$v = -\mathrm{sign}(V_x\cos\theta + V_y\sin\theta)$. -/
@[expose] noncomputable def carRobotPaperW (Vx Vy θ ψ : ℝ) : ℝ :=
  (-Real.sign (Vx * Real.cos θ + Vy * Real.sin θ)) *
    Real.sign (-Vx * Real.cos θ + Vy * Real.sin θ) - Real.sign ψ

/-- Defining equality for `carRobotPaperW`. -/
theorem carRobotPaperW_def :
    carRobotPaperW = fun Vx Vy θ ψ ↦
      (-Real.sign (Vx * Real.cos θ + Vy * Real.sin θ)) *
        Real.sign (-Vx * Real.cos θ + Vy * Real.sin θ) - Real.sign ψ :=
  rfl

/-- Pointwise evaluation of `carRobotPaperW`. -/
@[simp]
theorem carRobotPaperW_apply (Vx Vy θ ψ : ℝ) :
    carRobotPaperW Vx Vy θ ψ =
      (-Real.sign (Vx * Real.cos θ + Vy * Real.sin θ)) *
        Real.sign (-Vx * Real.cos θ + Vy * Real.sin θ) - Real.sign ψ :=
  rfl

/-- **CarRobot formula counterexample (violates $|v| \le |w|$)**: at $(V_x, V_y, \theta, \psi) =
(-1, 1, 0, 1)$, the printed speed law gives $|v| = |-\mathrm{sign}(-1)| = 1$ whereas the printed
steering-rate law gives $|w| = |1 \cdot 1 - 1| = 0 < 1$, violating $|v| \le |w|$. -/
theorem carRobot_paperFormula_violates_lower_bound :
    |-Real.sign ((-1 : ℝ) * Real.cos 0 + 1 * Real.sin 0)| = 1 ∧
      |carRobotPaperW (-1) 1 0 1| = 0 ∧
      ¬ (|-Real.sign ((-1 : ℝ) * Real.cos 0 + 1 * Real.sin 0)| ≤ |carRobotPaperW (-1) 1 0 1|) := by
  have hs1 : Real.sign (-1 : ℝ) = -1 := Real.sign_of_neg (by norm_num)
  have hw : carRobotPaperW (-1) 1 0 1 = 0 := by
    simp [carRobotPaperW_def, hs1]
  refine ⟨?_, ?_, ?_⟩
  · simp [hs1]
  · rw [hw, abs_zero]
  · rw [hw, abs_zero]
    simp

/-- **CarRobot formula counterexample (violates $|w| \le 1$)**: at $(V_x, V_y, \theta, \psi) =
(-1, 1, 0, -1)$, the printed steering-rate law gives $|w| = |1 \cdot 1 - (-1)| = 2 > 1$,
violating the control constraint $w \in [-1, 1]$. -/
theorem carRobot_paperFormula_violates_upper_bound :
    |carRobotPaperW (-1) 1 0 (-1)| = 2 ∧
      ¬ (|carRobotPaperW (-1) 1 0 (-1)| ≤ 1) := by
  have hs1 : Real.sign (-1 : ℝ) = -1 := Real.sign_of_neg (by norm_num)
  have hw : carRobotPaperW (-1) 1 0 (-1) = 2 := by
    simp [carRobotPaperW_def, hs1]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [hw]
    norm_num
  · rw [hw]
    norm_num

end CarRobotFormula

section Section4BenchmarkDiscrepancies

private lemma not_isOpen_closedRect2 {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    ¬ IsOpen (closedRect2 a b c d) := by
  intro hopen
  have hmem : WithLp.toLp 2 ![a, c] ∈ closedRect2 a b c d := by
    refine ⟨⟨le_rfl, hab⟩, ⟨le_rfl, hcd⟩⟩
  have hint : WithLp.toLp 2 ![a, c] ∈ interior (closedRect2 a b c d) := by
    rwa [hopen.interior_eq]
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  have hsingle0 : ‖(EuclideanSpace.single (0 : Fin 2) (1 : ℝ))‖ = 1 := by simp
  have hpt : WithLp.toLp 2 ![a, c] - (r / 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈
      closedRect2 a b c d := by
    refine hball ?_
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hsingle0, mul_one,
      Real.norm_of_nonneg (by positivity)]
    linarith
  have ha : a ≤ a - r / 2 := by simpa using hpt.1.1
  linarith

/-- **Section 4 benchmark discrepancy (Problem I closed goal rectangle)**: the literally printed
goal set `problem1Goal = [-0.1, 0.1]^2` (`root.tex` line 390) is not open and therefore does not
satisfy Section 2's standing `IsOpen SGoal` requirement in `IsReachAvoidPartition`. -/
theorem problem1Goal_not_isReachAvoidPartition :
    ¬ IsReachAvoidPartition problem1State problem1Goal problem1Unsafe := by
  intro hpart
  exact not_isOpen_closedRect2 (by norm_num : (-0.1 : ℝ) ≤ 0.1) (by norm_num : (-0.1 : ℝ) ≤ 0.1)
    hpart.isOpen_goal

/-- **Section 4 benchmark discrepancy (Problem II closed goal rectangle)**: the literally printed
goal set `problem2Goal = [-0.1, 0.1]^2` (`root.tex` line 479) is not open and therefore does not
satisfy Section 2's standing `IsOpen SGoal` requirement in `IsReachAvoidPartition`. -/
theorem problem2Goal_not_isReachAvoidPartition :
    ¬ IsReachAvoidPartition problem2State problem2Goal problem2Unsafe := by
  intro hpart
  exact not_isOpen_closedRect2 (by norm_num : (-0.1 : ℝ) ≤ 0.1) (by norm_num : (-0.1 : ℝ) ≤ 0.1)
    hpart.isOpen_goal

/-- **Section 4 benchmark discrepancy (2D Quadrotor closed goal rectangle)**: the literally printed
goal set `quad2dGoal = [-1, 0.5] × [0.25, 0.75]` (`root.tex` line 537) is not open and therefore
does not satisfy Section 2's standing `IsOpen SGoal` requirement in `IsReachAvoidPartition`. -/
theorem quad2dGoal_not_isReachAvoidPartition :
    ¬ IsReachAvoidPartition quad2dState quad2dGoal quad2dUnsafe := by
  intro hpart
  exact not_isOpen_closedRect2 (by norm_num : (-1 : ℝ) ≤ 0.5) (by norm_num : (0.25 : ℝ) ≤ 0.75)
    hpart.isOpen_goal

/-- **2D Quadrotor boundary overlap**: the printed closed goal rectangle
`quad2dGoal = [-1, 0.5] × [0.25, 0.75]` (`root.tex` line 537) overlaps `quad2dUnsafe` (for
instance, at `(0, 0.25) ∈ quad2dGoal ∩ C₈`). -/
theorem quad2dGoal_not_disjoint_unsafe : ¬ Disjoint quad2dGoal quad2dUnsafe := by
  intro hdisj
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0.25]
  have hpG : p ∈ quad2dGoal := by
    rw [quad2dGoal_def, closedRect2_def]
    simp only [mem_ofPred_eq, mem_Icc, p]
    norm_num
  have hpU : p ∈ quad2dUnsafe := by
    rw [quad2dUnsafe_def]
    refine Or.inl (Or.inr ?_)
    rw [quad2dObstacle2_def, closedRect2_def]
    simp only [mem_ofPred_eq, mem_Icc, p]
    norm_num
  exact Set.disjoint_left.mp hdisj hpG hpU

/-- Because `closure quad2dGoalOpen = quad2dGoal` meets `quad2dUnsafe`, no continuous harmonic
CLBF exists on `(quad2dState, quad2dGoalOpen, quad2dUnsafe)` (even after replacing `quad2dGoal`
by its open interior `quad2dGoalOpen`). -/
theorem quad2d_not_exists_isHarmonicCLBFWith :
    ¬ ∃ V c, IsHarmonicCLBFWith quad2dState quad2dGoalOpen quad2dUnsafe V c := by
  rintro ⟨V, c, hV⟩
  have hdisj : Disjoint (closure quad2dGoalOpen) quad2dUnsafe := hV.disjoint_closure_goal_unsafe
  rw [closure_quad2dGoalOpen] at hdisj
  exact quad2dGoal_not_disjoint_unsafe hdisj

/-- Because the printed closed goal set `quad2dGoal` meets `quad2dUnsafe`, no CLBF exists for
`(quad2dState, quad2dGoal, quad2dUnsafe)`. -/
theorem quad2d_not_exists_isCLBF {F : Type*}
    (f : EuclideanSpace ℝ (Fin 2) → F → EuclideanSpace ℝ (Fin 2)) (U : Set F)
    (V : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ¬ IsCLBF quad2dState quad2dGoal quad2dUnsafe f U V := by
  rintro ⟨c, lam, hV⟩
  exact quad2dGoal_not_disjoint_unsafe hV.disjoint_goal_unsafe

end Section4BenchmarkDiscrepancies

end Papers.arxiv_2310_02869

end
