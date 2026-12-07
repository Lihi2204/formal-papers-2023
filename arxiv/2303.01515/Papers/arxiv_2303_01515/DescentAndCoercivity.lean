module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanyu Bian, "Optimization-Based Deep
   learning methods for Magnetic Resonance Imaging Reconstruction and Synthesis",
   arXiv:2303.01515 (v1), https://arxiv.org/abs/2303.01515v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Nonconvex.WeaklyConvex
public import PaperLib.Optimization.VariationalAnalysis.LegendreCoercivity
public import Mathlib.Analysis.Normed.Module.FiniteDimension

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Set.Card
import Mathlib.Topology.Bases
import Mathlib.Topology.Order.Compact

/-!
# Coercivity, Backtracking Line Search, and Telescoping Descent Helpers

Shared finite-dimensional coercivity, cluster-point extraction, domain-restricted Armijo-type
backtracking line search (`gdBacktrackExp`, `gdBacktrackStep`), and telescoping gradient-norm
convergence lemmas supporting Chapters 4 and 5 of Wanyu Bian's dissertation *Optimization-Based
Deep learning methods for Magnetic Resonance Imaging Reconstruction and Synthesis*
(`arXiv:2303.01515v1`).

## Main declarations

- `exists_bound_of_isCoercive`, `exists_isMinOn_of_continuous_isCoercive`: boundedness of
  sublevel sets and attainment of global minima for continuous coercive functions on
  finite-dimensional real normed spaces.
- `exists_mapClusterPt_of_closedBall`: Bolzano–Weierstrass cluster point existence on closed
  balls in finite-dimensional real normed spaces.
- `gdBacktrackExp`, `gdBacktrackStep`, `gdBacktrackStep_decrease_of_isLipschitzGradOn`,
  `le_gdBacktrackStep_of_isLipschitzGradOn`: constructive backtracking line search under
  domain-restricted `PaperLib.Optimization.IsLipschitzGradOn` smoothness.
- `sum_le_mul_sub_of_le_mul_diff`, `tendsto_zero_of_le_mul_diff`,
  `finite_and_ncard_le_of_le_mul_diff`: telescoping gradient-norm decay and finite exceedance
  cardinality bounds for monotone descent sequences.

## Source correspondence

- `tex/chapter4.tex` (lines 435–441, 1136, 1219–1288): `(a4)`, Algorithm 1 line search, and
  Lemma `lem:inner` telescoping framework.
- `tex/chapter5.tex` (lines 112, 133–139, 185–191): coercivity assumption and Chapter 5 Algorithm 1
  line search.
-/

open Filter Set
open scoped InnerProductSpace Topology

public section

namespace Papers.arxiv_2303_01515

/-! ### Coercivity, Global Attainment, and Accumulation Points -/

section CoercivityAndCluster

variable {E : Type*} [NormedAddCommGroup E]

/-- Every sublevel set `{x | φ x ≤ C}` of a coercive real-valued function is contained in a
closed ball `Metric.closedBall 0 R` with `0 ≤ R`. -/
theorem exists_bound_of_isCoercive {φ : E → ℝ}
    (hcoer : VariationalAnalysis.IsCoercive (fun x ↦ (φ x : EReal))) (C : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x : E, φ x ≤ C → x ∈ Metric.closedBall (0 : E) R := by
  obtain ⟨R₀, hR₀⟩ := VariationalAnalysis.isCoercive_iff_forall_exists.mp hcoer (C + 1)
  refine ⟨max R₀ 0, le_max_right R₀ 0, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  push Not at hlt
  have hle : R₀ ≤ ‖x‖ := (le_max_left R₀ 0).trans hlt.le
  have hge := EReal.coe_le_coe_iff.mp (hR₀ x hle)
  linarith

/-- Every continuous coercive function `φ : E → ℝ` on a finite-dimensional real normed space
attains its global minimum on `Set.univ`. -/
theorem exists_isMinOn_of_continuous_isCoercive [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {φ : E → ℝ} (hcont : Continuous φ)
    (hcoer : VariationalAnalysis.IsCoercive (fun x ↦ (φ x : EReal))) :
    ∃ xStar : E, IsMinOn φ Set.univ xStar := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨R, hR0, hsub⟩ := exists_bound_of_isCoercive hcoer (φ 0)
  have hcompact : IsCompact (Metric.closedBall (0 : E) R) := isCompact_closedBall 0 R
  have hne : (Metric.closedBall (0 : E) R).Nonempty := ⟨0, Metric.mem_closedBall_self hR0⟩
  obtain ⟨xStar, _, hxStar⟩ := hcompact.exists_isMinOn hne hcont.continuousOn
  refine ⟨xStar, fun x _ ↦ ?_⟩
  by_cases hx : x ∈ Metric.closedBall (0 : E) R
  · exact hxStar hx
  · have hlt : φ 0 < φ x := lt_of_not_ge fun hle ↦ hx (hsub x hle)
    exact (hxStar (Metric.mem_closedBall_self hR0)).trans hlt.le

/-- Any continuous coercive function `φ : E → ℝ` on a finite-dimensional real normed space is
bounded below on `Set.univ` and bounded below by `sInf (Set.range φ)`. -/
theorem bddBelow_range_of_continuous_isCoercive [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {φ : E → ℝ} (hcont : Continuous φ)
    (hcoer : VariationalAnalysis.IsCoercive (fun x ↦ (φ x : EReal))) :
    BddBelow (Set.range φ) := by
  obtain ⟨xStar, hxStar⟩ := exists_isMinOn_of_continuous_isCoercive hcont hcoer
  exact ⟨φ xStar, Set.forall_mem_range.mpr fun x ↦ hxStar (Set.mem_univ x)⟩

/-- In a finite-dimensional real normed space, any sequence contained in a closed ball
`Metric.closedBall 0 R` admits at least one accumulation point (`MapClusterPt`) in the ball. -/
theorem exists_mapClusterPt_of_closedBall [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {R : ℝ} {u : ℕ → E} (hu : ∀ n : ℕ, u n ∈ Metric.closedBall (0 : E) R) :
    ∃ xhat ∈ Metric.closedBall (0 : E) R, MapClusterPt xhat Filter.atTop u := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have hcompact : IsCompact (Metric.closedBall (0 : E) R) := isCompact_closedBall 0 R
  have hmap : Filter.map u Filter.atTop ≤ 𝓟 (Metric.closedBall (0 : E) R) :=
    Filter.tendsto_principal.mpr (Filter.Eventually.of_forall hu)
  exact hcompact.exists_mapClusterPt hmap

end CoercivityAndCluster

/-! ### Backtracking Line Search under Domain-Restricted Smoothness -/

section BacktrackingLineSearch

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Number of backtracking reductions `k` before accepting `α = ρ ^ k * αInit` in the
sufficient-decrease line search `φ(x - α g(x)) - φ(x) ≤ -(1 / a) * ‖(x - α g(x)) - x‖ ^ 2`.
Returns `0` outside the valid parameter regime where no such `k` exists. -/
noncomputable def gdBacktrackExp (φ : E → ℝ) (g : E → E) (x : E) (αInit ρ a : ℝ) : ℕ := by
  classical
  exact if h : ∃ k : ℕ,
      φ (x - (ρ ^ k * αInit) • g x) - φ x ≤
        -(1 / a) * ‖(x - (ρ ^ k * αInit) • g x) - x‖ ^ 2
    then Nat.find h
    else 0

/-- Definitional equation for `gdBacktrackExp`. -/
theorem gdBacktrackExp_def (φ : E → ℝ) (g : E → E) (x : E) (αInit ρ a : ℝ) :
    gdBacktrackExp φ g x αInit ρ a =
      by
        classical
        exact if h : ∃ k : ℕ,
            φ (x - (ρ ^ k * αInit) • g x) - φ x ≤
              -(1 / a) * ‖(x - (ρ ^ k * αInit) • g x) - x‖ ^ 2
          then Nat.find h
          else 0 := by
  rfl

/-- Accepted backtracking step size `α = ρ ^ (gdBacktrackExp ...) * αInit`. -/
noncomputable def gdBacktrackStep (φ : E → ℝ) (g : E → E) (x : E) (αInit ρ a : ℝ) : ℝ :=
  ρ ^ gdBacktrackExp φ g x αInit ρ a * αInit

/-- Definitional equation for `gdBacktrackStep`. -/
theorem gdBacktrackStep_def (φ : E → ℝ) (g : E → E) (x : E) (αInit ρ a : ℝ) :
    gdBacktrackStep φ g x αInit ρ a = ρ ^ gdBacktrackExp φ g x αInit ρ a * αInit := by
  rfl

private theorem sufficient_decrease_of_isLipschitzGradOn {L : ℝ} {φ : E → ℝ} {g : E → E}
    {C : Set E} (hL : PaperLib.Optimization.IsLipschitzGradOn L φ g C) (hC : Convex ℝ C)
    {x : E} (hx : x ∈ C) {α a : ℝ} (hα0 : 0 ≤ α) (ha : 0 < a)
    (hα_le : α ≤ 1 / (L / 2 + 1 / a)) (hx_step : x - α • g x ∈ C) :
    φ (x - α • g x) - φ x ≤ -(1 / a) * ‖(x - α • g x) - x‖ ^ 2 := by
  have hdesc := hL.apply_le_add_inner_add_div_norm_sq hC hx hx_step
  have hdiff : (x - α • g x) - x = -(α • g x) := by abel
  have hnorm_sq : ‖(x - α • g x) - x‖ ^ 2 = α ^ 2 * ‖g x‖ ^ 2 := by
    rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg hα0, mul_pow]
  have hinner : ⟪g x, (x - α • g x) - x⟫_ℝ = -α * ‖g x‖ ^ 2 := by
    rw [hdiff, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hcoeff_pos : 0 < L / 2 + 1 / a := by
    have h1 : 0 ≤ L / 2 := div_nonneg hL.nonneg zero_le_two
    have h2 : 0 < 1 / a := one_div_pos.mpr ha
    linarith
  have hmul : α * (L / 2 + 1 / a) ≤ 1 := (le_div_iff₀ hcoeff_pos).mp hα_le
  have hquad : (-α + L / 2 * α ^ 2) * ‖g x‖ ^ 2 ≤ -(1 / a) * (α ^ 2 * ‖g x‖ ^ 2) := by
    have hlin : -α + L / 2 * α ^ 2 + (1 / a) * α ^ 2 = α * (α * (L / 2 + 1 / a) - 1) := by ring
    have hnonpos : α * (α * (L / 2 + 1 / a) - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hα0 (sub_nonpos.mpr hmul)
    nlinarith [sq_nonneg ‖g x‖]
  calc φ (x - α • g x) - φ x
      ≤ ⟪g x, (x - α • g x) - x⟫_ℝ + L / 2 * ‖(x - α • g x) - x‖ ^ 2 := by linarith
    _ = (-α + L / 2 * α ^ 2) * ‖g x‖ ^ 2 := by rw [hinner, hnorm_sq]; ring
    _ ≤ -(1 / a) * (α ^ 2 * ‖g x‖ ^ 2) := hquad
    _ = -(1 / a) * ‖(x - α • g x) - x‖ ^ 2 := by rw [hnorm_sq]

private theorem trial_mem_closedBall {x g : E} {R₀ R αInit α : ℝ}
    (hx : x ∈ Metric.closedBall (0 : E) R₀) (hα0 : 0 ≤ α) (hα_le : α ≤ αInit)
    (hR : R₀ + αInit * ‖g‖ ≤ R) :
    x - α • g ∈ Metric.closedBall (0 : E) R := by
  rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
  calc ‖x - α • g‖
      ≤ ‖x‖ + ‖α • g‖ := norm_sub_le x (α • g)
    _ = ‖x‖ + α * ‖g‖ := by rw [norm_smul, Real.norm_of_nonneg hα0]
    _ ≤ R₀ + αInit * ‖g‖ := add_le_add hx (mul_le_mul_of_nonneg_right hα_le (norm_nonneg g))
    _ ≤ R := hR

/-- Under `PaperLib.Optimization.IsLipschitzGradOn L φ g (Metric.closedBall 0 R)` with
`x ∈ closedBall 0 R₀` and `R₀ + αInit * ‖g x‖ ≤ R`, the backtracking line search finds a valid
exponent `k` in finitely many steps. -/
theorem gdBacktrackExp_exists_of_isLipschitzGradOn {L R₀ R : ℝ} {φ : E → ℝ} {g : E → E}
    (hL : PaperLib.Optimization.IsLipschitzGradOn L φ g (Metric.closedBall (0 : E) R))
    {x : E} (hx : x ∈ Metric.closedBall (0 : E) R₀)
    {αInit ρ a : ℝ} (hα0 : 0 < αInit) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ha : 0 < a)
    (hR : R₀ + αInit * ‖g x‖ ≤ R) :
    ∃ k : ℕ, φ (x - (ρ ^ k * αInit) • g x) - φ x ≤
      -(1 / a) * ‖(x - (ρ ^ k * αInit) • g x) - x‖ ^ 2 := by
  have hcoeff_pos : 0 < L / 2 + 1 / a := by
    have := hL.nonneg
    positivity
  have htend : Tendsto (fun k : ℕ ↦ ρ ^ k * αInit) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).mul_const αInit
  obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds (one_div_pos.mpr hcoeff_pos))).exists
  have hstep_pos : 0 ≤ ρ ^ k * αInit := mul_nonneg (pow_nonneg hρ0.le k) hα0.le
  have hstep_le : ρ ^ k * αInit ≤ αInit :=
    mul_le_of_le_one_left hα0.le (pow_le_one₀ hρ0.le hρ1.le)
  have hx_mem : x ∈ Metric.closedBall (0 : E) R := by
    rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
    have h0 : 0 ≤ αInit * ‖g x‖ := mul_nonneg hα0.le (norm_nonneg _)
    linarith
  have hmem : x - (ρ ^ k * αInit) • g x ∈ Metric.closedBall (0 : E) R :=
    trial_mem_closedBall hx hstep_pos hstep_le hR
  exact ⟨k, sufficient_decrease_of_isLipschitzGradOn hL (convex_closedBall 0 R) hx_mem
    hstep_pos ha hk.le hmem⟩

/-- The accepted backtracking step size `gdBacktrackStep` is strictly positive whenever
`0 < αInit` and `0 < ρ`. -/
theorem gdBacktrackStep_pos (φ : E → ℝ) (g : E → E) (x : E)
    {αInit ρ a : ℝ} (hα0 : 0 < αInit) (hρ0 : 0 < ρ) :
    0 < gdBacktrackStep φ g x αInit ρ a := by
  rw [gdBacktrackStep_def]
  exact mul_pos (pow_pos hρ0 _) hα0

/-- The accepted backtracking step size satisfies `gdBacktrackStep ≤ αInit` whenever `0 < αInit`,
`0 ≤ ρ`, and `ρ ≤ 1`. -/
theorem gdBacktrackStep_le_init (φ : E → ℝ) (g : E → E) (x : E)
    {αInit ρ a : ℝ} (hα0 : 0 ≤ αInit) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    gdBacktrackStep φ g x αInit ρ a ≤ αInit := by
  rw [gdBacktrackStep_def]
  exact mul_le_of_le_one_left hα0 (pow_le_one₀ hρ0 hρ1)

/-- Under `IsLipschitzGradOn` on `closedBall 0 R`, the accepted backtracking step satisfies the
sufficient-decrease inequality. -/
theorem gdBacktrackStep_decrease_of_isLipschitzGradOn {L R₀ R : ℝ} {φ : E → ℝ} {g : E → E}
    (hL : PaperLib.Optimization.IsLipschitzGradOn L φ g (Metric.closedBall (0 : E) R))
    {x : E} (hx : x ∈ Metric.closedBall (0 : E) R₀)
    {αInit ρ a : ℝ} (hα0 : 0 < αInit) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ha : 0 < a)
    (hR : R₀ + αInit * ‖g x‖ ≤ R) :
    let α := gdBacktrackStep φ g x αInit ρ a
    φ (x - α • g x) - φ x ≤ -(1 / a) * ‖(x - α • g x) - x‖ ^ 2 := by
  classical
  have hex := gdBacktrackExp_exists_of_isLipschitzGradOn hL hx hα0 hρ0 hρ1 ha hR
  change φ (x - (ρ ^ gdBacktrackExp φ g x αInit ρ a * αInit) • g x) - φ x ≤
    -(1 / a) * ‖(x - (ρ ^ gdBacktrackExp φ g x αInit ρ a * αInit) • g x) - x‖ ^ 2
  rw [gdBacktrackExp_def, dite_eq_left hex]
  exact Nat.find_spec hex

/-- Under `IsLipschitzGradOn L φ g (closedBall 0 R)`, the accepted backtracking step size satisfies
`min αInit (ρ / (L / 2 + 1 / a)) ≤ gdBacktrackStep φ g x αInit ρ a`. -/
theorem le_gdBacktrackStep_of_isLipschitzGradOn {L R₀ R : ℝ} {φ : E → ℝ} {g : E → E}
    (hL : PaperLib.Optimization.IsLipschitzGradOn L φ g (Metric.closedBall (0 : E) R))
    {x : E} (hx : x ∈ Metric.closedBall (0 : E) R₀)
    {αInit ρ a : ℝ} (hα0 : 0 < αInit) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ha : 0 < a)
    (hR : R₀ + αInit * ‖g x‖ ≤ R) :
    min αInit (ρ / (L / 2 + 1 / a)) ≤ gdBacktrackStep φ g x αInit ρ a := by
  classical
  have hex := gdBacktrackExp_exists_of_isLipschitzGradOn hL hx hα0 hρ0 hρ1 ha hR
  rw [gdBacktrackStep_def, gdBacktrackExp_def, dite_eq_left hex]
  cases hk : Nat.find hex with
  | zero =>
    rw [pow_zero, one_mul]
    exact min_le_left _ _
  | succ k =>
    have hfail : ¬ (φ (x - (ρ ^ k * αInit) • g x) - φ x ≤
        -(1 / a) * ‖(x - (ρ ^ k * αInit) • g x) - x‖ ^ 2) :=
      Nat.find_min hex (hk ▸ Nat.lt_succ_self k)
    have hstep_pos : 0 ≤ ρ ^ k * αInit := mul_nonneg (pow_nonneg hρ0.le k) hα0.le
    have hstep_le : ρ ^ k * αInit ≤ αInit :=
      mul_le_of_le_one_left hα0.le (pow_le_one₀ hρ0.le hρ1.le)
    have hx_mem : x ∈ Metric.closedBall (0 : E) R := by
      rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
      have h0 : 0 ≤ αInit * ‖g x‖ := mul_nonneg hα0.le (norm_nonneg _)
      linarith
    have hmem : x - (ρ ^ k * αInit) • g x ∈ Metric.closedBall (0 : E) R :=
      trial_mem_closedBall hx hstep_pos hstep_le hR
    have hgt : 1 / (L / 2 + 1 / a) < ρ ^ k * αInit := by
      by_contra hle
      push Not at hle
      exact hfail (sufficient_decrease_of_isLipschitzGradOn hL (convex_closedBall 0 R) hx_mem
        hstep_pos ha hle hmem)
    have hmul : ρ / (L / 2 + 1 / a) < ρ ^ (k + 1) * αInit := by
      calc ρ / (L / 2 + 1 / a)
          = ρ * (1 / (L / 2 + 1 / a)) := by ring
        _ < ρ * (ρ ^ k * αInit) := mul_lt_mul_of_pos_left hgt hρ0
        _ = ρ ^ (k + 1) * αInit := by rw [pow_succ']; ring
    exact (min_le_right _ _).trans hmul.le

/-- Weakened backtracking step-size lower bound `min αInit (ρ / (2 / a + L)) ≤ gdBacktrackStep`,
matching the denominator `2 / a + L` appearing in Chapter 4 Lemma 3 (`lem:inner`). -/
theorem le_gdBacktrackStep_of_isLipschitzGradOn_add {L R₀ R : ℝ} {φ : E → ℝ} {g : E → E}
    (hL : PaperLib.Optimization.IsLipschitzGradOn L φ g (Metric.closedBall (0 : E) R))
    {x : E} (hx : x ∈ Metric.closedBall (0 : E) R₀)
    {αInit ρ a : ℝ} (hα0 : 0 < αInit) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ha : 0 < a)
    (hR : R₀ + αInit * ‖g x‖ ≤ R) :
    min αInit (ρ / (2 / a + L)) ≤ gdBacktrackStep φ g x αInit ρ a := by
  have hL0 : 0 ≤ L := hL.nonneg
  have ha0 : 0 < 1 / a := one_div_pos.mpr ha
  have h1 : 0 < L / 2 + 1 / a := by positivity
  have ha2 : 1 / a ≤ 2 / a := by
    rw [div_le_div_iff_of_pos_right ha]
    linarith
  have h2 : L / 2 + 1 / a ≤ 2 / a + L := by linarith
  have hdiv : ρ / (2 / a + L) ≤ ρ / (L / 2 + 1 / a) :=
    div_le_div_of_nonneg_left hρ0.le h1 h2
  exact (min_le_min_left αInit hdiv).trans
    (le_gdBacktrackStep_of_isLipschitzGradOn hL hx hα0 hρ0 hρ1 ha hR)

/-- Under `PaperLib.Optimization.IsLipschitzGradOn L φ g (Metric.closedBall 0 (R₀ + 1))` with
`x ∈ closedBall 0 R₀` and `‖g x‖ ≤ G₀`, backtracking finds an accepted exponent `k` in finitely
many steps without needing any upper bound on `αInit`. -/
theorem gdBacktrackExp_exists_of_isLipschitzGradOn_add_one {L R₀ G₀ : ℝ} {φ : E → ℝ} {g : E → E}
    (hL : PaperLib.Optimization.IsLipschitzGradOn L φ g (Metric.closedBall (0 : E) (R₀ + 1)))
    {x : E} (hx : x ∈ Metric.closedBall (0 : E) R₀) (hG₀ : 0 ≤ G₀) (hgx : ‖g x‖ ≤ G₀)
    {αInit ρ a : ℝ} (hα0 : 0 < αInit) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ha : 0 < a) :
    ∃ k : ℕ, φ (x - (ρ ^ k * αInit) • g x) - φ x ≤
      -(1 / a) * ‖(x - (ρ ^ k * αInit) • g x) - x‖ ^ 2 := by
  have hL0 : 0 ≤ L := hL.nonneg
  have hcoeff_pos : 0 < L / 2 + 1 / a := by positivity
  have hG_pos : 0 < G₀ + 1 := by linarith
  let αThresh := min (1 / (G₀ + 1)) (1 / (L / 2 + 1 / a))
  have hThresh_pos : 0 < αThresh := lt_min (one_div_pos.mpr hG_pos) (one_div_pos.mpr hcoeff_pos)
  have htend : Tendsto (fun k : ℕ ↦ ρ ^ k * αInit) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).mul_const αInit
  obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds hThresh_pos)).exists
  have hstep_pos : 0 ≤ ρ ^ k * αInit := mul_nonneg (pow_nonneg hρ0.le k) hα0.le
  have hk_G : ρ ^ k * αInit ≤ 1 / (G₀ + 1) := hk.le.trans (min_le_left _ _)
  have hk_L : ρ ^ k * αInit ≤ 1 / (L / 2 + 1 / a) := hk.le.trans (min_le_right _ _)
  have hstep_norm : (ρ ^ k * αInit) * ‖g x‖ ≤ 1 := by
    have hmul : (ρ ^ k * αInit) * ‖g x‖ ≤ (1 / (G₀ + 1)) * G₀ :=
      mul_le_mul hk_G hgx (norm_nonneg _) (by positivity)
    have hle1 : (1 / (G₀ + 1)) * G₀ ≤ 1 := by
      rw [one_div, inv_mul_le_one₀ hG_pos]
      linarith
    exact hmul.trans hle1
  have hx_mem : x ∈ Metric.closedBall (0 : E) (R₀ + 1) := by
    rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
    linarith
  have hmem : x - (ρ ^ k * αInit) • g x ∈ Metric.closedBall (0 : E) (R₀ + 1) :=
    trial_mem_closedBall hx hstep_pos le_rfl (by linarith)
  exact ⟨k, sufficient_decrease_of_isLipschitzGradOn hL (convex_closedBall 0 (R₀ + 1)) hx_mem
    hstep_pos ha hk_L hmem⟩

/-- Under `IsLipschitzGradOn L φ g (closedBall 0 (R₀ + 1))` with `x ∈ closedBall 0 R₀` and
`‖g x‖ ≤ G₀`, the accepted backtracking step satisfies the sufficient-decrease inequality for
every `αInit > 0`. -/
theorem gdBacktrackStep_decrease_of_isLipschitzGradOn_add_one
    {L R₀ G₀ : ℝ} {φ : E → ℝ} {g : E → E}
    (hL : PaperLib.Optimization.IsLipschitzGradOn L φ g (Metric.closedBall (0 : E) (R₀ + 1)))
    {x : E} (hx : x ∈ Metric.closedBall (0 : E) R₀) (hG₀ : 0 ≤ G₀) (hgx : ‖g x‖ ≤ G₀)
    {αInit ρ a : ℝ} (hα0 : 0 < αInit) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ha : 0 < a) :
    let α := gdBacktrackStep φ g x αInit ρ a
    φ (x - α • g x) - φ x ≤ -(1 / a) * ‖(x - α • g x) - x‖ ^ 2 := by
  classical
  have hex := gdBacktrackExp_exists_of_isLipschitzGradOn_add_one hL hx hG₀ hgx hα0 hρ0 hρ1 ha
  change φ (x - (ρ ^ gdBacktrackExp φ g x αInit ρ a * αInit) • g x) - φ x ≤
    -(1 / a) * ‖(x - (ρ ^ gdBacktrackExp φ g x αInit ρ a * αInit) • g x) - x‖ ^ 2
  rw [gdBacktrackExp_def, dite_eq_left hex]
  exact Nat.find_spec hex

/-- Under `IsLipschitzGradOn L φ g (closedBall 0 (R₀ + 1))` with `x ∈ closedBall 0 R₀` and
`‖g x‖ ≤ G₀`, the accepted backtracking step size satisfies
`min αInit (min (ρ / (G₀ + 1)) (ρ / (L / 2 + 1 / a))) ≤ gdBacktrackStep φ g x αInit ρ a`. -/
theorem le_gdBacktrackStep_of_isLipschitzGradOn_add_one
    {L R₀ G₀ : ℝ} {φ : E → ℝ} {g : E → E}
    (hL : PaperLib.Optimization.IsLipschitzGradOn L φ g (Metric.closedBall (0 : E) (R₀ + 1)))
    {x : E} (hx : x ∈ Metric.closedBall (0 : E) R₀) (hG₀ : 0 ≤ G₀) (hgx : ‖g x‖ ≤ G₀)
    {αInit ρ a : ℝ} (hα0 : 0 < αInit) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ha : 0 < a) :
    min αInit (min (ρ / (G₀ + 1)) (ρ / (L / 2 + 1 / a))) ≤ gdBacktrackStep φ g x αInit ρ a := by
  classical
  have hex := gdBacktrackExp_exists_of_isLipschitzGradOn_add_one hL hx hG₀ hgx hα0 hρ0 hρ1 ha
  rw [gdBacktrackStep_def, gdBacktrackExp_def, dite_eq_left hex]
  cases hk : Nat.find hex with
  | zero =>
    rw [pow_zero, one_mul]
    exact min_le_left _ _
  | succ k =>
    have hfail : ¬ (φ (x - (ρ ^ k * αInit) • g x) - φ x ≤
        -(1 / a) * ‖(x - (ρ ^ k * αInit) • g x) - x‖ ^ 2) :=
      Nat.find_min hex (hk ▸ Nat.lt_succ_self k)
    have hstep_pos : 0 ≤ ρ ^ k * αInit := mul_nonneg (pow_nonneg hρ0.le k) hα0.le
    have hL0 : 0 ≤ L := hL.nonneg
    have hG_pos : 0 < G₀ + 1 := by linarith
    have hx_mem : x ∈ Metric.closedBall (0 : E) (R₀ + 1) := by
      rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
      linarith
    have hgt : min (1 / (G₀ + 1)) (1 / (L / 2 + 1 / a)) < ρ ^ k * αInit := by
      by_contra hle
      push Not at hle
      have hk_G : ρ ^ k * αInit ≤ 1 / (G₀ + 1) := hle.trans (min_le_left _ _)
      have hk_L : ρ ^ k * αInit ≤ 1 / (L / 2 + 1 / a) := hle.trans (min_le_right _ _)
      have hstep_norm : (ρ ^ k * αInit) * ‖g x‖ ≤ 1 := by
        have hmul : (ρ ^ k * αInit) * ‖g x‖ ≤ (1 / (G₀ + 1)) * G₀ :=
          mul_le_mul hk_G hgx (norm_nonneg _) (by positivity)
        have hle1 : (1 / (G₀ + 1)) * G₀ ≤ 1 := by
          rw [one_div, inv_mul_le_one₀ hG_pos]
          linarith
        exact hmul.trans hle1
      have hmem : x - (ρ ^ k * αInit) • g x ∈ Metric.closedBall (0 : E) (R₀ + 1) :=
        trial_mem_closedBall hx hstep_pos le_rfl (by linarith)
      exact hfail (sufficient_decrease_of_isLipschitzGradOn hL (convex_closedBall 0 (R₀ + 1)) hx_mem
        hstep_pos ha hk_L hmem)
    have hmul : min (ρ / (G₀ + 1)) (ρ / (L / 2 + 1 / a)) < ρ ^ (k + 1) * αInit := by
      rw [pow_succ']
      rcases lt_or_ge (1 / (G₀ + 1)) (1 / (L / 2 + 1 / a)) with hcmp | hcmp
      · have h1 : 1 / (G₀ + 1) < ρ ^ k * αInit := by rwa [min_eq_left hcmp.le] at hgt
        have h2 : ρ / (G₀ + 1) < ρ * (ρ ^ k * αInit) := by
          calc ρ / (G₀ + 1) = ρ * (1 / (G₀ + 1)) := by ring
            _ < ρ * (ρ ^ k * αInit) := mul_lt_mul_of_pos_left h1 hρ0
        exact (min_le_left _ _).trans_lt (by simpa [mul_assoc] using h2)
      · have h1 : 1 / (L / 2 + 1 / a) < ρ ^ k * αInit := by rwa [min_eq_right hcmp] at hgt
        have h2 : ρ / (L / 2 + 1 / a) < ρ * (ρ ^ k * αInit) := by
          calc ρ / (L / 2 + 1 / a) = ρ * (1 / (L / 2 + 1 / a)) := by ring
            _ < ρ * (ρ ^ k * αInit) := mul_lt_mul_of_pos_left h1 hρ0
        exact (min_le_right _ _).trans_lt (by simpa [mul_assoc] using h2)
    exact (min_le_right _ _).trans hmul.le

end BacktrackingLineSearch

/-! ### Telescoping Gradient-Norm Sums and Finite Exceedance Bounds -/

section TelescopingDescent

/-- Telescoping bound: if `q t ≤ C * (Φ t - Φ (t + 1))` for all `t`, then
`∑ t ∈ Finset.range N, q t ≤ C * (Φ 0 - Φ N)`. -/
theorem sum_le_mul_sub_of_le_mul_diff {q Φ : ℕ → ℝ} {C : ℝ}
    (hstep : ∀ t : ℕ, q t ≤ C * (Φ t - Φ (t + 1))) (N : ℕ) :
    ∑ t ∈ Finset.range N, q t ≤ C * (Φ 0 - Φ N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hN := hstep N
    linarith

/-- If `0 ≤ q t ≤ C * (Φ t - Φ (t + 1))` and `Φ` is bounded below by `Φ_lb`, then `q t → 0`. -/
theorem tendsto_zero_of_le_mul_diff {q Φ : ℕ → ℝ} {C Φ_lb : ℝ} (hC : 0 ≤ C)
    (hq0 : ∀ t : ℕ, 0 ≤ q t) (hstep : ∀ t : ℕ, q t ≤ C * (Φ t - Φ (t + 1)))
    (hlb : ∀ t : ℕ, Φ_lb ≤ Φ t) :
    Tendsto q atTop (𝓝 0) := by
  have hsumm : Summable q := by
    refine summable_of_sum_range_le hq0 (c := C * (Φ 0 - Φ_lb)) fun N ↦ ?_
    exact (sum_le_mul_sub_of_le_mul_diff hstep N).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_left (hlb N) (Φ 0)) hC)
  exact hsumm.tendsto_atTop_zero

/-- Finite exceedance cardinality bound: if `0 ≤ q t ≤ C * (Φ t - Φ (t + 1))` and `Φ_lb ≤ Φ t`
for all `t`, then for any `η > 0` the exceedance set `S := {t : ℕ | η ^ 2 ≤ q (t + 1)}` is finite
and satisfies `(S.ncard : ℝ) ≤ (C / η ^ 2) * (Φ 0 - Φ_lb)`. -/
theorem finite_and_ncard_le_of_le_mul_diff {q Φ : ℕ → ℝ} {C Φ_lb η : ℝ}
    (hC : 0 ≤ C) (hη : 0 < η) (hq0 : ∀ t : ℕ, 0 ≤ q t)
    (hstep : ∀ t : ℕ, q t ≤ C * (Φ t - Φ (t + 1))) (hlb : ∀ t : ℕ, Φ_lb ≤ Φ t) :
    let S : Set ℕ := {t : ℕ | η ^ 2 ≤ q (t + 1)}
    S.Finite ∧ (S.ncard : ℝ) ≤ (C / η ^ 2) * (Φ 0 - Φ_lb) := by
  intro S
  have hη2 : 0 < η ^ 2 := sq_pos_of_pos hη
  have hfinset_bd : ∀ F : Finset ℕ, (↑F : Set ℕ) ⊆ S →
      (F.card : ℝ) ≤ (C / η ^ 2) * (Φ 0 - Φ_lb) := by
    intro F hFS
    by_cases hFe : F.Nonempty
    · obtain ⟨M, _, hM⟩ := F.exists_max_image id hFe
      have hcard : (F.card : ℝ) * η ^ 2 ≤ ∑ t ∈ F, q (t + 1) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun t ht ↦ hFS ht
      have hsub : F ⊆ Finset.range (M + 1) := fun t ht ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (hM t ht))
      have hsum_le : ∑ t ∈ F, q (t + 1) ≤ ∑ t ∈ Finset.range (M + 1), q (t + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ ↦ hq0 (t + 1)
      have hshift : ∑ t ∈ Finset.range (M + 1), q (t + 1) ≤
          ∑ t ∈ Finset.range (M + 2), q t := by
        rw [Finset.sum_range_succ' q (M + 1)]
        exact le_add_of_nonneg_right (hq0 0)
      have htel := (sum_le_mul_sub_of_le_mul_diff hstep (M + 2)).trans
        (mul_le_mul_of_nonneg_left (sub_le_sub_left (hlb (M + 2)) (Φ 0)) hC)
      have htot : (F.card : ℝ) * η ^ 2 ≤ C * (Φ 0 - Φ_lb) :=
        hcard.trans (hsum_le.trans (hshift.trans htel))
      calc (F.card : ℝ) ≤ (C * (Φ 0 - Φ_lb)) / η ^ 2 := (le_div_iff₀ hη2).mpr htot
        _ = (C / η ^ 2) * (Φ 0 - Φ_lb) := by ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hFe, Finset.card_empty, Nat.cast_zero]
      have h0 : 0 ≤ Φ 0 - Φ_lb := sub_nonneg.mpr (hlb 0)
      positivity
  have hfin : S.Finite := by
    by_contra hinf
    obtain ⟨N, hN⟩ := exists_nat_gt ((C / η ^ 2) * (Φ 0 - Φ_lb))
    obtain ⟨F, hFS, hFcard⟩ := (Set.Infinite.exists_subset_card_eq hinf N)
    have hbd := hfinset_bd F hFS
    have : (N : ℝ) ≤ (C / η ^ 2) * (Φ 0 - Φ_lb) := hFcard ▸ hbd
    linarith
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card S hfin]
  exact hfinset_bd hfin.toFinset fun t ht ↦ hfin.mem_toFinset.mp ht

/-- First-hitting-time bound: if `η ^ 2 ≤ q (t + 1)` holds for all `t < K`, then
`(K : ℝ) ≤ (C / η ^ 2) * (Φ 0 - Φ_lb)`. -/
theorem nat_le_of_forall_lt_le_mul_diff {q Φ : ℕ → ℝ} {C Φ_lb η : ℝ}
    (hC : 0 ≤ C) (hη : 0 < η) (hq0 : ∀ t : ℕ, 0 ≤ q t)
    (hstep : ∀ t : ℕ, q t ≤ C * (Φ t - Φ (t + 1))) (hlb : ∀ t : ℕ, Φ_lb ≤ Φ t)
    {K : ℕ} (hK : ∀ t < K, η ^ 2 ≤ q (t + 1)) :
    (K : ℝ) ≤ (C / η ^ 2) * (Φ 0 - Φ_lb) := by
  have ⟨hfin, hncard⟩ := finite_and_ncard_le_of_le_mul_diff hC hη hq0 hstep hlb
  have hsub : (↑(Finset.range K) : Set ℕ) ⊆ {t : ℕ | η ^ 2 ≤ q (t + 1)} := by
    intro t ht
    exact hK t (Finset.mem_range.mp (Finset.mem_coe.mp ht))
  have hle := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_coe_finset, Finset.card_range] at hle
  exact (Nat.cast_le.mpr hle).trans hncard

end TelescopingDescent

end Papers.arxiv_2303_01515
