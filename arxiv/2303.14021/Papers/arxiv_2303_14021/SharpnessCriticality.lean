module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ewa Bednarczuk, Giovanni Bruccola, Gabriele
   Scrivanti, The Hung Tran, "Forward-Backward algorithms for weakly convex problems",
   arXiv:2303.14021 (v1), https://arxiv.org/abs/2303.14021. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_14021.ProximalMapping

import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Sharpness, Approximate Criticality Rings, and Subdifferential Error Bounds

Formalizes the sharpness examples, `C`-`ε`-criticality localization theorems, quadratic-growth
counterexample, and subdifferential error bound analysis of Section 4 of
Bednarczuk, Bruccola, Scrivanti, and Tran, *Forward-Backward algorithms for weakly convex problems*
(`arXiv:2303.14021v1`, `13_arxiv.tex`), strictly inside
`namespace Papers.arxiv_2303_14021` under standard Lean axioms.

## Main declarations

* `solutionSet_absQuadPenalty`, `infDist_solutionSet_absQuadPenalty`,
  `absQuadPenalty_ge_mul_infDist`, `isGloballySharp_absQuadPenalty`,
  `isGloballySharp_absQuadPenalty_half`: Example 2 establishing global
  sharpness of `x ↦ |(x - a)(x - b)|` with modulus `0 < δ ≤ |a - b| / 2`.
* `mul_infDist_le_add_eps_of_mem_epsCritSet`, `prop_eps_statpoint`, `prop_eps_statpoint_pos_dist`,
  `not_prop_eps_statpoint_pos_dist_without_isClosed`, `prop_eps_statpoint_zero_const`,
  `rem_local_sharp`, `rem_local_sharp_pos_dist`: Proposition 2 and
  Remark 2 localizing `C`-`ε`-critical points into
  `dist(x, S) ≤ τ₁(ε)` or `dist(x, S) ≥ τ₂(ε)`, together with a counterexample on `ℝ` when `S` is
  not closed.
* `critLower_zero`, `critUpper_zero`, `rmk_statpoint`, `rmk_statpoint_gammaRho`,
  `absQuadPenalty_ge_sub_sq_midpoint`, `mem_epsCritSet_midpoint_absQuadPenalty`,
  `infDist_midpoint_solutionSet_absQuadPenalty`: Remark 3 and Example 3 demonstrating tightness
  of the `μ / C` (`2μ / ρ`) separation bound.
* `not_isLocallySharp_sq`: non-sharpness of `x ↦ x ^ 2` (`13_arxiv.tex:834`).
* `proxSubdiffUnion`, `proxCritSet`, `HasSubdiffErrorBound`,
  `HasSubdiffErrorBound.infDist_le_mul_infDist`, `not_hasSubdiffErrorBound_exp`,
  `proxSubdiffUnion_absQuadPenalty_neg_one_one`, `infDist_zero_proxSubdiffUnion_absQuadPenalty`,
  `infDist_zero_proxSubdiffUnion_absQuadPenalty_of_mem`,
  `hasSubdiffErrorBound_absQuadPenalty_neg_one_one`,
  `local_error_bound_absQuadPenalty_neg_one_one`,
  `not_global_error_bound_absQuadPenalty_neg_one_one`: proximal subdifferential error bound
  definition (`13_arxiv.tex:839–844`), empty-critical-set negative benchmark (`x ↦ exp x`), and
  Example 4 (`13_arxiv.tex:847–870`).

## Source correspondence

Anchored to `13_arxiv.tex` (`arXiv:2303.14021v1`):

* `\label{ex:sharpness}` (`13_arxiv.tex:675–688`): `solutionSet_absQuadPenalty`,
  `infDist_solutionSet_absQuadPenalty`, `absQuadPenalty_ge_mul_infDist`,
  `isGloballySharp_absQuadPenalty`, `isGloballySharp_absQuadPenalty_half`.
* `\label{prop:eps:statpoint}` (`13_arxiv.tex:695–731`), `\eqref{eq:eps:quadratic_equation}`
  (`13_arxiv.tex:725`): `mul_infDist_le_add_eps_of_mem_epsCritSet`, `prop_eps_statpoint`,
  `prop_eps_statpoint_pos_dist`, `not_prop_eps_statpoint_pos_dist_without_isClosed`,
  `prop_eps_statpoint_zero_const`.
* `\label{rem:local_sharp}` (`13_arxiv.tex:735–738`): `rem_local_sharp`,
  `rem_local_sharp_pos_dist`.
* `\label{rmk:statpoint}` (`13_arxiv.tex:743–755`): `critLower_zero`, `critUpper_zero`,
  `rmk_statpoint`, `rmk_statpoint_gammaRho`.
* `\label{ex:critical_points}` (`13_arxiv.tex:761–783`): `absQuadPenalty_ge_sub_sq_midpoint`,
  `mem_epsCritSet_midpoint_absQuadPenalty`, `infDist_midpoint_solutionSet_absQuadPenalty`.
* `13_arxiv.tex:834`: `not_isLocallySharp_sq`.
* `13_arxiv.tex:839–870`: `proxSubdiffUnion`, `proxCritSet`, `HasSubdiffErrorBound`,
  `HasSubdiffErrorBound.infDist_le_mul_infDist`, `not_hasSubdiffErrorBound_exp`,
  `proxSubdiffUnion_absQuadPenalty_neg_one_one`, `infDist_zero_proxSubdiffUnion_absQuadPenalty`,
  `infDist_zero_proxSubdiffUnion_absQuadPenalty_of_mem`,
  `hasSubdiffErrorBound_absQuadPenalty_neg_one_one`,
  `local_error_bound_absQuadPenalty_neg_one_one`,
  `not_global_error_bound_absQuadPenalty_neg_one_one`.

## Formalization notes

* Proposition 2 (`\label{prop:eps:statpoint}`, `13_arxiv.tex:697–709`, `arXiv:2303.14021v1`):
  strict positivity `0 < dist(x, S)` for `x ∉ S` requires `S` to be closed (automatic when `h` is
  lower semicontinuous, disproved without closedness in
  `not_prop_eps_statpoint_pos_dist_without_isClosed`); `C > 0` vs `C = 0` (`τ_i(ε)` dividing by
  `2C`) is formalized in `prop_eps_statpoint`, `prop_eps_statpoint_pos_dist`, and
  `prop_eps_statpoint_zero_const`.
* Example 4 (`13_arxiv.tex:847–870`, `arXiv:2303.14021v1`) exhibits two statement discrepancies for
  `f̄(x) = |x ^ 2 - 1|`: (1) `dist(0, ∂_P f̄(x)) = 2 |x|` holds on `ℝ \ {-1, 1}`
  (`infDist_zero_proxSubdiffUnion_absQuadPenalty`), whereas at the kinks `x = ±1`, `0 ∈ ∂_P f̄(±1)`
  so `dist(0, ∂_P f̄(±1)) = 0 ≠ 2 |±1|` (`infDist_zero_proxSubdiffUnion_absQuadPenalty_of_mem`);
  (2) Definition 9 (`13_arxiv.tex:839–844`) states the subdifferential error bound relative to
  `crit f̄ = {-1, 0, 1}`, under which `f̄` actually satisfies the global sublevel bound with uniform
  modulus `ℓ = 1 / 2` (`hasSubdiffErrorBound_absQuadPenalty_neg_one_one`), whereas Example 4
  evaluates distance to `solutionSet f̄ = {-1, 1}`, which holds locally on `B(S, ε)` (`0 < ε < 1`,
  `local_error_bound_absQuadPenalty_neg_one_one`) and fails globally at the non-optimal critical
  point `x = 0` (`not_global_error_bound_absQuadPenalty_neg_one_one`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2303_14021

open Filter Set Topology VariationalAnalysis
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Global sharpness of `x ↦ |(x - a)(x - b)|` -/

section ExampleSharpness

/-- The solution set of `x ↦ |(x - a)(x - b)|` on `ℝ` is `{a, b}`. -/
theorem solutionSet_absQuadPenalty (a b : ℝ) :
    solutionSet (fun x : ℝ ↦ (absQuadPenalty a b x : EReal)) = {a, b} := by
  ext x
  rw [mem_solutionSet_iff]
  simp only [EReal.coe_le_coe_iff, absQuadPenalty_apply, mem_insert_iff, mem_singleton_iff]
  constructor
  · intro hmin
    have h0 : |(x - a) * (x - b)| ≤ 0 := by simpa using hmin a
    have heq : (x - a) * (x - b) = 0 :=
      abs_eq_zero.1 (le_antisymm h0 (abs_nonneg _))
    exact (mul_eq_zero.1 heq).imp sub_eq_zero.1 sub_eq_zero.1
  · rintro (hxa | hxb) y
    · rw [hxa, sub_self, zero_mul, abs_zero]; exact abs_nonneg _
    · rw [hxb, sub_self, mul_zero, abs_zero]; exact abs_nonneg _

/-- For all `a, b, x ∈ ℝ`, the distance from `x` to the solution set of `absQuadPenalty a b` equals
`min |x - a| |x - b|`. -/
theorem infDist_solutionSet_absQuadPenalty (a b x : ℝ) :
    Metric.infDist x (solutionSet (fun z : ℝ ↦ (absQuadPenalty a b z : EReal))) =
      min |x - a| |x - b| := by
  rw [solutionSet_absQuadPenalty]
  refine le_antisymm ?_ ?_
  · refine le_min ?_ ?_
    · exact (Metric.infDist_le_dist_of_mem (mem_insert a {b})).trans_eq (Real.dist_eq x a)
    · exact (Metric.infDist_le_dist_of_mem (mem_insert_of_mem a (mem_singleton b))).trans_eq
        (Real.dist_eq x b)
  · refine (Metric.le_infDist ⟨a, mem_insert a {b}⟩).2 fun y hy ↦ ?_
    rcases mem_insert_iff.1 hy with hya | hyb
    · rw [hya]; exact (min_le_left _ _).trans_eq (Real.dist_eq x a).symm
    · rw [mem_singleton_iff.1 hyb]
      exact (min_le_right _ _).trans_eq (Real.dist_eq x b).symm

/-- Pointwise lower bound `δ * min |x - a| |x - b| ≤ |(x - a)(x - b)|` for every `x ∈ ℝ` whenever
`δ ≤ |a - b| / 2`. -/
theorem absQuadPenalty_ge_mul_infDist {a b δ : ℝ} (hδ_le : δ ≤ |a - b| / 2) (x : ℝ) :
    δ * min |x - a| |x - b| ≤ absQuadPenalty a b x := by
  rw [absQuadPenalty_apply, abs_mul]
  have htri : |a - b| ≤ |x - a| + |x - b| := by
    calc |a - b| = |(a - x) + (x - b)| := by ring_nf
      _ ≤ |a - x| + |x - b| := abs_add_le _ _
      _ = |x - a| + |x - b| := by rw [abs_sub_comm]
  rcases le_total |x - a| |x - b| with hle | hle
  · rw [min_eq_left hle]
    have hδb : δ ≤ |x - b| := by linarith
    calc δ * |x - a| ≤ |x - b| * |x - a| := mul_le_mul_of_nonneg_right hδb (abs_nonneg _)
      _ = |x - a| * |x - b| := mul_comm _ _
  · rw [min_eq_right hle]
    have hδa : δ ≤ |x - a| := by linarith
    exact mul_le_mul_of_nonneg_right hδa (abs_nonneg _)

/-- Global sharpness of `x ↦ |(x - a)(x - b)|` on `ℝ` with any modulus `0 < δ ≤ |a - b| / 2`. -/
theorem isGloballySharp_absQuadPenalty {a b δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ |a - b| / 2) :
    IsGloballySharp δ (fun x : ℝ ↦ (absQuadPenalty a b x : EReal)) := by
  rw [isGloballySharp_iff]
  have ha_mem : a ∈ solutionSet (fun x : ℝ ↦ (absQuadPenalty a b x : EReal)) := by
    rw [solutionSet_absQuadPenalty]; exact mem_insert a {b}
  have hiInf : (⨅ z : ℝ, (absQuadPenalty a b z : EReal)) = ((0 : ℝ) : EReal) := by
    rw [← apply_eq_iInf_of_mem_solutionSet ha_mem, absQuadPenalty_apply, sub_self, zero_mul,
      abs_zero]
  refine ⟨hδ_pos, ⟨a, ha_mem⟩, fun x ↦ ?_⟩
  rw [hiInf, infDist_solutionSet_absQuadPenalty, ← EReal.coe_add, zero_add, EReal.coe_le_coe_iff]
  exact absQuadPenalty_ge_mul_infDist hδ_le x

/-- Global sharpness of `x ↦ |(x - a)(x - b)|` on `ℝ` with maximal modulus `|a - b| / 2` when
`a ≠ b`. -/
theorem isGloballySharp_absQuadPenalty_half {a b : ℝ} (hab : a ≠ b) :
    IsGloballySharp (|a - b| / 2) (fun x : ℝ ↦ (absQuadPenalty a b x : EReal)) :=
  isGloballySharp_absQuadPenalty (half_pos (abs_pos.2 (sub_ne_zero.2 hab))) le_rfl

end ExampleSharpness

/-! ### Criticality ring localization -/

section CriticalityRings

private lemma mul_le_quad_infDist_of_forall_mem {X : Type*} [PseudoMetricSpace X] {S : Set X}
    (hne : S.Nonempty) {C ε lhs : ℝ} (hC : 0 ≤ C) {x : X}
    (hbound : ∀ y ∈ S, lhs ≤ C * dist x y ^ 2 + ε) :
    lhs ≤ C * Metric.infDist x S ^ 2 + ε := by
  set d := Metric.infDist x S
  have hd_nn : 0 ≤ d := Metric.infDist_nonneg
  by_contra hlt
  push Not at hlt
  set gap := lhs - (C * d ^ 2 + ε)
  have hgap : 0 < gap := sub_pos.2 hlt
  set η := min 1 (gap / (2 * (C + 1) * (2 * d + 1)))
  have hη_pos : 0 < η := lt_min zero_lt_one (by positivity)
  have hη_le1 : η ≤ 1 := min_le_left _ _
  obtain ⟨y, hyS, hdy⟩ := (Metric.infDist_lt_iff hne).1 (lt_add_of_pos_right d hη_pos)
  have hdy_nn : 0 ≤ dist x y := dist_nonneg
  have hsq : dist x y ^ 2 ≤ (d + η) ^ 2 := by nlinarith
  have hCsq : C * dist x y ^ 2 ≤ C * (d + η) ^ 2 := mul_le_mul_of_nonneg_left hsq hC
  have hexp : C * (d + η) ^ 2 ≤ C * d ^ 2 + (C + 1) * η * (2 * d + 1) := by
    have h1 : C * (d + η) ^ 2 = C * d ^ 2 + C * η * (2 * d + η) := by ring
    have h2 : C * η * (2 * d + η) ≤ (C + 1) * η * (2 * d + 1) := by
      have h2d : 2 * d + η ≤ 2 * d + 1 := by linarith
      have hC1 : C * η ≤ (C + 1) * η := by nlinarith [hη_pos.le]
      exact mul_le_mul hC1 h2d (by positivity) (by positivity)
    linarith
  have hrem : (C + 1) * η * (2 * d + 1) ≤ gap / 2 := by
    have hle : η ≤ gap / (2 * (C + 1) * (2 * d + 1)) := min_le_right _ _
    have hden : 0 < 2 * (C + 1) * (2 * d + 1) := by positivity
    have hmul := (le_div_iff₀ hden).1 hle
    linarith
  linarith [hbound y hyS]

private lemma crit_quadratic_roots {μ C ε d : ℝ} (hC : 0 < C) (hdisc : 4 * C * ε ≤ μ ^ 2)
    (hq : μ * d ≤ C * d ^ 2 + ε) :
    critUpper μ C ε ≤ d ∨ d ≤ critLower μ C ε := by
  by_contra hnot
  push Not at hnot
  obtain ⟨h_lt_up, h_gt_low⟩ := hnot
  set r := Real.sqrt (μ ^ 2 - 4 * C * ε)
  have hr_sq : r ^ 2 = μ ^ 2 - 4 * C * ε := Real.sq_sqrt (by linarith)
  have h2C : 2 * C ≠ 0 := by positivity
  have hf1 : 2 * C * (d - critLower μ C ε) = 2 * C * d - (μ - r) := by
    rw [critLower_def, mul_sub, mul_div_cancel₀ _ h2C]
  have hf2 : 2 * C * (d - critUpper μ C ε) = 2 * C * d - (μ + r) := by
    rw [critUpper_def, mul_sub, mul_div_cancel₀ _ h2C]
  have hprod : (2 * C * (d - critLower μ C ε)) * (2 * C * (d - critUpper μ C ε)) =
      4 * C * (C * d ^ 2 - μ * d + ε) := by
    rw [hf1, hf2]
    calc (2 * C * d - (μ - r)) * (2 * C * d - (μ + r))
        = 4 * C ^ 2 * d ^ 2 - 4 * C * μ * d + (μ ^ 2 - r ^ 2) := by ring
      _ = 4 * C * (C * d ^ 2 - μ * d + ε) := by rw [hr_sq]; ring
  have hneg : (2 * C * (d - critLower μ C ε)) * (2 * C * (d - critUpper μ C ε)) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos (by positivity) (sub_pos.2 h_gt_low))
      (mul_neg_of_pos_of_neg (by positivity) (sub_neg.2 h_lt_up))
  have hnn : 0 ≤ 4 * C * (C * d ^ 2 - μ * d + ε) :=
    mul_nonneg (by positivity) (by linarith)
  linarith

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- For a proper `μ`-globally sharp functional `h : X → EReal` on a real inner product space `X`,
`C ≥ 0`, and `x ∈ epsCritSet C ε h`, the distance `d = dist(x, solutionSet h)` satisfies
`μ * d ≤ C * d ^ 2 + ε`. -/
theorem mul_infDist_le_add_eps_of_mem_epsCritSet {μ C ε : ℝ} {h : X → EReal}
    (hh : TauCeti.IsProper h) (hs : IsGloballySharp μ h) (hC : 0 ≤ C)
    {x : X} (hx : x ∈ epsCritSet C ε h) :
    μ * Metric.infDist x (solutionSet h) ≤ C * Metric.infDist x (solutionSet h) ^ 2 + ε := by
  rw [mem_epsCritSet_iff, mem_proxEpsSubdiff_iff] at hx
  obtain ⟨hx_bot, hx_top, hx_sub⟩ := hx
  obtain ⟨-, hS_ne, -⟩ := isGloballySharp_iff.1 hs
  refine mul_le_quad_infDist_of_forall_mem hS_ne hC fun y hy ↦ ?_
  obtain ⟨hy_bot, hy_top⟩ := finite_of_mem_solutionSet hh hy
  have hstep := hx_sub y
  rw [inner_zero_left, zero_sub, ← EReal.coe_toReal hx_top hx_bot,
    ← EReal.coe_toReal hy_top hy_bot, ← EReal.coe_add, EReal.coe_le_coe_iff,
     ← dist_eq_norm, dist_comm y x] at hstep
  have hsh := hs.mul_infDist_le_sub_toReal hh hy hx_top
  linarith

/-- For a proper `μ`-globally sharp functional `h : X → EReal` with `C > 0` and
`ε < μ ^ 2 / (4 * C)`, every `x ∈ epsCritSet C ε h` satisfies either
`critUpper μ C ε ≤ dist(x, solutionSet h)` or `dist(x, solutionSet h) ≤ critLower μ C ε`. -/
theorem prop_eps_statpoint {μ C ε : ℝ} {h : X → EReal}
    (hh : TauCeti.IsProper h) (hs : IsGloballySharp μ h) (hC : 0 < C)
    (hε : ε < μ ^ 2 / (4 * C)) {x : X} (hx : x ∈ epsCritSet C ε h) :
    critUpper μ C ε ≤ Metric.infDist x (solutionSet h) ∨
      Metric.infDist x (solutionSet h) ≤ critLower μ C ε := by
  have hdisc : 4 * C * ε < μ ^ 2 := by
    have h4C : 0 < 4 * C := by positivity
    have := (lt_div_iff₀ h4C).1 hε
    linarith
  exact crit_quadratic_roots hC hdisc.le
    (mul_infDist_le_add_eps_of_mem_epsCritSet hh hs hC.le hx)

/-- When `h : X → EReal` is proper and `μ`-globally sharp with closed `solutionSet h`, `C > 0`, and
`ε < μ ^ 2 / (4 * C)`, every `x ∈ epsCritSet C ε h \ solutionSet h` satisfies either
`critUpper μ C ε ≤ dist(x, solutionSet h)` or `0 < dist(x, solutionSet h) ≤ critLower μ C ε`. -/
theorem prop_eps_statpoint_pos_dist {μ C ε : ℝ} {h : X → EReal}
    (hh : TauCeti.IsProper h) (hS : IsClosed (solutionSet h)) (hs : IsGloballySharp μ h)
    (hC : 0 < C) (hε : ε < μ ^ 2 / (4 * C))
    {x : X} (hx : x ∈ epsCritSet C ε h \ solutionSet h) :
    critUpper μ C ε ≤ Metric.infDist x (solutionSet h) ∨
      (0 < Metric.infDist x (solutionSet h) ∧
        Metric.infDist x (solutionSet h) ≤ critLower μ C ε) := by
  obtain ⟨-, hS_ne, -⟩ := isGloballySharp_iff.1 hs
  have hpos : 0 < Metric.infDist x (solutionSet h) :=
    (hS.notMem_iff_infDist_pos hS_ne).1 hx.2
  exact (prop_eps_statpoint hh hs hC hε hx.1).imp id fun hle ↦ ⟨hpos, hle⟩

/-- Without closedness of `solutionSet h`, there exist a proper `1`-globally sharp functional
`h : ℝ → EReal`, parameters `C > 0` and `0 ≤ ε < 1 / (4 * C)`, and a non-optimal point
`x ∈ epsCritSet C ε h \ solutionSet h` with `dist(x, solutionSet h) = 0`, refuting both
`critUpper 1 C ε ≤ dist(x, solutionSet h)` and `0 < dist(x, solutionSet h)`. -/
theorem not_prop_eps_statpoint_pos_dist_without_isClosed :
    ∃ (h : ℝ → EReal) (μ C ε x : ℝ),
      TauCeti.IsProper h ∧ IsGloballySharp μ h ∧ 0 < C ∧ 0 ≤ ε ∧ ε < μ ^ 2 / (4 * C) ∧
        x ∈ epsCritSet C ε h \ solutionSet h ∧
        ¬ (critUpper μ C ε ≤ Metric.infDist x (solutionSet h) ∨
            (0 < Metric.infDist x (solutionSet h) ∧
              Metric.infDist x (solutionSet h) ≤ critLower μ C ε)) := by
  classical
  let hR : ℝ → ℝ := fun z ↦ if z ∈ Ioc (0 : ℝ) 1 then 0 else |z| + 1
  let h : ℝ → EReal := fun z ↦ (hR z : EReal)
  have hR_nn : ∀ z : ℝ, 0 ≤ hR z := fun z ↦ by dsimp [hR]; split_ifs <;> positivity
  have h1_mem : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  have h1_val : hR 1 = 0 := by simp [hR]
  have hS : solutionSet h = Ioc 0 1 := by
    ext z
    simp only [mem_solutionSet_iff, h, EReal.coe_le_coe_iff]
    refine ⟨fun hz ↦ ?_, fun hz y ↦ ?_⟩
    · by_contra hnot
      have hle := hz 1
      simp only [hR, hnot, ↓reduceIte, h1_val] at hle
      linarith [abs_nonneg z]
    · simp only [hR, hz, ↓reduceIte]; exact hR_nn y
  have hiInf : (⨅ z : ℝ, h z) = 0 := le_antisymm
    (iInf_le_of_le 1 (by simp [h, h1_val]))
    (le_iInf fun z ↦ EReal.coe_nonneg.2 (hR_nn z))
  have hprop : TauCeti.IsProper h :=
    TauCeti.isProper_iff.2 ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨1, EReal.coe_ne_top _⟩⟩
  have hsharp : IsGloballySharp 1 h := by
    rw [isGloballySharp_iff]
    refine ⟨zero_lt_one, ⟨1, hS.symm ▸ h1_mem⟩, fun z ↦ ?_⟩
    rw [hiInf, zero_add, one_mul, hS]
    exact EReal.coe_le_coe_iff.2 (by
      dsimp [hR]; split_ifs with hz
      · exact (Metric.infDist_zero_of_mem hz).le
      · exact ((Metric.infDist_le_dist_of_mem h1_mem).trans_eq (Real.dist_eq z 1)).trans
          ((abs_sub z 1).trans_eq (by norm_num)))
  have hcrit : (0 : ℝ) ∈ epsCritSet (1 / 8) 1 h \ solutionSet h := by
    refine ⟨(mem_epsCritSet_iff).2 ?_, by simp [hS]⟩
    refine (mem_proxEpsSubdiff_coe_iff hR).2 fun y ↦ ?_
    have h0_val : hR 0 = 1 := by simp [hR]
    have hy_nn := hR_nn y
    rw [h0_val, inner_zero_left, sub_zero, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg y]
  have hd0 : Metric.infDist 0 (solutionSet h) = 0 := by
    rw [hS]
    refine le_antisymm (le_of_forall_pos_le_add fun r hr ↦ ?_) Metric.infDist_nonneg
    set t : ℝ := min (r / 2) 1
    have ht_mem : t ∈ Ioc (0 : ℝ) 1 := ⟨lt_min (half_pos hr) zero_lt_one, min_le_right _ _⟩
    exact (Metric.infDist_le_dist_of_mem ht_mem).trans (by
      rw [zero_add, Real.dist_eq, zero_sub, abs_neg, abs_of_pos ht_mem.1]
      exact (min_le_left _ _).trans (by linarith))
  refine ⟨h, 1, 1 / 8, 1, 0, hprop, hsharp, by norm_num, by norm_num, by norm_num, hcrit, ?_⟩
  rw [hd0]; push Not
  refine ⟨?_, fun hpos ↦ (lt_irrefl (0 : ℝ) hpos).elim⟩
  rw [critUpper_def]; positivity

/-- When `C = 0`, every `0`-`ε`-critical point `x ∈ epsCritSet 0 ε h` of a proper `μ`-globally
sharp functional `h : X → EReal` satisfies `dist(x, solutionSet h) ≤ ε / μ`. -/
theorem prop_eps_statpoint_zero_const {μ ε : ℝ} {h : X → EReal}
    (hh : TauCeti.IsProper h) (hs : IsGloballySharp μ h) {x : X} (hx : x ∈ epsCritSet 0 ε h) :
    Metric.infDist x (solutionSet h) ≤ ε / μ := by
  have hq := mul_infDist_le_add_eps_of_mem_epsCritSet hh hs le_rfl hx
  rw [zero_mul, zero_add] at hq
  exact (le_div_iff₀ (isGloballySharp_iff.1 hs).1).2 (by linarith)

/-- For a proper `(μ, δ)`-locally sharp functional `h : X → EReal` with `C > 0`,
`ε < μ ^ 2 / (4 * C)`, and `critUpper μ C ε < δ`, every `x ∈ epsCritSet C ε h` satisfies either
`critUpper μ C ε ≤ dist(x, solutionSet h)` or `dist(x, solutionSet h) ≤ critLower μ C ε`. -/
theorem rem_local_sharp {μ δ C ε : ℝ} {h : X → EReal}
    (hh : TauCeti.IsProper h) (hs : IsLocallySharp μ δ h) (hC : 0 < C)
    (hε : ε < μ ^ 2 / (4 * C)) (hδ : critUpper μ C ε < δ) {x : X}
    (hx : x ∈ epsCritSet C ε h) :
    critUpper μ C ε ≤ Metric.infDist x (solutionSet h) ∨
      Metric.infDist x (solutionSet h) ≤ critLower μ C ε := by
  set d := Metric.infDist x (solutionSet h)
  by_cases hup : critUpper μ C ε ≤ d
  · exact Or.inl hup
  · push Not at hup
    obtain ⟨-, -, hS_ne, hloc⟩ := isLocallySharp_iff.1 hs
    have hx_nbhd : x ∈ setNeighborhood (solutionSet h) δ :=
      (mem_setNeighborhood_iff_infDist_lt hS_ne).2 (hup.trans hδ)
    have hsh_x := hloc x hx_nbhd
    rw [mem_epsCritSet_iff, mem_proxEpsSubdiff_iff] at hx
    obtain ⟨hx_bot, hx_top, hx_sub⟩ := hx
    have hq : μ * d ≤ C * d ^ 2 + ε := by
      refine mul_le_quad_infDist_of_forall_mem hS_ne hC.le fun y hy ↦ ?_
      obtain ⟨hy_bot, hy_top⟩ := finite_of_mem_solutionSet hh hy
      have hstep := hx_sub y
      rw [inner_zero_left, zero_sub, ← EReal.coe_toReal hx_top hx_bot,
        ← EReal.coe_toReal hy_top hy_bot, ← EReal.coe_add, EReal.coe_le_coe_iff,
        ← dist_eq_norm, dist_comm y x] at hstep
      have hsh_real := hsh_x
      rw [← apply_eq_iInf_of_mem_solutionSet hy, ← EReal.coe_toReal hy_top hy_bot,
        ← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_add, EReal.coe_le_coe_iff] at hsh_real
      linarith
    have hdisc : 4 * C * ε < μ ^ 2 := by
      have h4C : 0 < 4 * C := by positivity
      have := (lt_div_iff₀ h4C).1 hε
      linarith
    exact crit_quadratic_roots hC hdisc.le hq

/-- When `h : X → EReal` is proper and `(μ, δ)`-locally sharp with closed `solutionSet h`, `C > 0`,
`ε < μ ^ 2 / (4 * C)`, and `critUpper μ C ε < δ`, every `x ∈ epsCritSet C ε h \ solutionSet h`
satisfies either `critUpper μ C ε ≤ dist(x, solutionSet h)` or
`0 < dist(x, solutionSet h) ≤ critLower μ C ε`. -/
theorem rem_local_sharp_pos_dist {μ δ C ε : ℝ} {h : X → EReal}
    (hh : TauCeti.IsProper h) (hS : IsClosed (solutionSet h)) (hs : IsLocallySharp μ δ h)
    (hC : 0 < C) (hε : ε < μ ^ 2 / (4 * C)) (hδ : critUpper μ C ε < δ)
    {x : X} (hx : x ∈ epsCritSet C ε h \ solutionSet h) :
    critUpper μ C ε ≤ Metric.infDist x (solutionSet h) ∨
      (0 < Metric.infDist x (solutionSet h) ∧
        Metric.infDist x (solutionSet h) ≤ critLower μ C ε) := by
  have hpos : 0 < Metric.infDist x (solutionSet h) :=
    (hS.notMem_iff_infDist_pos (isLocallySharp_iff.1 hs).2.2.1).1 hx.2
  exact (rem_local_sharp hh hs hC hε hδ hx.1).imp id fun hle ↦ ⟨hpos, hle⟩

/-- At `ε = 0` with `μ ≥ 0`, the lower criticality radius vanishes: `critLower μ C 0 = 0`. -/
theorem critLower_zero {μ C : ℝ} (hμ : 0 ≤ μ) : critLower μ C 0 = 0 := by
  rw [critLower_def, mul_zero, sub_zero, Real.sqrt_sq hμ, sub_self, zero_div]

/-- At `ε = 0` with `μ ≥ 0` and `C > 0`, the upper criticality radius equals `μ / C`:
`critUpper μ C 0 = μ / C`. -/
theorem critUpper_zero {μ C : ℝ} (hμ : 0 ≤ μ) (hC : 0 < C) : critUpper μ C 0 = μ / C := by
  rw [critUpper_def, mul_zero, sub_zero, Real.sqrt_sq hμ]
  have hCne : C ≠ 0 := hC.ne'
  field_simp
  ring

/-- For a proper `μ`-globally sharp functional `h : X → EReal` with closed `solutionSet h` and
`C > 0`, every non-optimal exact `C`-critical point `x ∈ epsCritSet C 0 h \ solutionSet h` satisfies
`μ / C ≤ dist(x, solutionSet h)`. -/
theorem rmk_statpoint {μ C : ℝ} {h : X → EReal}
    (hh : TauCeti.IsProper h) (hS : IsClosed (solutionSet h)) (hs : IsGloballySharp μ h)
    (hC : 0 < C) :
    epsCritSet C 0 h \ solutionSet h ⊆ {x : X | μ / C ≤ Metric.infDist x (solutionSet h)} := by
  intro x hx
  have hμ : 0 < μ := (isGloballySharp_iff.1 hs).1
  have hε0 : (0 : ℝ) < μ ^ 2 / (4 * C) := by positivity
  rcases prop_eps_statpoint_pos_dist hh hS hs hC hε0 hx with hup | ⟨hpos, hlow⟩
  · rwa [critUpper_zero hμ.le hC] at hup
  · rw [critLower_zero hμ.le] at hlow
    exact False.elim (not_le_of_gt hpos hlow)

/-- For a `μ`-globally sharp functional `h ∈ Γ_ρ(X)` (`ρ > 0`), every non-optimal `(ρ / 2)`-critical
point `x ∈ epsCritSet (ρ / 2) 0 h \ solutionSet h` lies at distance at least `2 * μ / ρ` from
`solutionSet h`. -/
theorem rmk_statpoint_gammaRho {μ ρ : ℝ} {h : X → EReal}
    (hh : IsGammaRho ρ h) (hs : IsGloballySharp μ h) (hρ : 0 < ρ) :
    epsCritSet (ρ / 2) 0 h \ solutionSet h ⊆
      {x : X | 2 * μ / ρ ≤ Metric.infDist x (solutionSet h)} := by
  intro x hx
  have hle := rmk_statpoint hh.isProper
    (isClosed_solutionSet_of_lowerSemicontinuous hh.lowerSemicontinuous) hs (half_pos hρ) hx
  simp only [mem_ofPred_eq] at hle ⊢
  have hρne : ρ ≠ 0 := hρ.ne'
  have heq : μ / (ρ / 2) = 2 * μ / ρ := by field_simp
  rwa [heq] at hle

/-- Concave quadratic minorant `(a - b) ^ 2 / 4 - (x - (a + b) / 2) ^ 2 ≤ absQuadPenalty a b x` for
all `a, b, x ∈ ℝ`, attaining equality `(a - b) ^ 2 / 4` at `x = (a + b) / 2`. -/
theorem absQuadPenalty_ge_sub_sq_midpoint (a b x : ℝ) :
    (a - b) ^ 2 / 4 - (x - (a + b) / 2) ^ 2 ≤ absQuadPenalty a b x ∧
      absQuadPenalty a b ((a + b) / 2) = (a - b) ^ 2 / 4 := by
  rw [absQuadPenalty_apply, absQuadPenalty_apply]
  refine ⟨?_, ?_⟩
  · have hid : (a - b) ^ 2 / 4 - (x - (a + b) / 2) ^ 2 = -((x - a) * (x - b)) := by ring
    rw [hid]
    exact neg_le_abs _
  · have hprod : ((a + b) / 2 - a) * ((a + b) / 2 - b) = -((a - b) ^ 2 / 4) := by ring
    rw [hprod, abs_neg, abs_of_nonneg (by positivity)]

/-- For all `a, b ∈ ℝ` and `ε ≥ 0`, the midpoint `(a + b) / 2` belongs to `epsCritSet 1 ε` of
`x ↦ (absQuadPenalty a b x : EReal)`. -/
theorem mem_epsCritSet_midpoint_absQuadPenalty (a b : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    (a + b) / 2 ∈ epsCritSet 1 ε (fun x : ℝ ↦ (absQuadPenalty a b x : EReal)) := by
  rw [mem_epsCritSet_iff, absQuadPenalty_def]
  exact VariationalAnalysis.zero_mem_proxEpsSubdiff_abs_mul_sub hε

/-- For all `a, b ∈ ℝ`, the distance from the midpoint `(a + b) / 2` to the solution set of
`absQuadPenalty a b` equals `|a - b| / 2`. -/
theorem infDist_midpoint_solutionSet_absQuadPenalty (a b : ℝ) :
    Metric.infDist ((a + b) / 2)
        (solutionSet (fun x : ℝ ↦ (absQuadPenalty a b x : EReal))) =
      |a - b| / 2 := by
  rw [infDist_solutionSet_absQuadPenalty]
  have h1 : |(a + b) / 2 - a| = |a - b| / 2 := by
    have heq : (a + b) / 2 - a = -((a - b) / 2) := by ring
    rw [heq, abs_neg, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have h2 : |(a + b) / 2 - b| = |a - b| / 2 := by
    have heq : (a + b) / 2 - b = (a - b) / 2 := by ring
    rw [heq, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  rw [h1, h2, min_self]

end CriticalityRings

/-! ### Non-sharpness of `x ↦ x ^ 2` and subdifferential error bounds -/

section SubdiffErrorBound

private lemma solutionSet_sq :
    solutionSet (fun x : ℝ ↦ ((x ^ 2 : ℝ) : EReal)) = {0} := by
  ext x
  rw [mem_solutionSet_iff]
  simp only [EReal.coe_le_coe_iff, mem_singleton_iff]
  refine ⟨fun hmin ↦ sq_eq_zero_iff.1 (le_antisymm (by simpa using hmin 0) (sq_nonneg x)), ?_⟩
  rintro rfl y
  simpa using sq_nonneg y

/-- The quadratic function `x ↦ (x ^ 2 : EReal)` on `ℝ` is not `(μ, δ)`-locally sharp for any
`μ, δ ∈ ℝ`. -/
theorem not_isLocallySharp_sq (μ δ : ℝ) :
    ¬ IsLocallySharp μ δ (fun x : ℝ ↦ ((x ^ 2 : ℝ) : EReal)) := by
  intro hs
  obtain ⟨hμ, hδ, -, hloc⟩ := isLocallySharp_iff.1 hs
  have h0_mem : (0 : ℝ) ∈ solutionSet (fun x : ℝ ↦ ((x ^ 2 : ℝ) : EReal)) := by
    rw [solutionSet_sq]; exact mem_singleton 0
  have hiInf : (⨅ z : ℝ, ((z ^ 2 : ℝ) : EReal)) = ((0 : ℝ) : EReal) := by
    rw [← apply_eq_iInf_of_mem_solutionSet h0_mem]; norm_num
  set x := min (δ / 2) (μ / 2)
  have hx_pos : 0 < x := lt_min (half_pos hδ) (half_pos hμ)
  have hx_lt_δ : dist x 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hx_nbhd : x ∈ setNeighborhood (solutionSet (fun z : ℝ ↦ ((z ^ 2 : ℝ) : EReal))) δ :=
    mem_setNeighborhood_iff.2 ⟨0, h0_mem, hx_lt_δ⟩
  have hstep := hloc x hx_nbhd
  rw [hiInf, solutionSet_sq, Metric.infDist_singleton, Real.dist_eq, sub_zero, abs_of_pos hx_pos,
    ← EReal.coe_add, zero_add, EReal.coe_le_coe_iff] at hstep
  have hx_le_μ : x ≤ μ / 2 := min_le_right _ _
  nlinarith

section ErrorBoundDefs

private lemma iInf_ofReal_norm_eq_ofReal_infDist_zero {X : Type*} [SeminormedAddCommGroup X]
    {S : Set X} (hne : S.Nonempty) :
    (⨅ z ∈ S, ENNReal.ofReal ‖z‖) = ENNReal.ofReal (Metric.infDist 0 S) := by
  refine le_antisymm ?_ ?_
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hpos : (0 : ℝ) < ε := NNReal.coe_pos.2 hε
    obtain ⟨z, hzS, hdz⟩ := (Metric.infDist_lt_iff hne).1
      (lt_add_of_pos_right (Metric.infDist 0 S) hpos)
    rw [dist_zero_left] at hdz
    calc (⨅ w ∈ S, ENNReal.ofReal ‖w‖)
        ≤ ENNReal.ofReal ‖z‖ := iInf₂_le z hzS
      _ ≤ ENNReal.ofReal (Metric.infDist 0 S + ε) := ENNReal.ofReal_le_ofReal hdz.le
      _ = ENNReal.ofReal (Metric.infDist 0 S) + ε := by
          rw [ENNReal.ofReal_add Metric.infDist_nonneg ε.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  · refine le_iInf₂ fun z hz ↦ ENNReal.ofReal_le_ofReal ?_
    exact (Metric.infDist_le_dist_of_mem (x := (0 : X)) hz).trans_eq (dist_zero_left z)

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Unbounded-modulus proximal subdifferential `∂_P h(x₀) := ⋃_{C ≥ 0} ∂^0_C h(x₀)` on a real inner
product space `X`. -/
def proxSubdiffUnion (h : X → EReal) (x₀ : X) : Set X :=
  ⋃ (C : ℝ) (_ : 0 ≤ C), proxEpsSubdiff C 0 h x₀

/-- Definitional unfolding of `proxSubdiffUnion`. -/
theorem proxSubdiffUnion_def (h : X → EReal) (x₀ : X) :
    proxSubdiffUnion h x₀ = ⋃ (C : ℝ) (_ : 0 ≤ C), proxEpsSubdiff C 0 h x₀ := rfl

/-- Membership in `proxSubdiffUnion h x₀` holds iff `v ∈ proxEpsSubdiff C 0 h x₀` for some
`C ≥ 0`. -/
@[simp, grind =]
theorem mem_proxSubdiffUnion_iff {h : X → EReal} {x₀ v : X} :
    v ∈ proxSubdiffUnion h x₀ ↔ ∃ C ≥ 0, v ∈ proxEpsSubdiff C 0 h x₀ := by
  simp only [proxSubdiffUnion_def, mem_iUnion, exists_prop]

/-- Proximal critical set `crit h := {x : X | 0 ∈ proxSubdiffUnion h x}` of `h : X → EReal`. -/
def proxCritSet (h : X → EReal) : Set X :=
  {x : X | (0 : X) ∈ proxSubdiffUnion h x}

/-- Definitional unfolding of `proxCritSet`. -/
theorem proxCritSet_def (h : X → EReal) :
    proxCritSet h = {x : X | (0 : X) ∈ proxSubdiffUnion h x} := rfl

/-- Membership characterization `x ∈ proxCritSet h ↔ 0 ∈ proxSubdiffUnion h x`. -/
@[simp, grind =]
theorem mem_proxCritSet_iff {h : X → EReal} {x : X} :
    x ∈ proxCritSet h ↔ (0 : X) ∈ proxSubdiffUnion h x := Iff.rfl

/-- Sublevel proximal subdifferential error bound: `h : X → EReal` is bounded from below by a real
constant and for every `v ≥ ⨅ z, h z` there exists `ℓ > 0` such that for all `x` with `h x ≤ v`,
`Metric.infEDist x (proxCritSet h)` is at most
`ENNReal.ofReal ℓ * ⨅ z ∈ proxSubdiffUnion h x, ENNReal.ofReal ‖z‖` (valued in `ℝ≥0∞` so both
`proxCritSet h = ∅` and `proxSubdiffUnion h x = ∅` evaluate to `⊤`). -/
def HasSubdiffErrorBound (h : X → EReal) : Prop :=
  (∃ m : ℝ, ∀ x : X, (m : EReal) ≤ h x) ∧
    ∀ v : ℝ, (⨅ z, h z) ≤ (v : EReal) →
      ∃ ℓ > 0, ∀ x : X, h x ≤ (v : EReal) →
        Metric.infEDist x (proxCritSet h) ≤
          ENNReal.ofReal ℓ * ⨅ z ∈ proxSubdiffUnion h x, ENNReal.ofReal ‖z‖

/-- Definitional unfolding of `HasSubdiffErrorBound`. -/
theorem hasSubdiffErrorBound_def (h : X → EReal) :
    HasSubdiffErrorBound h =
      ((∃ m : ℝ, ∀ x : X, (m : EReal) ≤ h x) ∧
        ∀ v : ℝ, (⨅ z, h z) ≤ (v : EReal) →
          ∃ ℓ > 0, ∀ x : X, h x ≤ (v : EReal) →
            Metric.infEDist x (proxCritSet h) ≤
              ENNReal.ofReal ℓ * ⨅ z ∈ proxSubdiffUnion h x, ENNReal.ofReal ‖z‖) := rfl

/-- Equivalence characterization of `HasSubdiffErrorBound`. -/
@[simp, grind =]
theorem hasSubdiffErrorBound_iff {h : X → EReal} :
    HasSubdiffErrorBound h ↔
      (∃ m : ℝ, ∀ x : X, (m : EReal) ≤ h x) ∧
        ∀ v : ℝ, (⨅ z, h z) ≤ (v : EReal) →
          ∃ ℓ > 0, ∀ x : X, h x ≤ (v : EReal) →
            Metric.infEDist x (proxCritSet h) ≤
              ENNReal.ofReal ℓ * ⨅ z ∈ proxSubdiffUnion h x, ENNReal.ofReal ‖z‖ := Iff.rfl

/-- Real-valued consequence of `HasSubdiffErrorBound`: on any nonempty sublevel `{z | h z ≤ v}`,
there exists `ℓ > 0` such that at every `x` with `h x ≤ v` and `(proxSubdiffUnion h x).Nonempty`,
`proxCritSet h` is nonempty and
`Metric.infDist x (proxCritSet h) ≤ ℓ * Metric.infDist 0 (proxSubdiffUnion h x)`. -/
theorem HasSubdiffErrorBound.infDist_le_mul_infDist {h : X → EReal} (heb : HasSubdiffErrorBound h)
    {v : ℝ} (hsub : {z : X | h z ≤ (v : EReal)}.Nonempty) :
    ∃ ℓ > 0, ∀ x : X, h x ≤ (v : EReal) → (proxSubdiffUnion h x).Nonempty →
      (proxCritSet h).Nonempty ∧
        Metric.infDist x (proxCritSet h) ≤ ℓ * Metric.infDist 0 (proxSubdiffUnion h x) := by
  obtain ⟨z₀, hz₀⟩ := hsub
  obtain ⟨ℓ, hℓ, hbound⟩ := (hasSubdiffErrorBound_iff.1 heb).2 v ((iInf_le h z₀).trans hz₀)
  refine ⟨ℓ, hℓ, fun x hx hne ↦ ?_⟩
  have hstep := hbound x hx
  rw [iInf_ofReal_norm_eq_ofReal_infDist_zero hne, ← ENNReal.ofReal_mul hℓ.le] at hstep
  have hne_top : Metric.infEDist x (proxCritSet h) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hstep
  exact ⟨nonempty_iff_ne_empty.2 (mt Metric.infEDist_eq_top_iff.2 hne_top),
    ENNReal.toReal_le_of_le_ofReal (mul_nonneg hℓ.le Metric.infDist_nonneg) hstep⟩

end ErrorBoundDefs

/-- The strictly convex exponential `x ↦ (Real.exp x : EReal)` on `ℝ` is bounded from below by `0`
with nonempty proximal subdifferential at `0`, yet has empty `proxCritSet` and therefore fails
`HasSubdiffErrorBound`. -/
theorem not_hasSubdiffErrorBound_exp :
    ¬ HasSubdiffErrorBound (fun x : ℝ ↦ (Real.exp x : EReal)) := by
  intro heb
  let expE : ℝ → EReal := fun x ↦ (Real.exp x : EReal)
  have hcrit : proxCritSet expE = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx ↦ ?_
    obtain ⟨C, hC, h0⟩ := mem_proxSubdiffUnion_iff.1 hx
    rw [mem_proxEpsSubdiff_coe_iff] at h0
    have hexp_pos : 0 < Real.exp x := Real.exp_pos x
    set t := min 1 (Real.exp x / (4 * (C + 1)))
    have ht_pos : 0 < t := lt_min zero_lt_one (by positivity)
    have ht_le1 : t ≤ 1 := min_le_left _ _
    have hstep := h0 (x - t)
    simp only [inner_zero_left, add_zero, sub_zero, Real.norm_eq_abs, sub_sub_cancel_left, abs_neg,
      sq_abs] at hstep
    have hexp_t : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    have hmul_le : (Real.exp x - C * t ^ 2) * (1 + t) ≤ Real.exp x := by
      calc (Real.exp x - C * t ^ 2) * (1 + t)
          ≤ Real.exp (x - t) * (1 + t) := mul_le_mul_of_nonneg_right hstep (by positivity)
        _ ≤ Real.exp (x - t) * Real.exp t :=
            mul_le_mul_of_nonneg_left hexp_t (Real.exp_pos _).le
        _ = Real.exp x := by rw [← Real.exp_add, sub_add_cancel]
    have hdiv_t : Real.exp x ≤ C * t * (1 + t) := by
      nlinarith [mul_pos hexp_pos ht_pos]
    have ht_bound : t ≤ Real.exp x / (4 * (C + 1)) := min_le_right _ _
    have hCt : 2 * (C + 1) * t ≤ Real.exp x / 2 := by
      have hmul := (le_div_iff₀ (by positivity : 0 < 4 * (C + 1))).1 ht_bound
      linarith
    nlinarith [sq_nonneg t]
  obtain ⟨ℓ, -, hbound⟩ := (hasSubdiffErrorBound_iff.1 heb).2 1
    (iInf_le_of_le 0 (by simp))
  have h0_bound := hbound 0 (by simp)
  have h1_mem : (1 : ℝ) ∈ proxSubdiffUnion expE 0 := by
    rw [mem_proxSubdiffUnion_iff]
    refine ⟨0, le_rfl, (mem_proxEpsSubdiff_coe_iff _).2 fun y ↦ ?_⟩
    simp only [Real.exp_zero, RCLike.inner_apply, conj_trivial, mul_one, zero_mul, sub_zero]
    linarith [Real.add_one_le_exp y]
  rw [hcrit, Metric.infEDist_empty, top_le_iff] at h0_bound
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iInf₂_le (1 : ℝ) h1_mem)) h0_bound

private lemma absQuadPenalty_neg_one_one_eq (x : ℝ) :
    absQuadPenalty (-1) 1 x = |x ^ 2 - 1| := by
  rw [absQuadPenalty_apply]
  congr 1
  ring

/-- For `x ∈ ℝ \ {-1, 1}`, the unbounded-modulus proximal subdifferential of
`z ↦ (absQuadPenalty (-1) 1 z : EReal)` (`|z ^ 2 - 1|`) at `x` is `{-2 * x}` when `|x| < 1` and
`{2 * x}` when `|x| > 1`. -/
theorem proxSubdiffUnion_absQuadPenalty_neg_one_one {x : ℝ} (hx : x ∉ ({-1, 1} : Set ℝ)) :
    proxSubdiffUnion (fun z : ℝ ↦ (absQuadPenalty (-1) 1 z : EReal)) x =
      {if |x| < 1 then -2 * x else 2 * x} := by
  have hx_ne : |x| ≠ 1 := by
    intro habs
    apply hx
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.1 habs with rfl | rfl <;> simp
  ext v
  rw [mem_proxSubdiffUnion_iff, mem_singleton_iff]
  rcases lt_or_gt_of_ne hx_ne with hlt | hgt
  · rw [ite_eq_left hlt]
    have hx_bounds := abs_lt.1 hlt
    have hfx : absQuadPenalty (-1) 1 x = 1 - x ^ 2 := by
      rw [absQuadPenalty_neg_one_one_eq, abs_of_neg (by nlinarith)]; ring
    constructor
    · rintro ⟨C, hC, hv⟩
      rw [mem_proxEpsSubdiff_coe_iff] at hv
      by_contra hne
      set r := 1 - |x|
      have hr : 0 < r := sub_pos.2 hlt
      set t := min (r / 2) (|v + 2 * x| / (2 * (C + 1)))
      have ht_pos : 0 < t := lt_min (half_pos hr)
        (div_pos (abs_pos.2 (by intro h0; exact hne (by linarith))) (by positivity))
      have ht_r : t < r := (min_le_left _ _).trans_lt (half_lt_self hr)
      have hp_sq : (x + t) ^ 2 < 1 := by
        have h1 : -1 < x + t := by linarith [neg_le_abs x]
        have h2 : x + t < 1 := by linarith [le_abs_self x]
        nlinarith
      have hm_sq : (x - t) ^ 2 < 1 := by
        have h1 : -1 < x - t := by linarith [le_abs_self (-x), abs_neg x]
        have h2 : x - t < 1 := by linarith [le_abs_self x]
        nlinarith
      have hp_val : absQuadPenalty (-1) 1 (x + t) = 1 - (x + t) ^ 2 := by
        rw [absQuadPenalty_neg_one_one_eq, abs_of_neg (by linarith)]; ring
      have hm_val : absQuadPenalty (-1) 1 (x - t) = 1 - (x - t) ^ 2 := by
        rw [absQuadPenalty_neg_one_one_eq, abs_of_neg (by linarith)]; ring
      have hp := hv (x + t)
      have hm := hv (x - t)
      simp only [hfx, hp_val, hm_val, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs,
        sub_zero, add_sub_cancel_left, sub_sub_cancel_left] at hp hm
      have habs_le : |v + 2 * x| ≤ (C + 1) * t := abs_le.2 ⟨by nlinarith, by nlinarith⟩
      have ht_le : (C + 1) * t ≤ |v + 2 * x| / 2 := by
        have hle : t ≤ |v + 2 * x| / (2 * (C + 1)) := min_le_right _ _
        have hmul := (le_div_iff₀ (by positivity : 0 < 2 * (C + 1))).1 hle
        linarith
      linarith [abs_pos.2 (show v + 2 * x ≠ 0 by intro h0; exact hne (by linarith))]
    · rintro rfl
      refine ⟨1, zero_le_one, (mem_proxEpsSubdiff_coe_iff _).2 fun y ↦ ?_⟩
      simp only [hfx, absQuadPenalty_neg_one_one_eq, RCLike.inner_apply, conj_trivial,
        Real.norm_eq_abs, sq_abs, one_mul, sub_zero]
      linarith [neg_le_abs (y ^ 2 - 1),
        show 1 - x ^ 2 + (y - x) * (-2 * x) - (y - x) ^ 2 = -(y ^ 2 - 1) by ring]
  · rw [ite_eq_right (not_lt.2 hgt.le)]
    have hfx : absQuadPenalty (-1) 1 x = x ^ 2 - 1 := by
      rw [absQuadPenalty_neg_one_one_eq, abs_of_pos (by nlinarith [sq_abs x])]
    constructor
    · rintro ⟨C, hC, hv⟩
      rw [mem_proxEpsSubdiff_coe_iff] at hv
      by_contra hne
      set r := |x| - 1
      have hr : 0 < r := sub_pos.2 hgt
      set t := min (r / 2) (|v - 2 * x| / (2 * (C + 1)))
      have ht_pos : 0 < t := lt_min (half_pos hr)
        (div_pos (abs_pos.2 (sub_ne_zero.2 hne)) (by positivity))
      have ht_r : t < r := (min_le_left _ _).trans_lt (half_lt_self hr)
      have hp_abs : 1 < |x + t| := by
        have htri := abs_add_le (x + t) (-t)
        rw [add_neg_cancel_right, abs_neg, abs_of_pos ht_pos] at htri
        linarith
      have hm_abs : 1 < |x - t| := by
        have htri := abs_add_le (x - t) t
        rw [sub_add_cancel, abs_of_pos ht_pos] at htri
        linarith
      have hp_val : absQuadPenalty (-1) 1 (x + t) = (x + t) ^ 2 - 1 := by
        rw [absQuadPenalty_neg_one_one_eq, abs_of_pos (by nlinarith [sq_abs (x + t)])]
      have hm_val : absQuadPenalty (-1) 1 (x - t) = (x - t) ^ 2 - 1 := by
        rw [absQuadPenalty_neg_one_one_eq, abs_of_pos (by nlinarith [sq_abs (x - t)])]
      have hp := hv (x + t)
      have hm := hv (x - t)
      simp only [hfx, hp_val, hm_val, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs,
        sub_zero, add_sub_cancel_left, sub_sub_cancel_left] at hp hm
      have habs_le : |v - 2 * x| ≤ (C + 1) * t := abs_le.2 ⟨by nlinarith, by nlinarith⟩
      have ht_le : (C + 1) * t ≤ |v - 2 * x| / 2 := by
        have hle : t ≤ |v - 2 * x| / (2 * (C + 1)) := min_le_right _ _
        have hmul := (le_div_iff₀ (by positivity : 0 < 2 * (C + 1))).1 hle
        linarith
      linarith [abs_pos.2 (sub_ne_zero.2 hne)]
    · rintro rfl
      refine ⟨0, le_rfl, (mem_proxEpsSubdiff_coe_iff _).2 fun y ↦ ?_⟩
      simp only [hfx, absQuadPenalty_neg_one_one_eq, RCLike.inner_apply, conj_trivial,
        Real.norm_eq_abs, sq_abs, zero_mul, sub_zero]
      nlinarith [le_abs_self (y ^ 2 - 1), sq_nonneg (y - x)]

/-- For `x ∈ ℝ \ {-1, 1}`, the distance from `0` to `proxSubdiffUnion` of `absQuadPenalty (-1) 1`
at `x` equals `2 * |x|`. -/
theorem infDist_zero_proxSubdiffUnion_absQuadPenalty {x : ℝ} (hx : x ∉ ({-1, 1} : Set ℝ)) :
    Metric.infDist 0
        (proxSubdiffUnion (fun z : ℝ ↦ (absQuadPenalty (-1) 1 z : EReal)) x) =
      2 * |x| := by
  rw [proxSubdiffUnion_absQuadPenalty_neg_one_one hx, Metric.infDist_singleton, Real.dist_eq,
    zero_sub, abs_neg]
  split_ifs <;> simp [abs_mul]

/-- At the global minimizers `x ∈ {-1, 1}` of `absQuadPenalty (-1) 1`, `0` belongs to
`proxSubdiffUnion _ x`, so the distance from `0` to `proxSubdiffUnion _ x` vanishes and differs
from `2 * |x|`. -/
theorem infDist_zero_proxSubdiffUnion_absQuadPenalty_of_mem {x : ℝ}
    (hx : x ∈ ({-1, 1} : Set ℝ)) :
    (0 : ℝ) ∈ proxSubdiffUnion (fun z : ℝ ↦ (absQuadPenalty (-1) 1 z : EReal)) x ∧
      Metric.infDist 0
          (proxSubdiffUnion (fun z : ℝ ↦ (absQuadPenalty (-1) 1 z : EReal)) x) = 0 ∧
      Metric.infDist 0
          (proxSubdiffUnion (fun z : ℝ ↦ (absQuadPenalty (-1) 1 z : EReal)) x) ≠ 2 * |x| := by
  have hx0 : absQuadPenalty (-1) 1 x = 0 := by
    rcases hx with rfl | rfl <;> simp [absQuadPenalty_apply]
  have hmem0 : (0 : ℝ) ∈ proxSubdiffUnion (fun z : ℝ ↦ (absQuadPenalty (-1) 1 z : EReal)) x := by
    rw [mem_proxSubdiffUnion_iff]
    refine ⟨0, le_rfl, (mem_proxEpsSubdiff_coe_iff _).2 fun y ↦ ?_⟩
    rw [hx0, inner_zero_left, zero_mul, sub_zero, sub_zero, zero_add, absQuadPenalty_apply]
    exact abs_nonneg _
  have hd0 : Metric.infDist 0
      (proxSubdiffUnion (fun z : ℝ ↦ (absQuadPenalty (-1) 1 z : EReal)) x) = 0 :=
    Metric.infDist_zero_of_mem hmem0
  refine ⟨hmem0, hd0, ?_⟩
  rw [hd0]
  rcases hx with rfl | rfl <;> norm_num

/-- Relative to its full proximal critical set `proxCritSet f̄ = {-1, 0, 1}`, the nonconvex penalty
`f̄(z) = |z ^ 2 - 1|` (`absQuadPenalty (-1) 1`) satisfies `HasSubdiffErrorBound` globally with
uniform modulus `ℓ = 1 / 2`. -/
theorem hasSubdiffErrorBound_absQuadPenalty_neg_one_one :
    HasSubdiffErrorBound (fun z : ℝ ↦ (absQuadPenalty (-1) 1 z : EReal)) := by
  let fBar : ℝ → EReal := fun z ↦ (absQuadPenalty (-1) 1 z : EReal)
  have h0_crit : (0 : ℝ) ∈ proxCritSet fBar := by
    have hmid := mem_epsCritSet_midpoint_absQuadPenalty (-1) 1 (ε := 0) le_rfl
    rw [show ((-1 : ℝ) + 1) / 2 = 0 by norm_num] at hmid
    exact mem_proxCritSet_iff.2 (mem_proxSubdiffUnion_iff.2
      ⟨1, zero_le_one, mem_epsCritSet_iff.1 hmid⟩)
  rw [hasSubdiffErrorBound_iff]
  refine ⟨⟨0, fun x ↦ EReal.coe_nonneg.2 (by rw [absQuadPenalty_apply]; exact abs_nonneg _)⟩,
    fun _ _ ↦ ⟨1 / 2, by norm_num, fun x _ ↦ ?_⟩⟩
  by_cases hx : x ∈ ({-1, 1} : Set ℝ)
  · have hx_crit : x ∈ proxCritSet fBar :=
      mem_proxCritSet_iff.2 (infDist_zero_proxSubdiffUnion_absQuadPenalty_of_mem hx).1
    rw [Metric.infEDist_zero_of_mem hx_crit]
    exact zero_le
  · have hne : (proxSubdiffUnion fBar x).Nonempty := by
      rw [proxSubdiffUnion_absQuadPenalty_neg_one_one hx]
      exact singleton_nonempty _
    rw [iInf_ofReal_norm_eq_ofReal_infDist_zero hne,
      infDist_zero_proxSubdiffUnion_absQuadPenalty hx,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
      show (1 / 2 : ℝ) * (2 * |x|) = |x| by ring]
    exact (Metric.infEDist_le_edist_of_mem h0_crit).trans_eq
      (by rw [edist_dist, Real.dist_eq, sub_zero])

/-- For every `0 < ε < 1`, there exists `κ > 0` such that on the `ε`-neighborhood of the global
minimizer set `solutionSet f̄ = {-1, 1}` of `f̄(z) = |z ^ 2 - 1|`,
`dist(x, solutionSet f̄) ≤ κ * dist(0, proxSubdiffUnion f̄ x)`. -/
theorem local_error_bound_absQuadPenalty_neg_one_one {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1) :
    ∃ κ > 0,
      ∀ x ∈ setNeighborhood
          (solutionSet (fun z : ℝ ↦ (absQuadPenalty (-1) 1 z : EReal))) ε,
        Metric.infDist x (solutionSet (fun z : ℝ ↦ (absQuadPenalty (-1) 1 z : EReal))) ≤
          κ * Metric.infDist 0
            (proxSubdiffUnion (fun z : ℝ ↦ (absQuadPenalty (-1) 1 z : EReal)) x) := by
  set S := solutionSet (fun z : ℝ ↦ (absQuadPenalty (-1) 1 z : EReal))
  have hS_ne : S.Nonempty := ⟨-1, by simp [S, solutionSet_absQuadPenalty]⟩
  refine ⟨ε / (2 * (1 - ε)), by positivity, fun x hx ↦ ?_⟩
  have h1e : 0 < 1 - ε := sub_pos.2 hε_lt
  by_cases hxS : x ∈ ({-1, 1} : Set ℝ)
  · have hxS' : x ∈ S := by simpa [S, solutionSet_absQuadPenalty] using hxS
    rw [Metric.infDist_zero_of_mem hxS']
    exact mul_nonneg (by positivity) Metric.infDist_nonneg
  · rw [infDist_zero_proxSubdiffUnion_absQuadPenalty hxS]
    have hd_lt : Metric.infDist x S < ε := (mem_setNeighborhood_iff_infDist_lt hS_ne).1 hx
    have habs_gt : 1 - ε < |x| := by
      have hmin : min |x - (-1)| |x - 1| < ε := by
        rwa [infDist_solutionSet_absQuadPenalty (-1) 1 x] at hd_lt
      rcases min_lt_iff.1 hmin with h1 | h2
      · linarith [(abs_lt.1 h1).2, le_abs_self (-x), abs_neg x]
      · linarith [(abs_lt.1 h2).1, le_abs_self x]
    have hmul : ε * (2 * (1 - ε)) ≤ ε * (2 * |x|) :=
      mul_le_mul_of_nonneg_left (by linarith) hε_pos.le
    have hdiv : ε ≤ ε / (2 * (1 - ε)) * (2 * |x|) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact hmul
    exact hd_lt.le.trans hdiv

/-- Relative to the global minimizer set `solutionSet f̄ = {-1, 1}` of `f̄(z) = |z ^ 2 - 1|`, no
`κ > 0` satisfies `dist(x, solutionSet f̄) ≤ κ * dist(0, proxSubdiffUnion f̄ x)` across the sublevel
`f̄(x) ≤ 1`, because `x = 0` is a non-optimal proximal critical point with
`dist(0, solutionSet f̄) = 1` and `dist(0, proxSubdiffUnion f̄ 0) = 0`. -/
theorem not_global_error_bound_absQuadPenalty_neg_one_one :
    ¬ ∃ κ > 0, ∀ x : ℝ, absQuadPenalty (-1) 1 x ≤ 1 →
      Metric.infDist x (solutionSet (fun z : ℝ ↦ (absQuadPenalty (-1) 1 z : EReal))) ≤
        κ * Metric.infDist 0
          (proxSubdiffUnion (fun z : ℝ ↦ (absQuadPenalty (-1) 1 z : EReal)) x) := by
  rintro ⟨κ, -, hbound⟩
  have h0_val : absQuadPenalty (-1) 1 0 ≤ 1 := by simp [absQuadPenalty_apply]
  have h0_notMem : (0 : ℝ) ∉ ({-1, 1} : Set ℝ) := by norm_num
  have hstep := hbound 0 h0_val
  rw [infDist_solutionSet_absQuadPenalty, infDist_zero_proxSubdiffUnion_absQuadPenalty h0_notMem]
    at hstep
  norm_num at hstep

end SubdiffErrorBound

end Papers.arxiv_2303_14021

end
