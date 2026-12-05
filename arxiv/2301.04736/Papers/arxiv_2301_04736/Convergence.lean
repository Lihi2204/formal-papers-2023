module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiajie Zheng, "Twisted recurrence for
   dynamical systems with exponential decay of correlations", arXiv:2301.04736,
   https://arxiv.org/abs/2301.04736. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2301_04736.Defs

import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Convergence Case for Twisted Recurrence with Decay of Correlations

Formalization of Section 3 (the convergence case) of Jiajie Zheng's paper
*"Twisted recurrence for dynamical systems with exponential decay of correlations"*
(`arXiv:2301.04736`), on the unit interval `I := Set.Icc (0 : ℝ) 1` under standard Lean axioms.

## Main declarations

- **Open target region**: `targetOpenRegion`, `targetOpenRegion_def`, `mem_targetOpenRegion_iff`,
  `targetOpenRegion_nonempty`, `compl_targetOpenRegion_nonempty`, `isOpen_targetOpenRegion`,
  `frontier_targetOpenRegion_nonempty`, `infDist_frontier_targetOpenRegion_eq_infDist_compl`.
- **Lipschitz indicator approximation**: `approxTargetIndicator`, `approxTargetIndicator_def`,
  `approxTargetIndicator_apply`, `approxTargetIndicator_nonneg`, `approxTargetIndicator_le_one`,
  `approxTargetIndicator_mem_Icc`, `monotone_approxTargetIndicator`,
  `approxTargetIndicator_eq_min_infDist_compl`, `lipschitzWith_approxTargetIndicator`,
  `tendsto_approxTargetIndicator`.
- **Slice BV bound**: `bvNorm_approxTargetIndicator_slice_le_three`.
- **Measure estimate and convergence theorem**: `abs_measureReal_ball_iterate_sub_le`,
  `abs_measureReal_twistedRecurrenceEvent_sub_le`,
  `measure_twistedRecurrenceSet_eq_zero_of_continuous_monotone`,
  `measure_twistedRecurrenceSet_eq_zero_of_lipschitz_monotone`.

## Source correspondence

- `main.tex`:
  - Section 3 (openness of `Y_n`, Lemma 6): `targetOpenRegion`, `isOpen_targetOpenRegion`,
    `frontier_targetOpenRegion_nonempty`, `infDist_frontier_targetOpenRegion_eq_infDist_compl`.
  - Section 3 (approximations `F_{n,k}` and `lemma5`, Lemma 7): `approxTargetIndicator`,
    `lipschitzWith_approxTargetIndicator`, `tendsto_approxTargetIndicator`,
    `bvNorm_approxTargetIndicator_slice_le_three`, `abs_measureReal_ball_iterate_sub_le`,
    `abs_measureReal_twistedRecurrenceEvent_sub_le`.
  - Section 2 (`lemm1`, convergence part) & Section 3 (proof of `thm1` for monotone Lipschitz
    twists): `measure_twistedRecurrenceSet_eq_zero_of_continuous_monotone`,
    `measure_twistedRecurrenceSet_eq_zero_of_lipschitz_monotone`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2301_04736

/-! ### Open Target Region and Distance to Frontier -/

section TargetOpenRegion

/-- The target open region `{(x, y) ∈ I × I : y ∈ B(f x, targetRadius μ m (f x))}`. -/
def targetOpenRegion (μ : Measure I) (m : ℝ) (f : I → I) : Set (I × I) :=
  {p : I × I | p.2 ∈ Metric.ball (f p.1) (targetRadius μ m (f p.1))}

/-- Definitional unfolding of `targetOpenRegion`. -/
theorem targetOpenRegion_def (μ : Measure I) (m : ℝ) (f : I → I) :
    targetOpenRegion μ m f =
      {p : I × I | p.2 ∈ Metric.ball (f p.1) (targetRadius μ m (f p.1))} := rfl

/-- Membership characterization for `targetOpenRegion`. -/
@[simp, grind =]
theorem mem_targetOpenRegion_iff {μ : Measure I} {m : ℝ} {f : I → I} {p : I × I} :
    p ∈ targetOpenRegion μ m f ↔ p.2 ∈ Metric.ball (f p.1) (targetRadius μ m (f p.1)) :=
  Iff.rfl

/-- For `m ∈ (0, 1)`, `targetOpenRegion μ m f` is nonempty whenever `μ` has the ball radius
property. -/
theorem targetOpenRegion_nonempty {μ : Measure I} [IsProbabilityMeasure μ]
    (hμ : HasBallRadiusProperty μ) {m : ℝ} (hm : m ∈ Set.Ioo 0 1) (f : I → I) :
    (targetOpenRegion μ m f).Nonempty := by
  refine ⟨(0, f 0), ?_⟩
  rw [mem_targetOpenRegion_iff, Metric.mem_ball, dist_self]
  exact (targetRadius_mem_Ioo hμ hm (f 0)).1

/-- For `m ∈ (0, 1)`, the complement of `targetOpenRegion μ m f` is nonempty whenever `μ` has the
ball radius property. -/
theorem compl_targetOpenRegion_nonempty {μ : Measure I} [IsProbabilityMeasure μ]
    (hμ : HasBallRadiusProperty μ) {m : ℝ} (hm : m ∈ Set.Ioo 0 1) (f : I → I) :
    (targetOpenRegion μ m f)ᶜ.Nonempty := by
  rcases not_mem_ball_targetRadius_zero_or_one hμ hm (f 0) with h0 | h1
  · exact ⟨(0, 0), by simpa [mem_targetOpenRegion_iff] using h0⟩
  · exact ⟨(0, 1), by simpa [mem_targetOpenRegion_iff] using h1⟩

/-- When `μ` is a probability measure with the ball radius property, `m ∈ (0, 1)`, and `f` is
continuous, `targetOpenRegion μ m f` is an open subset of `I × I`. -/
theorem isOpen_targetOpenRegion {μ : Measure I} [IsProbabilityMeasure μ]
    (hμ : HasBallRadiusProperty μ) {m : ℝ} (hm : m ∈ Set.Ioo 0 1) {f : I → I}
    (hf : Continuous f) :
    IsOpen (targetOpenRegion μ m f) := by
  have h1 : Continuous (fun p : I × I ↦ dist p.2 (f p.1)) :=
    continuous_dist.comp (continuous_snd.prodMk (hf.comp continuous_fst))
  have h2 : Continuous (fun p : I × I ↦ targetRadius μ m (f p.1)) :=
    (lipschitzWith_targetRadius hμ hm).continuous.comp (hf.comp continuous_fst)
  change IsOpen {p : I × I | dist p.2 (f p.1) < targetRadius μ m (f p.1)}
  exact isOpen_lt h1 h2

private noncomputable def unitSegment (p q : I × I) (t : ℝ) : I × I :=
  let s : ℝ := max 0 (min 1 t)
  (⟨(1 - s) * p.1 + s * q.1,
      add_nonneg (mul_nonneg (sub_nonneg.mpr (max_le zero_le_one (min_le_left 1 t))) p.1.2.1)
        (mul_nonneg (le_max_left 0 _) q.1.2.1),
      by
        have hs0 : 0 ≤ s := le_max_left 0 _
        have hs1 : s ≤ 1 := max_le zero_le_one (min_le_left 1 t)
        calc
          (1 - s) * (p.1 : ℝ) + s * (q.1 : ℝ)
              ≤ (1 - s) * 1 + s * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left p.1.2.2 (sub_nonneg.mpr hs1))
              (mul_le_mul_of_nonneg_left q.1.2.2 hs0)
          _ = 1 := by ring⟩,
   ⟨(1 - s) * p.2 + s * q.2,
      add_nonneg (mul_nonneg (sub_nonneg.mpr (max_le zero_le_one (min_le_left 1 t))) p.2.2.1)
        (mul_nonneg (le_max_left 0 _) q.2.2.1),
      by
        have hs0 : 0 ≤ s := le_max_left 0 _
        have hs1 : s ≤ 1 := max_le zero_le_one (min_le_left 1 t)
        calc
          (1 - s) * (p.2 : ℝ) + s * (q.2 : ℝ)
              ≤ (1 - s) * 1 + s * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left p.2.2.2 (sub_nonneg.mpr hs1))
              (mul_le_mul_of_nonneg_left q.2.2.2 hs0)
          _ = 1 := by ring⟩)

private lemma continuous_unitSegment (p q : I × I) : Continuous (unitSegment p q) := by
  have hs : Continuous (fun t : ℝ ↦ max (0 : ℝ) (min 1 t)) :=
    continuous_const.max (continuous_const.min continuous_id)
  refine Continuous.prodMk ?_ ?_
  · exact Continuous.subtype_mk
      (((continuous_const.sub hs).mul continuous_const).add (hs.mul continuous_const)) _
  · exact Continuous.subtype_mk
      (((continuous_const.sub hs).mul continuous_const).add (hs.mul continuous_const)) _

private lemma unitSegment_zero (p q : I × I) : unitSegment p q 0 = p := by
  ext <;> simp [unitSegment]

private lemma unitSegment_one (p q : I × I) : unitSegment p q 1 = q := by
  ext <;> simp [unitSegment]

private lemma dist_unitSegment_le {p q : I × I} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist p (unitSegment p q t) ≤ dist p q := by
  have hs : max (0 : ℝ) (min 1 t) = t := by
    rw [min_eq_right ht.2, max_eq_right ht.1]
  have h1 : dist p.1 (unitSegment p q t).1 = t * dist p.1 q.1 := by
    rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
    change |(p.1 : ℝ) - ((1 - max (0 : ℝ) (min 1 t)) * p.1 + max 0 (min 1 t) * q.1)| =
      t * |(p.1 : ℝ) - q.1|
    rw [hs, show (p.1 : ℝ) - ((1 - t) * p.1 + t * q.1) = t * ((p.1 : ℝ) - q.1) by ring,
      abs_mul, abs_of_nonneg ht.1]
  have h2 : dist p.2 (unitSegment p q t).2 = t * dist p.2 q.2 := by
    rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
    change |(p.2 : ℝ) - ((1 - max (0 : ℝ) (min 1 t)) * p.2 + max 0 (min 1 t) * q.2)| =
      t * |(p.2 : ℝ) - q.2|
    rw [hs, show (p.2 : ℝ) - ((1 - t) * p.2 + t * q.2) = t * ((p.2 : ℝ) - q.2) by ring,
      abs_mul, abs_of_nonneg ht.1]
  rw [Prod.dist_eq, Prod.dist_eq, h1, h2, ← mul_max_of_nonneg _ _ ht.1, ← Prod.dist_eq]
  exact mul_le_of_le_one_left dist_nonneg ht.2

private lemma exists_mem_frontier_dist_le_of_mem_of_notMem {Y : Set (I × I)} (hY : IsOpen Y)
    {p q : I × I} (hp : p ∈ Y) (hq : q ∉ Y) :
    ∃ z ∈ frontier Y, dist p z ≤ dist p q := by
  let S : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ (unitSegment p q) ⁻¹' Yᶜ
  have h1 : (1 : ℝ) ∈ S := ⟨⟨zero_le_one, le_rfl⟩, by simpa [unitSegment_one] using hq⟩
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter (hY.isClosed_compl.preimage (continuous_unitSegment p q))
  have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
  let t₀ : ℝ := sInf S
  have ht₀_mem : t₀ ∈ S := hS_closed.csInf_mem ⟨1, h1⟩ hS_bdd
  have ht₀_pos : 0 < t₀ := by
    refine lt_of_le_of_ne ht₀_mem.1.1 ?_
    intro hzero
    have h0_mem : unitSegment p q t₀ ∈ Y := by
      rw [← hzero, unitSegment_zero]
      exact hp
    exact ht₀_mem.2 h0_mem
  refine ⟨unitSegment p q t₀, ⟨?_, ?_⟩, dist_unitSegment_le ht₀_mem.1⟩
  · let u : ℕ → ℝ := fun k ↦ (1 - 1 / ((k : ℝ) + 2)) * t₀
    have hu_mem : ∀ k : ℕ, unitSegment p q (u k) ∈ Y := by
      intro k
      have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hk_le : 1 / ((k : ℝ) + 2) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
      have hc0 : 0 < 1 - 1 / ((k : ℝ) + 2) := by linarith
      have hc1 : 1 - 1 / ((k : ℝ) + 2) < 1 := by
        have : 0 < 1 / ((k : ℝ) + 2) := by positivity
        linarith
      have hu_Icc : u k ∈ Set.Icc (0 : ℝ) 1 := by
        constructor
        · exact mul_nonneg hc0.le ht₀_pos.le
        · exact (mul_le_of_le_one_left ht₀_pos.le hc1.le).trans ht₀_mem.1.2
      have hu_lt : u k < t₀ := by
        simpa [u] using mul_lt_mul_of_pos_right hc1 ht₀_pos
      have hu_not : u k ∉ S := fun hkS ↦ hu_lt.not_ge (csInf_le hS_bdd hkS)
      by_contra hnot
      exact hu_not ⟨hu_Icc, hnot⟩
    have hu_lim : Tendsto u atTop (𝓝 t₀) := by
      have hdiv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hcoef : Tendsto (fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 2)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub hdiv
      simpa [u] using hcoef.mul_const t₀
    exact mem_closure_of_tendsto ((continuous_unitSegment p q).continuousAt.tendsto.comp hu_lim)
      (Eventually.of_forall hu_mem)
  · rw [hY.interior_eq]
    exact ht₀_mem.2

/-- The frontier of `targetOpenRegion μ m f` is nonempty whenever `μ` has the ball radius
property, `m ∈ (0, 1)`, and `f` is continuous. -/
theorem frontier_targetOpenRegion_nonempty {μ : Measure I} [IsProbabilityMeasure μ]
    (hμ : HasBallRadiusProperty μ) {m : ℝ} (hm : m ∈ Set.Ioo 0 1) {f : I → I}
    (hf : Continuous f) :
    (frontier (targetOpenRegion μ m f)).Nonempty := by
  obtain ⟨p, hp⟩ := targetOpenRegion_nonempty hμ hm f
  obtain ⟨q, hq⟩ := compl_targetOpenRegion_nonempty hμ hm f
  obtain ⟨z, hz, -⟩ :=
    exists_mem_frontier_dist_le_of_mem_of_notMem (isOpen_targetOpenRegion hμ hm hf) hp hq
  exact ⟨z, hz⟩

/-- For every `p ∈ targetOpenRegion μ m f`, the infimum distance from `p` to the frontier of
`targetOpenRegion μ m f` equals the infimum distance from `p` to its complement. -/
theorem infDist_frontier_targetOpenRegion_eq_infDist_compl {μ : Measure I}
    [IsProbabilityMeasure μ] (hμ : HasBallRadiusProperty μ) {m : ℝ} (hm : m ∈ Set.Ioo 0 1)
    {f : I → I} (hf : Continuous f) {p : I × I} (hp : p ∈ targetOpenRegion μ m f) :
    Metric.infDist p (frontier (targetOpenRegion μ m f)) =
      Metric.infDist p (targetOpenRegion μ m f)ᶜ := by
  have hY : IsOpen (targetOpenRegion μ m f) := isOpen_targetOpenRegion hμ hm hf
  have hfr_ne : (frontier (targetOpenRegion μ m f)).Nonempty :=
    frontier_targetOpenRegion_nonempty hμ hm hf
  have hcompl_ne : (targetOpenRegion μ m f)ᶜ.Nonempty :=
    compl_targetOpenRegion_nonempty hμ hm f
  have hfr_sub : frontier (targetOpenRegion μ m f) ⊆ (targetOpenRegion μ m f)ᶜ := by
    intro z hz
    have hnot : z ∉ interior (targetOpenRegion μ m f) := hz.2
    rwa [hY.interior_eq] at hnot
  apply le_antisymm
  · rw [Metric.le_infDist hcompl_ne]
    intro q hq
    obtain ⟨z, hz, hdist⟩ := exists_mem_frontier_dist_le_of_mem_of_notMem hY hp hq
    exact (Metric.infDist_le_dist_of_mem hz).trans hdist
  · exact Metric.infDist_le_infDist_of_subset hfr_sub hfr_ne

end TargetOpenRegion

/-! ### Lipschitz Approximations to the Target Region Indicator -/

section ApproxIndicator

/-- The `k`-th Lipschitz approximation to the indicator of `targetOpenRegion μ m f`:
`p ↦ min 1 (k * infDist p (frontier (targetOpenRegion μ m f)))` inside `targetOpenRegion μ m f`
and `0` outside. -/
noncomputable def approxTargetIndicator (μ : Measure I) (m : ℝ) (f : I → I) (k : ℕ)
    (p : I × I) : ℝ := by
  classical
  exact if p ∈ targetOpenRegion μ m f then
    min 1 ((k : ℝ) * Metric.infDist p (frontier (targetOpenRegion μ m f)))
  else 0

/-- Definitional unfolding of `approxTargetIndicator`. -/
theorem approxTargetIndicator_def (μ : Measure I) (m : ℝ) (f : I → I) (k : ℕ) :
    approxTargetIndicator μ m f k = fun p ↦ by
      classical
      exact if p ∈ targetOpenRegion μ m f then
        min 1 ((k : ℝ) * Metric.infDist p (frontier (targetOpenRegion μ m f)))
      else 0 := rfl

/-- Pointwise evaluation formula for `approxTargetIndicator`. -/
theorem approxTargetIndicator_apply (μ : Measure I) (m : ℝ) (f : I → I) (k : ℕ)
    (p : I × I) :
    approxTargetIndicator μ m f k p = by
      classical
      exact if p ∈ targetOpenRegion μ m f then
        min 1 ((k : ℝ) * Metric.infDist p (frontier (targetOpenRegion μ m f)))
      else 0 := rfl

/-- Evaluation of `approxTargetIndicator` at a point in `targetOpenRegion μ m f`. -/
@[simp, grind =]
theorem approxTargetIndicator_of_mem {μ : Measure I} {m : ℝ} {f : I → I} {k : ℕ} {p : I × I}
    (hp : p ∈ targetOpenRegion μ m f) :
    approxTargetIndicator μ m f k p =
      min 1 ((k : ℝ) * Metric.infDist p (frontier (targetOpenRegion μ m f))) := by
  classical
  simp [approxTargetIndicator_apply, hp]

/-- Evaluation of `approxTargetIndicator` outside `targetOpenRegion μ m f`. -/
@[simp, grind =]
theorem approxTargetIndicator_of_notMem {μ : Measure I} {m : ℝ} {f : I → I} {k : ℕ}
    {p : I × I} (hp : p ∉ targetOpenRegion μ m f) :
    approxTargetIndicator μ m f k p = 0 := by
  classical
  simp [approxTargetIndicator_apply, hp]

/-- `approxTargetIndicator` takes nonnegative values everywhere. -/
theorem approxTargetIndicator_nonneg (μ : Measure I) (m : ℝ) (f : I → I) (k : ℕ)
    (p : I × I) :
    0 ≤ approxTargetIndicator μ m f k p := by
  by_cases hp : p ∈ targetOpenRegion μ m f
  · rw [approxTargetIndicator_of_mem hp]
    exact le_min zero_le_one (mul_nonneg (Nat.cast_nonneg k) Metric.infDist_nonneg)
  · rw [approxTargetIndicator_of_notMem hp]

/-- `approxTargetIndicator` is bounded above by `1` everywhere. -/
theorem approxTargetIndicator_le_one (μ : Measure I) (m : ℝ) (f : I → I) (k : ℕ)
    (p : I × I) :
    approxTargetIndicator μ m f k p ≤ 1 := by
  by_cases hp : p ∈ targetOpenRegion μ m f
  · rw [approxTargetIndicator_of_mem hp]
    exact min_le_left 1 _
  · rw [approxTargetIndicator_of_notMem hp]
    exact zero_le_one

/-- `approxTargetIndicator` takes values in `[0, 1]`. -/
theorem approxTargetIndicator_mem_Icc (μ : Measure I) (m : ℝ) (f : I → I) (k : ℕ)
    (p : I × I) :
    approxTargetIndicator μ m f k p ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨approxTargetIndicator_nonneg μ m f k p, approxTargetIndicator_le_one μ m f k p⟩

/-- `approxTargetIndicator` is monotone nondecreasing in the approximation index `k`. -/
theorem monotone_approxTargetIndicator (μ : Measure I) (m : ℝ) (f : I → I) (p : I × I) :
    Monotone (fun k ↦ approxTargetIndicator μ m f k p) := by
  intro k₁ k₂ hk
  dsimp only
  by_cases hp : p ∈ targetOpenRegion μ m f
  · rw [approxTargetIndicator_of_mem hp, approxTargetIndicator_of_mem hp]
    have hcast : (k₁ : ℝ) ≤ k₂ := Nat.cast_le.mpr hk
    exact min_le_min_left 1 (mul_le_mul_of_nonneg_right hcast Metric.infDist_nonneg)
  · rw [approxTargetIndicator_of_notMem hp, approxTargetIndicator_of_notMem hp]

/-- Inside `[0, 1]^2`, `approxTargetIndicator μ m f k p` equals
`min 1 (k * infDist p (targetOpenRegion μ m f)ᶜ)`. -/
theorem approxTargetIndicator_eq_min_infDist_compl {μ : Measure I} [IsProbabilityMeasure μ]
    (hμ : HasBallRadiusProperty μ) {m : ℝ} (hm : m ∈ Set.Ioo 0 1) {f : I → I}
    (hf : Continuous f) (k : ℕ) (p : I × I) :
    approxTargetIndicator μ m f k p =
      min 1 ((k : ℝ) * Metric.infDist p (targetOpenRegion μ m f)ᶜ) := by
  by_cases hp : p ∈ targetOpenRegion μ m f
  · rw [approxTargetIndicator_of_mem hp,
      infDist_frontier_targetOpenRegion_eq_infDist_compl hμ hm hf hp]
  · have hzero : Metric.infDist p (targetOpenRegion μ m f)ᶜ = 0 :=
      Metric.infDist_zero_of_mem hp
    rw [approxTargetIndicator_of_notMem hp, hzero, mul_zero, min_eq_right zero_le_one]

/-- For every `k : ℕ`, `approxTargetIndicator μ m f k` is `k`-Lipschitz with respect to the
product `max` metric on `I × I`. -/
theorem lipschitzWith_approxTargetIndicator {μ : Measure I} [IsProbabilityMeasure μ]
    (hμ : HasBallRadiusProperty μ) {m : ℝ} (hm : m ∈ Set.Ioo 0 1) {f : I → I}
    (hf : Continuous f) (k : ℕ) :
    LipschitzWith k (approxTargetIndicator μ m f k) := by
  have heq : approxTargetIndicator μ m f k =
      fun p ↦ min 1 ((k : ℝ) * Metric.infDist p (targetOpenRegion μ m f)ᶜ) :=
    funext (approxTargetIndicator_eq_min_infDist_compl hμ hm hf k)
  rw [heq, lipschitzWith_iff_dist_le_mul]
  intro p q
  rw [Real.dist_eq, NNReal.coe_natCast]
  set a : ℝ := (k : ℝ) * Metric.infDist p (targetOpenRegion μ m f)ᶜ
  set b : ℝ := (k : ℝ) * Metric.infDist q (targetOpenRegion μ m f)ᶜ
  have hmin : |min 1 a - min 1 b| ≤ |a - b| := by
    rcases le_total 1 a with ha | ha <;> rcases le_total 1 b with hb | hb
    · simp [min_eq_left ha, min_eq_left hb]
    · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (sub_nonneg.mpr hb)]
      linarith [le_abs_self (a - b)]
    · rw [min_eq_right ha, min_eq_left hb, abs_of_nonpos (sub_nonpos.mpr ha)]
      linarith [neg_le_abs (a - b)]
    · simp [min_eq_right ha, min_eq_right hb]
  have hinf : |Metric.infDist p (targetOpenRegion μ m f)ᶜ -
      Metric.infDist q (targetOpenRegion μ m f)ᶜ| ≤ dist p q := by
    have h1 :=
      Metric.infDist_le_infDist_add_dist (s := (targetOpenRegion μ m f)ᶜ) (x := p) (y := q)
    have h2 :=
      Metric.infDist_le_infDist_add_dist (s := (targetOpenRegion μ m f)ᶜ) (x := q) (y := p)
    rw [dist_comm q p] at h2
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  calc
    |min 1 a - min 1 b| ≤ |a - b| := hmin
    _ = |(k : ℝ) * (Metric.infDist p (targetOpenRegion μ m f)ᶜ -
          Metric.infDist q (targetOpenRegion μ m f)ᶜ)| := by dsimp [a, b]; ring_nf
    _ = (k : ℝ) * |Metric.infDist p (targetOpenRegion μ m f)ᶜ -
          Metric.infDist q (targetOpenRegion μ m f)ᶜ| := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
    _ ≤ (k : ℝ) * dist p q := mul_le_mul_of_nonneg_left hinf (Nat.cast_nonneg k)

/-- As `k → ∞`, `approxTargetIndicator μ m f k p` converges pointwise to the indicator of
`targetOpenRegion μ m f`, while remaining in `[0, 1]` for all `k`. -/
theorem tendsto_approxTargetIndicator {μ : Measure I} [IsProbabilityMeasure μ]
    (hμ : HasBallRadiusProperty μ) {m : ℝ} (hm : m ∈ Set.Ioo 0 1) {f : I → I}
    (hf : Continuous f) (p : I × I) :
    Tendsto (fun k ↦ approxTargetIndicator μ m f k p) atTop
      (𝓝 ((targetOpenRegion μ m f).indicator (1 : I × I → ℝ) p)) := by
  by_cases hp : p ∈ targetOpenRegion μ m f
  · have hclosed : IsClosed (targetOpenRegion μ m f)ᶜ :=
      (isOpen_targetOpenRegion hμ hm hf).isClosed_compl
    have hne : (targetOpenRegion μ m f)ᶜ.Nonempty := compl_targetOpenRegion_nonempty hμ hm f
    have hpos : 0 < Metric.infDist p (targetOpenRegion μ m f)ᶜ :=
      (hclosed.notMem_iff_infDist_pos hne).mp (by simpa using hp)
    have htend_top :
        Tendsto (fun k : ℕ ↦ (k : ℝ) * Metric.infDist p (targetOpenRegion μ m f)ᶜ)
          atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const hpos
    have hev : ∀ᶠ k : ℕ in atTop, approxTargetIndicator μ m f k p = 1 := by
      filter_upwards [htend_top.eventually_ge_atTop 1] with k hk
      rw [approxTargetIndicator_eq_min_infDist_compl hμ hm hf k p, min_eq_left hk]
    have hlim : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop
        (𝓝 ((targetOpenRegion μ m f).indicator (1 : I × I → ℝ) p)) := by
      simp [hp]
    exact hlim.congr' (hev.mono fun _ h ↦ h.symm)
  · have hconst : ∀ k : ℕ, approxTargetIndicator μ m f k p = 0 := fun k ↦
      approxTargetIndicator_of_notMem hp
    rw [Set.indicator_of_notMem hp]
    simp_rw [hconst]
    exact tendsto_const_nhds

end ApproxIndicator

/-! ### Bounded Variation of Horizontal Slices of `approxTargetIndicator` -/

section SliceBV

private lemma monotone_add_targetRadius {μ : Measure I} [IsProbabilityMeasure μ]
    (hμ : HasBallRadiusProperty μ) {m : ℝ} (hm : m ∈ Set.Ioo 0 1) :
    Monotone (fun z : I ↦ (z : ℝ) + targetRadius μ m z) := by
  intro z₁ z₂ hz
  have hlip := (lipschitzWith_targetRadius hμ hm).dist_le_mul z₁ z₂
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Subtype.dist_eq, Real.dist_eq] at hlip
  have hdiff : |(z₁ : ℝ) - z₂| = (z₂ : ℝ) - z₁ := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hz))]
  rw [hdiff, abs_le] at hlip
  linarith [hlip.2]

private lemma monotone_sub_targetRadius {μ : Measure I} [IsProbabilityMeasure μ]
    (hμ : HasBallRadiusProperty μ) {m : ℝ} (hm : m ∈ Set.Ioo 0 1) :
    Monotone (fun z : I ↦ (z : ℝ) - targetRadius μ m z) := by
  intro z₁ z₂ hz
  have hlip := (lipschitzWith_targetRadius hμ hm).dist_le_mul z₁ z₂
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Subtype.dist_eq, Real.dist_eq] at hlip
  have hdiff : |(z₁ : ℝ) - z₂| = (z₂ : ℝ) - z₁ := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hz))]
  rw [hdiff, abs_le] at hlip
  linarith [hlip.1]

private lemma infDist_union_eq_min {α : Type*} [PseudoMetricSpace α] {s t : Set α}
    (hs : s.Nonempty) (ht : t.Nonempty) (x : α) :
    Metric.infDist x (s ∪ t) = min (Metric.infDist x s) (Metric.infDist x t) := by
  rw [Metric.infDist, Metric.infDist, Metric.infDist, Metric.infEDist_union]
  rcases le_total (Metric.infEDist x s) (Metric.infEDist x t) with h | h
  · rw [inf_eq_left.mpr h, min_eq_left (ENNReal.toReal_mono (Metric.infEDist_ne_top ht) h)]
  · rw [inf_eq_right.mpr h, min_eq_right (ENNReal.toReal_mono (Metric.infEDist_ne_top hs) h)]

private lemma monotone_infDist_slice_of_downward {S : Set (I × I)}
    (hdown : ∀ ⦃x x' y : I⦄, x ≤ x' → (x', y) ∈ S → (x, y) ∈ S) (y₀ : I) :
    Monotone (fun x : I ↦ Metric.infDist (x, y₀) S) := by
  intro x₁ x₂ hx
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · rw [Metric.le_infDist hS]
    rintro ⟨x', y'⟩ hmem
    let δ : ℝ := (x₂ : ℝ) - x₁
    let x''_val : ℝ := max 0 ((x' : ℝ) - δ)
    have hx''_nonneg : 0 ≤ x''_val := le_max_left 0 _
    have hx''_le_x' : x''_val ≤ x' :=
      max_le x'.2.1 (by dsimp [δ]; linarith [Subtype.coe_le_coe.mpr hx])
    have hx''_le_one : x''_val ≤ 1 := hx''_le_x'.trans x'.2.2
    let x'' : I := ⟨x''_val, hx''_nonneg, hx''_le_one⟩
    have hx''_mem : (x'', y') ∈ S := hdown hx''_le_x' hmem
    have hdist_x : dist x₁ x'' ≤ dist x₂ x' := by
      rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
      change |(x₁ : ℝ) - x''_val| ≤ |(x₂ : ℝ) - x'|
      dsimp only [x''_val, δ]
      rcases le_or_gt 0 ((x' : ℝ) - ((x₂ : ℝ) - x₁)) with h | h
      · rw [max_eq_right h, show (x₁ : ℝ) - ((x' : ℝ) - ((x₂ : ℝ) - x₁)) = (x₂ : ℝ) - x' by ring]
      · rw [max_eq_left h.le, sub_zero, abs_of_nonneg x₁.2.1]
        exact (by linarith : (x₁ : ℝ) ≤ (x₂ : ℝ) - x').trans (le_abs_self _)
    have hdist_prod : dist (x₁, y₀) (x'', y') ≤ dist (x₂, y₀) (x', y') := by
      rw [Prod.dist_eq, Prod.dist_eq]
      exact max_le_max hdist_x le_rfl
    exact (Metric.infDist_le_dist_of_mem hx''_mem).trans hdist_prod

private lemma antitone_infDist_slice_of_upward {S : Set (I × I)}
    (hup : ∀ ⦃x x' y : I⦄, x ≤ x' → (x, y) ∈ S → (x', y) ∈ S) (y₀ : I) :
    Antitone (fun x : I ↦ Metric.infDist (x, y₀) S) := by
  intro x₁ x₂ hx
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · rw [Metric.le_infDist hS]
    rintro ⟨x', y'⟩ hmem
    let δ : ℝ := (x₂ : ℝ) - x₁
    let x''_val : ℝ := min 1 ((x' : ℝ) + δ)
    have hx'_le_x'' : (x' : ℝ) ≤ x''_val :=
      le_min x'.2.2 (by dsimp [δ]; linarith [Subtype.coe_le_coe.mpr hx])
    have hx''_nonneg : 0 ≤ x''_val := x'.2.1.trans hx'_le_x''
    have hx''_le_one : x''_val ≤ 1 := min_le_left 1 _
    let x'' : I := ⟨x''_val, hx''_nonneg, hx''_le_one⟩
    have hx''_mem : (x'', y') ∈ S := hup hx'_le_x'' hmem
    have hdist_x : dist x₂ x'' ≤ dist x₁ x' := by
      rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
      change |(x₂ : ℝ) - x''_val| ≤ |(x₁ : ℝ) - x'|
      dsimp only [x''_val, δ]
      rcases le_or_gt ((x' : ℝ) + ((x₂ : ℝ) - x₁)) 1 with h | h
      · rw [min_eq_right h, show (x₂ : ℝ) - ((x' : ℝ) + ((x₂ : ℝ) - x₁)) = (x₁ : ℝ) - x' by ring]
      · rw [min_eq_left h.le, abs_of_nonpos (by linarith [x₂.2.2]), neg_sub]
        exact (by linarith : (1 : ℝ) - x₂ ≤ -((x₁ : ℝ) - x')).trans (neg_le_abs _)
    have hdist_prod : dist (x₂, y₀) (x'', y') ≤ dist (x₁, y₀) (x', y') := by
      rw [Prod.dist_eq, Prod.dist_eq]
      exact max_le_max hdist_x le_rfl
    exact (Metric.infDist_le_dist_of_mem hx''_mem).trans hdist_prod

private lemma unimodal_min_of_continuous_monotone_antitone {φ ψ : I → ℝ}
    (hφ_cont : Continuous φ) (hψ_cont : Continuous ψ) (hφ : Monotone φ) (hψ : Antitone ψ) :
    ∃ m : I,
      MonotoneOn (fun x ↦ min (φ x) (ψ x)) (Set.Iic m) ∧
        AntitoneOn (fun x ↦ min (φ x) (ψ x)) (Set.Ici m) := by
  let d : I → ℝ := fun x ↦ φ x - ψ x
  have hd_mono : Monotone d := fun _ _ hxy ↦ sub_le_sub (hφ hxy) (hψ hxy)
  rcases le_or_gt 0 (d 0) with hd0 | hd0
  · refine ⟨0, fun x hx y hy _ ↦ ?_, fun x _ y _ hxy ↦ ?_⟩
    · have hx0 : x = 0 := le_antisymm hx x.2.1
      have hy0 : y = 0 := le_antisymm hy y.2.1
      rw [hx0, hy0]
    · have hx_le : ψ x ≤ φ x := sub_nonneg.mp (hd0.trans (hd_mono x.2.1))
      have hy_le : ψ y ≤ φ y := sub_nonneg.mp (hd0.trans (hd_mono y.2.1))
      dsimp only
      rw [min_eq_right hx_le, min_eq_right hy_le]
      exact hψ hxy
  · rcases le_or_gt (d 1) 0 with hd1 | hd1
    · refine ⟨1, fun x _ y _ hxy ↦ ?_, fun x hx y hy _ ↦ ?_⟩
      · have hx_le : φ x ≤ ψ x := sub_nonpos.mp ((hd_mono x.2.2).trans hd1)
        have hy_le : φ y ≤ ψ y := sub_nonpos.mp ((hd_mono y.2.2).trans hd1)
        dsimp only
        rw [min_eq_left hx_le, min_eq_left hy_le]
        exact hφ hxy
      · have hx1 : x = 1 := le_antisymm x.2.2 hx
        have hy1 : y = 1 := le_antisymm y.2.2 hy
        rw [hx1, hy1]
    · let dR : ℝ → ℝ := fun t ↦ d (Set.projIcc 0 1 zero_le_one t)
      have hdR_cont : Continuous dR := (hφ_cont.sub hψ_cont).comp continuous_projIcc
      have hdR0 : dR 0 = d 0 := by
        dsimp [dR]
        congr 1
        exact Subtype.ext (by simp)
      have hdR1 : dR 1 = d 1 := by
        dsimp [dR]
        congr 1
        exact Subtype.ext (by simp)
      have h0_mem : (0 : ℝ) ∈ Set.Icc (dR 0) (dR 1) := ⟨by linarith, by linarith⟩
      obtain ⟨t, htIcc, hdt⟩ :=
        intermediate_value_Icc zero_le_one hdR_cont.continuousOn h0_mem
      let m : I := ⟨t, htIcc⟩
      have hm_eq : Set.projIcc 0 1 zero_le_one t = m := by
        apply Subtype.ext
        change max 0 (min 1 t) = t
        rw [min_eq_right htIcc.2, max_eq_right htIcc.1]
      have hdm : d m = 0 := by simpa [dR, hm_eq] using hdt
      refine ⟨m, fun x hx y hy hxy ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
      · have hx_le : φ x ≤ ψ x := sub_nonpos.mp ((hd_mono hx).trans_eq hdm)
        have hy_le : φ y ≤ ψ y := sub_nonpos.mp ((hd_mono hy).trans_eq hdm)
        dsimp only
        rw [min_eq_left hx_le, min_eq_left hy_le]
        exact hφ hxy
      · have hx_le : ψ x ≤ φ x := sub_nonneg.mp (hdm.symm.trans_le (hd_mono hx))
        have hy_le : ψ y ≤ φ y := sub_nonneg.mp (hdm.symm.trans_le (hd_mono hy))
        dsimp only
        rw [min_eq_right hx_le, min_eq_right hy_le]
        exact hψ hxy

/-- When `f : I → I` is continuous and monotone or antitone, every horizontal slice
`x ↦ approxTargetIndicator μ m f k (x, y₀)` has bounded variation on `I` with `bvNorm` at most
`3`. -/
theorem bvNorm_approxTargetIndicator_slice_le_three {μ : Measure I} [IsProbabilityMeasure μ]
    (hμ : HasBallRadiusProperty μ) {m : ℝ} (hm : m ∈ Set.Ioo 0 1) {f : I → I}
    (hf_cont : Continuous f) (hf_mono : Monotone f ∨ Antitone f) (k : ℕ) (y₀ : I) :
    BoundedVariationOn (fun x ↦ approxTargetIndicator μ m f k (x, y₀)) Set.univ ∧
      bvNorm (fun x ↦ approxTargetIndicator μ m f k (x, y₀)) ≤ 3 := by
  let Y : Set (I × I) := targetOpenRegion μ m f
  let U : Set (I × I) := {p : I × I | (f p.1 : ℝ) + targetRadius μ m (f p.1) ≤ (p.2 : ℝ)}
  let L : Set (I × I) := {p : I × I | (p.2 : ℝ) ≤ (f p.1 : ℝ) - targetRadius μ m (f p.1)}
  have hY_compl : Yᶜ = U ∪ L := by
    ext ⟨x, y⟩
    simp only [Y, U, L, Set.mem_compl_iff, mem_targetOpenRegion_iff, Metric.mem_ball,
      Subtype.dist_eq, Real.dist_eq, not_lt, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · intro h
      rcases le_abs.mp h with h1 | h1
      · left; linarith
      · right; linarith
    · intro h
      rcases h with h1 | h1
      · exact le_trans (by linarith) (le_abs_self ((y : ℝ) - f x))
      · exact le_trans (by linarith) (neg_le_abs ((y : ℝ) - f x))
  let d_fun : I → ℝ := fun x ↦ Metric.infDist (x, y₀) Yᶜ
  have hd_unimodal : ∃ c : I,
      (MonotoneOn d_fun (Set.Iic c) ∧ AntitoneOn d_fun (Set.Ici c)) ∨
        (AntitoneOn d_fun (Set.Iic c) ∧ MonotoneOn d_fun (Set.Ici c)) := by
    have hadd := monotone_add_targetRadius hμ hm
    have hsub := monotone_sub_targetRadius hμ hm
    have hU_cont : Continuous (fun x : I ↦ Metric.infDist (x, y₀) U) :=
      (Metric.continuous_infDist_pt U).comp (continuous_id.prodMk continuous_const)
    have hL_cont : Continuous (fun x : I ↦ Metric.infDist (x, y₀) L) :=
      (Metric.continuous_infDist_pt L).comp (continuous_id.prodMk continuous_const)
    rcases hf_mono with hf_inc | hf_dec
    · have hU_mono : Monotone (fun x : I ↦ Metric.infDist (x, y₀) U) := by
        refine monotone_infDist_slice_of_downward (fun x x' y hxx' hmem ↦ ?_) y₀
        exact (hadd (hf_inc hxx')).trans hmem
      have hL_anti : Antitone (fun x : I ↦ Metric.infDist (x, y₀) L) := by
        refine antitone_infDist_slice_of_upward (fun x x' y hxx' hmem ↦ ?_) y₀
        exact hmem.trans (hsub (hf_inc hxx'))
      rcases U.eq_empty_or_nonempty with hU_emp | hU_ne
      · have hYL : Yᶜ = L := by rw [hY_compl, hU_emp, Set.empty_union]
        refine ⟨0, Or.inl ⟨fun x hx y hy _ ↦ ?_, fun x _ y _ hxy ↦ ?_⟩⟩
        · have hx0 : x = 0 := le_antisymm hx (Subtype.coe_le_coe.mp x.2.1)
          have hy0 : y = 0 := le_antisymm hy (Subtype.coe_le_coe.mp y.2.1)
          rw [hx0, hy0]
        · dsimp only [d_fun]
          rw [hYL]
          exact hL_anti hxy
      · rcases L.eq_empty_or_nonempty with hL_emp | hL_ne
        · have hYU : Yᶜ = U := by rw [hY_compl, hL_emp, Set.union_empty]
          refine ⟨1, Or.inl ⟨fun x _ y _ hxy ↦ ?_, fun x hx y hy _ ↦ ?_⟩⟩
          · dsimp only [d_fun]
            rw [hYU]
            exact hU_mono hxy
          · have hx1 : x = 1 := le_antisymm (Subtype.coe_le_coe.mp x.2.2) hx
            have hy1 : y = 1 := le_antisymm (Subtype.coe_le_coe.mp y.2.2) hy
            rw [hx1, hy1]
        · obtain ⟨c, hc1, hc2⟩ :=
            unimodal_min_of_continuous_monotone_antitone hU_cont hL_cont hU_mono hL_anti
          refine ⟨c, Or.inl ⟨fun x hx y hy hxy ↦ ?_, fun x hx y hy hxy ↦ ?_⟩⟩
          · dsimp only [d_fun]
            rw [hY_compl, infDist_union_eq_min hU_ne hL_ne, infDist_union_eq_min hU_ne hL_ne]
            exact hc1 hx hy hxy
          · dsimp only [d_fun]
            rw [hY_compl, infDist_union_eq_min hU_ne hL_ne, infDist_union_eq_min hU_ne hL_ne]
            exact hc2 hx hy hxy
    · have hU_anti : Antitone (fun x : I ↦ Metric.infDist (x, y₀) U) := by
        refine antitone_infDist_slice_of_upward (fun x x' y hxx' hmem ↦ ?_) y₀
        exact (hadd (hf_dec hxx')).trans hmem
      have hL_mono : Monotone (fun x : I ↦ Metric.infDist (x, y₀) L) := by
        refine monotone_infDist_slice_of_downward (fun x x' y hxx' hmem ↦ ?_) y₀
        exact hmem.trans (hsub (hf_dec hxx'))
      rcases U.eq_empty_or_nonempty with hU_emp | hU_ne
      · have hYL : Yᶜ = L := by rw [hY_compl, hU_emp, Set.empty_union]
        refine ⟨1, Or.inl ⟨fun x _ y _ hxy ↦ ?_, fun x hx y hy _ ↦ ?_⟩⟩
        · dsimp only [d_fun]
          rw [hYL]
          exact hL_mono hxy
        · have hx1 : x = 1 := le_antisymm (Subtype.coe_le_coe.mp x.2.2) hx
          have hy1 : y = 1 := le_antisymm (Subtype.coe_le_coe.mp y.2.2) hy
          rw [hx1, hy1]
      · rcases L.eq_empty_or_nonempty with hL_emp | hL_ne
        · have hYU : Yᶜ = U := by rw [hY_compl, hL_emp, Set.union_empty]
          refine ⟨0, Or.inl ⟨fun x hx y hy _ ↦ ?_, fun x _ y _ hxy ↦ ?_⟩⟩
          · have hx0 : x = 0 := le_antisymm hx (Subtype.coe_le_coe.mp x.2.1)
            have hy0 : y = 0 := le_antisymm hy (Subtype.coe_le_coe.mp y.2.1)
            rw [hx0, hy0]
          · dsimp only [d_fun]
            rw [hYU]
            exact hU_anti hxy
        · obtain ⟨c, hc1, hc2⟩ :=
            unimodal_min_of_continuous_monotone_antitone hL_cont hU_cont hL_mono hU_anti
          refine ⟨c, Or.inl ⟨fun x hx y hy hxy ↦ ?_, fun x hx y hy hxy ↦ ?_⟩⟩
          · dsimp only [d_fun]
            rw [hY_compl, infDist_union_eq_min hU_ne hL_ne, infDist_union_eq_min hU_ne hL_ne,
              min_comm (Metric.infDist (x, y₀) U), min_comm (Metric.infDist (y, y₀) U)]
            exact hc1 hx hy hxy
          · dsimp only [d_fun]
            rw [hY_compl, infDist_union_eq_min hU_ne hL_ne, infDist_union_eq_min hU_ne hL_ne,
              min_comm (Metric.infDist (x, y₀) U), min_comm (Metric.infDist (y, y₀) U)]
            exact hc2 hx hy hxy
  let τ : ℝ → ℝ := fun t ↦ min 1 ((k : ℝ) * t)
  have hτ_mono : Monotone τ := fun a b hab ↦
    min_le_min_left 1 (mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg k))
  let g : I → ℝ := fun x ↦ approxTargetIndicator μ m f k (x, y₀)
  have hg_eq : g = fun x ↦ τ (d_fun x) :=
    funext fun x ↦ approxTargetIndicator_eq_min_infDist_compl hμ hm hf_cont k (x, y₀)
  have hg_range : ∀ x : I, g x ∈ Set.Icc (0 : ℝ) 1 :=
    fun x ↦ approxTargetIndicator_mem_Icc μ m f k (x, y₀)
  have hg_unimodal : ∃ c : I,
      (MonotoneOn g (Set.Iic c) ∧ AntitoneOn g (Set.Ici c)) ∨
        (AntitoneOn g (Set.Iic c) ∧ MonotoneOn g (Set.Ici c)) := by
    obtain ⟨c, hc⟩ := hd_unimodal
    rw [hg_eq]
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨c, Or.inl ⟨fun x hx y hy hxy ↦ hτ_mono (h1 hx hy hxy),
        fun x hx y hy hxy ↦ hτ_mono (h2 hx hy hxy)⟩⟩
    · exact ⟨c, Or.inr ⟨fun x hx y hy hxy ↦ hτ_mono (h1 hx hy hxy),
        fun x hx y hy hxy ↦ hτ_mono (h2 hx hy hxy)⟩⟩
  exact bvNorm_le_three_of_unimodal hg_range hg_unimodal

end SliceBV

/-! ### Event Measure Estimate and Convergence Theorem -/

section Convergence

private lemma integral_approxTargetIndicator_sub_prod_le {μ : Measure I} [IsProbabilityMeasure μ]
    {T : I → I} {p : ℕ → ℝ} (hT : MeasurePreserving T μ μ)
    (hp : HasL1BVCorrelationDecay μ T p) (hμ : HasBallRadiusProperty μ)
    {m : ℝ} (hm : m ∈ Set.Ioo 0 1) {f : I → I} (hf_cont : Continuous f)
    (hf_mono : Monotone f ∨ Antitone f) (n k : ℕ) :
    |∫ x, approxTargetIndicator μ m f k (x, T^[n] x) ∂μ -
        ∫ q, approxTargetIndicator μ m f k q ∂(μ.prod μ)| ≤
      3 * p n := by
  let Fk : I × I → ℝ := approxTargetIndicator μ m f k
  have hFk_cont : Continuous Fk := (lipschitzWith_approxTargetIndicator hμ hm hf_cont k).continuous
  have hFk_meas : Measurable Fk := hFk_cont.measurable
  have hTn_meas : Measurable (T^[n]) := hT.measurable.iterate n
  have hFk_diag_int : Integrable (fun x ↦ Fk (x, T^[n] x)) μ :=
    Integrable.of_bound (hFk_meas.comp (measurable_id.prodMk hTn_meas)).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (approxTargetIndicator_nonneg μ m f k _)]
        exact approxTargetIndicator_le_one μ m f k _)
  have hFk_prod_int : Integrable Fk (μ.prod μ) :=
    Integrable.of_bound hFk_meas.aestronglyMeasurable 1
      (Eventually.of_forall fun q ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (approxTargetIndicator_nonneg μ m f k _)]
        exact approxTargetIndicator_le_one μ m f k _)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let ε' : ℝ := ε / 2
  have hε' : 0 < ε' := half_pos hε
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((k : ℝ) / ε')
  let M : ℕ := max N₁ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM_real_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  have hkM_lt : (k : ℝ) / M < ε' := by
    have hkM₁ : (k : ℝ) / ε' < M := hN₁.trans_le (Nat.cast_le.mpr (le_max_left _ _))
    exact (div_lt_iff₀ hM_real_pos).mpr ((div_lt_iff₀ hε').mp hkM₁ |>.trans_eq (mul_comm _ _))
  let J : Fin M → Set I := fun h ↦
    if (h : ℕ) + 1 < M then {y : I | (h : ℝ) / M ≤ y ∧ (y : ℝ) < ((h : ℝ) + 1) / M}
    else {y : I | (h : ℝ) / M ≤ y ∧ (y : ℝ) ≤ 1}
  let ypt : Fin M → I := fun h ↦
    ⟨(h : ℝ) / M, by positivity,
      div_le_one_of_le₀ (Nat.cast_le.mpr h.isLt.le) hM_real_pos.le⟩
  have hJ_meas : ∀ h : Fin M, MeasurableSet (J h) := by
    intro h
    dsimp [J]
    split_ifs
    · exact measurableSet_Ico.preimage measurable_subtype_coe
    · exact measurableSet_Icc.preimage measurable_subtype_coe
  have hJ_disj : Pairwise (fun h₁ h₂ : Fin M ↦ Disjoint (J h₁) (J h₂)) := by
    intro h₁ h₂ hne
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have h1 : (h₁ : ℕ) + 1 < M := lt_of_le_of_lt hlt h₂.isLt
      dsimp only [J] at hy₁ hy₂
      have hy₁_lt : (y : ℝ) < ((h₁ : ℝ) + 1) / M := by
        split_ifs at hy₁
        exact hy₁.2
      have hy₂_ge : ((h₂ : ℕ) : ℝ) / M ≤ y := by
        split_ifs at hy₂ <;> exact hy₂.1
      have hmid : (((h₁ : ℕ) : ℝ) + 1) / M ≤ (h₂ : ℝ) / M := by
        gcongr
        exact_mod_cast (Nat.succ_le_of_lt hlt)
      linarith [hy₁_lt, hy₂_ge, hmid]
    · have h2 : (h₂ : ℕ) + 1 < M := lt_of_le_of_lt hlt h₁.isLt
      dsimp only [J] at hy₁ hy₂
      have hy₂_lt : (y : ℝ) < ((h₂ : ℝ) + 1) / M := by
        split_ifs at hy₂
        exact hy₂.2
      have hy₁_ge : ((h₁ : ℕ) : ℝ) / M ≤ y := by
        split_ifs at hy₁ <;> exact hy₁.1
      have hmid : (((h₂ : ℕ) : ℝ) + 1) / M ≤ (h₁ : ℝ) / M := by
        gcongr
        exact_mod_cast (Nat.succ_le_of_lt hlt)
      linarith [hy₂_lt, hy₁_ge, hmid]
  have hJ_cover : ∀ y : I, ∃ h : Fin M, y ∈ J h := by
    intro y
    by_cases hy1 : (y : ℝ) = 1
    · refine ⟨⟨M - 1, Nat.sub_lt hM_pos zero_lt_one⟩, ?_⟩
      dsimp only [J]
      split_ifs with hlt
      · exfalso
        change (M - 1 : ℕ) + 1 < M at hlt
        omega
      · refine ⟨?_, by linarith⟩
        rw [hy1, div_le_one hM_real_pos]
        exact_mod_cast Nat.sub_le M 1
    · have hy_lt : (y : ℝ) < 1 := lt_of_le_of_ne y.2.2 hy1
      let idx : ℕ := Nat.floor ((y : ℝ) * M)
      have hyM_nonneg : 0 ≤ (y : ℝ) * M := mul_nonneg y.2.1 hM_real_pos.le
      have hidx_lt : idx < M := by
        exact_mod_cast (Nat.floor_le hyM_nonneg).trans_lt
          ((mul_lt_mul_of_pos_right hy_lt hM_real_pos).trans_eq (one_mul _))
      refine ⟨⟨idx, hidx_lt⟩, ?_⟩
      dsimp only [J]
      have hlo : (idx : ℝ) / M ≤ y := (div_le_iff₀ hM_real_pos).mpr (Nat.floor_le hyM_nonneg)
      have hhi : (y : ℝ) < ((idx : ℝ) + 1) / M :=
        (lt_div_iff₀ hM_real_pos).mpr (Nat.lt_floor_add_one ((y : ℝ) * M))
      split_ifs
      · exact ⟨hlo, hhi⟩
      · exact ⟨hlo, y.2.2⟩
  have hJ_dist : ∀ (h : Fin M) {y : I}, y ∈ J h → dist y (ypt h) ≤ 1 / M := by
    intro h y hy
    dsimp only [J] at hy
    have hy_lo : (h : ℝ) / M ≤ y := by split_ifs at hy <;> exact hy.1
    have hy_hi : (y : ℝ) ≤ ((h : ℝ) + 1) / M := by
      split_ifs at hy with hlt
      · exact hy.2.le
      · have hlast : (h : ℕ) + 1 = M := by omega
        have hcast : ((h : ℝ) + 1) / M = 1 := by
          rw [show (h : ℝ) + 1 = ((h : ℕ) + 1 : ℕ) by push_cast; ring, hlast,
            div_self hM_real_pos.ne']
        rw [hcast]
        exact hy.2
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy_lo)]
    rw [add_div] at hy_hi
    change (y : ℝ) - (h : ℝ) / M ≤ 1 / M
    linarith
  let G : I → I → ℝ := fun x y ↦ ∑ h : Fin M, Fk (x, ypt h) * (J h).indicator (1 : I → ℝ) y
  have hG_bound : ∀ x y : I, |Fk (x, y) - G x y| ≤ ε' := by
    intro x y
    obtain ⟨h₀, hy₀⟩ := hJ_cover y
    have hG_eq : G x y = Fk (x, ypt h₀) := by
      dsimp only [G]
      rw [Finset.sum_eq_single h₀]
      · simp [hy₀]
      · intro h _ hne
        have hnot : y ∉ J h := Set.disjoint_left.mp (hJ_disj hne.symm) hy₀
        simp [hnot]
      · intro hmem
        exact absurd (Finset.mem_univ h₀) hmem
    rw [hG_eq, ← Real.dist_eq]
    have hlip :=
      (lipschitzWith_approxTargetIndicator hμ hm hf_cont k).dist_le_mul (x, y) (x, ypt h₀)
    have hdist_prod : dist (x, y) (x, ypt h₀) = dist y (ypt h₀) := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    rw [NNReal.coe_natCast, hdist_prod] at hlip
    calc
      dist (Fk (x, y)) (Fk (x, ypt h₀)) ≤ (k : ℝ) * dist y (ypt h₀) := hlip
      _ ≤ (k : ℝ) * (1 / M) := mul_le_mul_of_nonneg_left (hJ_dist h₀ hy₀) (Nat.cast_nonneg k)
      _ = (k : ℝ) / M := by ring
      _ ≤ ε' := hkM_lt.le
  have hslice_int : ∀ h : Fin M, Integrable (fun x ↦ Fk (x, ypt h)) μ := fun h ↦
    (bvNorm_approxTargetIndicator_slice_le_three hμ hm hf_cont hf_mono k (ypt h)).1.integrable
  have hJ_int : ∀ h : Fin M, Integrable ((J h).indicator (1 : I → ℝ)) μ := fun h ↦
    (integrable_indicator_iff (hJ_meas h)).2 integrableOn_const
  have hterm_diag_int : ∀ h : Fin M,
      Integrable (fun x ↦ Fk (x, ypt h) * (J h).indicator (1 : I → ℝ) (T^[n] x)) μ := by
    intro h
    have hmeas_g : Measurable (fun x ↦ Fk (x, ypt h)) :=
      hFk_meas.comp (measurable_id.prodMk measurable_const)
    have hmeas_ind : Measurable (fun x ↦ (J h).indicator (1 : I → ℝ) (T^[n] x)) :=
      (measurable_const.indicator (hJ_meas h)).comp hTn_meas
    refine Integrable.of_bound (hmeas_g.mul hmeas_ind).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |Fk (x, ypt h)| ≤ 1 := by
      rw [abs_of_nonneg (approxTargetIndicator_nonneg μ m f k _)]
      exact approxTargetIndicator_le_one μ m f k _
    have h2 : |(J h).indicator (1 : I → ℝ) (T^[n] x)| ≤ 1 := by
      by_cases hx : T^[n] x ∈ J h <;> simp [hx]
    exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hG_diag_int : Integrable (fun x ↦ G x (T^[n] x)) μ :=
    integrable_finsetSum Finset.univ fun h _ ↦ hterm_diag_int h
  have hterm_prod_int : ∀ h : Fin M,
      Integrable (fun q : I × I ↦ Fk (q.1, ypt h) * (J h).indicator (1 : I → ℝ) q.2)
        (μ.prod μ) :=
    fun h ↦ (hslice_int h).mul_prod (hJ_int h)
  have hG_prod_int : Integrable (fun q : I × I ↦ G q.1 q.2) (μ.prod μ) :=
    integrable_finsetSum Finset.univ fun h _ ↦ hterm_prod_int h
  have herr_diag : |∫ x, Fk (x, T^[n] x) ∂μ - ∫ x, G x (T^[n] x) ∂μ| ≤ ε' := by
    rw [← integral_sub hFk_diag_int hG_diag_int, ← Real.norm_eq_abs]
    calc
      ‖∫ x, (Fk (x, T^[n] x) - G x (T^[n] x)) ∂μ‖
          ≤ ε' * μ.real Set.univ :=
        norm_integral_le_of_norm_le_const (Eventually.of_forall fun x ↦ by
          simpa only [Real.norm_eq_abs] using hG_bound x (T^[n] x))
      _ = ε' := by simp
  have herr_prod : |∫ q, Fk q ∂(μ.prod μ) - ∫ q, G q.1 q.2 ∂(μ.prod μ)| ≤ ε' := by
    rw [← integral_sub hFk_prod_int hG_prod_int, ← Real.norm_eq_abs]
    calc
      ‖∫ q, (Fk q - G q.1 q.2) ∂(μ.prod μ)‖
          ≤ ε' * (μ.prod μ).real Set.univ :=
        norm_integral_le_of_norm_le_const (Eventually.of_forall fun q ↦ by
          simpa only [Real.norm_eq_abs] using hG_bound q.1 q.2)
      _ = ε' := by simp
  have hG_diag_sum : ∫ x, G x (T^[n] x) ∂μ =
      ∑ h : Fin M, ∫ x, (J h).indicator (1 : I → ℝ) (T^[n] x) * Fk (x, ypt h) ∂μ := by
    rw [integral_finsetSum Finset.univ fun h _ ↦ hterm_diag_int h]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    simp_rw [mul_comm]
  have hG_prod_sum : ∫ q, G q.1 q.2 ∂(μ.prod μ) =
      ∑ h : Fin M, (∫ x, (J h).indicator (1 : I → ℝ) x ∂μ) * ∫ x, Fk (x, ypt h) ∂μ := by
    rw [integral_finsetSum Finset.univ fun h _ ↦ hterm_prod_int h]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [integral_prod_mul (fun x ↦ Fk (x, ypt h)) ((J h).indicator (1 : I → ℝ)), mul_comm]
  have hsum_meas : ∑ h : Fin M, μ.real (J h) = 1 := by
    have hunion : (⋃ h ∈ (Finset.univ : Finset (Fin M)), J h) = Set.univ := by
      simpa using Set.iUnion_eq_univ_iff.mpr hJ_cover
    have hsum_enn : ∑ h : Fin M, μ (J h) = 1 := by
      rw [← measure_biUnion_finset (fun h₁ _ h₂ _ hne ↦ hJ_disj hne) (fun h _ ↦ hJ_meas h),
        hunion, measure_univ]
    calc
      ∑ h : Fin M, μ.real (J h) = ∑ h : Fin M, (μ (J h)).toReal := rfl
      _ = (∑ h : Fin M, μ (J h)).toReal :=
          (ENNReal.toReal_sum fun h _ ↦ measure_ne_top μ (J h)).symm
      _ = (1 : ℝ≥0∞).toReal := by rw [hsum_enn]
      _ = 1 := ENNReal.toReal_one
  have hG_diff : |∫ x, G x (T^[n] x) ∂μ - ∫ q, G q.1 q.2 ∂(μ.prod μ)| ≤ 3 * p n := by
    rw [hG_diag_sum, hG_prod_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ h : Fin M,
          |∫ x, (J h).indicator (1 : I → ℝ) (T^[n] x) * Fk (x, ypt h) ∂μ -
            (∫ x, (J h).indicator (1 : I → ℝ) x ∂μ) * ∫ x, Fk (x, ypt h) ∂μ|
          ≤ ∑ h : Fin M, μ.real (J h) * 3 * p n := by
        refine Finset.sum_le_sum fun h _ ↦ ?_
        obtain ⟨hbv, hnorm⟩ := bvNorm_approxTargetIndicator_slice_le_three hμ hm hf_cont hf_mono k
          (ypt h)
        have hdec := hp n ((J h).indicator (1 : I → ℝ)) (fun x ↦ Fk (x, ypt h)) (hJ_int h) hbv
        have habs : (fun x ↦ |(J h).indicator (1 : I → ℝ) x|) = (J h).indicator (1 : I → ℝ) := by
          ext x
          by_cases hx : x ∈ J h <;> simp [hx]
        have hint_abs : ∫ x, |(J h).indicator (1 : I → ℝ) x| ∂μ = μ.real (J h) := by
          rw [habs, integral_indicator_one (hJ_meas h)]
        rw [hint_abs] at hdec
        exact hdec.trans (by
          have hpn : 0 ≤ p n := hp.nonneg n
          have hμJ : 0 ≤ μ.real (J h) := measureReal_nonneg
          gcongr)
      _ = (∑ h : Fin M, μ.real (J h)) * (3 * p n) := by
          simp_rw [mul_assoc, ← Finset.sum_mul]
      _ = 3 * p n := by rw [hsum_meas, one_mul]
  have htri1 := abs_sub_le (∫ x, Fk (x, T^[n] x) ∂μ) (∫ x, G x (T^[n] x) ∂μ)
    (∫ q, G q.1 q.2 ∂(μ.prod μ))
  have htri2 := abs_sub_le (∫ x, Fk (x, T^[n] x) ∂μ) (∫ q, G q.1 q.2 ∂(μ.prod μ))
    (∫ q, Fk q ∂(μ.prod μ))
  have herr_prod' : |∫ q, G q.1 q.2 ∂(μ.prod μ) - ∫ q, Fk q ∂(μ.prod μ)| ≤ ε' := by
    rwa [abs_sub_comm]
  change |∫ x, Fk (x, T^[n] x) ∂μ - ∫ q, Fk q ∂(μ.prod μ)| ≤ 3 * p n + ε
  dsimp only [ε'] at herr_diag herr_prod'
  linarith

/-- Measure estimate for the `n`-th twisted recurrence ball event under `L¹`-against-`BV`
correlation decay, when `f : I → I` is continuous and monotone or antitone. -/
theorem abs_measureReal_ball_iterate_sub_le {μ : Measure I} [IsProbabilityMeasure μ]
    {T : I → I} {p : ℕ → ℝ} (hT : MeasurePreserving T μ μ) (hp : HasL1BVCorrelationDecay μ T p)
    (hμ : HasBallRadiusProperty μ) {m : ℝ} (hm : m ∈ Set.Ioo 0 1) {f : I → I}
    (hf_cont : Continuous f) (hf_mono : Monotone f ∨ Antitone f) (n : ℕ) :
    |μ.real {x : I | T^[n] x ∈ Metric.ball (f x) (targetRadius μ m (f x))} - m| ≤ 3 * p n := by
  let Y : Set (I × I) := targetOpenRegion μ m f
  let F : I × I → ℝ := Y.indicator (1 : I × I → ℝ)
  have hY_open : IsOpen Y := isOpen_targetOpenRegion hμ hm hf_cont
  have hY_meas : MeasurableSet Y := hY_open.measurableSet
  have hTn_meas : Measurable (T^[n]) := hT.measurable.iterate n
  have hR_eq : {x : I | T^[n] x ∈ Metric.ball (f x) (targetRadius μ m (f x))} =
      (fun x ↦ (x, T^[n] x)) ⁻¹' Y := rfl
  have hR_meas :
      MeasurableSet {x : I | T^[n] x ∈ Metric.ball (f x) (targetRadius μ m (f x))} := by
    rw [hR_eq]
    exact hY_meas.preimage (measurable_id.prodMk hTn_meas)
  have hF_diag : (fun x ↦ F (x, T^[n] x)) =
      {x : I | T^[n] x ∈ Metric.ball (f x) (targetRadius μ m (f x))}.indicator (1 : I → ℝ) := by
    ext x
    dsimp only [F]
    by_cases hx : (x, T^[n] x) ∈ Y
    · have hx' : x ∈ {x : I | T^[n] x ∈ Metric.ball (f x) (targetRadius μ m (f x))} := hx
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
      rfl
    · have hx' : x ∉ {x : I | T^[n] x ∈ Metric.ball (f x) (targetRadius μ m (f x))} := hx
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
  have hint_diag : ∫ x, F (x, T^[n] x) ∂μ =
      μ.real {x : I | T^[n] x ∈ Metric.ball (f x) (targetRadius μ m (f x))} := by
    rw [hF_diag, integral_indicator_one hR_meas]
  have hF_int : Integrable F (μ.prod μ) :=
    (integrable_indicator_iff hY_meas).2 integrableOn_const
  have hint_prod : ∫ q, F q ∂(μ.prod μ) = m := by
    rw [integral_prod F hF_int]
    have hinner : ∀ x : I, ∫ y, F (x, y) ∂μ = m := by
      intro x
      have hslice : (fun y ↦ F (x, y)) =
          (Metric.ball (f x) (targetRadius μ m (f x))).indicator (1 : I → ℝ) := by
        ext y
        dsimp only [F]
        by_cases hy : (x, y) ∈ Y
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (mem_targetOpenRegion_iff.mp hy)]
          rfl
        · rw [Set.indicator_of_notMem hy,
            Set.indicator_of_notMem (mt mem_targetOpenRegion_iff.mpr hy)]
      rw [hslice, integral_indicator_one Metric.isOpen_ball.measurableSet, measureReal_def,
        measure_ball_targetRadius hμ hm (f x), ENNReal.toReal_ofReal hm.1.le]
    simp_rw [hinner]
    simp
  have htend_diag :
      Tendsto (fun k ↦ ∫ x, approxTargetIndicator μ m f k (x, T^[n] x) ∂μ) atTop
        (𝓝 (∫ x, F (x, T^[n] x) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) (fun k ↦ ?_)
      (integrable_const 1) (fun k ↦ Eventually.of_forall fun x ↦ ?_)
      (Eventually.of_forall fun x ↦ ?_)
    · have hcont := (lipschitzWith_approxTargetIndicator hμ hm hf_cont k).continuous
      exact (hcont.measurable.comp (measurable_id.prodMk hTn_meas)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (approxTargetIndicator_nonneg μ m f k _)]
      exact approxTargetIndicator_le_one μ m f k _
    · exact tendsto_approxTargetIndicator hμ hm hf_cont (x, T^[n] x)
  have htend_prod :
      Tendsto (fun k ↦ ∫ q, approxTargetIndicator μ m f k q ∂(μ.prod μ)) atTop
        (𝓝 (∫ q, F q ∂(μ.prod μ))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) (fun k ↦ ?_)
      (integrable_const 1) (fun k ↦ Eventually.of_forall fun q ↦ ?_)
      (Eventually.of_forall fun q ↦ ?_)
    · exact (lipschitzWith_approxTargetIndicator hμ hm hf_cont k).continuous.measurable
        |>.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (approxTargetIndicator_nonneg μ m f k _)]
      exact approxTargetIndicator_le_one μ m f k _
    · exact tendsto_approxTargetIndicator hμ hm hf_cont q
  have htend_abs :
      Tendsto (fun k ↦ |∫ x, approxTargetIndicator μ m f k (x, T^[n] x) ∂μ -
          ∫ q, approxTargetIndicator μ m f k q ∂(μ.prod μ)|) atTop
        (𝓝 |∫ x, F (x, T^[n] x) ∂μ - ∫ q, F q ∂(μ.prod μ)|) :=
    (htend_diag.sub htend_prod).abs
  have hle := le_of_tendsto htend_abs (Eventually.of_forall fun k ↦
    integral_approxTargetIndicator_sub_prod_le hT hp hμ hm hf_cont hf_mono n k)
  rwa [hint_diag, hint_prod] at hle

/-- Measure estimate for `twistedRecurrenceEvent T μ M f n` under `L¹`-against-`BV` correlation
decay, when `f : I → I` is continuous and monotone or antitone. -/
theorem abs_measureReal_twistedRecurrenceEvent_sub_le {μ : Measure I} [IsProbabilityMeasure μ]
    {T : I → I} {p : ℕ → ℝ} (hT : MeasurePreserving T μ μ) (hp : HasL1BVCorrelationDecay μ T p)
    (hμ : HasBallRadiusProperty μ) {M : ℕ → ℝ} {f : I → I} (hf_cont : Continuous f)
    (hf_mono : Monotone f ∨ Antitone f) {n : ℕ} (hMn : M n ∈ Set.Ioo 0 1) :
    |μ.real (twistedRecurrenceEvent T μ M f n) - M n| ≤ 3 * p n := by
  rw [twistedRecurrenceEvent_def]
  exact abs_measureReal_ball_iterate_sub_le hT hp hμ hMn hf_cont hf_mono n

/-- Convergence part of the monotone reduction: if `p` and `M` are summable and `f : I → I` is
continuous and monotone or antitone, then `twistedRecurrenceSet T μ M f` has `μ`-measure `0`. -/
theorem measure_twistedRecurrenceSet_eq_zero_of_continuous_monotone {μ : Measure I}
    [IsProbabilityMeasure μ] {T : I → I} {p : ℕ → ℝ} (hT : MeasurePreserving T μ μ)
    (hp : HasL1BVCorrelationDecay μ T p) (hp_sum : Summable p) (hμ : HasBallRadiusProperty μ)
    {M : ℕ → ℝ} (hM : ∀ n, M n ∈ Set.Ioo 0 1) {f : I → I} (hf_cont : Continuous f)
    (hf_mono : Monotone f ∨ Antitone f) (hM_sum : Summable M) :
    μ (twistedRecurrenceSet T μ M f) = 0 := by
  have hbound : ∀ n : ℕ, μ.real (twistedRecurrenceEvent T μ M f n) ≤ M n + 3 * p n := by
    intro n
    have h := abs_measureReal_twistedRecurrenceEvent_sub_le hT hp hμ hf_cont hf_mono (hM n)
    linarith [(abs_le.mp h).2]
  have hsum : Summable (fun n ↦ μ.real (twistedRecurrenceEvent T μ M f n)) :=
    Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) hbound
      (hM_sum.add (hp_sum.mul_left 3))
  rw [twistedRecurrenceSet_def]
  exact ProbabilityTheory.measure_limsup_eq_zero_of_summable_measureReal hsum

/-- Convergence part of the monotone Lipschitz reduction: if `p` and `M` are summable and
`f : I → I` is Lipschitz and monotone or antitone, then `twistedRecurrenceSet T μ M f` has
`μ`-measure `0`. -/
theorem measure_twistedRecurrenceSet_eq_zero_of_lipschitz_monotone {μ : Measure I}
    [IsProbabilityMeasure μ] {T : I → I} {p : ℕ → ℝ} (hT : MeasurePreserving T μ μ)
    (hp : HasL1BVCorrelationDecay μ T p) (hp_sum : Summable p) (hμ : HasBallRadiusProperty μ)
    {M : ℕ → ℝ} (hM : ∀ n, M n ∈ Set.Ioo 0 1) {L : ℝ≥0} {f : I → I} (hf_lip : LipschitzWith L f)
    (hf_mono : Monotone f ∨ Antitone f) (hM_sum : Summable M) :
    μ (twistedRecurrenceSet T μ M f) = 0 :=
  measure_twistedRecurrenceSet_eq_zero_of_continuous_monotone hT hp hp_sum hμ hM hf_lip.continuous
    hf_mono hM_sum

end Convergence

end Papers.arxiv_2301_04736
