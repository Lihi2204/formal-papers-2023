module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Klazar, "HMC real numbers in
   Countable Mathematical Analysis", arXiv:2308.04474 (v1), https://arxiv.org/abs/2308.04474.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.Instances.Real.Lemmas
public import Papers.arxiv_2308_04474.WeakOrderedField

import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Positivity
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact

/-!
# Uniform Extensions and the HMC Min-Max Principle

This module formalizes Section 1 of Martin Klazar's *HMC real numbers in Countable Mathematical
Analysis* (`arXiv:2308.04474v1`) under standard Lean axioms, together with its direct
counterparts in the weak ordered field `HMCReal` of rational Cauchy sequences from Section 3.

Because rational interval restrictions `[a, b]_ℚ` are non-compact, continuous functions on them need
not be bounded and uniformly continuous functions need not attain extrema at rational points.
Replacing compactness with uniform continuity yields unique limit extensions to all points close
to `M ⊆ ℚ` and guarantees the existence of ideal extremal points close to `M` (represented directly
in CMA by rational Cauchy sequences whose terms lie in `M`).

## Main declarations

- `Papers.arxiv_2308_04474.ratIcc`,
  `Papers.arxiv_2308_04474.exists_continuous_unbounded_on_ratIcc`,
  `Papers.arxiv_2308_04474.exists_uniformContinuous_no_max_on_ratIcc`: rational closed
  intervals `[a, b]_ℚ`, unbounded continuous functions, and uniformly continuous functions without a
  rational maximum.
- `Papers.arxiv_2308_04474.IsCloseToRatSet`,
  `Papers.arxiv_2308_04474.uniformContinuous_rat_extend`,
  `Papers.arxiv_2308_04474.closeExtend`,
  `Papers.arxiv_2308_04474.uniformContinuousOn_closeExtend`: closeness to `M ⊆ ℚ` and the
  uniformly continuous limit-extension theorem.
- `Papers.arxiv_2308_04474.hmc_min_max_principle`,
  `Papers.arxiv_2308_04474.hmc_min_max_close_extension`,
  `Papers.arxiv_2308_04474.hmc_min_max_countable_extension`: the HMC min-max principle, its
  extension to points close to `M`, and the intended-domain `√2` witness on `[0, 2]_ℚ`.
- `Papers.arxiv_2308_04474.IsInRatSetSeq`, `Papers.arxiv_2308_04474.IsCloseToRatSetHMC`,
  `Papers.arxiv_2308_04474.IsHMCUniformContinuous`, `Papers.arxiv_2308_04474.HMCSeqTendsto`,
  `Papers.arxiv_2308_04474.hmcCloseExtend`, `Papers.arxiv_2308_04474.hmcReal_extend`,
  `Papers.arxiv_2308_04474.hmcReal_min_max_principle`: direct CMA counterparts on `HMCReal`
  realizing extrema via Cauchy sequences with every term in `M`.

## Source correspondence

- Section 1 (`arXiv:2308.04474v1`, lines 73–80): `ratIcc`,
  `exists_continuous_unbounded_on_ratIcc`, `exists_continuous_not_isBounded_on_ratIcc`.
- Theorem 1.1 (`\label{thm_extend}`, lines 82–92): `IsCloseToRatSet`,
  `isCloseToRatSet_iff_mem_closure`, `uniformContinuous_rat_extend`, `closeExtend`,
  `tendsto_closeExtend`, `existsUnique_limit_of_isCloseToRatSet`, `closeExtend_ratCoe`,
  `uniformContinuousOn_closeExtend`.
- Theorem 1.2 (`\label{thm_minmax}`, lines 94–103): `hmc_min_max_principle`,
  `hmc_min_max_close_extension`, `hmc_min_max_countable_extension`.
- Ideal extremal elements as Cauchy sequences in `M` (lines 109–111):
  `exampleQuadGapFn`, `exists_uniformContinuous_no_max_on_ratIcc`, `IsInRatSetSeq`,
  `IsCloseToRatSetHMC`, `IsHMCUniformContinuous`, `HMCSeqTendsto`, `hmcCloseExtend`,
  `hmcReal_extend`, `hmcReal_min_max_principle`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_04474

private lemma pnat_cast_real_pos (n : ℕ+) : (0 : ℝ) < (n : ℝ) := by exact_mod_cast n.pos

private lemma pnat_one_div_real_pos (n : ℕ+) : (0 : ℝ) < 1 / (n : ℝ) :=
  one_div_pos.mpr (pnat_cast_real_pos n)

private lemma exists_pnat_one_div_lt {ε : ℝ} (hε : 0 < ε) : ∃ n : ℕ+, 1 / (n : ℝ) < ε := by
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨⟨N + 1, Nat.succ_pos N⟩, ?_⟩
  change 1 / ((N + 1 : ℕ) : ℝ) < ε
  simpa only [Nat.cast_add, Nat.cast_one] using hN

/-! ### Rational Interval Restrictions `[a, b]_ℚ` and Failure of Classical Min-Max -/

/-- Rational closed interval `[a, b]_ℚ = {x ∈ ℚ | a ≤ x ≤ b}` for real endpoints `a, b`. -/
def ratIcc (a b : ℝ) : Set ℚ := {x : ℚ | a ≤ (x : ℝ) ∧ (x : ℝ) ≤ b}

/-- Definitional unfolding of `ratIcc`. -/
theorem ratIcc_def (a b : ℝ) : ratIcc a b = {x : ℚ | a ≤ (x : ℝ) ∧ (x : ℝ) ≤ b} := rfl

@[simp, grind =] theorem mem_ratIcc_iff {a b : ℝ} {x : ℚ} :
    x ∈ ratIcc a b ↔ a ≤ (x : ℝ) ∧ (x : ℝ) ≤ b := Iff.rfl

/-- Inclusion monotonicity of rational closed intervals `ratIcc`. -/
theorem ratIcc_mono {a₁ a₂ b₁ b₂ : ℝ} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    ratIcc a₁ b₁ ⊆ ratIcc a₂ b₂ :=
  fun _ hx ↦ ⟨ha.trans hx.1, hx.2.trans hb⟩

/-- Every nontrivial rational closed interval `ratIcc a b` with `a < b` is nonempty. -/
theorem nonempty_ratIcc {a b : ℝ} (hab : a < b) : (ratIcc a b).Nonempty := by
  obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn hab
  exact ⟨q, hqa.le, hqb.le⟩

/-- Every rational closed interval `ratIcc a b` is bounded in `ℚ`. -/
theorem isBounded_ratIcc (a b : ℝ) : Bornology.IsBounded (ratIcc a b) := by
  rw [Metric.isBounded_iff]
  refine ⟨|b - a|, fun x hx y hy ↦ ?_⟩
  rw [Rat.dist_eq, abs_le]
  have h1 : (x : ℝ) - (y : ℝ) ≤ b - a := by linarith [hx.2, hy.1]
  have h2 : -(b - a) ≤ (x : ℝ) - (y : ℝ) := by linarith [hx.1, hy.2]
  exact ⟨(neg_le_neg (le_abs_self _)).trans (by linarith), h1.trans (le_abs_self _)⟩

/-- A subset `M ⊆ ℚ` is bounded in the metric space `ℚ` if and only if it is bounded in absolute
value by some rational number `B`. -/
theorem isBounded_rat_iff_exists_abs_le (M : Set ℚ) :
    Bornology.IsBounded M ↔ ∃ B : ℚ, ∀ q ∈ M, |q| ≤ B := by
  constructor
  · intro hM
    by_cases hne : M.Nonempty
    · obtain ⟨q₀, hq₀⟩ := hne
      obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hM
      obtain ⟨N, hN⟩ := exists_nat_ge (C + |(q₀ : ℝ)|)
      refine ⟨N, fun q hq ↦ ?_⟩
      have hdist : dist q q₀ ≤ C := hC hq hq₀
      rw [Rat.dist_eq] at hdist
      have htri : |(q : ℝ)| ≤ |(q : ℝ) - (q₀ : ℝ)| + |(q₀ : ℝ)| := by
        simpa only [sub_add_cancel] using abs_add_le ((q : ℝ) - (q₀ : ℝ)) (q₀ : ℝ)
      have hreal : ((|q| : ℚ) : ℝ) ≤ ((N : ℚ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast hreal
    · refine ⟨0, fun q hq ↦ False.elim (hne ⟨q, hq⟩)⟩
  · rintro ⟨B, hB⟩
    rw [Metric.isBounded_iff]
    refine ⟨2 * (B : ℝ), fun x hx y hy ↦ ?_⟩
    rw [Rat.dist_eq]
    have hx' : |(x : ℝ)| ≤ (B : ℝ) := by exact_mod_cast hB x hx
    have hy' : |(y : ℝ)| ≤ (B : ℝ) := by exact_mod_cast hB y hy
    have htri : |(x : ℝ) - (y : ℝ)| ≤ |(x : ℝ)| + |(y : ℝ)| := abs_sub _ _
    linarith

/-- Whenever `a < b`, there exists a continuous function on `[a, b]_ℚ` that is unbounded both
above and below. -/
theorem exists_continuous_unbounded_on_ratIcc {a b : ℝ} (hab : a < b) :
    ∃ f : ratIcc a b → ℝ, Continuous f ∧
      (∀ B : ℝ, ∃ x : ratIcc a b, B < f x) ∧
      (∀ B : ℝ, ∃ x : ratIcc a b, f x < B) := by
  obtain ⟨ξ, hξ_irr, haξ, hξb⟩ := exists_irrational_btwn hab
  let f : ratIcc a b → ℝ := fun x ↦ 1 / ((x.1 : ℝ) - ξ)
  have hf_cont : Continuous f := by
    refine Continuous.div continuous_const
      ((Rat.continuous_coe_real.comp continuous_subtype_val).sub continuous_const) fun x ↦ ?_
    exact sub_ne_zero.mpr (hξ_irr.ne_rat x.1).symm
  have hf_above : ∀ B : ℝ, ∃ x : ratIcc a b, B < f x := by
    intro B
    let m : ℝ := max B 0 + 1
    have hm_pos : 0 < m := by positivity
    let δ : ℝ := min (b - ξ) (1 / m)
    have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hξb) (one_div_pos.mpr hm_pos)
    obtain ⟨q, hξq, hqδ⟩ := exists_rat_btwn (lt_add_of_pos_right ξ hδ_pos)
    have hqa : a ≤ (q : ℝ) := (haξ.trans hξq).le
    have hqb : (q : ℝ) ≤ b := by
      have h1 : δ ≤ b - ξ := min_le_left _ _
      linarith
    refine ⟨⟨q, hqa, hqb⟩, ?_⟩
    have hq_diff_pos : 0 < (q : ℝ) - ξ := sub_pos.mpr hξq
    have hq_diff_lt : (q : ℝ) - ξ < 1 / m :=
      (sub_lt_iff_lt_add'.mpr hqδ).trans_le (min_le_right _ _)
    have hm_lt : m < 1 / ((q : ℝ) - ξ) := (lt_one_div hm_pos hq_diff_pos).mpr hq_diff_lt
    have hBm : B < m := (le_max_left B 0).trans_lt (lt_add_one _)
    exact hBm.trans hm_lt
  have hf_below : ∀ B : ℝ, ∃ x : ratIcc a b, f x < B := by
    intro B
    let m : ℝ := max (-B) 0 + 1
    have hm_pos : 0 < m := by positivity
    let δ : ℝ := min (ξ - a) (1 / m)
    have hδ_pos : 0 < δ := lt_min (sub_pos.mpr haξ) (one_div_pos.mpr hm_pos)
    obtain ⟨q, hδq, hqξ⟩ := exists_rat_btwn (sub_lt_self ξ hδ_pos)
    have hqa : a ≤ (q : ℝ) := by
      have h1 : δ ≤ ξ - a := min_le_left _ _
      linarith
    have hqb : (q : ℝ) ≤ b := (hqξ.trans hξb).le
    refine ⟨⟨q, hqa, hqb⟩, ?_⟩
    have hξq_pos : 0 < ξ - (q : ℝ) := sub_pos.mpr hqξ
    have hξq_lt : ξ - (q : ℝ) < 1 / m := by
      have h1 : ξ - δ < (q : ℝ) := hδq
      have h2 : δ ≤ 1 / m := min_le_right _ _
      linarith
    have hm_lt : m < 1 / (ξ - (q : ℝ)) := (lt_one_div hm_pos hξq_pos).mpr hξq_lt
    have hBm : -B < m := (le_max_left (-B) 0).trans_lt (lt_add_one _)
    have hneg : -(1 / (ξ - (q : ℝ))) < B := by linarith
    have hfeq : f ⟨q, hqa, hqb⟩ = -(1 / (ξ - (q : ℝ))) := by
      change 1 / ((q : ℝ) - ξ) = -(1 / (ξ - (q : ℝ)))
      rw [← div_neg, neg_sub]
    linarith
  exact ⟨f, hf_cont, hf_above, hf_below⟩

/-- Whenever `a < b`, there exists a continuous function on `[a, b]_ℚ` whose range is not
bounded in `ℝ`. -/
theorem exists_continuous_not_isBounded_on_ratIcc {a b : ℝ} (hab : a < b) :
    ∃ f : ratIcc a b → ℝ, Continuous f ∧ ¬ Bornology.IsBounded (Set.range f) := by
  obtain ⟨f, hf_cont, hf_above, _⟩ := exists_continuous_unbounded_on_ratIcc hab
  refine ⟨f, hf_cont, fun hbdd ↦ ?_⟩
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hbdd
  obtain ⟨x₀, hx₀⟩ := nonempty_ratIcc hab
  let r₀ : ratIcc a b := ⟨x₀, hx₀⟩
  obtain ⟨x, hx⟩ := hf_above (C + |f r₀|)
  have hdist : dist (f x) (f r₀) ≤ C := hC ⟨x, rfl⟩ ⟨r₀, rfl⟩
  rw [Real.dist_eq] at hdist
  have htri : f x ≤ |f x - f r₀| + |f r₀| := by
    have h1 : f x = (f x - f r₀) + f r₀ := by ring
    linarith [le_abs_self (f x - f r₀), le_abs_self (f r₀)]
  linarith

/-- Explicit uniformly continuous function `x ↦ -|x^2 - 2|` on `[0, 2]_ℚ` whose supremum `0` is
never attained at any rational point of `[0, 2]_ℚ`. -/
def exampleQuadGapFn (x : ratIcc 0 2) : ℝ := -|((x : ℚ) : ℝ) ^ 2 - 2|

/-- Definitional unfolding of `exampleQuadGapFn`. -/
theorem exampleQuadGapFn_def (x : ratIcc 0 2) :
    exampleQuadGapFn x = -|((x : ℚ) : ℝ) ^ 2 - 2| := rfl

@[simp, grind =] theorem exampleQuadGapFn_apply (x : ratIcc 0 2) :
    exampleQuadGapFn x = -|((x : ℚ) : ℝ) ^ 2 - 2| := rfl

/-- Explicit `4`-Lipschitz bound for `exampleQuadGapFn` on `[0, 2]_ℚ`. -/
theorem dist_exampleQuadGapFn_le (x y : ratIcc 0 2) :
    dist (exampleQuadGapFn x) (exampleQuadGapFn y) ≤ 4 * dist x y := by
  rw [Real.dist_eq, exampleQuadGapFn_apply, exampleQuadGapFn_apply]
  have hrew : -|((x : ℚ) : ℝ) ^ 2 - 2| - -|((y : ℚ) : ℝ) ^ 2 - 2| =
      |((y : ℚ) : ℝ) ^ 2 - 2| - |((x : ℚ) : ℝ) ^ 2 - 2| := by ring
  rw [hrew]
  have h1 : |(|((y : ℚ) : ℝ) ^ 2 - 2| - |((x : ℚ) : ℝ) ^ 2 - 2|)| ≤
      |((y : ℚ) : ℝ) ^ 2 - 2 - (((x : ℚ) : ℝ) ^ 2 - 2)| := abs_abs_sub_abs_le_abs_sub _ _
  have h2 : ((y : ℚ) : ℝ) ^ 2 - 2 - (((x : ℚ) : ℝ) ^ 2 - 2) =
      (((y : ℚ) : ℝ) - ((x : ℚ) : ℝ)) * (((y : ℚ) : ℝ) + ((x : ℚ) : ℝ)) := by ring
  rw [h2, abs_mul] at h1
  have hx0 : 0 ≤ ((x : ℚ) : ℝ) := x.2.1
  have hx2 : ((x : ℚ) : ℝ) ≤ 2 := x.2.2
  have hy0 : 0 ≤ ((y : ℚ) : ℝ) := y.2.1
  have hy2 : ((y : ℚ) : ℝ) ≤ 2 := y.2.2
  have hsum : |((y : ℚ) : ℝ) + ((x : ℚ) : ℝ)| ≤ 4 := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hdist_eq : |((y : ℚ) : ℝ) - ((x : ℚ) : ℝ)| = dist x y := by
    change |((y : ℚ) : ℝ) - ((x : ℚ) : ℝ)| = dist x.1 y.1
    rw [Rat.dist_eq, abs_sub_comm]
  calc
    |(|((y : ℚ) : ℝ) ^ 2 - 2| - |((x : ℚ) : ℝ) ^ 2 - 2|)|
      ≤ |((y : ℚ) : ℝ) - ((x : ℚ) : ℝ)| * |((y : ℚ) : ℝ) + ((x : ℚ) : ℝ)| := h1
    _ ≤ dist x y * 4 := by
      rw [hdist_eq]
      exact mul_le_mul_of_nonneg_left hsum dist_nonneg
    _ = 4 * dist x y := mul_comm _ _

/-- The function `exampleQuadGapFn` is uniformly continuous on `[0, 2]_ℚ`. -/
theorem uniformContinuous_exampleQuadGapFn : UniformContinuous exampleQuadGapFn := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  refine ⟨ε / 4, by positivity, fun {x y} hxy ↦ ?_⟩
  exact (dist_exampleQuadGapFn_le x y).trans_lt (by linarith)

private lemma rat_sq_ne_two (q : ℚ) : ((q : ℝ) ^ 2) ≠ 2 := by
  intro hq
  have hsqrt : |((q : ℝ))| = Real.sqrt 2 := by
    rw [← Real.sqrt_sq_eq_abs, hq]
  have habs : |((q : ℝ))| = ((|q| : ℚ) : ℝ) := by push_cast; rfl
  exact irrational_sqrt_two.ne_rat |q| (hsqrt.symm.trans habs)

/-- The uniformly continuous function `exampleQuadGapFn` does not attain a maximum at any
rational point of `[0, 2]_ℚ`. -/
theorem no_max_exampleQuadGapFn :
    ¬ ∃ q : ratIcc 0 2, ∀ x : ratIcc 0 2, exampleQuadGapFn x ≤ exampleQuadGapFn q := by
  rintro ⟨q, hq⟩
  have hne : ((q : ℚ) : ℝ) ^ 2 - 2 ≠ 0 := sub_ne_zero.mpr (rat_sq_ne_two q.1)
  have hpos : 0 < |((q : ℚ) : ℝ) ^ 2 - 2| := abs_pos.mpr hne
  let δ : ℝ := |((q : ℚ) : ℝ) ^ 2 - 2|
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_lt2 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsqrt_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let η : ℝ := min 1 (δ / 4)
  have hη_pos : 0 < η := lt_min one_pos (by positivity)
  have hlo : max 0 (Real.sqrt 2 - η) < Real.sqrt 2 :=
    max_lt hsqrt_pos (sub_lt_self _ hη_pos)
  obtain ⟨r, hr_lo, hr_hi⟩ := exists_rat_btwn hlo
  have hr0 : 0 ≤ (r : ℝ) := (le_max_left _ _).trans hr_lo.le
  have hr2 : (r : ℝ) ≤ 2 := (hr_hi.trans hsqrt_lt2).le
  let rx : ratIcc 0 2 := ⟨r, hr0, hr2⟩
  have hr_diff : |(r : ℝ) - Real.sqrt 2| < η := by
    rw [abs_lt]
    have h_sub : Real.sqrt 2 - η < (r : ℝ) := (le_max_right _ _).trans_lt hr_lo
    exact ⟨by linarith, by linarith⟩
  have hr_sum : |(r : ℝ) + Real.sqrt 2| < 4 := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hgap : |((r : ℚ) : ℝ) ^ 2 - 2| < δ := by
    have hfac : ((r : ℚ) : ℝ) ^ 2 - 2 = ((r : ℝ) - Real.sqrt 2) * ((r : ℝ) + Real.sqrt 2) := by
      calc
        ((r : ℚ) : ℝ) ^ 2 - 2 = (r : ℝ) ^ 2 - (Real.sqrt 2) ^ 2 := by rw [hsqrt_sq]
        _ = ((r : ℝ) - Real.sqrt 2) * ((r : ℝ) + Real.sqrt 2) := by ring
    rw [hfac, abs_mul]
    have hη_le : η ≤ δ / 4 := min_le_right _ _
    have h1 : |(r : ℝ) - Real.sqrt 2| * |(r : ℝ) + Real.sqrt 2| < (δ / 4) * 4 :=
      mul_lt_mul' (hr_diff.trans_le hη_le).le hr_sum (abs_nonneg _) (by positivity)
    linarith
  have hgt : exampleQuadGapFn q < exampleQuadGapFn rx := by
    simp only [exampleQuadGapFn_apply]
    change -δ < -|((r : ℚ) : ℝ) ^ 2 - 2|
    linarith
  exact absurd (hq rx) (not_le_of_gt hgt)

/-- There exists a uniformly continuous real-valued function on `[0, 2]_ℚ` that attains no
maximum at any point of `[0, 2]_ℚ`. -/
theorem exists_uniformContinuous_no_max_on_ratIcc :
    ∃ f : ratIcc 0 2 → ℝ, UniformContinuous f ∧
      ¬ ∃ q : ratIcc 0 2, ∀ x : ratIcc 0 2, f x ≤ f q :=
  ⟨exampleQuadGapFn, uniformContinuous_exampleQuadGapFn, no_max_exampleQuadGapFn⟩

/-! ### Closeness to `M ⊆ ℚ` and Uniformly Continuous Limit Extension -/

/-- A real number `x` is close to `M ⊆ ℚ` if there exists a sequence `(a_n)` in `M` with
`lim a_n = x`. -/
def IsCloseToRatSet (x : ℝ) (M : Set ℚ) : Prop :=
  ∃ a : ℕ+ → M, Filter.Tendsto (fun n : ℕ+ ↦ (((a n : M) : ℚ) : ℝ)) Filter.atTop (nhds x)

/-- Definitional unfolding of `IsCloseToRatSet`. -/
theorem isCloseToRatSet_def (x : ℝ) (M : Set ℚ) :
    IsCloseToRatSet x M =
      (∃ a : ℕ+ → M, Filter.Tendsto (fun n : ℕ+ ↦ (((a n : M) : ℚ) : ℝ)) Filter.atTop (nhds x)) :=
  rfl

/-- A real number `x` is close to `M ⊆ ℚ` if and only if `x` lies in the topological closure of
the image of `M` in `ℝ`. -/
theorem isCloseToRatSet_iff_mem_closure {x : ℝ} {M : Set ℚ} :
    IsCloseToRatSet x M ↔ x ∈ closure (((↑) : ℚ → ℝ) '' M) := by
  constructor
  · rintro ⟨a, ha⟩
    exact mem_closure_of_tendsto ha
      (Filter.Eventually.of_forall fun n ↦ ⟨(a n : ℚ), (a n).2, rfl⟩)
  · intro hx
    have happrox : ∀ n : ℕ+, ∃ q : M, dist ((q : ℚ) : ℝ) x < 1 / (n : ℝ) := by
      intro n
      obtain ⟨y, hyM, hydist⟩ :=
        Metric.mem_closure_iff.mp hx (1 / (n : ℝ)) (pnat_one_div_real_pos n)
      rcases hyM with ⟨q, hqM, rfl⟩
      exact ⟨⟨q, hqM⟩, by simpa only [dist_comm] using hydist⟩
    let a : ℕ+ → M := fun n ↦ (happrox n).choose
    refine ⟨a, ?_⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨n₀, hn₀⟩ := exists_pnat_one_div_lt hε
    rw [Filter.eventually_atTop]
    refine ⟨n₀, fun n hn ↦ ?_⟩
    have hn_le : 1 / (n : ℝ) ≤ 1 / (n₀ : ℝ) :=
      one_div_le_one_div_of_le (pnat_cast_real_pos n₀) (by exact_mod_cast hn)
    have hdist_n : dist ((a n : ℚ) : ℝ) x < 1 / (n : ℝ) := (happrox n).choose_spec
    linarith

/-- Every element `q ∈ M` is close to `M` as a real number. -/
theorem isCloseToRatSet_ratCoe {q : ℚ} {M : Set ℚ} (hq : q ∈ M) : IsCloseToRatSet (q : ℝ) M :=
  ⟨fun _ ↦ ⟨q, hq⟩, tendsto_const_nhds⟩

/-- Monotonicity of `IsCloseToRatSet` with respect to set inclusion `M ⊆ N`. -/
theorem isCloseToRatSet_mono {x : ℝ} {M N : Set ℚ} (hMN : M ⊆ N) (hx : IsCloseToRatSet x M) :
    IsCloseToRatSet x N := by
  obtain ⟨a, ha⟩ := hx
  exact ⟨fun n ↦ ⟨(a n : ℚ), hMN (a n).2⟩, ha⟩

/-- The set `{x : ℝ | IsCloseToRatSet x M}` of reals close to `M` is closed in `ℝ`. -/
theorem isClosed_isCloseToRatSet (M : Set ℚ) : IsClosed {x : ℝ | IsCloseToRatSet x M} := by
  have heq : {x : ℝ | IsCloseToRatSet x M} = closure (((↑) : ℚ → ℝ) '' M) :=
    Set.ext fun _ ↦ isCloseToRatSet_iff_mem_closure
  rw [heq]
  exact isClosed_closure

/-- When `M ⊆ ℚ` is bounded, the set `{x : ℝ | IsCloseToRatSet x M}` is compact in `ℝ`. -/
theorem isCompact_isCloseToRatSet {M : Set ℚ} (hM_bdd : Bornology.IsBounded M) :
    IsCompact {x : ℝ | IsCloseToRatSet x M} := by
  have heq : {x : ℝ | IsCloseToRatSet x M} = closure (((↑) : ℚ → ℝ) '' M) :=
    Set.ext fun _ ↦ isCloseToRatSet_iff_mem_closure
  rw [heq]
  refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, ?_⟩
  refine Bornology.IsBounded.closure ?_
  rw [Metric.isBounded_iff] at hM_bdd ⊢
  obtain ⟨C, hC⟩ := hM_bdd
  refine ⟨C, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  rw [Rat.dist_cast]
  exact hC hx hy

/-- For any real number `x`, set `M ⊆ ℚ`, and uniformly continuous function `f : M → ℝ`, every
sequence `(a_n)` in `M` converging to `x` maps under `f` to a convergent real sequence whose
limit is unique and independent of `(a_n)`. -/
theorem uniformContinuous_rat_extend (x : ℝ) {M : Set ℚ} {f : M → ℝ} (hf : UniformContinuous f) :
    (∀ a : ℕ+ → M,
      Filter.Tendsto (fun n : ℕ+ ↦ (((a n : M) : ℚ) : ℝ)) Filter.atTop (nhds x) →
        ∃! y : ℝ, Filter.Tendsto (fun n : ℕ+ ↦ f (a n)) Filter.atTop (nhds y)) ∧
    (∀ (a b : ℕ+ → M) (y₁ y₂ : ℝ),
      Filter.Tendsto (fun n : ℕ+ ↦ (((a n : M) : ℚ) : ℝ)) Filter.atTop (nhds x) →
      Filter.Tendsto (fun n : ℕ+ ↦ (((b n : M) : ℚ) : ℝ)) Filter.atTop (nhds x) →
      Filter.Tendsto (fun n : ℕ+ ↦ f (a n)) Filter.atTop (nhds y₁) →
      Filter.Tendsto (fun n : ℕ+ ↦ f (b n)) Filter.atTop (nhds y₂) →
      y₁ = y₂) := by
  constructor
  · intro a ha
    have hcauchy : CauchySeq (fun n : ℕ+ ↦ f (a n)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hf ε hε
      have ha_ev : ∀ᶠ n : ℕ+ in Filter.atTop, dist (((a n : M) : ℚ) : ℝ) x < δ / 2 :=
        (Metric.tendsto_nhds.mp ha) (δ / 2) (half_pos hδ_pos)
      rw [Filter.eventually_atTop] at ha_ev
      obtain ⟨n₀, hn₀⟩ := ha_ev
      refine ⟨n₀, fun m hm n hn ↦ ?_⟩
      have hdm : dist (((a m : M) : ℚ) : ℝ) x < δ / 2 := hn₀ m hm
      have hdn : dist (((a n : M) : ℚ) : ℝ) x < δ / 2 := hn₀ n hn
      have hdmn : dist (a m) (a n) < δ := by
        change dist (a m).1 (a n).1 < δ
        rw [← Rat.dist_cast]
        exact (dist_triangle_right _ _ x).trans_lt (by linarith)
      exact hδ hdmn
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
    exact ⟨y, hy, fun y' hy' ↦ tendsto_nhds_unique hy' hy⟩
  · intro a b y₁ y₂ ha hb hfa hfb
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hf (ε / 3) (by positivity)
    have ha_ev : ∀ᶠ n : ℕ+ in Filter.atTop, dist (((a n : M) : ℚ) : ℝ) x < δ / 2 :=
      (Metric.tendsto_nhds.mp ha) (δ / 2) (half_pos hδ_pos)
    have hb_ev : ∀ᶠ n : ℕ+ in Filter.atTop, dist (((b n : M) : ℚ) : ℝ) x < δ / 2 :=
      (Metric.tendsto_nhds.mp hb) (δ / 2) (half_pos hδ_pos)
    have hfa_ev : ∀ᶠ n : ℕ+ in Filter.atTop, dist (f (a n)) y₁ < ε / 3 :=
      (Metric.tendsto_nhds.mp hfa) (ε / 3) (by positivity)
    have hfb_ev : ∀ᶠ n : ℕ+ in Filter.atTop, dist (f (b n)) y₂ < ε / 3 :=
      (Metric.tendsto_nhds.mp hfb) (ε / 3) (by positivity)
    rw [Filter.eventually_atTop] at ha_ev hb_ev hfa_ev hfb_ev
    obtain ⟨n₁, hn₁⟩ := ha_ev
    obtain ⟨n₂, hn₂⟩ := hb_ev
    obtain ⟨n₃, hn₃⟩ := hfa_ev
    obtain ⟨n₄, hn₄⟩ := hfb_ev
    let n : ℕ+ := max (max n₁ n₂) (max n₃ n₄)
    have h1 : dist (((a n : M) : ℚ) : ℝ) x < δ / 2 :=
      hn₁ n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) le_rfl)
    have h2 : dist (((b n : M) : ℚ) : ℝ) x < δ / 2 :=
      hn₂ n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) le_rfl)
    have h3 : dist (f (a n)) y₁ < ε / 3 :=
      hn₃ n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) le_rfl)
    have h4 : dist (f (b n)) y₂ < ε / 3 :=
      hn₄ n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) le_rfl)
    have hdab : dist (a n) (b n) < δ := by
      change dist (a n).1 (b n).1 < δ
      rw [← Rat.dist_cast]
      exact (dist_triangle_right _ _ x).trans_lt (by linarith)
    have hfab : dist (f (a n)) (f (b n)) < ε / 3 := hδ hdab
    have htri1 : dist y₁ (f (b n)) ≤ dist y₁ (f (a n)) + dist (f (a n)) (f (b n)) :=
      dist_triangle _ _ _
    have htri2 : dist y₁ y₂ ≤ dist y₁ (f (b n)) + dist (f (b n)) y₂ := dist_triangle _ _ _
    rw [dist_comm y₁ (f (a n))] at htri1
    linarith

/-- Canonical limit extension of a uniformly continuous function `f : M → ℝ` to all real numbers
close to `M` (taking the default value `0` when `f` is not uniformly continuous or `x` is not
close to `M`). -/
noncomputable def closeExtend {M : Set ℚ} (f : M → ℝ) (x : ℝ) : ℝ :=
  @dite ℝ (UniformContinuous f ∧ IsCloseToRatSet x M) (Classical.propDecidable _)
    (fun h ↦ ((uniformContinuous_rat_extend x h.1).1 h.2.choose h.2.choose_spec).choose)
    (fun _ ↦ 0)

/-- Definitional unfolding of `closeExtend`. -/
theorem closeExtend_def {M : Set ℚ} (f : M → ℝ) (x : ℝ) :
    closeExtend f x =
      @dite ℝ (UniformContinuous f ∧ IsCloseToRatSet x M) (Classical.propDecidable _)
        (fun h ↦ ((uniformContinuous_rat_extend x h.1).1 h.2.choose h.2.choose_spec).choose)
        (fun _ ↦ 0) := rfl

/-- Outside the closure of `M` (or when `f` is not uniformly continuous), `closeExtend f x = 0`. -/
theorem closeExtend_of_not {M : Set ℚ} (f : M → ℝ) (x : ℝ)
    (h : ¬ (UniformContinuous f ∧ IsCloseToRatSet x M)) : closeExtend f x = 0 := by
  rw [closeExtend_def, dite_eq_right h]

/-- For any sequence `(a_n)` in `M` converging to `x`, `f (a_n)` converges to `closeExtend f x`. -/
theorem tendsto_closeExtend {M : Set ℚ} {f : M → ℝ} (hf : UniformContinuous f) {x : ℝ}
    {a : ℕ+ → M} (ha : Filter.Tendsto (fun n : ℕ+ ↦ (((a n : M) : ℚ) : ℝ)) Filter.atTop (nhds x)) :
    Filter.Tendsto (fun n : ℕ+ ↦ f (a n)) Filter.atTop (nhds (closeExtend f x)) := by
  have hx : IsCloseToRatSet x M := ⟨a, ha⟩
  have hcond : UniformContinuous f ∧ IsCloseToRatSet x M := ⟨hf, hx⟩
  rw [closeExtend_def, dite_eq_left hcond]
  obtain ⟨y, hy, _⟩ := (uniformContinuous_rat_extend x hf).1 a ha
  have hy₀ : Filter.Tendsto (fun n : ℕ+ ↦ f (hcond.2.choose n)) Filter.atTop
      (nhds ((uniformContinuous_rat_extend x hcond.1).1
        hcond.2.choose hcond.2.choose_spec).choose) :=
    ((uniformContinuous_rat_extend x hcond.1).1 hcond.2.choose hcond.2.choose_spec).choose_spec.1
  have heq : y = ((uniformContinuous_rat_extend x hcond.1).1
      hcond.2.choose hcond.2.choose_spec).choose :=
    (uniformContinuous_rat_extend x hf).2 a hcond.2.choose y _ ha hcond.2.choose_spec hy hy₀
  exact heq ▸ hy

/-- If `(a_n)` in `M` tends to `x` and `f (a_n)` tends to `y`, then `closeExtend f x = y`. -/
theorem closeExtend_eq_of_tendsto {M : Set ℚ} {f : M → ℝ} (hf : UniformContinuous f) {x y : ℝ}
    {a : ℕ+ → M} (ha : Filter.Tendsto (fun n : ℕ+ ↦ (((a n : M) : ℚ) : ℝ)) Filter.atTop (nhds x))
    (hfa : Filter.Tendsto (fun n : ℕ+ ↦ f (a n)) Filter.atTop (nhds y)) :
    closeExtend f x = y :=
  tendsto_nhds_unique (tendsto_closeExtend hf ha) hfa

/-- Every real `x` close to `M` admits a unique common limit for `f (a_n)` across all sequences
`(a_n)` in `M` converging to `x`. -/
theorem existsUnique_limit_of_isCloseToRatSet {M : Set ℚ} {f : M → ℝ} (hf : UniformContinuous f)
    {x : ℝ} (hx : IsCloseToRatSet x M) :
    ∃! y : ℝ, ∀ a : ℕ+ → M,
      Filter.Tendsto (fun n : ℕ+ ↦ (((a n : M) : ℚ) : ℝ)) Filter.atTop (nhds x) →
        Filter.Tendsto (fun n : ℕ+ ↦ f (a n)) Filter.atTop (nhds y) := by
  refine ⟨closeExtend f x, fun a ha ↦ tendsto_closeExtend hf ha, fun y hy ↦ ?_⟩
  obtain ⟨a, ha⟩ := hx
  exact tendsto_nhds_unique (hy a ha) (tendsto_closeExtend hf ha)

/-- On elements `q : M`, the extension `closeExtend f` agrees with `f`. -/
theorem closeExtend_ratCoe {M : Set ℚ} {f : M → ℝ} (hf : UniformContinuous f) (q : M) :
    closeExtend f ((q : ℚ) : ℝ) = f q :=
  closeExtend_eq_of_tendsto hf (a := fun _ ↦ q) tendsto_const_nhds tendsto_const_nhds

/-- The extension `closeExtend f` is uniformly continuous on the set `{x : ℝ | IsCloseToRatSet x M}`
of all real numbers close to `M`. -/
theorem uniformContinuousOn_closeExtend {M : Set ℚ} {f : M → ℝ} (hf : UniformContinuous f) :
    UniformContinuousOn (closeExtend f) {x : ℝ | IsCloseToRatSet x M} := by
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hf (ε / 3) (by positivity)
  refine ⟨δ, hδ_pos, fun x hx y hy hxy ↦ ?_⟩
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  have hfa := tendsto_closeExtend hf ha
  have hfb := tendsto_closeExtend hf hb
  let η : ℝ := (δ - dist x y) / 2
  have hη_pos : 0 < η := by change 0 < (δ - dist x y) / 2; linarith
  have ha_ev : ∀ᶠ n : ℕ+ in Filter.atTop, dist (((a n : M) : ℚ) : ℝ) x < η :=
    (Metric.tendsto_nhds.mp ha) η hη_pos
  have hb_ev : ∀ᶠ n : ℕ+ in Filter.atTop, dist (((b n : M) : ℚ) : ℝ) y < η :=
    (Metric.tendsto_nhds.mp hb) η hη_pos
  have hfa_ev : ∀ᶠ n : ℕ+ in Filter.atTop, dist (f (a n)) (closeExtend f x) < ε / 3 :=
    (Metric.tendsto_nhds.mp hfa) (ε / 3) (by positivity)
  have hfb_ev : ∀ᶠ n : ℕ+ in Filter.atTop, dist (f (b n)) (closeExtend f y) < ε / 3 :=
    (Metric.tendsto_nhds.mp hfb) (ε / 3) (by positivity)
  rw [Filter.eventually_atTop] at ha_ev hb_ev hfa_ev hfb_ev
  obtain ⟨n₁, hn₁⟩ := ha_ev
  obtain ⟨n₂, hn₂⟩ := hb_ev
  obtain ⟨n₃, hn₃⟩ := hfa_ev
  obtain ⟨n₄, hn₄⟩ := hfb_ev
  let n : ℕ+ := max (max n₁ n₂) (max n₃ n₄)
  have h1 : dist (((a n : M) : ℚ) : ℝ) x < η :=
    hn₁ n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) le_rfl)
  have h2 : dist (((b n : M) : ℚ) : ℝ) y < η :=
    hn₂ n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) le_rfl)
  have h3 : dist (f (a n)) (closeExtend f x) < ε / 3 :=
    hn₃ n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) le_rfl)
  have h4 : dist (f (b n)) (closeExtend f y) < ε / 3 :=
    hn₄ n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) le_rfl)
  have hdab : dist (a n) (b n) < δ := by
    change dist (a n).1 (b n).1 < δ
    rw [← Rat.dist_cast]
    have htri1 : dist (((a n : M) : ℚ) : ℝ) y ≤
        dist (((a n : M) : ℚ) : ℝ) x + dist x y := dist_triangle _ _ _
    have htri2 : dist (((a n : M) : ℚ) : ℝ) (((b n : M) : ℚ) : ℝ) ≤
        dist (((a n : M) : ℚ) : ℝ) y + dist y (((b n : M) : ℚ) : ℝ) := dist_triangle _ _ _
    rw [dist_comm y (((b n : M) : ℚ) : ℝ)] at htri2
    have hsum : η + dist x y + η = δ := by simp only [η]; ring
    linarith
  have hfab : dist (f (a n)) (f (b n)) < ε / 3 := hδ hdab
  have htri1 : dist (closeExtend f x) (f (b n)) ≤
      dist (closeExtend f x) (f (a n)) + dist (f (a n)) (f (b n)) := dist_triangle _ _ _
  have htri2 : dist (closeExtend f x) (closeExtend f y) ≤
      dist (closeExtend f x) (f (b n)) + dist (f (b n)) (closeExtend f y) := dist_triangle _ _ _
  rw [dist_comm (closeExtend f x) (f (a n))] at htri1
  linarith

/-- The extension `closeExtend f` is continuous on `{x : ℝ | IsCloseToRatSet x M}`. -/
theorem continuousOn_closeExtend {M : Set ℚ} {f : M → ℝ} (hf : UniformContinuous f) :
    ContinuousOn (closeExtend f) {x : ℝ | IsCloseToRatSet x M} :=
  (uniformContinuousOn_closeExtend hf).continuousOn

/-! ### The HMC Min-Max Principle and Countable Close-Point Extension -/

/-- General HMC min-max principle with extension to arbitrary sets `S` of real numbers close to
`M`. -/
theorem hmc_min_max_close_extension {M : Set ℚ} (hM_ne : M.Nonempty)
    (hM_bdd : Bornology.IsBounded M) {f : M → ℝ} (hf : UniformContinuous f) :
    ∃ y y' : ℝ, IsCloseToRatSet y M ∧ IsCloseToRatSet y' M ∧
      ∀ S : Set ℝ, (∀ z ∈ S, IsCloseToRatSet z M) →
        ∀ z ∈ (((↑) : ℚ → ℝ) '' M) ∪ S,
          closeExtend f y ≤ closeExtend f z ∧ closeExtend f z ≤ closeExtend f y' := by
  let K : Set ℝ := {x : ℝ | IsCloseToRatSet x M}
  have hK_compact : IsCompact K := isCompact_isCloseToRatSet hM_bdd
  obtain ⟨q₀, hq₀⟩ := hM_ne
  have hK_ne : K.Nonempty := ⟨(q₀ : ℝ), isCloseToRatSet_ratCoe hq₀⟩
  have hK_cont : ContinuousOn (closeExtend f) K := continuousOn_closeExtend hf
  obtain ⟨y, hyK, hy_min⟩ := hK_compact.exists_isMinOn hK_ne hK_cont
  obtain ⟨y', hy'K, hy'_max⟩ := hK_compact.exists_isMaxOn hK_ne hK_cont
  refine ⟨y, y', hyK, hy'K, fun S hS z hz ↦ ?_⟩
  have hzK : z ∈ K := by
    rcases hz with ⟨q, hqM, rfl⟩ | hzS
    · exact isCloseToRatSet_ratCoe hqM
    · exact hS z hzS
  exact ⟨hy_min hzK, hy'_max hzK⟩

/-- HMC min-max principle: every uniformly continuous function `f : M → ℝ` on a nonempty bounded
rational set `M ⊆ ℚ` attains its infimum and supremum over `M` at real numbers `y` and `y'`
close to `M`. -/
theorem hmc_min_max_principle {M : Set ℚ} (hM_ne : M.Nonempty)
    (hM_bdd : Bornology.IsBounded M) {f : M → ℝ} (hf : UniformContinuous f) :
    ∃ y y' : ℝ, IsCloseToRatSet y M ∧ IsCloseToRatSet y' M ∧
      ∀ x : M, closeExtend f y ≤ f x ∧ f x ≤ closeExtend f y' := by
  obtain ⟨y, y', hy, hy', h⟩ := hmc_min_max_close_extension hM_ne hM_bdd hf
  refine ⟨y, y', hy, hy', fun x ↦ ?_⟩
  have hx_mem : ((x : ℚ) : ℝ) ∈ (((↑) : ℚ → ℝ) '' M) ∪ ∅ :=
    Or.inl ⟨(x : ℚ), x.2, rfl⟩
  have hbounds := h ∅ (fun _ hfalse ↦ False.elim hfalse) ((x : ℚ) : ℝ) hx_mem
  simpa only [closeExtend_ratCoe hf x] using hbounds

/-- At-most-countable close-point extension of the HMC min-max principle: the extremal bounds at
`y` and `y'` remain valid on `M ∪ S` for every countable set `S` of real numbers close to `M`. -/
theorem hmc_min_max_countable_extension {M : Set ℚ} (hM_ne : M.Nonempty)
    (hM_bdd : Bornology.IsBounded M) {f : M → ℝ} (hf : UniformContinuous f) :
    ∃ y y' : ℝ, IsCloseToRatSet y M ∧ IsCloseToRatSet y' M ∧
      ∀ S : Set ℝ, S.Countable → (∀ z ∈ S, IsCloseToRatSet z M) →
        ∀ z ∈ (((↑) : ℚ → ℝ) '' M) ∪ S,
          closeExtend f y ≤ closeExtend f z ∧ closeExtend f z ≤ closeExtend f y' := by
  obtain ⟨y, y', hy, hy', h⟩ := hmc_min_max_close_extension hM_ne hM_bdd hf
  exact ⟨y, y', hy, hy', fun S _ hS z hz ↦ h S hS z hz⟩

/-- The benchmark interval `[0, 2]_ℚ` is nonempty. -/
theorem nonempty_ratIcc_zero_two : (ratIcc 0 2).Nonempty :=
  nonempty_ratIcc (by norm_num)

/-- The benchmark interval `[0, 2]_ℚ` is bounded in `ℚ`. -/
theorem isBounded_ratIcc_zero_two : Bornology.IsBounded (ratIcc 0 2) :=
  isBounded_ratIcc 0 2

/-- The irrational number `√2` is close to the rational interval `[0, 2]_ℚ`. -/
theorem isCloseToRatSet_sqrt_two : IsCloseToRatSet (Real.sqrt 2) (ratIcc 0 2) := by
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_lt2 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have happrox : ∀ n : ℕ+, ∃ q : ratIcc 0 2, dist ((q : ℚ) : ℝ) (Real.sqrt 2) < 1 / (n : ℝ) := by
    intro n
    have hn_pos : 0 < 1 / (n : ℝ) := pnat_one_div_real_pos n
    have hlo : max 0 (Real.sqrt 2 - 1 / (n : ℝ)) < Real.sqrt 2 :=
      max_lt hsqrt_pos (sub_lt_self _ hn_pos)
    obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn hlo
    have hq0 : 0 ≤ (q : ℝ) := (le_max_left _ _).trans hq_lo.le
    have hq2 : (q : ℝ) ≤ 2 := (hq_hi.trans hsqrt_lt2).le
    refine ⟨⟨q, hq0, hq2⟩, ?_⟩
    rw [Real.dist_eq, abs_lt]
    have hsub : Real.sqrt 2 - 1 / (n : ℝ) < (q : ℝ) := (le_max_right _ _).trans_lt hq_lo
    exact ⟨by linarith, by linarith⟩
  let a : ℕ+ → ratIcc 0 2 := fun n ↦ (happrox n).choose
  refine ⟨a, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n₀, hn₀⟩ := exists_pnat_one_div_lt hε
  rw [Filter.eventually_atTop]
  refine ⟨n₀, fun n hn ↦ ?_⟩
  have hn_le : 1 / (n : ℝ) ≤ 1 / (n₀ : ℝ) :=
    one_div_le_one_div_of_le (pnat_cast_real_pos n₀) (by exact_mod_cast hn)
  have hdist_n : dist ((a n : ℚ) : ℝ) (Real.sqrt 2) < 1 / (n : ℝ) := (happrox n).choose_spec
  linarith

/-- The limit extension of `exampleQuadGapFn` to `√2` takes the value `0`. -/
theorem closeExtend_exampleQuadGapFn_sqrt_two :
    closeExtend exampleQuadGapFn (Real.sqrt 2) = 0 := by
  obtain ⟨a, ha⟩ := isCloseToRatSet_sqrt_two
  have hcont : Continuous (fun x : ℝ ↦ -|x ^ 2 - 2|) :=
    ((continuous_pow 2).sub continuous_const).abs.neg
  have hfa : Filter.Tendsto (fun n : ℕ+ ↦ exampleQuadGapFn (a n)) Filter.atTop
      (nhds (-|(Real.sqrt 2) ^ 2 - 2|)) := by
    have h := (hcont.tendsto (Real.sqrt 2)).comp ha
    simpa only [Function.comp_def, exampleQuadGapFn_apply] using h
  have hval : -|(Real.sqrt 2) ^ 2 - 2| = 0 := by
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  rw [hval] at hfa
  exact closeExtend_eq_of_tendsto uniformContinuous_exampleQuadGapFn ha hfa

/-- Every rational point `x ∈ [0, 2]_ℚ` lies strictly below the ideal maximum
`closeExtend exampleQuadGapFn (√2) = 0`. -/
theorem exampleQuadGapFn_lt_closeExtend_sqrt_two (x : ratIcc 0 2) :
    exampleQuadGapFn x < closeExtend exampleQuadGapFn (Real.sqrt 2) := by
  rw [closeExtend_exampleQuadGapFn_sqrt_two, exampleQuadGapFn_apply]
  have hne : ((x : ℚ) : ℝ) ^ 2 - 2 ≠ 0 := sub_ne_zero.mpr (rat_sq_ne_two x.1)
  have hpos : 0 < |((x : ℚ) : ℝ) ^ 2 - 2| := abs_pos.mpr hne
  linarith

/-! ### Direct HMC-Real (`HMCReal`) CMA Counterparts -/

private lemma tendsto_pnat_seq_toReal (a : HMCReal) :
    Filter.Tendsto (fun n : ℕ+ ↦ (a.seq n : ℝ)) Filter.atTop (nhds a.toReal) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hnat := Metric.tendsto_nhds.mp (tendsto_seq_toReal a) ε hε
  rw [Filter.eventually_atTop] at hnat ⊢
  obtain ⟨N, hN⟩ := hnat
  refine ⟨⟨N + 1, Nat.succ_pos N⟩, fun n hn ↦ ?_⟩
  have hle : N ≤ n.val - 1 := by
    have hn' : N + 1 ≤ n.val := hn
    omega
  have hidx : (⟨n.val - 1 + 1, Nat.succ_pos (n.val - 1)⟩ : ℕ+) = n := by
    ext
    exact Nat.sub_add_cancel n.pos
  have hspec := hN (n.val - 1) hle
  rwa [hidx] at hspec

private lemma isRationalCauchy_of_tendsto_real {s : ℕ+ → ℚ} {x : ℝ}
    (hs : Filter.Tendsto (fun n : ℕ+ ↦ (s n : ℝ)) Filter.atTop (nhds x)) :
    IsRationalCauchy s := by
  rw [isRationalCauchy_iff]
  intro k
  have hk_pos : (0 : ℝ) < 1 / (2 * (k : ℝ)) := by
    have hk : (0 : ℝ) < (k : ℝ) := pnat_cast_real_pos k
    positivity
  have hev := (Metric.tendsto_nhds.mp hs) (1 / (2 * (k : ℝ))) hk_pos
  rw [Filter.eventually_atTop] at hev
  obtain ⟨n₀, hn₀⟩ := hev
  refine ⟨n₀, fun m hm n hn ↦ ?_⟩
  have hdm : dist (s m : ℝ) x < 1 / (2 * (k : ℝ)) := hn₀ m hm
  have hdn : dist (s n : ℝ) x < 1 / (2 * (k : ℝ)) := hn₀ n hn
  have hsum : 1 / (2 * (k : ℝ)) + 1 / (2 * (k : ℝ)) = 1 / (k : ℝ) := by
    have hk : (k : ℝ) ≠ 0 := (pnat_cast_real_pos k).ne'
    field_simp; ring
  have hreal : |(s m : ℝ) - (s n : ℝ)| ≤ 1 / (k : ℝ) := by
    rw [← Real.dist_eq]
    have htri : dist (s m : ℝ) (s n : ℝ) ≤ dist (s m : ℝ) x + dist x (s n : ℝ) :=
      dist_triangle _ _ _
    rw [dist_comm x (s n : ℝ)] at htri
    linarith
  have hcast : ((|s m - s n| : ℚ) : ℝ) ≤ ((1 / (k : ℚ) : ℚ) : ℝ) := by
    push_cast
    exact hreal
  exact_mod_cast hcast

private lemma hmcReal_of_tendsto_rat {s : ℕ+ → ℚ} {x : ℝ}
    (hs : Filter.Tendsto (fun n : ℕ+ ↦ (s n : ℝ)) Filter.atTop (nhds x)) :
    ∃ a : HMCReal, (∀ n : ℕ+, a.seq n = s n) ∧ a.toReal = x := by
  let a : HMCReal := ⟨s, isRationalCauchy_of_tendsto_real hs⟩
  refine ⟨a, fun _ ↦ rfl, ?_⟩
  exact tendsto_nhds_unique (tendsto_pnat_seq_toReal a) hs

/-- An HMC real `a` is a Cauchy sequence in `M ⊆ ℚ` if every term `a.seq n` belongs to `M`. -/
def IsInRatSetSeq (M : Set ℚ) (a : HMCReal) : Prop := ∀ n : ℕ+, a.seq n ∈ M

/-- Definitional unfolding of `IsInRatSetSeq`. -/
theorem isInRatSetSeq_def (M : Set ℚ) (a : HMCReal) :
    IsInRatSetSeq M a = (∀ n : ℕ+, a.seq n ∈ M) := rfl

@[simp, grind =] theorem isInRatSetSeq_iff {M : Set ℚ} {a : HMCReal} :
    IsInRatSetSeq M a ↔ ∀ n : ℕ+, a.seq n ∈ M := Iff.rfl

/-- An HMC real `x` is close to `M ⊆ ℚ` in CMA if `x ≈ a` for some Cauchy sequence `a` whose
terms lie in `M`. -/
def IsCloseToRatSetHMC (x : HMCReal) (M : Set ℚ) : Prop :=
  ∃ a : HMCReal, IsInRatSetSeq M a ∧ (x ≈ a)

/-- Definitional unfolding of `IsCloseToRatSetHMC`. -/
theorem isCloseToRatSetHMC_def (x : HMCReal) (M : Set ℚ) :
    IsCloseToRatSetHMC x M = (∃ a : HMCReal, IsInRatSetSeq M a ∧ (x ≈ a)) := rfl

/-- Characterization of `IsCloseToRatSetHMC`. -/
theorem isCloseToRatSetHMC_iff {x : HMCReal} {M : Set ℚ} :
    IsCloseToRatSetHMC x M ↔ ∃ a : HMCReal, IsInRatSetSeq M a ∧ (x ≈ a) := Iff.rfl

/-- Every HMC real sequence `a` with all terms in `M` is close to `M`. -/
theorem isCloseToRatSetHMC_of_isInRatSetSeq {M : Set ℚ} {a : HMCReal}
    (ha : IsInRatSetSeq M a) : IsCloseToRatSetHMC a M :=
  ⟨a, ha, Setoid.refl a⟩

/-- Every rational HMC real `ratEmbed q` with `q ∈ M` is close to `M`. -/
theorem isCloseToRatSetHMC_ratEmbed {M : Set ℚ} {q : ℚ} (hq : q ∈ M) :
    IsCloseToRatSetHMC (ratEmbed q) M :=
  isCloseToRatSetHMC_of_isInRatSetSeq fun n ↦ by simpa only [ratEmbed_seq] using hq

/-- Closeness to `M` in `HMCReal` is invariant under `≈`. -/
theorem isCloseToRatSetHMC_congr {M : Set ℚ} {x y : HMCReal} (hxy : x ≈ y) :
    IsCloseToRatSetHMC x M ↔ IsCloseToRatSetHMC y M := by
  constructor <;> rintro ⟨a, ha_in, ha_eq⟩
  · exact ⟨a, ha_in, Setoid.trans (Setoid.symm hxy) ha_eq⟩
  · exact ⟨a, ha_in, Setoid.trans hxy ha_eq⟩

/-- An HMC real `x` is close to `M` in CMA if and only if its real limit `x.toReal` is close to
`M` in `ℝ`. -/
theorem isCloseToRatSetHMC_iff_toReal {x : HMCReal} {M : Set ℚ} :
    IsCloseToRatSetHMC x M ↔ IsCloseToRatSet x.toReal M := by
  constructor
  · rintro ⟨a, ha_in, hxa⟩
    have hx_eq : x.toReal = a.toReal := toReal_eq_iff_equiv.mpr hxa
    rw [hx_eq]
    refine ⟨fun n ↦ ⟨a.seq n, ha_in n⟩, ?_⟩
    exact tendsto_pnat_seq_toReal a
  · rintro ⟨b, hb⟩
    obtain ⟨a, ha_seq, ha_real⟩ :=
      hmcReal_of_tendsto_rat (s := fun n ↦ (b n : ℚ)) hb
    refine ⟨a, fun n ↦ ?_, toReal_eq_iff_equiv.mp ha_real.symm⟩
    rw [ha_seq n]
    exact (b n).2

private lemma hmc_abs_sub_le_one_div_iff {u v : HMCReal} {k : ℕ+} :
    (ratEmbed (-(1 / (k : ℚ))) ≤ u - v ∧ u - v ≤ ratEmbed (1 / (k : ℚ))) ↔
      |u.toReal - v.toReal| ≤ 1 / (k : ℝ) := by
  rw [← toReal_le_iff, ← toReal_le_iff, toReal_ratEmbed, toReal_ratEmbed, toReal_sub]
  push_cast
  rw [abs_le]

/-- Rational-modulus uniform continuity of a function `f : M → HMCReal` on `M ⊆ ℚ` in CMA. -/
def IsHMCUniformContinuous {M : Set ℚ} (f : M → HMCReal) : Prop :=
  ∀ k : ℕ+, ∃ m : ℕ+, ∀ q r : M, |(q : ℚ) - (r : ℚ)| ≤ 1 / (m : ℚ) →
    ratEmbed (-(1 / (k : ℚ))) ≤ f q - f r ∧ f q - f r ≤ ratEmbed (1 / (k : ℚ))

/-- Definitional unfolding of `IsHMCUniformContinuous`. -/
theorem isHMCUniformContinuous_def {M : Set ℚ} (f : M → HMCReal) :
    IsHMCUniformContinuous f =
      (∀ k : ℕ+, ∃ m : ℕ+, ∀ q r : M, |(q : ℚ) - (r : ℚ)| ≤ 1 / (m : ℚ) →
        ratEmbed (-(1 / (k : ℚ))) ≤ f q - f r ∧ f q - f r ≤ ratEmbed (1 / (k : ℚ))) := rfl

/-- Characterization of `IsHMCUniformContinuous`. -/
theorem isHMCUniformContinuous_iff {M : Set ℚ} {f : M → HMCReal} :
    IsHMCUniformContinuous f ↔
      ∀ k : ℕ+, ∃ m : ℕ+, ∀ q r : M, |(q : ℚ) - (r : ℚ)| ≤ 1 / (m : ℚ) →
        ratEmbed (-(1 / (k : ℚ))) ≤ f q - f r ∧ f q - f r ≤ ratEmbed (1 / (k : ℚ)) := Iff.rfl

/-- Rational-modulus uniform continuity of `f : M → HMCReal` is equivalent to standard metric
uniform continuity of the real-valued map `q ↦ (f q).toReal`. -/
theorem isHMCUniformContinuous_iff_toReal {M : Set ℚ} {f : M → HMCReal} :
    IsHMCUniformContinuous f ↔ UniformContinuous (fun q : M ↦ (f q).toReal) := by
  constructor
  · intro hf
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_pnat_one_div_lt hε
    obtain ⟨m, hm⟩ := hf k
    refine ⟨1 / (m : ℝ), pnat_one_div_real_pos m, fun {q r} hqr ↦ ?_⟩
    have hq_dist : dist q r < 1 / (m : ℝ) := hqr
    change dist q.1 r.1 < 1 / (m : ℝ) at hq_dist
    rw [Rat.dist_eq] at hq_dist
    have hq_rat : ((|q.1 - r.1| : ℚ) : ℝ) ≤ ((1 / (m : ℚ) : ℚ) : ℝ) := by
      push_cast
      exact hq_dist.le
    have hq_le : |(q : ℚ) - (r : ℚ)| ≤ 1 / (m : ℚ) := by exact_mod_cast hq_rat
    have hres := hmc_abs_sub_le_one_div_iff.mp (hm q r hq_le)
    rw [Real.dist_eq]
    exact hres.trans_lt hk
  · intro hf
    rw [Metric.uniformContinuous_iff] at hf
    intro k
    obtain ⟨δ, hδ_pos, hδ⟩ := hf (1 / (k : ℝ)) (pnat_one_div_real_pos k)
    obtain ⟨m, hm⟩ := exists_pnat_one_div_lt hδ_pos
    refine ⟨m, fun q r hqr ↦ ?_⟩
    have hqr_real : ((|q.1 - r.1| : ℚ) : ℝ) ≤ ((1 / (m : ℚ) : ℚ) : ℝ) := by exact_mod_cast hqr
    have hdist_qr : dist q r < δ := by
      change dist q.1 r.1 < δ
      rw [Rat.dist_eq]
      have h1 : |((q.1 : ℝ) - (r.1 : ℝ))| ≤ 1 / (m : ℝ) := by
        simpa using hqr_real
      exact h1.trans_lt hm
    have hres : |(f q).toReal - (f r).toReal| ≤ 1 / (k : ℝ) := by
      rw [← Real.dist_eq]
      exact (hδ hdist_qr).le
    exact hmc_abs_sub_le_one_div_iff.mpr hres

/-- Equivalence-invariance of `IsHMCUniformContinuous` in `HMCReal`. -/
theorem isHMCUniformContinuous_congr {M : Set ℚ} {f g : M → HMCReal}
    (hfg : ∀ q : M, f q ≈ g q) : IsHMCUniformContinuous f ↔ IsHMCUniformContinuous g := by
  have heq : (fun q : M ↦ (f q).toReal) = (fun q : M ↦ (g q).toReal) :=
    funext fun q ↦ toReal_eq_iff_equiv.mpr (hfg q)
  rw [isHMCUniformContinuous_iff_toReal, isHMCUniformContinuous_iff_toReal, heq]

/-- Convergence of an `ℕ+`-indexed sequence `u : ℕ+ → HMCReal` to `y : HMCReal` in the CMA
rational-modulus sense. -/
def HMCSeqTendsto (u : ℕ+ → HMCReal) (y : HMCReal) : Prop :=
  ∀ k : ℕ+, ∃ n₀ : ℕ+, ∀ n ≥ n₀,
    ratEmbed (-(1 / (k : ℚ))) ≤ u n - y ∧ u n - y ≤ ratEmbed (1 / (k : ℚ))

/-- Definitional unfolding of `HMCSeqTendsto`. -/
theorem hmcSeqTendsto_def (u : ℕ+ → HMCReal) (y : HMCReal) :
    HMCSeqTendsto u y =
      (∀ k : ℕ+, ∃ n₀ : ℕ+, ∀ n ≥ n₀,
        ratEmbed (-(1 / (k : ℚ))) ≤ u n - y ∧ u n - y ≤ ratEmbed (1 / (k : ℚ))) := rfl

/-- Characterization of `HMCSeqTendsto`. -/
theorem hmcSeqTendsto_iff {u : ℕ+ → HMCReal} {y : HMCReal} :
    HMCSeqTendsto u y ↔
      ∀ k : ℕ+, ∃ n₀ : ℕ+, ∀ n ≥ n₀,
        ratEmbed (-(1 / (k : ℚ))) ≤ u n - y ∧ u n - y ≤ ratEmbed (1 / (k : ℚ)) := Iff.rfl

/-- Convergence in `HMCReal` (`HMCSeqTendsto u y`) is equivalent to real convergence
`(u n).toReal → y.toReal`. -/
theorem hmcSeqTendsto_iff_toReal {u : ℕ+ → HMCReal} {y : HMCReal} :
    HMCSeqTendsto u y ↔
      Filter.Tendsto (fun n : ℕ+ ↦ (u n).toReal) Filter.atTop (nhds y.toReal) := by
  constructor
  · intro hu
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_pnat_one_div_lt hε
    obtain ⟨n₀, hn₀⟩ := hu k
    rw [Filter.eventually_atTop]
    refine ⟨n₀, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]
    exact (hmc_abs_sub_le_one_div_iff.mp (hn₀ n hn)).trans_lt hk
  · intro hu k
    have hev := (Metric.tendsto_nhds.mp hu) (1 / (k : ℝ)) (pnat_one_div_real_pos k)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨n₀, hn₀⟩ := hev
    refine ⟨n₀, fun n hn ↦ ?_⟩
    apply hmc_abs_sub_le_one_div_iff.mpr
    rw [← Real.dist_eq]
    exact (hn₀ n hn).le

/-- Limits in `HMCReal` are unique modulo closeness `≈`. -/
theorem hmcSeqTendsto_unique_equiv {u : ℕ+ → HMCReal} {y₁ y₂ : HMCReal}
    (hy₁ : HMCSeqTendsto u y₁) (hy₂ : HMCSeqTendsto u y₂) : y₁ ≈ y₂ := by
  rw [← toReal_eq_iff_equiv]
  exact tendsto_nhds_unique (hmcSeqTendsto_iff_toReal.mp hy₁) (hmcSeqTendsto_iff_toReal.mp hy₂)

/-- `HMCSeqTendsto` is invariant under replacing the limit by an `≈`-equivalent HMC real. -/
theorem hmcSeqTendsto_congr_right {u : ℕ+ → HMCReal} {y₁ y₂ : HMCReal} (h : y₁ ≈ y₂) :
    HMCSeqTendsto u y₁ ↔ HMCSeqTendsto u y₂ := by
  rw [hmcSeqTendsto_iff_toReal, hmcSeqTendsto_iff_toReal, toReal_eq_iff_equiv.mpr h]

/-- Constant sequences converge in `HMCReal` to any `≈`-equivalent HMC real. -/
theorem hmcSeqTendsto_const_equiv {x y : HMCReal} (h : x ≈ y) :
    HMCSeqTendsto (fun _ ↦ x) y := by
  rw [hmcSeqTendsto_iff_toReal, toReal_eq_iff_equiv.mpr h]
  exact tendsto_const_nhds

/-- HMC-real limit extension of a function `f : M → HMCReal` to `x : HMCReal`. -/
noncomputable def hmcCloseExtend {M : Set ℚ} (f : M → HMCReal) (x : HMCReal) : HMCReal :=
  HMCReal.ofReal (closeExtend (fun q : M ↦ (f q).toReal) x.toReal)

/-- Definitional unfolding of `hmcCloseExtend`. -/
theorem hmcCloseExtend_def {M : Set ℚ} (f : M → HMCReal) (x : HMCReal) :
    hmcCloseExtend f x = HMCReal.ofReal (closeExtend (fun q : M ↦ (f q).toReal) x.toReal) := rfl

@[simp] theorem toReal_hmcCloseExtend {M : Set ℚ} (f : M → HMCReal) (x : HMCReal) :
    (hmcCloseExtend f x).toReal = closeExtend (fun q : M ↦ (f q).toReal) x.toReal := by
  rw [hmcCloseExtend_def, toReal_ofReal]

/-- If `a : ℕ+ → M` satisfies `HMCSeqTendsto (fun n ↦ ratEmbed (a n : ℚ)) x`, then `f (a n)`
converges in `HMCReal` to `hmcCloseExtend f x`. -/
theorem hmcSeqTendsto_hmcCloseExtend {M : Set ℚ} {f : M → HMCReal}
    (hf : IsHMCUniformContinuous f) {x : HMCReal} {a : ℕ+ → M}
    (ha : HMCSeqTendsto (fun n : ℕ+ ↦ ratEmbed (a n : ℚ)) x) :
    HMCSeqTendsto (fun n : ℕ+ ↦ f (a n)) (hmcCloseExtend f x) := by
  rw [hmcSeqTendsto_iff_toReal, toReal_hmcCloseExtend]
  have ha_real : Filter.Tendsto (fun n : ℕ+ ↦ ((a n : ℚ) : ℝ)) Filter.atTop (nhds x.toReal) := by
    simpa only [toReal_ratEmbed] using hmcSeqTendsto_iff_toReal.mp ha
  exact tendsto_closeExtend (isHMCUniformContinuous_iff_toReal.mp hf) ha_real

/-- On rational HMC reals `ratEmbed q` (`q : M`), `hmcCloseExtend f` agrees with `f q` modulo
`≈`. -/
theorem hmcCloseExtend_ratEmbed_equiv {M : Set ℚ} {f : M → HMCReal}
    (hf : IsHMCUniformContinuous f) (q : M) :
    hmcCloseExtend f (ratEmbed (q : ℚ)) ≈ f q := by
  rw [← toReal_eq_iff_equiv, toReal_hmcCloseExtend, toReal_ratEmbed]
  exact closeExtend_ratCoe (isHMCUniformContinuous_iff_toReal.mp hf) q

/-- `hmcCloseExtend f` respects closeness `≈` on `HMCReal`. -/
theorem hmcCloseExtend_congr {M : Set ℚ} (f : M → HMCReal) {x y : HMCReal} (hxy : x ≈ y) :
    hmcCloseExtend f x ≈ hmcCloseExtend f y := by
  rw [← toReal_eq_iff_equiv, toReal_hmcCloseExtend, toReal_hmcCloseExtend,
    toReal_eq_iff_equiv.mpr hxy]

/-- An HMC real `x` is close to `M` in CMA if and only if there exists a sequence `(a_n)` in `M`
with `HMCSeqTendsto (fun n ↦ ratEmbed (a n : ℚ)) x`. -/
theorem isCloseToRatSetHMC_iff_exists_seq {x : HMCReal} {M : Set ℚ} :
    IsCloseToRatSetHMC x M ↔ ∃ a : ℕ+ → M, HMCSeqTendsto (fun n : ℕ+ ↦ ratEmbed (a n : ℚ)) x := by
  rw [isCloseToRatSetHMC_iff_toReal, isCloseToRatSet_def]
  constructor <;> rintro ⟨a, ha⟩
  · refine ⟨a, hmcSeqTendsto_iff_toReal.mpr ?_⟩
    simpa only [toReal_ratEmbed] using ha
  · refine ⟨a, ?_⟩
    simpa only [toReal_ratEmbed] using hmcSeqTendsto_iff_toReal.mp ha

/-- Direct `HMCReal` counterpart of the uniformly continuous extension theorem: for every HMC real
`x`, rational subset `M ⊆ ℚ`, and rational-modulus uniformly continuous `f : M → HMCReal`, any
sequence `(a_n)` in `M` converging to `x` yields a sequence `(f (a_n))` converging in `HMCReal` to
a limit unique modulo `≈` and independent of `(a_n)`. -/
theorem hmcReal_extend (x : HMCReal) {M : Set ℚ} {f : M → HMCReal}
    (hf : IsHMCUniformContinuous f) :
    (∀ a : ℕ+ → M,
      HMCSeqTendsto (fun n : ℕ+ ↦ ratEmbed (a n : ℚ)) x →
        ∃ y : HMCReal, HMCSeqTendsto (fun n : ℕ+ ↦ f (a n)) y ∧
          ∀ y' : HMCReal, HMCSeqTendsto (fun n : ℕ+ ↦ f (a n)) y' → (y ≈ y')) ∧
    (∀ (a b : ℕ+ → M) (y₁ y₂ : HMCReal),
      HMCSeqTendsto (fun n : ℕ+ ↦ ratEmbed (a n : ℚ)) x →
      HMCSeqTendsto (fun n : ℕ+ ↦ ratEmbed (b n : ℚ)) x →
      HMCSeqTendsto (fun n : ℕ+ ↦ f (a n)) y₁ →
      HMCSeqTendsto (fun n : ℕ+ ↦ f (b n)) y₂ →
      (y₁ ≈ y₂)) := by
  constructor
  · intro a ha
    refine ⟨hmcCloseExtend f x, hmcSeqTendsto_hmcCloseExtend hf ha, fun y' hy' ↦ ?_⟩
    exact hmcSeqTendsto_unique_equiv (hmcSeqTendsto_hmcCloseExtend hf ha) hy'
  · intro a b y₁ y₂ ha hb hfa hfb
    have h₁ : y₁ ≈ hmcCloseExtend f x :=
      hmcSeqTendsto_unique_equiv hfa (hmcSeqTendsto_hmcCloseExtend hf ha)
    have h₂ : hmcCloseExtend f x ≈ y₂ :=
      hmcSeqTendsto_unique_equiv (hmcSeqTendsto_hmcCloseExtend hf hb) hfb
    exact Setoid.trans h₁ h₂

/-- General `HMCReal` min-max principle with extension to arbitrary sets `S` of HMC reals close
to `M`, realized by ideal elements `y, y' : HMCReal` that are literally rational Cauchy sequences in
`M`. -/
theorem hmcReal_min_max_close_extension {M : Set ℚ} (hM_ne : M.Nonempty)
    (hM_bdd : ∃ B : ℚ, ∀ q ∈ M, |q| ≤ B) {f : M → HMCReal} (hf : IsHMCUniformContinuous f) :
    ∃ y y' : HMCReal, IsInRatSetSeq M y ∧ IsInRatSetSeq M y' ∧
      ∀ S : Set HMCReal, (∀ z ∈ S, IsCloseToRatSetHMC z M) →
        ∀ z ∈ (ratEmbed '' M) ∪ S,
          hmcCloseExtend f y ≤ hmcCloseExtend f z ∧
          hmcCloseExtend f z ≤ hmcCloseExtend f y' := by
  have hM_metric_bdd : Bornology.IsBounded M := (isBounded_rat_iff_exists_abs_le M).mpr hM_bdd
  let g : M → ℝ := fun q ↦ (f q).toReal
  have hg : UniformContinuous g := isHMCUniformContinuous_iff_toReal.mp hf
  obtain ⟨y_real, y'_real, hy_close, hy'_close, hbounds⟩ :=
    hmc_min_max_close_extension hM_ne hM_metric_bdd hg
  obtain ⟨a, ha⟩ := hy_close
  obtain ⟨b, hb⟩ := hy'_close
  obtain ⟨y, hy_seq, hy_real⟩ := hmcReal_of_tendsto_rat (s := fun n ↦ (a n : ℚ)) ha
  obtain ⟨y', hy'_seq, hy'_real⟩ := hmcReal_of_tendsto_rat (s := fun n ↦ (b n : ℚ)) hb
  refine ⟨y, y', fun n ↦ ?_, fun n ↦ ?_, fun S hS z hz ↦ ?_⟩
  · rw [hy_seq n]; exact (a n).2
  · rw [hy'_seq n]; exact (b n).2
  · rw [← toReal_le_iff, ← toReal_le_iff, toReal_hmcCloseExtend, toReal_hmcCloseExtend,
      toReal_hmcCloseExtend, hy_real, hy'_real]
    have hz_close : IsCloseToRatSet z.toReal M := by
      rcases hz with ⟨q, hqM, rfl⟩ | hzS
      · rw [toReal_ratEmbed]
        exact isCloseToRatSet_ratCoe hqM
      · exact isCloseToRatSetHMC_iff_toReal.mp (hS z hzS)
    have hmem : z.toReal ∈ (((↑) : ℚ → ℝ) '' M) ∪ {w : ℝ | IsCloseToRatSet w M} :=
      Or.inr hz_close
    exact hbounds {w : ℝ | IsCloseToRatSet w M} (fun _ hw ↦ hw) z.toReal hmem

/-- Direct `HMCReal` counterpart of the HMC min-max principle: for every nonempty bounded subset
`M ⊆ ℚ` and rational-modulus uniformly continuous `f : M → HMCReal`, there exist ideal elements
`y, y' : HMCReal` whose sequences lie entirely in `M` (`IsInRatSetSeq M y ∧ IsInRatSetSeq M y'`)
such that `hmcCloseExtend f y ≤ f q ≤ hmcCloseExtend f y'` for all `q : M`. -/
theorem hmcReal_min_max_principle {M : Set ℚ} (hM_ne : M.Nonempty)
    (hM_bdd : ∃ B : ℚ, ∀ q ∈ M, |q| ≤ B) {f : M → HMCReal} (hf : IsHMCUniformContinuous f) :
    ∃ y y' : HMCReal, IsInRatSetSeq M y ∧ IsInRatSetSeq M y' ∧
      ∀ q : M, hmcCloseExtend f y ≤ f q ∧ f q ≤ hmcCloseExtend f y' := by
  obtain ⟨y, y', hy_seq, hy'_seq, hbounds⟩ :=
    hmcReal_min_max_close_extension hM_ne hM_bdd hf
  refine ⟨y, y', hy_seq, hy'_seq, fun q ↦ ?_⟩
  have hmem : ratEmbed (q : ℚ) ∈ (ratEmbed '' M) ∪ ∅ := Or.inl ⟨(q : ℚ), q.2, rfl⟩
  have hq_bounds := hbounds ∅ (fun _ hf ↦ False.elim hf) (ratEmbed (q : ℚ)) hmem
  have heqv : hmcCloseExtend f (ratEmbed (q : ℚ)) ≈ f q := hmcCloseExtend_ratEmbed_equiv hf q
  exact ⟨(HMCReal.le_congr (Setoid.refl _) heqv).mp hq_bounds.1,
    (HMCReal.le_congr heqv (Setoid.refl _)).mp hq_bounds.2⟩

/-- At-most-countable close-point extension of `hmcReal_min_max_principle`. -/
theorem hmcReal_min_max_countable_extension {M : Set ℚ} (hM_ne : M.Nonempty)
    (hM_bdd : ∃ B : ℚ, ∀ q ∈ M, |q| ≤ B) {f : M → HMCReal} (hf : IsHMCUniformContinuous f) :
    ∃ y y' : HMCReal, IsInRatSetSeq M y ∧ IsInRatSetSeq M y' ∧
      ∀ S : Set HMCReal, S.Countable → (∀ z ∈ S, IsCloseToRatSetHMC z M) →
        ∀ z ∈ (ratEmbed '' M) ∪ S,
          hmcCloseExtend f y ≤ hmcCloseExtend f z ∧
          hmcCloseExtend f z ≤ hmcCloseExtend f y' := by
  obtain ⟨y, y', hy_seq, hy'_seq, hbounds⟩ :=
    hmcReal_min_max_close_extension hM_ne hM_bdd hf
  exact ⟨y, y', hy_seq, hy'_seq, fun S _ hS z hz ↦ hbounds S hS z hz⟩

/-- Direct `HMCReal`-valued benchmark `q ↦ ratEmbed (-|q^2 - 2|)` on `[0, 2]_ℚ`. -/
def exampleQuadGapHMC (x : ratIcc 0 2) : HMCReal :=
  ratEmbed (-|(x : ℚ) ^ 2 - 2|)

/-- Definitional unfolding of `exampleQuadGapHMC`. -/
theorem exampleQuadGapHMC_def (x : ratIcc 0 2) :
    exampleQuadGapHMC x = ratEmbed (-|(x : ℚ) ^ 2 - 2|) := rfl

/-- Real evaluation of `exampleQuadGapHMC` equals `exampleQuadGapFn`. -/
theorem toReal_exampleQuadGapHMC (x : ratIcc 0 2) :
    (exampleQuadGapHMC x).toReal = exampleQuadGapFn x := by
  rw [exampleQuadGapHMC_def, toReal_ratEmbed, exampleQuadGapFn_apply]
  push_cast
  rfl

/-- `exampleQuadGapHMC` satisfies rational-modulus uniform continuity on `[0, 2]_ℚ`. -/
theorem isHMCUniformContinuous_exampleQuadGapHMC :
    IsHMCUniformContinuous exampleQuadGapHMC := by
  rw [isHMCUniformContinuous_iff_toReal]
  have heq : (fun x : ratIcc 0 2 ↦ (exampleQuadGapHMC x).toReal) = exampleQuadGapFn :=
    funext toReal_exampleQuadGapHMC
  rw [heq]
  exact uniformContinuous_exampleQuadGapFn

/-- Explicit Cauchy sequence `y : HMCReal` in `[0, 2]_ℚ` realizing `√2` and strictly bounding
every rational value of `exampleQuadGapHMC` on `[0, 2]_ℚ`. -/
theorem exists_seq_in_ratIcc_attaining_max_hmc :
    ∃ y : HMCReal, IsInRatSetSeq (ratIcc 0 2) y ∧ y ≈ HMCReal.ofReal (Real.sqrt 2) ∧
      (∀ q : ratIcc 0 2, exampleQuadGapHMC q < hmcCloseExtend exampleQuadGapHMC y) := by
  obtain ⟨a, ha⟩ := isCloseToRatSet_sqrt_two
  obtain ⟨y, hy_seq, hy_real⟩ := hmcReal_of_tendsto_rat (s := fun n ↦ (a n : ℚ)) ha
  refine ⟨y, fun n ↦ ?_, ?_, fun q ↦ ?_⟩
  · rw [hy_seq n]; exact (a n).2
  · rw [← toReal_eq_iff_equiv, hy_real, toReal_ofReal]
  · rw [← toReal_lt_iff, toReal_exampleQuadGapHMC, toReal_hmcCloseExtend, hy_real]
    have heq : (fun x : ratIcc 0 2 ↦ (exampleQuadGapHMC x).toReal) = exampleQuadGapFn :=
      funext toReal_exampleQuadGapHMC
    rw [heq]
    exact exampleQuadGapFn_lt_closeExtend_sqrt_two q

end Papers.arxiv_2308_04474
