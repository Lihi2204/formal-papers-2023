module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenjing Chen, Shuo Xing, Victoria G.
   Crawford, "A Threshold Greedy Algorithm for Noisy Submodular Maximization", arXiv:2312.00155,
   https://arxiv.org/abs/2312.00155. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Papers.arxiv_2312_00155.Concentration
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cardinality-Constrained Submodular Maximization, PAC Learning, and Threshold Greedy

Formalization of the monotone submodular maximization (`SM`) setting, the data-summarization
coverage objective, the `(ε, δ)`-PAC approximation definition, and the deterministic and
approximate-threshold analysis of Threshold Greedy (`TG` / `CTG` / `EPS-AP`) for *A Threshold
Greedy Algorithm for Noisy Submodular Maximization* (`arXiv:2312.00155`,
`main.tex`).

Reuses `Cslib.Algorithms.Lean.Submodular.IsSubmodular`, `marginalGain`, and `weightedCoverage`
from `CslibFrontier.Algorithms.Lean.Submodular.Basic`.

## Main definitions

* `Papers.arxiv_2312_00155.tagCoverage`: unit-weight tag coverage function (`main.tex:197`),
  shown equal to `Cslib.Algorithms.Lean.Submodular.weightedCoverage`.
* `Papers.arxiv_2312_00155.optValue`: optimal value `max {f X | X ⊆ U, X.card ≤ κ}` of `SM`
  (`main.tex:135`).
* `Papers.arxiv_2312_00155.IsPACApprox`: `(ε, δ)`-PAC with a `β`-approximation guarantee
  (`main.tex:353–355`).
* `Papers.arxiv_2312_00155.thresholdRounds`, `thresholdAt`: geometric threshold schedule
  `w_r = (1 - α)^(r + 1) * max d 0` for `r < thresholdRounds κ α`.
* `Papers.arxiv_2312_00155.tgState`, `noisyThresholdGreedy`, `exactThresholdGreedy`: flat
  slot-indexed threshold greedy execution and its exact noiseless specialization (`TG`).

## Main results

* `Papers.arxiv_2312_00155.monotone_tagCoverage`, `isSubmodular_tagCoverage`: monotonicity and
  submodularity of the noisy data-summarization coverage objective (`main.tex:197`).
* `Papers.arxiv_2312_00155.one_sub_pow_thresholdRounds_le`,
  `thresholdRounds_le_ceil_hAlpha`, `thresholdRounds_le_hAlpha_of_exp_three_le`: exact threshold
  decay and round-count bounds relative to `hAlpha κ α`.
* `Papers.arxiv_2312_00155.noisyThresholdGreedy_approx`: under approximate threshold decisions
  (`true ⇒ Δf ≥ w - ε`, `false ⇒ Δf ≤ w + ε`) and singleton maximum estimate `m - ε ≤ d ≤ m + ε`,
  the returned solution `S` satisfies `f S ≥ (1 - exp (-1) - α) * optValue f U κ - 2 * κ * ε`.
* `Papers.arxiv_2312_00155.exactThresholdGreedy_approx`: deterministic `(1 - 1/e - α)`
  approximation guarantee of Badanidiyuru–Vondrák's `Threshold Greedy` (`main.tex:161`).
-/

public section

namespace Papers.arxiv_2312_00155

open MeasureTheory Cslib.Algorithms.Lean.Submodular

/-! ## Data summarization coverage objective (`main.tex:197`) -/

/-- Set-cover objective for noisy data summarization (`main.tex:197`): the total number of tags
represented by at least one element of `S`. -/
noncomputable def tagCoverage {α τ : Type*} [DecidableEq τ]
    (tags : α → Finset τ) (S : Finset α) : ℝ :=
  ((S.biUnion tags).card : ℝ)

/-- `tagCoverage` equals unit-weight `weightedCoverage`. -/
theorem tagCoverage_eq_weightedCoverage {α τ : Type*} [DecidableEq τ]
    (tags : α → Finset τ) (S : Finset α) :
    tagCoverage tags S = weightedCoverage tags (fun _ ↦ (1 : ℝ)) S := by
  simp only [tagCoverage, weightedCoverage, Finset.sum_const, nsmul_eq_mul, mul_one]

@[simp]
theorem tagCoverage_empty {α τ : Type*} [DecidableEq τ] (tags : α → Finset τ) :
    tagCoverage tags ∅ = 0 := by
  simp only [tagCoverage_eq_weightedCoverage, weightedCoverage_empty]

/-- The data-summarization coverage objective is monotone (`main.tex:197`). -/
theorem monotone_tagCoverage {α τ : Type*} [DecidableEq τ] (tags : α → Finset τ) :
    Monotone (tagCoverage tags) := by
  have h : tagCoverage tags = weightedCoverage tags (fun _ ↦ (1 : ℝ)) :=
    funext (tagCoverage_eq_weightedCoverage tags)
  rw [h]
  exact monotone_weightedCoverage tags (fun _ ↦ zero_le_one)

/-- The data-summarization coverage objective is submodular (`main.tex:197`). -/
theorem isSubmodular_tagCoverage {α τ : Type*} [DecidableEq α] [DecidableEq τ]
    (tags : α → Finset τ) :
    IsSubmodular (tagCoverage tags) := by
  have h : tagCoverage tags = weightedCoverage tags (fun _ ↦ (1 : ℝ)) :=
    funext (tagCoverage_eq_weightedCoverage tags)
  rw [h]
  exact isSubmodular_weightedCoverage tags (fun _ ↦ zero_le_one)

/-! ## Cardinality-constrained optimal value and PAC learning in `SM` -/

/-- The family of feasible subsets `X ⊆ U` of cardinality at most `κ` (`main.tex:135`). -/
def feasibleSubsets {α : Type*} (U : Finset α) (κ : ℕ) : Finset (Finset α) :=
  U.powerset.filter (fun X ↦ X.card ≤ κ)

/-- The feasible family is always nonempty since `∅ ⊆ U` and `∅.card = 0 ≤ κ`. -/
theorem feasibleSubsets_nonempty {α : Type*} (U : Finset α) (κ : ℕ) :
    (feasibleSubsets U κ).Nonempty :=
  ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset U), Nat.zero_le κ⟩⟩

/-- Optimal value `f(OPT) = max {f X | X ⊆ U, X.card ≤ κ}` of cardinality-constrained submodular
maximization (`SM`, `main.tex:135`). -/
noncomputable def optValue {α : Type*} (f : Finset α → ℝ) (U : Finset α) (κ : ℕ) : ℝ :=
  (feasibleSubsets U κ).sup' (feasibleSubsets_nonempty U κ) f

/-- Every feasible set `X ⊆ U` with `X.card ≤ κ` satisfies `f X ≤ optValue f U κ`. -/
theorem le_optValue {α : Type*} {f : Finset α → ℝ} {U : Finset α} {κ : ℕ}
    {X : Finset α} (hXU : X ⊆ U) (hXκ : X.card ≤ κ) :
    f X ≤ optValue f U κ :=
  Finset.le_sup' f (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hXU, hXκ⟩)

/-- There exists an optimal feasible subset `OPT ⊆ U` with `OPT.card ≤ κ` achieving
`f OPT = optValue f U κ`. -/
theorem exists_opt_subset {α : Type*} (f : Finset α → ℝ) (U : Finset α) (κ : ℕ) :
    ∃ OPT ⊆ U, OPT.card ≤ κ ∧ f OPT = optValue f U κ := by
  obtain ⟨OPT, hOPT, hEq⟩ := Finset.exists_mem_eq_sup' (feasibleSubsets_nonempty U κ) f
  obtain ⟨hpow, hcard⟩ := Finset.mem_filter.mp hOPT
  exact ⟨OPT, Finset.mem_powerset.mp hpow, hcard, hEq.symm⟩

/-- Every singleton `{x}` with `x ∈ U` has value at most `optValue f U κ` when `0 < κ`. -/
theorem singleton_le_optValue {α : Type*} {f : Finset α → ℝ} {U : Finset α} {κ : ℕ}
    {x : α} (hx : x ∈ U) (hκ : 0 < κ) :
    f {x} ≤ optValue f U κ :=
  le_optValue (Finset.singleton_subset_iff.mpr hx) (by rw [Finset.card_singleton]; exact hκ)

/-- Nonnegativity of `optValue f U κ` when `0 ≤ f ∅` and `f` is monotone. -/
theorem optValue_nonneg {α : Type*} {f : Finset α → ℝ} (hf0 : 0 ≤ f ∅) (hmono : Monotone f)
    (U : Finset α) (κ : ℕ) :
    0 ≤ optValue f U κ :=
  (nonneg_of_empty_nonneg_of_monotone hf0 hmono ∅).trans
    (le_optValue (Finset.empty_subset U) (Nat.zero_le κ))

/-- **Definition (PAC learning in `SM`, `main.tex:353–355`)**:
For `ε > 0`, `δ ∈ (0, 1)`, and approximation ratio `β`, a randomized algorithm `alg : Ω → Finset α`
for `SM` is `(ε, δ)`-PAC with a `β`-approximation guarantee if it always returns a feasible subset
of `U` of size at most `κ` and satisfies `f (alg ω) ≥ β * f(OPT) - κ * ε` with probability at least
`1 - δ`. -/
def IsPACApprox {α Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Finset α → ℝ) (U : Finset α) (κ : ℕ) (alg : Ω → Finset α) (β ε δ : ℝ) : Prop :=
  (∀ ω, alg ω ⊆ U ∧ (alg ω).card ≤ κ) ∧
    1 - δ ≤ μ.real {ω | β * optValue f U κ - (κ : ℝ) * ε ≤ f (alg ω)}

/-- Characterization of `IsPACApprox` without `@[simp]` unfolding. -/
theorem isPACApprox_iff {α Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Finset α → ℝ) (U : Finset α) (κ : ℕ) (alg : Ω → Finset α) (β ε δ : ℝ) :
    IsPACApprox μ f U κ alg β ε δ ↔
      (∀ ω, alg ω ⊆ U ∧ (alg ω).card ≤ κ) ∧
        1 - δ ≤ μ.real {ω | β * optValue f U κ - (κ : ℝ) * ε ≤ f (alg ω)} :=
  Iff.rfl

/-- An `(ε, δ)`-PAC `β`-approximation algorithm achieves `f (alg ω) ≥ β * f X - κ * ε` with
probability at least `1 - δ` against every feasible set `X ⊆ U` (`X.card ≤ κ`) when `0 ≤ β`. -/
theorem IsPACApprox.prob_ge_of_feasible {α Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Finset α → ℝ} {U : Finset α} {κ : ℕ}
    {alg : Ω → Finset α} {β ε δ : ℝ} (hβ : 0 ≤ β)
    (hpac : IsPACApprox μ f U κ alg β ε δ) {X : Finset α} (hXU : X ⊆ U) (hXκ : X.card ≤ κ) :
    1 - δ ≤ μ.real {ω | β * f X - (κ : ℝ) * ε ≤ f (alg ω)} := by
  refine hpac.2.trans (measureReal_mono ?_ (measure_ne_top μ _))
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hopt : f X ≤ optValue f U κ := le_optValue hXU hXκ
  have hmul : β * f X ≤ β * optValue f U κ := mul_le_mul_of_nonneg_left hopt hβ
  linarith

/-! ## Threshold schedule and round-count bounds -/

/-- Exact number of outer threshold rounds `⌈log (κ / α) / (-log (1 - α))⌉` needed for the
geometric factor `(1 - α)^L` to drop to at most `α / κ`. -/
noncomputable def thresholdRounds (κ : ℕ) (α : ℝ) : ℕ :=
  Nat.ceil (Real.log ((κ : ℝ) / α) / (-Real.log (1 - α)))

/-- Threshold value at outer round `r : ℕ`: `w_r = (1 - α)^(r + 1) * max d 0`. -/
noncomputable def thresholdAt (d α : ℝ) (r : ℕ) : ℝ :=
  (1 - α) ^ (r + 1) * max d 0

/-- Measurability of `thresholdAt` in the estimated singleton maximum `d`. -/
@[fun_prop]
theorem measurable_thresholdAt {Ω : Type*} [MeasurableSpace Ω] {d : Ω → ℝ}
    (hd : Measurable d) (α : ℝ) (r : ℕ) :
    Measurable (fun ω ↦ thresholdAt (d ω) α r) :=
  measurable_const.mul (hd.max measurable_const)

/-- For `κ ≥ 1` and `α ∈ (0, 1)`, at least one threshold round is executed. -/
theorem one_le_thresholdRounds {κ : ℕ} {α : ℝ} (hκ : 0 < κ) (hα0 : 0 < α) (hα1 : α < 1) :
    1 ≤ thresholdRounds κ α := by
  have hκ1 : (1 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ
  have hdiv_gt : 1 < (κ : ℝ) / α := by rw [one_lt_div hα0]; linarith
  have hlog_pos : 0 < Real.log ((κ : ℝ) / α) := Real.log_pos hdiv_gt
  have hden_pos : 0 < -Real.log (1 - α) := by
    have hlt : Real.log (1 - α) < 0 := Real.log_neg (by linarith) (by linarith)
    linarith
  have hquot_pos : 0 < Real.log ((κ : ℝ) / α) / (-Real.log (1 - α)) := div_pos hlog_pos hden_pos
  exact Nat.ceil_pos.mpr hquot_pos

/-- After `L = thresholdRounds κ α` rounds, `(1 - α)^L ≤ α / κ`. -/
theorem one_sub_pow_thresholdRounds_le {κ : ℕ} {α : ℝ} (hκ : 0 < κ) (hα0 : 0 < α) (hα1 : α < 1) :
    (1 - α) ^ thresholdRounds κ α ≤ α / (κ : ℝ) := by
  have h1α : 0 < 1 - α := by linarith
  have hden_pos : 0 < -Real.log (1 - α) := by
    have hlt : Real.log (1 - α) < 0 := Real.log_neg h1α (by linarith)
    linarith
  have hceil : Real.log ((κ : ℝ) / α) / (-Real.log (1 - α)) ≤ (thresholdRounds κ α : ℝ) :=
    Nat.le_ceil _
  have hmul : Real.log ((κ : ℝ) / α) ≤ (thresholdRounds κ α : ℝ) * (-Real.log (1 - α)) :=
    (div_le_iff₀ hden_pos).mp hceil
  have hlog_le : Real.log ((1 - α) ^ thresholdRounds κ α) ≤ Real.log (α / (κ : ℝ)) := by
    rw [Real.log_pow, Real.log_div hα0.ne' (Nat.cast_pos.mpr hκ).ne']
    have hlog_inv : Real.log ((κ : ℝ) / α) = Real.log (κ : ℝ) - Real.log α :=
      Real.log_div (Nat.cast_pos.mpr hκ).ne' hα0.ne'
    linarith
  have hpos_lhs : 0 < (1 - α) ^ thresholdRounds κ α := pow_pos h1α _
  have hpos_rhs : 0 < α / (κ : ℝ) := div_pos hα0 (Nat.cast_pos.mpr hκ)
  rw [← Real.exp_log hpos_lhs, ← Real.exp_log hpos_rhs]
  exact Real.exp_le_exp.mpr hlog_le

/-- For all `κ ≥ 1` and `α ∈ (0, 1)`, `thresholdRounds κ α ≤ ⌈hAlpha κ α⌉`. -/
theorem thresholdRounds_le_ceil_hAlpha {κ : ℕ} {α : ℝ} (hκ : 0 < κ) (hα0 : 0 < α) (hα1 : α < 1) :
    thresholdRounds κ α ≤ Nat.ceil (hAlpha κ α) := by
  have hneg_ge : α ≤ -Real.log (1 - α) := by
    have h := Real.log_le_sub_one_of_pos (show 0 < 1 - α by linarith)
    linarith
  exact Nat.ceil_mono (log_div_le_hAlpha hκ hα0 hα1 hneg_ge)

/-- Whenever `κ / α ≥ exp 3`, the exact outer-iteration count satisfies
`(thresholdRounds κ α : ℝ) ≤ hAlpha κ α`. -/
theorem thresholdRounds_le_hAlpha_of_exp_three_le {κ : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hexp : Real.exp 3 ≤ (κ : ℝ) / α) :
    (thresholdRounds κ α : ℝ) ≤ hAlpha κ α := by
  have h1α : 0 < 1 - α := by linarith
  have hlog1α : α + α ^ 2 / 2 ≤ -Real.log (1 - α) := by
    -- `g(t) = (1 - t) * exp (t + t^2 / 2)` satisfies `g'(t) = -t^2 * exp(...) ≤ 0` on `[0, 1]`.
    have hanti : AntitoneOn (fun t : ℝ ↦ (1 - t) * Real.exp (t + t ^ 2 / 2)) (Set.Icc 0 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) ?_ ?_ ?_
      · fun_prop
      · intro t _
        exact (((differentiableAt_const 1).sub differentiableAt_id).mul
          ((differentiableAt_id.add
            ((differentiableAt_id.pow 2).div_const 2)).exp)).differentiableWithinAt
      · intro t _
        have hd1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
          have h := (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
          simpa only [zero_sub, id_eq] using h
        have hd2 : HasDerivAt (fun s : ℝ ↦ s + s ^ 2 / 2) (1 + t) t := by
          have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
            have h := (hasDerivAt_pow 2 t).div_const (2 : ℝ)
            convert h using 1
            ring
          exact (hasDerivAt_id t).add hp
        have hd : HasDerivAt (fun s : ℝ ↦ (1 - s) * Real.exp (s + s ^ 2 / 2))
            ((-1) * Real.exp (t + t ^ 2 / 2) + (1 - t) * (Real.exp (t + t ^ 2 / 2) * (1 + t))) t :=
          hd1.mul (hd2.exp)
        rw [hd.deriv]
        have hfac : (-1) * Real.exp (t + t ^ 2 / 2) +
            (1 - t) * (Real.exp (t + t ^ 2 / 2) * (1 + t)) =
            -(t ^ 2 * Real.exp (t + t ^ 2 / 2)) := by ring
        rw [hfac]
        exact neg_nonpos.mpr (by positivity)
    have hle1 : (1 - α) * Real.exp (α + α ^ 2 / 2) ≤ 1 := by
      have h := hanti (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
        ⟨hα0.le, hα1.le⟩ hα0.le
      simpa using h
    have hlog := Real.log_le_log (by positivity) hle1
    rw [Real.log_mul h1α.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_one] at hlog
    linarith
  have hden_pos : 0 < -Real.log (1 - α) := by linarith [sq_nonneg α]
  have hlog_ge3 : 3 ≤ Real.log ((κ : ℝ) / α) := by
    have h := Real.log_le_log (Real.exp_pos 3) hexp
    rwa [Real.log_exp] at h
  have hgap : 1 / 3 ≤ 1 / α - 1 / (-Real.log (1 - α)) := by
    have h1 : 1 / (-Real.log (1 - α)) ≤ 1 / (α + α ^ 2 / 2) :=
      one_div_le_one_div_of_le (by positivity) hlog1α
    have h2 : 1 / α - 1 / (α + α ^ 2 / 2) = 1 / (2 + α) := by
      field_simp
      ring
    have h3 : 1 / (3 : ℝ) ≤ 1 / (2 + α) := one_div_le_one_div_of_le (by linarith) (by linarith)
    linarith
  have hceil_lt : (thresholdRounds κ α : ℝ) <
      Real.log ((κ : ℝ) / α) / (-Real.log (1 - α)) + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (by linarith) hden_pos.le)
  exact hceil_lt.le.trans (log_div_add_one_le_hAlpha hlog_ge3 hgap)

/-! ## Generic slot-indexed Threshold Greedy engine and approximation theorem -/

/-- Single step `k` of threshold greedy over a nonempty ground list `elems`: at round
`r = k / elems.length` and element index `j = k % elems.length`, inserts `elems[j]` into `S`
whenever `S.card < κ`, `elems[j] ∉ S`, and `decide r j S = true`. -/
def tgStep {α : Type*} [DecidableEq α] (elems : List α) (hn : 0 < elems.length) (κ : ℕ)
    (decide : ℕ → ℕ → Finset α → Bool) (k : ℕ) (S : Finset α) : Finset α :=
  let r := k / elems.length
  let j := k % elems.length
  let u := elems[j]'(Nat.mod_lt k hn)
  if S.card < κ ∧ u ∉ S ∧ decide r j S then insert u S else S

/-- Solution set maintained by threshold greedy after `k` element-evaluation steps. -/
def tgState {α : Type*} [DecidableEq α] (elems : List α) (hn : 0 < elems.length) (κ : ℕ)
    (decide : ℕ → ℕ → Finset α → Bool) : ℕ → Finset α
  | 0 => ∅
  | k + 1 => tgStep elems hn κ decide k (tgState elems hn κ decide k)

/-- Final solution set returned after `L` full threshold passes over `elems`. -/
def noisyThresholdGreedy {α : Type*} [DecidableEq α] (elems : List α) (hn : 0 < elems.length)
    (κ L : ℕ) (decide : ℕ → ℕ → Finset α → Bool) : Finset α :=
  tgState elems hn κ decide (L * elems.length)

/-- A list of positive length converts to a nonempty `Finset`. -/
theorem toFinset_nonempty_of_length_pos {α : Type*} [DecidableEq α] {elems : List α}
    (hn : 0 < elems.length) : elems.toFinset.Nonempty :=
  ⟨elems[0]'hn, List.mem_toFinset.mpr (List.getElem_mem hn)⟩

@[simp]
theorem tgState_zero {α : Type*} [DecidableEq α] (elems : List α) (hn : 0 < elems.length)
    (κ : ℕ) (decide : ℕ → ℕ → Finset α → Bool) :
    tgState elems hn κ decide 0 = ∅ := by
  simp only [tgState]

/-- One-step recurrence for `tgState`. -/
theorem tgState_succ {α : Type*} [DecidableEq α] (elems : List α) (hn : 0 < elems.length)
    (κ : ℕ) (decide : ℕ → ℕ → Finset α → Bool) (k : ℕ) :
    tgState elems hn κ decide (k + 1) =
      if (tgState elems hn κ decide k).card < κ ∧
          elems[k % elems.length]'(Nat.mod_lt k hn) ∉ tgState elems hn κ decide k ∧
          decide (k / elems.length) (k % elems.length) (tgState elems hn κ decide k) = true then
        insert (elems[k % elems.length]'(Nat.mod_lt k hn)) (tgState elems hn κ decide k)
      else tgState elems hn κ decide k := by
  simp only [tgState, tgStep]

/-- `noisyThresholdGreedy` equals `tgState` after `L * elems.length` steps. -/
theorem noisyThresholdGreedy_eq_tgState {α : Type*} [DecidableEq α] (elems : List α)
    (hn : 0 < elems.length) (κ L : ℕ) (decide : ℕ → ℕ → Finset α → Bool) :
    noisyThresholdGreedy elems hn κ L decide = tgState elems hn κ decide (L * elems.length) := by
  simp only [noisyThresholdGreedy]

/-- Exact noiseless `Threshold Greedy` (`TG`, Badanidiyuru–Vondrák 2014, `main.tex:161`) as the
`ε = 0` specialization of `noisyThresholdGreedy`. -/
noncomputable def exactThresholdGreedy {α : Type*} [DecidableEq α] (f : Finset α → ℝ)
    (elems : List α) (hn : 0 < elems.length) (κ : ℕ) (αp : ℝ) : Finset α :=
  let hU : elems.toFinset.Nonempty := toFinset_nonempty_of_length_pos hn
  let m := elems.toFinset.sup' hU (fun s ↦ f {s})
  noisyThresholdGreedy elems hn κ (thresholdRounds κ αp) fun r j S ↦
    if hj : j < elems.length then
      decide (thresholdAt m αp r ≤ marginalGain f S (elems[j]'hj))
    else false

theorem tgState_step_subset {α : Type*} [DecidableEq α] (elems : List α) (hn : 0 < elems.length)
    (κ : ℕ) (decide : ℕ → ℕ → Finset α → Bool) (k : ℕ) :
    tgState elems hn κ decide k ⊆ tgState elems hn κ decide (k + 1) := by
  simp only [tgState, tgStep]
  split_ifs
  · exact Finset.subset_insert _ _
  · exact Finset.Subset.refl _

/-- `tgState` is monotone in the step index `k`. -/
theorem tgState_mono {α : Type*} [DecidableEq α] (elems : List α) (hn : 0 < elems.length)
    (κ : ℕ) (decide : ℕ → ℕ → Finset α → Bool) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    tgState elems hn κ decide k₁ ⊆ tgState elems hn κ decide k₂ := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact ih.trans (tgState_step_subset elems hn κ decide _)

/-- Every intermediate solution `tgState ... k` is a subset of `elems.toFinset`. -/
theorem tgState_subset_toFinset {α : Type*} [DecidableEq α] (elems : List α) (hn : 0 < elems.length)
    (κ : ℕ) (decide : ℕ → ℕ → Finset α → Bool) (k : ℕ) :
    tgState elems hn κ decide k ⊆ elems.toFinset := by
  induction k with
  | zero => exact Finset.empty_subset _
  | succ k ih =>
    simp only [tgState, tgStep]
    split_ifs
    · exact Finset.insert_subset (List.mem_toFinset.mpr (List.getElem_mem _)) ih
    · exact ih

/-- Every intermediate solution `tgState ... k` respects the cardinality constraint `≤ κ`. -/
theorem card_tgState_le {α : Type*} [DecidableEq α] (elems : List α) (hn : 0 < elems.length)
    (κ : ℕ) (decide : ℕ → ℕ → Finset α → Bool) (k : ℕ) :
    (tgState elems hn κ decide k).card ≤ κ := by
  induction k with
  | zero => simp [tgState]
  | succ k ih =>
    simp only [tgState, tgStep]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem h.2.1]
      exact h.1
    · exact ih

/-- `noisyThresholdGreedy` always returns a subset of `elems.toFinset`. -/
theorem noisyThresholdGreedy_subset {α : Type*} [DecidableEq α] (elems : List α)
    (hn : 0 < elems.length) (κ L : ℕ) (decide : ℕ → ℕ → Finset α → Bool) :
    noisyThresholdGreedy elems hn κ L decide ⊆ elems.toFinset :=
  tgState_subset_toFinset elems hn κ decide _

/-- `noisyThresholdGreedy` always satisfies the cardinality budget `≤ κ`. -/
theorem card_noisyThresholdGreedy_le {α : Type*} [DecidableEq α] (elems : List α)
    (hn : 0 < elems.length) (κ L : ℕ) (decide : ℕ → ℕ → Finset α → Bool) :
    (noisyThresholdGreedy elems hn κ L decide).card ≤ κ :=
  card_tgState_le elems hn κ decide _

/-- Key exponential convexity inequality: `exp (α - 1) ≤ exp (-1) + α` for `0 ≤ α ≤ 1`. -/
private lemma exp_sub_one_le_exp_neg_one_add {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    Real.exp (α - 1) ≤ Real.exp (-1) + α := by
  have hconv := convexOn_exp.2 (Set.mem_univ (-1 : ℝ)) (Set.mem_univ (0 : ℝ))
    (show 0 ≤ 1 - α by linarith) hα0 (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at hconv
  have harg : (1 - α) * (-1) = α - 1 := by ring
  rw [harg] at hconv
  have hpos : 0 ≤ α * Real.exp (-1) := mul_nonneg hα0 (Real.exp_pos (-1)).le
  linarith

/-- Round upper bound invariant: at any step `k ≤ L * n` where `S_k.card < κ`, every element
`x ∈ U \ S_k` has marginal gain bounded above by the previous round's threshold plus `ε`
(and by `max d 0 + ε` in round `0`). -/
private lemma marginalGain_le_prev_threshold {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hmono : Monotone f) (hf0 : 0 ≤ f ∅)
    {elems : List α} (hn : 0 < elems.length) {κ L : ℕ} {d αp ε : ℝ}
    {decide : ℕ → ℕ → Finset α → Bool}
    (hd_low : ∀ x ∈ elems.toFinset, f {x} - ε ≤ d)
    (hfalse : ∀ (r : ℕ), r < L → ∀ (j : ℕ) (hj : j < elems.length),
      let k := r * elems.length + j
      let S := tgState elems hn κ decide k
      S.card < κ → elems[j]'hj ∉ S → decide r j S = false →
      marginalGain f S (elems[j]'hj) ≤ thresholdAt d αp r + ε)
    {k : ℕ} (hk : k ≤ L * elems.length)
    (hcard : (tgState elems hn κ decide k).card < κ)
    {x : α} (hxU : x ∈ elems.toFinset) (hxS : x ∉ tgState elems hn κ decide k) :
    marginalGain f (tgState elems hn κ decide k) x ≤
      (1 - αp) ^ (k / elems.length) * max d 0 + ε := by
  cases hr : k / elems.length with
  | zero =>
    simp only [pow_zero, one_mul]
    have hgain : marginalGain f (tgState elems hn κ decide k) x ≤ marginalGain f ∅ x :=
      hf.marginalGain_le_of_monotone hmono x (Finset.empty_subset _)
    have hfx : marginalGain f ∅ x ≤ f {x} := by
      have : f (insert x ∅) = f {x} := rfl
      simp only [marginalGain, this]
      linarith
    have hdx : f {x} - ε ≤ d := hd_low x hxU
    have hdmax : d ≤ max d 0 := le_max_left d 0
    linarith
  | succ r' =>
    have hr'_lt : r' < L := by
      have hmul : (r' + 1) * elems.length ≤ k := by
        have := Nat.div_mul_le_self k elems.length
        rwa [hr] at this
      have hle : (r' + 1) * elems.length ≤ L * elems.length := hmul.trans hk
      have hle' : r' + 1 ≤ L := Nat.le_of_mul_le_mul_right hle hn
      omega
    obtain ⟨j, hj, hxj⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hxU)
    let k' := r' * elems.length + j
    have hk'_lt : k' < k := by
      have hmul : (r' + 1) * elems.length ≤ k := by
        have := Nat.div_mul_le_self k elems.length
        rwa [hr] at this
      have hlt1 : r' * elems.length + j < r' * elems.length + elems.length :=
        Nat.add_lt_add_left hj _
      have heq : r' * elems.length + elems.length = (r' + 1) * elems.length := by ring
      omega
    have hsub : tgState elems hn κ decide k' ⊆ tgState elems hn κ decide k :=
      tgState_mono elems hn κ decide hk'_lt.le
    have hsub_succ : tgState elems hn κ decide (k' + 1) ⊆ tgState elems hn κ decide k :=
      tgState_mono elems hn κ decide hk'_lt
    have hcard' : (tgState elems hn κ decide k').card < κ :=
      lt_of_le_of_lt (Finset.card_le_card hsub) hcard
    have hxS' : elems[j]'hj ∉ tgState elems hn κ decide k' := by
      rw [hxj]; exact fun hm ↦ hxS (hsub hm)
    have hdec_false : decide r' j (tgState elems hn κ decide k') = false := by
      by_contra hne
      have htrue : decide r' j (tgState elems hn κ decide k') = true := by
        cases hval : decide r' j (tgState elems hn κ decide k')
        · exact absurd hval hne
        · rfl
      have hk'_div : k' / elems.length = r' := by
        change (r' * elems.length + j) / elems.length = r'
        rw [mul_comm r' elems.length, Nat.mul_add_div hn, Nat.div_eq_of_lt hj, add_zero]
      have hk'_mod : k' % elems.length = j := by
        change (r' * elems.length + j) % elems.length = j
        rw [mul_comm r' elems.length, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
      have hstep_eq : tgState elems hn κ decide (k' + 1) =
          insert (elems[j]'hj) (tgState elems hn κ decide k') := by
        rw [tgState_succ]
        simp only [hk'_div, hk'_mod, hcard', hxS', htrue, not_false_eq_true, and_self, ↓reduceIte]
      have hmem_succ : x ∈ tgState elems hn κ decide (k' + 1) := by
        rw [hstep_eq, ← hxj]
        exact Finset.mem_insert_self _ _
      exact hxS (hsub_succ hmem_succ)
    have hbound := hfalse r' hr'_lt j hj hcard' hxS' hdec_false
    have hmono_g : marginalGain f (tgState elems hn κ decide k) x ≤
        marginalGain f (tgState elems hn κ decide k') (elems[j]'hj) := by
      rw [hxj]
      exact hf.marginalGain_le_of_monotone hmono x hsub
    simpa only [thresholdAt] using hmono_g.trans hbound

/-- Inductive residual contraction over all steps `k ≤ L * n` of `noisyThresholdGreedy`. -/
private lemma noisyThresholdGreedy_residual_ind {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hmono : Monotone f) (hf0 : 0 ≤ f ∅)
    {elems : List α} (hn : 0 < elems.length) {κ L : ℕ} (hκ : 0 < κ) {d αp ε : ℝ}
    (hα0 : 0 < αp) (hα1 : αp < 1) (hε : 0 ≤ ε)
    {decide : ℕ → ℕ → Finset α → Bool}
    (hd_low : ∀ x ∈ elems.toFinset, f {x} - ε ≤ d)
    (htrue : ∀ (r : ℕ), r < L → ∀ (j : ℕ) (hj : j < elems.length),
      let k := r * elems.length + j
      let S := tgState elems hn κ decide k
      S.card < κ → elems[j]'hj ∉ S → decide r j S = true →
      thresholdAt d αp r - ε ≤ marginalGain f S (elems[j]'hj))
    (hfalse : ∀ (r : ℕ), r < L → ∀ (j : ℕ) (hj : j < elems.length),
      let k := r * elems.length + j
      let S := tgState elems hn κ decide k
      S.card < κ → elems[j]'hj ∉ S → decide r j S = false →
      marginalGain f S (elems[j]'hj) ≤ thresholdAt d αp r + ε)
    {OPT : Finset α} (hOPT_sub : OPT ⊆ elems.toFinset) (hOPT_card : OPT.card ≤ κ) :
    ∀ k ≤ L * elems.length,
      f OPT - f (tgState elems hn κ decide k) ≤
        (1 - (1 - αp) / (κ : ℝ)) ^ (tgState elems hn κ decide k).card * (f OPT - f ∅) +
          2 * ε * ((tgState elems hn κ decide k).card : ℝ) := by
  set γ : ℝ := (1 - αp) / (κ : ℝ)
  have hκR : (0 : ℝ) < (κ : ℝ) := Nat.cast_pos.mpr hκ
  have hκ1 : (1 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ
  have hγ0 : 0 ≤ γ := div_nonneg (by linarith) hκR.le
  have hγ1 : γ ≤ 1 := (div_le_one hκR).mpr (by linarith)
  intro k
  induction k with
  | zero =>
    intro _
    simp [tgState]
  | succ k ih =>
    intro hk_le
    have hk_lt : k < L * elems.length := hk_le
    have ih' := ih (Nat.le_of_lt hk_lt)
    set S := tgState elems hn κ decide k
    have hj : k % elems.length < elems.length := Nat.mod_lt k hn
    have hr : k / elems.length < L := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hk_eq : (k / elems.length) * elems.length + k % elems.length = k := by
      rw [mul_comm]
      exact Nat.div_add_mod k elems.length
    by_cases hcond : S.card < κ ∧ elems[k % elems.length]'hj ∉ S ∧
        decide (k / elems.length) (k % elems.length) S = true
    · rcases hcond with ⟨hcard, huS, hdec⟩
      have hS_succ : tgState elems hn κ decide (k + 1) = insert (elems[k % elems.length]'hj) S := by
        rw [tgState_succ]
        simp only [S, hcard, huS, hdec, not_false_eq_true, and_self, ↓reduceIte]
      have hcard_succ : (tgState elems hn κ decide (k + 1)).card = S.card + 1 := by
        rw [hS_succ, Finset.card_insert_of_notMem huS]
      have hgain_low : thresholdAt d αp (k / elems.length) - ε ≤
          marginalGain f S (elems[k % elems.length]'hj) := by
        have h := htrue (k / elems.length) hr (k % elems.length) hj
        dsimp only at h
        rw [hk_eq] at h
        exact h hcard huS hdec
      have hbound_opt : f OPT - f S ≤
          (κ : ℝ) * ((1 - αp) ^ (k / elems.length) * max d 0 + ε) := by
        calc
          f OPT - f S ≤ ∑ x ∈ OPT \ S, marginalGain f S x :=
            hf.sub_le_sum_marginalGain_of_monotone hmono S OPT
          _ ≤ ∑ _x ∈ OPT \ S, ((1 - αp) ^ (k / elems.length) * max d 0 + ε) := by
            refine Finset.sum_le_sum fun x hx ↦ ?_
            obtain ⟨hxOPT, hxS⟩ := Finset.mem_sdiff.mp hx
            exact marginalGain_le_prev_threshold hf hmono hf0 hn hd_low hfalse
              (Nat.le_of_lt hk_lt) hcard (hOPT_sub hxOPT) hxS
          _ = ((OPT \ S).card : ℝ) * ((1 - αp) ^ (k / elems.length) * max d 0 + ε) := by
            rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (κ : ℝ) * ((1 - αp) ^ (k / elems.length) * max d 0 + ε) := by
            have hnonneg : 0 ≤ (1 - αp) ^ (k / elems.length) * max d 0 + ε := by
              have : 0 ≤ (1 - αp) ^ (k / elems.length) := pow_nonneg (by linarith) _
              have : 0 ≤ max d 0 := le_max_right d 0
              nlinarith
            gcongr
            exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans hOPT_card
      have hstep_gain : γ * (f OPT - f S) - 2 * ε ≤
          marginalGain f S (elems[k % elems.length]'hj) := by
        have h1 : (1 - αp) * ((f OPT - f S) / (κ : ℝ)) ≤
            (1 - αp) * ((1 - αp) ^ (k / elems.length) * max d 0 + ε) := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          exact (div_le_iff₀ hκR).mpr (by linarith)
        have h2 : (1 - αp) * ((1 - αp) ^ (k / elems.length) * max d 0 + ε) =
            thresholdAt d αp (k / elems.length) + (1 - αp) * ε := by
          simp only [thresholdAt, pow_succ']
          ring
        have h3 : (1 - αp) * ((f OPT - f S) / (κ : ℝ)) = γ * (f OPT - f S) := by
          simp only [γ]; ring
        have h4 : (1 - αp) * ε ≤ ε := by nlinarith
        linarith
      have hstep_res : f OPT - f (tgState elems hn κ decide (k + 1)) ≤
          (1 - γ) * (f OPT - f S) + 2 * ε := by
        have hdiff : f (tgState elems hn κ decide (k + 1)) - f S =
            marginalGain f S (elems[k % elems.length]'hj) := by
          rw [hS_succ, marginalGain]
        linarith
      rw [hcard_succ]
      have hmul := mul_le_mul_of_nonneg_left ih' (show 0 ≤ 1 - γ by linarith)
      have hlin : (1 - γ) * ((1 - γ) ^ S.card * (f OPT - f ∅) + 2 * ε * (S.card : ℝ)) + 2 * ε ≤
          (1 - γ) ^ (S.card + 1) * (f OPT - f ∅) + 2 * ε * ((S.card + 1 : ℕ) : ℝ) := by
        rw [pow_succ']
        push_cast
        have h1 : (1 - γ) * (2 * ε * (S.card : ℝ)) ≤ 2 * ε * (S.card : ℝ) := by
          have : 0 ≤ 2 * ε * (S.card : ℝ) := by positivity
          nlinarith
        linarith
      exact hstep_res.trans (by linarith)
    · have hS_eq : tgState elems hn κ decide (k + 1) = S := by
        change (if S.card < κ ∧ elems[k % elems.length]'hj ∉ S ∧
            decide (k / elems.length) (k % elems.length) S = true
          then insert (elems[k % elems.length]'hj) S else S) = S
        simp only [hcond, ↓reduceIte]
      rwa [hS_eq]

/-- **Deterministic Approximation Theorem for Noisy Threshold Greedy (`CTG` / `EPS-AP`)**:
For any monotone nonnegative submodular function `f : Finset α → ℝ`, nonempty ground list `elems`,
budget `κ ≥ 1`, accuracy `α ∈ (0, 1)`, and additive error `ε ≥ 0`, if:
1. the singleton maximum estimate `d` satisfies `m - ε ≤ d ≤ m + ε` where
   `m = max_{s ∈ U} f {s}`, and
2. every threshold decision during the `L = thresholdRounds κ α` passes satisfies
   `decide = true ⇒ Δf(S, u) ≥ w_r - ε` and `decide = false ⇒ Δf(S, u) ≤ w_r + ε`,

then the returned set `S` satisfies
`(1 - Real.exp (-1) - α) * optValue f U κ - 2 * κ * ε ≤ f S`. -/
theorem noisyThresholdGreedy_approx {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hmono : Monotone f) (hf0 : 0 ≤ f ∅)
    {elems : List α} (hn : 0 < elems.length) {κ : ℕ} (hκ : 0 < κ) {d αp ε : ℝ}
    (hα0 : 0 < αp) (hα1 : αp < 1) (hε : 0 ≤ ε)
    {decide : ℕ → ℕ → Finset α → Bool}
    (hd_low : ∀ x ∈ elems.toFinset, f {x} - ε ≤ d)
    (hd_high : d ≤ (elems.toFinset.sup'
      (toFinset_nonempty_of_length_pos hn) (fun s ↦ f {s})) + ε)
    (htrue : ∀ (r : ℕ), r < thresholdRounds κ αp → ∀ (j : ℕ) (hj : j < elems.length),
      let k := r * elems.length + j
      let S := tgState elems hn κ decide k
      S.card < κ → elems[j]'hj ∉ S → decide r j S = true →
      thresholdAt d αp r - ε ≤ marginalGain f S (elems[j]'hj))
    (hfalse : ∀ (r : ℕ), r < thresholdRounds κ αp → ∀ (j : ℕ) (hj : j < elems.length),
      let k := r * elems.length + j
      let S := tgState elems hn κ decide k
      S.card < κ → elems[j]'hj ∉ S → decide r j S = false →
      marginalGain f S (elems[j]'hj) ≤ thresholdAt d αp r + ε) :
    (1 - Real.exp (-1) - αp) * optValue f elems.toFinset κ - 2 * (κ : ℝ) * ε ≤
      f (noisyThresholdGreedy elems hn κ (thresholdRounds κ αp) decide) := by
  set U := elems.toFinset
  set L := thresholdRounds κ αp
  set Sfin := noisyThresholdGreedy elems hn κ L decide
  obtain ⟨OPT, hOPT_sub, hOPT_card, hOPT_eq⟩ := exists_opt_subset f U κ
  rw [← hOPT_eq]
  have hOPT_nonneg : 0 ≤ f OPT := nonneg_of_empty_nonneg_of_monotone hf0 hmono OPT
  have hcard_le : Sfin.card ≤ κ := card_noisyThresholdGreedy_le elems hn κ L decide
  rcases eq_or_lt_of_le hcard_le with hfull | hlt
  · -- Case A: budget exhausted (`Sfin.card = κ`)
    have hres := noisyThresholdGreedy_residual_ind hf hmono hf0 hn hκ hα0 hα1 hε hd_low htrue
      hfalse hOPT_sub hOPT_card (L * elems.length) le_rfl
    change f OPT - f Sfin ≤
      (1 - (1 - αp) / (κ : ℝ)) ^ Sfin.card * (f OPT - f ∅) + 2 * ε * (Sfin.card : ℝ) at hres
    rw [hfull] at hres
    have hκR : (0 : ℝ) < (κ : ℝ) := Nat.cast_pos.mpr hκ
    have hκ1 : (1 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ
    have hbase_nonneg : 0 ≤ 1 - (1 - αp) / (κ : ℝ) := by
      have : (1 - αp) / (κ : ℝ) ≤ 1 := (div_le_one hκR).mpr (by linarith)
      linarith
    have hpow_le : (1 - (1 - αp) / (κ : ℝ)) ^ κ ≤ Real.exp (αp - 1) := by
      calc
        (1 - (1 - αp) / (κ : ℝ)) ^ κ
            ≤ (Real.exp (-((1 - αp) / (κ : ℝ)))) ^ κ :=
              pow_le_pow_left₀ hbase_nonneg (Real.one_sub_le_exp_neg _) κ
        _ = Real.exp ((κ : ℝ) * (-((1 - αp) / (κ : ℝ)))) := (Real.exp_nat_mul _ κ).symm
        _ = Real.exp (αp - 1) := by
              congr 1
              field_simp
              ring
    have hexp_le : Real.exp (αp - 1) ≤ Real.exp (-1) + αp :=
      exp_sub_one_le_exp_neg_one_add hα0.le hα1.le
    have hcoef_le : (1 - (1 - αp) / (κ : ℝ)) ^ κ ≤ Real.exp (-1) + αp := hpow_le.trans hexp_le
    have hdrop : (1 - (1 - αp) / (κ : ℝ)) ^ κ * (f OPT - f ∅) ≤
        (Real.exp (-1) + αp) * f OPT := by
      calc
        (1 - (1 - αp) / (κ : ℝ)) ^ κ * (f OPT - f ∅)
            ≤ (1 - (1 - αp) / (κ : ℝ)) ^ κ * f OPT :=
              mul_le_mul_of_nonneg_left (sub_le_self _ hf0) (pow_nonneg hbase_nonneg κ)
        _ ≤ (Real.exp (-1) + αp) * f OPT :=
              mul_le_mul_of_nonneg_right hcoef_le hOPT_nonneg
    linarith
  · -- Case B: all `L` threshold passes completed with `Sfin.card < κ`
    have hU_ne : U.Nonempty := toFinset_nonempty_of_length_pos hn
    have hm_le_opt : U.sup' hU_ne (fun s ↦ f {s}) ≤ f OPT := by
      rw [hOPT_eq]
      exact Finset.sup'_le hU_ne _ fun s hs ↦ singleton_le_optValue hs hκ
    have hm_nonneg : 0 ≤ U.sup' hU_ne (fun s ↦ f {s}) := by
      obtain ⟨s₀, hs₀⟩ := hU_ne
      exact (nonneg_of_empty_nonneg_of_monotone hf0 hmono {s₀}).trans
        (Finset.le_sup' (f := fun s ↦ f {s}) hs₀)
    have hdmax_le : max d 0 ≤ f OPT + ε := by
      refine max_le ?_ (by linarith)
      linarith
    have hpow_le : (1 - αp) ^ L ≤ αp / (κ : ℝ) := one_sub_pow_thresholdRounds_le hκ hα0 hα1
    have hdiv_eq : (L * elems.length) / elems.length = L := Nat.mul_div_cancel L hn
    have hsum : f OPT - f Sfin ≤ (κ : ℝ) * ((1 - αp) ^ L * max d 0 + ε) := by
      calc
        f OPT - f Sfin ≤ ∑ x ∈ OPT \ Sfin, marginalGain f Sfin x :=
          hf.sub_le_sum_marginalGain_of_monotone hmono Sfin OPT
        _ ≤ ∑ _x ∈ OPT \ Sfin, ((1 - αp) ^ L * max d 0 + ε) := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          obtain ⟨hxOPT, hxS⟩ := Finset.mem_sdiff.mp hx
          have h := marginalGain_le_prev_threshold hf hmono hf0 hn hd_low hfalse
            le_rfl hlt (hOPT_sub hxOPT) hxS
          rwa [hdiv_eq] at h
        _ = ((OPT \ Sfin).card : ℝ) * ((1 - αp) ^ L * max d 0 + ε) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (κ : ℝ) * ((1 - αp) ^ L * max d 0 + ε) := by
          have hnonneg : 0 ≤ (1 - αp) ^ L * max d 0 + ε := by
            have : 0 ≤ (1 - αp) ^ L := pow_nonneg (by linarith) L
            have : 0 ≤ max d 0 := le_max_right d 0
            nlinarith
          gcongr
          exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans hOPT_card
    have hκR : (0 : ℝ) < (κ : ℝ) := Nat.cast_pos.mpr hκ
    have hκ1 : (1 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ
    have hκ_term : (κ : ℝ) * ((1 - αp) ^ L * max d 0) ≤ αp * (f OPT + ε) := by
      have h1 : (1 - αp) ^ L * max d 0 ≤ (αp / (κ : ℝ)) * (f OPT + ε) :=
        mul_le_mul hpow_le hdmax_le (le_max_right d 0) (div_nonneg hα0.le hκR.le)
      have h2 := mul_le_mul_of_nonneg_left h1 hκR.le
      have h3 : (κ : ℝ) * ((αp / (κ : ℝ)) * (f OPT + ε)) = αp * (f OPT + ε) := by
        field_simp
      linarith
    have hαε : αp * ε ≤ (κ : ℝ) * ε := by nlinarith
    have hexp_pos : 0 ≤ Real.exp (-1) * f OPT := mul_nonneg (Real.exp_pos (-1)).le hOPT_nonneg
    linarith

/-- **Badanidiyuru–Vondrák Deterministic `Threshold Greedy` (`TG`) Guarantee (`main.tex:161`)**:
With exact marginal-gain oracle (`ε = 0`), `exactThresholdGreedy` achieves a deterministic
`(1 - 1 / e - α)`-approximation to `optValue f elems.toFinset κ`. -/
theorem exactThresholdGreedy_approx {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hmono : Monotone f) (hf0 : 0 ≤ f ∅)
    {elems : List α} (hn : 0 < elems.length) {κ : ℕ} (hκ : 0 < κ) {αp : ℝ}
    (hα0 : 0 < αp) (hα1 : αp < 1) :
    (1 - Real.exp (-1) - αp) * optValue f elems.toFinset κ ≤
      f (exactThresholdGreedy f elems hn κ αp) := by
  have hU_ne : elems.toFinset.Nonempty := toFinset_nonempty_of_length_pos hn
  set m := elems.toFinset.sup' hU_ne (fun s ↦ f {s})
  have h := noisyThresholdGreedy_approx (d := m) (ε := 0) hf hmono hf0 hn hκ hα0 hα1 le_rfl
    (decide := fun r j S ↦
      if hj : j < elems.length then
        decide (thresholdAt m αp r ≤ marginalGain f S (elems[j]'hj))
      else false)
    (fun x hx ↦ by
      simp only [sub_zero]
      exact Finset.le_sup' (f := fun s ↦ f {s}) hx)
    (by simp [m])
    (fun r _ j hj _ _ hdec ↦ by
      simp only [hj, ↓reduceDIte, decide_eq_true_eq] at hdec
      linarith)
    (fun r _ j hj _ _ hdec ↦ by
      simp only [hj, ↓reduceDIte, decide_eq_false_iff_not, not_le] at hdec
      linarith)
  simpa [exactThresholdGreedy, m] using h

end Papers.arxiv_2312_00155
