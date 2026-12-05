module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi C. Huang, "Change of variable and
   discrete Hardy inequality", arXiv:2307.04971, https://arxiv.org/abs/2307.04971. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import TauCeti.Topology.Order.DecreasingRearrangement

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Discrete Change-of-Variable Estimates and Counting Functions

Formalization of Sections 1–2 of Yi C. Huang, *Change of variable and discrete Hardy inequality*
(`arXiv:2307.04971`), developing:

- Complex Cesàro means `cesaroMean` and their basic linearity and norm estimates;
- Counting sets `covPrefixSet m s` ($J_m(s) = [0, m/s) \cap \mathbb{N}_+$) and `covIndexSet m s`
  ($I_m(s) = [m/s, (m+1)/s) \cap \mathbb{N}_+$);
- Fiber decomposition for $\sum_{n \ge 1} \lVert a_{\lfloor n s \rfloor} \rVert$ and the general
  non-monotone $\ell^1$ bound $s \sum_{n \ge 1} \lVert a_{\lfloor n s \rfloor} \rVert \le
  s \lceil s^{-1} \rceil_+ \sum_{n \ge 0} \lVert a_n \rVert$;
- Two independent proofs of the discrete change-of-variable inequality under the repaired standing
  assumption that $n \mapsto \lVert a_n \rVert$ is antitone: Proof 1 via the counting function,
  Olivier's tail bound, and Abel transform (`discrete_change_of_variable_via_counting`), and Proof 2
  via the continuum change of variable on $(0, \infty)$ applied to $x \mapsto \lVert a_{\lfloor x
  \rfloor} \rVert$ (`discrete_change_of_variable_via_continuum`);
- Special cases ($s = 1$, $s = 0$ with $a_0 = 0$, and positive integers $s = k \ge 1$);
- Explicit counterexamples (`covCounterexampleSeq`) witnessing why antitonicity of $n \mapsto
  \lVert a_n \rVert$ is strictly required for both `fact:cov` and the Section 2 rearrangement claim.

## Main declarations

- `Papers.«arxiv-2307.04971».cesaroMean`, `Papers.«arxiv-2307.04971».norm_cesaroMean_le`: Cesàro
  means and triangle-inequality norm bound.
- `Papers.«arxiv-2307.04971».covPrefixSet`, `Papers.«arxiv-2307.04971».covIndexSet`: counting sets
  $J_m(s)$ and $I_m(s)$ with membership, monotonicity, difference, and cardinality bounds.
- `Papers.«arxiv-2307.04971».tsum_norm_floor_mul_eq_tsum_card_covIndexSet`,
  `Papers.«arxiv-2307.04971».discrete_change_of_variable_ceil_bound`: fiber decomposition and
  unconditional $\ell^1$ ceiling bound.
- `Papers.«arxiv-2307.04971».discrete_change_of_variable_via_counting`,
  `Papers.«arxiv-2307.04971».discrete_change_of_variable_via_continuum`: repaired discrete
  change-of-variable inequality proved via counting + Abel transform and via continuum scaling.
- `Papers.«arxiv-2307.04971».fact_cov_counterexample_rational`,
  `Papers.«arxiv-2307.04971».fact_cov_counterexample_irrational`,
  `Papers.«arxiv-2307.04971».fact_cov_counterexample_two`,
  `Papers.«arxiv-2307.04971».rearrangement_reduction_cov_counterexample`: counterexamples showing
  the necessity of antitonicity in `fact:cov` and refuting the unweighted rearrangement reduction.

## Source correspondence

`Hua-DiscHardyCount.ltx` (`arXiv:2307.04971`), Sections 1–2:

- Section 1 (`\label{eqn:dhi}` setup): `cesaroMean`, `norm_cesaroMean_le`.
- Section 1 (`\label{fact:cov}`, `\label{eqn:cov}` — repaired with antitonicity):
  `discrete_change_of_variable_via_counting`, `discrete_change_of_variable_via_continuum`,
  `discrete_change_of_variable_one`, `discrete_change_of_variable_one_eq_of_zero`,
  `discrete_change_of_variable_zero_of_zero`, `discrete_change_of_variable_nat_of_antitone`.
- Section 1 (`\label{eqn:covcont}`): `continuum_change_of_variable`.
- Section 2 (Proof 1): `covPrefixSet`, `covIndexSet`,
  `tsum_norm_floor_mul_eq_tsum_card_covIndexSet`, `sum_abel_covPrefixSet`,
  `sum_abel_antitone_id`, `tendsto_mul_norm_zero_of_antitone_memℓp_one`,
  `tsum_card_covIndexSet_mul_eq_abel`, `tsum_antitone_norm_eq_abel`,
  `tsum_card_covPrefixSet_mul_diff_lt`, `discrete_change_of_variable_via_counting`.
- Section 2 (Proof 2): `integrableOn_norm_floor_Ioi`, `integral_norm_floor_Ioi_eq_tsum`,
  `discrete_change_of_variable_via_continuum`.

See `README.md` (`## Formalization Notes`) for details on the omitted antitonicity hypothesis in
the discrete change-of-variable estimate and the Section 2 rearrangement counterexample.
-/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal

namespace Papers.arxiv_2307_04971

/-! ### Cesàro means -/

section CesaroMean

/-- The `n`-th Cesàro mean `(n + 1)⁻¹ ∑_{k = 0}^n a k` of a complex sequence `a : ℕ → ℂ`. -/
noncomputable def cesaroMean (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  ((n + 1 : ℕ) : ℂ)⁻¹ * ∑ k ∈ Finset.range (n + 1), a k

/-- Definitional unfolding of `cesaroMean`. -/
theorem cesaroMean_def (a : ℕ → ℂ) (n : ℕ) :
    cesaroMean a n = ((n + 1 : ℕ) : ℂ)⁻¹ * ∑ k ∈ Finset.range (n + 1), a k :=
  rfl

/-- Simp-normal evaluation formula for `cesaroMean`. -/
@[simp, grind =]
theorem cesaroMean_apply (a : ℕ → ℂ) (n : ℕ) :
    cesaroMean a n = ((n : ℂ) + 1)⁻¹ * ∑ k ∈ Finset.range (n + 1), a k := by
  simp [cesaroMean_def]

/-- The Cesàro mean of the zero sequence vanishes identically. -/
@[simp high]
theorem cesaroMean_zero (n : ℕ) : cesaroMean 0 n = 0 := by
  simp

/-- Additivity of `cesaroMean` in the input sequence. -/
theorem cesaroMean_add (a b : ℕ → ℂ) (n : ℕ) :
    cesaroMean (a + b) n = cesaroMean a n + cesaroMean b n := by
  simp only [cesaroMean_apply, Pi.add_apply, Finset.sum_add_distrib, mul_add]

/-- Complex scalar homogeneity of `cesaroMean`. -/
theorem cesaroMean_smul (c : ℂ) (a : ℕ → ℂ) (n : ℕ) :
    cesaroMean (c • a) n = c * cesaroMean a n := by
  simp only [cesaroMean_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

/-- Triangle-inequality upper bound on `‖cesaroMean a n‖`. -/
theorem norm_cesaroMean_le (a : ℕ → ℂ) (n : ℕ) :
    ‖cesaroMean a n‖ ≤ (∑ k ∈ Finset.range (n + 1), ‖a k‖) / ((n + 1 : ℕ) : ℝ) := by
  rw [cesaroMean_def, norm_mul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)

end CesaroMean

/-! ### Counting sets $J_m(s)$ and $I_m(s)$ -/

section CountingSets

/-- Prefix counting set `J_m(s) = [0, m / s) ∩ ℕ₊` represented as a finite interval in `ℕ`. -/
noncomputable def covPrefixSet (m : ℕ) (s : ℝ) : Finset ℕ :=
  Finset.Ico 1 ⌈(m : ℝ) / s⌉₊

/-- Fiber counting set `I_m(s) = [m / s, (m + 1) / s) ∩ ℕ₊` represented as a finite interval
in `ℕ`. -/
noncomputable def covIndexSet (m : ℕ) (s : ℝ) : Finset ℕ :=
  Finset.Ico (max 1 ⌈(m : ℝ) / s⌉₊) ⌈((m + 1 : ℕ) : ℝ) / s⌉₊

/-- Definitional unfolding of `covPrefixSet`. -/
theorem covPrefixSet_def (m : ℕ) (s : ℝ) :
    covPrefixSet m s = Finset.Ico 1 ⌈(m : ℝ) / s⌉₊ :=
  rfl

/-- Definitional unfolding of `covIndexSet`. -/
theorem covIndexSet_def (m : ℕ) (s : ℝ) :
    covIndexSet m s = Finset.Ico (max 1 ⌈(m : ℝ) / s⌉₊) ⌈((m + 1 : ℕ) : ℝ) / s⌉₊ :=
  rfl

/-- Characterization of membership in `covPrefixSet m s`. -/
theorem mem_covPrefixSet_iff {m n : ℕ} {s : ℝ} :
    n ∈ covPrefixSet m s ↔ 1 ≤ n ∧ (n : ℝ) < (m : ℝ) / s := by
  rw [covPrefixSet_def, Finset.mem_Ico, Nat.lt_ceil]

/-- Multiplicative membership characterization in `covPrefixSet m s` for `0 < s`. -/
theorem mem_covPrefixSet_iff_mul {m n : ℕ} {s : ℝ} (hs : 0 < s) :
    n ∈ covPrefixSet m s ↔ 1 ≤ n ∧ (n : ℝ) * s < (m : ℝ) := by
  rw [mem_covPrefixSet_iff, lt_div_iff₀ hs]

/-- At `m = 0`, the prefix counting set `covPrefixSet 0 s` is empty. -/
@[simp, grind =]
theorem covPrefixSet_zero (s : ℝ) : covPrefixSet 0 s = ∅ := by
  simp [covPrefixSet_def]

/-- Monotonicity of `covPrefixSet m s` in `m` for `0 < s`. -/
theorem covPrefixSet_mono {s : ℝ} (hs : 0 < s) {m k : ℕ} (hmk : m ≤ k) :
    covPrefixSet m s ⊆ covPrefixSet k s := by
  refine Finset.Ico_subset_Ico le_rfl ?_
  exact Nat.ceil_le_ceil (div_le_div_of_nonneg_right (Nat.cast_le.2 hmk) hs.le)

/-- For `1 ≤ m` and `0 < s`, `(covPrefixSet m s).card < m / s`. -/
theorem card_covPrefixSet_lt {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs : 0 < s) :
    ((covPrefixSet m s).card : ℝ) < (m : ℝ) / s := by
  have hpos : 0 < (m : ℝ) / s := div_pos (Nat.cast_pos.2 hm) hs
  have h1 : 1 ≤ ⌈(m : ℝ) / s⌉₊ := Nat.one_le_ceil_iff.2 hpos
  rw [covPrefixSet_def, Nat.card_Ico, Nat.cast_sub h1, Nat.cast_one, sub_lt_iff_lt_add]
  exact Nat.ceil_lt_add_one hpos.le

/-- For `0 < s`, `n ∈ covIndexSet m s` if and only if `1 ≤ n` and `⌊n * s⌋₊ = m`. -/
theorem mem_covIndexSet_iff {m n : ℕ} {s : ℝ} (hs : 0 < s) :
    n ∈ covIndexSet m s ↔ 1 ≤ n ∧ ⌊(n : ℝ) * s⌋₊ = m := by
  rw [covIndexSet_def, Finset.mem_Ico, max_le_iff, Nat.ceil_le, Nat.lt_ceil,
    Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg n) hs.le), div_le_iff₀ hs, lt_div_iff₀ hs,
    Nat.cast_add, Nat.cast_one, and_assoc]

/-- For `0 < s`, `covIndexSet m s` equals the set difference
`covPrefixSet (m + 1) s \ covPrefixSet m s`. -/
theorem covIndexSet_eq_sdiff (m : ℕ) {s : ℝ} (hs : 0 < s) :
    covIndexSet m s = covPrefixSet (m + 1) s \ covPrefixSet m s := by
  ext n
  have hnot : (m : ℝ) ≤ (n : ℝ) * s ↔ ¬(n : ℝ) * s < (m : ℝ) := not_lt.symm
  rw [Finset.mem_sdiff, mem_covIndexSet_iff hs, mem_covPrefixSet_iff_mul hs,
    mem_covPrefixSet_iff_mul hs, Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg n) hs.le),
    Nat.cast_add, Nat.cast_one, hnot]
  tauto

/-- For `0 < s`, the prefix counting cardinalities satisfy
`(covPrefixSet m s).card ≤ (covPrefixSet (m + 1) s).card`. -/
theorem card_covIndexSet_le (m : ℕ) {s : ℝ} (hs : 0 < s) :
    (covPrefixSet m s).card ≤ (covPrefixSet (m + 1) s).card :=
  Finset.card_le_card (covPrefixSet_mono hs (Nat.le_succ m))

/-- For `0 < s`, `(covIndexSet m s).card = (covPrefixSet (m + 1) s).card - (covPrefixSet m s).card`.
-/
theorem card_covIndexSet_eq_sub (m : ℕ) {s : ℝ} (hs : 0 < s) :
    (covIndexSet m s).card = (covPrefixSet (m + 1) s).card - (covPrefixSet m s).card := by
  rw [covIndexSet_eq_sdiff m hs, Finset.card_sdiff_of_subset (covPrefixSet_mono hs (Nat.le_succ m))]

/-- Real-valued difference identity for `(covIndexSet m s).card` when `0 < s`. -/
theorem coe_card_covIndexSet_eq_sub (m : ℕ) {s : ℝ} (hs : 0 < s) :
    ((covIndexSet m s).card : ℝ) =
      ((covPrefixSet (m + 1) s).card : ℝ) - ((covPrefixSet m s).card : ℝ) := by
  rw [card_covIndexSet_eq_sub m hs, Nat.cast_sub (card_covIndexSet_le m hs)]

/-- For `0 < s`, each fiber `covIndexSet m s` has cardinality at most `⌈s⁻¹⌉₊`. -/
theorem card_covIndexSet_le_ceil_inv (m : ℕ) {s : ℝ} (hs : 0 < s) :
    (covIndexSet m s).card ≤ ⌈s⁻¹⌉₊ := by
  rw [card_covIndexSet_eq_sub m hs, covPrefixSet_def, covPrefixSet_def, Nat.card_Ico, Nat.card_Ico]
  have hadd : ((m + 1 : ℕ) : ℝ) / s = (m : ℝ) / s + s⁻¹ := by
    rw [Nat.cast_add, Nat.cast_one, add_div, one_div]
  have hceil : ⌈((m + 1 : ℕ) : ℝ) / s⌉₊ ≤ ⌈(m : ℝ) / s⌉₊ + ⌈s⁻¹⌉₊ := by
    rw [hadd]
    exact Nat.ceil_add_le _ _
  cases m with
  | zero =>
    have h0 : ⌈((0 : ℕ) : ℝ) / s⌉₊ = 0 := by simp
    rw [h0] at hceil ⊢
    omega
  | succ m =>
    have hm : 1 ≤ ⌈((m + 1 : ℕ) : ℝ) / s⌉₊ :=
      Nat.one_le_ceil_iff.2 (div_pos (Nat.cast_pos.2 (Nat.succ_pos m)) hs)
    omega

end CountingSets

/-! ### Fiber decomposition and general $\ell^1$ ceiling bound -/

section FiberDecomposition

private theorem summable_norm_of_memℓp_one {a : ℕ → ℂ} (ha : Memℓp a 1) :
    Summable fun n : ℕ ↦ ‖a n‖ := by
  simpa using ha.summable (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)

/-- Summability of `n ↦ ‖a ⌊((n + 1 : ℕ) : ℝ) * s⌋₊‖` for any `a ∈ ℓ¹` and `0 < s`. -/
theorem summable_norm_floor_mul_of_memℓp_one {a : ℕ → ℂ} (ha : Memℓp a 1) {s : ℝ} (hs : 0 < s) :
    Summable fun n : ℕ ↦ ‖a ⌊((n + 1 : ℕ) : ℝ) * s⌋₊‖ := by
  classical
  have ha_sum : Summable fun m : ℕ ↦ ‖a m‖ := summable_norm_of_memℓp_one ha
  refine summable_of_sum_range_le (c := (⌈s⁻¹⌉₊ : ℝ) * ∑' m : ℕ, ‖a m‖)
    (fun _ ↦ norm_nonneg _) fun N ↦ ?_
  let f : ℕ → ℕ := fun n ↦ ⌊((n + 1 : ℕ) : ℝ) * s⌋₊
  let T : Finset ℕ := (Finset.range N).image f
  have hfiber :
      ∑ n ∈ Finset.range N, ‖a (f n)‖ =
        ∑ m ∈ T, ∑ _n ∈ (Finset.range N).filter (fun n ↦ f n = m), ‖a m‖ := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun n hn ↦ Finset.mem_image_of_mem f hn)
      (fun n ↦ ‖a (f n)‖)]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n hn ↦ ?_
    rw [(Finset.mem_filter.1 hn).2]
  have hle_T :
      ∑ m ∈ T, ∑ _n ∈ (Finset.range N).filter (fun n ↦ f n = m), ‖a m‖ ≤
        ∑ m ∈ T, (⌈s⁻¹⌉₊ : ℝ) * ‖a m‖ := by
    refine Finset.sum_le_sum fun m _ ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    norm_cast
    have hinj :
        ((Finset.range N).filter (fun n ↦ f n = m)).card ≤ (covIndexSet m s).card := by
      refine Finset.card_le_card_of_injOn (fun n ↦ n + 1) ?_ ?_
      · intro n hn
        have hn' : f n = m := (Finset.mem_coe.1 hn |> Finset.mem_filter.1).2
        exact (mem_covIndexSet_iff hs).2 ⟨Nat.succ_pos n, hn'⟩
      · intro n₁ _ n₂ _ h
        exact Nat.succ_injective h
    exact hinj.trans (card_covIndexSet_le_ceil_inv m hs)
  calc
    ∑ n ∈ Finset.range N, ‖a (f n)‖
        = ∑ m ∈ T, ∑ _n ∈ (Finset.range N).filter (fun n ↦ f n = m), ‖a m‖ := hfiber
    _ ≤ ∑ m ∈ T, (⌈s⁻¹⌉₊ : ℝ) * ‖a m‖ := hle_T
    _ = (⌈s⁻¹⌉₊ : ℝ) * ∑ m ∈ T, ‖a m‖ := (Finset.mul_sum T _ _).symm
    _ ≤ (⌈s⁻¹⌉₊ : ℝ) * ∑' m : ℕ, ‖a m‖ := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      exact ha_sum.sum_le_tsum T (fun _ _ ↦ norm_nonneg _)

private noncomputable def fiberEquiv (m : ℕ) {s : ℝ} (hs : 0 < s) :
    {n : ℕ // ⌊((n + 1 : ℕ) : ℝ) * s⌋₊ = m} ≃ covIndexSet m s where
  toFun n := ⟨n.1 + 1, (mem_covIndexSet_iff hs).2 ⟨Nat.succ_pos n.1, n.2⟩⟩
  invFun k := ⟨k.1 - 1, by
    have hk := (mem_covIndexSet_iff hs).1 k.2
    simpa [Nat.sub_add_cancel hk.1] using hk.2⟩
  left_inv n := Subtype.ext (Nat.add_sub_cancel n.1 1)
  right_inv k := Subtype.ext (Nat.sub_add_cancel ((mem_covIndexSet_iff hs).1 k.2).1)

private theorem tsum_fiber_eq_card_mul {a : ℕ → ℂ} {s : ℝ} (hs : 0 < s) (m : ℕ) :
    ∑' n : {n : ℕ // ⌊((n + 1 : ℕ) : ℝ) * s⌋₊ = m}, ‖a ⌊((n.1 + 1 : ℕ) : ℝ) * s⌋₊‖ =
      ((covIndexSet m s).card : ℝ) * ‖a m‖ := by
  have hcongr :
      (fun n : {n : ℕ // ⌊((n + 1 : ℕ) : ℝ) * s⌋₊ = m} ↦ ‖a ⌊((n.1 + 1 : ℕ) : ℝ) * s⌋₊‖) =
        fun n ↦ ‖a m‖ := by
    ext n
    rw [n.2]
  rw [hcongr, ← (fiberEquiv m hs).symm.tsum_eq, tsum_fintype, Finset.sum_const,
    Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]

/-- Summability of the fiber-weighted series `m ↦ (covIndexSet m s).card * ‖a m‖` for `a ∈ ℓ¹`
and `0 < s`. -/
theorem summable_card_covIndexSet_mul_norm {a : ℕ → ℂ} (ha : Memℓp a 1) {s : ℝ} (hs : 0 < s) :
    Summable fun m : ℕ ↦ ((covIndexSet m s).card : ℝ) * ‖a m‖ := by
  let S : ℕ → Set ℕ := fun m ↦ {n : ℕ | ⌊((n + 1 : ℕ) : ℝ) * s⌋₊ = m}
  have hS : ∀ n : ℕ, ∃! m : ℕ, n ∈ S m :=
    fun n ↦ ⟨⌊((n + 1 : ℕ) : ℝ) * s⌋₊, rfl, fun _ hm ↦ hm.symm⟩
  have hpart := (summable_partition (f := fun n ↦ ‖a ⌊((n + 1 : ℕ) : ℝ) * s⌋₊‖)
    (fun _ ↦ norm_nonneg _) hS).1 (summable_norm_floor_mul_of_memℓp_one ha hs)
  refine hpart.2.congr fun m ↦ ?_
  exact tsum_fiber_eq_card_mul hs m

/-- Exact fiber decomposition: `∑' n, ‖a ⌊(n + 1) * s⌋₊‖ = ∑' m, (covIndexSet m s).card * ‖a m‖`
for `a ∈ ℓ¹` and `0 < s`. -/
theorem tsum_norm_floor_mul_eq_tsum_card_covIndexSet {a : ℕ → ℂ} (ha : Memℓp a 1)
    {s : ℝ} (hs : 0 < s) :
    ∑' n : ℕ, ‖a ⌊((n + 1 : ℕ) : ℝ) * s⌋₊‖ =
      ∑' m : ℕ, ((covIndexSet m s).card : ℝ) * ‖a m‖ := by
  let S : ℕ → Set ℕ := fun m ↦ {n : ℕ | ⌊((n + 1 : ℕ) : ℝ) * s⌋₊ = m}
  have hS : ∀ n : ℕ, ∃! m : ℕ, n ∈ S m :=
    fun n ↦ ⟨⌊((n + 1 : ℕ) : ℝ) * s⌋₊, rfl, fun _ hm ↦ hm.symm⟩
  have hsum := summable_norm_floor_mul_of_memℓp_one ha hs
  have hsigma :
      Summable fun p : Σ m : ℕ, S m ↦ ‖a ⌊((p.2.1 + 1 : ℕ) : ℝ) * s⌋₊‖ :=
    (Set.sigmaEquiv S hS).summable_iff.2 hsum
  have hsigma_eq :
      ∑' n : ℕ, ‖a ⌊((n + 1 : ℕ) : ℝ) * s⌋₊‖ =
        ∑' p : Σ m : ℕ, S m, ‖a ⌊((p.2.1 + 1 : ℕ) : ℝ) * s⌋₊‖ := by
    rw [← (Set.sigmaEquiv S hS).tsum_eq]
    rfl
  rw [hsigma_eq,
    hsigma.tsum_sigma' ((summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).1 hsigma).1]
  exact tsum_congr fun m ↦ tsum_fiber_eq_card_mul hs m

/-- Unconditional discrete change-of-variable bound for arbitrary `a ∈ ℓ¹` and `0 < s`, without
monotonicity. -/
theorem discrete_change_of_variable_ceil_bound {a : ℕ → ℂ} (ha : Memℓp a 1)
    {s : ℝ} (hs : 0 < s) :
    s * ∑' n : ℕ, ‖a ⌊((n + 1 : ℕ) : ℝ) * s⌋₊‖ ≤ s * (⌈s⁻¹⌉₊ : ℝ) * ∑' n : ℕ, ‖a n‖ := by
  have ha_sum : Summable fun m : ℕ ↦ ‖a m‖ := summable_norm_of_memℓp_one ha
  rw [tsum_norm_floor_mul_eq_tsum_card_covIndexSet ha hs, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hs.le
  rw [← tsum_mul_left]
  refine (summable_card_covIndexSet_mul_norm ha hs).tsum_le_tsum (fun m ↦ ?_)
    (ha_sum.mul_left _)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_covIndexSet_le_ceil_inv m hs))
    (norm_nonneg _)

end FiberDecomposition

/-! ### Proof 1 via counting function and Abel transform -/

section CountingProof

private theorem sum_abel_general (c b : ℕ → ℝ) (hc0 : c 0 = 0) (M : ℕ) :
    ∑ m ∈ Finset.range (M + 1), (c (m + 1) - c m) * b m =
      ∑ m ∈ Finset.range M, c (m + 1) * (b m - b (m + 1)) + c (M + 1) * b M := by
  have h1 :
      ∑ m ∈ Finset.range (M + 1), c (m + 1) * b m =
        ∑ m ∈ Finset.range M, c (m + 1) * b m + c (M + 1) * b M :=
    Finset.sum_range_succ (fun m ↦ c (m + 1) * b m) M
  have h2 :
      ∑ m ∈ Finset.range (M + 1), c m * b m =
        ∑ m ∈ Finset.range M, c (m + 1) * b (m + 1) := by
    rw [Finset.sum_range_succ' (fun m ↦ c m * b m) M, hc0, zero_mul, add_zero]
  simp_rw [sub_mul, Finset.sum_sub_distrib, h1, h2, mul_sub, Finset.sum_sub_distrib]
  ring

/-- Finite-horizon Abel transform identity relating `(covIndexSet m s).card` to
`(covPrefixSet (m + 1) s).card` for `0 < s`. -/
theorem sum_abel_covPrefixSet (b : ℕ → ℝ) {s : ℝ} (hs : 0 < s) (M : ℕ) :
    ∑ m ∈ Finset.range (M + 1), ((covIndexSet m s).card : ℝ) * b m =
      ∑ m ∈ Finset.range M, ((covPrefixSet (m + 1) s).card : ℝ) * (b m - b (m + 1)) +
        ((covPrefixSet (M + 1) s).card : ℝ) * b M := by
  have hcongr :
      ∑ m ∈ Finset.range (M + 1), ((covIndexSet m s).card : ℝ) * b m =
        ∑ m ∈ Finset.range (M + 1),
          (((covPrefixSet (m + 1) s).card : ℝ) - ((covPrefixSet m s).card : ℝ)) * b m := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [coe_card_covIndexSet_eq_sub m hs]
  rw [hcongr]
  exact sum_abel_general (fun m ↦ ((covPrefixSet m s).card : ℝ)) b
    (by simp [covPrefixSet_zero]) M

/-- Finite-horizon Abel transform identity for linear weights `(m + 1 : ℝ)`. -/
theorem sum_abel_antitone_id (b : ℕ → ℝ) (M : ℕ) :
    ∑ m ∈ Finset.range M, ((m + 1 : ℕ) : ℝ) * (b m - b (m + 1)) +
        ((M + 1 : ℕ) : ℝ) * b M =
      ∑ m ∈ Finset.range (M + 1), b m := by
  have h := (sum_abel_general (fun m : ℕ ↦ (m : ℝ)) b (by simp) M).symm
  refine h.trans (Finset.sum_congr rfl fun m _ ↦ ?_)
  push_cast
  ring

/-- Olivier's tail lemma: if `a ∈ ℓ¹` and `n ↦ ‖a n‖` is antitone, then `(M + 1) * ‖a M‖ → 0`. -/
theorem tendsto_mul_norm_zero_of_antitone_memℓp_one {a : ℕ → ℂ} (ha : Memℓp a 1)
    (hanti : Antitone fun n ↦ ‖a n‖) :
    Tendsto (fun M : ℕ ↦ ((M + 1 : ℕ) : ℝ) * ‖a M‖) atTop (nhds 0) := by
  have ha_sum : Summable fun n : ℕ ↦ ‖a n‖ := summable_norm_of_memℓp_one ha
  let S : ℕ → ℝ := fun N ↦ ∑ n ∈ Finset.range N, ‖a n‖
  have hS : Tendsto S atTop (nhds (∑' n : ℕ, ‖a n‖)) := ha_sum.hasSum.tendsto_sum_nat
  have hhalf : Tendsto (fun M : ℕ ↦ M / 2) atTop atTop :=
    tendsto_atTop_atTop.2 fun b ↦
      ⟨2 * b, fun n hn ↦ (Nat.le_div_iff_mul_le zero_lt_two).2 (by omega)⟩
  have hsucc : Tendsto (fun M : ℕ ↦ M + 1) atTop atTop :=
    tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have htail : Tendsto (fun M : ℕ ↦ 2 * (S (M + 1) - S (M / 2))) atTop (nhds 0) := by
    simpa using ((hS.comp hsucc).sub (hS.comp hhalf)).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htail
    (fun M ↦ mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) fun M ↦ ?_
  have hsub : S (M + 1) - S (M / 2) = ∑ n ∈ Finset.Ico (M / 2) (M + 1), ‖a n‖ := by
    dsimp only [S]
    rw [sub_eq_iff_eq_add', Finset.sum_range_add_sum_Ico _ (by omega : M / 2 ≤ M + 1)]
  have hlow : ((M + 1 - M / 2 : ℕ) : ℝ) * ‖a M‖ ≤ ∑ n ∈ Finset.Ico (M / 2) (M + 1), ‖a n‖ := by
    calc
      ((M + 1 - M / 2 : ℕ) : ℝ) * ‖a M‖
          = ∑ _n ∈ Finset.Ico (M / 2) (M + 1), ‖a M‖ := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ ∑ n ∈ Finset.Ico (M / 2) (M + 1), ‖a n‖ :=
        Finset.sum_le_sum fun n hn ↦ hanti (Nat.lt_succ_iff.1 (Finset.mem_Ico.1 hn).2)
  have hnat : M + 1 ≤ 2 * (M + 1 - M / 2) := by omega
  calc
    ((M + 1 : ℕ) : ℝ) * ‖a M‖
        ≤ ((2 * (M + 1 - M / 2) : ℕ) : ℝ) * ‖a M‖ :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.2 hnat) (norm_nonneg _)
    _ = 2 * (((M + 1 - M / 2 : ℕ) : ℝ) * ‖a M‖) := by push_cast; ring
    _ ≤ 2 * (S (M + 1) - S (M / 2)) := by
      rw [hsub]
      exact mul_le_mul_of_nonneg_left hlow zero_le_two

private theorem hasSum_abel_covPrefixSet {a : ℕ → ℂ} (ha : Memℓp a 1)
    (hanti : Antitone fun n ↦ ‖a n‖) {s : ℝ} (hs : 0 < s) :
    HasSum (fun m : ℕ ↦ ((covPrefixSet (m + 1) s).card : ℝ) * (‖a m‖ - ‖a (m + 1)‖))
      (∑' m : ℕ, ((covIndexSet m s).card : ℝ) * ‖a m‖) := by
  have hnonneg : ∀ m : ℕ, 0 ≤ ((covPrefixSet (m + 1) s).card : ℝ) * (‖a m‖ - ‖a (m + 1)‖) :=
    fun m ↦ mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (hanti (Nat.le_succ m)))
  refine (hasSum_iff_tendsto_nat_of_nonneg hnonneg _).2 ?_
  have hsum : Summable fun m : ℕ ↦ ((covIndexSet m s).card : ℝ) * ‖a m‖ :=
    summable_card_covIndexSet_mul_norm ha hs
  have hsucc : Tendsto (fun M : ℕ ↦ M + 1) atTop atTop :=
    tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have hmain :
      Tendsto (fun M : ℕ ↦ ∑ m ∈ Finset.range (M + 1), ((covIndexSet m s).card : ℝ) * ‖a m‖)
        atTop (nhds (∑' m : ℕ, ((covIndexSet m s).card : ℝ) * ‖a m‖)) :=
    hsum.hasSum.tendsto_sum_nat.comp hsucc
  have hbd :
      Tendsto (fun M : ℕ ↦ ((covPrefixSet (M + 1) s).card : ℝ) * ‖a M‖) atTop (nhds 0) := by
    have htail :
        Tendsto (fun M : ℕ ↦ s⁻¹ * (((M + 1 : ℕ) : ℝ) * ‖a M‖)) atTop (nhds 0) := by
      simpa using (tendsto_mul_norm_zero_of_antitone_memℓp_one ha hanti).const_mul s⁻¹
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htail
      (fun M ↦ mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) fun M ↦ ?_
    have hlt := (card_covPrefixSet_lt (Nat.succ_pos M) hs).le
    rw [div_eq_inv_mul] at hlt
    calc
      ((covPrefixSet (M + 1) s).card : ℝ) * ‖a M‖
          ≤ (s⁻¹ * ((M + 1 : ℕ) : ℝ)) * ‖a M‖ :=
        mul_le_mul_of_nonneg_right hlt (norm_nonneg _)
      _ = s⁻¹ * (((M + 1 : ℕ) : ℝ) * ‖a M‖) := mul_assoc _ _ _
  have hlim :
      Tendsto (fun M : ℕ ↦
        (∑ m ∈ Finset.range (M + 1), ((covIndexSet m s).card : ℝ) * ‖a m‖) -
          ((covPrefixSet (M + 1) s).card : ℝ) * ‖a M‖)
        atTop (nhds (∑' m : ℕ, ((covIndexSet m s).card : ℝ) * ‖a m‖)) := by
    simpa using hmain.sub hbd
  refine hlim.congr fun M ↦ ?_
  exact (eq_sub_of_add_eq (sum_abel_covPrefixSet (fun m ↦ ‖a m‖) hs M).symm).symm

/-- Infinite-series Abel transform identity for `covIndexSet` when `a ∈ ℓ¹` and `n ↦ ‖a n‖` is
antitone. -/
theorem tsum_card_covIndexSet_mul_eq_abel {a : ℕ → ℂ} (ha : Memℓp a 1)
    (hanti : Antitone fun n ↦ ‖a n‖) {s : ℝ} (hs : 0 < s) :
    ∑' m : ℕ, ((covIndexSet m s).card : ℝ) * ‖a m‖ =
      ∑' m : ℕ, ((covPrefixSet (m + 1) s).card : ℝ) * (‖a m‖ - ‖a (m + 1)‖) :=
  (hasSum_abel_covPrefixSet ha hanti hs).tsum_eq.symm

private theorem hasSum_abel_antitone_norm {a : ℕ → ℂ} (ha : Memℓp a 1)
    (hanti : Antitone fun n ↦ ‖a n‖) :
    HasSum (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * (‖a m‖ - ‖a (m + 1)‖))
      (∑' m : ℕ, ‖a m‖) := by
  have hnonneg : ∀ m : ℕ, 0 ≤ ((m + 1 : ℕ) : ℝ) * (‖a m‖ - ‖a (m + 1)‖) :=
    fun m ↦ mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (hanti (Nat.le_succ m)))
  refine (hasSum_iff_tendsto_nat_of_nonneg hnonneg _).2 ?_
  have ha_sum : Summable fun m : ℕ ↦ ‖a m‖ := summable_norm_of_memℓp_one ha
  have hsucc : Tendsto (fun M : ℕ ↦ M + 1) atTop atTop :=
    tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have hmain :
      Tendsto (fun M : ℕ ↦ ∑ m ∈ Finset.range (M + 1), ‖a m‖) atTop (nhds (∑' m : ℕ, ‖a m‖)) :=
    ha_sum.hasSum.tendsto_sum_nat.comp hsucc
  have hbd := tendsto_mul_norm_zero_of_antitone_memℓp_one ha hanti
  have hlim :
      Tendsto (fun M : ℕ ↦
        (∑ m ∈ Finset.range (M + 1), ‖a m‖) - ((M + 1 : ℕ) : ℝ) * ‖a M‖)
        atTop (nhds (∑' m : ℕ, ‖a m‖)) := by
    simpa using hmain.sub hbd
  refine hlim.congr fun M ↦ ?_
  exact (eq_sub_of_add_eq (sum_abel_antitone_id (fun m ↦ ‖a m‖) M)).symm

/-- Infinite-series Abel transform identity for antitone `ℓ¹` sequences:
`∑' m, (m + 1) * (‖a m‖ - ‖a (m + 1)‖) = ∑' m, ‖a m‖`. -/
theorem tsum_antitone_norm_eq_abel {a : ℕ → ℂ} (ha : Memℓp a 1)
    (hanti : Antitone fun n ↦ ‖a n‖) :
    ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * (‖a m‖ - ‖a (m + 1)‖) = ∑' m : ℕ, ‖a m‖ :=
  (hasSum_abel_antitone_norm ha hanti).tsum_eq

/-- Strict inequality in Proof 1 when `a ≠ 0` and `n ↦ ‖a n‖` is antitone. -/
theorem tsum_card_covPrefixSet_mul_diff_lt {a : ℕ → ℂ} (ha : Memℓp a 1)
    (hanti : Antitone fun n ↦ ‖a n‖) (ha0 : a ≠ 0) {s : ℝ} (hs : 0 < s) :
    ∑' m : ℕ, ((covPrefixSet (m + 1) s).card : ℝ) * (‖a m‖ - ‖a (m + 1)‖) <
      s⁻¹ * ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * (‖a m‖ - ‖a (m + 1)‖) := by
  have ha_sum : Summable fun m : ℕ ↦ ‖a m‖ := summable_norm_of_memℓp_one ha
  have hanti_sum : Summable fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * (‖a m‖ - ‖a (m + 1)‖) :=
    (hasSum_abel_antitone_norm ha hanti).summable
  have hex : ∃ m : ℕ, 0 < ‖a m‖ - ‖a (m + 1)‖ := by
    by_contra hno
    push Not at hno
    have hconst : ∀ n : ℕ, ‖a n‖ = ‖a 0‖ := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        exact le_antisymm ((hanti (Nat.le_succ n)).trans_eq ih)
          ((sub_nonpos.1 (hno n)).trans' ih.ge)
    have ha0_pos : 0 < ‖a 0‖ := by
      obtain ⟨k, hk⟩ := Function.ne_iff.1 ha0
      exact (norm_pos_iff.2 hk).trans_le (hanti (Nat.zero_le k))
    have htend : Tendsto (fun n : ℕ ↦ ‖a n‖) atTop (nhds 0) :=
      ha_sum.tendsto_atTop_zero
    have htend0 : Tendsto (fun _ : ℕ ↦ ‖a 0‖) atTop (nhds 0) :=
      htend.congr (fun n ↦ hconst n)
    exact ha0_pos.ne' (tendsto_const_nhds_iff.1 htend0)
  obtain ⟨m₀, hm₀⟩ := hex
  rw [← tsum_mul_left]
  refine Summable.tsum_lt_tsum_of_nonneg (i := m₀) ?_ ?_ ?_ (hanti_sum.mul_left s⁻¹)
  · intro m
    exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (hanti (Nat.le_succ m)))
  · intro m
    have hlt := (card_covPrefixSet_lt (Nat.succ_pos m) hs).le
    rw [div_eq_inv_mul] at hlt
    calc
      ((covPrefixSet (m + 1) s).card : ℝ) * (‖a m‖ - ‖a (m + 1)‖)
          ≤ (s⁻¹ * ((m + 1 : ℕ) : ℝ)) * (‖a m‖ - ‖a (m + 1)‖) :=
        mul_le_mul_of_nonneg_right hlt (sub_nonneg.2 (hanti (Nat.le_succ m)))
      _ = s⁻¹ * (((m + 1 : ℕ) : ℝ) * (‖a m‖ - ‖a (m + 1)‖)) := mul_assoc _ _ _
  · have hlt := card_covPrefixSet_lt (Nat.succ_pos m₀) hs
    rw [div_eq_inv_mul] at hlt
    calc
      ((covPrefixSet (m₀ + 1) s).card : ℝ) * (‖a m₀‖ - ‖a (m₀ + 1)‖)
          < (s⁻¹ * ((m₀ + 1 : ℕ) : ℝ)) * (‖a m₀‖ - ‖a (m₀ + 1)‖) :=
        mul_lt_mul_of_pos_right hlt hm₀
      _ = s⁻¹ * (((m₀ + 1 : ℕ) : ℝ) * (‖a m₀‖ - ‖a (m₀ + 1)‖)) := mul_assoc _ _ _

/-- **Repaired discrete change-of-variable inequality (Proof 1 via counting function and Abel
transform):** for `a ∈ ℓ¹` with `n ↦ ‖a n‖` antitone and `0 < s`,
`s * ∑' n, ‖a ⌊(n + 1) * s⌋₊‖ ≤ ∑' n, ‖a n‖`. -/
theorem discrete_change_of_variable_via_counting {a : ℕ → ℂ} (ha : Memℓp a 1)
    (hanti : Antitone fun n ↦ ‖a n‖) {s : ℝ} (hs : 0 < s) :
    s * ∑' n : ℕ, ‖a ⌊((n + 1 : ℕ) : ℝ) * s⌋₊‖ ≤ ∑' n : ℕ, ‖a n‖ := by
  rw [tsum_norm_floor_mul_eq_tsum_card_covIndexSet ha hs,
    tsum_card_covIndexSet_mul_eq_abel ha hanti hs]
  by_cases ha0 : a = 0
  · subst ha0
    simp
  · have hlt := tsum_card_covPrefixSet_mul_diff_lt ha hanti ha0 hs
    rw [tsum_antitone_norm_eq_abel ha hanti] at hlt
    have hmul : s * ∑' m : ℕ, ((covPrefixSet (m + 1) s).card : ℝ) * (‖a m‖ - ‖a (m + 1)‖) <
        s * (s⁻¹ * ∑' m : ℕ, ‖a m‖) :=
      mul_lt_mul_of_pos_left hlt hs
    rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul] at hmul
    exact hmul.le

end CountingProof

/-! ### Continuum change of variable and Proof 2 -/

section ContinuumProof

/-- Continuum change-of-variable identity on `(0, ∞)`:
`s * ∫ x in Set.Ioi 0, f (s * x) = ∫ x in Set.Ioi 0, f x` for `0 < s` and integrable `f`. -/
theorem continuum_change_of_variable {f : ℝ → ℝ} {s : ℝ} (hs : 0 < s)
    (hf : IntegrableOn f (Set.Ioi 0)) :
    s * ∫ x in Set.Ioi (0 : ℝ), f (s * x) = ∫ x in Set.Ioi (0 : ℝ), f x := by
  have hf_comp : IntegrableOn (fun x : ℝ ↦ f (s * x)) (Set.Ioi 0) := by
    have h := (integrableOn_Ioi_comp_mul_left_iff f 0 hs).2
    rw [mul_zero] at h
    exact h hf
  have h1 :
      Tendsto (fun R : ℝ ↦ s * ∫ x in (0 : ℝ)..R, f (s * x)) atTop
        (nhds (s * ∫ x in Set.Ioi (0 : ℝ), f (s * x))) :=
    (intervalIntegral_tendsto_integral_Ioi 0 hf_comp tendsto_id).const_mul s
  have h2 :
      Tendsto (fun R : ℝ ↦ ∫ x in (0 : ℝ)..(s * R), f x) atTop
        (nhds (∫ x in Set.Ioi (0 : ℝ), f x)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hf (tendsto_id.const_mul_atTop hs)
  have h1' :
      Tendsto (fun R : ℝ ↦ ∫ x in (0 : ℝ)..(s * R), f x) atTop
        (nhds (s * ∫ x in Set.Ioi (0 : ℝ), f (s * x))) := by
    refine h1.congr fun R ↦ ?_
    simpa [smul_eq_mul, mul_zero] using
      intervalIntegral.smul_integral_comp_mul_left (f := f) (a := 0) (b := R) s
  exact tendsto_nhds_unique h1' h2

private theorem unitIntervals_iUnion :
    (⋃ n : ℕ, Set.Ico (n : ℝ) (n + 1)) = Set.Ici (0 : ℝ) := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_Ico, Set.mem_Ici]
  constructor
  · rintro ⟨n, hn, _⟩
    exact (Nat.cast_nonneg n).trans hn
  · intro hx
    exact ⟨⌊x⌋₊, Nat.floor_le hx, Nat.lt_floor_add_one x⟩

private theorem unitIntervals_pairwiseDisjoint :
    Pairwise fun m n : ℕ ↦ Disjoint (Set.Ico (m : ℝ) (m + 1)) (Set.Ico (n : ℝ) (n + 1)) := by
  intro m n hmn
  rw [Set.disjoint_left]
  intro x hxm hxn
  rcases lt_or_gt_of_ne hmn with h | h
  · have hcast : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
    linarith [hxm.2, hxn.1]
  · have hcast : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
    linarith [hxm.1, hxn.2]

private theorem integrableOn_unitInterval_norm_floor (a : ℕ → ℂ) (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦ ‖a ⌊x⌋₊‖) (Set.Ico (n : ℝ) (n + 1)) := by
  have hvol : volume (Set.Ico (n : ℝ) (n + 1)) < ⊤ := by
    rw [Real.volume_Ico]
    exact ENNReal.ofReal_lt_top
  refine (integrableOn_const (μ := volume) (C := ‖a n‖) (hs := hvol.ne)).congr_fun ?_
    measurableSet_Ico
  intro x hx
  dsimp only
  rw [Nat.floor_eq_on_Ico n x hx]

private theorem integral_unitInterval_norm_floor (a : ℕ → ℂ) (n : ℕ) :
    ∫ x in Set.Ico (n : ℝ) (n + 1), ‖a ⌊x⌋₊‖ = ‖a n‖ := by
  have hcongr :
      ∫ x in Set.Ico (n : ℝ) (n + 1), ‖a ⌊x⌋₊‖ = ∫ _x in Set.Ico (n : ℝ) (n + 1), ‖a n‖ :=
    setIntegral_congr_fun measurableSet_Ico fun x hx ↦ Nat.floor_eq_on_Ico n x hx ▸ rfl
  rw [hcongr, setIntegral_const, Real.volume_real_Ico]
  simp

/-- The step function `x ↦ ‖a ⌊x⌋₊‖` is integrable on `(0, ∞)` whenever `a ∈ ℓ¹`. -/
theorem integrableOn_norm_floor_Ioi {a : ℕ → ℂ} (ha : Memℓp a 1) :
    IntegrableOn (fun x : ℝ ↦ ‖a ⌊x⌋₊‖) (Set.Ioi 0) := by
  have ha_sum : Summable fun n : ℕ ↦ ‖a n‖ := summable_norm_of_memℓp_one ha
  have hIci : IntegrableOn (fun x : ℝ ↦ ‖a ⌊x⌋₊‖) (Set.Ici 0) := by
    rw [← unitIntervals_iUnion]
    refine integrableOn_iUnion_of_summable_integral_norm
      (fun n ↦ integrableOn_unitInterval_norm_floor a n) ?_
    refine ha_sum.congr fun n ↦ ?_
    have hnorm :
        ∫ x in Set.Ico (n : ℝ) (n + 1), ‖‖a ⌊x⌋₊‖‖ =
          ∫ x in Set.Ico (n : ℝ) (n + 1), ‖a ⌊x⌋₊‖ :=
      setIntegral_congr_fun measurableSet_Ico fun x _ ↦ norm_norm _
    rw [hnorm, integral_unitInterval_norm_floor]
  exact hIci.mono_set Set.Ioi_subset_Ici_self

/-- Exact integral of the step function `x ↦ ‖a ⌊x⌋₊‖` on `(0, ∞)`:
`∫ x in Set.Ioi 0, ‖a ⌊x⌋₊‖ = ∑' n, ‖a n‖`. -/
theorem integral_norm_floor_Ioi_eq_tsum {a : ℕ → ℂ} (ha : Memℓp a 1) :
    ∫ x in Set.Ioi (0 : ℝ), ‖a ⌊x⌋₊‖ = ∑' n : ℕ, ‖a n‖ := by
  have hIoi : IntegrableOn (fun x : ℝ ↦ ‖a ⌊x⌋₊‖) (Set.Ioi 0) :=
    integrableOn_norm_floor_Ioi ha
  have hUnion : IntegrableOn (fun x : ℝ ↦ ‖a ⌊x⌋₊‖) (⋃ n : ℕ, Set.Ico (n : ℝ) (n + 1)) := by
    rw [unitIntervals_iUnion]
    exact hIoi.congr_set_ae Ioi_ae_eq_Ici.symm
  rw [setIntegral_congr_set Ioi_ae_eq_Ici, ← unitIntervals_iUnion,
    integral_iUnion (fun _ ↦ measurableSet_Ico) unitIntervals_pairwiseDisjoint hUnion]
  exact tsum_congr fun n ↦ integral_unitInterval_norm_floor a n

/-- **Repaired discrete change-of-variable inequality (Proof 2 via continuum scaling):**
for `a ∈ ℓ¹` with `n ↦ ‖a n‖` antitone and `0 < s`,
`s * ∑' n, ‖a ⌊(n + 1) * s⌋₊‖ ≤ ∑' n, ‖a n‖`, deduced directly from `continuum_change_of_variable`
applied to `x ↦ ‖a ⌊x⌋₊‖`. -/
theorem discrete_change_of_variable_via_continuum {a : ℕ → ℂ} (ha : Memℓp a 1)
    (hanti : Antitone fun n ↦ ‖a n‖) {s : ℝ} (hs : 0 < s) :
    s * ∑' n : ℕ, ‖a ⌊((n + 1 : ℕ) : ℝ) * s⌋₊‖ ≤ ∑' n : ℕ, ‖a n‖ := by
  let f : ℝ → ℝ := fun x ↦ ‖a ⌊x⌋₊‖
  have hf : IntegrableOn f (Set.Ioi 0) := integrableOn_norm_floor_Ioi ha
  have hg_Ioi : IntegrableOn (fun x : ℝ ↦ f (s * x)) (Set.Ioi 0) := by
    have h := (integrableOn_Ioi_comp_mul_left_iff f 0 hs).2
    rw [mul_zero] at h
    exact h hf
  have hg_Ici : IntegrableOn (fun x : ℝ ↦ f (s * x)) (Set.Ici 0) :=
    hg_Ioi.congr_set_ae Ioi_ae_eq_Ici.symm
  have hg_union : IntegrableOn (fun x : ℝ ↦ f (s * x)) (⋃ n : ℕ, Set.Ico (n : ℝ) (n + 1)) := by
    rw [unitIntervals_iUnion]
    exact hg_Ici
  have hhasSum :
      HasSum (fun n : ℕ ↦ ∫ x in Set.Ico (n : ℝ) (n + 1), f (s * x))
        (∫ x in Set.Ioi (0 : ℝ), f (s * x)) := by
    rw [setIntegral_congr_set Ioi_ae_eq_Ici, ← unitIntervals_iUnion]
    exact hasSum_integral_iUnion (fun _ ↦ measurableSet_Ico) unitIntervals_pairwiseDisjoint
      hg_union
  have hunit (n : ℕ) :
      ‖a ⌊((n + 1 : ℕ) : ℝ) * s⌋₊‖ ≤ ∫ x in Set.Ico (n : ℝ) (n + 1), f (s * x) := by
    have hvol : volume (Set.Ico (n : ℝ) (n + 1)) < ⊤ := by
      rw [Real.volume_Ico]
      exact ENNReal.ofReal_lt_top
    have hconst :
        ∫ _x in Set.Ico (n : ℝ) (n + 1), ‖a ⌊((n + 1 : ℕ) : ℝ) * s⌋₊‖ =
          ‖a ⌊((n + 1 : ℕ) : ℝ) * s⌋₊‖ := by
      rw [setIntegral_const, Real.volume_real_Ico]
      simp
    have hg_n : IntegrableOn (fun x : ℝ ↦ f (s * x)) (Set.Ico (n : ℝ) (n + 1)) := by
      refine hg_Ici.mono_set fun x hx ↦ ?_
      exact (Nat.cast_nonneg n).trans hx.1
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (hs := hvol.ne)) hg_n measurableSet_Ico ?_
    intro x hx
    have hmul_le : s * x ≤ ((n + 1 : ℕ) : ℝ) * s := by
      rw [mul_comm ((n + 1 : ℕ) : ℝ) s, Nat.cast_add, Nat.cast_one]
      exact mul_le_mul_of_nonneg_left hx.2.le hs.le
    exact hanti (Nat.floor_mono hmul_le)
  have hsum_disc : Summable fun n : ℕ ↦ ‖a ⌊((n + 1 : ℕ) : ℝ) * s⌋₊‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hunit hhasSum.summable
  have htsum_le :
      ∑' n : ℕ, ‖a ⌊((n + 1 : ℕ) : ℝ) * s⌋₊‖ ≤ ∫ x in Set.Ioi (0 : ℝ), f (s * x) := by
    rw [← hhasSum.tsum_eq]
    exact hsum_disc.tsum_le_tsum hunit hhasSum.summable
  calc
    s * ∑' n : ℕ, ‖a ⌊((n + 1 : ℕ) : ℝ) * s⌋₊‖
        ≤ s * ∫ x in Set.Ioi (0 : ℝ), f (s * x) :=
      mul_le_mul_of_nonneg_left htsum_le hs.le
    _ = ∫ x in Set.Ioi (0 : ℝ), f x := continuum_change_of_variable hs hf
    _ = ∑' n : ℕ, ‖a n‖ := integral_norm_floor_Ioi_eq_tsum ha

end ContinuumProof

/-! ### Section 1 special cases -/

section SpecialCases

/-- At `s = 1`, `∑' n, ‖a ⌊(n + 1) * 1⌋₊‖ ≤ ∑' n, ‖a n‖` holds unconditionally for all `a ∈ ℓ¹`
without monotonicity. -/
theorem discrete_change_of_variable_one {a : ℕ → ℂ} (ha : Memℓp a 1) :
    (1 : ℝ) * ∑' n : ℕ, ‖a ⌊((n + 1 : ℕ) : ℝ) * 1⌋₊‖ ≤ ∑' n : ℕ, ‖a n‖ := by
  have ha_sum : Summable fun n : ℕ ↦ ‖a n‖ := summable_norm_of_memℓp_one ha
  have hfloor : ∀ n : ℕ, ⌊((n + 1 : ℕ) : ℝ) * 1⌋₊ = n + 1 := fun n ↦ by
    rw [mul_one, Nat.floor_natCast]
  simp_rw [hfloor, one_mul]
  rw [ha_sum.tsum_eq_zero_add]
  exact le_add_of_nonneg_left (norm_nonneg _)

/-- Under the Dirichlet condition `a 0 = 0`, equality holds at `s = 1` for every `a ∈ ℓ¹`. -/
theorem discrete_change_of_variable_one_eq_of_zero {a : ℕ → ℂ} (ha : Memℓp a 1) (ha0 : a 0 = 0) :
    (1 : ℝ) * ∑' n : ℕ, ‖a ⌊((n + 1 : ℕ) : ℝ) * 1⌋₊‖ = ∑' n : ℕ, ‖a n‖ := by
  have ha_sum : Summable fun n : ℕ ↦ ‖a n‖ := summable_norm_of_memℓp_one ha
  have hfloor : ∀ n : ℕ, ⌊((n + 1 : ℕ) : ℝ) * 1⌋₊ = n + 1 := fun n ↦ by
    rw [mul_one, Nat.floor_natCast]
  simp_rw [hfloor, one_mul]
  rw [ha_sum.tsum_eq_zero_add, ha0, norm_zero, zero_add]

/-- At `s = 0` under the Dirichlet condition `a 0 = 0`, every term `‖a ⌊(n + 1) * 0⌋₊‖` vanishes,
so both the weighted and unweighted sums equal `0`. -/
theorem discrete_change_of_variable_zero_of_zero (a : ℕ → ℂ) (ha0 : a 0 = 0) :
    (0 : ℝ) * ∑' n : ℕ, ‖a ⌊((n + 1 : ℕ) : ℝ) * 0⌋₊‖ = 0 ∧
      ∑' n : ℕ, ‖a ⌊((n + 1 : ℕ) : ℝ) * 0⌋₊‖ = 0 := by
  simp [ha0]

/-- Direct block-grouping proof of the discrete change-of-variable inequality for positive integer
parameters `s = k ≥ 1` and antitone `n ↦ ‖a n‖`. -/
theorem discrete_change_of_variable_nat_of_antitone {a : ℕ → ℂ} (ha : Memℓp a 1)
    (hanti : Antitone fun n ↦ ‖a n‖) {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) * ∑' n : ℕ, ‖a ((n + 1) * k)‖ ≤ ∑' n : ℕ, ‖a n‖ := by
  have ha_sum : Summable fun n : ℕ ↦ ‖a n‖ := summable_norm_of_memℓp_one ha
  have hinj : Function.Injective fun n : ℕ ↦ (n + 1) * k := by
    intro m n h
    exact Nat.succ_injective (Nat.eq_of_mul_eq_mul_right hk h)
  have hsum_k : Summable fun n : ℕ ↦ ‖a ((n + 1) * k)‖ :=
    ha_sum.comp_injective hinj
  have hblock (n : ℕ) :
      (k : ℝ) * ‖a ((n + 1) * k)‖ ≤ ∑ j ∈ Finset.range k, ‖a (n * k + j)‖ := by
    calc
      (k : ℝ) * ‖a ((n + 1) * k)‖ = ∑ _j ∈ Finset.range k, ‖a ((n + 1) * k)‖ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range k, ‖a (n * k + j)‖ := by
        refine Finset.sum_le_sum fun j hj ↦ hanti ?_
        have hjk : j < k := Finset.mem_range.1 hj
        rw [Nat.add_mul, one_mul]
        omega
  have hgroup (N : ℕ) :
      ∑ n ∈ Finset.range N, ∑ j ∈ Finset.range k, ‖a (n * k + j)‖ =
        ∑ m ∈ Finset.range (N * k), ‖a m‖ := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, Nat.succ_mul, Finset.sum_range_add]
  have hpartial (N : ℕ) :
      ∑ n ∈ Finset.range N, (k : ℝ) * ‖a ((n + 1) * k)‖ ≤ ∑' m : ℕ, ‖a m‖ := by
    calc
      ∑ n ∈ Finset.range N, (k : ℝ) * ‖a ((n + 1) * k)‖
          ≤ ∑ n ∈ Finset.range N, ∑ j ∈ Finset.range k, ‖a (n * k + j)‖ :=
        Finset.sum_le_sum fun n _ ↦ hblock n
      _ = ∑ m ∈ Finset.range (N * k), ‖a m‖ := hgroup N
      _ ≤ ∑' m : ℕ, ‖a m‖ := ha_sum.sum_le_tsum _ (fun _ _ ↦ norm_nonneg _)
  rw [← tsum_mul_left]
  exact (hsum_k.mul_left (k : ℝ)).tsum_le_of_sum_range_le hpartial

end SpecialCases

/-! ### Counterexamples without monotonicity -/

section Counterexamples

/-- The single-spike sequence `a₂ = 1`, `aₙ = 0` for `n ≠ 2`, witnessing the failure of the
discrete change-of-variable inequality without antitonicity. -/
def covCounterexampleSeq (n : ℕ) : ℂ :=
  if n = 2 then 1 else 0

/-- Evaluation of `covCounterexampleSeq`. -/
@[simp]
theorem covCounterexampleSeq_apply (n : ℕ) :
    covCounterexampleSeq n = if n = 2 then 1 else 0 :=
  rfl

/-- `covCounterexampleSeq` vanishes at `0` (satisfying the Dirichlet condition). -/
theorem covCounterexampleSeq_zero_eq_zero : covCounterexampleSeq 0 = 0 := by
  simp

/-- `covCounterexampleSeq` belongs to `ℓ¹`. -/
theorem memℓp_one_covCounterexampleSeq : Memℓp covCounterexampleSeq 1 := by
  refine memℓp_gen ?_
  have h : (fun n : ℕ ↦ ‖covCounterexampleSeq n‖ ^ (1 : ℝ≥0∞).toReal) =
      fun n : ℕ ↦ if n = 2 then (1 : ℝ) else 0 := by
    ext n
    by_cases hn : n = 2 <;> simp [hn]
  rw [h]
  exact summable_of_ne_finset_zero (s := {2}) fun n hn ↦ by
    simp only [Finset.mem_singleton] at hn
    simp [hn]

private theorem tsum_norm_covCounterexampleSeq :
    ∑' n : ℕ, ‖covCounterexampleSeq n‖ = 1 := by
  have h : (fun n : ℕ ↦ ‖covCounterexampleSeq n‖) = fun n : ℕ ↦ if n = 2 then (1 : ℝ) else 0 := by
    ext n
    by_cases hn : n = 2 <;> simp [hn]
  rw [h, tsum_ite_eq]

private theorem tsum_floor_covCounterexampleSeq {s : ℝ} (hs : 0 < s) :
    ∑' n : ℕ, ‖covCounterexampleSeq ⌊((n + 1 : ℕ) : ℝ) * s⌋₊‖ =
      ((covIndexSet 2 s).card : ℝ) := by
  rw [tsum_norm_floor_mul_eq_tsum_card_covIndexSet memℓp_one_covCounterexampleSeq hs]
  have h : (fun m : ℕ ↦ ((covIndexSet m s).card : ℝ) * ‖covCounterexampleSeq m‖) =
      fun m : ℕ ↦ if m = 2 then ((covIndexSet 2 s).card : ℝ) else 0 := by
    ext m
    by_cases hm : m = 2 <;> simp [hm]
  rw [h, tsum_ite_eq]

private theorem covIndexSet_card_two_rat : (covIndexSet 2 (2 / 3)).card = 2 := by
  have hceil2 : ⌈((2 : ℕ) : ℝ) / (2 / 3)⌉₊ = 3 := by norm_num
  have hceil3 : ⌈((2 + 1 : ℕ) : ℝ) / (2 / 3)⌉₊ = 5 := by
    refine (Nat.ceil_eq_iff (by norm_num)).2 ?_
    norm_num
  rw [covIndexSet_def, hceil2, hceil3, Nat.card_Ico]
  decide

/-- Rational counterexample at `s = 2 / 3`:
`s * ∑' n, ‖a ⌊(n + 1) * s⌋₊‖ = 4 / 3 > 1 = ∑' n, ‖a n‖`. -/
theorem fact_cov_counterexample_rational :
    (2 / 3 : ℝ) * ∑' n : ℕ, ‖covCounterexampleSeq ⌊((n + 1 : ℕ) : ℝ) * (2 / 3)⌋₊‖ = 4 / 3 ∧
      1 < (2 / 3 : ℝ) * ∑' n : ℕ, ‖covCounterexampleSeq ⌊((n + 1 : ℕ) : ℝ) * (2 / 3)⌋₊‖ := by
  have hs : (0 : ℝ) < 2 / 3 := by norm_num
  rw [tsum_floor_covCounterexampleSeq hs, covIndexSet_card_two_rat]
  norm_num

/-- Irrational counterexample at `s = (√2)⁻¹ ∈ (0, 1]`:
`1 < s * ∑' n, ‖covCounterexampleSeq ⌊(n + 1) * s⌋₊‖`. -/
theorem fact_cov_counterexample_irrational :
    let s : ℝ := (Real.sqrt 2)⁻¹
    0 < s ∧ s ≤ 1 ∧ Irrational s ∧
      1 < s * ∑' n : ℕ, ‖covCounterexampleSeq ⌊((n + 1 : ℕ) : ℝ) * s⌋₊‖ := by
  dsimp only
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsqrt_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs_pos : 0 < (Real.sqrt 2)⁻¹ := inv_pos.2 hsqrt_pos
  have hs_le : (Real.sqrt 2)⁻¹ ≤ 1 := by
    rw [inv_le_one_iff₀]
    right
    nlinarith
  have hs_irr : Irrational (Real.sqrt 2)⁻¹ := irrational_sqrt_two.inv
  have hceil2 : ⌈((2 : ℕ) : ℝ) / (Real.sqrt 2)⁻¹⌉₊ = 3 := by
    refine (Nat.ceil_eq_iff (by norm_num)).2 ?_
    rw [div_inv_eq_mul]
    push_cast
    exact ⟨by nlinarith, by nlinarith⟩
  have hceil3 : ⌈((2 + 1 : ℕ) : ℝ) / (Real.sqrt 2)⁻¹⌉₊ = 5 := by
    refine (Nat.ceil_eq_iff (by norm_num)).2 ?_
    rw [div_inv_eq_mul]
    push_cast
    exact ⟨by nlinarith, by nlinarith⟩
  have hcard : (covIndexSet 2 (Real.sqrt 2)⁻¹).card = 2 := by
    rw [covIndexSet_def, hceil2, hceil3, Nat.card_Ico]
    decide
  refine ⟨hs_pos, hs_le, hs_irr, ?_⟩
  rw [tsum_floor_covCounterexampleSeq hs_pos, hcard]
  have hprod : (Real.sqrt 2)⁻¹ * ((2 : ℕ) : ℝ) = Real.sqrt 2 := by
    calc
      (Real.sqrt 2)⁻¹ * ((2 : ℕ) : ℝ)
          = (Real.sqrt 2)⁻¹ * (Real.sqrt 2 * Real.sqrt 2) := by rw [Nat.cast_ofNat, hsqrt_sq]
      _ = Real.sqrt 2 := inv_mul_cancel_left₀ hsqrt_pos.ne' _
  rw [hprod]
  nlinarith

/-- Counterexample at `s = 2`: `2 * ∑' n, ‖covCounterexampleSeq ⌊(n + 1) * 2⌋₊‖ = 2 > 1`. -/
theorem fact_cov_counterexample_two :
    1 < (2 : ℝ) * ∑' n : ℕ, ‖covCounterexampleSeq ⌊((n + 1 : ℕ) : ℝ) * 2⌋₊‖ := by
  have hs : (0 : ℝ) < 2 := by norm_num
  rw [tsum_floor_covCounterexampleSeq hs]
  have hceil2 : ⌈((2 : ℕ) : ℝ) / 2⌉₊ = 1 := by norm_num
  have hceil3 : ⌈((2 + 1 : ℕ) : ℝ) / 2⌉₊ = 2 := by
    refine (Nat.ceil_eq_iff (by norm_num)).2 ?_
    norm_num
  have hcard : (covIndexSet 2 2).card = 1 := by
    rw [covIndexSet_def, hceil2, hceil3, Nat.card_Ico]
    decide
  rw [hcard]
  norm_num

private theorem decreasingRearrangement_covCounterexampleSeq (n : ℕ) :
    TauCeti.decreasingRearrangement (fun k : ℕ ↦ ‖covCounterexampleSeq k‖) n =
      if n = 0 then 1 else 0 := by
  let r : ℕ → ℝ := fun k ↦ ‖covCounterexampleSeq k‖
  have hbdd : BddAbove (Set.range r) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    by_cases hk : k = 2 <;> simp [r, hk]
  rcases n with _ | n
  · refine le_antisymm ?_ ?_
    · refine TauCeti.decreasingRearrangement_le_of_card_le (s := ∅) zero_le_one (by simp)
        fun k _ ↦ ?_
      by_cases hk : k = 2 <;> simp [hk]
    · refine TauCeti.le_decreasingRearrangement hbdd (s := {2}) rfl fun k hk ↦ ?_
      rw [Finset.mem_singleton.1 hk]
      simp [r]
  · refine le_antisymm ?_ (TauCeti.decreasingRearrangement_nonneg (n + 1))
    refine TauCeti.decreasingRearrangement_le_of_card_le (s := {2}) le_rfl (by simp) fun k hk ↦ ?_
    rw [Finset.mem_singleton] at hk
    simp [hk]

/-- Refutation of the unweighted rearrangement reduction claim: passing from `covCounterexampleSeq`
to its decreasing rearrangement `b` preserves the `ℓ¹` sum `∑' n, ‖b n‖ = ∑' n, ‖a n‖ = 1`
while strictly decreasing the change-of-variable sum at `s = 2 / 3` (`1 < 2`). -/
theorem rearrangement_reduction_cov_counterexample :
    let b : ℕ → ℂ := fun n ↦
      (TauCeti.decreasingRearrangement (fun k ↦ ‖covCounterexampleSeq k‖) n : ℂ)
    ∑' n : ℕ, ‖b n‖ = ∑' n : ℕ, ‖covCounterexampleSeq n‖ ∧
      ∑' n : ℕ, ‖b ⌊((n + 1 : ℕ) : ℝ) * (2 / 3)⌋₊‖ <
        ∑' n : ℕ, ‖covCounterexampleSeq ⌊((n + 1 : ℕ) : ℝ) * (2 / 3)⌋₊‖ := by
  intro b
  have hb_eq (n : ℕ) : b n = if n = 0 then (1 : ℂ) else 0 := by
    dsimp only [b]
    rw [decreasingRearrangement_covCounterexampleSeq]
    split_ifs <;> simp
  have hb_norm (n : ℕ) : ‖b n‖ = if n = 0 then (1 : ℝ) else 0 := by
    rw [hb_eq n]
    split_ifs <;> simp
  have hb_mem : Memℓp b 1 := by
    refine memℓp_gen ?_
    have h : (fun n : ℕ ↦ ‖b n‖ ^ (1 : ℝ≥0∞).toReal) =
        fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 0 := by
      ext n
      rw [hb_norm n]
      split_ifs <;> simp
    rw [h]
    exact summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
      simp only [Finset.mem_singleton] at hn
      simp [hn]
  have hsum_b : ∑' n : ℕ, ‖b n‖ = 1 := by
    simp_rw [hb_norm]
    rw [tsum_ite_eq]
  have hs : (0 : ℝ) < 2 / 3 := by norm_num
  have hcov_b : ∑' n : ℕ, ‖b ⌊((n + 1 : ℕ) : ℝ) * (2 / 3)⌋₊‖ = 1 := by
    rw [tsum_norm_floor_mul_eq_tsum_card_covIndexSet hb_mem hs]
    have hfun :
        (fun m : ℕ ↦ ((covIndexSet m (2 / 3)).card : ℝ) * ‖b m‖) =
          fun m : ℕ ↦ if m = 0 then ((covIndexSet 0 (2 / 3)).card : ℝ) else 0 := by
      ext m
      rw [hb_norm m]
      split_ifs with hm <;> simp [hm]
    have hceil0 : ⌈((0 : ℕ) : ℝ) / (2 / 3)⌉₊ = 0 := by norm_num
    have hceil1 : ⌈((0 + 1 : ℕ) : ℝ) / (2 / 3)⌉₊ = 2 := by
      refine (Nat.ceil_eq_iff (by norm_num)).2 ?_
      norm_num
    have hcard0 : (covIndexSet 0 (2 / 3)).card = 1 := by
      rw [covIndexSet_def, hceil0, hceil1, Nat.card_Ico]
      decide
    rw [hfun, tsum_ite_eq, hcard0, Nat.cast_one]
  have hcov_a : ∑' n : ℕ, ‖covCounterexampleSeq ⌊((n + 1 : ℕ) : ℝ) * (2 / 3)⌋₊‖ = 2 := by
    rw [tsum_floor_covCounterexampleSeq hs, covIndexSet_card_two_rat]
    norm_num
  exact ⟨hsum_b.trans tsum_norm_covCounterexampleSeq.symm, by rw [hcov_b, hcov_a]; norm_num⟩

end Counterexamples

end Papers.arxiv_2307_04971
