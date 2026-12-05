module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. H. Saker, A. I. Saied, R. P. Agarwal,
   "Discrete Rubio de Francia extrapolation theorem via factorization of weights and iterated
   algorithms", arXiv:2304.14250 (v1), https://arxiv.org/abs/2304.14250. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.PNat.Interval
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.PNat.Equiv

/-!
# Discrete Weighted Sequence Spaces and Prefix Hardy–Littlewood Maximal Operator

This file develops the core definitions and foundational inequalities for discrete harmonic
analysis on `ℕ+` ($\mathbb{Z}_+ = \{1, 2, 3, \dots\}$) under standard Lean axioms:

1. **Prefix intervals and positive weights**: prefix intervals $\{1, \dots, n\}$ in $\mathbb{Z}_+$
   (`prefixInterval`), strictly positive discrete weights (`IsPositiveWeight`), and Kronecker
   coordinate sequences (`kroneckerSeq`).
2. **Weighted $\ell_p(w)$ spaces**: extended power sums (`weightedPowerSum`), extended $\ell_p(w)$
   quasinorms (`weightedLpENorm`), membership (`MemWeightedLp`), real-valued norms
   (`weightedLpNorm`), finite and countable Hölder and Minkowski inequalities, positive unit-norm
   witnesses, and the dual supremum characterization of the $\ell_p(w)$ norm.
3. **Prefix Hardy–Littlewood maximal operator**: extended and real-valued prefix maximal operators
   (`prefixMaximalENorm`, `prefixMaximal`), sublinearity, countable subadditivity, and divergence
   of the unweighted $\ell_1$ sum on the first Kronecker basis sequence.

## Main declarations

- `Papers.«arxiv-2304.14250».prefixInterval`, `Papers.«arxiv-2304.14250».IsPositiveWeight`,
  `Papers.«arxiv-2304.14250».kroneckerSeq`
- `Papers.«arxiv-2304.14250».weightedPowerSum`, `Papers.«arxiv-2304.14250».weightedLpENorm`,
  `Papers.«arxiv-2304.14250».MemWeightedLp`, `Papers.«arxiv-2304.14250».weightedLpNorm`
- `Papers.«arxiv-2304.14250».weighted_holder_finset`,
  `Papers.«arxiv-2304.14250».unweighted_holder_finset`,
  `Papers.«arxiv-2304.14250».ennreal_tsum_mul_le_Lp_mul_Lq`,
  `Papers.«arxiv-2304.14250».tsum_ofReal_mul_le_weightedLpENorm`,
  `Papers.«arxiv-2304.14250».weightedLpENorm_add_le`,
  `Papers.«arxiv-2304.14250».weightedLpENorm_tsum_le`,
  `Papers.«arxiv-2304.14250».weightedLpNorm_tsum_le`,
  `Papers.«arxiv-2304.14250».exists_isPositiveWeight_weightedLpNorm_eq_one`,
  `Papers.«arxiv-2304.14250».weightedLpENorm_le_of_forall_dual_le`
- `Papers.«arxiv-2304.14250».prefixMaximalENorm`, `Papers.«arxiv-2304.14250».prefixMaximal`

## Source correspondence

- Section 1 (`main.tex`, lines 407–445): definitions of discrete
  prefix intervals $J = \{1, \dots, n\} \subset \mathbb{Z}_+$, weighted sequence norms
  $\|f\|_{\ell_p(w)}$, and the discrete prefix Hardy–Littlewood maximal operator $\mathcal{M}f$.

## Statement notes

- In Section 1 (`main.tex`, lines 418–434), the display for $\mathcal{M}f(n)$ reuses the argument
  symbol $n$ as the supremum dummy index with strict inequality $n > 1$; throughout Sections 2–3
  (`main.tex`, lines 831–1025) the paper uses the standard prefix supremum
  $\mathcal{M}f(k) = \sup_{n \ge k} \frac{1}{n}\sum_{j=1}^n |f(j)|$, which we adopt directly.
-/

@[expose] public section

open scoped ENNReal

namespace Papers.arxiv_2304_14250

/-! ### Section 1: Prefix intervals, positive weights, and Kronecker sequences -/

/-- The discrete prefix interval $\{1, 2, \dots, n\} \subset \mathbb{Z}_+$ on `ℕ+`. -/
def prefixInterval (n : ℕ+) : Finset ℕ+ := Finset.Icc 1 n

/-- Definitional unfolding of `prefixInterval`. -/
theorem prefixInterval_def (n : ℕ+) : prefixInterval n = Finset.Icc 1 n := rfl

/-- Membership in `prefixInterval n` is equivalent to `k ≤ n`. -/
@[simp, grind =]
theorem mem_prefixInterval {n k : ℕ+} : k ∈ prefixInterval n ↔ k ≤ n := by simp [prefixInterval]

/-- The cardinality of `prefixInterval n` equals `n`. -/
@[simp]
theorem card_prefixInterval (n : ℕ+) : (prefixInterval n).card = (n : ℕ) := by simp [prefixInterval]

/-- Every prefix interval `prefixInterval n` is nonempty. -/
theorem prefixInterval_nonempty (n : ℕ+) : (prefixInterval n).Nonempty := ⟨1, by simp⟩

/-- Every `n : ℕ+` belongs to `prefixInterval n`. -/
theorem self_mem_prefixInterval (n : ℕ+) : n ∈ prefixInterval n := by simp

/-- The index `1` belongs to every `prefixInterval n`. -/
theorem one_mem_prefixInterval (n : ℕ+) : 1 ∈ prefixInterval n := by simp

/-- The first prefix interval `prefixInterval 1` is the singleton `{1}`. -/
@[simp]
theorem prefixInterval_one : prefixInterval 1 = {1} := by simp [prefixInterval]

/-- Monotonicity of `prefixInterval` with respect to inclusion. -/
theorem prefixInterval_mono {m n : ℕ+} (hmn : m ≤ n) :
    prefixInterval m ⊆ prefixInterval n :=
  fun _ hk ↦ mem_prefixInterval.mpr ((mem_prefixInterval.mp hk).trans hmn)

/-- Summing a constant `c` over `prefixInterval n` yields `n * c`. -/
theorem sum_const_prefixInterval (n : ℕ+) (c : ℝ) :
    ∑ _k ∈ prefixInterval n, c = (n : ℝ) * c := by simp

/-- A discrete weight on `ℕ+` is strictly positive if `0 < w k` at every coordinate `k`. -/
def IsPositiveWeight (w : ℕ+ → ℝ) : Prop := ∀ k : ℕ+, 0 < w k

/-- Definitional unfolding of `IsPositiveWeight`. -/
theorem isPositiveWeight_def (w : ℕ+ → ℝ) : IsPositiveWeight w ↔ ∀ k : ℕ+, 0 < w k := Iff.rfl

/-- Pointwise characterization of `IsPositiveWeight`. -/
@[simp, grind =]
theorem isPositiveWeight_iff {w : ℕ+ → ℝ} : IsPositiveWeight w ↔ ∀ k : ℕ+, 0 < w k := Iff.rfl

/-- Pointwise positivity of an `IsPositiveWeight` sequence. -/
theorem IsPositiveWeight.pos {w : ℕ+ → ℝ} (hw : IsPositiveWeight w) (k : ℕ+) : 0 < w k := hw k

/-- Pointwise nonnegativity of an `IsPositiveWeight` sequence. -/
theorem IsPositiveWeight.nonneg {w : ℕ+ → ℝ} (hw : IsPositiveWeight w) (k : ℕ+) : 0 ≤ w k :=
  (hw k).le

/-- Pointwise nonvanishing of an `IsPositiveWeight` sequence. -/
theorem IsPositiveWeight.ne_zero {w : ℕ+ → ℝ} (hw : IsPositiveWeight w) (k : ℕ+) : w k ≠ 0 :=
  (hw k).ne'

/-- Constant sequences with `0 < c` are positive weights. -/
theorem isPositiveWeight_const {c : ℝ} (hc : 0 < c) : IsPositiveWeight (fun _ ↦ c) := fun _ ↦ hc

/-- Pointwise products of positive weights are positive weights. -/
theorem IsPositiveWeight.mul {w₁ w₂ : ℕ+ → ℝ} (hw₁ : IsPositiveWeight w₁)
    (hw₂ : IsPositiveWeight w₂) : IsPositiveWeight (fun k ↦ w₁ k * w₂ k) :=
  fun k ↦ mul_pos (hw₁ k) (hw₂ k)

/-- Pointwise quotients of positive weights are positive weights. -/
theorem IsPositiveWeight.div {w₁ w₂ : ℕ+ → ℝ} (hw₁ : IsPositiveWeight w₁)
    (hw₂ : IsPositiveWeight w₂) : IsPositiveWeight (fun k ↦ w₁ k / w₂ k) :=
  fun k ↦ div_pos (hw₁ k) (hw₂ k)

/-- Pointwise reciprocals of positive weights are positive weights. -/
theorem IsPositiveWeight.inv {w : ℕ+ → ℝ} (hw : IsPositiveWeight w) :
    IsPositiveWeight (fun k ↦ (w k)⁻¹) := fun k ↦ inv_pos.mpr (hw k)

/-- Pointwise real powers of positive weights are positive weights. -/
theorem IsPositiveWeight.rpow {w : ℕ+ → ℝ} (hw : IsPositiveWeight w) (α : ℝ) :
    IsPositiveWeight (fun k ↦ (w k) ^ α) := fun k ↦ Real.rpow_pos_of_pos (hw k) α

/-- Prefix sums of a positive weight are strictly positive. -/
theorem IsPositiveWeight.sum_prefixInterval_pos {w : ℕ+ → ℝ} (hw : IsPositiveWeight w) (n : ℕ+) :
    0 < ∑ k ∈ prefixInterval n, w k :=
  Finset.sum_pos (fun k _ ↦ hw k) (prefixInterval_nonempty n)

/-- Prefix sums of a positive weight are nonnegative. -/
theorem IsPositiveWeight.sum_prefixInterval_nonneg {w : ℕ+ → ℝ} (hw : IsPositiveWeight w)
    (n : ℕ+) : 0 ≤ ∑ k ∈ prefixInterval n, w k := (hw.sum_prefixInterval_pos n).le

/-- The Kronecker basis sequence $\delta_m$ on `ℕ+`, equal to `1` at `m` and `0` elsewhere. -/
def kroneckerSeq (m : ℕ+) (k : ℕ+) : ℝ := if k = m then 1 else 0

/-- Definitional unfolding of `kroneckerSeq`. -/
theorem kroneckerSeq_def (m k : ℕ+) : kroneckerSeq m k = if k = m then 1 else 0 := rfl

/-- Evaluation of `kroneckerSeq m` at `m`. -/
@[simp, grind =]
theorem kroneckerSeq_self (m : ℕ+) : kroneckerSeq m m = 1 := by simp [kroneckerSeq]

/-- Evaluation of `kroneckerSeq m` away from `m`. -/
theorem kroneckerSeq_of_ne {m k : ℕ+} (h : k ≠ m) : kroneckerSeq m k = 0 := by
  simp [kroneckerSeq, h]

/-- Pointwise nonnegativity of `kroneckerSeq`. -/
theorem kroneckerSeq_nonneg (m k : ℕ+) : 0 ≤ kroneckerSeq m k := by
  unfold kroneckerSeq; split_ifs <;> norm_num

/-! ### Section 2: Weighted `ℓ^p(w)` extended sums, norms, Hölder, Minkowski, and duality -/

/-- The extended weighted $p$-th power series $\sum_{k=1}^\infty w(k) |f(k)|^p$ in `ℝ≥0∞`. -/
noncomputable def weightedPowerSum (p : ℝ) (w f : ℕ+ → ℝ) : ℝ≥0∞ :=
  ∑' k : ℕ+, ENNReal.ofReal (w k * |f k| ^ p)

/-- The extended $\ell_p(w)$ quasinorm $(\sum_{k=1}^\infty w(k) |f(k)|^p)^{1/p}$ in `ℝ≥0∞`. -/
noncomputable def weightedLpENorm (p : ℝ) (w f : ℕ+ → ℝ) : ℝ≥0∞ :=
  (weightedPowerSum p w f) ^ (1 / p)

/-- Membership in the discrete weighted space $\ell_p(w)$ via finiteness of `weightedLpENorm`. -/
def MemWeightedLp (p : ℝ) (w f : ℕ+ → ℝ) : Prop := weightedLpENorm p w f < ⊤

/-- The real-valued $\ell_p(w)$ norm `(weightedLpENorm p w f).toReal`. -/
noncomputable def weightedLpNorm (p : ℝ) (w f : ℕ+ → ℝ) : ℝ := (weightedLpENorm p w f).toReal

/-- Definitional unfolding of `weightedPowerSum`. -/
theorem weightedPowerSum_def (p : ℝ) (w f : ℕ+ → ℝ) :
    weightedPowerSum p w f = ∑' k : ℕ+, ENNReal.ofReal (w k * |f k| ^ p) := rfl

/-- Definitional unfolding of `weightedLpENorm`. -/
theorem weightedLpENorm_def (p : ℝ) (w f : ℕ+ → ℝ) :
    weightedLpENorm p w f = (weightedPowerSum p w f) ^ (1 / p) := rfl

/-- Definitional unfolding of `MemWeightedLp`. -/
theorem memWeightedLp_def (p : ℝ) (w f : ℕ+ → ℝ) :
    MemWeightedLp p w f ↔ weightedLpENorm p w f < ⊤ := Iff.rfl

/-- Characterization of `MemWeightedLp` via `weightedLpENorm`. -/
@[grind =]
theorem memWeightedLp_iff {p : ℝ} {w f : ℕ+ → ℝ} :
    MemWeightedLp p w f ↔ weightedLpENorm p w f < ⊤ := Iff.rfl

/-- Definitional unfolding of `weightedLpNorm`. -/
theorem weightedLpNorm_def (p : ℝ) (w f : ℕ+ → ℝ) :
    weightedLpNorm p w f = (weightedLpENorm p w f).toReal := rfl

/-- Pointwise congruence for `weightedPowerSum` when the weighted $p$-th powers agree. -/
theorem weightedPowerSum_congr {p₁ p₂ : ℝ} {w₁ w₂ f₁ f₂ : ℕ+ → ℝ}
    (h : ∀ k : ℕ+, w₁ k * |f₁ k| ^ p₁ = w₂ k * |f₂ k| ^ p₂) :
    weightedPowerSum p₁ w₁ f₁ = weightedPowerSum p₂ w₂ f₂ := by simp only [weightedPowerSum, h]

/-- Pointwise congruence for `weightedLpENorm` at fixed exponent `p`. -/
theorem weightedLpENorm_congr {p : ℝ} {w₁ w₂ f₁ f₂ : ℕ+ → ℝ}
    (h : ∀ k : ℕ+, w₁ k * |f₁ k| ^ p = w₂ k * |f₂ k| ^ p) :
    weightedLpENorm p w₁ f₁ = weightedLpENorm p w₂ f₂ := by
  rw [weightedLpENorm, weightedLpENorm, weightedPowerSum_congr h]

/-- Pointwise congruence for `weightedLpNorm` at fixed exponent `p`. -/
theorem weightedLpNorm_congr {p : ℝ} {w₁ w₂ f₁ f₂ : ℕ+ → ℝ}
    (h : ∀ k : ℕ+, w₁ k * |f₁ k| ^ p = w₂ k * |f₂ k| ^ p) :
    weightedLpNorm p w₁ f₁ = weightedLpNorm p w₂ f₂ := by
  rw [weightedLpNorm, weightedLpNorm, weightedLpENorm_congr h]

/-- Scaling identity $\sum_k w(k) (|f(k)|^r)^{p/r} = \sum_k w(k) |f(k)|^p$ for $r > 0$. -/
theorem weightedPowerSum_rpow {p r : ℝ} (hr : 0 < r) (w f : ℕ+ → ℝ) :
    weightedPowerSum (p / r) w (fun k ↦ |f k| ^ r) = weightedPowerSum p w f := by
  refine weightedPowerSum_congr fun k ↦ ?_
  rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (f k)) r),
    ← Real.rpow_mul (abs_nonneg (f k)), mul_div_cancel₀ p hr.ne']

/-- Invariance of `weightedPowerSum` under coordinatewise absolute value. -/
@[simp]
theorem weightedPowerSum_abs (p : ℝ) (w f : ℕ+ → ℝ) :
    weightedPowerSum p w (fun k ↦ |f k|) = weightedPowerSum p w f := by simp [weightedPowerSum]

/-- Invariance of `weightedLpENorm` under coordinatewise absolute value. -/
@[simp]
theorem weightedLpENorm_abs (p : ℝ) (w f : ℕ+ → ℝ) :
    weightedLpENorm p w (fun k ↦ |f k|) = weightedLpENorm p w f := by simp [weightedLpENorm]

/-- Invariance of `MemWeightedLp` under coordinatewise absolute value. -/
@[simp]
theorem memWeightedLp_abs (p : ℝ) (w f : ℕ+ → ℝ) :
    MemWeightedLp p w (fun k ↦ |f k|) ↔ MemWeightedLp p w f := by simp [MemWeightedLp]

/-- Invariance of `weightedLpNorm` under coordinatewise absolute value. -/
@[simp]
theorem weightedLpNorm_abs (p : ℝ) (w f : ℕ+ → ℝ) :
    weightedLpNorm p w (fun k ↦ |f k|) = weightedLpNorm p w f := by simp [weightedLpNorm]

/-- Invariance of `weightedPowerSum` under negation. -/
@[simp, grind =]
theorem weightedPowerSum_neg (p : ℝ) (w f : ℕ+ → ℝ) :
    weightedPowerSum p w (-f) = weightedPowerSum p w f := by simp [weightedPowerSum]

/-- Invariance of `weightedLpENorm` under negation. -/
@[simp, grind =]
theorem weightedLpENorm_neg (p : ℝ) (w f : ℕ+ → ℝ) :
    weightedLpENorm p w (-f) = weightedLpENorm p w f := by simp [weightedLpENorm]

/-- Invariance of `MemWeightedLp` under negation. -/
@[simp, grind =]
theorem memWeightedLp_neg (p : ℝ) (w f : ℕ+ → ℝ) :
    MemWeightedLp p w (-f) ↔ MemWeightedLp p w f := by simp [MemWeightedLp]

/-- Invariance of `weightedLpNorm` under negation. -/
@[simp, grind =]
theorem weightedLpNorm_neg (p : ℝ) (w f : ℕ+ → ℝ) :
    weightedLpNorm p w (-f) = weightedLpNorm p w f := by simp [weightedLpNorm]

/-- Evaluation of `weightedPowerSum` at the zero sequence when `p ≠ 0`. -/
@[simp]
theorem weightedPowerSum_zero {p : ℝ} (hp : p ≠ 0) (w : ℕ+ → ℝ) :
    weightedPowerSum p w 0 = 0 := by simp [weightedPowerSum, Real.zero_rpow hp]

/-- Evaluation of `weightedLpENorm` at the zero sequence when `0 < p`. -/
@[simp]
theorem weightedLpENorm_zero {p : ℝ} (hp : 0 < p) (w : ℕ+ → ℝ) :
    weightedLpENorm p w 0 = 0 := by
  rw [weightedLpENorm, weightedPowerSum_zero hp.ne', ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp)]

/-- The zero sequence belongs to `MemWeightedLp p w` for every `0 < p`. -/
@[simp]
theorem memWeightedLp_zero {p : ℝ} (hp : 0 < p) (w : ℕ+ → ℝ) : MemWeightedLp p w 0 := by
  rw [MemWeightedLp, weightedLpENorm_zero hp]; exact ENNReal.zero_lt_top

/-- Evaluation of `weightedLpNorm` at the zero sequence when `0 < p`. -/
@[simp]
theorem weightedLpNorm_zero {p : ℝ} (hp : 0 < p) (w : ℕ+ → ℝ) :
    weightedLpNorm p w 0 = 0 := by rw [weightedLpNorm, weightedLpENorm_zero hp, ENNReal.toReal_zero]

/-- Scalar homogeneity of `weightedPowerSum` for `0 ≤ p`. -/
theorem weightedPowerSum_smul {p : ℝ} (_hp : 0 ≤ p) (c : ℝ) (w f : ℕ+ → ℝ) :
    weightedPowerSum p w (c • f) = ENNReal.ofReal (|c| ^ p) * weightedPowerSum p w f := by
  unfold weightedPowerSum; rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg (f k)),
    ← mul_assoc, mul_comm (w k) (|c| ^ p), mul_assoc,
    ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg c) p)]

/-- Scalar homogeneity of `weightedLpENorm` for `0 < p`. -/
@[simp]
theorem weightedLpENorm_smul {p : ℝ} (hp : 0 < p) (c : ℝ) (w f : ℕ+ → ℝ) :
    weightedLpENorm p w (c • f) = ENNReal.ofReal |c| * weightedLpENorm p w f := by
  have h1p : 0 ≤ 1 / p := (one_div_pos.mpr hp).le
  rw [weightedLpENorm, weightedPowerSum_smul hp.le, ENNReal.mul_rpow_of_nonneg _ _ h1p,
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (abs_nonneg c) p) h1p,
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one, weightedLpENorm]

/-- Closure of `MemWeightedLp` under scalar multiplication for `0 < p`. -/
theorem MemWeightedLp.smul {p : ℝ} (hp : 0 < p) {w f : ℕ+ → ℝ} (hf : MemWeightedLp p w f)
    (c : ℝ) : MemWeightedLp p w (c • f) := by
  rw [MemWeightedLp, weightedLpENorm_smul hp]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf

/-- Scalar homogeneity of `weightedLpNorm` for `0 < p`. -/
@[simp]
theorem weightedLpNorm_smul {p : ℝ} (hp : 0 < p) (c : ℝ) (w f : ℕ+ → ℝ) :
    weightedLpNorm p w (c • f) = |c| * weightedLpNorm p w f := by
  rw [weightedLpNorm, weightedLpENorm_smul hp, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg c), weightedLpNorm]

/-- For a sequence supported inside a finite set `s`, `weightedPowerSum` reduces to a finite sum. -/
theorem weightedPowerSum_eq_sum_of_support_subset {p : ℝ} (hp : p ≠ 0) {s : Finset ℕ+}
    {w f : ℕ+ → ℝ} (hw : ∀ k ∈ s, 0 ≤ w k) (hf : ∀ k, k ∉ s → f k = 0) :
    weightedPowerSum p w f = ENNReal.ofReal (∑ k ∈ s, w k * |f k| ^ p) := by
  rw [weightedPowerSum, tsum_eq_sum fun k hk ↦ by simp [hf k hk, Real.zero_rpow hp],
    ENNReal.ofReal_sum_of_nonneg fun k hk ↦
      mul_nonneg (hw k hk) (Real.rpow_nonneg (abs_nonneg _) _)]

/-- Every sequence supported in a finite set belongs to `MemWeightedLp p w` for `0 < p`. -/
theorem memWeightedLp_of_support_subset {p : ℝ} (hp : 0 < p) {s : Finset ℕ+}
    {w f : ℕ+ → ℝ} (hw : ∀ k ∈ s, 0 ≤ w k) (hf : ∀ k, k ∉ s → f k = 0) :
    MemWeightedLp p w f := by
  rw [MemWeightedLp, weightedLpENorm, weightedPowerSum_eq_sum_of_support_subset hp.ne' hw hf]
  exact ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hp).le ENNReal.ofReal_ne_top

/-- For a sequence supported in `s`, `weightedLpNorm` reduces to the finite $\ell_p(w)$ norm. -/
theorem weightedLpNorm_eq_of_support_subset {p : ℝ} (hp : 0 < p) {s : Finset ℕ+}
    {w f : ℕ+ → ℝ} (hw : ∀ k ∈ s, 0 ≤ w k) (hf : ∀ k, k ∉ s → f k = 0) :
    weightedLpNorm p w f = (∑ k ∈ s, w k * |f k| ^ p) ^ (1 / p) := by
  have hsum_nn : 0 ≤ ∑ k ∈ s, w k * |f k| ^ p :=
    Finset.sum_nonneg fun k hk ↦ mul_nonneg (hw k hk) (Real.rpow_nonneg (abs_nonneg _) _)
  rw [weightedLpNorm, weightedLpENorm, weightedPowerSum_eq_sum_of_support_subset hp.ne' hw hf,
    ENNReal.ofReal_rpow_of_nonneg hsum_nn (one_div_pos.mpr hp).le,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hsum_nn _)]

/-- Evaluation of `weightedPowerSum` on `kroneckerSeq m` for `p ≠ 0`. -/
@[simp]
theorem weightedPowerSum_kroneckerSeq {p : ℝ} (hp : p ≠ 0) (w : ℕ+ → ℝ) (m : ℕ+) :
    weightedPowerSum p w (kroneckerSeq m) = ENNReal.ofReal (w m) := by
  rw [weightedPowerSum, tsum_eq_single m]
  · simp
  · intro k hk; simp [kroneckerSeq_of_ne hk, Real.zero_rpow hp]

/-- Evaluation of `weightedLpENorm` on `kroneckerSeq m` for `0 < p`. -/
@[simp]
theorem weightedLpENorm_kroneckerSeq {p : ℝ} (hp : 0 < p) (w : ℕ+ → ℝ) (m : ℕ+) :
    weightedLpENorm p w (kroneckerSeq m) = ENNReal.ofReal (w m) ^ (1 / p) := by
  rw [weightedLpENorm, weightedPowerSum_kroneckerSeq hp.ne']

/-- Every Kronecker basis sequence belongs to `MemWeightedLp p w` for `0 < p`. -/
@[simp]
theorem memWeightedLp_kroneckerSeq {p : ℝ} (hp : 0 < p) (w : ℕ+ → ℝ) (m : ℕ+) :
    MemWeightedLp p w (kroneckerSeq m) := by
  rw [MemWeightedLp, weightedLpENorm_kroneckerSeq hp]
  exact ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hp).le ENNReal.ofReal_ne_top

/-- Evaluation of `weightedLpNorm` on `kroneckerSeq m` for `0 < p` and positive weight `w`. -/
theorem weightedLpNorm_kroneckerSeq {p : ℝ} (hp : 0 < p) {w : ℕ+ → ℝ} (hw : IsPositiveWeight w)
    (m : ℕ+) : weightedLpNorm p w (kroneckerSeq m) = (w m) ^ (1 / p) := by
  rw [weightedLpNorm, weightedLpENorm_kroneckerSeq hp,
    ENNReal.ofReal_rpow_of_nonneg (hw.nonneg m) (one_div_pos.mpr hp).le,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (hw.nonneg m) _)]

/-- Raising `weightedLpENorm p w f` to power `p` recovers `weightedPowerSum p w f` for `0 < p`. -/
theorem weightedLpENorm_rpow_eq_weightedPowerSum {p : ℝ} (hp : 0 < p) (w f : ℕ+ → ℝ) :
    (weightedLpENorm p w f) ^ p = weightedPowerSum p w f := by
  rw [weightedLpENorm, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]

/-- For `0 < p`, `MemWeightedLp p w f` holds iff `weightedPowerSum p w f < ⊤`. -/
theorem memWeightedLp_iff_weightedPowerSum_lt_top {p : ℝ} (hp : 0 < p) {w f : ℕ+ → ℝ} :
    MemWeightedLp p w f ↔ weightedPowerSum p w f < ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hp).le h.ne⟩
  rw [← weightedLpENorm_rpow_eq_weightedPowerSum hp]
  exact ENNReal.rpow_lt_top_of_nonneg hp.le h.ne

/-- Nonnegativity of `weightedLpNorm`. -/
theorem weightedLpNorm_nonneg (p : ℝ) (w f : ℕ+ → ℝ) : 0 ≤ weightedLpNorm p w f :=
  ENNReal.toReal_nonneg

/-- Coercion of `weightedLpNorm` back to `ℝ≥0∞` when `MemWeightedLp p w f`. -/
theorem ofReal_weightedLpNorm {p : ℝ} {w f : ℕ+ → ℝ} (hf : MemWeightedLp p w f) :
    ENNReal.ofReal (weightedLpNorm p w f) = weightedLpENorm p w f := ENNReal.ofReal_toReal hf.ne

/-- Raising `weightedLpNorm p w f` to power `p` gives `(weightedPowerSum p w f).toReal`. -/
theorem weightedLpNorm_rpow_eq_toReal_weightedPowerSum {p : ℝ} (hp : 0 < p) (w f : ℕ+ → ℝ) :
    (weightedLpNorm p w f) ^ p = (weightedPowerSum p w f).toReal := by
  rw [weightedLpNorm, ENNReal.toReal_rpow, weightedLpENorm_rpow_eq_weightedPowerSum hp]

/-- Summability of `k ↦ w k * |f k| ^ p` in `ℝ` when `MemWeightedLp p w f`. -/
theorem MemWeightedLp.summable_weighted_rpow {p : ℝ} (hp : 0 < p) {w f : ℕ+ → ℝ}
    (hw : IsPositiveWeight w) (hf : MemWeightedLp p w f) :
    Summable (fun k : ℕ+ ↦ w k * |f k| ^ p) := by
  have hlt : weightedPowerSum p w f < ⊤ := (memWeightedLp_iff_weightedPowerSum_lt_top hp).mp hf
  exact (ENNReal.summable_toReal hlt.ne).congr fun k ↦
    ENNReal.toReal_ofReal (mul_nonneg (hw.nonneg k) (Real.rpow_nonneg (abs_nonneg _) _))

/-- Real series identity `∑' k, w k * |f k| ^ p = (weightedLpNorm p w f) ^ p` on `MemWeightedLp`. -/
theorem MemWeightedLp.tsum_weighted_rpow {p : ℝ} (hp : 0 < p) {w f : ℕ+ → ℝ}
    (hw : IsPositiveWeight w) (hf : MemWeightedLp p w f) :
    (∑' k : ℕ+, w k * |f k| ^ p) = (weightedLpNorm p w f) ^ p := by
  have hlt : weightedPowerSum p w f < ⊤ := (memWeightedLp_iff_weightedPowerSum_lt_top hp).mp hf
  rw [weightedLpNorm_rpow_eq_toReal_weightedPowerSum hp, weightedPowerSum,
    ENNReal.tsum_toReal_eq (fun k ↦ ne_top_of_tsum_ne_top hlt.ne k)]
  exact tsum_congr fun k ↦
    (ENNReal.toReal_ofReal (mul_nonneg (hw.nonneg k) (Real.rpow_nonneg (abs_nonneg _) _))).symm

/-- Definiteness of `weightedLpENorm` for `0 < p` and positive weight `w`. -/
theorem weightedLpENorm_eq_zero_iff {p : ℝ} (hp : 0 < p) {w : ℕ+ → ℝ} (hw : IsPositiveWeight w)
    {f : ℕ+ → ℝ} : weightedLpENorm p w f = 0 ↔ f = 0 := by
  have h1p : 0 < 1 / p := one_div_pos.mpr hp
  rw [weightedLpENorm, ENNReal.rpow_eq_zero_iff]
  simp only [h1p, not_lt_of_gt h1p, and_true, and_false, or_false, weightedPowerSum,
    tsum_eq_zero_iff, ENNReal.ofReal_eq_zero]
  refine ⟨fun h ↦ funext fun k ↦ ?_, ?_⟩
  · have hpow0 : |f k| ^ p = 0 := le_antisymm (nonpos_of_mul_nonpos_right (h k) (hw k))
      (Real.rpow_nonneg (abs_nonneg _) _)
    exact abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) hp.ne').mp hpow0)
  · rintro rfl k; simp [Real.zero_rpow hp.ne']

/-- Definiteness of `weightedLpNorm` on `MemWeightedLp p w` for `0 < p` and positive weight `w`. -/
theorem weightedLpNorm_eq_zero_iff {p : ℝ} (hp : 0 < p) {w : ℕ+ → ℝ} (hw : IsPositiveWeight w)
    {f : ℕ+ → ℝ} (hf : MemWeightedLp p w f) : weightedLpNorm p w f = 0 ↔ f = 0 := by
  rw [weightedLpNorm, ENNReal.toReal_eq_zero_iff, or_iff_left hf.ne,
    weightedLpENorm_eq_zero_iff hp hw]

/-- Strict positivity of `weightedLpNorm` for a nonzero sequence in `MemWeightedLp p w`. -/
theorem weightedLpNorm_pos_of_ne_zero {p : ℝ} (hp : 0 < p) {w : ℕ+ → ℝ} (hw : IsPositiveWeight w)
    {f : ℕ+ → ℝ} (hf : MemWeightedLp p w f) (hne : f ≠ 0) : 0 < weightedLpNorm p w f :=
  lt_of_le_of_ne (weightedLpNorm_nonneg p w f)
    (Ne.symm ((weightedLpNorm_eq_zero_iff hp hw hf).not.mpr hne))

/-- Monotonicity of `weightedPowerSum` in `|f| ≤ |g|` for `0 ≤ p` and nonnegative weight `w`. -/
theorem weightedPowerSum_mono {p : ℝ} (hp : 0 ≤ p) {w f g : ℕ+ → ℝ} (hw : ∀ k, 0 ≤ w k)
    (hfg : ∀ k, |f k| ≤ |g k|) : weightedPowerSum p w f ≤ weightedPowerSum p w g :=
  CompleteLattice.summable.tsum_le_tsum
    (fun k ↦ ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) (hfg k) hp) (hw k)))
    CompleteLattice.summable

/-- Monotonicity of `weightedLpENorm` in `|f| ≤ |g|` for `0 < p` and nonnegative weight `w`. -/
theorem weightedLpENorm_mono {p : ℝ} (hp : 0 < p) {w f g : ℕ+ → ℝ} (hw : ∀ k, 0 ≤ w k)
    (hfg : ∀ k, |f k| ≤ |g k|) : weightedLpENorm p w f ≤ weightedLpENorm p w g :=
  ENNReal.rpow_le_rpow (weightedPowerSum_mono hp.le hw hfg) (one_div_pos.mpr hp).le

/-- Lattice ideal property of `MemWeightedLp` under pointwise domination `|f| ≤ |g|`. -/
theorem MemWeightedLp.mono {p : ℝ} (hp : 0 < p) {w f g : ℕ+ → ℝ} (hw : ∀ k, 0 ≤ w k)
    (hg : MemWeightedLp p w g) (hfg : ∀ k, |f k| ≤ |g k|) : MemWeightedLp p w f :=
  lt_of_le_of_lt (weightedLpENorm_mono hp hw hfg) hg

/-- Monotonicity of `weightedLpNorm` in `|f| ≤ |g|` when `MemWeightedLp p w g`. -/
theorem weightedLpNorm_mono {p : ℝ} (hp : 0 < p) {w f g : ℕ+ → ℝ} (hw : ∀ k, 0 ≤ w k)
    (hg : MemWeightedLp p w g) (hfg : ∀ k, |f k| ≤ |g k|) :
    weightedLpNorm p w f ≤ weightedLpNorm p w g :=
  ENNReal.toReal_mono hg.ne (weightedLpENorm_mono hp hw hfg)

/-- Extended pointwise coordinate bound $w(k)^{1/p} |f(k)| \le \|f\|_{\ell_p(w)}$ in `ℝ≥0∞`. -/
theorem ofReal_coord_le_weightedLpENorm {p : ℝ} (hp : 0 < p) {w : ℕ+ → ℝ}
    (hw : IsPositiveWeight w) (f : ℕ+ → ℝ) (k : ℕ+) :
    ENNReal.ofReal (w k) ^ (1 / p) * ENNReal.ofReal |f k| ≤ weightedLpENorm p w f := by
  have h1p : 0 ≤ 1 / p := (one_div_pos.mpr hp).le
  have hle : ENNReal.ofReal (w k * |f k| ^ p) ≤ weightedPowerSum p w f :=
    le_tsum (fun j : ℕ+ ↦ ENNReal.ofReal (w j * |f j| ^ p)) k
  have hrpow := ENNReal.rpow_le_rpow hle h1p
  rwa [ENNReal.ofReal_mul (hw.nonneg k), ENNReal.mul_rpow_of_nonneg _ _ h1p,
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _) h1p,
    ← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one] at hrpow

/-- Real bound $|f(k)| \le \|f\|_{\ell_p(w)} / w(k)^{1/p}$ on `MemWeightedLp`. -/
theorem abs_le_weightedLpNorm_div_rpow {p : ℝ} (hp : 0 < p) {w : ℕ+ → ℝ}
    (hw : IsPositiveWeight w) {f : ℕ+ → ℝ} (hf : MemWeightedLp p w f) (k : ℕ+) :
    |f k| ≤ weightedLpNorm p w f / (w k) ^ (1 / p) := by
  have h1p : 0 ≤ 1 / p := (one_div_pos.mpr hp).le
  have hwk : 0 < (w k) ^ (1 / p) := Real.rpow_pos_of_pos (hw k) (1 / p)
  rw [le_div_iff₀' hwk]
  have hle := ENNReal.toReal_mono hf.ne (ofReal_coord_le_weightedLpENorm hp hw f k)
  rwa [ENNReal.toReal_mul, ENNReal.ofReal_rpow_of_nonneg (hw.nonneg k) h1p,
    ENNReal.toReal_ofReal hwk.le, ENNReal.toReal_ofReal (abs_nonneg _), ← weightedLpNorm] at hle

/-- Finite weighted Hölder inequality on `s : Finset ℕ+` for conjugate exponents `p, q`. -/
theorem weighted_holder_finset (s : Finset ℕ+) {p q : ℝ} (hpq : p.HolderConjugate q)
    {w f g : ℕ+ → ℝ} (hw : ∀ k ∈ s, 0 ≤ w k) (hf : ∀ k ∈ s, 0 ≤ f k) (hg : ∀ k ∈ s, 0 ≤ g k) :
    ∑ k ∈ s, w k * f k * g k ≤
      (∑ k ∈ s, w k * f k ^ p) ^ (1 / p) * (∑ k ∈ s, w k * g k ^ q) ^ (1 / q) := by
  have h1 : 1 / p + 1 / q = 1 := by simpa [one_div] using hpq.inv_add_inv_eq_one
  have hsum : ∑ k ∈ s, w k * f k * g k =
      ∑ k ∈ s, (w k ^ (1 / p) * f k) * (w k ^ (1 / q) * g k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hw_split : w k ^ (1 / p) * w k ^ (1 / q) = w k := by
      rw [← Real.rpow_add' (hw k hk) (by rw [h1]; exact one_ne_zero), h1, Real.rpow_one]
    calc
      w k * f k * g k = (w k ^ (1 / p) * w k ^ (1 / q)) * f k * g k := by rw [hw_split]
      _ = (w k ^ (1 / p) * f k) * (w k ^ (1 / q) * g k) := by ring
  rw [hsum]
  refine (Real.inner_le_Lp_mul_Lq_of_nonneg s hpq
    (fun k hk ↦ mul_nonneg (Real.rpow_nonneg (hw k hk) _) (hf k hk))
    (fun k hk ↦ mul_nonneg (Real.rpow_nonneg (hw k hk) _) (hg k hk))).trans_eq ?_
  congr 2 <;> refine Finset.sum_congr rfl fun k hk ↦ ?_
  · rw [Real.mul_rpow (Real.rpow_nonneg (hw k hk) _) (hf k hk),
      ← Real.rpow_mul (hw k hk), one_div_mul_cancel hpq.ne_zero, Real.rpow_one]
  · rw [Real.mul_rpow (Real.rpow_nonneg (hw k hk) _) (hg k hk),
      ← Real.rpow_mul (hw k hk), one_div_mul_cancel hpq.symm.ne_zero, Real.rpow_one]

/-- Finite weighted Hölder inequality on `s : Finset ℕ+` stated directly with `q = p / (p - 1)`. -/
theorem weighted_holder_finset_conj (s : Finset ℕ+) {p : ℝ} (hp : 1 < p)
    {w f g : ℕ+ → ℝ} (hw : ∀ k ∈ s, 0 ≤ w k) (hf : ∀ k ∈ s, 0 ≤ f k) (hg : ∀ k ∈ s, 0 ≤ g k) :
    ∑ k ∈ s, w k * f k * g k ≤
      (∑ k ∈ s, w k * f k ^ p) ^ (1 / p) *
        (∑ k ∈ s, w k * g k ^ (p / (p - 1))) ^ (1 / (p / (p - 1))) :=
  weighted_holder_finset s (.conjExponent hp) hw hf hg

/-- Unweighted finite Hölder inequality on `s : Finset ℕ+`. -/
theorem unweighted_holder_finset (s : Finset ℕ+) {p q : ℝ} (hpq : p.HolderConjugate q)
    {f g : ℕ+ → ℝ} (hf : ∀ k ∈ s, 0 ≤ f k) (hg : ∀ k ∈ s, 0 ≤ g k) :
    ∑ k ∈ s, f k * g k ≤
      (∑ k ∈ s, f k ^ p) ^ (1 / p) * (∑ k ∈ s, g k ^ q) ^ (1 / q) := by
  simpa using weighted_holder_finset s hpq (w := fun _ ↦ 1) (fun _ _ ↦ zero_le_one) hf hg

/-- General infinite-series Hölder inequality on `ℕ+` in `ℝ≥0∞`. -/
theorem ennreal_tsum_mul_le_Lp_mul_Lq {r t : ℝ} (hrt : r.HolderConjugate t) (u v : ℕ+ → ℝ≥0∞) :
    ∑' k : ℕ+, u k * v k ≤
      (∑' k : ℕ+, u k ^ r) ^ (1 / r) * (∑' k : ℕ+, v k ^ t) ^ (1 / t) := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ (ENNReal.inner_le_Lp_mul_Lq s u v hrt).trans ?_
  exact mul_le_mul' (ENNReal.rpow_le_rpow (sum_le_tsum s) (one_div_pos.mpr hrt.pos).le)
    (ENNReal.rpow_le_rpow (sum_le_tsum s) (one_div_pos.mpr hrt.symm.pos).le)

/-- Infinite-series weighted Hölder inequality on `ℕ+` in `ℝ≥0∞`. -/
theorem tsum_ofReal_mul_le_weightedLpENorm {p q : ℝ} (hpq : p.HolderConjugate q)
    {w : ℕ+ → ℝ} (hw : IsPositiveWeight w) (f g : ℕ+ → ℝ) :
    ∑' k : ℕ+, ENNReal.ofReal (w k * |f k| * |g k|) ≤
      weightedLpENorm p w f * weightedLpENorm q w g := by
  have h1 : 1 / p + 1 / q = 1 := by simpa [one_div] using hpq.inv_add_inv_eq_one
  let u : ℕ+ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (w k ^ (1 / p) * |f k|)
  let v : ℕ+ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (w k ^ (1 / q) * |g k|)
  have huv : ∀ k, ENNReal.ofReal (w k * |f k| * |g k|) = u k * v k := fun k ↦ by
    dsimp [u, v]
    rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (hw.nonneg k) _) (abs_nonneg _))]
    congr 1
    have hw_split : w k ^ (1 / p) * w k ^ (1 / q) = w k := by
      rw [← Real.rpow_add (hw k), h1, Real.rpow_one]
    calc
      w k * |f k| * |g k| = (w k ^ (1 / p) * w k ^ (1 / q)) * |f k| * |g k| := by rw [hw_split]
      _ = w k ^ (1 / p) * |f k| * (w k ^ (1 / q) * |g k|) := by ring
  have hu : ∀ k, u k ^ p = ENNReal.ofReal (w k * |f k| ^ p) := fun k ↦ by
    dsimp [u]
    rw [ENNReal.ofReal_rpow_of_nonneg
      (mul_nonneg (Real.rpow_nonneg (hw.nonneg k) _) (abs_nonneg _)) hpq.pos.le,
      Real.mul_rpow (Real.rpow_nonneg (hw.nonneg k) _) (abs_nonneg _),
      ← Real.rpow_mul (hw.nonneg k), one_div_mul_cancel hpq.ne_zero, Real.rpow_one]
  have hv : ∀ k, v k ^ q = ENNReal.ofReal (w k * |g k| ^ q) := fun k ↦ by
    dsimp [v]
    rw [ENNReal.ofReal_rpow_of_nonneg
      (mul_nonneg (Real.rpow_nonneg (hw.nonneg k) _) (abs_nonneg _)) hpq.symm.pos.le,
      Real.mul_rpow (Real.rpow_nonneg (hw.nonneg k) _) (abs_nonneg _),
      ← Real.rpow_mul (hw.nonneg k), one_div_mul_cancel hpq.symm.ne_zero, Real.rpow_one]
  simp_rw [huv]
  refine (ennreal_tsum_mul_le_Lp_mul_Lq hpq u v).trans_eq ?_
  simp_rw [hu, hv, weightedLpENorm, weightedPowerSum]

/-- General binary Minkowski inequality for infinite series on `ℕ+` in `ℝ≥0∞`. -/
theorem ennreal_tsum_Lp_add_le {p : ℝ} (hp : 1 ≤ p) (u v : ℕ+ → ℝ≥0∞) :
    (∑' k : ℕ+, (u k + v k) ^ p) ^ (1 / p) ≤
      (∑' k : ℕ+, u k ^ p) ^ (1 / p) + (∑' k : ℕ+, v k ^ p) ^ (1 / p) := by
  have h1p : 0 < 1 / p := one_div_pos.mpr (lt_of_lt_of_le zero_lt_one hp)
  rw [tsum_eq_iSup_sum, ENNReal.iSup_rpow_of_pos h1p]
  refine iSup_le fun s ↦ (ENNReal.Lp_add_le s u v hp).trans ?_
  exact add_le_add (ENNReal.rpow_le_rpow (sum_le_tsum s) h1p.le)
    (ENNReal.rpow_le_rpow (sum_le_tsum s) h1p.le)

/-- Binary Minkowski inequality for `weightedLpENorm` when `1 ≤ p` and `IsPositiveWeight w`. -/
theorem weightedLpENorm_add_le {p : ℝ} (hp : 1 ≤ p) {w : ℕ+ → ℝ} (hw : IsPositiveWeight w)
    (f g : ℕ+ → ℝ) :
    weightedLpENorm p w (f + g) ≤ weightedLpENorm p w f + weightedLpENorm p w g := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have h1p : 0 ≤ 1 / p := (one_div_pos.mpr hp0).le
  let u : ℕ+ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (w k ^ (1 / p) * |f k|)
  let v : ℕ+ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (w k ^ (1 / p) * |g k|)
  have hpow : ∀ (h : ℕ+ → ℝ) (k : ℕ+),
      ENNReal.ofReal (w k ^ (1 / p) * |h k|) ^ p = ENNReal.ofReal (w k * |h k| ^ p) := fun h k ↦ by
    rw [ENNReal.ofReal_rpow_of_nonneg
      (mul_nonneg (Real.rpow_nonneg (hw.nonneg k) _) (abs_nonneg _)) hp0.le,
      Real.mul_rpow (Real.rpow_nonneg (hw.nonneg k) _) (abs_nonneg _),
      ← Real.rpow_mul (hw.nonneg k), one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hle : weightedPowerSum p w (f + g) ≤ ∑' k : ℕ+, (u k + v k) ^ p := by
    refine CompleteLattice.summable.tsum_le_tsum (fun k ↦ ?_) CompleteLattice.summable
    dsimp [u, v]
    rw [← ENNReal.ofReal_add (mul_nonneg (Real.rpow_nonneg (hw.nonneg k) _) (abs_nonneg _))
      (mul_nonneg (Real.rpow_nonneg (hw.nonneg k) _) (abs_nonneg _)),
      ENNReal.ofReal_rpow_of_nonneg (add_nonneg
        (mul_nonneg (Real.rpow_nonneg (hw.nonneg k) _) (abs_nonneg _))
        (mul_nonneg (Real.rpow_nonneg (hw.nonneg k) _) (abs_nonneg _))) hp0.le,
      ← mul_add, Real.mul_rpow (Real.rpow_nonneg (hw.nonneg k) _)
        (add_nonneg (abs_nonneg _) (abs_nonneg _)),
      ← Real.rpow_mul (hw.nonneg k), one_div_mul_cancel hp0.ne', Real.rpow_one]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) (abs_add_le (f k) (g k)) hp0.le) (hw.nonneg k))
  calc
    weightedLpENorm p w (f + g) ≤ (∑' k : ℕ+, (u k + v k) ^ p) ^ (1 / p) :=
      ENNReal.rpow_le_rpow hle h1p
    _ ≤ (∑' k : ℕ+, u k ^ p) ^ (1 / p) + (∑' k : ℕ+, v k ^ p) ^ (1 / p) :=
      ennreal_tsum_Lp_add_le hp u v
    _ = weightedLpENorm p w f + weightedLpENorm p w g := by
      simp_rw [u, v, hpow, weightedLpENorm, weightedPowerSum]

/-- Closure of `MemWeightedLp` under addition for `1 ≤ p` and `IsPositiveWeight w`. -/
theorem MemWeightedLp.add {p : ℝ} (hp : 1 ≤ p) {w f g : ℕ+ → ℝ} (hw : IsPositiveWeight w)
    (hf : MemWeightedLp p w f) (hg : MemWeightedLp p w g) : MemWeightedLp p w (f + g) :=
  lt_of_le_of_lt (weightedLpENorm_add_le hp hw f g) (ENNReal.add_lt_top.mpr ⟨hf, hg⟩)

/-- Binary Minkowski inequality for `weightedLpNorm` on `MemWeightedLp p w`. -/
theorem weightedLpNorm_add_le {p : ℝ} (hp : 1 ≤ p) {w f g : ℕ+ → ℝ} (hw : IsPositiveWeight w)
    (hf : MemWeightedLp p w f) (hg : MemWeightedLp p w g) :
    weightedLpNorm p w (f + g) ≤ weightedLpNorm p w f + weightedLpNorm p w g := by
  have h := ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨hf, hg⟩).ne
    (weightedLpENorm_add_le hp hw f g)
  rwa [ENNReal.toReal_add hf.ne hg.ne, ← weightedLpNorm, ← weightedLpNorm, ← weightedLpNorm] at h

/-- Finite-sum Minkowski inequality for `weightedLpENorm` when `1 ≤ p` and `IsPositiveWeight w`. -/
theorem weightedLpENorm_finset_sum_le {ι : Type*} (F : Finset ι) {p : ℝ} (hp : 1 ≤ p)
    {w : ℕ+ → ℝ} (hw : IsPositiveWeight w) (u : ι → ℕ+ → ℝ) :
    weightedLpENorm p w (fun k ↦ ∑ s ∈ F, u s k) ≤ ∑ s ∈ F, weightedLpENorm p w (u s) := by
  classical
  induction F using Finset.induction with
  | empty =>
    simpa [Pi.zero_def] using (weightedLpENorm_zero (lt_of_lt_of_le zero_lt_one hp) w).le
  | @insert a F ha ih =>
    have hfn : (fun k ↦ ∑ s ∈ insert a F, u s k) = u a + (fun k ↦ ∑ s ∈ F, u s k) := by
      ext k; simp [Finset.sum_insert ha]
    rw [hfn, Finset.sum_insert ha]
    exact (weightedLpENorm_add_le hp hw _ _).trans (add_le_add le_rfl ih)

private theorem tendsto_finset_sum_ennreal {ι : Type*} (K : Finset ι)
    {g : ι → ℕ → ℝ≥0∞} {L : ι → ℝ≥0∞}
    (hg : ∀ k ∈ K, Filter.Tendsto (g k) Filter.atTop (nhds (L k))) :
    Filter.Tendsto (fun N ↦ ∑ k ∈ K, g k N) Filter.atTop (nhds (∑ k ∈ K, L k)) := by
  classical
  induction K using Finset.induction with
  | empty => simp
  | @insert a K ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a K)).add
      (ih fun k hk ↦ hg k (Finset.mem_insert_of_mem hk))

/-- Countable Minkowski inequality in `ℝ≥0∞` for nonnegative double sequences `u : ℕ → ℕ+ → ℝ`. -/
theorem weightedLpENorm_tsum_le {p : ℝ} (hp : 1 ≤ p) {w : ℕ+ → ℝ} (hw : IsPositiveWeight w)
    (u : ℕ → ℕ+ → ℝ) (hu : ∀ s k, 0 ≤ u s k) :
    (∑' k : ℕ+, (∑' s : ℕ, ENNReal.ofReal (u s k)) ^ p * ENNReal.ofReal (w k)) ^ (1 / p) ≤
      ∑' s : ℕ, weightedLpENorm p w (u s) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have h1p : 0 < 1 / p := one_div_pos.mpr hp0
  rw [tsum_eq_iSup_sum, ENNReal.iSup_rpow_of_pos h1p]
  refine iSup_le fun K ↦ ?_
  let Φ : ℕ → ℝ≥0∞ := fun N ↦
    (∑ k ∈ K, (∑ s ∈ Finset.range N, ENNReal.ofReal (u s k)) ^ p * ENNReal.ofReal (w k)) ^ (1 / p)
  have hlim : Filter.Tendsto Φ Filter.atTop
      (nhds ((∑ k ∈ K, (∑' s : ℕ, ENNReal.ofReal (u s k)) ^ p *
        ENNReal.ofReal (w k)) ^ (1 / p))) :=
    (ENNReal.continuous_rpow_const.tendsto _).comp
      (tendsto_finset_sum_ennreal K fun k _ ↦ ENNReal.Tendsto.mul_const
        ((ENNReal.continuous_rpow_const.tendsto _).comp
          (ENNReal.tendsto_nat_tsum fun s ↦ ENNReal.ofReal (u s k)))
        (Or.inr ENNReal.ofReal_ne_top))
  refine le_of_tendsto' hlim fun N ↦ ?_
  have hΦ : Φ N ≤ weightedLpENorm p w (fun k ↦ ∑ s ∈ Finset.range N, u s k) := by
    refine ENNReal.rpow_le_rpow ?_ h1p.le
    have hterm : ∀ k ∈ K,
        (∑ s ∈ Finset.range N, ENNReal.ofReal (u s k)) ^ p * ENNReal.ofReal (w k) =
          ENNReal.ofReal (w k * |∑ s ∈ Finset.range N, u s k| ^ p) := fun k _ ↦ by
      have hsum_nn : 0 ≤ ∑ s ∈ Finset.range N, u s k := Finset.sum_nonneg fun s _ ↦ hu s k
      rw [← ENNReal.ofReal_sum_of_nonneg fun s _ ↦ hu s k,
        ENNReal.ofReal_rpow_of_nonneg hsum_nn hp0.le, abs_of_nonneg hsum_nn,
        mul_comm (ENNReal.ofReal _), ENNReal.ofReal_mul (hw.nonneg k)]
    rw [Finset.sum_congr rfl hterm]
    exact sum_le_tsum K
  exact hΦ.trans ((weightedLpENorm_finset_sum_le (Finset.range N) hp hw u).trans
    (sum_le_tsum (Finset.range N)))

/-- Pointwise summability of a nonnegative series `∑' s, u s k` with summable $\ell_p(w)$ norms. -/
theorem summable_of_summable_weightedLpNorm {p : ℝ} (hp : 1 ≤ p) {w : ℕ+ → ℝ}
    (hw : IsPositiveWeight w) {u : ℕ → ℕ+ → ℝ} (hu : ∀ s k, 0 ≤ u s k)
    (hmem : ∀ s, MemWeightedLp p w (u s)) (hsum : Summable (fun s ↦ weightedLpNorm p w (u s)))
    (k : ℕ+) : Summable (fun s ↦ u s k) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  refine Summable.of_nonneg_of_le (fun s ↦ hu s k) (fun s ↦ ?_) (hsum.div_const ((w k) ^ (1 / p)))
  simpa [abs_of_nonneg (hu s k)] using abs_le_weightedLpNorm_div_rpow hp0 hw (hmem s) k

private theorem weightedLpENorm_tsum_le_ofReal {p : ℝ} (hp : 1 ≤ p) {w : ℕ+ → ℝ}
    (hw : IsPositiveWeight w) {u : ℕ → ℕ+ → ℝ} (hu : ∀ s k, 0 ≤ u s k)
    (hmem : ∀ s, MemWeightedLp p w (u s)) (hsum : Summable (fun s ↦ weightedLpNorm p w (u s))) :
    weightedLpENorm p w (fun k ↦ ∑' s : ℕ, u s k) ≤
      ENNReal.ofReal (∑' s : ℕ, weightedLpNorm p w (u s)) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hpt := summable_of_summable_weightedLpNorm hp hw hu hmem hsum
  have hlhs : weightedLpENorm p w (fun k ↦ ∑' s : ℕ, u s k) =
      (∑' k : ℕ+, (∑' s : ℕ, ENNReal.ofReal (u s k)) ^ p * ENNReal.ofReal (w k)) ^ (1 / p) := by
    rw [weightedLpENorm, weightedPowerSum]; congr 1; refine tsum_congr fun k ↦ ?_
    have hnn : 0 ≤ ∑' s : ℕ, u s k := tsum_nonneg fun s ↦ hu s k
    rw [abs_of_nonneg hnn, ENNReal.ofReal_mul (hw.nonneg k), mul_comm,
      ← ENNReal.ofReal_rpow_of_nonneg hnn hp0.le, ENNReal.ofReal_tsum_of_nonneg (hu · k) (hpt k)]
  have hrhs : ∑' s : ℕ, weightedLpENorm p w (u s) =
      ENNReal.ofReal (∑' s : ℕ, weightedLpNorm p w (u s)) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun s ↦ weightedLpNorm_nonneg p w (u s)) hsum]
    exact tsum_congr fun s ↦ (ofReal_weightedLpNorm (hmem s)).symm
  rw [hlhs, ← hrhs]
  exact weightedLpENorm_tsum_le hp hw u hu

/-- Membership in `MemWeightedLp p w` for a countable sum `fun k ↦ ∑' s, u s k` of nonnegative
sequences with summable $\ell_p(w)$ norms. -/
theorem memWeightedLp_tsum {p : ℝ} (hp : 1 ≤ p) {w : ℕ+ → ℝ} (hw : IsPositiveWeight w)
    {u : ℕ → ℕ+ → ℝ} (hu : ∀ s k, 0 ≤ u s k) (hmem : ∀ s, MemWeightedLp p w (u s))
    (hsum : Summable (fun s ↦ weightedLpNorm p w (u s))) :
    MemWeightedLp p w (fun k ↦ ∑' s : ℕ, u s k) :=
  lt_of_le_of_lt (weightedLpENorm_tsum_le_ofReal hp hw hu hmem hsum) ENNReal.ofReal_lt_top

/-- Countable Minkowski inequality in `ℝ` for `weightedLpNorm` of `fun k ↦ ∑' s, u s k`. -/
theorem weightedLpNorm_tsum_le {p : ℝ} (hp : 1 ≤ p) {w : ℕ+ → ℝ} (hw : IsPositiveWeight w)
    {u : ℕ → ℕ+ → ℝ} (hu : ∀ s k, 0 ≤ u s k) (hmem : ∀ s, MemWeightedLp p w (u s))
    (hsum : Summable (fun s ↦ weightedLpNorm p w (u s))) :
    weightedLpNorm p w (fun k ↦ ∑' s : ℕ, u s k) ≤ ∑' s : ℕ, weightedLpNorm p w (u s) := by
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (weightedLpENorm_tsum_le_ofReal hp hw hu hmem hsum)
  rwa [ENNReal.toReal_ofReal (tsum_nonneg fun s ↦ weightedLpNorm_nonneg p w (u s)),
    ← weightedLpNorm] at htr

/-- Existence of a strictly positive sequence `ψ` on `ℕ+` with unit $\ell_q(w)$ norm for any
`0 < q` and positive weight `w`. -/
theorem exists_isPositiveWeight_weightedLpNorm_eq_one {q : ℝ} (hq : 0 < q) {w : ℕ+ → ℝ}
    (hw : IsPositiveWeight w) :
    ∃ ψ : ℕ+ → ℝ, IsPositiveWeight ψ ∧ MemWeightedLp q w ψ ∧ weightedLpNorm q w ψ = 1 := by
  let ψ : ℕ+ → ℝ := fun k ↦ ((1 / 2 : ℝ) ^ (k : ℕ) / w k) ^ (1 / q)
  have hψ_pos : IsPositiveWeight ψ := fun k ↦
    Real.rpow_pos_of_pos (div_pos (pow_pos (by norm_num) (k : ℕ)) (hw k)) (1 / q)
  have hterm : ∀ k : ℕ+, w k * |ψ k| ^ q = (1 / 2 : ℝ) ^ (k : ℕ) := fun k ↦ by
    dsimp [ψ]
    have hbase : 0 ≤ (1 / 2 : ℝ) ^ (k : ℕ) / w k :=
      div_nonneg (pow_nonneg (by norm_num) _) (hw.nonneg k)
    rw [abs_of_pos (hψ_pos k), ← Real.rpow_mul hbase, one_div_mul_cancel hq.ne', Real.rpow_one,
      mul_div_cancel₀ _ (hw.ne_zero k)]
  have hgeom : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) 1 := by
    convert (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left
      (1 / 2 : ℝ) using 1
    · ext n; ring
    · norm_num
  have hsum_one : weightedPowerSum q w ψ = 1 := by
    rw [weightedPowerSum]; simp_rw [hterm]; rw [← Equiv.pnatEquivNat.symm.tsum_eq]
    have hcoe : (fun n : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ (Equiv.pnatEquivNat.symm n : ℕ))) =
        fun n : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) := by
      ext n; simp [Equiv.pnatEquivNat]
    rw [hcoe, ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ pow_nonneg (by norm_num) _) hgeom.summable,
      hgeom.tsum_eq, ENNReal.ofReal_one]
  have henorm : weightedLpENorm q w ψ = 1 := by rw [weightedLpENorm, hsum_one, ENNReal.one_rpow]
  exact ⟨ψ, hψ_pos, by simp [MemWeightedLp, henorm], by simp [weightedLpNorm, henorm]⟩

/-- Dual characterization of `weightedLpENorm`: if every strictly positive sequence `h` in the
unit ball of $\ell_q(w)$ pairs with `f ≥ 0` to at most `M`, then `weightedLpENorm p w f ≤ M`. -/
theorem weightedLpENorm_le_of_forall_dual_le {p q : ℝ} (hpq : p.HolderConjugate q)
    {w f : ℕ+ → ℝ} (hw : IsPositiveWeight w) (hf : ∀ k, 0 ≤ f k) {M : ℝ≥0∞}
    (hdual : ∀ h : ℕ+ → ℝ, IsPositiveWeight h → MemWeightedLp q w h →
      weightedLpNorm q w h ≤ 1 → ∑' k : ℕ+, ENNReal.ofReal (w k * f k * h k) ≤ M) :
    weightedLpENorm p w f ≤ M := by
  by_cases hM : M = ⊤
  · rw [hM]; exact le_top
  have h1p : 0 < 1 / p := one_div_pos.mpr hpq.pos
  have h1pq : 1 / p + 1 / q = 1 := by simpa [one_div] using hpq.inv_add_inv_eq_one
  rw [weightedLpENorm, weightedPowerSum, tsum_eq_iSup_sum, ENNReal.iSup_rpow_of_pos h1p]
  refine iSup_le fun s ↦ ?_
  let S : ℝ := ∑ k ∈ s, w k * f k ^ p
  have hS_nn : 0 ≤ S :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw.nonneg k) (Real.rpow_nonneg (hf k) _)
  have hs_eq : (∑ k ∈ s, ENNReal.ofReal (w k * |f k| ^ p)) ^ (1 / p) =
      ENNReal.ofReal (S ^ (1 / p)) := by
    have hcongr : ∑ k ∈ s, ENNReal.ofReal (w k * |f k| ^ p) = ENNReal.ofReal S := by
      dsimp [S]
      rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦
        mul_nonneg (hw.nonneg k) (Real.rpow_nonneg (hf k) _)]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [abs_of_nonneg (hf k)]
    rw [hcongr, ENNReal.ofReal_rpow_of_nonneg hS_nn h1p.le]
  rw [hs_eq]
  rcases hS_nn.eq_or_lt with hS0 | hS_pos
  · rw [← hS0, Real.zero_rpow h1p.ne', ENNReal.ofReal_zero]; exact zero_le
  obtain ⟨ψ, hψ_pos, hψ_mem, hψ_norm⟩ :=
    exists_isPositiveWeight_weightedLpNorm_eq_one hpq.symm.pos hw
  let h₀ : ℕ+ → ℝ := fun k ↦ if k ∈ s then S ^ (-(1 / q)) * (f k) ^ (p - 1) else 0
  have hh₀_nn : ∀ k, 0 ≤ h₀ k := fun k ↦ by
    dsimp [h₀]; split_ifs
    · exact mul_nonneg (Real.rpow_nonneg hS_pos.le _) (Real.rpow_nonneg (hf k) _)
    · exact le_rfl
  have hh₀_supp : ∀ k, k ∉ s → h₀ k = 0 := fun k hk ↦ by simp [h₀, hk]
  have hh₀_mem : MemWeightedLp q w h₀ :=
    memWeightedLp_of_support_subset hpq.symm.pos (fun k _ ↦ hw.nonneg k) hh₀_supp
  have hh₀_norm : weightedLpNorm q w h₀ = 1 := by
    rw [weightedLpNorm_eq_of_support_subset hpq.symm.pos (fun k _ ↦ hw.nonneg k) hh₀_supp]
    have hsum_h₀ : ∑ k ∈ s, w k * |h₀ k| ^ q = 1 := by
      have hterm : ∀ k ∈ s, w k * |h₀ k| ^ q = S⁻¹ * (w k * f k ^ p) := fun k hk ↦ by
        have hk_eq : h₀ k = S ^ (-(1 / q)) * (f k) ^ (p - 1) := by simp [h₀, hk]
        rw [abs_of_nonneg (hh₀_nn k), hk_eq,
          Real.mul_rpow (Real.rpow_nonneg hS_pos.le _) (Real.rpow_nonneg (hf k) _),
          ← Real.rpow_mul hS_pos.le, neg_mul, one_div_mul_cancel hpq.symm.ne_zero,
          Real.rpow_neg hS_pos.le, Real.rpow_one, ← Real.rpow_mul (hf k), hpq.sub_one_mul_conj]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, inv_mul_cancel₀ hS_pos.ne']
    rw [hsum_h₀, Real.one_rpow]
  have hpair_h₀ : ∑ k ∈ s, w k * f k * h₀ k = S ^ (1 / p) := by
    have hterm : ∀ k ∈ s, w k * f k * h₀ k = S ^ (-(1 / q)) * (w k * f k ^ p) := fun k hk ↦ by
      have hk_eq : h₀ k = S ^ (-(1 / q)) * (f k) ^ (p - 1) := by simp [h₀, hk]
      rw [hk_eq]
      rcases (hf k).eq_or_lt with hfk0 | hfk_pos
      · simp [← hfk0, Real.zero_rpow hpq.pos.ne']
      · have hfp : f k * (f k) ^ (p - 1) = f k ^ p := by
          have h1add := Real.rpow_one_add' hfk_pos.le (by linarith [hpq.lt] : 1 + (p - 1) ≠ 0)
          simpa [show 1 + (p - 1) = p by ring] using h1add.symm
        calc
          w k * f k * (S ^ (-(1 / q)) * f k ^ (p - 1)) =
              S ^ (-(1 / q)) * (w k * (f k * f k ^ (p - 1))) := by ring
          _ = S ^ (-(1 / q)) * (w k * f k ^ p) := by rw [hfp]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    change S ^ (-(1 / q)) * S = S ^ (1 / p)
    rw [← Real.rpow_add_one hS_pos.ne' (-(1 / q))]
    congr 1; linarith
  have hA_le : S ^ (1 / p) ≤ M.toReal := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let ε : ℝ := δ / (M.toReal + 1)
    have hM_pos : 0 < M.toReal + 1 := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg one_pos
    have hε : 0 < ε := div_pos hδ hM_pos
    have h1ε : 0 < 1 + ε := by linarith
    let hε_seq : ℕ+ → ℝ := (1 + ε)⁻¹ • (h₀ + ε • ψ)
    have hhε_pos : IsPositiveWeight hε_seq := fun k ↦
      mul_pos (inv_pos.mpr h1ε) (add_pos_of_nonneg_of_pos (hh₀_nn k) (mul_pos hε (hψ_pos k)))
    have hhε_mem : MemWeightedLp q w hε_seq :=
      (hh₀_mem.add hpq.symm.lt.le hw (hψ_mem.smul hpq.symm.pos ε)).smul hpq.symm.pos (1 + ε)⁻¹
    have hhε_norm : weightedLpNorm q w hε_seq ≤ 1 := by
      dsimp [hε_seq]
      rw [weightedLpNorm_smul hpq.symm.pos, abs_of_pos (inv_pos.mpr h1ε)]
      have hadd := weightedLpNorm_add_le hpq.symm.lt.le hw hh₀_mem (hψ_mem.smul hpq.symm.pos ε)
      rw [hh₀_norm, weightedLpNorm_smul hpq.symm.pos, abs_of_pos hε, hψ_norm, mul_one] at hadd
      exact (mul_le_mul_of_nonneg_left hadd (inv_nonneg.mpr h1ε.le)).trans_eq
        (inv_mul_cancel₀ h1ε.ne')
    have hbound := hdual hε_seq hhε_pos hhε_mem hhε_norm
    have hfin_le : ENNReal.ofReal (S ^ (1 / p) / (1 + ε)) ≤ M := by
      rw [← hpair_h₀, div_eq_mul_inv, Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun k _ ↦
        mul_nonneg (mul_nonneg (mul_nonneg (hw.nonneg k) (hf k)) (hh₀_nn k))
          (inv_nonneg.mpr h1ε.le)]
      refine (Finset.sum_le_sum fun k _ ↦ ?_).trans ((sum_le_tsum s).trans hbound)
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp [hε_seq]
      have hle_pt : h₀ k * (1 + ε)⁻¹ ≤ (1 + ε)⁻¹ * (h₀ k + ε * ψ k) := by
        rw [mul_comm (h₀ k)]
        exact mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (mul_nonneg hε.le (hψ_pos.nonneg k))) (inv_nonneg.mpr h1ε.le)
      calc
        w k * f k * h₀ k * (1 + ε)⁻¹ = (w k * f k) * (h₀ k * (1 + ε)⁻¹) := by ring
        _ ≤ (w k * f k) * ((1 + ε)⁻¹ * (h₀ k + ε * ψ k)) :=
          mul_le_mul_of_nonneg_left hle_pt (mul_nonneg (hw.nonneg k) (hf k))
    have hreal : S ^ (1 / p) / (1 + ε) ≤ M.toReal := by
      have htr := ENNReal.toReal_mono hM hfin_le
      rwa [ENNReal.toReal_ofReal (div_nonneg (Real.rpow_nonneg hS_pos.le _) h1ε.le)] at htr
    have hmul : S ^ (1 / p) ≤ M.toReal * (1 + ε) := (div_le_iff₀ h1ε).mp hreal
    have hMε : M.toReal * ε ≤ δ := by
      change M.toReal * (δ / (M.toReal + 1)) ≤ δ
      rw [← mul_div_assoc, div_le_iff₀ hM_pos]
      have hM_nn : 0 ≤ M.toReal := ENNReal.toReal_nonneg
      nlinarith
    linarith
  rw [← ENNReal.ofReal_toReal hM]
  exact ENNReal.ofReal_le_ofReal hA_le

/-- Dual characterization of `weightedLpENorm` stated directly with `q = p / (p - 1)`. -/
theorem weightedLpENorm_le_of_forall_dual_le_conj {p : ℝ} (hp : 1 < p)
    {w f : ℕ+ → ℝ} (hw : IsPositiveWeight w) (hf : ∀ k, 0 ≤ f k) {M : ℝ≥0∞}
    (hdual : ∀ h : ℕ+ → ℝ, IsPositiveWeight h → MemWeightedLp (p / (p - 1)) w h →
      weightedLpNorm (p / (p - 1)) w h ≤ 1 → ∑' k : ℕ+, ENNReal.ofReal (w k * f k * h k) ≤ M) :
    weightedLpENorm p w f ≤ M :=
  weightedLpENorm_le_of_forall_dual_le (.conjExponent hp) hw hf hdual

/-! ### Section 3: Prefix Hardy–Littlewood maximal operator -/

/-- Extended prefix Hardy–Littlewood maximal operator
$\mathcal{M}f(k) = \sup_{n \ge k} \frac{1}{n} \sum_{j=1}^n |f(j)|$ in `ℝ≥0∞`. -/
noncomputable def prefixMaximalENorm (f : ℕ+ → ℝ) (k : ℕ+) : ℝ≥0∞ :=
  ⨆ (n : ℕ+) (_ : k ≤ n), ENNReal.ofReal ((∑ j ∈ prefixInterval n, |f j|) / (n : ℝ))

/-- Real-valued prefix Hardy–Littlewood maximal operator `(prefixMaximalENorm f k).toReal`. -/
noncomputable def prefixMaximal (f : ℕ+ → ℝ) (k : ℕ+) : ℝ := (prefixMaximalENorm f k).toReal

/-- Definitional unfolding of `prefixMaximalENorm`. -/
theorem prefixMaximalENorm_def (f : ℕ+ → ℝ) (k : ℕ+) :
    prefixMaximalENorm f k =
      ⨆ (n : ℕ+) (_ : k ≤ n), ENNReal.ofReal ((∑ j ∈ prefixInterval n, |f j|) / (n : ℝ)) := rfl

/-- Definitional unfolding of `prefixMaximal`. -/
theorem prefixMaximal_def (f : ℕ+ → ℝ) (k : ℕ+) :
    prefixMaximal f k = (prefixMaximalENorm f k).toReal := rfl

/-- Pointwise nonnegativity of `prefixMaximal`. -/
theorem prefixMaximal_nonneg (f : ℕ+ → ℝ) (k : ℕ+) : 0 ≤ prefixMaximal f k := ENNReal.toReal_nonneg

/-- Coercion of `prefixMaximal f k` back to `ℝ≥0∞` when `prefixMaximalENorm f k < ⊤`. -/
theorem ofReal_prefixMaximal {f : ℕ+ → ℝ} {k : ℕ+} (hfin : prefixMaximalENorm f k < ⊤) :
    ENNReal.ofReal (prefixMaximal f k) = prefixMaximalENorm f k := ENNReal.ofReal_toReal hfin.ne

/-- Evaluation of `prefixMaximalENorm` on the zero sequence. -/
@[simp]
theorem prefixMaximalENorm_zero (k : ℕ+) : prefixMaximalENorm 0 k = 0 := by
  simp [prefixMaximalENorm]

/-- Evaluation of `prefixMaximal` on the zero sequence. -/
@[simp]
theorem prefixMaximal_zero (k : ℕ+) : prefixMaximal 0 k = 0 := by simp [prefixMaximal]

/-- Invariance of `prefixMaximalENorm` under coordinatewise absolute value. -/
@[simp]
theorem prefixMaximalENorm_abs (f : ℕ+ → ℝ) (k : ℕ+) :
    prefixMaximalENorm (fun j ↦ |f j|) k = prefixMaximalENorm f k := by simp [prefixMaximalENorm]

/-- Invariance of `prefixMaximal` under coordinatewise absolute value. -/
@[simp]
theorem prefixMaximal_abs (f : ℕ+ → ℝ) (k : ℕ+) :
    prefixMaximal (fun j ↦ |f j|) k = prefixMaximal f k := by simp [prefixMaximal]

/-- Invariance of `prefixMaximalENorm` under negation. -/
@[simp, grind =]
theorem prefixMaximalENorm_neg (f : ℕ+ → ℝ) (k : ℕ+) :
    prefixMaximalENorm (-f) k = prefixMaximalENorm f k := by simp [prefixMaximalENorm]

/-- Invariance of `prefixMaximal` under negation. -/
@[simp, grind =]
theorem prefixMaximal_neg (f : ℕ+ → ℝ) (k : ℕ+) :
    prefixMaximal (-f) k = prefixMaximal f k := by simp [prefixMaximal]

/-- Every prefix average for `n ≥ k` bounds `prefixMaximalENorm f k` from below. -/
theorem ofReal_avg_le_prefixMaximalENorm (f : ℕ+ → ℝ) {k n : ℕ+} (hkn : k ≤ n) :
    ENNReal.ofReal ((∑ j ∈ prefixInterval n, |f j|) / (n : ℝ)) ≤ prefixMaximalENorm f k :=
  le_iSup₂ (f := fun (n : ℕ+) (_ : k ≤ n) ↦
    ENNReal.ofReal ((∑ j ∈ prefixInterval n, |f j|) / (n : ℝ))) n hkn

/-- Every real prefix average for `n ≥ k` bounds `prefixMaximal f k` from below when finite. -/
theorem avg_le_prefixMaximal {f : ℕ+ → ℝ} {k n : ℕ+} (hfin : prefixMaximalENorm f k < ⊤)
    (hkn : k ≤ n) : (∑ j ∈ prefixInterval n, |f j|) / (n : ℝ) ≤ prefixMaximal f k := by
  have havg_nn : 0 ≤ (∑ j ∈ prefixInterval n, |f j|) / (n : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Nat.cast_nonneg _)
  have hle := ENNReal.toReal_mono hfin.ne (ofReal_avg_le_prefixMaximalENorm f hkn)
  rwa [ENNReal.toReal_ofReal havg_nn, ← prefixMaximal] at hle

/-- Evaluation of `prefixMaximalENorm` on a nonnegative constant sequence. -/
theorem prefixMaximalENorm_const {c : ℝ} (hc : 0 ≤ c) (k : ℕ+) :
    prefixMaximalENorm (fun _ ↦ c) k = ENNReal.ofReal c := by
  have havg : ∀ n : ℕ+, (∑ _j ∈ prefixInterval n, |c|) / (n : ℝ) = c := fun n ↦ by
    rw [abs_of_nonneg hc, sum_const_prefixInterval,
      mul_div_cancel_left₀ c (Nat.cast_ne_zero.mpr n.ne_zero)]
  refine le_antisymm (iSup₂_le fun n _ ↦ le_of_eq (congrArg ENNReal.ofReal (havg n))) ?_
  simpa only [havg k] using ofReal_avg_le_prefixMaximalENorm (fun _ ↦ c) (le_refl k)

/-- Evaluation of `prefixMaximal` on a nonnegative constant sequence. -/
theorem prefixMaximal_const {c : ℝ} (hc : 0 ≤ c) (k : ℕ+) :
    prefixMaximal (fun _ ↦ c) k = c := by
  rw [prefixMaximal, prefixMaximalENorm_const hc, ENNReal.toReal_ofReal hc]

/-- Evaluation of `prefixMaximalENorm` on `kroneckerSeq 1`. -/
theorem prefixMaximalENorm_kroneckerSeq_one (k : ℕ+) :
    prefixMaximalENorm (kroneckerSeq 1) k = ENNReal.ofReal (1 / (k : ℝ)) := by
  have hsum : ∀ n : ℕ+, ∑ j ∈ prefixInterval n, |kroneckerSeq 1 j| = 1 := fun n ↦ by
    rw [Finset.sum_eq_single 1]
    · simp
    · intro j _ hj; simp [kroneckerSeq_of_ne hj]
    · intro h1; exact absurd (one_mem_prefixInterval n) h1
  refine le_antisymm (iSup₂_le fun n hkn ↦ ?_) ?_
  · rw [hsum n]
    exact ENNReal.ofReal_le_ofReal
      (one_div_le_one_div_of_le (Nat.cast_pos.mpr k.pos) (by exact_mod_cast hkn))
  · simpa [hsum k] using ofReal_avg_le_prefixMaximalENorm (kroneckerSeq 1) (le_refl k)

/-- Evaluation of `prefixMaximal` on `kroneckerSeq 1`: $\mathcal{M}\delta_1(k) = 1/k$. -/
theorem prefixMaximal_kroneckerSeq_one (k : ℕ+) :
    prefixMaximal (kroneckerSeq 1) k = 1 / (k : ℝ) := by
  rw [prefixMaximal, prefixMaximalENorm_kroneckerSeq_one, ENNReal.toReal_ofReal (by positivity)]

/-- Unweighted $\ell_1$ divergence of `prefixMaximal (kroneckerSeq 1)` via the harmonic series. -/
theorem weightedPowerSum_one_prefixMaximal_kroneckerSeq_one :
    weightedPowerSum 1 (fun _ ↦ 1) (prefixMaximal (kroneckerSeq 1)) = ⊤ := by
  by_contra hne
  have hsum_pnat : Summable (fun k : ℕ+ ↦ ((k : ℕ) : ℝ)⁻¹) :=
    (ENNReal.summable_toReal hne).congr fun k ↦ by simp [prefixMaximal_kroneckerSeq_one]
  have hsum_nat_shift : Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)⁻¹) :=
    (Equiv.pnatEquivNat.symm.summable_iff.mpr hsum_pnat).congr fun m ↦ by simp [Equiv.pnatEquivNat]
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp (by simpa using hsum_nat_shift))

/-- Monotonicity of `prefixMaximalENorm` in `|f| ≤ |g|`. -/
theorem prefixMaximalENorm_mono {f g : ℕ+ → ℝ} (hfg : ∀ j, |f j| ≤ |g j|) (k : ℕ+) :
    prefixMaximalENorm f k ≤ prefixMaximalENorm g k :=
  iSup₂_le fun _ hkn ↦ (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ ↦ hfg j) (Nat.cast_nonneg _))).trans
    (ofReal_avg_le_prefixMaximalENorm g hkn)

/-- Monotonicity of `prefixMaximal` in `|f| ≤ |g|` when `prefixMaximalENorm g k < ⊤`. -/
theorem prefixMaximal_mono {f g : ℕ+ → ℝ} (hfg : ∀ j, |f j| ≤ |g j|) {k : ℕ+}
    (hfin : prefixMaximalENorm g k < ⊤) : prefixMaximal f k ≤ prefixMaximal g k :=
  ENNReal.toReal_mono hfin.ne (prefixMaximalENorm_mono hfg k)

/-- Subadditivity of `prefixMaximalENorm`. -/
theorem prefixMaximalENorm_add_le (f g : ℕ+ → ℝ) (k : ℕ+) :
    prefixMaximalENorm (f + g) k ≤ prefixMaximalENorm f k + prefixMaximalENorm g k := by
  refine iSup₂_le fun n hkn ↦ ?_
  have hsum : (∑ j ∈ prefixInterval n, |(f + g) j|) / (n : ℝ) ≤
      (∑ j ∈ prefixInterval n, |f j|) / (n : ℝ) +
        (∑ j ∈ prefixInterval n, |g j|) / (n : ℝ) := by
    rw [← add_div, ← Finset.sum_add_distrib]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ ↦ abs_add_le (f j) (g j))
      (Nat.cast_nonneg _)
  have hf_nn : 0 ≤ (∑ j ∈ prefixInterval n, |f j|) / (n : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Nat.cast_nonneg _)
  have hg_nn : 0 ≤ (∑ j ∈ prefixInterval n, |g j|) / (n : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Nat.cast_nonneg _)
  exact (ENNReal.ofReal_le_ofReal hsum).trans ((ENNReal.ofReal_add hf_nn hg_nn).le.trans
    (add_le_add (ofReal_avg_le_prefixMaximalENorm f hkn) (ofReal_avg_le_prefixMaximalENorm g hkn)))

/-- Subadditivity of `prefixMaximal` when both inputs are finite at `k`. -/
theorem prefixMaximal_add_le {f g : ℕ+ → ℝ} {k : ℕ+} (hf : prefixMaximalENorm f k < ⊤)
    (hg : prefixMaximalENorm g k < ⊤) :
    prefixMaximal (f + g) k ≤ prefixMaximal f k + prefixMaximal g k := by
  have h := ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨hf, hg⟩).ne
    (prefixMaximalENorm_add_le f g k)
  rwa [ENNReal.toReal_add hf.ne hg.ne, ← prefixMaximal, ← prefixMaximal, ← prefixMaximal] at h

/-- Scalar homogeneity of `prefixMaximalENorm`. -/
@[simp]
theorem prefixMaximalENorm_smul (c : ℝ) (f : ℕ+ → ℝ) (k : ℕ+) :
    prefixMaximalENorm (c • f) k = ENNReal.ofReal |c| * prefixMaximalENorm f k := by
  rw [prefixMaximalENorm, prefixMaximalENorm, ENNReal.mul_iSup]
  refine iSup_congr fun n ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun _ ↦ ?_
  have havg : (∑ j ∈ prefixInterval n, |(c • f) j|) / (n : ℝ) =
      |c| * ((∑ j ∈ prefixInterval n, |f j|) / (n : ℝ)) := by
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum, mul_div_assoc]
  rw [havg, ENNReal.ofReal_mul (abs_nonneg c)]

/-- Scalar homogeneity of `prefixMaximal`. -/
@[simp]
theorem prefixMaximal_smul (c : ℝ) (f : ℕ+ → ℝ) (k : ℕ+) :
    prefixMaximal (c • f) k = |c| * prefixMaximal f k := by
  rw [prefixMaximal, prefixMaximalENorm_smul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg c), prefixMaximal]

/-- Strict positivity of `prefixMaximal f k` when `f` is nonzero and `prefixMaximalENorm f k < ⊤`.
-/
theorem prefixMaximal_pos_of_exists_ne_zero {f : ℕ+ → ℝ} (hne : ∃ m : ℕ+, f m ≠ 0) {k : ℕ+}
    (hfin : prefixMaximalENorm f k < ⊤) : 0 < prefixMaximal f k := by
  obtain ⟨m, hm⟩ := hne
  let n : ℕ+ := max k m
  have hmn : m ∈ prefixInterval n := mem_prefixInterval.mpr (le_max_right k m)
  have hsum_pos : 0 < ∑ j ∈ prefixInterval n, |f j| :=
    lt_of_lt_of_le (abs_pos.mpr hm) (Finset.single_le_sum (fun j _ ↦ abs_nonneg (f j)) hmn)
  exact (div_pos hsum_pos (Nat.cast_pos.mpr n.pos)).trans_le
    (avg_le_prefixMaximal hfin (le_max_left k m))

private theorem finset_sum_tsum_ennreal {ι α : Type*} (F : Finset ι) (g : ι → α → ℝ≥0∞) :
    ∑ j ∈ F, (∑' s : α, g j s) = ∑' s : α, ∑ j ∈ F, g j s := by
  classical
  induction F using Finset.induction with
  | empty => simp
  | @insert a F ha ih => simp_rw [Finset.sum_insert ha, ih, ← tsum_add]

/-- Countable subadditivity of `prefixMaximalENorm` in `ℝ≥0∞` for nonnegative series. -/
theorem prefixMaximalENorm_tsum_le {u : ℕ → ℕ+ → ℝ} (hu : ∀ s j, 0 ≤ u s j)
    (hpt : ∀ j : ℕ+, Summable (fun s ↦ u s j)) (k : ℕ+) :
    prefixMaximalENorm (fun j ↦ ∑' s : ℕ, u s j) k ≤ ∑' s : ℕ, prefixMaximalENorm (u s) k := by
  refine iSup₂_le fun n hkn ↦ ?_
  have hrewrite : ENNReal.ofReal ((∑ j ∈ prefixInterval n, |∑' s : ℕ, u s j|) / (n : ℝ)) =
      ∑' s : ℕ, ENNReal.ofReal ((∑ j ∈ prefixInterval n, |u s j|) / (n : ℝ)) := by
    have habs : ∀ j, |∑' s : ℕ, u s j| = ∑' s : ℕ, u s j := fun j ↦
      abs_of_nonneg (tsum_nonneg fun s ↦ hu s j)
    simp_rw [habs]
    rw [div_eq_mul_inv, ENNReal.ofReal_mul (Finset.sum_nonneg fun j _ ↦ tsum_nonneg fun s ↦ hu s j),
      ENNReal.ofReal_sum_of_nonneg fun j _ ↦ tsum_nonneg fun s ↦ hu s j]
    have hterm : ∑ j ∈ prefixInterval n, ENNReal.ofReal (∑' s : ℕ, u s j) =
        ∑ j ∈ prefixInterval n, ∑' s : ℕ, ENNReal.ofReal (u s j) :=
      Finset.sum_congr rfl fun j _ ↦ ENNReal.ofReal_tsum_of_nonneg (hu · j) (hpt j)
    rw [hterm, finset_sum_tsum_ennreal, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun s ↦ ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hu s j,
      ← ENNReal.ofReal_mul (Finset.sum_nonneg fun j _ ↦ hu s j), ← div_eq_mul_inv]
    congr 2; exact Finset.sum_congr rfl fun j _ ↦ (abs_of_nonneg (hu s j)).symm
  rw [hrewrite]
  exact CompleteLattice.summable.tsum_le_tsum
    (fun s ↦ ofReal_avg_le_prefixMaximalENorm (u s) hkn) CompleteLattice.summable

/-- Countable subadditivity of `prefixMaximal` in `ℝ` for pointwise-summable nonnegative series. -/
theorem prefixMaximal_tsum_le {u : ℕ → ℕ+ → ℝ} (hu : ∀ s j, 0 ≤ u s j)
    (hpt : ∀ j : ℕ+, Summable (fun s ↦ u s j)) {k : ℕ+}
    (hfin : prefixMaximalENorm (fun j ↦ ∑' s : ℕ, u s j) k < ⊤)
    (hsum : Summable (fun s ↦ prefixMaximal (u s) k)) :
    prefixMaximal (fun j ↦ ∑' s : ℕ, u s j) k ≤ ∑' s : ℕ, prefixMaximal (u s) k := by
  have hus_fin : ∀ s : ℕ, prefixMaximalENorm (u s) k < ⊤ := fun s ↦ by
    refine lt_of_le_of_lt (prefixMaximalENorm_mono (fun j ↦ ?_) k) hfin
    rw [abs_of_nonneg (hu s j), abs_of_nonneg (tsum_nonneg fun m ↦ hu m j)]
    exact (hpt j).le_tsum s fun m _ ↦ hu m j
  have hrhs : ∑' s : ℕ, prefixMaximalENorm (u s) k =
      ENNReal.ofReal (∑' s : ℕ, prefixMaximal (u s) k) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun s ↦ prefixMaximal_nonneg (u s) k) hsum]
    exact tsum_congr fun s ↦ (ofReal_prefixMaximal (hus_fin s)).symm
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hrhs ▸ prefixMaximalENorm_tsum_le hu hpt k)
  rwa [ENNReal.toReal_ofReal (tsum_nonneg fun s ↦ prefixMaximal_nonneg (u s) k),
    ← prefixMaximal] at htr

end Papers.arxiv_2304_14250
