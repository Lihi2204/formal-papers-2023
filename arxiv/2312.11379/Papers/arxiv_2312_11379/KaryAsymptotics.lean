module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Geir Agnarsson, Elie Alhajjar, and
Aleyah Dawkins, "On locally finite ordered rooted trees and their rooted subtrees",
arXiv:2312.11379 (v1), https://arxiv.org/abs/2312.11379v1. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Papers.arxiv_2312_11379.KaryTrees
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Closed-Form Subtree Counts and Asymptotics for Perfect `k`-ary Ordered Rooted Trees

Closed-form floor formula $t_k(h) = \lfloor c(k)^{k^h} \rfloor - 1$, series representation and
tight asymptotic bounds for $\gamma(k) = \log c(k)$ and $c(k) = e^{\gamma(k)}$, singly exponential
vertex-normalized growth rates, and comparison with $h^{\lambda_h} = h^{k^h}$ for perfect `k`-ary
ordered rooted trees under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_11379.karySubtreeSucc`, `Papers.arxiv_2312_11379.karyAlpha`,
  `Papers.arxiv_2312_11379.karyGamma`, `Papers.arxiv_2312_11379.karyEpsilon`,
  `Papers.arxiv_2312_11379.karyBase`, `Papers.arxiv_2312_11379.strictMono_karySubtreeCount`
- `Papers.arxiv_2312_11379.log_karySubtreeSucc_eq_karyGamma_sub`,
  `Papers.arxiv_2312_11379.karySubtreeCount_eq_natFloor_sub_one`,
  `Papers.arxiv_2312_11379.strictAntiOn_karyBase`
- `Papers.arxiv_2312_11379.isBigO_karyBase_tight`,
  `Papers.arxiv_2312_11379.tendsto_log_karySubtreeCount_div_natCard`,
  `Papers.arxiv_2312_11379.strictMonoOn_scaled_karyGamma`,
  `Papers.arxiv_2312_11379.karySubtreeCount_ne_pow_pow`

## Source correspondence

Corresponds to `arxiv_ver1.tex` (`arXiv:2312.11379v1`):
`\label{clm:increasing}`, `\label{eqn:singly-exp}` (Section 2,
lines 523–761), and `\label{exa:k-ary-not}` (Section 3.1, lines 1288–1301).

## Formalization Notes

None in this module.
-/

public section
namespace Papers.arxiv_2312_11379

/-! ### Monotonicity, Translated Recursion, and Telescoping Logarithm -/
/-- Every perfect `k`-ary OR-tree of height `h` has at least one OR-subtree ($1 \le t_k(h)$). -/
theorem one_le_karySubtreeCount (k h : ℕ) : 1 ≤ karySubtreeCount k h := by
  induction h with | zero => simp | succ h _ =>
    rw [karySubtreeCount_succ]; exact Nat.one_le_pow k _ (Nat.succ_pos _)
/-- For every fixed height `h`, the OR-subtree count $k \mapsto t_k(h)$ is monotone on `ℕ`. -/
theorem monotone_karySubtreeCount_left (h : ℕ) : Monotone (fun k : ℕ ↦ karySubtreeCount k h) := by
  intro k₁ k₂ hk; induction h with | zero => simp | succ h ih =>
    dsimp only; rw [karySubtreeCount_succ, karySubtreeCount_succ]
    exact le_trans (Nat.pow_le_pow_left (Nat.add_le_add_right ih 1) k₁)
      (Nat.pow_le_pow_right (Nat.succ_pos _) hk)
/-- For fixed $k \ge 2$, the height sequence $h \mapsto t_k(h)$ is strictly increasing. -/
theorem strictMono_karySubtreeCount {k : ℕ} (hk : 2 ≤ k) : StrictMono (karySubtreeCount k) :=
  strictMono_nat_of_lt_succ fun h ↦ by
    rw [karySubtreeCount_succ]
    have hpow := Nat.pow_le_pow_right (by omega : 1 ≤ karySubtreeCount k h + 1) (by omega : 1 ≤ k)
    rw [pow_one] at hpow; omega
/-- For $h \ge 1$, the branching sequence $k \mapsto t_k(h)$ is strictly increasing on `ℕ`. -/
theorem strictMono_karySubtreeCount_left {h : ℕ} (hh : 1 ≤ h) :
    StrictMono (fun k : ℕ ↦ karySubtreeCount k h) := by
  intro k₁ k₂ hk; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hh
  dsimp only; rw [karySubtreeCount_succ, karySubtreeCount_succ]
  exact lt_of_le_of_lt
    (Nat.pow_le_pow_left (Nat.add_le_add_right (monotone_karySubtreeCount_left m hk.le) 1) k₁)
    (Nat.pow_lt_pow_right (Nat.succ_le_succ (one_le_karySubtreeCount k₂ m)) hk)
/-- For $h \ge 1$, $k \mapsto t_k(h)$ is strictly increasing on `Set.Ici 2`. -/
theorem strictMonoOn_karySubtreeCount_left {h : ℕ} (hh : 1 ≤ h) :
    StrictMonoOn (fun k : ℕ ↦ karySubtreeCount k h) (Set.Ici 2) :=
  (strictMono_karySubtreeCount_left hh).strictMonoOn _
/-- Translated subtree count $t'_k(h) = t_k(h) + 1$ of the perfect `k`-ary OR-tree of height `h`. -/
noncomputable def karySubtreeSucc (k h : ℕ) : ℕ := karySubtreeCount k h + 1
/-- Definitional unfolding $t'_k(h) = t_k(h) + 1$. -/
theorem karySubtreeSucc_def (k h : ℕ) : karySubtreeSucc k h = karySubtreeCount k h + 1 := by rfl
/-- Base value $t'_k(0) = 2$ for every `k : ℕ`. -/
@[simp] theorem karySubtreeSucc_zero (k : ℕ) : karySubtreeSucc k 0 = 2 := by
  rw [karySubtreeSucc_def, karySubtreeCount_zero]
/-- Translated recursion $t'_k(h + 1) = t'_k(h)^k + 1$ for all `k h : ℕ`. -/
theorem karySubtreeSucc_succ (k h : ℕ) : karySubtreeSucc k (h + 1) = karySubtreeSucc k h ^ k + 1 :=
  by rw [karySubtreeSucc_def, karySubtreeCount_succ, ← karySubtreeSucc_def]
/-- Lower bound $2 \le t'_k(h)$ for all `k h : ℕ`. -/
theorem two_le_karySubtreeSucc (k h : ℕ) : 2 ≤ karySubtreeSucc k h :=
  karySubtreeSucc_def k h ▸ Nat.succ_le_succ (one_le_karySubtreeCount k h)
/-- For $k \ge 2$, the translated sequence $h \mapsto t'_k(h)$ is strictly increasing. -/
theorem strictMono_karySubtreeSucc {k : ℕ} (hk : 2 ≤ k) : StrictMono (karySubtreeSucc k) :=
  fun _ _ hab ↦ Nat.add_lt_add_right (strictMono_karySubtreeCount hk hab) 1
/-- Double-exponential lower bound $2^{k^h} \le t'_k(h)$ for all `k h : ℕ`. -/
theorem two_pow_pow_le_karySubtreeSucc (k h : ℕ) : 2 ^ (k ^ h) ≤ karySubtreeSucc k h := by
  induction h with | zero => simp | succ h ih =>
    rw [karySubtreeSucc_succ, pow_succ, pow_mul]
    exact (Nat.pow_le_pow_left ih k).trans (Nat.le_succ _)
/-- Strict double-exponential lower bound $2^{k^h} < t'_k(h)$ for every height $h \ge 1$. -/
theorem two_pow_pow_lt_karySubtreeSucc (k : ℕ) {h : ℕ} (hh : 1 ≤ h) :
    2 ^ (k ^ h) < karySubtreeSucc k h := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hh; rw [karySubtreeSucc_succ, pow_succ, pow_mul]
  exact Nat.lt_succ_of_le (Nat.pow_le_pow_left (two_pow_pow_le_karySubtreeSucc k m) k)
/-- Logarithmic lower bound $k^h \log 2 \le \log t'_k(h)$ for all `k h : ℕ`. -/
theorem log_karySubtreeSucc_ge (k h : ℕ) :
    (k : ℝ) ^ h * Real.log 2 ≤ Real.log (karySubtreeSucc k h : ℝ) := by
  simpa [Nat.cast_pow, Real.log_pow] using Real.log_le_log (by positivity)
    (by exact_mod_cast two_pow_pow_le_karySubtreeSucc k h : ((2 ^ (k ^ h) : ℕ) : ℝ) ≤ _)
/-- Logarithmic increment $\alpha_k(i) = \log(1 + 1 / t'_k(i)^k)$ in the $\log t'_k$ recursion. -/
noncomputable def karyAlpha (k i : ℕ) : ℝ := Real.log (1 + 1 / ((karySubtreeSucc k i : ℝ) ^ k))
/-- Definitional unfolding of `karyAlpha`. -/
theorem karyAlpha_def (k i : ℕ) :
    karyAlpha k i = Real.log (1 + 1 / ((karySubtreeSucc k i : ℝ) ^ k)) := by rfl
/-- Evaluation of `karyAlpha` in inverse-power normal form. -/
@[simp] theorem karyAlpha_apply (k i : ℕ) :
    karyAlpha k i = Real.log (1 + ((karySubtreeSucc k i : ℝ) ^ k)⁻¹) := by
  rw [karyAlpha_def, one_div]
private lemma karySubtreeSucc_cast_pos (k i : ℕ) : (0 : ℝ) < (karySubtreeSucc k i : ℝ) := by
  exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (two_le_karySubtreeSucc k i)
/-- Positivity $0 < \alpha_k(i)$ for all `k i : ℕ`. -/
theorem karyAlpha_pos (k i : ℕ) : 0 < karyAlpha k i :=
  Real.log_pos (by linarith [div_pos one_pos (pow_pos (karySubtreeSucc_cast_pos k i) k)])
/-- Strict upper bound $\alpha_k(i) < 1 / t'_k(i)^k$ via $\log(1 + x) < x$ for $x > 0$. -/
theorem karyAlpha_lt_one_div (k i : ℕ) : karyAlpha k i < 1 / ((karySubtreeSucc k i : ℝ) ^ k) := by
  rw [karyAlpha_def]; have hx := div_pos one_pos (pow_pos (karySubtreeSucc_cast_pos k i) k)
  linarith [Real.log_lt_sub_one_of_pos (by linarith : 0 < 1 + 1 / ((karySubtreeSucc k i : ℝ) ^ k))
    (by linarith)]
/-- One-step logarithmic recursion $\log t'_k(h + 1) = k \log t'_k(h) + \alpha_k(h)$. -/
theorem log_karySubtreeSucc_succ (k h : ℕ) : Real.log (karySubtreeSucc k (h + 1) : ℝ) =
    (k : ℝ) * Real.log (karySubtreeSucc k h : ℝ) + karyAlpha k h := by
  have htk := pow_pos (karySubtreeSucc_cast_pos k h) k
  have hcast : (karySubtreeSucc k (h + 1) : ℝ) =
      (karySubtreeSucc k h : ℝ) ^ k * (1 + 1 / ((karySubtreeSucc k h : ℝ) ^ k)) := by
    rw [karySubtreeSucc_succ]; push_cast; field_simp [htk.ne']
  rw [hcast, Real.log_mul htk.ne' (by positivity), Real.log_pow, ← karyAlpha_def]
/-- Telescoping identity $\log t'_k(h) = k^h (\log 2 + \sum_{i=0}^{h-1} \alpha_k(i) / k^{i+1})$. -/
theorem log_karySubtreeSucc_eq {k : ℕ} (hk : 1 ≤ k) (h : ℕ) : Real.log (karySubtreeSucc k h : ℝ) =
    (k : ℝ) ^ h * (Real.log 2 + ∑ i ∈ Finset.range h, karyAlpha k i / (k : ℝ) ^ (i + 1)) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  induction h with | zero => simp | succ h ih =>
    rw [log_karySubtreeSucc_succ, ih, Finset.sum_range_succ, pow_succ]
    field_simp [hk0, pow_ne_zero (h + 1) hk0]; ring

/-! ### Series Representation $\gamma(k)$ and Remainder $\epsilon_k(h)$ -/

private lemma summable_div_pow_of_bdd {k : ℕ} (hk : 2 ≤ k) {f : ℕ → ℝ}
    (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1) : Summable (fun i : ℕ ↦ f i / (k : ℝ) ^ (i + 1)) := by
  have hr1 : (1 : ℝ) / (k : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast hk)
  refine Summable.of_nonneg_of_le (fun i ↦ div_nonneg (hf0 i) (by positivity)) (fun i ↦ ?_)
    ((summable_geometric_of_lt_one (by positivity) hr1).mul_left (1 / (k : ℝ)))
  rw [pow_succ']; exact (div_le_div_of_nonneg_right (hf1 i) (by positivity)).trans_eq
    (by rw [← one_div_mul_one_div, one_div_pow])
private lemma karyAlpha_le_one (k i : ℕ) : karyAlpha k i ≤ 1 := by
  refine (karyAlpha_lt_one_div k i).le.trans (div_le_one_of_le₀ (one_le_pow₀ ?_) (by positivity))
  exact_mod_cast le_trans (by decide : 1 ≤ 2) (two_le_karySubtreeSucc k i)
/-- For $k \ge 2$, $\sum_{i=0}^{\infty} \alpha_k(i + h) / k^{i+1}$ is summable for every `h : ℕ`. -/
theorem summable_karyAlpha_shift_div_pow {k : ℕ} (hk : 2 ≤ k) (h : ℕ) :
    Summable (fun i : ℕ ↦ karyAlpha k (i + h) / (k : ℝ) ^ (i + 1)) :=
  summable_div_pow_of_bdd hk (fun i ↦ (karyAlpha_pos k (i + h)).le) (fun _ ↦ karyAlpha_le_one k _)
/-- For $k \ge 2$, the defining series $\sum_{i=0}^{\infty} \alpha_k(i) / k^{i+1}$ is summable. -/
theorem summable_karyAlpha_div_pow {k : ℕ} (hk : 2 ≤ k) :
    Summable (fun i : ℕ ↦ karyAlpha k i / (k : ℝ) ^ (i + 1)) := by
  simpa using summable_karyAlpha_shift_div_pow hk 0
/-- Exponential growth exponent $\gamma(k) = \log 2 + \sum_{i=0}^{\infty} \alpha_k(i) / k^{i+1}$. -/
noncomputable def karyGamma (k : ℕ) : ℝ := Real.log 2 + ∑' i : ℕ, karyAlpha k i / (k : ℝ) ^ (i + 1)
/-- Definitional unfolding of `karyGamma`. -/
theorem karyGamma_def (k : ℕ) :
    karyGamma k = Real.log 2 + ∑' i : ℕ, karyAlpha k i / (k : ℝ) ^ (i + 1) := by rfl
/-- Tail remainder $\epsilon_k(h) = \sum_{i=0}^{\infty} \alpha_k(i + h) / k^{i+1}$. -/
noncomputable def karyEpsilon (k h : ℕ) : ℝ := ∑' i : ℕ, karyAlpha k (i + h) / (k : ℝ) ^ (i + 1)
/-- Definitional unfolding of `karyEpsilon`. -/
theorem karyEpsilon_def (k h : ℕ) :
    karyEpsilon k h = ∑' i : ℕ, karyAlpha k (i + h) / (k : ℝ) ^ (i + 1) := by rfl
/-- At height $h = 0$, $\gamma(k) = \log 2 + \epsilon_k(0)$. -/
theorem karyGamma_eq_log_two_add_karyEpsilon_zero (k : ℕ) :
    karyGamma k = Real.log 2 + karyEpsilon k 0 := by simp [karyGamma_def, karyEpsilon_def]
/-- Exact tail decomposition $\log t'_k(h) = k^h \gamma(k) - \epsilon_k(h)$ for $k \ge 2$. -/
theorem log_karySubtreeSucc_eq_karyGamma_sub {k : ℕ} (hk : 2 ≤ k) (h : ℕ) :
    Real.log (karySubtreeSucc k h : ℝ) = (k : ℝ) ^ h * karyGamma k - karyEpsilon k h := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [log_karySubtreeSucc_eq (by omega) h, karyGamma_def, karyEpsilon_def,
    ← (summable_karyAlpha_div_pow hk).sum_add_tsum_nat_add h]
  have htail : (k : ℝ) ^ h * (∑' i : ℕ, karyAlpha k (i + h) / (k : ℝ) ^ (i + h + 1)) =
      ∑' i : ℕ, karyAlpha k (i + h) / (k : ℝ) ^ (i + 1) := by
    rw [← tsum_mul_left]; refine tsum_congr fun i ↦ ?_
    rw [show i + h + 1 = h + (i + 1) by omega, pow_add]
    field_simp [pow_ne_zero h hk0, pow_ne_zero (i + 1) hk0]
  linarith
/-- Positivity $0 < \epsilon_k(h)$ of the logarithmic remainder for $k \ge 2$ and all `h : ℕ`. -/
theorem karyEpsilon_pos {k : ℕ} (hk : 2 ≤ k) (h : ℕ) : 0 < karyEpsilon k h :=
  Summable.tsum_pos (summable_karyAlpha_shift_div_pow hk h)
    (fun i ↦ div_nonneg (karyAlpha_pos k (i + h)).le (by positivity)) 0
    (div_pos (karyAlpha_pos k (0 + h)) (by positivity))
private lemma summable_one_div_pow_mul_karySubtreeSucc {k : ℕ} (hk : 2 ≤ k) (h : ℕ) :
    Summable (fun i : ℕ ↦ 1 / ((k : ℝ) ^ (i + 1) * (karySubtreeSucc k (i + h) : ℝ) ^ k)) := by
  refine (summable_div_pow_of_bdd hk (f := fun i ↦ 1 / ((karySubtreeSucc k (i + h) : ℝ) ^ k))
    (fun i ↦ div_nonneg zero_le_one (pow_pos (karySubtreeSucc_cast_pos k (i + h)) k).le)
    fun i ↦ ?_).congr fun _ ↦ by rw [div_div, mul_comm]
  exact div_le_one_of_le₀ (one_le_pow₀
    (by exact_mod_cast le_trans (by decide : 1 ≤ 2) (two_le_karySubtreeSucc k (i + h))))
    (by positivity)
/-- Series upper bound $\epsilon_k(h) < \sum_{i=0}^{\infty} 1 / (k^{i+1} t'_k(i + h)^k)$. -/
theorem karyEpsilon_lt_tsum {k : ℕ} (hk : 2 ≤ k) (h : ℕ) : karyEpsilon k h <
    ∑' i : ℕ, 1 / ((k : ℝ) ^ (i + 1) * (karySubtreeSucc k (i + h) : ℝ) ^ k) := by
  rw [karyEpsilon_def]; have hf := summable_karyAlpha_shift_div_pow hk h
  have hg := summable_one_div_pow_mul_karySubtreeSucc hk h
  have hterm : ∀ i : ℕ, karyAlpha k (i + h) / (k : ℝ) ^ (i + 1) <
      1 / ((k : ℝ) ^ (i + 1) * (karySubtreeSucc k (i + h) : ℝ) ^ k) := fun i ↦
    (div_lt_div_of_pos_right (karyAlpha_lt_one_div k (i + h)) (by positivity)).trans_eq
      (by rw [div_div, mul_comm])
  rw [hf.tsum_eq_zero_add, hg.tsum_eq_zero_add]
  exact add_lt_add_of_lt_of_le (hterm 0) (Summable.tsum_le_tsum (fun i ↦ (hterm (i + 1)).le)
    (hf.comp_injective Nat.succ_injective) (hg.comp_injective Nat.succ_injective))
/-- Upper bound $\epsilon_k(h) < \frac{1}{t'_k(h)^k (k - 1)}$ for $k \ge 2$ and all `h : ℕ`. -/
theorem karyEpsilon_lt_one_div_karySubtreeSucc {k : ℕ} (hk : 2 ≤ k) (h : ℕ) :
    karyEpsilon k h < 1 / (((karySubtreeSucc k h : ℝ) ^ k) * ((k : ℝ) - 1)) := by
  refine (karyEpsilon_lt_tsum hk h).trans_le ?_
  have hk0 : (0 : ℝ) < k := by positivity
  have hr0 : 0 ≤ (1 : ℝ) / k := by positivity
  have hr1 : (1 : ℝ) / k < 1 := (div_lt_one hk0).mpr (by exact_mod_cast hk)
  have hth_pos := pow_pos (karySubtreeSucc_cast_pos k h) k
  refine (Summable.tsum_le_tsum (fun i ↦ ?_) (summable_one_div_pow_mul_karySubtreeSucc hk h)
    ((summable_geometric_of_lt_one hr0 hr1).mul_left
      (1 / ((k : ℝ) * (karySubtreeSucc k h : ℝ) ^ k)))).trans_eq ?_
  · have hmono : (karySubtreeSucc k h : ℝ) ≤ karySubtreeSucc k (i + h) := by
      exact_mod_cast (strictMono_karySubtreeSucc hk).monotone (Nat.le_add_left h i)
    exact (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (karySubtreeSucc_cast_pos k h).le hmono k) (by positivity))).trans_eq
      (by rw [pow_succ', mul_right_comm (k : ℝ), ← one_div_mul_one_div, one_div_pow])
  · rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
    field_simp [hk0.ne', hth_pos.ne', (by linarith [Nat.ofNat_le_cast (α := ℝ) |>.mpr hk] :
      (k : ℝ) - 1 ≠ 0)]
/-- Double-exponential upper bound $\epsilon_k(h) < \frac{1}{2^{k^{h+1}} (k - 1)}$ for $k \ge 2$. -/
theorem karyEpsilon_lt_one_div_two_pow {k : ℕ} (hk : 2 ≤ k) (h : ℕ) :
    karyEpsilon k h < 1 / ((2 : ℝ) ^ (k ^ (h + 1)) * ((k : ℝ) - 1)) := by
  refine (karyEpsilon_lt_one_div_karySubtreeSucc hk h).trans_le ?_
  have hk_sub : (0 : ℝ) < (k : ℝ) - 1 := by linarith [Nat.ofNat_le_cast (α := ℝ) |>.mpr hk]
  have hpow : (2 : ℝ) ^ (k ^ (h + 1)) ≤ (karySubtreeSucc k h : ℝ) ^ k := by
    rw [pow_succ, pow_mul]; exact pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast two_pow_pow_le_karySubtreeSucc k h) k
  exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hpow hk_sub.le)

/-! ### First-Order Asymptotics of $\gamma(k)$ -/

/-- Strict lower bound $\log 2 < \gamma(k)$ for $k \ge 2$. -/
theorem log_two_lt_karyGamma {k : ℕ} (hk : 2 ≤ k) : Real.log 2 < karyGamma k := by
  rw [karyGamma_eq_log_two_add_karyEpsilon_zero]; linarith [karyEpsilon_pos hk 0]
/-- Upper bound $\gamma(k) < \log 2 + \frac{1}{2^k (k - 1)}$ for $k \ge 2$. -/
theorem karyGamma_lt_log_two_add {k : ℕ} (hk : 2 ≤ k) :
    karyGamma k < Real.log 2 + 1 / ((2 : ℝ) ^ k * ((k : ℝ) - 1)) := by
  rw [karyGamma_eq_log_two_add_karyEpsilon_zero]; simpa using karyEpsilon_lt_one_div_two_pow hk 0
/-- Asymptotic estimate $\gamma(k) - \log 2 = O(1 / (k 2^k))$ as $k \to \infty$. -/
theorem isBigO_karyGamma_sub_log_two : (fun k : ℕ ↦ karyGamma k - Real.log 2) =O[Filter.atTop]
    (fun k : ℕ ↦ 1 / ((k : ℝ) * (2 : ℝ) ^ k)) := by
  refine Asymptotics.IsBigO.of_bound 2 ?_; filter_upwards [Filter.eventually_ge_atTop 2] with k hk
  have hk_real : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
  have hk_sub : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hrhs_pos : 0 < 1 / ((k : ℝ) * (2 : ℝ) ^ k) := by positivity
  rw [Real.norm_of_nonneg (sub_pos.mpr (log_two_lt_karyGamma hk)).le,
    Real.norm_of_nonneg hrhs_pos.le]
  refine (sub_lt_iff_lt_add'.mpr (karyGamma_lt_log_two_add hk)).le.trans ?_
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k) (by linarith : (0 : ℝ) ≤ k - 2)]
/-- Convergence $\lim_{k \to \infty} \gamma(k) = \log 2$ in `nhds (Real.log 2)`. -/
theorem tendsto_karyGamma_atTop_nhds :
    Filter.Tendsto karyGamma Filter.atTop (nhds (Real.log 2)) := by
  have h0 : Filter.Tendsto (fun k : ℕ ↦ Real.log 2 + ((1 : ℝ) / 2) ^ k)
      Filter.atTop (nhds (Real.log 2 + 0)) :=
    tendsto_const_nhds.add (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num))
  rw [add_zero] at h0; refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with k hk using (log_two_lt_karyGamma hk).le
  · filter_upwards [Filter.eventually_ge_atTop 2] with k hk
    have hk_sub : (1 : ℝ) ≤ (k : ℝ) - 1 := by linarith [Nat.ofNat_le_cast (α := ℝ) |>.mpr hk]
    linarith [karyGamma_lt_log_two_add hk, (one_div_pow (2 : ℝ) k).symm ▸ one_div_le_one_div_of_le
      (by positivity : (0 : ℝ) < (2 : ℝ) ^ k) (le_mul_of_one_le_right (by positivity) hk_sub)]
/-- Right-hand convergence $\lim_{k \to \infty} \gamma(k) = (\log 2)^+$ from above. -/
theorem tendsto_karyGamma_atTop :
    Filter.Tendsto karyGamma Filter.atTop (nhdsWithin (Real.log 2) (Set.Ioi (Real.log 2))) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_karyGamma_atTop_nhds ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with k hk using log_two_lt_karyGamma hk

/-! ### Closed-Form Floor Formula for $t_k(h)$ -/

/-- Base constant $c(k) = e^{\gamma(k)}$ governing double-exponential growth of $t_k(h)$. -/
noncomputable def karyBase (k : ℕ) : ℝ := Real.exp (karyGamma k)
/-- Definitional unfolding of `karyBase`. -/
theorem karyBase_def (k : ℕ) : karyBase k = Real.exp (karyGamma k) := by rfl
/-- Lower bound $2 < c(k)$ for $k \ge 2$. -/
theorem two_lt_karyBase {k : ℕ} (hk : 2 ≤ k) : 2 < karyBase k := by
  rw [karyBase_def, ← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  exact Real.exp_lt_exp.mpr (log_two_lt_karyGamma hk)
/-- Upper bound $c(k) < 3$ for every $k \ge 2$ (via $\gamma(k) < \log 2 + 1/4$). -/
theorem karyBase_lt_three {k : ℕ} (hk : 2 ≤ k) : karyBase k < 3 := by
  have h2pow : (4 : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hk_sub : (1 : ℝ) ≤ (k : ℝ) - 1 := by linarith [Nat.ofNat_le_cast (α := ℝ) |>.mpr hk]
  have hgamma : karyGamma k < Real.log 2 + 1 / 4 := by
    linarith [karyGamma_lt_log_two_add hk, one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4)
      (by nlinarith : (4 : ℝ) ≤ (2 : ℝ) ^ k * ((k : ℝ) - 1))]
  have hexp_neg : (3 : ℝ) / 4 < Real.exp (-(1 / 4 : ℝ)) := by
    linarith [Real.add_one_lt_exp (by norm_num : -(1 / 4 : ℝ) ≠ 0)]
  have hprod : Real.exp (1 / 4 : ℝ) * Real.exp (-(1 / 4 : ℝ)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hexp_quarter : Real.exp (1 / 4 : ℝ) < 4 / 3 := by nlinarith [Real.exp_pos (1 / 4 : ℝ)]
  have hexp := Real.exp_lt_exp.mpr hgamma
  rw [Real.exp_add, Real.exp_log (by norm_num)] at hexp; rw [karyBase_def]; linarith
private lemma karyBase_pow_eq_exp (k h : ℕ) :
    (karyBase k) ^ (k ^ h) = Real.exp ((k : ℝ) ^ h * karyGamma k) := by
  rw [karyBase_def, ← Real.exp_nat_mul, Nat.cast_pow]
/-- Strict upper bound $t'_k(h) < c(k)^{k^h}$ for $k \ge 2$ and all `h : ℕ`. -/
theorem karySubtreeSucc_lt_karyBase_pow {k : ℕ} (hk : 2 ≤ k) (h : ℕ) :
    (karySubtreeSucc k h : ℝ) < (karyBase k) ^ (k ^ h) := by
  rw [← Real.exp_log (karySubtreeSucc_cast_pos k h), log_karySubtreeSucc_eq_karyGamma_sub hk h,
    karyBase_pow_eq_exp]; exact Real.exp_lt_exp.mpr (by linarith [karyEpsilon_pos hk h])
/-- Strict lower bound $c(k)^{k^h} - 1 < t'_k(h)$ for $k \ge 2$ and all `h : ℕ`. -/
theorem karyBase_pow_sub_one_lt_karySubtreeSucc {k : ℕ} (hk : 2 ≤ k) (h : ℕ) :
    (karyBase k) ^ (k ^ h) - 1 < (karySubtreeSucc k h : ℝ) := by
  have heps_pos := karyEpsilon_pos hk h
  have hexp_gt : 1 - karyEpsilon k h < Real.exp (-karyEpsilon k h) := by
    linarith [Real.add_one_lt_exp (neg_ne_zero.mpr heps_pos.ne')]
  have hbase_pos : 0 < (karyBase k) ^ (k ^ h) := by rw [karyBase_pow_eq_exp]; exact Real.exp_pos _
  have hsucc_eq : (karySubtreeSucc k h : ℝ) =
      (karyBase k) ^ (k ^ h) * Real.exp (-karyEpsilon k h) := by
    rw [← Real.exp_log (karySubtreeSucc_cast_pos k h), log_karySubtreeSucc_eq_karyGamma_sub hk h,
      Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg, karyBase_pow_eq_exp]
  have hgt := hsucc_eq ▸ mul_lt_mul_of_pos_left hexp_gt hbase_pos
  have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hcpow_lt : (karyBase k) ^ (k ^ h) < (2 : ℝ) ^ (k ^ (h + 1)) := by
    rw [pow_succ', pow_mul]; exact pow_lt_pow_left₀ (by linarith [karyBase_lt_three hk])
      (by rw [karyBase_def]; exact (Real.exp_pos _).le) (pow_ne_zero h (by omega))
  have hk_sub : (1 : ℝ) ≤ (k : ℝ) - 1 := by linarith [Nat.ofNat_le_cast (α := ℝ) |>.mpr hk]
  have heps_lt := (karyEpsilon_lt_one_div_two_pow hk h).trans_le (one_div_le_one_div_of_le
    (by positivity) (le_mul_of_one_le_right (by positivity) hk_sub))
  linarith [(mul_lt_mul'' hcpow_lt heps_lt hbase_pos.le heps_pos.le).trans_eq
    (mul_one_div_cancel (by positivity))]
/-- Integer floor identity $\lfloor c(k)^{k^h} \rfloor = t_k(h) + 1$ for $k \ge 2$ and `h : ℕ`. -/
theorem intFloor_karyBase_pow {k : ℕ} (hk : 2 ≤ k) (h : ℕ) :
    Int.floor ((karyBase k) ^ (k ^ h)) = (karySubtreeCount k h : ℤ) + 1 := by
  rw [Int.floor_eq_iff]; have hlt := karySubtreeSucc_lt_karyBase_pow hk h
  have hgt := karyBase_pow_sub_one_lt_karySubtreeSucc hk h
  rw [karySubtreeSucc_def, Nat.cast_add, Nat.cast_one] at hlt hgt; push_cast
  exact ⟨by linarith, by linarith⟩
/-- Closed-form integer identity $t_k(h) = \lfloor c(k)^{k^h} \rfloor - 1$ for $k \ge 2$. -/
theorem karySubtreeCount_coe_int_eq_floor_sub_one {k : ℕ} (hk : 2 ≤ k) (h : ℕ) :
    (karySubtreeCount k h : ℤ) = Int.floor ((karyBase k) ^ (k ^ h)) - 1 := by
  rw [intFloor_karyBase_pow hk h, add_sub_cancel_right]
/-- Closed-form natural-number identity $t_k(h) = \lfloor c(k)^{k^h} \rfloor_{\mathbb{N}} - 1$. -/
theorem karySubtreeCount_eq_natFloor_sub_one {k : ℕ} (hk : 2 ≤ k) (h : ℕ) :
    karySubtreeCount k h = Nat.floor ((karyBase k) ^ (k ^ h)) - 1 := by
  have hnn : 0 ≤ (karyBase k) ^ (k ^ h) := by rw [karyBase_pow_eq_exp]; exact (Real.exp_pos _).le
  have hint := intFloor_karyBase_pow hk h; rw [← Int.natCast_floor_eq_floor hnn] at hint
  have hnat : Nat.floor ((karyBase k) ^ (k ^ h)) = karySubtreeCount k h + 1 := by
    exact_mod_cast hint
  omega
/-- Convergence $\lim_{k \to \infty} c(k) = 2$ in `nhds 2`. -/
theorem tendsto_karyBase_atTop_nhds : Filter.Tendsto karyBase Filter.atTop (nhds 2) := by
  rw [show karyBase = Real.exp ∘ karyGamma by ext k; exact karyBase_def k]
  simpa [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using
    (Real.continuous_exp.tendsto (Real.log 2)).comp tendsto_karyGamma_atTop_nhds
/-- Right-hand convergence $\lim_{k \to \infty} c(k) = 2^+$ from above. -/
theorem tendsto_karyBase_atTop :
    Filter.Tendsto karyBase Filter.atTop (nhdsWithin 2 (Set.Ioi 2)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_karyBase_atTop_nhds ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with k hk using two_lt_karyBase hk

/-! ### Second-Order Asymptotics and Strict Antitonicity of $\gamma(k)$ and $c(k)$ -/

private lemma karyGamma_eq_log_two_add_first_add_eps {k : ℕ} (hk : 2 ≤ k) : karyGamma k =
    Real.log 2 + Real.log (1 + (2 : ℝ)⁻¹ ^ k) / (k : ℝ) + karyEpsilon k 1 / (k : ℝ) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 := log_karySubtreeSucc_eq (by omega : 1 ≤ k) 1
  have h2 := log_karySubtreeSucc_eq_karyGamma_sub hk 1
  simp only [pow_one, Finset.range_one, Finset.sum_singleton, zero_add, karyAlpha_def,
    karySubtreeSucc_zero, Nat.cast_ofNat, one_div] at h1 h2
  rw [← inv_pow] at h1; have heq := h1.symm.trans h2; field_simp [hk0] at heq ⊢; linarith
/-- Refined lower bound $\log 2 + \frac{\log(1 + 2^{-k})}{k} < \gamma(k)$ for $k \ge 2$. -/
theorem log_two_add_lt_karyGamma {k : ℕ} (hk : 2 ≤ k) :
    Real.log 2 + Real.log (1 + (2 : ℝ)⁻¹ ^ k) / (k : ℝ) < karyGamma k := by
  rw [karyGamma_eq_log_two_add_first_add_eps hk]
  linarith [div_pos (karyEpsilon_pos hk 1) (by positivity : (0 : ℝ) < k)]
/-- Refined upper bound
$\gamma(k) < \log 2 + \frac{\log(1 + 2^{-k})}{k} + \frac{1}{2^{k^2} k (k - 1)}$ for $k \ge 2$. -/
theorem karyGamma_lt_log_two_add_tight {k : ℕ} (hk : 2 ≤ k) : karyGamma k <
    Real.log 2 + Real.log (1 + (2 : ℝ)⁻¹ ^ k) / (k : ℝ) +
      1 / ((2 : ℝ) ^ (k ^ 2) * (k : ℝ) * ((k : ℝ) - 1)) := by
  rw [karyGamma_eq_log_two_add_first_add_eps hk]
  have hdiv := div_lt_div_of_pos_right (karyEpsilon_lt_one_div_two_pow hk 1)
    (by positivity : (0 : ℝ) < k)
  linarith [(by rw [div_div]; ring_nf : (1 / ((2 : ℝ) ^ (k ^ 2) * ((k : ℝ) - 1))) / (k : ℝ) =
    1 / ((2 : ℝ) ^ (k ^ 2) * (k : ℝ) * ((k : ℝ) - 1)))]
private lemma exp_log_two_add_first (k : ℕ) :
    Real.exp (Real.log 2 + Real.log (1 + (2 : ℝ)⁻¹ ^ k) / (k : ℝ)) =
      2 * (1 + (2 : ℝ)⁻¹ ^ k) ^ ((k : ℝ)⁻¹) := by
  rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2), div_eq_mul_inv,
    ← Real.rpow_def_of_pos (by positivity)]
/-- Refined lower bound $2 (1 + 2^{-k})^{1/k} < c(k)$ for $k \ge 2$. -/
theorem two_mul_rpow_lt_karyBase {k : ℕ} (hk : 2 ≤ k) :
    2 * (1 + (2 : ℝ)⁻¹ ^ k) ^ ((k : ℝ)⁻¹) < karyBase k :=
  exp_log_two_add_first k ▸ Real.exp_lt_exp.mpr (log_two_add_lt_karyGamma hk)
/-- The sequence $k \mapsto \gamma(k)$ is strictly decreasing on `Set.Ici 2`. -/
theorem strictAntiOn_karyGamma : StrictAntiOn karyGamma (Set.Ici 2) := by
  intro k₁ hk₁ k₂ hk₂ hlt; simp only [Set.mem_Ici] at hk₁ hk₂
  have hs₁ := summable_karyAlpha_div_pow hk₁; have hs₂ := summable_karyAlpha_div_pow hk₂
  have hterm : ∀ i : ℕ, karyAlpha k₂ i / (k₂ : ℝ) ^ (i + 1) <
      karyAlpha k₁ i / (k₁ : ℝ) ^ (i + 1) := fun i ↦ by
    have hmono : karySubtreeSucc k₁ i ≤ karySubtreeSucc k₂ i :=
      Nat.add_le_add_right (monotone_karySubtreeCount_left i hlt.le) 1
    have hpow_nat := lt_of_le_of_lt (Nat.pow_le_pow_left hmono k₁)
      (Nat.pow_lt_pow_right (two_le_karySubtreeSucc k₂ i) hlt)
    have hinv := one_div_lt_one_div_of_lt (pow_pos (karySubtreeSucc_cast_pos k₁ i) k₁)
      (by exact_mod_cast hpow_nat : (karySubtreeSucc k₁ i : ℝ) ^ k₁ <
        (karySubtreeSucc k₂ i : ℝ) ^ k₂)
    have halpha : karyAlpha k₂ i < karyAlpha k₁ i := by
      rw [karyAlpha_def, karyAlpha_def]; exact Real.log_lt_log (by positivity) (by linarith)
    exact (div_lt_div_of_pos_right halpha (by positivity)).trans
      (div_lt_div_of_pos_left (karyAlpha_pos k₁ i) (by positivity)
        (pow_lt_pow_left₀ (by exact_mod_cast hlt) (by positivity) (Nat.succ_ne_zero i)))
  have hsum_lt : (∑' i : ℕ, karyAlpha k₂ i / (k₂ : ℝ) ^ (i + 1)) <
      ∑' i : ℕ, karyAlpha k₁ i / (k₁ : ℝ) ^ (i + 1) := by
    rw [hs₂.tsum_eq_zero_add, hs₁.tsum_eq_zero_add]
    exact add_lt_add_of_lt_of_le (hterm 0) (Summable.tsum_le_tsum (fun i ↦ (hterm (i + 1)).le)
      (hs₂.comp_injective Nat.succ_injective) (hs₁.comp_injective Nat.succ_injective))
  rw [karyGamma_def, karyGamma_def]; linarith
/-- The base sequence $k \mapsto c(k)$ is strictly decreasing on `Set.Ici 2`. -/
theorem strictAntiOn_karyBase : StrictAntiOn karyBase (Set.Ici 2) :=
  fun _ hk₁ _ hk₂ hlt ↦ Real.exp_strictMono (strictAntiOn_karyGamma hk₁ hk₂ hlt)
private lemma tight_rem_le_two_mul_inv {k : ℕ} (hk : 2 ≤ k) :
    karyGamma k - (Real.log 2 + Real.log (1 + (2 : ℝ)⁻¹ ^ k) / (k : ℝ)) ≤
      2 * ((k : ℝ) ^ 2 * (2 : ℝ) ^ (k ^ 2))⁻¹ := by
  have hk_real : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
  have hk_sub : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  refine (sub_lt_iff_lt_add'.mpr (karyGamma_lt_log_two_add_tight hk)).le.trans ?_
  rw [← one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (k ^ 2))
    (by positivity : (0 : ℝ) ≤ k)) (by linarith : (0 : ℝ) ≤ k - 2)]
/-- Tight big-$O$ asymptotic $\gamma(k) - \bigl(\log 2 + \frac{\log(1 + 2^{-k})}{k}\bigr) =
O(k^{-2} 2^{-k^2})$ as $k \to \infty$. -/
theorem isBigO_karyGamma_tight :
    (fun k : ℕ ↦ karyGamma k - (Real.log 2 + Real.log (1 + (2 : ℝ)⁻¹ ^ k) / (k : ℝ)))
      =O[Filter.atTop] (fun k : ℕ ↦ ((k : ℝ) ^ 2 * (2 : ℝ) ^ (k ^ 2))⁻¹) := by
  refine Asymptotics.IsBigO.of_bound 2 ?_; filter_upwards [Filter.eventually_ge_atTop 2] with k hk
  have hrhs_pos : 0 < ((k : ℝ) ^ 2 * (2 : ℝ) ^ (k ^ 2))⁻¹ := by positivity
  rw [Real.norm_of_nonneg (sub_pos.mpr (log_two_add_lt_karyGamma hk)).le,
    Real.norm_of_nonneg hrhs_pos.le]; exact tight_rem_le_two_mul_inv hk
private lemma exp_sub_one_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x - 1 ≤ 2 * x := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  nlinarith [(mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le).trans_eq
    (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])]
/-- Tight big-$O$ asymptotic $c(k) - 2 (1 + 2^{-k})^{1/k} = O(k^{-2} 2^{-k^2})$ as
$k \to \infty$. -/
theorem isBigO_karyBase_tight :
    (fun k : ℕ ↦ karyBase k - 2 * (1 + (2 : ℝ)⁻¹ ^ k) ^ ((k : ℝ)⁻¹))
      =O[Filter.atTop] (fun k : ℕ ↦ ((k : ℝ) ^ 2 * (2 : ℝ) ^ (k ^ 2))⁻¹) := by
  refine Asymptotics.IsBigO.of_bound 12 ?_; filter_upwards [Filter.eventually_ge_atTop 2] with k hk
  have hk_real : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
  let a : ℝ := Real.log 2 + Real.log (1 + (2 : ℝ)⁻¹ ^ k) / (k : ℝ)
  let d : ℝ := karyGamma k - a
  have hd_pos : 0 < d := sub_pos.mpr (log_two_add_lt_karyGamma hk)
  have hd_bound : d ≤ 2 * ((k : ℝ) ^ 2 * (2 : ℝ) ^ (k ^ 2))⁻¹ := tight_rem_le_two_mul_inv hk
  have h2k2 : (16 : ℝ) ≤ (2 : ℝ) ^ (k ^ 2) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by nlinarith : 4 ≤ k ^ 2)
  have h64 : (64 : ℝ) ≤ (k : ℝ) ^ 2 * (2 : ℝ) ^ (k ^ 2) := by nlinarith
  have hd_half : d ≤ 1 / 2 := by linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 64) h64]
  have hrew : karyBase k - 2 * (1 + (2 : ℝ)⁻¹ ^ k) ^ ((k : ℝ)⁻¹) =
      2 * (1 + (2 : ℝ)⁻¹ ^ k) ^ ((k : ℝ)⁻¹) * (Real.exp d - 1) := by
    rw [karyBase_def, show karyGamma k = a + d from (add_sub_cancel a _).symm,
      Real.exp_add, exp_log_two_add_first k]; ring
  have hbase_lt := (two_mul_rpow_lt_karyBase hk).trans (karyBase_lt_three hk)
  have hbase_pos : 0 < 2 * (1 + (2 : ℝ)⁻¹ ^ k) ^ ((k : ℝ)⁻¹) := by positivity
  have hexp_ge : 0 ≤ Real.exp d - 1 := sub_nonneg.mpr (Real.one_le_exp hd_pos.le)
  have hexp_le := exp_sub_one_le_two_mul hd_pos.le hd_half
  have hrhs_pos : 0 < ((k : ℝ) ^ 2 * (2 : ℝ) ^ (k ^ 2))⁻¹ := by positivity
  rw [Real.norm_of_nonneg (hrew ▸ mul_nonneg hbase_pos.le hexp_ge),
    Real.norm_of_nonneg hrhs_pos.le, hrew]; nlinarith

/-! ### Singly Exponential Vertex-Normalized Asymptotics -/

private lemma natCard_perfectKary_cast_eq {k : ℕ} (hk : 2 ≤ k) (h : ℕ) :
    (Nat.card {w : List (Fin k) // w.length ≤ h} : ℝ) =
      ((k : ℝ) ^ (h + 1) - 1) / ((k : ℝ) - 1) := by
  rw [natCard_perfectKaryORTree hk h, ← Nat.geomSum_eq hk (h + 1)]; push_cast
  exact geom_sum_eq (by exact_mod_cast (by omega : k ≠ 1)) (h + 1)
/-- For $k \ge 2$, $\log t_k(h) / |V(\tau_k(h))|$ converges to $(1 - 1 / k) \gamma(k)$. -/
theorem tendsto_log_karySubtreeCount_div_natCard {k : ℕ} (hk : 2 ≤ k) :
    Filter.Tendsto (fun h : ℕ ↦ Real.log (karySubtreeCount k h : ℝ) /
      (Nat.card {w : List (Fin k) // w.length ≤ h} : ℝ))
      Filter.atTop (nhds ((1 - 1 / (k : ℝ)) * karyGamma k)) := by
  have hk_real : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
  have hk_pos : (0 : ℝ) < k := by linarith
  have hk_sub_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hpow_zero : Filter.Tendsto (fun h : ℕ ↦ (1 / (k : ℝ)) ^ h) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one hk_pos).mpr (by linarith))
  have hpow_succ : Filter.Tendsto (fun h : ℕ ↦ (1 / (k : ℝ)) ^ (h + 1)) Filter.atTop (nhds 0) := by
    simpa [pow_succ, zero_mul] using hpow_zero.mul_const (1 / (k : ℝ))
  have hn_ge : ∀ h : ℕ, (k : ℝ) ^ h ≤ Nat.card {w : List (Fin k) // w.length ≤ h} := fun h ↦ by
    rw [natCard_perfectKaryORTree hk h, ← Nat.geomSum_eq hk (h + 1), Finset.sum_range_succ]
    exact_mod_cast Nat.le_add_left (k ^ h) _
  have hratio : Filter.Tendsto (fun h : ℕ ↦ (k : ℝ) ^ h /
      (Nat.card {w : List (Fin k) // w.length ≤ h} : ℝ)) Filter.atTop (nhds (1 - 1 / (k : ℝ))) := by
    have heq : (fun h : ℕ ↦ (k : ℝ) ^ h / (Nat.card {w : List (Fin k) // w.length ≤ h} : ℝ)) =
        fun h : ℕ ↦ (1 - 1 / (k : ℝ)) / (1 - (1 / (k : ℝ)) ^ (h + 1)) := by
      ext h; rw [natCard_perfectKary_cast_eq hk h, one_div_pow]
      have hkp1_gt : (1 : ℝ) < (k : ℝ) ^ (h + 1) := one_lt_pow₀ (by linarith) (Nat.succ_ne_zero h)
      have hden1 : (k : ℝ) ^ (h + 1) - 1 ≠ 0 := by linarith
      have hden2 : 1 - ((k : ℝ) ^ (h + 1))⁻¹ ≠ 0 := fun _ ↦
        hkp1_gt.ne' (inv_eq_one.mp (by linarith))
      rw [pow_succ']; field_simp [hk_pos.ne', hk_sub_pos.ne', hden1, hden2]
    have hden_lim : Filter.Tendsto (fun h : ℕ ↦ 1 - (1 / (k : ℝ)) ^ (h + 1))
        Filter.atTop (nhds 1) := by simpa using tendsto_const_nhds.sub hpow_succ
    have hdiv := Filter.Tendsto.div (tendsto_const_nhds (x := 1 - 1 / (k : ℝ))) hden_lim one_ne_zero
    rw [div_one] at hdiv; rw [heq]; exact hdiv
  have hinv_n : Filter.Tendsto (fun h : ℕ ↦ (1 + Real.log 2) /
      (Nat.card {w : List (Fin k) // w.length ≤ h} : ℝ)) Filter.atTop (nhds 0) := by
    have hupper : Filter.Tendsto (fun h : ℕ ↦ (1 + Real.log 2) * (1 / (k : ℝ)) ^ h)
        Filter.atTop (nhds 0) := by simpa using hpow_zero.const_mul (1 + Real.log 2)
    have hlog2 : 0 ≤ 1 + Real.log 2 := by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun _ ↦ by positivity) fun h ↦ (div_le_div_of_nonneg_left hlog2 (by positivity)
        (hn_ge h)).trans_eq (by rw [div_eq_mul_one_div, one_div_pow])
  have hhi : Filter.Tendsto (fun h : ℕ ↦ ((k : ℝ) ^ h * karyGamma k) /
      (Nat.card {w : List (Fin k) // w.length ≤ h} : ℝ))
      Filter.atTop (nhds ((1 - 1 / (k : ℝ)) * karyGamma k)) := by
    simpa [mul_div_right_comm] using hratio.mul_const (karyGamma k)
  have hlo : Filter.Tendsto (fun h : ℕ ↦ ((k : ℝ) ^ h * karyGamma k - (1 + Real.log 2)) /
      (Nat.card {w : List (Fin k) // w.length ≤ h} : ℝ))
      Filter.atTop (nhds ((1 - 1 / (k : ℝ)) * karyGamma k)) := by
    simpa [sub_div, sub_zero] using hhi.sub hinv_n
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi (fun h ↦ ?_) (fun h ↦ ?_)
  · refine div_le_div_of_nonneg_right ?_ (by positivity)
    have ht1 : (1 : ℝ) ≤ karySubtreeCount k h := by exact_mod_cast one_le_karySubtreeCount k h
    have hhalf : (karySubtreeSucc k h : ℝ) / 2 ≤ karySubtreeCount k h := by
      rw [karySubtreeSucc_def, Nat.cast_add, Nat.cast_one]; linarith
    have hlog_ge := Real.log_le_log (div_pos (karySubtreeSucc_cast_pos k h) (by norm_num)) hhalf
    rw [Real.log_div (karySubtreeSucc_cast_pos k h).ne' (by norm_num)] at hlog_ge
    have hkpow : 2 ≤ k ^ (h + 1) := le_trans (by simpa using hk)
      (Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ (Nat.zero_le h)))
    have h2pow : (4 : ℝ) ≤ (2 : ℝ) ^ (k ^ (h + 1)) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hkpow
    linarith [karyEpsilon_lt_one_div_two_pow hk h, log_karySubtreeSucc_eq_karyGamma_sub hk h,
      one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4)
        (by nlinarith : (4 : ℝ) ≤ (2 : ℝ) ^ (k ^ (h + 1)) * ((k : ℝ) - 1))]
  · refine div_le_div_of_nonneg_right ?_ (by positivity)
    have ht_pos : (0 : ℝ) < karySubtreeCount k h := by exact_mod_cast one_le_karySubtreeCount k h
    have ht_le : (karySubtreeCount k h : ℝ) ≤ karySubtreeSucc k h := by
      rw [karySubtreeSucc_def, Nat.cast_add, Nat.cast_one]; linarith
    linarith [Real.log_le_log ht_pos ht_le, log_karySubtreeSucc_eq_karyGamma_sub hk h,
      karyEpsilon_pos hk h]
/-- Asymptotic $(1 - 1 / k) \gamma(k) - (1 - 1 / k) \log 2 = O(1 / (k 2^k))$ as $k \to \infty$. -/
theorem isBigO_scaled_karyGamma_sub_log_two :
    (fun k : ℕ ↦ (1 - 1 / (k : ℝ)) * karyGamma k - (1 - 1 / (k : ℝ)) * Real.log 2)
      =O[Filter.atTop] (fun k : ℕ ↦ 1 / ((k : ℝ) * (2 : ℝ) ^ k)) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_; filter_upwards [Filter.eventually_ge_atTop 2] with k hk
  have hk_real : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
  have hk_pos : (0 : ℝ) < k := by linarith
  have hk_sub : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hfac_pos : 0 < 1 - 1 / (k : ℝ) := one_sub_div hk_pos.ne' ▸ div_pos hk_sub hk_pos
  have hg_pos := sub_pos.mpr (log_two_lt_karyGamma hk)
  have hg_lt := sub_lt_iff_lt_add'.mpr (karyGamma_lt_log_two_add hk)
  have hrhs_pos : 0 < 1 / ((k : ℝ) * (2 : ℝ) ^ k) := by positivity
  rw [← mul_sub, Real.norm_of_nonneg (mul_nonneg hfac_pos.le hg_pos.le),
    Real.norm_of_nonneg hrhs_pos.le, one_mul]
  exact (mul_le_mul_of_nonneg_left hg_lt.le hfac_pos.le).trans_eq
    (by rw [one_sub_div hk_pos.ne']; field_simp [hk_pos.ne', hk_sub.ne'])
private lemma three_mul_succ_le_two_pow_succ {k : ℕ} (hk : 3 ≤ k) : 3 * (k + 1) ≤ 2 ^ (k + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk; induction m with
  | zero => decide
  | succ m ih =>
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ 3 + m + 1)
    rw [show 3 + (m + 1) + 1 = (3 + m + 1) + 1 by omega, pow_succ']; omega
private lemma scaled_karyGamma_lt_succ {k : ℕ} (hk : 2 ≤ k) :
    (1 - 1 / (k : ℝ)) * karyGamma k < (1 - 1 / ((k + 1 : ℕ) : ℝ)) * karyGamma (k + 1) := by
  rcases eq_or_lt_of_le hk with rfl | hk_ge3
  · have ht := karyGamma_lt_log_two_add_tight (by decide : 2 ≤ 2)
    have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 + (2 : ℝ)⁻¹ ^ 2) (by norm_num)
    have hg3 := log_two_lt_karyGamma (by decide : 2 ≤ 3)
    norm_num at ht h; push_cast; linarith [Real.log_two_gt_d9]
  · have hk_real : (3 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk_ge3
    have hk_pos : (0 : ℝ) < k := by linarith
    have hk_sub : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    have hfac_pos : 0 < 1 - 1 / (k : ℝ) := one_sub_div hk_pos.ne' ▸ div_pos hk_sub hk_pos
    have hmul := mul_lt_mul_of_pos_left (karyGamma_lt_log_two_add hk) hfac_pos
    have hsimp : (1 - 1 / (k : ℝ)) * (1 / ((2 : ℝ) ^ k * ((k : ℝ) - 1))) =
        1 / ((k : ℝ) * (2 : ℝ) ^ k) := by
      rw [one_sub_div hk_pos.ne']; field_simp [hk_pos.ne', hk_sub.ne']
    have hfac_next : 0 < 1 - 1 / ((k + 1 : ℕ) : ℝ) := by
      push_cast; rw [one_sub_div (by positivity)]; exact div_pos (by linarith) (by positivity)
    have hlower := mul_lt_mul_of_pos_left (log_two_lt_karyGamma (by omega : 2 ≤ k + 1)) hfac_next
    have hnat : (3 : ℝ) * ((k : ℝ) + 1) ≤ 2 * (2 : ℝ) ^ k := by
      have h := three_mul_succ_le_two_pow_succ hk_ge3; rw [pow_succ'] at h; exact_mod_cast h
    have hstep_ineq : (k : ℝ) + 1 ≤ Real.log 2 * (2 : ℝ) ^ k := by
      nlinarith [Real.log_two_gt_d9, pow_pos (by norm_num : (0 : ℝ) < 2) k]
    have hkey : 1 / ((k : ℝ) * (2 : ℝ) ^ k) ≤ Real.log 2 / ((k : ℝ) * ((k : ℝ) + 1)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hdiff : (1 - 1 / ((k + 1 : ℕ) : ℝ)) * Real.log 2 -
        (1 - 1 / (k : ℝ)) * Real.log 2 = Real.log 2 / ((k : ℝ) * ((k : ℝ) + 1)) := by
      push_cast; field_simp [hk_pos.ne', (by positivity : (k : ℝ) + 1 ≠ 0)]; ring
    linarith
/-- The exponent $k \mapsto (1 - 1 / k) \gamma(k)$ is strictly increasing on `Set.Ici 2`. -/
theorem strictMonoOn_scaled_karyGamma :
    StrictMonoOn (fun k : ℕ ↦ (1 - 1 / (k : ℝ)) * karyGamma k) (Set.Ici 2) := by
  intro k₁ hk₁ k₂ hk₂ hlt; clear hk₂; simp only [Set.mem_Ici] at hk₁
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt; clear hlt; induction d with
  | zero => simpa using scaled_karyGamma_lt_succ hk₁
  | succ d ih =>
    exact ih.trans (by
      simpa [Nat.add_assoc] using scaled_karyGamma_lt_succ (by omega : 2 ≤ k₁ + d + 1))
/-- Left-hand convergence $\lim_{k \to \infty} (1 - 1 / k) \gamma(k) = (\log 2)^-$ from below. -/
theorem tendsto_scaled_karyGamma_atTop :
    Filter.Tendsto (fun k : ℕ ↦ (1 - 1 / (k : ℝ)) * karyGamma k)
      Filter.atTop (nhdsWithin (Real.log 2) (Set.Iio (Real.log 2))) := by
  have hinv : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hlim : Filter.Tendsto (fun k : ℕ ↦ (1 - 1 / (k : ℝ)) * karyGamma k)
      Filter.atTop (nhds (Real.log 2)) := by
    simpa [one_mul] using (by simpa using tendsto_const_nhds.sub hinv :
      Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) - 1 / k) Filter.atTop (nhds 1)).mul
      tendsto_karyGamma_atTop_nhds
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with k hk
  refine (scaled_karyGamma_lt_succ hk).trans_le (ge_of_tendsto hlim ?_)
  filter_upwards [Filter.eventually_ge_atTop (k + 1)] with m hm
  exact strictMonoOn_scaled_karyGamma.monotoneOn (by omega : 2 ≤ k + 1) (by omega : 2 ≤ m) hm

/-! ### Exponential Leaf-Count Counterexample $t_k(h) \ne h^{\lambda_h}$ -/
/-- For $k \ge 1$, the height-`h` truncation of the infinite `k`-ary tree has $\lambda_h = k^h$. -/
theorem trunc_infiniteKaryORTree_leafCount {k : ℕ} (hk : 1 ≤ k) (h : ℕ) :
    ((infiniteKaryORTree k).trunc h).leafCount = k ^ h := by
  rw [(isLFORITree_infiniteKaryORTree hk).trunc_leafCount_eq h,
    ← natCard_levelSet_perfectKaryORTree k (le_rfl : h ≤ h)]
  exact Nat.card_congr
    { toFun := fun x ↦
        have hx : x.1.length = h := by
          have := x.2; rwa [ORTree.mem_levelSet_iff, level_infiniteKaryORTree] at this
        ⟨⟨x.1, hx.le⟩, by rw [ORTree.mem_levelSet_iff, level_perfectKaryORTree]; exact hx⟩
      invFun := fun y ↦
        have hy : y.1.1.length = h := by
          have := y.2; rwa [ORTree.mem_levelSet_iff, level_perfectKaryORTree] at this
        ⟨y.1.1, by rw [ORTree.mem_levelSet_iff, level_infiniteKaryORTree]; exact hy⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
/-- For $k = 1$, the unary path tree of height `h` has $t_1(h) = h + 1$ OR-subtrees. -/
theorem karySubtreeCount_one (h : ℕ) : karySubtreeCount 1 h = h + 1 := by
  induction h with | zero => simp | succ h ih => rw [karySubtreeCount_succ, ih, pow_one]
/-- For $k \ge 2$ and every height `h : ℕ`, $t_k(h) \ne h^{\lambda_h} = h^{k^h}$. -/
theorem karySubtreeCount_ne_pow_pow {k : ℕ} (hk : 2 ≤ k) (h : ℕ) :
    karySubtreeCount k h ≠ h ^ (k ^ h) := by
  match h with
  | 0 => simp [pow_zero]
  | 1 =>
    have h1 : karySubtreeCount k 1 = 2 ^ k := by
      rw [show (1 : ℕ) = 0 + 1 from rfl, karySubtreeCount_succ, karySubtreeCount_zero]
    rw [h1, one_pow]; have := Nat.pow_le_pow_right (by decide : 0 < 2) hk; omega
  | 2 =>
    have h2 : karySubtreeCount k 2 = (2 ^ k + 1) ^ k := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, karySubtreeCount_succ,
        show (1 : ℕ) = 0 + 1 from rfl, karySubtreeCount_succ, karySubtreeCount_zero]
    rw [h2, sq, pow_mul]; exact ne_of_gt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by omega))
  | h + 3 =>
    have hlt_succ : (karySubtreeCount k (h + 3) : ℝ) < karySubtreeSucc k (h + 3) := by
      rw [karySubtreeSucc_def, Nat.cast_add, Nat.cast_one]; linarith
    have hpow_lt : (karyBase k) ^ (k ^ (h + 3)) < ((h + 3 : ℕ) : ℝ) ^ (k ^ (h + 3)) :=
      pow_lt_pow_left₀ ((karyBase_lt_three hk).trans_le (by exact_mod_cast Nat.le_add_left 3 h))
        (by rw [karyBase_def]; exact (Real.exp_pos _).le) (pow_ne_zero _ (by omega))
    have hstrict : (karySubtreeCount k (h + 3) : ℝ) < (((h + 3) ^ (k ^ (h + 3)) : ℕ) : ℝ) := by
      rw [Nat.cast_pow]; exact (hlt_succ.trans (karySubtreeSucc_lt_karyBase_pow hk _)).trans hpow_lt
    exact fun heq ↦ hstrict.ne (by exact_mod_cast heq)
/-- For every $k \ge 1$ and height `h : ℕ`, $t_k(h) \ne h^{\lambda_h} = h^{k^h}$. -/
theorem karySubtreeCount_ne_pow_pow_of_one_le {k : ℕ} (hk : 1 ≤ k) (h : ℕ) :
    karySubtreeCount k h ≠ h ^ (k ^ h) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [karySubtreeCount_one, one_pow, pow_one]; omega
  · exact karySubtreeCount_ne_pow_pow hk2 h
/-- For $k \ge 2$, the ratio $t_k(h) / h^{k^h}$ tends to `0` as $h \to \infty$. -/
theorem tendsto_karySubtreeCount_div_pow_pow {k : ℕ} (hk : 2 ≤ k) :
    Filter.Tendsto (fun h : ℕ ↦ (karySubtreeCount k h : ℝ) / ((h : ℝ) ^ (k ^ h)))
      Filter.atTop (nhds 0) := by
  have hc_pos : 0 < karyBase k := by rw [karyBase_def]; exact Real.exp_pos _
  have hr0 : 0 ≤ karyBase k / 3 := by positivity
  have hr1 : karyBase k / 3 < 1 := (div_lt_one (by norm_num)).mpr (karyBase_lt_three hk)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 3] with h _ using by positivity
  · filter_upwards [Filter.eventually_ge_atTop 3] with h hh
    have hlt_succ : (karySubtreeCount k h : ℝ) ≤ (karyBase k) ^ (k ^ h) :=
      (by rw [karySubtreeSucc_def, Nat.cast_add, Nat.cast_one]; linarith :
        (karySubtreeCount k h : ℝ) ≤ karySubtreeSucc k h).trans
        (karySubtreeSucc_lt_karyBase_pow hk h).le
    refine ((div_le_div_of_nonneg_right hlt_succ (by positivity)).trans
      ((div_le_div_of_nonneg_left (pow_nonneg hc_pos.le _) (by positivity)
        (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hh : (3 : ℝ) ≤ h) (k ^ h))).trans_eq
        (div_pow (karyBase k) 3 (k ^ h)).symm)).trans ?_
    exact pow_le_pow_of_le_one hr0 hr1.le (Nat.lt_pow_self (by omega : 1 < k)).le

end Papers.arxiv_2312_11379
