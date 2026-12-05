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

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Mock-Inverses, Well-Behaved and Threshold Sequences, and Power-Sum Inequalities

Discrete and real-analytic sequence tools from Section 3 of Agnarsson, Alhajjar, and Dawkins
(`arXiv:2312.11379v1`): real and natural mock-inverses (`seqMockInverse`, `mockInverse`),
well-behaved and threshold sequences (`IsWellBehavedWith`, `IsWellBehaved`,
`IsThresholdFunctionWith`, `IsThresholdFunction`), geometric-factorial sandwiching, the
counterexample and derivative-nonnegativity repair for
`\label{clm:abgamma}`, and unconditional log-ratio monotonicity for power sums used in
`\label{lmm:uniform}`.

## Main declarations

- `Papers.arxiv_2312_11379.seqMockInverse`, `Papers.arxiv_2312_11379.mockInverse`,
  `Papers.arxiv_2312_11379.mockInverse_apply_self`,
  `Papers.arxiv_2312_11379.apply_mockInverse_eq_iff`
- `Papers.arxiv_2312_11379.IsWellBehavedWith`, `Papers.arxiv_2312_11379.IsWellBehaved`,
  `Papers.arxiv_2312_11379.IsThresholdFunctionWith`,
  `Papers.arxiv_2312_11379.IsThresholdFunction`,
  `Papers.arxiv_2312_11379.IsThresholdFunctionWith.exists_pow_mul_factorial_bounds`,
  `Papers.arxiv_2312_11379.IsThresholdFunction.exists_pow_mul_factorial_bounds`
- `Papers.arxiv_2312_11379.not_strictMonoOn_sub_rpow_sub_rpow_two_three_one`,
  `Papers.arxiv_2312_11379.strictMonoOn_sub_rpow_sub_rpow_of_deriv_nonneg`,
  `Papers.arxiv_2312_11379.strictMonoOn_log_add_rpow_div_log_add`,
  `Papers.arxiv_2312_11379.add_add_one_rpow_le_add_add_one_rpow`

## Source correspondence

Corresponds to `arxiv_ver1.tex` (`arXiv:2312.11379v1`):
- `\label{cvn:mock-inverse}` (lines 1362–1376): `seqMockInverse`, `mockInverse`,
  `mockInverse_eq_of_mem_Ico`, `mockInverse_apply_self`, `apply_mockInverse_eq_iff`.
- `\label{cvn:well-behaved}`, `\label{clm:threshold}` (lines 1417–1486): `IsWellBehavedWith`,
  `IsWellBehaved`, `IsThresholdFunctionWith`, `IsThresholdFunction`,
  `isThresholdFunction_iff_isWellBehavedWith_pos_ne_top`,
  `IsThresholdFunctionWith.exists_pow_mul_factorial_bounds`,
  `IsThresholdFunction.exists_pow_mul_factorial_bounds`.
- `\label{clm:abgamma}` (lines 1747–1762): `not_strictMonoOn_sub_rpow_sub_rpow_two_three_one`,
  `exists_not_strictMonoOn_sub_rpow_sub_rpow`, `strictMonoOn_sub_rpow_sub_rpow_of_deriv_nonneg`,
  `strictMonoOn_log_add_rpow_div_log_add`, `monotoneOn_log_add_rpow_div_log_add`,
  `add_add_one_rpow_le_add_add_one_rpow`.

## Formalization Notes

`arxiv_ver1.tex`, `\label{clm:abgamma}` (lines 1747–1762): $(x - \gamma)^\beta - x^\alpha$ is not
strictly increasing on all of $[\gamma, \infty)$ (for $(\alpha, \beta, \gamma) = (2, 3, 1)$, its
values at $1$ and $2$ are $-1$ and $-3$); strict monotonicity holds on
$\{x \ge \gamma \mid \alpha x^{\alpha - 1} \le \beta (x - \gamma)^{\beta - 1}\}$, and the power
step in `\label{lmm:uniform}` holds unconditionally via monotonicity of
$y \mapsto \ln(\ell + y^\beta) / \ln(\ell + y)$ on $[1, \infty)$.
-/

@[expose] public section

namespace Papers.arxiv_2312_11379

open Filter Real Set
open scoped Topology

/-! ### Real and natural mock-inverses -/

/-- Mock-inverse of $f : \mathbb{N} \to \mathbb{R}$ on positive indices $i \ge 1$, returning $1$
when $y < f(1)$ and $\sup \{i \ge 1 \mid f(i) \le y\}$ otherwise. -/
noncomputable def seqMockInverse (f : ℕ → ℝ) (y : ℝ) : ℕ :=
  if y < f 1 then 1 else sSup {i : ℕ | 1 ≤ i ∧ f i ≤ y}

theorem seqMockInverse_def (f : ℕ → ℝ) (y : ℝ) :
    seqMockInverse f y = if y < f 1 then 1 else sSup {i : ℕ | 1 ≤ i ∧ f i ≤ y} := rfl

/-- Below $f(1)$, `seqMockInverse` takes the boundary value $1$. -/
theorem seqMockInverse_of_lt_one {f : ℕ → ℝ} {y : ℝ} (hy : y < f 1) :
    seqMockInverse f y = 1 := by simp [seqMockInverse_def, hy]

private lemma seqMockInverse_of_le {f : ℕ → ℝ} {y : ℝ} (hy : f 1 ≤ y) :
    seqMockInverse f y = sSup {i : ℕ | 1 ≤ i ∧ f i ≤ y} := by
  simp [seqMockInverse_def, not_lt.mpr hy]

/-- If $f(i) \to +\infty$, then $\{i \ge 1 \mid f(i) \le y\}$ is bounded above. -/
theorem bddAbove_real_of_tendsto_atTop {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) (y : ℝ) :
    BddAbove {i : ℕ | 1 ≤ i ∧ f i ≤ y} := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hf.eventually_gt_atTop y)
  refine ⟨N, fun i hi ↦ ?_⟩
  by_contra hlt
  exact (not_lt_of_ge hi.2) (hN i (le_of_not_ge hlt))

/-- Whenever $\{i \ge 1 \mid f(i) \le y\}$ is bounded above, `1 ≤ seqMockInverse f y`. -/
theorem one_le_seqMockInverse {f : ℕ → ℝ} {y : ℝ}
    (hbdd : BddAbove {i : ℕ | 1 ≤ i ∧ f i ≤ y}) : 1 ≤ seqMockInverse f y := by
  rw [seqMockInverse_def]
  split_ifs with hy
  · exact le_rfl
  · exact le_csSup hbdd ⟨le_rfl, le_of_not_gt hy⟩

/-- If $f(i) \to +\infty$, then `1 ≤ seqMockInverse f y` for every $y \in \mathbb{R}$. -/
theorem one_le_seqMockInverse_of_tendsto_atTop {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) (y : ℝ) :
    1 ≤ seqMockInverse f y :=
  one_le_seqMockInverse (bddAbove_real_of_tendsto_atTop hf y)

/-- For $f(i) \to +\infty$ and $f(1) \le y$, $f(\mathrm{seqMockInverse}(f, y)) \le y$. -/
theorem apply_seqMockInverse_le {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) {y : ℝ} (hy : f 1 ≤ y) :
    f (seqMockInverse f y) ≤ y := by
  rw [seqMockInverse_of_le hy]
  have hne : {i : ℕ | 1 ≤ i ∧ f i ≤ y}.Nonempty := ⟨1, le_rfl, hy⟩
  exact (Nat.sSup_mem hne (bddAbove_real_of_tendsto_atTop hf y)).2

/-- For $f(i) \to +\infty$ and $f(1) \le y$, $y < f(\mathrm{seqMockInverse}(f, y) + 1)$. -/
theorem lt_apply_seqMockInverse_add_one {f : ℕ → ℝ} (hf : Tendsto f atTop atTop)
    {y : ℝ} (hy : f 1 ≤ y) : y < f (seqMockInverse f y + 1) := by
  by_contra hle; push Not at hle
  have hsup : seqMockInverse f y + 1 ≤ sSup {i : ℕ | 1 ≤ i ∧ f i ≤ y} :=
    le_csSup (bddAbove_real_of_tendsto_atTop hf y) ⟨by omega, hle⟩
  rw [← seqMockInverse_of_le hy] at hsup; omega

/-- If $f(i) \to +\infty$, then `seqMockInverse f` is monotone on $\mathbb{R}$. -/
theorem monotone_seqMockInverse {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) :
    Monotone (seqMockInverse f) := by
  intro y₁ y₂ hy
  by_cases hy₁ : y₁ < f 1
  · rw [seqMockInverse_of_lt_one hy₁]; exact one_le_seqMockInverse_of_tendsto_atTop hf y₂
  · push Not at hy₁
    rw [seqMockInverse_of_le hy₁, seqMockInverse_of_le (hy₁.trans hy)]
    exact csSup_le_csSup (bddAbove_real_of_tendsto_atTop hf y₂) ⟨1, le_rfl, hy₁⟩
      fun i hi ↦ ⟨hi.1, hi.2.trans hy⟩

/-- If $f(i) \to +\infty$, then `seqMockInverse f y` tends to $+\infty$ as $y \to +\infty$. -/
theorem tendsto_seqMockInverse_atTop {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) :
    Tendsto (seqMockInverse f) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro M
  let N : ℕ := max 1 M
  refine ⟨max (f 1) (f N), fun y hy ↦ ?_⟩
  rw [seqMockInverse_of_le ((le_max_left _ _).trans hy)]
  exact (le_max_right 1 M).trans
    (le_csSup (bddAbove_real_of_tendsto_atTop hf y) ⟨le_max_left 1 M, (le_max_right _ _).trans hy⟩)

/-- Interval characterization of `seqMockInverse` on a sequence strictly increasing on
$\{1, 2, \dots\}$: if $i \ge 1$ and $f(i) \le y < f(i + 1)$, then `seqMockInverse f y = i`. -/
theorem seqMockInverse_eq_of_mem_Ico {f : ℕ → ℝ} (hf : StrictMonoOn f (Ici 1)) {i : ℕ} {y : ℝ}
    (hi : 1 ≤ i) (hfi : f i ≤ y) (hy : y < f (i + 1)) : seqMockInverse f y = i := by
  rw [seqMockInverse_of_le ((hf.monotoneOn self_mem_Ici hi hi).trans hfi)]
  have hub : ∀ j ∈ {j : ℕ | 1 ≤ j ∧ f j ≤ y}, j ≤ i := fun j hj ↦ by
    by_contra hlt
    exact (not_lt_of_ge ((hf.monotoneOn (mem_Ici.mpr (by omega)) hj.1 (by omega)).trans hj.2)) hy
  exact le_antisymm (csSup_le ⟨i, hi, hfi⟩ hub) (le_csSup ⟨i, hub⟩ ⟨hi, hfi⟩)

/-- Mock-inverse $f^* : \mathbb{N} \to \mathbb{N}$ of $f : \mathbb{N} \to \mathbb{N}$, equal to $1$
when $h < f(1)$ and $\sup \{i \ge 1 \mid f(i) \le h\}$ otherwise. -/
noncomputable def mockInverse (f : ℕ → ℕ) (h : ℕ) : ℕ :=
  if h < f 1 then 1 else sSup {i : ℕ | 1 ≤ i ∧ f i ≤ h}

theorem mockInverse_def (f : ℕ → ℕ) (h : ℕ) :
    mockInverse f h = if h < f 1 then 1 else sSup {i : ℕ | 1 ≤ i ∧ f i ≤ h} := rfl

/-- Exact bridge between `mockInverse` and `seqMockInverse` via natural casts. -/
theorem mockInverse_eq_seqMockInverse (f : ℕ → ℕ) (h : ℕ) :
    mockInverse f h = seqMockInverse (fun i ↦ (f i : ℝ)) (h : ℝ) := by
  simp only [mockInverse_def, seqMockInverse_def, Nat.cast_lt, Nat.cast_le]

/-- Below $f(1)$, `mockInverse` equals $1$. -/
theorem mockInverse_of_lt_one {f : ℕ → ℕ} {h : ℕ} (hh : h < f 1) : mockInverse f h = 1 := by
  simp [mockInverse_def, hh]

/-- Any natural-valued sequence strictly increasing on $[a, \infty)$ tends to $+\infty$. -/
theorem tendsto_atTop_of_strictMonoOn_Ici {f : ℕ → ℕ} {a : ℕ} (hf : StrictMonoOn f (Ici a)) :
    Tendsto f atTop atTop := by
  have hbound : ∀ k : ℕ, f a + k ≤ f (a + k) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have := hf (Nat.le_add_right a k) (Nat.le_add_right a (k + 1)) (by omega)
      omega
  rw [tendsto_atTop_atTop]
  refine fun M ↦ ⟨a + M, fun n hn ↦ ?_⟩
  have h := hbound (n - a)
  rw [Nat.add_sub_of_le (le_trans (Nat.le_add_right a M) hn)] at h; omega

/-- If $f(i) \to \infty$, then $\{i \ge 1 \mid f(i) \le h\}$ is bounded above. -/
theorem bddAbove_nat_of_tendsto_atTop {f : ℕ → ℕ} (hf : Tendsto f atTop atTop) (h : ℕ) :
    BddAbove {i : ℕ | 1 ≤ i ∧ f i ≤ h} := by
  simpa only [Function.comp_def, Nat.cast_le] using
    bddAbove_real_of_tendsto_atTop (tendsto_natCast_atTop_atTop.comp hf) (h : ℝ)

/-- If $f$ is strictly increasing on $\{1, 2, \dots\}$, then $\{i \ge 1 \mid f(i) \le h\}$ is
bounded above. -/
theorem bddAbove_of_strictMonoOn_Ici {f : ℕ → ℕ} (hf : StrictMonoOn f (Ici 1)) (h : ℕ) :
    BddAbove {i : ℕ | 1 ≤ i ∧ f i ≤ h} :=
  bddAbove_nat_of_tendsto_atTop (tendsto_atTop_of_strictMonoOn_Ici hf) h

/-- Whenever $\{i \ge 1 \mid f(i) \le h\}$ is bounded above, `1 ≤ mockInverse f h`. -/
theorem one_le_mockInverse {f : ℕ → ℕ} {h : ℕ}
    (hbdd : BddAbove {i : ℕ | 1 ≤ i ∧ f i ≤ h}) : 1 ≤ mockInverse f h := by
  rw [mockInverse_eq_seqMockInverse]
  exact one_le_seqMockInverse (by simpa only [Nat.cast_le] using hbdd)

/-- Interval characterization of `mockInverse` on a sequence strictly increasing on
$\{1, 2, \dots\}$: if $i \ge 1$ and $f(i) \le h < f(i + 1)$, then `mockInverse f h = i`. -/
theorem mockInverse_eq_of_mem_Ico {f : ℕ → ℕ} (hf : StrictMonoOn f (Ici 1)) {i h : ℕ}
    (hi : 1 ≤ i) (hfi : f i ≤ h) (hh : h < f (i + 1)) : mockInverse f h = i := by
  rw [mockInverse_eq_seqMockInverse]
  exact seqMockInverse_eq_of_mem_Ico (fun _ ha _ hb hab ↦ Nat.cast_lt.mpr (hf ha hb hab))
    hi (Nat.cast_le.mpr hfi) (Nat.cast_lt.mpr hh)

/-- At $h = 0$, the mock-inverse of any sequence strictly increasing on $\{1, 2, \dots\}$ is $1$. -/
theorem mockInverse_zero {f : ℕ → ℕ} (hf : StrictMonoOn f (Ici 1)) : mockInverse f 0 = 1 := by
  rcases Nat.eq_zero_or_pos (f 1) with hf1 | hf1
  · have hlt : f 1 < f 2 := hf self_mem_Ici (mem_Ici.mpr (by omega)) (by omega)
    exact mockInverse_eq_of_mem_Ico hf le_rfl hf1.le (hf1 ▸ hlt)
  · exact mockInverse_of_lt_one hf1

/-- For $f(i) \to \infty$ and $f(1) \le h$, $f(\mathrm{mockInverse}(f, h)) \le h$. -/
theorem apply_mockInverse_le {f : ℕ → ℕ} (hf : Tendsto f atTop atTop) {h : ℕ} (hh : f 1 ≤ h) :
    f (mockInverse f h) ≤ h := by
  rw [mockInverse_eq_seqMockInverse]
  exact Nat.cast_le.mp (apply_seqMockInverse_le
    (tendsto_natCast_atTop_atTop.comp hf) (Nat.cast_le.mpr hh))

/-- For $f(i) \to \infty$ and $f(1) \le h$, $h < f(\mathrm{mockInverse}(f, h) + 1)$. -/
theorem lt_apply_mockInverse_add_one {f : ℕ → ℕ} (hf : Tendsto f atTop atTop)
    {h : ℕ} (hh : f 1 ≤ h) : h < f (mockInverse f h + 1) := by
  rw [mockInverse_eq_seqMockInverse]
  exact Nat.cast_lt.mp (lt_apply_seqMockInverse_add_one
    (tendsto_natCast_atTop_atTop.comp hf) (Nat.cast_le.mpr hh))

/-- If $f(i) \to \infty$, then `mockInverse f` is monotone. -/
theorem monotone_mockInverse_of_tendsto_atTop {f : ℕ → ℕ} (hf : Tendsto f atTop atTop) :
    Monotone (mockInverse f) := fun _ _ hh ↦ by
  rw [mockInverse_eq_seqMockInverse, mockInverse_eq_seqMockInverse]
  exact monotone_seqMockInverse (tendsto_natCast_atTop_atTop.comp hf) (Nat.cast_le.mpr hh)

/-- If $f$ is strictly increasing on $\{1, 2, \dots\}$, then `mockInverse f` is monotone. -/
theorem monotone_mockInverse {f : ℕ → ℕ} (hf : StrictMonoOn f (Ici 1)) :
    Monotone (mockInverse f) :=
  monotone_mockInverse_of_tendsto_atTop (tendsto_atTop_of_strictMonoOn_Ici hf)

/-- If $f(i) \to \infty$, then `mockInverse f h` tends to $\infty$ as $h \to \infty$. -/
theorem tendsto_mockInverse_atTop {f : ℕ → ℕ} (hf : Tendsto f atTop atTop) :
    Tendsto (mockInverse f) atTop atTop :=
  ((tendsto_seqMockInverse_atTop (tendsto_natCast_atTop_atTop.comp hf)).comp
    tendsto_natCast_atTop_atTop).congr fun h ↦ (mockInverse_eq_seqMockInverse f h).symm

/-- Left-inverse property: if $f$ is strictly increasing on $\{1, 2, \dots\}$, then
$f^*(f(i)) = i$ for every $i \ge 1$. -/
theorem mockInverse_apply_self {f : ℕ → ℕ} (hf : StrictMonoOn f (Ici 1)) {i : ℕ} (hi : 1 ≤ i) :
    mockInverse f (f i) = i :=
  mockInverse_eq_of_mem_Ico hf hi le_rfl (hf hi (mem_Ici.mpr (by omega)) (by omega))

/-- Range characterization: for $f$ strictly increasing on $\{1, 2, \dots\}$, $f(f^*(h)) = h$ if
and only if $h = f(i)$ for some $i \ge 1$. -/
theorem apply_mockInverse_eq_iff {f : ℕ → ℕ} (hf : StrictMonoOn f (Ici 1)) (h : ℕ) :
    f (mockInverse f h) = h ↔ ∃ i ≥ 1, h = f i := by
  refine ⟨fun heq ↦ ⟨mockInverse f h, one_le_mockInverse (bddAbove_of_strictMonoOn_Ici hf h),
    heq.symm⟩, ?_⟩
  rintro ⟨i, hi, rfl⟩; exact congrArg f (mockInverse_apply_self hf hi)

/-! ### Well-behaved functions, threshold functions, and geometric-factorial bounds -/

/-- A sequence $f : \mathbb{N} \to \mathbb{N}$ positive on $\{1, 2, \dots\}$ is well-behaved with
ratio $\alpha \in [0, \infty]$ if $i f(i) / f(i + 1) \to \alpha$ as $i \to \infty$. -/
def IsWellBehavedWith (f : ℕ → ℕ) (α : ENNReal) : Prop :=
  (∀ i ≥ 1, 1 ≤ f i) ∧
    Tendsto (fun i : ℕ ↦ ((i * f i : ℕ) : ENNReal) / (f (i + 1) : ENNReal)) atTop (nhds α)

theorem isWellBehavedWith_def (f : ℕ → ℕ) (α : ENNReal) :
    IsWellBehavedWith f α = ((∀ i ≥ 1, 1 ≤ f i) ∧
      Tendsto (fun i : ℕ ↦ ((i * f i : ℕ) : ENNReal) / (f (i + 1) : ENNReal)) atTop (nhds α)) := rfl

@[simp, grind =] theorem isWellBehavedWith_iff {f : ℕ → ℕ} {α : ENNReal} :
    IsWellBehavedWith f α ↔ (∀ i ≥ 1, 1 ≤ f i) ∧
      Tendsto (fun i : ℕ ↦ ((i * f i : ℕ) : ENNReal) / (f (i + 1) : ENNReal)) atTop (nhds α) :=
  Iff.rfl

/-- A sequence $f : \mathbb{N} \to \mathbb{N}$ is well-behaved if $f(i) \ge 1$ for $i \ge 1$ and
$i f(i) / f(i + 1)$ converges in $[0, \infty]$. -/
def IsWellBehaved (f : ℕ → ℕ) : Prop := ∃ α : ENNReal, IsWellBehavedWith f α

theorem isWellBehaved_def (f : ℕ → ℕ) : IsWellBehaved f = ∃ α : ENNReal, IsWellBehavedWith f α :=
  rfl

@[simp, grind =] theorem isWellBehaved_iff {f : ℕ → ℕ} :
    IsWellBehaved f ↔ ∃ α : ENNReal, IsWellBehavedWith f α := Iff.rfl

/-- A sequence $f : \mathbb{N} \to \mathbb{N}$ positive on $\{1, 2, \dots\}$ is a threshold
function with parameter $\alpha > 0$ if $i f(i) / f(i + 1) \to \alpha$ in $\mathbb{R}$. -/
def IsThresholdFunctionWith (f : ℕ → ℕ) (α : ℝ) : Prop :=
  (∀ i ≥ 1, 1 ≤ f i) ∧ 0 < α ∧
    Tendsto (fun i : ℕ ↦ (i : ℝ) * (f i : ℝ) / (f (i + 1) : ℝ)) atTop (nhds α)

theorem isThresholdFunctionWith_def (f : ℕ → ℕ) (α : ℝ) :
    IsThresholdFunctionWith f α = ((∀ i ≥ 1, 1 ≤ f i) ∧ 0 < α ∧
      Tendsto (fun i : ℕ ↦ (i : ℝ) * (f i : ℝ) / (f (i + 1) : ℝ)) atTop (nhds α)) := rfl

@[simp, grind =] theorem isThresholdFunctionWith_iff {f : ℕ → ℕ} {α : ℝ} :
    IsThresholdFunctionWith f α ↔ (∀ i ≥ 1, 1 ≤ f i) ∧ 0 < α ∧
      Tendsto (fun i : ℕ ↦ (i : ℝ) * (f i : ℝ) / (f (i + 1) : ℝ)) atTop (nhds α) := Iff.rfl

/-- A sequence $f : \mathbb{N} \to \mathbb{N}$ is a threshold function if $f(i) \ge 1$ for
$i \ge 1$ and $i f(i) / f(i + 1)$ converges to some $\alpha > 0$. -/
def IsThresholdFunction (f : ℕ → ℕ) : Prop := ∃ α : ℝ, IsThresholdFunctionWith f α

theorem isThresholdFunction_def (f : ℕ → ℕ) :
    IsThresholdFunction f = ∃ α : ℝ, IsThresholdFunctionWith f α := rfl

@[simp, grind =] theorem isThresholdFunction_iff {f : ℕ → ℕ} :
    IsThresholdFunction f ↔ ∃ α : ℝ, IsThresholdFunctionWith f α := Iff.rfl

/-- For $\alpha > 0$, `IsThresholdFunctionWith f α` is equivalent to
`IsWellBehavedWith f (ENNReal.ofReal α)`. -/
theorem isThresholdFunctionWith_iff_isWellBehavedWith {f : ℕ → ℕ} {α : ℝ} (hα : 0 < α) :
    IsThresholdFunctionWith f α ↔ IsWellBehavedWith f (ENNReal.ofReal α) := by
  rw [isThresholdFunctionWith_iff, isWellBehavedWith_iff]
  constructor
  · rintro ⟨hfpos, _, htend⟩
    refine ⟨hfpos, (ENNReal.tendsto_ofReal htend).congr' ?_⟩
    filter_upwards [eventually_ge_atTop 1] with i hi
    have hfi1 : 0 < (f (i + 1) : ℝ) := Nat.cast_pos.mpr (hfpos (i + 1) (by omega))
    rw [ENNReal.ofReal_div_of_pos hfi1, ← Nat.cast_mul, ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast]
  · rintro ⟨hfpos, htend⟩
    refine ⟨hfpos, hα, ?_⟩
    have hto := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp htend
    rw [ENNReal.toReal_ofReal hα.le] at hto
    refine hto.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with i _
    simp only [Function.comp_def, ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      Nat.cast_mul]

/-- Threshold functions are precisely well-behaved functions with $0 < \alpha < \infty$. -/
theorem isThresholdFunction_iff_isWellBehavedWith_pos_ne_top (f : ℕ → ℕ) :
    IsThresholdFunction f ↔ ∃ α : ENNReal, 0 < α ∧ α ≠ ⊤ ∧ IsWellBehavedWith f α := by
  constructor
  · rintro ⟨α, hf⟩
    exact ⟨ENNReal.ofReal α, ENNReal.ofReal_pos.mpr hf.2.1, ENNReal.ofReal_ne_top,
      (isThresholdFunctionWith_iff_isWellBehavedWith hf.2.1).mp hf⟩
  · rintro ⟨α, hα0, hαtop, hf⟩
    have hpos : 0 < α.toReal := ENNReal.toReal_pos hα0.ne' hαtop
    refine ⟨α.toReal, (isThresholdFunctionWith_iff_isWellBehavedWith hpos).mpr ?_⟩
    rwa [ENNReal.ofReal_toReal hαtop]

/-- Every threshold function is well-behaved. -/
theorem IsThresholdFunction.isWellBehaved {f : ℕ → ℕ} (hf : IsThresholdFunction f) :
    IsWellBehaved f :=
  let ⟨α, _, _, hwb⟩ := (isThresholdFunction_iff_isWellBehavedWith_pos_ne_top f).mp hf; ⟨α, hwb⟩

private lemma strictMonoOn_Ici_of_lt_succ {f : ℕ → ℕ} {I : ℕ} (h : ∀ i ≥ I, f i < f (i + 1)) :
    StrictMonoOn f (Ici I) := by
  intro a ha b hb hab; clear hb
  have ha' : I ≤ a := mem_Ici.mp ha
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hab; clear hab ha
  induction k with
  | zero => exact h a ha'
  | succ k ih => exact ih.trans (h (a + k + 1) (by omega))

/-- Every sequence satisfying `IsThresholdFunctionWith f α` is strictly increasing on $[I, \infty)$
for some $I \ge 1$. -/
theorem IsThresholdFunctionWith.exists_strictMonoOn_Ici {f : ℕ → ℕ} {α : ℝ}
    (hf : IsThresholdFunctionWith f α) : ∃ I ≥ 1, StrictMonoOn f (Ici I) := by
  rcases hf with ⟨hfpos, _, htend⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((htend.eventually (gt_mem_nhds (by linarith : α < α + 1))).and
      (tendsto_natCast_atTop_atTop.eventually_gt_atTop (α + 1)))
  refine ⟨max 1 N, le_max_left 1 N, strictMonoOn_Ici_of_lt_succ fun i hi ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hN i ((le_max_right 1 N).trans hi)
  have hi_pos : 0 < (i : ℝ) := Nat.cast_pos.mpr ((le_max_left 1 N).trans hi)
  have hfi1_pos : 0 < (f (i + 1) : ℝ) := Nat.cast_pos.mpr (hfpos (i + 1) (by omega))
  exact Nat.cast_lt.mp (lt_of_mul_lt_mul_left ((div_lt_iff₀ hfi1_pos).mp (h1.trans h2)) hi_pos.le)

/-- Every threshold function is strictly increasing on $[I, \infty)$ for some $I \ge 1$. -/
theorem IsThresholdFunction.exists_strictMonoOn_Ici {f : ℕ → ℕ} (hf : IsThresholdFunction f) :
    ∃ I ≥ 1, StrictMonoOn f (Ici I) := let ⟨_, h⟩ := hf; h.exists_strictMonoOn_Ici

/-- Every threshold function tends to $\infty$. -/
theorem IsThresholdFunction.tendsto_atTop {f : ℕ → ℕ} (hf : IsThresholdFunction f) :
    Tendsto f atTop atTop :=
  let ⟨_, _, hmono⟩ := hf.exists_strictMonoOn_Ici; tendsto_atTop_of_strictMonoOn_Ici hmono

/-- `Nat.factorial` is strictly increasing on $\{1, 2, \dots\}$. -/
theorem strictMonoOn_factorial_Ici_one : StrictMonoOn Nat.factorial (Ici 1) :=
  strictMonoOn_Ici_of_lt_succ fun i hi ↦ by
    rw [Nat.factorial_succ]; have := Nat.factorial_pos i; nlinarith

/-- Concrete intended-domain witness: $n!$ is a threshold function with parameter $\alpha = 1$. -/
theorem isThresholdFunctionWith_factorial : IsThresholdFunctionWith Nat.factorial 1 := by
  refine ⟨fun i _ ↦ Nat.factorial_pos i, zero_lt_one, ?_⟩
  have hinv : Tendsto (fun i : ℕ ↦ ((i : ℝ) + 1)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim : Tendsto (fun i : ℕ ↦ 1 - ((i : ℝ) + 1)⁻¹) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hinv
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with i _
  have hfac : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hi1 : (i : ℝ) + 1 ≠ 0 := by positivity
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; field_simp [hfac, hi1]; ring

/-- `Nat.factorial` is a threshold function. -/
theorem isThresholdFunction_factorial : IsThresholdFunction Nat.factorial :=
  ⟨1, isThresholdFunctionWith_factorial⟩

/-- Concrete witness: $n \mapsto 2^n (n - 1)!$ is strictly increasing on $\{1, 2, \dots\}$. -/
theorem strictMonoOn_two_pow_mul_pred_factorial :
    StrictMonoOn (fun n : ℕ ↦ 2 ^ n * (n - 1).factorial) (Ici 1) :=
  strictMonoOn_Ici_of_lt_succ fun i hi ↦ by
    have hpos : 0 < 2 ^ i * (i - 1).factorial :=
      Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.factorial_pos _)
    have hfac : i.factorial = i * (i - 1).factorial :=
      (Nat.mul_factorial_pred (Nat.ne_of_gt hi)).symm
    have hsucc : 2 ^ (i + 1) * (i + 1 - 1).factorial = 2 * i * (2 ^ i * (i - 1).factorial) := by
      simp only [Nat.add_sub_cancel, pow_succ, hfac]; ring
    rw [hsucc]; nlinarith

/-- Concrete witness: $n \mapsto 2^n (n - 1)!$ is a threshold function with $\alpha = 1 / 2$. -/
theorem isThresholdFunctionWith_two_pow_mul_pred_factorial :
    IsThresholdFunctionWith (fun n : ℕ ↦ 2 ^ n * (n - 1).factorial) (1 / 2) := by
  refine ⟨fun _ _ ↦ Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.factorial_pos _), by norm_num, ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with i hi
  have hfac : i.factorial = i * (i - 1).factorial :=
    (Nat.mul_factorial_pred (Nat.ne_of_gt hi)).symm
  have hsucc : 2 ^ (i + 1) * (i + 1 - 1).factorial = 2 * i * (2 ^ i * (i - 1).factorial) := by
    simp only [Nat.add_sub_cancel, pow_succ, hfac]; ring
  have hi0 : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hf0 : ((2 ^ i * (i - 1).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.factorial_pos _)).ne'
  rw [hsucc]; push_cast; field_simp [hi0, hf0]

/-- $n \mapsto 2^n (n - 1)!$ is a threshold function. -/
theorem isThresholdFunction_two_pow_mul_pred_factorial :
    IsThresholdFunction (fun n : ℕ ↦ 2 ^ n * (n - 1).factorial) :=
  ⟨1 / 2, isThresholdFunctionWith_two_pow_mul_pred_factorial⟩

/-- Geometric-factorial sandwiching of a threshold function with parameter $\alpha > 0$: for
every $\varepsilon > 0$, there exist $0 < c_1 < c_2$ with $c_2 - c_1 < \varepsilon$ such that
$c_1^n (n - 1)! < f(n) < c_2^n (n - 1)!$ for all sufficiently large $n$. -/
theorem IsThresholdFunctionWith.exists_pow_mul_factorial_bounds {f : ℕ → ℕ} {α ε : ℝ}
    (hf : IsThresholdFunctionWith f α) (hε : 0 < ε) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ < c₂ ∧ c₂ - c₁ < ε ∧ ∀ᶠ n : ℕ in atTop,
      c₁ ^ n * ((n - 1).factorial : ℝ) < (f n : ℝ) ∧
        (f n : ℝ) < c₂ ^ n * ((n - 1).factorial : ℝ) := by
  rcases hf with ⟨hfpos, hα, htend⟩
  let β : ℝ := α⁻¹; have hβ : 0 < β := inv_pos.mpr hα
  let δ : ℝ := min (β / 2) (ε / 3); have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  let c₁ : ℝ := β - δ; let c₂ : ℝ := β + δ
  let d₁ : ℝ := β - δ / 2; let d₂ : ℝ := β + δ / 2
  have hc₁ : 0 < c₁ := by have := min_le_left (β / 2) (ε / 3); dsimp only [c₁]; linarith
  have hd₁ : c₁ < d₁ := by dsimp only [c₁, d₁]; linarith
  have hd₁_pos : 0 < d₁ := hc₁.trans hd₁
  have hd₂_lt : d₂ < c₂ := by dsimp only [d₂, c₂]; linarith
  have hd₂_pos : 0 < d₂ := by dsimp only [d₂]; linarith
  have hc₂_pos : 0 < c₂ := hd₂_pos.trans hd₂_lt
  let a : ℕ → ℝ := fun n ↦ (f n : ℝ) / ((n - 1).factorial : ℝ)
  have ha_pos : ∀ n ≥ 1, 0 < a n := fun n hn ↦
    div_pos (Nat.cast_pos.mpr (hfpos n hn)) (Nat.cast_pos.mpr (Nat.factorial_pos _))
  have hrat : Tendsto (fun n : ℕ ↦ a (n + 1) / a n) atTop (nhds β) := by
    refine (htend.inv₀ hα.ne').congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hfac_eq := (Nat.mul_factorial_pred (Nat.ne_of_gt hn)).symm
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfn0 : (f n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hfpos n hn))
    have hfn1 : (f (n + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hfpos (n + 1) (by omega)))
    have hfac0 : ((n - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    dsimp only [a]; rw [Nat.add_sub_cancel, hfac_eq, Nat.cast_mul]
    field_simp [hn0, hfn0, hfn1, hfac0]
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((hrat.eventually (lt_mem_nhds (show d₁ < β by dsimp only [d₁]; linarith))).and
      (hrat.eventually (gt_mem_nhds (show β < d₂ by dsimp only [d₂]; linarith))))
  let N : ℕ := max 1 N₀
  have hstep : ∀ k : ℕ, a N * d₁ ^ k ≤ a (N + k) ∧ a (N + k) ≤ a N * d₂ ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨hlow, hhigh⟩ := hN₀ (N + k) (by omega)
      have haNk : 0 < a (N + k) := ha_pos (N + k) (by omega)
      refine ⟨?_, ?_⟩
      · calc a N * d₁ ^ (k + 1) = d₁ * (a N * d₁ ^ k) := by ring
          _ ≤ d₁ * a (N + k) := mul_le_mul_of_nonneg_left ih.1 hd₁_pos.le
          _ ≤ a (N + (k + 1)) := by simpa [Nat.add_assoc] using ((lt_div_iff₀ haNk).mp hlow).le
      · calc a (N + (k + 1)) ≤ d₂ * a (N + k) := by
              simpa [Nat.add_assoc] using ((div_lt_iff₀ haNk).mp hhigh).le
          _ ≤ d₂ * (a N * d₂ ^ k) := mul_le_mul_of_nonneg_left ih.2 hd₂_pos.le
          _ = a N * d₂ ^ (k + 1) := by ring
  have hgrow : Tendsto (fun n : ℕ ↦ (a N / d₁ ^ N) * (d₁ / c₁) ^ n) atTop atTop :=
    Tendsto.const_mul_atTop (div_pos (ha_pos N (le_max_left 1 N₀)) (pow_pos hd₁_pos N))
      (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hc₁).mpr hd₁))
  have hdecay : Tendsto (fun n : ℕ ↦ (a N / d₂ ^ N) * (d₂ / c₂) ^ n) atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg hd₂_pos.le hc₂_pos.le) ((div_lt_one hc₂_pos).mpr hd₂_lt))
  refine ⟨c₁, c₂, hc₁, by dsimp only [c₁, c₂]; linarith,
    by have := min_le_right (β / 2) (ε / 3); dsimp only [c₁, c₂]; linarith, ?_⟩
  filter_upwards [eventually_ge_atTop N, hgrow.eventually_gt_atTop 1,
    hdecay.eventually (gt_mem_nhds zero_lt_one)] with n hn hgt hlt
  obtain ⟨hlo_k, hhi_k⟩ := hstep (n - N); rw [Nat.add_sub_of_le hn] at hlo_k hhi_k
  have hfac_pos : 0 < ((n - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hid : ∀ {d c : ℝ}, 0 < d → 0 < c →
      (a N / d ^ N) * (d / c) ^ n * c ^ n = a N * d ^ (n - N) := fun {d c} hd hc ↦ by
    have hdN : d ^ n = d ^ N * d ^ (n - N) := by rw [← pow_add, Nat.add_sub_of_le hn]
    rw [div_pow, hdN]; field_simp [(pow_pos hd N).ne', (pow_ne_zero n hc.ne')]
  have ha_gt : c₁ ^ n < a n := (one_mul (c₁ ^ n)).symm.trans_lt
    ((mul_lt_mul_of_pos_right hgt (pow_pos hc₁ n)).trans_le ((hid hd₁_pos hc₁).trans_le hlo_k))
  have ha_lt : a n < c₂ ^ n := (hhi_k.trans_eq (hid hd₂_pos hc₂_pos).symm).trans_lt
    ((mul_lt_mul_of_pos_right hlt (pow_pos hc₂_pos n)).trans_eq (one_mul _))
  exact ⟨(lt_div_iff₀ hfac_pos).mp ha_gt, (div_lt_iff₀ hfac_pos).mp ha_lt⟩

/-- Unindexed geometric-factorial sandwiching for any threshold function $f$. -/
theorem IsThresholdFunction.exists_pow_mul_factorial_bounds {f : ℕ → ℕ} {ε : ℝ}
    (hf : IsThresholdFunction f) (hε : 0 < ε) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ < c₂ ∧ c₂ - c₁ < ε ∧ ∀ᶠ n : ℕ in atTop,
      c₁ ^ n * ((n - 1).factorial : ℝ) < (f n : ℝ) ∧
        (f n : ℝ) < c₂ ^ n * ((n - 1).factorial : ℝ) :=
  let ⟨_, h⟩ := hf; h.exists_pow_mul_factorial_bounds hε

/-! ### Power-difference counterexample, repaired locus, and log-ratio monotonicity -/

/-- Concrete counterexample for $(\alpha, \beta, \gamma) = (2, 3, 1)$: $x \mapsto (x - 1)^3 - x^2$
is not strictly increasing on $[1, \infty)$ since its values at $1$ and $2$ are $-1$ and $-3$. -/
theorem not_strictMonoOn_sub_rpow_sub_rpow_two_three_one :
    (1 : ℝ) < 2 ∧ (2 : ℝ) < 3 ∧ (1 : ℝ) ≤ 1 ∧
      ¬ StrictMonoOn (fun x : ℝ ↦ (x - 1) ^ (3 : ℝ) - x ^ (2 : ℝ)) (Ici 1) := by
  refine ⟨by norm_num, by norm_num, le_rfl, fun hmono ↦ ?_⟩
  have hlt := hmono self_mem_Ici (mem_Ici.mpr (by norm_num : (1 : ℝ) ≤ 2))
    (by norm_num : (1 : ℝ) < 2)
  have hv1 : ((1 : ℝ) - 1) ^ (3 : ℝ) - (1 : ℝ) ^ (2 : ℝ) = -1 := by
    rw [sub_self, zero_rpow (by norm_num), one_rpow]; norm_num
  have hv2 : ((2 : ℝ) - 1) ^ (3 : ℝ) - (2 : ℝ) ^ (2 : ℝ) = -3 := by
    rw [show (2 : ℝ) - 1 = 1 by norm_num, one_rpow,
      show (2 : ℝ) ^ (2 : ℝ) = (2 : ℝ) ^ (2 : ℕ) from rpow_natCast 2 2]
    norm_num
  linarith

/-- Existential counterexample showing that $(x - \gamma)^\beta - x^\alpha$ need not be strictly
increasing on $[\gamma, \infty)$ for $1 < \alpha < \beta$ and $\gamma \ge 1$. -/
theorem exists_not_strictMonoOn_sub_rpow_sub_rpow :
    ∃ α β γ : ℝ, 1 < α ∧ α < β ∧ 1 ≤ γ ∧
      ¬ StrictMonoOn (fun x : ℝ ↦ (x - γ) ^ β - x ^ α) (Ici γ) :=
  let ⟨h1, h2, h3, hnot⟩ := not_strictMonoOn_sub_rpow_sub_rpow_two_three_one
  ⟨2, 3, 1, h1, h2, h3, hnot⟩

/-- Sharp repaired monotonicity theorem: for $1 < \alpha < \beta$ and $\gamma \ge 1$,
$(x - \gamma)^\beta - x^\alpha$ is strictly increasing on
$\{x \ge \gamma \mid \alpha x^{\alpha - 1} \le \beta (x - \gamma)^{\beta - 1}\}$. -/
theorem strictMonoOn_sub_rpow_sub_rpow_of_deriv_nonneg {α β γ : ℝ}
    (hα : 1 < α) (hαβ : α < β) (hγ : 1 ≤ γ) :
    StrictMonoOn (fun x : ℝ ↦ (x - γ) ^ β - x ^ α)
      {x : ℝ | γ ≤ x ∧ α * x ^ (α - 1) ≤ β * (x - γ) ^ (β - 1)} := by
  intro x₁ hx₁ x₂ _ hx₁₂
  have hγ_pos : 0 < γ := zero_lt_one.trans_le hγ
  have hx₁_gt : γ < x₁ := lt_of_le_of_ne hx₁.1 fun heq ↦ by
    subst heq
    have hrhs : β * (γ - γ) ^ (β - 1) = 0 := by rw [sub_self, zero_rpow (by linarith), mul_zero]
    linarith [hx₁.2, mul_pos (by linarith : 0 < α) (rpow_pos_of_pos hγ_pos (α - 1))]
  let R : ℝ → ℝ := fun u ↦ (β / α) * (u - γ) ^ (β - α) * (1 - γ / u) ^ (α - 1)
  have hR_id : ∀ {u : ℝ}, γ < u → β * (u - γ) ^ (β - 1) = α * u ^ (α - 1) * R u := fun {u} hu ↦ by
    have hu_pos : 0 < u := hγ_pos.trans hu; have huγ : 0 < u - γ := sub_pos.mpr hu
    have hmul_pow : u ^ (α - 1) * (1 - γ / u) ^ (α - 1) = (u - γ) ^ (α - 1) := by
      rw [show 1 - γ / u = (u - γ) / u by field_simp [hu_pos.ne'],
        ← mul_rpow hu_pos.le (div_pos huγ hu_pos).le, mul_div_cancel₀ _ hu_pos.ne']
    have hadd_pow : (u - γ) ^ (β - α) * (u - γ) ^ (α - 1) = (u - γ) ^ (β - 1) := by
      rw [← rpow_add huγ]; congr 1; ring
    dsimp only [R]
    calc β * (u - γ) ^ (β - 1)
        = α * (β / α) * ((u - γ) ^ (β - α) * (u ^ (α - 1) * (1 - γ / u) ^ (α - 1))) := by
          rw [hmul_pow, hadd_pow]; field_simp [(zero_lt_one.trans hα).ne']
      _ = α * u ^ (α - 1) * ((β / α) * (u - γ) ^ (β - α) * (1 - γ / u) ^ (α - 1)) := by ring
  have hR_one : 1 ≤ R x₁ := (le_mul_iff_one_le_right
    (mul_pos (by linarith) (rpow_pos_of_pos (hγ_pos.trans hx₁_gt) _))).mp (hR_id hx₁_gt ▸ hx₁.2)
  have hR_strict : ∀ {t : ℝ}, x₁ < t → 1 < R t := fun {t} ht ↦ by
    have ht_gt : γ < t := hx₁_gt.trans ht; have hx₁_pos : 0 < x₁ := hγ_pos.trans hx₁_gt
    have hp1 : (x₁ - γ) ^ (β - α) < (t - γ) ^ (β - α) :=
      rpow_lt_rpow (sub_pos.mpr hx₁_gt).le (by linarith) (by linarith)
    have h1my_pos : 0 < 1 - γ / x₁ := by linarith [(div_lt_one hx₁_pos).mpr hx₁_gt]
    have hp2 : (1 - γ / x₁) ^ (α - 1) < (1 - γ / t) ^ (α - 1) :=
      rpow_lt_rpow h1my_pos.le (by linarith [div_lt_div_of_pos_left hγ_pos hx₁_pos ht])
        (by linarith)
    have hba_pos : 0 < β / α := div_pos (by linarith) (by linarith)
    exact hR_one.trans_lt ((mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hp1 hba_pos)
      (rpow_pos_of_pos h1my_pos _)).trans (mul_lt_mul_of_pos_left hp2
        (mul_pos hba_pos (rpow_pos_of_pos (sub_pos.mpr ht_gt) _))))
  have hder : ∀ {t : ℝ}, γ < t → HasDerivAt (fun x : ℝ ↦ (x - γ) ^ β - x ^ α)
      (β * (t - γ) ^ (β - 1) - α * t ^ (α - 1)) t := fun {t} ht ↦ by
    have hd1 : HasDerivAt (fun x : ℝ ↦ (x - γ) ^ β) (1 * β * (t - γ) ^ (β - 1)) t :=
      ((hasDerivAt_id t).sub_const γ).rpow_const (Or.inl (sub_pos.mpr ht).ne')
    have hd2 : HasDerivAt (fun x : ℝ ↦ x ^ α) (1 * α * t ^ (α - 1)) t :=
      (hasDerivAt_id t).rpow_const (Or.inl (hγ_pos.trans ht).ne')
    simpa only [one_mul] using hd1.fun_sub hd2
  refine strictMonoOn_of_deriv_pos (convex_Icc x₁ x₂)
      (fun _ ht ↦ (hder (hx₁_gt.trans_le ht.1)).continuousAt.continuousWithinAt) (fun t ht ↦ ?_)
      (left_mem_Icc.mpr hx₁₂.le) (right_mem_Icc.mpr hx₁₂.le) hx₁₂
  rw [interior_Icc] at ht; have ht_gt : γ < t := hx₁_gt.trans ht.1
  rw [(hder ht_gt).deriv, hR_id ht_gt]
  have : 0 < α * t ^ (α - 1) := mul_pos (by linarith) (rpow_pos_of_pos (hγ_pos.trans ht_gt) _)
  nlinarith [hR_strict ht.1]

/-- Non-vacuity of the repaired locus: for $1 < \alpha < \beta$ and $\gamma \ge 1$, all
sufficiently large reals satisfy $\gamma \le x$ and
$\alpha x^{\alpha - 1} \le \beta (x - \gamma)^{\beta - 1}$. -/
theorem eventually_mem_deriv_nonneg_locus {α β γ : ℝ}
    (hα : 1 < α) (hαβ : α < β) (hγ : 1 ≤ γ) :
    ∀ᶠ x : ℝ in atTop, x ∈ {x : ℝ | γ ≤ x ∧ α * x ^ (α - 1) ≤ β * (x - γ) ^ (β - 1)} := by
  have hpow_top : Tendsto (fun x : ℝ ↦ (x - γ) ^ (β - α)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hαβ)).comp (tendsto_id.atTop_add tendsto_const_nhds)
  filter_upwards [eventually_ge_atTop (2 * γ),
    hpow_top.eventually_ge_atTop ((α / β) * 2 ^ (α - 1))] with x hx2 hpow
  have hγ_pos : 0 < γ := zero_lt_one.trans_le hγ
  have hx_pos : 0 < x := by linarith
  have hxγ_pos : 0 < x - γ := by linarith
  refine ⟨by linarith, ?_⟩
  have h1 : (x / 2) ^ (α - 1) ≤ (x - γ) ^ (α - 1) :=
    rpow_le_rpow (by positivity) (by linarith) (by linarith)
  rw [div_rpow hx_pos.le zero_le_two] at h1
  have h2 : x ^ (α - 1) ≤ 2 ^ (α - 1) * (x - γ) ^ (α - 1) :=
    (div_le_iff₀' (rpow_pos_of_pos two_pos _)).mp h1
  have hβ_pos : 0 < β := (zero_lt_one.trans hα).trans hαβ
  have h4 : α * 2 ^ (α - 1) ≤ β * (x - γ) ^ (β - α) := by
    have := mul_le_mul_of_nonneg_left hpow hβ_pos.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hβ_pos.ne'] at this
  calc α * x ^ (α - 1) ≤ (α * 2 ^ (α - 1)) * (x - γ) ^ (α - 1) := by nlinarith
    _ ≤ (β * (x - γ) ^ (β - α)) * (x - γ) ^ (α - 1) :=
        mul_le_mul_of_nonneg_right h4 (rpow_nonneg hxγ_pos.le _)
    _ = β * (x - γ) ^ (β - 1) := by rw [mul_assoc, ← rpow_add hxγ_pos]; congr 2; ring

/-- Strict monotonicity of $y \mapsto \ln(\ell + y^\beta) / \ln(\ell + y)$ on $[1, \infty)$ for
$\ell > 0$ and $\beta > 1$. -/
theorem strictMonoOn_log_add_rpow_div_log_add {ℓ β : ℝ} (hℓ : 0 < ℓ) (hβ : 1 < β) :
    StrictMonoOn (fun y : ℝ ↦ log (ℓ + y ^ β) / log (ℓ + y)) (Ici 1) := by
  let φ : ℝ → ℝ := fun u ↦ log (ℓ + exp u)
  let A : ℝ → ℝ := fun u ↦ u / log (ℓ + exp u); let B : ℝ → ℝ := fun u ↦ exp u / (ℓ + exp u)
  let ψ : ℝ → ℝ := fun u ↦ A u * B u
  have hφ_der : ∀ u : ℝ, HasDerivAt φ (B u) u := fun u ↦ by
    simpa [φ, B] using ((hasDerivAt_exp u).const_add ℓ).log (by positivity)
  have hφ_pos : ∀ {u : ℝ}, 0 ≤ u → 0 < φ u := fun hu ↦ log_pos (by linarith [one_le_exp hu])
  have hA_mono : StrictMonoOn A (Ioi 0) := by
    have hdA : ∀ u > 0, HasDerivAt A ((φ u - u * B u) / (φ u) ^ 2) u := fun u hu ↦ by
      simpa only [A, φ, id_eq, one_mul] using
        (hasDerivAt_id u).fun_div (hφ_der u) (hφ_pos hu.le).ne'
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun u hu ↦ (hdA u hu).continuousAt.continuousWithinAt) fun u hu ↦ ?_
    rw [interior_Ioi] at hu; rw [(hdA u hu).deriv]
    have hφ_gt_u : u < φ u := by
      dsimp only [φ]; conv_lhs => rw [← log_exp u]
      exact log_lt_log (exp_pos u) (by linarith)
    have hub_lt : u * B u < u := by
      simpa using mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (by linarith)) hu
    exact div_pos (by linarith) (sq_pos_of_pos (hφ_pos hu.le))
  have hB_mono : StrictMonoOn B (Ioi 0) := by
    have hdB : ∀ u : ℝ, HasDerivAt B ((exp u * (ℓ + exp u) - exp u * exp u) /
        (ℓ + exp u) ^ 2) u := fun u ↦
      (hasDerivAt_exp u).div ((hasDerivAt_exp u).const_add ℓ) (by positivity)
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun u _ ↦ (hdB u).continuousAt.continuousWithinAt) fun u _ ↦ ?_
    rw [(hdB u).deriv, show exp u * (ℓ + exp u) - exp u * exp u = ℓ * exp u by ring]; positivity
  have hψ_mono : StrictMonoOn ψ (Ioi 0) := fun u₁ hu₁ u₂ hu₂ hlt ↦
    (mul_lt_mul_of_pos_right (hA_mono hu₁ hu₂ hlt) (by dsimp only [B]; positivity)).trans
      (mul_lt_mul_of_pos_left (hB_mono hu₁ hu₂ hlt)
        ((div_pos hu₁ (hφ_pos hu₁.le)).trans (hA_mono hu₁ hu₂ hlt)))
  let F : ℝ → ℝ := fun t ↦ φ (β * t) / φ t
  have hF_der : ∀ {t : ℝ}, 0 ≤ t →
      HasDerivAt F ((β * B (β * t) * φ t - φ (β * t) * B t) / (φ t) ^ 2) t := fun {t} ht ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ φ (β * s)) (B (β * t) * (β * 1)) t :=
      (hφ_der (β * t)).comp t ((hasDerivAt_id t).const_mul β)
    convert hd1.fun_div (hφ_der t) (hφ_pos ht).ne' using 1; ring
  have hF_mono : StrictMonoOn F (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun _ ht ↦ (hF_der ht).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have ht_pos : 0 < t := mem_Ioi.mp ht
    have hβt_pos : 0 < β * t := mul_pos (zero_lt_one.trans hβ) ht_pos
    have hφt : 0 < φ t := hφ_pos ht_pos.le; have hφβt : 0 < φ (β * t) := hφ_pos hβt_pos.le
    rw [(hF_der ht_pos.le).deriv, show (β * B (β * t) * φ t - φ (β * t) * B t) / (φ t) ^ 2 =
      (φ (β * t) / (t * φ t)) * (ψ (β * t) - ψ t) by
        dsimp only [ψ, A, φ] at hφt hφβt ⊢; field_simp [ht_pos.ne', hφt.ne', hφβt.ne']]
    exact mul_pos (by positivity)
      (sub_pos.mpr (hψ_mono ht_pos hβt_pos (lt_mul_of_one_lt_left ht_pos hβ)))
  intro y₁ hy₁ y₂ hy₂ hlt
  have hy₁_pos : 0 < y₁ := zero_lt_one.trans_le hy₁
  have hy₂_pos : 0 < y₂ := zero_lt_one.trans_le hy₂
  have hstep := hF_mono (log_nonneg hy₁) (log_nonneg hy₂) (log_lt_log hy₁_pos hlt)
  dsimp only [F, φ] at hstep
  rwa [exp_log hy₁_pos, exp_log hy₂_pos, mul_comm β (log y₁), ← rpow_def_of_pos hy₁_pos,
    mul_comm β (log y₂), ← rpow_def_of_pos hy₂_pos] at hstep

/-- Monotonicity of $y \mapsto \ln(\ell + y^\beta) / \ln(\ell + y)$ on $[1, \infty)$ for
$\ell > 0$ and $\beta \ge 1$. -/
theorem monotoneOn_log_add_rpow_div_log_add {ℓ β : ℝ} (hℓ : 0 < ℓ) (hβ : 1 ≤ β) :
    MonotoneOn (fun y : ℝ ↦ log (ℓ + y ^ β) / log (ℓ + y)) (Ici 1) := by
  rcases eq_or_lt_of_le hβ with rfl | hlt
  · intro y₁ hy₁ y₂ hy₂ _
    simp only [rpow_one, div_self (log_pos (by linarith [mem_Ici.mp hy₁] : 1 < ℓ + y₁)).ne',
      div_self (log_pos (by linarith [mem_Ici.mp hy₂] : 1 < ℓ + y₂)).ne', le_rfl]
  · exact (strictMonoOn_log_add_rpow_div_log_add hℓ hlt).monotoneOn

/-- Power-sum step inequality: if $\ell > 0$, $\beta \ge 1$, $y \ge 1$, and
$(\ell + y)^\alpha = \ell + y^\beta$, then $(\ell + (y + 1))^\alpha \le \ell + (y + 1)^\beta$. -/
theorem add_add_one_rpow_le_add_add_one_rpow {ℓ β y α : ℝ}
    (hℓ : 0 < ℓ) (hβ : 1 ≤ β) (hy : 1 ≤ y) (heq : (ℓ + y) ^ α = ℓ + y ^ β) :
    (ℓ + (y + 1)) ^ α ≤ ℓ + (y + 1) ^ β := by
  have hly_gt : 1 < ℓ + y := by linarith
  have hly1_gt : 1 < ℓ + (y + 1) := by linarith
  have hly1b_pos : 0 < ℓ + (y + 1) ^ β := by linarith [rpow_pos_of_pos (by linarith : 0 < y + 1) β]
  have hα_eq : α = log (ℓ + y ^ β) / log (ℓ + y) :=
    eq_div_of_mul_eq (log_pos hly_gt).ne' (by rw [← log_rpow (zero_lt_one.trans hly_gt), heq])
  have hmono : log (ℓ + y ^ β) / log (ℓ + y) ≤ log (ℓ + (y + 1) ^ β) / log (ℓ + (y + 1)) :=
    monotoneOn_log_add_rpow_div_log_add hℓ hβ hy (by linarith : 1 ≤ y + 1) (by linarith)
  rw [← hα_eq] at hmono
  have hlog_le : log ((ℓ + (y + 1)) ^ α) ≤ log (ℓ + (y + 1) ^ β) := by
    rw [log_rpow (zero_lt_one.trans hly1_gt)]; exact (le_div_iff₀ (log_pos hly1_gt)).mp hmono
  exact (log_le_log_iff (rpow_pos_of_pos (zero_lt_one.trans hly1_gt) α) hly1b_pos).mp hlog_le

end Papers.arxiv_2312_11379
