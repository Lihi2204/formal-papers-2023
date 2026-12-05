module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: AmirEmad Ghassami, Yunshu Zhang, Ilya
   Shpitser, Eric Tchetgen Tchetgen, "Partial Identification of Causal Effects Using Proxy
   Variables", arXiv:2304.04374 (v1), https://arxiv.org/abs/2304.04374v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp

/-!
# LogSumExp Smooth Approximation Calculus, Bootstrap Intervals, and Softmax DGP Kernels

This module formalizes the smooth LogSumExp approximation calculus and bootstrap pivot confidence
interval constructions from Section 5, together with the multinomial logit
(softmax) conditional probability kernels from the Section 6 simulation
data-generating process of Ghassami, Zhang, Shpitser, and Tchetgen Tchetgen, *Partial
Identification of Causal Effects Using Proxy Variables* (`arXiv:2304.04374v1`).

1. **Scaled LogSumExp functional (`scaledLSE`)**: definition of
   $\mathrm{LSE}(\{x_i\}_{i \in s}; \alpha) = \alpha^{-1} \log \sum_{i \in s} \exp(\alpha x_i)$,
   duality with `Finset.softmin` under $\alpha \mapsto -\alpha$, additive shift invariance,
   constant evaluation, monotonicity for all $\alpha \neq 0$, non-strict and strict sandwich
   bounds against `Finset.sup'` for $\alpha > 0$ and `Finset.inf'` for $\alpha < 0$, and asymptotic
   convergence as $\alpha \to +\infty$ and $\alpha \to -\infty$.
2. **Two-element LogSumExp specialization (`pairLSE`)**: smooth approximation of binary
   $\max(u, v)$ and $\min(u, v)$ on `Finset.univ : Finset Bool` with $\log 2 / \alpha$ bias
   correction, used for the outer truncation operators in the smooth partial identification bounds.
3. **Bootstrap pivot confidence intervals**: lower and upper pivot endpoints
   $2\hat{\psi}_L - \hat{\psi}^*_{L, 1-\beta/2}$ and $2\hat{\psi}_U - \hat{\psi}^*_{U, \beta/2}$,
   the open confidence interval `bootstrapConfidenceInterval`, width and reflection error
   identities, and coverage containment when bootstrap quantile errors bracket estimation errors.
4. **Multinomial logit data-generating process kernels**: two-, three-, and four-covariate linear
   logit predictors (`logitLinearScore`, `logitLinearScore3`, `logitLinearScore4`) and the finite
   softmax conditional distribution `logitCondKernel`, establishing strict positivity,
   normalization on `Finset.univ`, simplex-weight validity, and log-odds ratio identities.

## Main declarations

- `Papers.arxiv_2304_04374.scaledLSE`, `Papers.arxiv_2304_04374.scaledLSE_def`,
  `Papers.arxiv_2304_04374.scaledLSE_eq_div_log_sum_exp`,
  `Papers.arxiv_2304_04374.scaledLSE_neg_eq_softmin`,
  `Papers.arxiv_2304_04374.scaledLSE_add_const`,
  `Papers.arxiv_2304_04374.scaledLSE_const`,
  `Papers.arxiv_2304_04374.scaledLSE_mono`: scaled LogSumExp functional and algebraic properties.
- `Papers.arxiv_2304_04374.sup'_le_scaledLSE`,
  `Papers.arxiv_2304_04374.sup'_lt_scaledLSE`,
  `Papers.arxiv_2304_04374.scaledLSE_le_sup'_add`,
  `Papers.arxiv_2304_04374.scaledLSE_sub_log_card_div_le_sup'`,
  `Papers.arxiv_2304_04374.inf'_add_log_card_div_le_scaledLSE`,
  `Papers.arxiv_2304_04374.scaledLSE_le_inf'`,
  `Papers.arxiv_2304_04374.scaledLSE_lt_inf'`,
  `Papers.arxiv_2304_04374.scaledLSE_neg_le_inf'`,
  `Papers.arxiv_2304_04374.inf'_sub_log_card_div_le_scaledLSE_neg`,
  `Papers.arxiv_2304_04374.inf'_le_scaledLSE_neg_add_log_card_div`,
  `Papers.arxiv_2304_04374.tendsto_scaledLSE_atTop`,
  `Papers.arxiv_2304_04374.tendsto_scaledLSE_neg_atTop`,
  `Papers.arxiv_2304_04374.tendsto_scaledLSE_atBot`: finite maximum and minimum sandwich bounds
  and zero-temperature limits.
- `Papers.arxiv_2304_04374.pairLSE`,
  `Papers.arxiv_2304_04374.pairLSE_eq_div_log_add_exp`,
  `Papers.arxiv_2304_04374.max_le_pairLSE`,
  `Papers.arxiv_2304_04374.pairLSE_le_max_add_log_two_div`,
  `Papers.arxiv_2304_04374.pairLSE_sub_log_two_div_le_max`,
  `Papers.arxiv_2304_04374.pairLSE_neg_le_min`,
  `Papers.arxiv_2304_04374.min_sub_log_two_div_le_pairLSE_neg`,
  `Papers.arxiv_2304_04374.min_le_pairLSE_neg_add_log_two_div`,
  `Papers.arxiv_2304_04374.tendsto_pairLSE_sub_log_two_div_atTop`,
  `Papers.arxiv_2304_04374.tendsto_pairLSE_neg_add_log_two_div_atTop`: two-element LogSumExp
  calculus and $\log 2 / \alpha$-corrected bounds.
- `Papers.arxiv_2304_04374.bootstrapLowerEndpoint`,
  `Papers.arxiv_2304_04374.bootstrapUpperEndpoint`,
  `Papers.arxiv_2304_04374.bootstrapConfidenceInterval`,
  `Papers.arxiv_2304_04374.mem_bootstrapConfidenceInterval_iff`,
  `Papers.arxiv_2304_04374.mem_bootstrapConfidenceInterval_of_bounds`: bootstrap pivot
  confidence interval endpoints and coverage containment.
- `Papers.arxiv_2304_04374.logitLinearScore`,
  `Papers.arxiv_2304_04374.logitLinearScore3`,
  `Papers.arxiv_2304_04374.logitLinearScore4`,
  `Papers.arxiv_2304_04374.logitCondKernel`,
  `Papers.arxiv_2304_04374.logitCondKernel_pos`,
  `Papers.arxiv_2304_04374.sum_logitCondKernel`: Section 6 multinomial logit linear predictors
  and conditional probability kernels.

## Source correspondence

- Section 5, lines 594–608: `scaledLSE`, `sup'_le_scaledLSE`,
  `sup'_lt_scaledLSE`, `scaledLSE_le_sup'_add`, `inf'_add_log_card_div_le_scaledLSE`,
  `scaledLSE_le_inf'`, `scaledLSE_lt_inf'`, `tendsto_scaledLSE_atTop`,
  `tendsto_scaledLSE_atBot`.
- Section 5, Corollary 3, lines 614–632:
  `pairLSE`, `pairLSE_sub_log_two_div_le_max`, `min_le_pairLSE_neg_add_log_two_div`,
  `scaledLSE_neg_le_inf'`, `inf'_le_scaledLSE_neg_add_log_card_div`.
- Section 5, lines 634–647: `bootstrapLowerEndpoint`,
  `bootstrapUpperEndpoint`, `bootstrapConfidenceInterval`.
- Section 6, lines 652–673: `logitLinearScore`, `logitLinearScore3`,
  `logitLinearScore4`, `logitCondKernel`, `logitCondKernel_pos`, `sum_logitCondKernel`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2304_04374

public section

open Finset

variable {ι : Type*}

/-! ### Section 5: Scaled LogSumExp functional `scaledLSE` -/

/-- The scaled LogSumExp functional
$\mathrm{LSE}(\{x_i\}_{i \in s}; \alpha) = \frac{1}{\alpha} \log \sum_{i \in s} \exp(\alpha x_i)$
over a finite index set `s : Finset ι` with inverse-temperature / smoothing parameter `α : ℝ`. -/
noncomputable def scaledLSE (s : Finset ι) (α : ℝ) (x : ι → ℝ) : ℝ :=
  s.logSumExp (fun i ↦ α * x i) / α

/-- Definitional expansion of `scaledLSE` in terms of `Finset.logSumExp`. -/
lemma scaledLSE_def (s : Finset ι) (α : ℝ) (x : ι → ℝ) :
    scaledLSE s α x = s.logSumExp (fun i ↦ α * x i) / α := by
  rfl

/-- Expansion of `scaledLSE` as $\alpha^{-1} \log \sum_{i \in s} \exp(\alpha x_i)$. -/
lemma scaledLSE_eq_div_log_sum_exp (s : Finset ι) (α : ℝ) (x : ι → ℝ) :
    scaledLSE s α x = Real.log (∑ i ∈ s, Real.exp (α * x i)) / α := by
  rfl

/-- On the empty `Finset`, `scaledLSE` evaluates to `0`. -/
@[simp, grind =]
lemma scaledLSE_empty (α : ℝ) (x : ι → ℝ) :
    scaledLSE (∅ : Finset ι) α x = 0 := by
  simp [scaledLSE_def]

/-- At parameter `α = 0`, `scaledLSE` evaluates to `0` by division by zero in `ℝ`. -/
@[simp, grind =]
lemma scaledLSE_zero (s : Finset ι) (x : ι → ℝ) :
    scaledLSE s 0 x = 0 := by
  simp [scaledLSE_def]

/-- On a singleton `{i}`, `scaledLSE ({i}) α x` recovers `x i` for any `α ≠ 0`. -/
@[simp, grind =]
lemma scaledLSE_singleton (i : ι) {α : ℝ} (hα : α ≠ 0) (x : ι → ℝ) :
    scaledLSE ({i} : Finset ι) α x = x i := by
  rw [scaledLSE_def, logSumExp_singleton, mul_div_cancel_left₀ (x i) hα]

/-- Evaluating `scaledLSE` at `-α` coincides with the finite free-energy / softmin functional
`Finset.softmin s α x`. -/
@[simp, grind =]
theorem scaledLSE_neg_eq_softmin (s : Finset ι) (α : ℝ) (x : ι → ℝ) :
    scaledLSE s (-α) x = s.softmin α x := by
  simp only [scaledLSE_def, softmin_def, neg_mul, div_neg, neg_div]

/-- Evaluating `scaledLSE` at `α` equals `Finset.softmin s (-α) x`. -/
theorem scaledLSE_eq_softmin_neg (s : Finset ι) (α : ℝ) (x : ι → ℝ) :
    scaledLSE s α x = s.softmin (-α) x := by
  simpa only [neg_neg] using scaledLSE_neg_eq_softmin s (-α) x

/-- Adding a constant `c` to every entry shifts `scaledLSE s α` by `c` whenever `s` is nonempty
and `α ≠ 0`. -/
theorem scaledLSE_add_const {s : Finset ι} (hs : s.Nonempty) {α : ℝ} (hα : α ≠ 0)
    (x : ι → ℝ) (c : ℝ) :
    scaledLSE s α (fun i ↦ x i + c) = scaledLSE s α x + c := by
  have hmul : (fun i ↦ α * (x i + c)) = fun i ↦ α * x i + α * c := by
    ext i
    ring
  rw [scaledLSE_def, scaledLSE_def, hmul, logSumExp_add_const hs (fun i ↦ α * x i) (α * c),
    add_div, mul_div_cancel_left₀ c hα]

/-- On a nonempty finite set `s` and for `α ≠ 0`, `scaledLSE` of a constant vector `c` equals
`c + Real.log s.card / α`. -/
theorem scaledLSE_const {s : Finset ι} (hs : s.Nonempty) {α : ℝ} (hα : α ≠ 0) (c : ℝ) :
    scaledLSE s α (fun _ ↦ c) = c + Real.log s.card / α := by
  rw [scaledLSE_def, logSumExp_const hs (α * c), add_div, mul_div_cancel_left₀ c hα]

/-- Pointwise monotonicity of `scaledLSE s α` for positive parameter `α > 0`. -/
theorem scaledLSE_mono_of_pos {s : Finset ι} (hs : s.Nonempty) {α : ℝ} (hα : 0 < α)
    {x y : ι → ℝ} (hxy : ∀ i ∈ s, x i ≤ y i) :
    scaledLSE s α x ≤ scaledLSE s α y := by
  rw [scaledLSE_def, scaledLSE_def]
  exact div_le_div_of_nonneg_right
    (logSumExp_mono hs fun i hi ↦ mul_le_mul_of_nonneg_left (hxy i hi) hα.le) hα.le

/-- Pointwise monotonicity of `scaledLSE s α` for negative parameter `α < 0`: multiplying by
`α < 0` reverses the pointwise inequality and dividing by `α < 0` reverses it back. -/
theorem scaledLSE_mono_of_neg {s : Finset ι} (hs : s.Nonempty) {α : ℝ} (hα : α < 0)
    {x y : ι → ℝ} (hxy : ∀ i ∈ s, x i ≤ y i) :
    scaledLSE s α x ≤ scaledLSE s α y := by
  rw [scaledLSE_def, scaledLSE_def, div_le_div_right_of_neg hα]
  exact logSumExp_mono hs fun i hi ↦ mul_le_mul_of_nonpos_left (hxy i hi) hα.le

/-- Pointwise monotonicity of `scaledLSE s α` for any nonzero parameter `α ≠ 0`: if `x i ≤ y i`
for all `i ∈ s`, then `scaledLSE s α x ≤ scaledLSE s α y`. -/
theorem scaledLSE_mono {s : Finset ι} (hs : s.Nonempty) {α : ℝ} (hα : α ≠ 0)
    {x y : ι → ℝ} (hxy : ∀ i ∈ s, x i ≤ y i) :
    scaledLSE s α x ≤ scaledLSE s α y := by
  rcases hα.lt_or_gt with hlt | hgt
  · exact scaledLSE_mono_of_neg hs hlt hxy
  · exact scaledLSE_mono_of_pos hs hgt hxy

/-! ### Positive-`α` maximum sandwich bounds and negative-`α` minimum sandwich bounds -/

/-- For `α > 0`, every value `x i` at a member `i ∈ s` is bounded above by `scaledLSE s α x`. -/
theorem le_scaledLSE {s : Finset ι} {α : ℝ} (hα : 0 < α) (x : ι → ℝ) {i : ι} (hi : i ∈ s) :
    x i ≤ scaledLSE s α x := by
  rw [scaledLSE_def, le_div_iff₀ hα, mul_comm]
  exact le_logSumExp (fun j ↦ α * x j) hi

/-- Non-strict lower bound for `α > 0`: on a nonempty finite set `s`,
`s.sup' hs x ≤ scaledLSE s α x`. -/
theorem sup'_le_scaledLSE {s : Finset ι} (hs : s.Nonempty) {α : ℝ} (hα : 0 < α) (x : ι → ℝ) :
    s.sup' hs x ≤ scaledLSE s α x :=
  s.sup'_le hs x fun _ hi ↦ le_scaledLSE hα x hi

/-- Strict lower bound for `α > 0` when `1 < s.card`:
$\max_{i \in s} x_i < \mathrm{LSE}(\{x_i\}_{i \in s}; \alpha)$. -/
theorem sup'_lt_scaledLSE {s : Finset ι} (hs : 1 < s.card) {α : ℝ} (hα : 0 < α) (x : ι → ℝ) :
    s.sup' (Finset.card_pos.mp (zero_lt_one.trans hs)) x < scaledLSE s α x := by
  have hs_ne : s.Nonempty := Finset.card_pos.mp (zero_lt_one.trans hs)
  obtain ⟨i₀, hi₀, hmax⟩ := s.exists_mem_eq_sup' hs_ne x
  obtain ⟨i₁, hi₁, hne⟩ := Finset.exists_mem_ne hs i₀
  have hexp_lt : Real.exp (α * s.sup' hs_ne x) < ∑ i ∈ s, Real.exp (α * x i) := by
    classical
    rw [hmax, ← add_sum_erase s (fun i ↦ Real.exp (α * x i)) hi₀]
    have hi₁_erase : i₁ ∈ s.erase i₀ := mem_erase.mpr ⟨hne, hi₁⟩
    have hpos_erase : 0 < ∑ i ∈ s.erase i₀, Real.exp (α * x i) :=
      sum_pos (fun i _ ↦ Real.exp_pos (α * x i)) ⟨i₁, hi₁_erase⟩
    linarith
  have hlog_lt : α * s.sup' hs_ne x < s.logSumExp (fun i ↦ α * x i) := by
    rw [logSumExp_def, ← Real.log_exp (α * s.sup' hs_ne x)]
    exact Real.log_lt_log (Real.exp_pos _) hexp_lt
  rw [scaledLSE_def, lt_div_iff₀ hα, mul_comm]
  exact hlog_lt

private lemma sup'_mul_pos_eq_mul_sup' {s : Finset ι} (hs : s.Nonempty) {α : ℝ}
    (hα : 0 ≤ α) (x : ι → ℝ) :
    s.sup' hs (fun i ↦ α * x i) = α * s.sup' hs x := by
  refine le_antisymm (s.sup'_le hs _ fun i hi ↦ ?_) ?_
  · exact mul_le_mul_of_nonneg_left (s.le_sup' x hi) hα
  · obtain ⟨i₀, hi₀, hmax⟩ := s.exists_mem_eq_sup' hs x
    simpa only [hmax] using s.le_sup' (fun i ↦ α * x i) hi₀

/-- Upper sandwich bound for `α > 0`: on a nonempty finite set `s`,
$\mathrm{LSE}(\{x_i\}_{i \in s}; \alpha) \le \max_{i \in s} x_i + \frac{\log |s|}{\alpha}$. -/
theorem scaledLSE_le_sup'_add {s : Finset ι} (hs : s.Nonempty) {α : ℝ} (hα : 0 < α)
    (x : ι → ℝ) :
    scaledLSE s α x ≤ s.sup' hs x + Real.log s.card / α := by
  have hbound := logSumExp_le_sup'_add_log_card hs (fun i ↦ α * x i)
  rw [sup'_mul_pos_eq_mul_sup' hs hα.le x] at hbound
  rw [scaledLSE_def, div_le_iff₀ hα, add_mul, div_mul_cancel₀ _ hα.ne', mul_comm (s.sup' hs x) α]
  exact hbound

/-- Bias-corrected lower approximation of `s.sup' hs x` for `α > 0`:
`scaledLSE s α x - Real.log s.card / α ≤ s.sup' hs x`. -/
theorem scaledLSE_sub_log_card_div_le_sup' {s : Finset ι} (hs : s.Nonempty) {α : ℝ} (hα : 0 < α)
    (x : ι → ℝ) :
    scaledLSE s α x - Real.log s.card / α ≤ s.sup' hs x :=
  sub_le_iff_le_add.mpr (scaledLSE_le_sup'_add hs hα x)

/-- Lower sandwich bound for `α < 0`: on a nonempty finite set `s`,
$\min_{i \in s} x_i + \frac{\log |s|}{\alpha} \le \mathrm{LSE}(\{x_i\}_{i \in s}; \alpha)$. -/
theorem inf'_add_log_card_div_le_scaledLSE {s : Finset ι} (hs : s.Nonempty) {α : ℝ} (hα : α < 0)
    (x : ι → ℝ) :
    s.inf' hs x + Real.log s.card / α ≤ scaledLSE s α x := by
  have hneg : 0 < -α := neg_pos.mpr hα
  have hsoft := inf'_sub_log_card_div_le_softmin hs hneg x
  rw [← scaledLSE_neg_eq_softmin, neg_neg, div_neg] at hsoft
  linarith

/-- For `α < 0`, `scaledLSE s α x` is bounded above by every value `x i` with `i ∈ s`. -/
theorem scaledLSE_le {s : Finset ι} {α : ℝ} (hα : α < 0) (x : ι → ℝ) {i : ι} (hi : i ∈ s) :
    scaledLSE s α x ≤ x i := by
  rw [scaledLSE_def, div_le_iff_of_neg hα, mul_comm]
  exact le_logSumExp (fun j ↦ α * x j) hi

/-- Non-strict upper bound for `α < 0`: on a nonempty finite set `s`,
`scaledLSE s α x ≤ s.inf' hs x`. -/
theorem scaledLSE_le_inf' {s : Finset ι} (hs : s.Nonempty) {α : ℝ} (hα : α < 0) (x : ι → ℝ) :
    scaledLSE s α x ≤ s.inf' hs x :=
  s.le_inf' hs x fun _ hi ↦ scaledLSE_le hα x hi

/-- Strict upper bound for `α < 0` when `1 < s.card`:
$\mathrm{LSE}(\{x_i\}_{i \in s}; \alpha) < \min_{i \in s} x_i$. -/
theorem scaledLSE_lt_inf' {s : Finset ι} (hs : 1 < s.card) {α : ℝ} (hα : α < 0) (x : ι → ℝ) :
    scaledLSE s α x < s.inf' (Finset.card_pos.mp (zero_lt_one.trans hs)) x := by
  have hs_ne : s.Nonempty := Finset.card_pos.mp (zero_lt_one.trans hs)
  obtain ⟨i₀, hi₀, hmin⟩ := s.exists_mem_eq_inf' hs_ne x
  obtain ⟨i₁, hi₁, hne⟩ := Finset.exists_mem_ne hs i₀
  have hexp_lt : Real.exp (α * s.inf' hs_ne x) < ∑ i ∈ s, Real.exp (α * x i) := by
    classical
    rw [hmin, ← add_sum_erase s (fun i ↦ Real.exp (α * x i)) hi₀]
    have hi₁_erase : i₁ ∈ s.erase i₀ := mem_erase.mpr ⟨hne, hi₁⟩
    have hpos_erase : 0 < ∑ i ∈ s.erase i₀, Real.exp (α * x i) :=
      sum_pos (fun i _ ↦ Real.exp_pos (α * x i)) ⟨i₁, hi₁_erase⟩
    linarith
  have hlog_lt : α * s.inf' hs_ne x < s.logSumExp (fun i ↦ α * x i) := by
    rw [logSumExp_def, ← Real.log_exp (α * s.inf' hs_ne x)]
    exact Real.log_lt_log (Real.exp_pos _) hexp_lt
  rw [scaledLSE_def, div_lt_iff_of_neg hα, mul_comm]
  exact hlog_lt

/-- Parameterized at `-α` with `α > 0`: `scaledLSE s (-α) x ≤ s.inf' hs x`. -/
theorem scaledLSE_neg_le_inf' {s : Finset ι} (hs : s.Nonempty) {α : ℝ} (hα : 0 < α)
    (x : ι → ℝ) :
    scaledLSE s (-α) x ≤ s.inf' hs x :=
  scaledLSE_le_inf' hs (neg_lt_zero.mpr hα) x

/-- Strict upper bound parameterized at `-α` with `α > 0` when `1 < s.card`:
`scaledLSE s (-α) x < s.inf' _ x`. -/
theorem scaledLSE_neg_lt_inf' {s : Finset ι} (hs : 1 < s.card) {α : ℝ} (hα : 0 < α)
    (x : ι → ℝ) :
    scaledLSE s (-α) x < s.inf' (Finset.card_pos.mp (zero_lt_one.trans hs)) x :=
  scaledLSE_lt_inf' hs (neg_lt_zero.mpr hα) x

/-- Lower sandwich bound parameterized at `-α` with `α > 0`:
`s.inf' hs x - Real.log s.card / α ≤ scaledLSE s (-α) x`. -/
theorem inf'_sub_log_card_div_le_scaledLSE_neg {s : Finset ι} (hs : s.Nonempty) {α : ℝ}
    (hα : 0 < α) (x : ι → ℝ) :
    s.inf' hs x - Real.log s.card / α ≤ scaledLSE s (-α) x := by
  rw [scaledLSE_neg_eq_softmin]
  exact inf'_sub_log_card_div_le_softmin hs hα x

/-- Bias-corrected upper approximation of `s.inf' hs x` at `-α` with `α > 0`:
`s.inf' hs x ≤ scaledLSE s (-α) x + Real.log s.card / α`. -/
theorem inf'_le_scaledLSE_neg_add_log_card_div {s : Finset ι} (hs : s.Nonempty) {α : ℝ}
    (hα : 0 < α) (x : ι → ℝ) :
    s.inf' hs x ≤ scaledLSE s (-α) x + Real.log s.card / α :=
  sub_le_iff_le_add.mp (inf'_sub_log_card_div_le_scaledLSE_neg hs hα x)

/-! ### Asymptotic convergence of `scaledLSE` as `α → +∞` and `α → -∞` -/

/-- As `α → +∞`, `scaledLSE s α x` converges to the finite maximum `s.sup' hs x`. -/
theorem tendsto_scaledLSE_atTop {s : Finset ι} (hs : s.Nonempty) (x : ι → ℝ) :
    Filter.Tendsto (fun α : ℝ ↦ scaledLSE s α x) Filter.atTop (nhds (s.sup' hs x)) := by
  have hdiv0 :
      Filter.Tendsto (fun α : ℝ ↦ Real.log s.card / α) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  have hupp :
      Filter.Tendsto (fun α : ℝ ↦ s.sup' hs x + Real.log s.card / α) Filter.atTop
        (nhds (s.sup' hs x)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hdiv0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupp ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with α hα
    exact sup'_le_scaledLSE hs hα x
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with α hα
    exact scaledLSE_le_sup'_add hs hα x

/-- As `α → +∞`, `scaledLSE s (-α) x` converges to the finite minimum `s.inf' hs x`. -/
theorem tendsto_scaledLSE_neg_atTop {s : Finset ι} (hs : s.Nonempty) (x : ι → ℝ) :
    Filter.Tendsto (fun α : ℝ ↦ scaledLSE s (-α) x) Filter.atTop (nhds (s.inf' hs x)) := by
  simp_rw [scaledLSE_neg_eq_softmin]
  exact tendsto_softmin_atTop hs x

/-- As `α → -∞`, `scaledLSE s α x` converges to the finite minimum `s.inf' hs x`. -/
theorem tendsto_scaledLSE_atBot {s : Finset ι} (hs : s.Nonempty) (x : ι → ℝ) :
    Filter.Tendsto (fun α : ℝ ↦ scaledLSE s α x) Filter.atBot (nhds (s.inf' hs x)) := by
  have hcomp :
      (fun α : ℝ ↦ scaledLSE s α x) = (fun β : ℝ ↦ scaledLSE s (-β) x) ∘ Neg.neg := by
    ext α
    simp [scaledLSE_eq_softmin_neg]
  rw [hcomp]
  exact (tendsto_scaledLSE_neg_atTop hs x).comp Filter.tendsto_neg_atBot_atTop

/-! ### Two-element LogSumExp specialization `pairLSE` -/

/-- The two-element scaled LogSumExp functional
$\mathrm{LSE}(\{u, v\}; \alpha) = \alpha^{-1} \log (\exp(\alpha u) + \exp(\alpha v))$,
realized as `scaledLSE` over `Finset.univ : Finset Bool`. -/
noncomputable def pairLSE (α u v : ℝ) : ℝ :=
  scaledLSE (Finset.univ : Finset Bool) α (fun b ↦ if b then u else v)

/-- Definitional expansion of `pairLSE`. -/
lemma pairLSE_def (α u v : ℝ) :
    pairLSE α u v = scaledLSE (Finset.univ : Finset Bool) α (fun b ↦ if b then u else v) := by
  rfl

/-- Explicit formula
$\mathrm{pairLSE}(\alpha, u, v) = \alpha^{-1} \log(\exp(\alpha u) + \exp(\alpha v))$. -/
theorem pairLSE_eq_div_log_add_exp (α u v : ℝ) :
    pairLSE α u v = Real.log (Real.exp (α * u) + Real.exp (α * v)) / α := by
  simp [pairLSE_def, scaledLSE_eq_div_log_sum_exp]

/-- Symmetry of `pairLSE` in its two real arguments `u` and `v`. -/
theorem pairLSE_comm (α u v : ℝ) :
    pairLSE α u v = pairLSE α v u := by
  rw [pairLSE_eq_div_log_add_exp, pairLSE_eq_div_log_add_exp, add_comm]

private lemma sup'_univ_bool_ite (u v : ℝ) :
    (Finset.univ : Finset Bool).sup' Finset.univ_nonempty (fun b : Bool ↦ if b then u else v) =
      max u v := by
  refine le_antisymm (Finset.sup'_le _ _ fun b _ ↦ ?_) (max_le ?_ ?_)
  · cases b <;> simp
  · simp
  · simp

private lemma inf'_univ_bool_ite (u v : ℝ) :
    (Finset.univ : Finset Bool).inf' Finset.univ_nonempty (fun b : Bool ↦ if b then u else v) =
      min u v := by
  refine le_antisymm (le_min ?_ ?_) (Finset.le_inf' _ _ fun b _ ↦ ?_)
  · simp
  · simp
  · cases b <;> simp

/-- Monotonicity of `pairLSE α` in both arguments `u` and `v` for any nonzero `α`. -/
theorem pairLSE_mono {α u₁ u₂ v₁ v₂ : ℝ} (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) (hα : 0 ≠ α) :
    pairLSE α u₁ v₁ ≤ pairLSE α u₂ v₂ := by
  refine scaledLSE_mono Finset.univ_nonempty hα.symm fun b _ ↦ ?_
  cases b
  · exact hv
  · exact hu

/-- For `α > 0`, `max u v ≤ pairLSE α u v`. -/
theorem max_le_pairLSE {α : ℝ} (hα : 0 < α) (u v : ℝ) :
    max u v ≤ pairLSE α u v := by
  rw [← sup'_univ_bool_ite u v, pairLSE_def]
  exact sup'_le_scaledLSE Finset.univ_nonempty hα _

/-- For `α > 0`, `max u v < pairLSE α u v`. -/
theorem max_lt_pairLSE {α : ℝ} (hα : 0 < α) (u v : ℝ) :
    max u v < pairLSE α u v := by
  have hcard : 1 < (Finset.univ : Finset Bool).card := by decide
  rw [← sup'_univ_bool_ite u v, pairLSE_def]
  exact sup'_lt_scaledLSE hcard hα _

/-- For `α > 0`, `pairLSE α u v ≤ max u v + Real.log 2 / α`. -/
theorem pairLSE_le_max_add_log_two_div {α : ℝ} (hα : 0 < α) (u v : ℝ) :
    pairLSE α u v ≤ max u v + Real.log 2 / α := by
  have h := scaledLSE_le_sup'_add Finset.univ_nonempty hα (fun b : Bool ↦ if b then u else v)
  rw [sup'_univ_bool_ite u v] at h
  simpa [pairLSE_def] using h

/-- For `α > 0`, the bias-corrected two-element LogSumExp satisfies
`pairLSE α u v - Real.log 2 / α ≤ max u v`. -/
theorem pairLSE_sub_log_two_div_le_max {α : ℝ} (hα : 0 < α) (u v : ℝ) :
    pairLSE α u v - Real.log 2 / α ≤ max u v :=
  sub_le_iff_le_add.mpr (pairLSE_le_max_add_log_two_div hα u v)

/-- For `α > 0`, the bias-corrected two-element LogSumExp is bounded below by
`max u v - Real.log 2 / α`. -/
theorem max_sub_log_two_div_le_pairLSE_sub_log_two_div {α : ℝ} (hα : 0 < α) (u v : ℝ) :
    max u v - Real.log 2 / α ≤ pairLSE α u v - Real.log 2 / α :=
  sub_le_sub_right (max_le_pairLSE hα u v) (Real.log 2 / α)

/-- For `α > 0`, `pairLSE (-α) u v ≤ min u v`. -/
theorem pairLSE_neg_le_min {α : ℝ} (hα : 0 < α) (u v : ℝ) :
    pairLSE (-α) u v ≤ min u v := by
  rw [← inf'_univ_bool_ite u v, pairLSE_def]
  exact scaledLSE_neg_le_inf' Finset.univ_nonempty hα _

/-- For `α > 0`, `pairLSE (-α) u v < min u v`. -/
theorem pairLSE_neg_lt_min {α : ℝ} (hα : 0 < α) (u v : ℝ) :
    pairLSE (-α) u v < min u v := by
  have hcard : 1 < (Finset.univ : Finset Bool).card := by decide
  rw [← inf'_univ_bool_ite u v, pairLSE_def]
  exact scaledLSE_neg_lt_inf' hcard hα _

/-- For `α > 0`, `min u v - Real.log 2 / α ≤ pairLSE (-α) u v`. -/
theorem min_sub_log_two_div_le_pairLSE_neg {α : ℝ} (hα : 0 < α) (u v : ℝ) :
    min u v - Real.log 2 / α ≤ pairLSE (-α) u v := by
  have h :=
    inf'_sub_log_card_div_le_scaledLSE_neg Finset.univ_nonempty hα
      (fun b : Bool ↦ if b then u else v)
  rw [inf'_univ_bool_ite u v] at h
  simpa [pairLSE_def] using h

/-- For `α > 0`, the bias-corrected two-element softmin satisfies
`min u v ≤ pairLSE (-α) u v + Real.log 2 / α`. -/
theorem min_le_pairLSE_neg_add_log_two_div {α : ℝ} (hα : 0 < α) (u v : ℝ) :
    min u v ≤ pairLSE (-α) u v + Real.log 2 / α :=
  sub_le_iff_le_add.mp (min_sub_log_two_div_le_pairLSE_neg hα u v)

/-- For `α > 0`, the bias-corrected two-element softmin is bounded above by
`min u v + Real.log 2 / α`. -/
theorem pairLSE_neg_add_log_two_div_le_min_add_log_two_div {α : ℝ} (hα : 0 < α) (u v : ℝ) :
    pairLSE (-α) u v + Real.log 2 / α ≤ min u v + Real.log 2 / α :=
  add_le_add_left (pairLSE_neg_le_min hα u v) (Real.log 2 / α)

/-- As `α → +∞`, `pairLSE α u v` converges to `max u v`. -/
theorem tendsto_pairLSE_atTop (u v : ℝ) :
    Filter.Tendsto (fun α : ℝ ↦ pairLSE α u v) Filter.atTop (nhds (max u v)) := by
  rw [← sup'_univ_bool_ite u v]
  exact tendsto_scaledLSE_atTop Finset.univ_nonempty (fun b : Bool ↦ if b then u else v)

/-- As `α → +∞`, `pairLSE (-α) u v` converges to `min u v`. -/
theorem tendsto_pairLSE_neg_atTop (u v : ℝ) :
    Filter.Tendsto (fun α : ℝ ↦ pairLSE (-α) u v) Filter.atTop (nhds (min u v)) := by
  rw [← inf'_univ_bool_ite u v]
  exact tendsto_scaledLSE_neg_atTop Finset.univ_nonempty (fun b : Bool ↦ if b then u else v)

/-- As `α → +∞`, the bias-corrected lower outer approximation
`pairLSE α u v - Real.log 2 / α` converges to `max u v`. -/
theorem tendsto_pairLSE_sub_log_two_div_atTop (u v : ℝ) :
    Filter.Tendsto (fun α : ℝ ↦ pairLSE α u v - Real.log 2 / α) Filter.atTop (nhds (max u v)) := by
  have hdiv0 :
      Filter.Tendsto (fun α : ℝ ↦ Real.log 2 / α) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  simpa only [sub_zero] using (tendsto_pairLSE_atTop u v).sub hdiv0

/-- As `α → +∞`, the bias-corrected upper outer approximation
`pairLSE (-α) u v + Real.log 2 / α` converges to `min u v`. -/
theorem tendsto_pairLSE_neg_add_log_two_div_atTop (u v : ℝ) :
    Filter.Tendsto (fun α : ℝ ↦ pairLSE (-α) u v + Real.log 2 / α) Filter.atTop
      (nhds (min u v)) := by
  have hdiv0 :
      Filter.Tendsto (fun α : ℝ ↦ Real.log 2 / α) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  simpa only [add_zero] using (tendsto_pairLSE_neg_atTop u v).add hdiv0

/-! ### Section 5: Bootstrap pivot confidence interval endpoints -/

/-- The lower bootstrap pivot confidence interval endpoint
$2\hat{\psi}_{L, n}(\alpha) - \hat{\psi}^*_{L, 1-\beta/2}(\alpha)$ from Section 5. -/
def bootstrapLowerEndpoint (psiHatL psiStarUpperQuantile : ℝ) : ℝ :=
  2 * psiHatL - psiStarUpperQuantile

/-- Definitional expansion of `bootstrapLowerEndpoint`. -/
lemma bootstrapLowerEndpoint_def (psiHatL psiStarUpperQuantile : ℝ) :
    bootstrapLowerEndpoint psiHatL psiStarUpperQuantile = 2 * psiHatL - psiStarUpperQuantile := by
  rfl

/-- The upper bootstrap pivot confidence interval endpoint
$2\hat{\psi}_{U, n}(\alpha) - \hat{\psi}^*_{U, \beta/2}(\alpha)$ from Section 5. -/
def bootstrapUpperEndpoint (psiHatU psiStarLowerQuantile : ℝ) : ℝ :=
  2 * psiHatU - psiStarLowerQuantile

/-- Definitional expansion of `bootstrapUpperEndpoint`. -/
lemma bootstrapUpperEndpoint_def (psiHatU psiStarLowerQuantile : ℝ) :
    bootstrapUpperEndpoint psiHatU psiStarLowerQuantile = 2 * psiHatU - psiStarLowerQuantile := by
  rfl

/-- The open bootstrap pivot confidence interval
$\big(2\hat{\psi}_{L, n}(\alpha) - \hat{\psi}^*_{L, 1-\beta/2}(\alpha),\;
2\hat{\psi}_{U, n}(\alpha) - \hat{\psi}^*_{U, \beta/2}(\alpha)\big)$
for the partially identified causal estimand in Section 5. -/
def bootstrapConfidenceInterval
    (psiHatL psiStarUpperQuantile psiHatU psiStarLowerQuantile : ℝ) : Set ℝ :=
  Set.Ioo
    (bootstrapLowerEndpoint psiHatL psiStarUpperQuantile)
    (bootstrapUpperEndpoint psiHatU psiStarLowerQuantile)

/-- Definitional expansion of `bootstrapConfidenceInterval`. -/
lemma bootstrapConfidenceInterval_def
    (psiHatL psiStarUpperQuantile psiHatU psiStarLowerQuantile : ℝ) :
    bootstrapConfidenceInterval psiHatL psiStarUpperQuantile psiHatU psiStarLowerQuantile =
      Set.Ioo
        (bootstrapLowerEndpoint psiHatL psiStarUpperQuantile)
        (bootstrapUpperEndpoint psiHatU psiStarLowerQuantile) := by
  rfl

/-- Characterization of membership in `bootstrapConfidenceInterval`. -/
@[simp, grind =]
lemma mem_bootstrapConfidenceInterval_iff
    {psiHatL psiStarUpperQuantile psiHatU psiStarLowerQuantile θ : ℝ} :
    θ ∈ bootstrapConfidenceInterval psiHatL psiStarUpperQuantile psiHatU psiStarLowerQuantile ↔
      2 * psiHatL - psiStarUpperQuantile < θ ∧ θ < 2 * psiHatU - psiStarLowerQuantile := by
  rfl

/-- Pivot reflection decomposition for the lower endpoint:
`2 * psiHatL - psiStarUpperQuantile = psiHatL - (psiStarUpperQuantile - psiHatL)`. -/
theorem bootstrapLowerEndpoint_eq_sub_error (psiHatL psiStarUpperQuantile : ℝ) :
    bootstrapLowerEndpoint psiHatL psiStarUpperQuantile =
      psiHatL - (psiStarUpperQuantile - psiHatL) := by
  rw [bootstrapLowerEndpoint_def]
  ring

/-- Pivot reflection decomposition for the upper endpoint:
`2 * psiHatU - psiStarLowerQuantile = psiHatU - (psiStarLowerQuantile - psiHatU)`. -/
theorem bootstrapUpperEndpoint_eq_sub_error (psiHatU psiStarLowerQuantile : ℝ) :
    bootstrapUpperEndpoint psiHatU psiStarLowerQuantile =
      psiHatU - (psiStarLowerQuantile - psiHatU) := by
  rw [bootstrapUpperEndpoint_def]
  ring

/-- Width identity for the bootstrap confidence interval endpoints: the difference between the
upper and lower endpoints decomposes into twice the estimated bound width plus the quantile
spread. -/
theorem bootstrapUpperEndpoint_sub_bootstrapLowerEndpoint
    (psiHatL psiStarUpperQuantile psiHatU psiStarLowerQuantile : ℝ) :
    bootstrapUpperEndpoint psiHatU psiStarLowerQuantile -
        bootstrapLowerEndpoint psiHatL psiStarUpperQuantile =
      2 * (psiHatU - psiHatL) + (psiStarUpperQuantile - psiStarLowerQuantile) := by
  rw [bootstrapUpperEndpoint_def, bootstrapLowerEndpoint_def]
  ring

/-- The bootstrap confidence interval is nonempty if and only if the lower pivot endpoint is
strictly below the upper pivot endpoint. -/
theorem bootstrapConfidenceInterval_nonempty_iff
    {psiHatL psiStarUpperQuantile psiHatU psiStarLowerQuantile : ℝ} :
    (bootstrapConfidenceInterval
      psiHatL psiStarUpperQuantile psiHatU psiStarLowerQuantile).Nonempty ↔
      bootstrapLowerEndpoint psiHatL psiStarUpperQuantile <
        bootstrapUpperEndpoint psiHatU psiStarLowerQuantile :=
  Set.nonempty_Ioo

/-- If a target parameter `θ` lies between the population smooth bounds `[psiL, psiU]` and the
bootstrap quantile deviations strictly bracket the sample estimation errors
`psiHatL - psiL < psiStarUpperQuantile - psiHatL` and
`psiStarLowerQuantile - psiHatU < psiHatU - psiU`, then `θ` belongs to
`bootstrapConfidenceInterval`. -/
theorem mem_bootstrapConfidenceInterval_of_bounds
    {psiL psiU θ psiHatL psiStarUpperQuantile psiHatU psiStarLowerQuantile : ℝ}
    (hθL : psiL ≤ θ) (hθU : θ ≤ psiU)
    (hL : psiHatL - psiL < psiStarUpperQuantile - psiHatL)
    (hU : psiStarLowerQuantile - psiHatU < psiHatU - psiU) :
    θ ∈ bootstrapConfidenceInterval psiHatL psiStarUpperQuantile psiHatU psiStarLowerQuantile := by
  rw [mem_bootstrapConfidenceInterval_iff]
  constructor <;> linarith

/-! ### Section 6: Multinomial logit / softmax data-generating process kernels -/

/-- Two-covariate linear logit predictor $\beta_0 + \beta_1 u + \beta_2 x$ used for the proxy
conditional distributions $p(W \mid U, X)$ and $p(Z \mid U, X)$ in Section 6. -/
def logitLinearScore (β₀ β₁ β₂ u x : ℝ) : ℝ :=
  β₀ + β₁ * u + β₂ * x

/-- Definitional expansion of `logitLinearScore`. -/
lemma logitLinearScore_def (β₀ β₁ β₂ u x : ℝ) :
    logitLinearScore β₀ β₁ β₂ u x = β₀ + β₁ * u + β₂ * x := by
  rfl

/-- Three-covariate linear logit predictor $\beta_0 + \beta_1 u + \beta_2 x + \beta_3 z$ used for
the treatment conditional distribution $p(A \mid U, X, Z)$ in Section 6. -/
def logitLinearScore3 (β₀ β₁ β₂ β₃ u x z : ℝ) : ℝ :=
  β₀ + β₁ * u + β₂ * x + β₃ * z

/-- Definitional expansion of `logitLinearScore3`. -/
lemma logitLinearScore3_def (β₀ β₁ β₂ β₃ u x z : ℝ) :
    logitLinearScore3 β₀ β₁ β₂ β₃ u x z = β₀ + β₁ * u + β₂ * x + β₃ * z := by
  rfl

/-- Four-covariate linear logit predictor
$\beta_0 + \beta_1 u + \beta_2 x + \beta_3 w + \beta_4 a$ used for the outcome conditional
distribution $p(Y \mid U, X, W, A)$ in Section 6. -/
def logitLinearScore4 (β₀ β₁ β₂ β₃ β₄ u x w a : ℝ) : ℝ :=
  β₀ + β₁ * u + β₂ * x + β₃ * w + β₄ * a

/-- Definitional expansion of `logitLinearScore4`. -/
lemma logitLinearScore4_def (β₀ β₁ β₂ β₃ β₄ u x w a : ℝ) :
    logitLinearScore4 β₀ β₁ β₂ β₃ β₄ u x w a = β₀ + β₁ * u + β₂ * x + β₃ * w + β₄ * a := by
  rfl

/-- Difference of `logitLinearScore` across two latent confounder values `u₁, u₂` at fixed `x`. -/
theorem logitLinearScore_sub_logitLinearScore_left (β₀ β₁ β₂ u₁ u₂ x : ℝ) :
    logitLinearScore β₀ β₁ β₂ u₁ x - logitLinearScore β₀ β₁ β₂ u₂ x = β₁ * (u₁ - u₂) := by
  rw [logitLinearScore_def, logitLinearScore_def]
  ring

/-- Non-zero latent confounder coefficient `β₁ ≠ 0` (the proxy relevance requirement in Section 6)
ensures distinct linear scores for distinct latent states `u₁ ≠ u₂`. -/
theorem logitLinearScore_ne_of_ne {β₀ β₁ β₂ u₁ u₂ x : ℝ} (hβ₁ : β₁ ≠ 0) (hu : u₁ ≠ u₂) :
    logitLinearScore β₀ β₁ β₂ u₁ x ≠ logitLinearScore β₀ β₁ β₂ u₂ x := by
  intro heq
  have hsub : logitLinearScore β₀ β₁ β₂ u₁ x - logitLinearScore β₀ β₁ β₂ u₂ x = 0 :=
    sub_eq_zero.mpr heq
  rw [logitLinearScore_sub_logitLinearScore_left] at hsub
  exact mul_ne_zero hβ₁ (sub_ne_zero.mpr hu) hsub

/-- The multinomial logit (softmax) conditional probability kernel
$p(A = a) = \frac{\exp(\mathrm{score}(a))}{\sum_{b \in \mathcal{A}} \exp(\mathrm{score}(b))}$
over a finite categorical support `α`. -/
noncomputable def logitCondKernel {α : Type*} [Fintype α] (score : α → ℝ) (a : α) : ℝ :=
  (Finset.univ : Finset α).softmax score a

/-- Definitional expansion of `logitCondKernel` in terms of `Finset.softmax`. -/
lemma logitCondKernel_def {α : Type*} [Fintype α] (score : α → ℝ) (a : α) :
    logitCondKernel score a = (Finset.univ : Finset α).softmax score a := by
  rfl

/-- Explicit exponential-ratio expansion of `logitCondKernel`. -/
lemma logitCondKernel_eq_exp_div_sum_exp {α : Type*} [Fintype α] (score : α → ℝ) (a : α) :
    logitCondKernel score a = Real.exp (score a) / ∑ b : α, Real.exp (score b) := by
  rfl

/-- Multinomial logit conditional probabilities are always nonnegative. -/
theorem logitCondKernel_nonneg {α : Type*} [Fintype α] (score : α → ℝ) (a : α) :
    0 ≤ logitCondKernel score a :=
  (Finset.univ : Finset α).softmax_nonneg score a

/-- On a nonempty finite categorical space `α`, every multinomial logit conditional probability is
strictly positive (`0 < logitCondKernel score a`), automatically satisfying overlap / positivity. -/
theorem logitCondKernel_pos {α : Type*} [Fintype α] [Nonempty α] (score : α → ℝ) (a : α) :
    0 < logitCondKernel score a :=
  (Finset.univ : Finset α).softmax_pos Finset.univ_nonempty score a

/-- Every multinomial logit conditional probability is at most `1`. -/
theorem logitCondKernel_le_one {α : Type*} [Fintype α] (score : α → ℝ) (a : α) :
    logitCondKernel score a ≤ 1 :=
  (Finset.univ : Finset α).softmax_le_one score (Finset.mem_univ a)

/-- Multinomial logit conditional probabilities sum to `1` over any nonempty finite categorical
support `α`. -/
@[simp, grind =]
theorem sum_logitCondKernel {α : Type*} [Fintype α] [Nonempty α] (score : α → ℝ) :
    ∑ a : α, logitCondKernel score a = 1 :=
  (Finset.univ : Finset α).sum_softmax Finset.univ_nonempty score

/-- `logitCondKernel score` forms a valid probability simplex weight vector on `Finset.univ`. -/
theorem isSimplexWeightOn_univ_logitCondKernel {α : Type*} [Fintype α] [Nonempty α]
    (score : α → ℝ) :
    (Finset.univ : Finset α).IsSimplexWeightOn (logitCondKernel score) :=
  (Finset.univ : Finset α).isSimplexWeightOn_softmax Finset.univ_nonempty score

/-- Invariance of `logitCondKernel` under adding a state-independent constant `c` to the score. -/
@[simp]
theorem logitCondKernel_add_const {α : Type*} [Fintype α] (score : α → ℝ) (c : ℝ) :
    logitCondKernel (fun a ↦ score a + c) = logitCondKernel score :=
  (Finset.univ : Finset α).softmax_add_const score c

/-- The ratio of two multinomial logit conditional probabilities under the same score vector
equals the exponential score difference $\exp(\mathrm{score}(a_1) - \mathrm{score}(a_2))$. -/
theorem logitCondKernel_div_logitCondKernel_same {α : Type*} [Fintype α] [Nonempty α]
    (score : α → ℝ) (a₁ a₂ : α) :
    logitCondKernel score a₁ / logitCondKernel score a₂ = Real.exp (score a₁ - score a₂) := by
  have hsum : (∑ b : α, Real.exp (score b)) ≠ 0 :=
    ((Finset.univ : Finset α).sum_exp_pos Finset.univ_nonempty score).ne'
  rw [logitCondKernel_eq_exp_div_sum_exp, logitCondKernel_eq_exp_div_sum_exp,
    div_div_div_cancel_right₀ hsum, ← Real.exp_sub]

/-- For any two score vectors `score₁, score₂` on a nonempty finite space `α`, the likelihood ratio
`logitCondKernel score₁ a / logitCondKernel score₂ a` is strictly positive. -/
theorem logitCondKernel_div_pos {α : Type*} [Fintype α] [Nonempty α]
    (score₁ score₂ : α → ℝ) (a : α) :
    0 < logitCondKernel score₁ a / logitCondKernel score₂ a :=
  div_pos (logitCondKernel_pos score₁ a) (logitCondKernel_pos score₂ a)

end
end Papers.arxiv_2304_04374
