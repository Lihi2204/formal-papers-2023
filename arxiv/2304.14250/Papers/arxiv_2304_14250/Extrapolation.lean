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

public import Papers.arxiv_2304_14250.RubioAlgorithms

import Mathlib.Analysis.MeanInequalities

/-!
# Discrete Quantitative Rubio de Francia Extrapolation Theorems

This file establishes the quantitative downward, upward, and full-range discrete Rubio de Francia
extrapolation theorems on `ℕ+` ($\mathbb{Z}_+$), together with operator extrapolation, in Lean with
standard axioms:

1. **Explicit extrapolation constants**: `extrapolationNormConstDown`, `extrapolationNormConstUp`,
   `extrapolationNormConst`, and `extrapolationPowerConst`, with nonnegativity and power identities.
2. **Downward norm extrapolation ($1 < p < p_0$)**: quantitative $\ell_p(w)$ norm bounds via
   `rubioAlgo` and reverse factorization (`weightedLpENorm_le_extrapolationNormConstDown`,
   `weightedLpNorm_le_extrapolationNormConstDown`).
3. **Upward norm extrapolation ($1 \le p_0 < p$)**: quantitative $\ell_p(w)$ norm bounds via
   $\ell_p(w)$ duality, `dualRubioAlgo`, and dual reverse factorization
   (`weightedLpENorm_le_extrapolationNormConstUp_of_one_le`,
   `weightedLpENorm_le_extrapolationNormConstUp`, `weightedLpNorm_le_extrapolationNormConstUp`).
4. **Full-range sequence-pair extrapolation ($1 \le p_0$, $1 < p$)**: norm and $p$-th power-sum
   extrapolation across $1 < p < \infty$ (`weightedLpENorm_le_extrapolationNormConst`,
   `weightedPowerSum_le_extrapolationPowerConst`, `tsum_weighted_rpow_le_extrapolationPowerConst`).
5. **Operator extrapolation**: quantitative weighted bounds for arbitrary operators
   $T : (\mathbb{Z}_+ \to \mathbb{R}) \to (\mathbb{Z}_+ \to \mathbb{R})$ without linearity or
   sublinearity hypotheses (`operator_weightedPowerSum_le_extrapolationPowerConst`,
   `operator_tsum_rpow_le_extrapolationPowerConst`,
   `operator_weightedLpENorm_le_extrapolationNormConst`,
   `operator_weightedLpNorm_le_extrapolationNormConst`).

Rescaled $\mathcal{A}_{p/r}$ and full $\mathcal{A}_\infty$ corollaries, source-errata
counterexamples, and operator benchmarks are established in
`Papers/arxiv-2304.14250/Applications.lean`.

## Main declarations

- `Papers.«arxiv-2304.14250».extrapolationNormConstDown`,
  `Papers.«arxiv-2304.14250».extrapolationNormConstUp`,
  `Papers.«arxiv-2304.14250».extrapolationNormConst`,
  `Papers.«arxiv-2304.14250».extrapolationPowerConst`
- `Papers.«arxiv-2304.14250».weightedLpENorm_le_extrapolationNormConstDown`,
  `Papers.«arxiv-2304.14250».weightedLpENorm_le_extrapolationNormConstUp_of_one_le`,
  `Papers.«arxiv-2304.14250».weightedLpENorm_le_extrapolationNormConst`,
  `Papers.«arxiv-2304.14250».weightedPowerSum_le_extrapolationPowerConst`,
  `Papers.«arxiv-2304.14250».tsum_weighted_rpow_le_extrapolationPowerConst`
- `Papers.«arxiv-2304.14250».operator_weightedPowerSum_le_extrapolationPowerConst`,
  `Papers.«arxiv-2304.14250».operator_tsum_rpow_le_extrapolationPowerConst`,
  `Papers.«arxiv-2304.14250».operator_weightedLpENorm_le_extrapolationNormConst`,
  `Papers.«arxiv-2304.14250».operator_weightedLpNorm_le_extrapolationNormConst`

## Source correspondence

- Section 3 (`main.tex`, lines 1030–1546): Theorem 3.1
  (`\label{T1}`), Theorem 3.2 (`\label{T2}`), Theorem 3.3 (`\label{T3}`), and Theorem 3.4.

## Statement notes

- Theorem 3.3 (`main.tex`, lines 1467–1497): (i) the endpoint $p = 1$ fails when $p_0 > 1$ because
  $\mathcal{M}\delta_1 \notin \ell_1(1)$, so full-range extrapolation requires $1 < p < \infty$;
  (ii) when passing from $p_0$-th power sums to $p$-th power sums, the initial bound $\varphi_{p_0}$
  corresponds to norm bound $\varphi_{p_0}^{1/p_0}$ and the extrapolated power-sum constant raises
  the norm constant to the $p$-th power (`extrapolationPowerConst`), whereas the un-exponentiated
  norm constants fail for both $p > p_0$ and $p < p_0$.
- Theorem 3.4 (`main.tex`, lines 1512–1517): the printed conclusion retains exponent $p_0$ in
  $\sum |\mathcal{T}f(k)|^{p_0} w(k) \le \varphi_p \sum |f(k)|^{p_0} w(k)$ for
  $w \in \mathcal{A}_p$, which fails and is repaired to exponent $p$ with
  `extrapolationPowerConst`. Formal counterexamples are proved in
  `Papers/arxiv-2304.14250/Applications.lean`.
-/

@[expose] public section

open scoped ENNReal

namespace Papers.arxiv_2304_14250

/-! ### Section 1: Explicit extrapolation constants -/

/-- Downward $\ell_p(w)$ norm extrapolation constant
$2^{(p_0 - p)/p_0} \varphi((2 \|\mathcal{M}\|_{\ell_p(w)})^{p_0 - p} [w]_{\mathcal{A}_p})$ for
$1 < p < p_0$. -/
noncomputable def extrapolationNormConstDown (p₀ p : ℝ) (φ : ℝ → ℝ) (w : ℕ+ → ℝ) : ℝ :=
  (2 : ℝ) ^ ((p₀ - p) / p₀) *
    φ ((2 * prefixMaximalOpNorm p w) ^ (p₀ - p) * prefixApNorm p w)

/-- Definitional unfolding of `extrapolationNormConstDown`. -/
theorem extrapolationNormConstDown_def (p₀ p : ℝ) (φ : ℝ → ℝ) (w : ℕ+ → ℝ) :
    extrapolationNormConstDown p₀ p φ w =
      (2 : ℝ) ^ ((p₀ - p) / p₀) *
        φ ((2 * prefixMaximalOpNorm p w) ^ (p₀ - p) * prefixApNorm p w) := rfl

private theorem one_le_arg_down {p₀ p : ℝ} (hp : 1 < p) (hp₀ : p < p₀) {w : ℕ+ → ℝ}
    (hw : IsPrefixAp p w) :
    1 ≤ (2 * prefixMaximalOpNorm p w) ^ (p₀ - p) * prefixApNorm p w := by
  have hop1 : 1 ≤ prefixMaximalOpNorm p w :=
    one_le_prefixMaximalOpNorm (zero_lt_one.trans hp) hw.isPositiveWeight
      (hw.prefixMaximalOpENorm_lt_top hp)
  exact one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow (by linarith) (sub_pos.mpr hp₀).le) hw.one_le_norm

/-- Nonnegativity of `extrapolationNormConstDown` when `φ` is nonnegative on `[1, ∞)`,
`1 < p < p₀`, and `IsPrefixAp p w`. -/
theorem extrapolationNormConstDown_nonneg {p₀ p : ℝ} (hp : 1 < p) (hp₀ : p < p₀) {φ : ℝ → ℝ}
    (hφ_nn : ∀ x, 1 ≤ x → 0 ≤ φ x) {w : ℕ+ → ℝ} (hw : IsPrefixAp p w) :
    0 ≤ extrapolationNormConstDown p₀ p φ w :=
  mul_nonneg (Real.rpow_nonneg two_pos.le _) (hφ_nn _ (one_le_arg_down hp hp₀ hw))

/-- Upward $\ell_p(w)$ norm extrapolation constant
$2^{(p - p_0)/((p - 1) p_0)} \varphi((2 \|\mathcal{M}\|_{\ell_{p'}(w^{1-p'})})^{(p - p_0)/(p - 1)}
[w]_{\mathcal{A}_p}^{(p_0 - 1)/(p - 1)})$ for $1 \le p_0 < p$ and $p' = p / (p - 1)$. -/
noncomputable def extrapolationNormConstUp (p₀ p : ℝ) (φ : ℝ → ℝ) (w : ℕ+ → ℝ) : ℝ :=
  (2 : ℝ) ^ ((p - p₀) / ((p - 1) * p₀)) *
    φ ((2 * prefixMaximalOpNorm (p / (p - 1)) (fun k ↦ (w k) ^ (1 - p / (p - 1)))) ^
        ((p - p₀) / (p - 1)) *
      (prefixApNorm p w) ^ ((p₀ - 1) / (p - 1)))

/-- Definitional unfolding of `extrapolationNormConstUp`. -/
theorem extrapolationNormConstUp_def (p₀ p : ℝ) (φ : ℝ → ℝ) (w : ℕ+ → ℝ) :
    extrapolationNormConstUp p₀ p φ w =
      (2 : ℝ) ^ ((p - p₀) / ((p - 1) * p₀)) *
        φ ((2 * prefixMaximalOpNorm (p / (p - 1)) (fun k ↦ (w k) ^ (1 - p / (p - 1)))) ^
            ((p - p₀) / (p - 1)) *
          (prefixApNorm p w) ^ ((p₀ - 1) / (p - 1))) := rfl

private theorem one_le_arg_up {p₀ p : ℝ} (hp₀ : 1 ≤ p₀) (hp : p₀ < p) {w : ℕ+ → ℝ}
    (hw : IsPrefixAp p w) :
    1 ≤ (2 * prefixMaximalOpNorm (p / (p - 1)) (fun k ↦ (w k) ^ (1 - p / (p - 1)))) ^
          ((p - p₀) / (p - 1)) *
        (prefixApNorm p w) ^ ((p₀ - 1) / (p - 1)) := by
  have hp_gt : 1 < p := lt_of_le_of_lt hp₀ hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp_gt
  have hop1 : 1 ≤ prefixMaximalOpNorm (p / (p - 1)) (fun k ↦ (w k) ^ (1 - p / (p - 1))) := by
    rw [← dualPrefixMaximalOpNorm_eq hw.isPositiveWeight]
    exact one_le_dualPrefixMaximalOpNorm hp_gt hw
  exact one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow (by linarith) (div_nonneg (sub_pos.mpr hp).le hp1.le))
    (Real.one_le_rpow hw.one_le_norm (div_nonneg (sub_nonneg.mpr hp₀) hp1.le))

/-- Nonnegativity of `extrapolationNormConstUp` when `φ` is nonnegative on `[1, ∞)`,
`1 ≤ p₀ < p`, and `IsPrefixAp p w`. -/
theorem extrapolationNormConstUp_nonneg {p₀ p : ℝ} (hp₀ : 1 ≤ p₀) (hp : p₀ < p) {φ : ℝ → ℝ}
    (hφ_nn : ∀ x, 1 ≤ x → 0 ≤ φ x) {w : ℕ+ → ℝ} (hw : IsPrefixAp p w) :
    0 ≤ extrapolationNormConstUp p₀ p φ w :=
  mul_nonneg (Real.rpow_nonneg two_pos.le _) (hφ_nn _ (one_le_arg_up hp₀ hp hw))

/-- Unified full-range $\ell_p(w)$ norm extrapolation constant across $p < p_0$, $p = p_0$, and
$p > p_0$. -/
noncomputable def extrapolationNormConst (p₀ p : ℝ) (φ : ℝ → ℝ) (w : ℕ+ → ℝ) : ℝ :=
  if p < p₀ then extrapolationNormConstDown p₀ p φ w
  else if p = p₀ then φ (prefixApNorm p w)
  else extrapolationNormConstUp p₀ p φ w

/-- Definitional unfolding of `extrapolationNormConst`. -/
theorem extrapolationNormConst_def (p₀ p : ℝ) (φ : ℝ → ℝ) (w : ℕ+ → ℝ) :
    extrapolationNormConst p₀ p φ w =
      if p < p₀ then extrapolationNormConstDown p₀ p φ w
      else if p = p₀ then φ (prefixApNorm p w)
      else extrapolationNormConstUp p₀ p φ w := rfl

/-- Evaluation of `extrapolationNormConst` in the downward regime `p < p₀`. -/
theorem extrapolationNormConst_of_lt {p₀ p : ℝ} (h : p < p₀) (φ : ℝ → ℝ) (w : ℕ+ → ℝ) :
    extrapolationNormConst p₀ p φ w = extrapolationNormConstDown p₀ p φ w := by
  simp [extrapolationNormConst, h]

/-- Evaluation of `extrapolationNormConst` at `p = p₀`. -/
theorem extrapolationNormConst_of_eq {p₀ p : ℝ} (h : p = p₀) (φ : ℝ → ℝ) (w : ℕ+ → ℝ) :
    extrapolationNormConst p₀ p φ w = φ (prefixApNorm p w) := by
  subst h; simp [extrapolationNormConst]

/-- Evaluation of `extrapolationNormConst` in the upward regime `p₀ < p`. -/
theorem extrapolationNormConst_of_gt {p₀ p : ℝ} (h : p₀ < p) (φ : ℝ → ℝ) (w : ℕ+ → ℝ) :
    extrapolationNormConst p₀ p φ w = extrapolationNormConstUp p₀ p φ w := by
  rw [extrapolationNormConst_def]; split_ifs <;> [linarith; linarith; rfl]

/-- Nonnegativity of `extrapolationNormConst` for `1 ≤ p₀`, `1 < p`, `φ ≥ 0` on `[1, ∞)`, and
`IsPrefixAp p w`. -/
theorem extrapolationNormConst_nonneg {p₀ p : ℝ} (hp₀ : 1 ≤ p₀) (hp : 1 < p) {φ : ℝ → ℝ}
    (hφ_nn : ∀ x, 1 ≤ x → 0 ≤ φ x) {w : ℕ+ → ℝ} (hw : IsPrefixAp p w) :
    0 ≤ extrapolationNormConst p₀ p φ w := by
  rcases lt_trichotomy p p₀ with hlt | heq | hgt
  · rw [extrapolationNormConst_of_lt hlt]; exact extrapolationNormConstDown_nonneg hp hlt hφ_nn hw
  · rw [extrapolationNormConst_of_eq heq]; exact hφ_nn _ hw.one_le_norm
  · rw [extrapolationNormConst_of_gt hgt]; exact extrapolationNormConstUp_nonneg hp₀ hgt hφ_nn hw

/-- Unified full-range weighted $p$-th power-sum extrapolation constant obtained by applying
norm-level extrapolation to $x \mapsto \varphi(x)^{1/p_0}$ and raising to the $p$-th power. -/
noncomputable def extrapolationPowerConst (p₀ p : ℝ) (φ : ℝ → ℝ) (w : ℕ+ → ℝ) : ℝ :=
  if p < p₀ then (extrapolationNormConstDown p₀ p (fun x ↦ (φ x) ^ (1 / p₀)) w) ^ p
  else if p = p₀ then φ (prefixApNorm p w)
  else (extrapolationNormConstUp p₀ p (fun x ↦ (φ x) ^ (1 / p₀)) w) ^ p

/-- Definitional unfolding of `extrapolationPowerConst`. -/
theorem extrapolationPowerConst_def (p₀ p : ℝ) (φ : ℝ → ℝ) (w : ℕ+ → ℝ) :
    extrapolationPowerConst p₀ p φ w =
      if p < p₀ then (extrapolationNormConstDown p₀ p (fun x ↦ (φ x) ^ (1 / p₀)) w) ^ p
      else if p = p₀ then φ (prefixApNorm p w)
      else (extrapolationNormConstUp p₀ p (fun x ↦ (φ x) ^ (1 / p₀)) w) ^ p := rfl

/-- Evaluation of `extrapolationPowerConst` in the downward regime `p < p₀`. -/
theorem extrapolationPowerConst_of_lt {p₀ p : ℝ} (h : p < p₀) (φ : ℝ → ℝ) (w : ℕ+ → ℝ) :
    extrapolationPowerConst p₀ p φ w =
      (extrapolationNormConstDown p₀ p (fun x ↦ (φ x) ^ (1 / p₀)) w) ^ p := by
  simp [extrapolationPowerConst, h]

/-- Evaluation of `extrapolationPowerConst` at `p = p₀`. -/
theorem extrapolationPowerConst_of_eq {p₀ p : ℝ} (h : p = p₀) (φ : ℝ → ℝ) (w : ℕ+ → ℝ) :
    extrapolationPowerConst p₀ p φ w = φ (prefixApNorm p w) := by
  subst h; simp [extrapolationPowerConst]

/-- Evaluation of `extrapolationPowerConst` in the upward regime `p₀ < p`. -/
theorem extrapolationPowerConst_of_gt {p₀ p : ℝ} (h : p₀ < p) (φ : ℝ → ℝ) (w : ℕ+ → ℝ) :
    extrapolationPowerConst p₀ p φ w =
      (extrapolationNormConstUp p₀ p (fun x ↦ (φ x) ^ (1 / p₀)) w) ^ p := by
  rw [extrapolationPowerConst_def]; split_ifs <;> [linarith; linarith; rfl]

/-- Exact relation expressing `extrapolationPowerConst` as the $p$-th power of
`extrapolationNormConst` applied to `x ↦ (φ x) ^ (1 / p₀)`. -/
theorem extrapolationPowerConst_eq_rpow {p₀ p : ℝ} (hp₀ : 0 < p₀) {φ : ℝ → ℝ}
    (hφ_nn : ∀ x, 1 ≤ x → 0 ≤ φ x) {w : ℕ+ → ℝ} (hw : IsPrefixAp p w) :
    extrapolationPowerConst p₀ p φ w =
      (extrapolationNormConst p₀ p (fun x ↦ (φ x) ^ (1 / p₀)) w) ^ p := by
  rcases lt_trichotomy p p₀ with hlt | rfl | hgt
  · rw [extrapolationPowerConst_of_lt hlt, extrapolationNormConst_of_lt hlt]
  · rw [extrapolationPowerConst_of_eq rfl, extrapolationNormConst_of_eq rfl,
      ← Real.rpow_mul (hφ_nn _ hw.one_le_norm), one_div_mul_cancel hp₀.ne', Real.rpow_one]
  · rw [extrapolationPowerConst_of_gt hgt, extrapolationNormConst_of_gt hgt]

/-- Nonnegativity of `extrapolationPowerConst` for `1 ≤ p₀`, `1 < p`, `φ ≥ 0` on `[1, ∞)`, and
`IsPrefixAp p w`. -/
theorem extrapolationPowerConst_nonneg {p₀ p : ℝ} (hp₀ : 1 ≤ p₀) (hp : 1 < p) {φ : ℝ → ℝ}
    (hφ_nn : ∀ x, 1 ≤ x → 0 ≤ φ x) {w : ℕ+ → ℝ} (hw : IsPrefixAp p w) :
    0 ≤ extrapolationPowerConst p₀ p φ w := by
  rw [extrapolationPowerConst_eq_rpow (lt_of_lt_of_le zero_lt_one hp₀) hφ_nn hw]
  exact Real.rpow_nonneg
    (extrapolationNormConst_nonneg hp₀ hp (fun x hx ↦ Real.rpow_nonneg (hφ_nn x hx) _) hw) p

/-! ### Section 2: Downward norm extrapolation ($1 < p < p_0$) -/

/-- Quantitative downward discrete Rubio de Francia extrapolation in `ℝ≥0∞`: if nonnegative
sequences `f, g` satisfy $\|f\|_{\ell_{p_0}(w_0)} \le \varphi([w_0]_{\mathcal{A}_{p_0}})
\|g\|_{\ell_{p_0}(w_0)}$ for all $w_0 \in \mathcal{A}_{p_0}$, then for every $1 < p < p_0$ and
$w \in \mathcal{A}_p$, $\|f\|_{\ell_p(w)} \le \text{extrapolationNormConstDown} \cdot
\|g\|_{\ell_p(w)}$. -/
theorem weightedLpENorm_le_extrapolationNormConstDown {p₀ p : ℝ} (hp : 1 < p) (hp₀ : p < p₀)
    {φ : ℝ → ℝ} (hφ_nn : ∀ x, 1 ≤ x → 0 ≤ φ x) (hφ_mono : MonotoneOn φ (Set.Ici 1))
    {f g : ℕ+ → ℝ} (hf : ∀ k, 0 ≤ f k) (hg : ∀ k, 0 ≤ g k)
    (hinit : ∀ w₀ : ℕ+ → ℝ, IsPrefixAp p₀ w₀ →
      weightedLpENorm p₀ w₀ f ≤ ENNReal.ofReal (φ (prefixApNorm p₀ w₀)) * weightedLpENorm p₀ w₀ g)
    {w : ℕ+ → ℝ} (hw : IsPrefixAp p w) :
    weightedLpENorm p w f ≤
      ENNReal.ofReal (extrapolationNormConstDown p₀ p φ w) * weightedLpENorm p w g := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp₀_gt : 1 < p₀ := hp.trans hp₀
  have hp₀_pos : 0 < p₀ := zero_lt_one.trans hp₀_gt
  have hp₀p : 0 < p₀ - p := sub_pos.mpr hp₀
  have hw_const : IsPrefixAp p₀ (fun _ ↦ 1) := isPrefixAp_const hp₀_gt.le one_pos
  by_cases hg0 : g = 0
  · have h1 := hinit (fun _ ↦ 1) hw_const
    rw [hg0, weightedLpENorm_zero hp₀_pos, mul_zero, nonpos_iff_eq_zero,
      weightedLpENorm_eq_zero_iff hp₀_pos (isPositiveWeight_const one_pos)] at h1
    rw [h1, weightedLpENorm_zero hp_pos]; exact zero_le
  have hC_nn : 0 ≤ extrapolationNormConstDown p₀ p φ w :=
    extrapolationNormConstDown_nonneg hp hp₀ hφ_nn hw
  rcases hC_nn.eq_or_lt with hC0 | hC_pos
  · have hA1 := one_le_arg_down hp hp₀ hw
    have hmul0 := hC0.symm
    rw [extrapolationNormConstDown_def, mul_eq_zero] at hmul0
    have hφA0 := hmul0.resolve_left (Real.rpow_pos_of_pos two_pos _).ne'
    have hφ1_zero : φ 1 = 0 := le_antisymm
      (hφA0 ▸ hφ_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hA1) hA1) (hφ_nn 1 le_rfl)
    have h1 := hinit (fun _ ↦ 1) hw_const
    rw [prefixApNorm_const hp₀_gt.le one_pos, hφ1_zero, ENNReal.ofReal_zero, zero_mul,
      nonpos_iff_eq_zero, weightedLpENorm_eq_zero_iff hp₀_pos (isPositiveWeight_const one_pos)]
      at h1
    rw [h1, weightedLpENorm_zero hp_pos]; exact zero_le
  by_cases hg_lp : MemWeightedLp p w g
  · let G : ℝ := weightedLpNorm p w g
    have hG_pos : 0 < G := weightedLpNorm_pos_of_ne_zero hp_pos hw.isPositiveWeight hg_lp hg0
    let h : ℕ+ → ℝ := G⁻¹ • g
    have hh_nn : ∀ k, 0 ≤ h k := fun k ↦ mul_nonneg (inv_nonneg.mpr hG_pos.le) (hg k)
    have hh_pos : ∃ m : ℕ+, 0 < h m := by
      obtain ⟨m, hm⟩ := Function.ne_iff.mp hg0
      exact ⟨m, mul_pos (inv_pos.mpr hG_pos) (lt_of_le_of_ne (hg m) (Ne.symm hm))⟩
    have hh_lp : MemWeightedLp p w h := hg_lp.smul hp_pos G⁻¹
    have hh_norm : weightedLpNorm p w h = 1 := by
      rw [weightedLpNorm_smul hp_pos, abs_of_pos (inv_pos.mpr hG_pos), inv_mul_cancel₀ hG_pos.ne']
    let Nh : ℕ+ → ℝ := rubioAlgo p w h
    have hNh_pos : IsPositiveWeight Nh :=
      isPositiveWeight_rubioAlgo_of_exists_pos hp hw hh_nn hh_pos hh_lp
    have hNh_lp : MemWeightedLp p w Nh := hh_lp.rubioAlgo hp hw hh_nn
    have hNh_norm_le : weightedLpENorm p w Nh ≤ ENNReal.ofReal 2 := by
      rw [← ofReal_weightedLpNorm hNh_lp]
      refine ENNReal.ofReal_le_ofReal ?_
      have hb := weightedLpNorm_rubioAlgo_le hp hw hh_nn hh_lp
      rwa [hh_norm, mul_one] at hb
    let w₀ : ℕ+ → ℝ := fun k ↦ w k * (Nh k) ^ (-(p₀ - p))
    have hw₀ : IsPrefixAp p₀ w₀ :=
      isPrefixAp_mul_rubioAlgo_rpow_neg_of_exists_pos hp hp₀ hw hh_nn hh_pos hh_lp
    have hw₀_norm : prefixApNorm p₀ w₀ ≤
        (2 * prefixMaximalOpNorm p w) ^ (p₀ - p) * prefixApNorm p w := by
      have h1 := prefixApNorm_mul_rubioAlgo_rpow_neg_le_of_exists_pos hp hp₀ hw hh_nn hh_pos hh_lp
      have h2 := prefixA1Norm_rubioAlgo_le_of_exists_pos hp hw hh_nn hh_pos hh_lp
      have hA1_nn : 0 ≤ prefixA1Norm Nh :=
        zero_le_one.trans (isPrefixA1_rubioAlgo_of_exists_pos hp hw hh_nn hh_pos hh_lp).one_le_norm
      exact h1.trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hA1_nn h2 hp₀p.le) (zero_le_one.trans hw.one_le_norm))
    have hφ_le := hφ_mono (Set.mem_Ici.mpr hw₀.one_le_norm)
      (Set.mem_Ici.mpr (one_le_arg_down hp hp₀ hw)) hw₀_norm
    let γ : ℝ := p₀ / p
    let ν : ℝ := p₀ / (p₀ - p)
    have hγν : γ.HolderConjugate ν :=
      ⟨by dsimp [γ, ν]; field_simp [hp_pos.ne', hp₀_pos.ne', hp₀p.ne']; ring,
        div_pos hp₀_pos hp_pos, div_pos hp₀_pos hp₀p⟩
    let F : ℕ+ → ℝ := fun k ↦ (f k) ^ p * (Nh k) ^ (-((p₀ - p) * p / p₀))
    let H : ℕ+ → ℝ := fun k ↦ (Nh k) ^ ((p₀ - p) * p / p₀)
    have hf_hold : weightedLpENorm p w f ≤
        weightedLpENorm p₀ w₀ f * ENNReal.ofReal ((2 : ℝ) ^ ((p₀ - p) / p₀)) := by
      have hlhs_eq : weightedPowerSum p w f = ∑' k : ℕ+, ENNReal.ofReal (w k * |F k| * |H k|) := by
        rw [weightedPowerSum_def]; refine tsum_congr fun k ↦ ?_; congr 1
        dsimp [F, H]
        rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (hf k) _)
            (Real.rpow_nonneg (hNh_pos.nonneg k) _)),
          abs_of_nonneg (Real.rpow_nonneg (hNh_pos.nonneg k) _), abs_of_nonneg (hf k),
          mul_assoc, mul_assoc, ← Real.rpow_add (hNh_pos.pos k), neg_add_cancel,
          Real.rpow_zero, mul_one]
      have hF_eq : weightedPowerSum γ w F = weightedPowerSum p₀ w₀ f :=
        weightedPowerSum_congr fun k ↦ by
          dsimp [F, w₀, γ]
          rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (hf k) _)
              (Real.rpow_nonneg (hNh_pos.nonneg k) _)), abs_of_nonneg (hf k),
            Real.mul_rpow (Real.rpow_nonneg (hf k) _) (Real.rpow_nonneg (hNh_pos.nonneg k) _),
            ← Real.rpow_mul (hf k), show p * (p₀ / p) = p₀ by field_simp [hp_pos.ne'],
            ← Real.rpow_mul (hNh_pos.nonneg k),
            show -((p₀ - p) * p / p₀) * (p₀ / p) = -(p₀ - p) by
              field_simp [hp_pos.ne', hp₀_pos.ne']]
          ring
      have hH_eq : weightedPowerSum ν w H = weightedPowerSum p w Nh :=
        weightedPowerSum_congr fun k ↦ by
          dsimp [H, ν]
          rw [abs_of_nonneg (Real.rpow_nonneg (hNh_pos.nonneg k) _),
            abs_of_nonneg (hNh_pos.nonneg k), ← Real.rpow_mul (hNh_pos.nonneg k),
            show ((p₀ - p) * p / p₀) * (p₀ / (p₀ - p)) = p by field_simp [hp₀_pos.ne', hp₀p.ne']]
      have htsum :=
        hlhs_eq.trans_le (tsum_ofReal_mul_le_weightedLpENorm hγν hw.isPositiveWeight F H)
      rw [weightedLpENorm_def γ, weightedLpENorm_def ν, hF_eq, hH_eq] at htsum
      have hr := ENNReal.rpow_le_rpow htsum (one_div_pos.mpr hp_pos).le
      rw [← weightedLpENorm_def, ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp_pos).le,
        ← ENNReal.rpow_mul, show (1 / γ) * (1 / p) = 1 / p₀ by
          dsimp [γ]; field_simp [hp_pos.ne', hp₀_pos.ne'],
        ← weightedLpENorm_def, ← ENNReal.rpow_mul,
        show (1 / ν) * (1 / p) = (1 / p) * ((p₀ - p) / p₀) by
          dsimp [ν]; field_simp [hp_pos.ne', hp₀_pos.ne', hp₀p.ne'],
        ENNReal.rpow_mul, ← weightedLpENorm_def] at hr
      exact hr.trans (mul_le_mul_of_nonneg_left
        ((ENNReal.rpow_le_rpow hNh_norm_le (div_pos hp₀p hp₀_pos).le).trans_eq
          (ENNReal.ofReal_rpow_of_nonneg two_pos.le (div_pos hp₀p hp₀_pos).le)) zero_le)
    have hg_dom : weightedLpENorm p₀ w₀ g ≤ weightedLpENorm p w g := by
      have hterm : ∀ k : ℕ+, ENNReal.ofReal (w₀ k * |g k| ^ p₀) ≤
          ENNReal.ofReal (G ^ (p₀ - p)) * ENNReal.ofReal (w k * |g k| ^ p) := fun k ↦ by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hG_pos.le _)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [abs_of_nonneg (hg k)]
        rcases (hg k).eq_or_lt with hgk0 | hgk_pos
        · simp [← hgk0, Real.zero_rpow hp₀_pos.ne', Real.zero_rpow hp_pos.ne']
        · have hpow := Real.rpow_le_rpow_of_nonpos (mul_pos (inv_pos.mpr hG_pos) hgk_pos)
            (le_rubioAlgo hp hw hh_nn hh_lp k) (neg_nonpos.mpr hp₀p.le)
          rw [Real.mul_rpow (inv_nonneg.mpr hG_pos.le) hgk_pos.le, Real.inv_rpow hG_pos.le,
            ← Real.rpow_neg hG_pos.le, neg_neg] at hpow
          have hg_cancel : (g k) ^ (-(p₀ - p)) * (g k) ^ p₀ = (g k) ^ p := by
            rw [← Real.rpow_add hgk_pos]; congr 1; ring
          calc
            w₀ k * (g k) ^ p₀ ≤ w k * (G ^ (p₀ - p) * (g k) ^ (-(p₀ - p))) * (g k) ^ p₀ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpow (hw.isPositiveWeight.nonneg k))
                (Real.rpow_nonneg hgk_pos.le _)
            _ = G ^ (p₀ - p) * (w k * ((g k) ^ (-(p₀ - p)) * (g k) ^ p₀)) := by ring
            _ = G ^ (p₀ - p) * (w k * (g k) ^ p) := by rw [hg_cancel]
      have hsum_le : weightedPowerSum p₀ w₀ g ≤ ENNReal.ofReal (G ^ p₀) := by
        have h1 : weightedPowerSum p₀ w₀ g ≤
            ENNReal.ofReal (G ^ (p₀ - p)) * weightedPowerSum p w g := by
          rw [weightedPowerSum_def, weightedPowerSum_def, ← ENNReal.tsum_mul_left]
          exact CompleteLattice.summable.tsum_le_tsum hterm CompleteLattice.summable
        have hGp : weightedPowerSum p w g = ENNReal.ofReal (G ^ p) := by
          rw [← weightedLpENorm_rpow_eq_weightedPowerSum hp_pos, ← ofReal_weightedLpNorm hg_lp,
            ENNReal.ofReal_rpow_of_nonneg hG_pos.le hp_pos.le]
        rwa [hGp, ← ENNReal.ofReal_mul (Real.rpow_nonneg hG_pos.le _),
          ← Real.rpow_add hG_pos, sub_add_cancel] at h1
      have hr := ENNReal.rpow_le_rpow hsum_le (one_div_pos.mpr hp₀_pos).le
      rwa [← weightedLpENorm_def,
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hG_pos.le _) (one_div_pos.mpr hp₀_pos).le,
        ← Real.rpow_mul hG_pos.le, mul_one_div_cancel hp₀_pos.ne', Real.rpow_one,
        ofReal_weightedLpNorm hg_lp] at hr
    calc
      weightedLpENorm p w f ≤
          weightedLpENorm p₀ w₀ f * ENNReal.ofReal ((2 : ℝ) ^ ((p₀ - p) / p₀)) := hf_hold
      _ ≤ (ENNReal.ofReal (φ (prefixApNorm p₀ w₀)) * weightedLpENorm p₀ w₀ g) *
            ENNReal.ofReal ((2 : ℝ) ^ ((p₀ - p) / p₀)) :=
        mul_le_mul_of_nonneg_right (hinit w₀ hw₀) zero_le
      _ ≤ (ENNReal.ofReal (φ ((2 * prefixMaximalOpNorm p w) ^ (p₀ - p) * prefixApNorm p w)) *
            weightedLpENorm p w g) * ENNReal.ofReal ((2 : ℝ) ^ ((p₀ - p) / p₀)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul' (ENNReal.ofReal_le_ofReal hφ_le) hg_dom) zero_le
      _ = ENNReal.ofReal (extrapolationNormConstDown p₀ p φ w) * weightedLpENorm p w g := by
        rw [extrapolationNormConstDown_def, ENNReal.ofReal_mul (Real.rpow_nonneg two_pos.le _)]
        ring
  · have htop : weightedLpENorm p w g = ⊤ := not_lt_top_iff.mp (memWeightedLp_iff.not.mp hg_lp)
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_pos).ne']; exact le_top

/-- Downward extrapolation preserves `MemWeightedLp p w` for `1 < p < p₀`. -/
theorem memWeightedLp_of_extrapolationNormConstDown {p₀ p : ℝ} (hp : 1 < p) (hp₀ : p < p₀)
    {φ : ℝ → ℝ} (hφ_nn : ∀ x, 1 ≤ x → 0 ≤ φ x) (hφ_mono : MonotoneOn φ (Set.Ici 1))
    {f g : ℕ+ → ℝ} (hf : ∀ k, 0 ≤ f k) (hg : ∀ k, 0 ≤ g k)
    (hinit : ∀ w₀ : ℕ+ → ℝ, IsPrefixAp p₀ w₀ →
      weightedLpENorm p₀ w₀ f ≤ ENNReal.ofReal (φ (prefixApNorm p₀ w₀)) * weightedLpENorm p₀ w₀ g)
    {w : ℕ+ → ℝ} (hw : IsPrefixAp p w) (hg_lp : MemWeightedLp p w g) :
    MemWeightedLp p w f :=
  memWeightedLp_iff.mpr (lt_of_le_of_lt
    (weightedLpENorm_le_extrapolationNormConstDown hp hp₀ hφ_nn hφ_mono hf hg hinit hw)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (memWeightedLp_iff.mp hg_lp)))

/-- Real-valued `weightedLpNorm` downward extrapolation inequality for `1 < p < p₀`. -/
theorem weightedLpNorm_le_extrapolationNormConstDown {p₀ p : ℝ} (hp : 1 < p) (hp₀ : p < p₀)
    {φ : ℝ → ℝ} (hφ_nn : ∀ x, 1 ≤ x → 0 ≤ φ x) (hφ_mono : MonotoneOn φ (Set.Ici 1))
    {f g : ℕ+ → ℝ} (hf : ∀ k, 0 ≤ f k) (hg : ∀ k, 0 ≤ g k)
    (hinit : ∀ w₀ : ℕ+ → ℝ, IsPrefixAp p₀ w₀ →
      weightedLpENorm p₀ w₀ f ≤ ENNReal.ofReal (φ (prefixApNorm p₀ w₀)) * weightedLpENorm p₀ w₀ g)
    {w : ℕ+ → ℝ} (hw : IsPrefixAp p w) (hg_lp : MemWeightedLp p w g) :
    weightedLpNorm p w f ≤ extrapolationNormConstDown p₀ p φ w * weightedLpNorm p w g := by
  have htr := ENNReal.toReal_mono
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (memWeightedLp_iff.mp hg_lp)).ne
    (weightedLpENorm_le_extrapolationNormConstDown hp hp₀ hφ_nn hφ_mono hf hg hinit hw)
  rwa [ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (extrapolationNormConstDown_nonneg hp hp₀ hφ_nn hw),
    ← weightedLpNorm_def, ← weightedLpNorm_def] at htr

/-! ### Section 3: Upward norm extrapolation ($1 \le p_0 < p$) -/

/-- Unified quantitative upward discrete Rubio de Francia extrapolation in `ℝ≥0∞` for all
$1 \le p_0 < p$ (including the endpoint $p_0 = 1$). -/
theorem weightedLpENorm_le_extrapolationNormConstUp_of_one_le {p₀ p : ℝ} (hp₀ : 1 ≤ p₀)
    (hp : p₀ < p) {φ : ℝ → ℝ} (hφ_nn : ∀ x, 1 ≤ x → 0 ≤ φ x) (hφ_mono : MonotoneOn φ (Set.Ici 1))
    {f g : ℕ+ → ℝ} (hf : ∀ k, 0 ≤ f k) (hg : ∀ k, 0 ≤ g k)
    (hinit : ∀ w₀ : ℕ+ → ℝ, IsPrefixAp p₀ w₀ →
      weightedLpENorm p₀ w₀ f ≤ ENNReal.ofReal (φ (prefixApNorm p₀ w₀)) * weightedLpENorm p₀ w₀ g)
    {w : ℕ+ → ℝ} (hw : IsPrefixAp p w) :
    weightedLpENorm p w f ≤
      ENNReal.ofReal (extrapolationNormConstUp p₀ p φ w) * weightedLpENorm p w g := by
  have hp_gt : 1 < p := lt_of_le_of_lt hp₀ hp
  have hp_pos : 0 < p := zero_lt_one.trans hp_gt
  have hp₀_pos : 0 < p₀ := lt_of_lt_of_le zero_lt_one hp₀
  have hp1 : 0 < p - 1 := sub_pos.mpr hp_gt
  have hpp₀ : 0 < p - p₀ := sub_pos.mpr hp
  let p' : ℝ := p / (p - 1)
  have hp'_pos : 0 < p' := div_pos hp_pos hp1
  refine weightedLpENorm_le_of_forall_dual_le_conj hp_gt hw.isPositiveWeight hf ?_
  intro h hh_pos hh_lp hh_norm
  let N'h : ℕ+ → ℝ := dualRubioAlgo p w h
  have hN'_pos : IsPositiveWeight N'h := isPositiveWeight_dualRubioAlgo hp_gt hw hh_pos hh_lp
  have hN'_lp : MemWeightedLp p' w N'h := hh_lp.dualRubioAlgo hp_gt hw hh_pos.nonneg
  have hN'_pow_le : weightedPowerSum p' w N'h ≤ ENNReal.ofReal ((2 : ℝ) ^ p') := by
    have hnorm2 : weightedLpNorm p' w N'h ≤ 2 :=
      (weightedLpNorm_dualRubioAlgo_le hp_gt hw hh_pos.nonneg hh_lp).trans (by linarith)
    rw [← weightedLpENorm_rpow_eq_weightedPowerSum hp'_pos, ← ofReal_weightedLpNorm hN'_lp,
      ENNReal.ofReal_rpow_of_nonneg (weightedLpNorm_nonneg p' w N'h) hp'_pos.le]
    exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow (weightedLpNorm_nonneg p' w N'h) hnorm2 hp'_pos.le)
  let w₀ : ℕ+ → ℝ := fun k ↦ w k * (N'h k) ^ ((p - p₀) / (p - 1))
  have hw₀ : IsPrefixAp p₀ w₀ :=
    isPrefixAp_mul_dualRubioAlgo_rpow_of_one_le hp₀ hp hw hh_pos hh_lp
  have hw₀_norm : prefixApNorm p₀ w₀ ≤
      (2 * prefixMaximalOpNorm p' (fun k ↦ (w k) ^ (1 - p'))) ^ ((p - p₀) / (p - 1)) *
        (prefixApNorm p w) ^ ((p₀ - 1) / (p - 1)) := by
    have h1 := prefixApNorm_mul_dualRubioAlgo_rpow_le_of_one_le hp₀ hp hw hh_pos hh_lp
    have h2 := prefixA1Norm_dualRubioAlgo_mul_le hp_gt hw hh_pos hh_lp
    rw [dualPrefixMaximalOpNorm_eq hw.isPositiveWeight] at h2
    have hA1_nn : 0 ≤ prefixA1Norm (fun k ↦ N'h k * w k) :=
      zero_le_one.trans (isPrefixA1_dualRubioAlgo_mul hp_gt hw hh_pos hh_lp).one_le_norm
    exact h1.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hA1_nn h2 (div_pos hpp₀ hp1).le)
      (Real.rpow_nonneg (zero_le_one.trans hw.one_le_norm) _))
  have hφ_le := hφ_mono (Set.mem_Ici.mpr hw₀.one_le_norm)
    (Set.mem_Ici.mpr (one_le_arg_up hp₀ hp hw)) hw₀_norm
  have hlhs : ∑' k : ℕ+, ENNReal.ofReal (w k * f k * h k) ≤ weightedLpENorm p₀ w₀ f := by
    rcases hp₀.eq_or_lt with rfl | hp₀_lt
    · rw [weightedLpENorm_def, one_div_one, ENNReal.rpow_one, weightedPowerSum_def]
      refine CompleteLattice.summable.tsum_le_tsum (fun k ↦ ENNReal.ofReal_le_ofReal ?_)
        CompleteLattice.summable
      dsimp [w₀]
      rw [div_self hp1.ne', Real.rpow_one, abs_of_nonneg (hf k), Real.rpow_one]
      have hdom := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_dualRubioAlgo hp_gt hw hh_pos.nonneg hh_lp k)
          (hw.isPositiveWeight.nonneg k)) (hf k)
      linarith
    · have hp₀1 : 0 < p₀ - 1 := sub_pos.mpr hp₀_lt
      let q₀ : ℝ := p₀ / (p₀ - 1)
      have hp₀q₀ : p₀.HolderConjugate q₀ := .conjExponent hp₀_lt
      let F : ℕ+ → ℝ := fun k ↦ f k * (N'h k) ^ ((p - p₀) / (p₀ * (p - 1)))
      let H : ℕ+ → ℝ := fun k ↦ (h k) ^ (p * (p₀ - 1) / (p₀ * (p - 1)))
      have hpt : ∀ k : ℕ+,
          ENNReal.ofReal (w k * f k * h k) ≤ ENNReal.ofReal (w k * |F k| * |H k|) := fun k ↦ by
        refine ENNReal.ofReal_le_ofReal ?_
        dsimp [F, H]
        rw [abs_of_nonneg (mul_nonneg (hf k) (Real.rpow_nonneg (hN'_pos.nonneg k) _)),
          abs_of_nonneg (Real.rpow_nonneg (hh_pos.nonneg k) _)]
        have hh_split : (h k) ^ ((p - p₀) / (p₀ * (p - 1))) *
            (h k) ^ (p * (p₀ - 1) / (p₀ * (p - 1))) = h k := by
          rw [← Real.rpow_add (hh_pos.pos k),
            show (p - p₀) / (p₀ * (p - 1)) + p * (p₀ - 1) / (p₀ * (p - 1)) = 1 by
              field_simp [hp₀_pos.ne', hp1.ne']; ring, Real.rpow_one]
        have hh_le_N' := Real.rpow_le_rpow (hh_pos.nonneg k)
          (le_dualRubioAlgo hp_gt hw hh_pos.nonneg hh_lp k)
          (div_pos hpp₀ (mul_pos hp₀_pos hp1)).le
        calc
          w k * f k * h k = (w k * f k * (h k) ^ (p * (p₀ - 1) / (p₀ * (p - 1)))) *
              (h k) ^ ((p - p₀) / (p₀ * (p - 1))) := by nth_rw 1 [← hh_split]; ring
          _ ≤ (w k * f k * (h k) ^ (p * (p₀ - 1) / (p₀ * (p - 1)))) *
              (N'h k) ^ ((p - p₀) / (p₀ * (p - 1))) :=
            mul_le_mul_of_nonneg_left hh_le_N' (mul_nonneg
              (mul_nonneg (hw.isPositiveWeight.nonneg k) (hf k))
              (Real.rpow_nonneg (hh_pos.nonneg k) _))
          _ = w k * (f k * (N'h k) ^ ((p - p₀) / (p₀ * (p - 1)))) *
              (h k) ^ (p * (p₀ - 1) / (p₀ * (p - 1))) := by ring
      have hF_eq : weightedLpENorm p₀ w F = weightedLpENorm p₀ w₀ f :=
        weightedLpENorm_congr fun k ↦ by
          dsimp [F, w₀]
          rw [abs_of_nonneg (mul_nonneg (hf k) (Real.rpow_nonneg (hN'_pos.nonneg k) _)),
            abs_of_nonneg (hf k), Real.mul_rpow (hf k) (Real.rpow_nonneg (hN'_pos.nonneg k) _),
            ← Real.rpow_mul (hN'_pos.nonneg k),
            show ((p - p₀) / (p₀ * (p - 1))) * p₀ = (p - p₀) / (p - 1) by
              field_simp [hp₀_pos.ne', hp1.ne']]
          ring
      have hH_le : weightedLpENorm q₀ w H ≤ 1 := by
        have hH_sum : weightedPowerSum q₀ w H = weightedPowerSum p' w h :=
          weightedPowerSum_congr fun k ↦ by
            dsimp [H, q₀, p']
            rw [abs_of_nonneg (Real.rpow_nonneg (hh_pos.nonneg k) _),
              abs_of_nonneg (hh_pos.nonneg k), ← Real.rpow_mul (hh_pos.nonneg k),
              show (p * (p₀ - 1) / (p₀ * (p - 1))) * (p₀ / (p₀ - 1)) = p / (p - 1) by
                field_simp [hp₀_pos.ne', hp1.ne', hp₀1.ne']]
        have hh_enorm_le : weightedLpENorm p' w h ≤ 1 := by
          rw [← ofReal_weightedLpNorm hh_lp, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal hh_norm
        have hh_pow_le : weightedPowerSum p' w h ≤ 1 := by
          rw [← weightedLpENorm_rpow_eq_weightedPowerSum hp'_pos]
          exact (ENNReal.rpow_le_rpow hh_enorm_le hp'_pos.le).trans_eq (ENNReal.one_rpow p')
        rw [weightedLpENorm_def, hH_sum]
        exact (ENNReal.rpow_le_rpow hh_pow_le (one_div_pos.mpr hp₀q₀.symm.pos).le).trans_eq
          (ENNReal.one_rpow _)
      calc
        ∑' k : ℕ+, ENNReal.ofReal (w k * f k * h k) ≤
            ∑' k : ℕ+, ENNReal.ofReal (w k * |F k| * |H k|) :=
          CompleteLattice.summable.tsum_le_tsum hpt CompleteLattice.summable
        _ ≤ weightedLpENorm p₀ w F * weightedLpENorm q₀ w H :=
          tsum_ofReal_mul_le_weightedLpENorm hp₀q₀ hw.isPositiveWeight F H
        _ ≤ weightedLpENorm p₀ w₀ f * 1 := by
          rw [hF_eq]; exact mul_le_mul_of_nonneg_left hH_le zero_le
        _ = weightedLpENorm p₀ w₀ f := mul_one _
  let γ : ℝ := p / p₀
  let ν : ℝ := p / (p - p₀)
  have hγν : γ.HolderConjugate ν :=
    ⟨by dsimp [γ, ν]; field_simp [hp_pos.ne', hp₀_pos.ne', hpp₀.ne']; ring,
      div_pos hp_pos hp₀_pos, div_pos hp_pos hpp₀⟩
  let F₁ : ℕ+ → ℝ := fun k ↦ (g k) ^ p₀
  let H₁ : ℕ+ → ℝ := fun k ↦ (N'h k) ^ ((p - p₀) / (p - 1))
  have hg_hold : weightedLpENorm p₀ w₀ g ≤
      weightedLpENorm p w g * ENNReal.ofReal ((2 : ℝ) ^ ((p - p₀) / ((p - 1) * p₀))) := by
    have hlhs_eq : weightedPowerSum p₀ w₀ g =
        ∑' k : ℕ+, ENNReal.ofReal (w k * |F₁ k| * |H₁ k|) := by
      rw [weightedPowerSum_def]; refine tsum_congr fun k ↦ ?_; congr 1
      dsimp [F₁, H₁, w₀]
      rw [abs_of_nonneg (Real.rpow_nonneg (hg k) _),
        abs_of_nonneg (Real.rpow_nonneg (hN'_pos.nonneg k) _), abs_of_nonneg (hg k)]
      ring
    have hF₁_eq : weightedPowerSum γ w F₁ = weightedPowerSum p w g :=
      weightedPowerSum_congr fun k ↦ by
        dsimp [F₁, γ]
        rw [abs_of_nonneg (Real.rpow_nonneg (hg k) _), abs_of_nonneg (hg k),
          ← Real.rpow_mul (hg k), show p₀ * (p / p₀) = p by field_simp [hp₀_pos.ne']]
    have hH₁_eq : weightedPowerSum ν w H₁ = weightedPowerSum p' w N'h :=
      weightedPowerSum_congr fun k ↦ by
        dsimp [H₁, ν, p']
        rw [abs_of_nonneg (Real.rpow_nonneg (hN'_pos.nonneg k) _),
          abs_of_nonneg (hN'_pos.nonneg k), ← Real.rpow_mul (hN'_pos.nonneg k),
          show ((p - p₀) / (p - 1)) * (p / (p - p₀)) = p / (p - 1) by
            field_simp [hp1.ne', hpp₀.ne']]
    have htsum :=
      hlhs_eq.trans_le (tsum_ofReal_mul_le_weightedLpENorm hγν hw.isPositiveWeight F₁ H₁)
    rw [weightedLpENorm_def γ, weightedLpENorm_def ν, hF₁_eq, hH₁_eq] at htsum
    have hr := ENNReal.rpow_le_rpow htsum (one_div_pos.mpr hp₀_pos).le
    rw [← weightedLpENorm_def, ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp₀_pos).le,
      ← ENNReal.rpow_mul, show (1 / γ) * (1 / p₀) = 1 / p by
        dsimp [γ]; field_simp [hp_pos.ne', hp₀_pos.ne'],
      ← weightedLpENorm_def, ← ENNReal.rpow_mul] at hr
    refine hr.trans (mul_le_mul_of_nonneg_left ?_ zero_le)
    have hexp_pos : 0 < (1 / ν) * (1 / p₀) :=
      mul_pos (one_div_pos.mpr hγν.symm.pos) (one_div_pos.mpr hp₀_pos)
    refine (ENNReal.rpow_le_rpow hN'_pow_le hexp_pos.le).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg two_pos.le _) hexp_pos.le,
      ← Real.rpow_mul two_pos.le]
    congr 2; dsimp [p', ν]; field_simp [hp_pos.ne', hp₀_pos.ne', hp1.ne', hpp₀.ne']
  calc
    ∑' k : ℕ+, ENNReal.ofReal (w k * f k * h k) ≤ weightedLpENorm p₀ w₀ f := hlhs
    _ ≤ ENNReal.ofReal (φ (prefixApNorm p₀ w₀)) * weightedLpENorm p₀ w₀ g := hinit w₀ hw₀
    _ ≤ ENNReal.ofReal
          (φ ((2 * prefixMaximalOpNorm p' (fun k ↦ (w k) ^ (1 - p'))) ^ ((p - p₀) / (p - 1)) *
            (prefixApNorm p w) ^ ((p₀ - 1) / (p - 1)))) *
          (weightedLpENorm p w g * ENNReal.ofReal ((2 : ℝ) ^ ((p - p₀) / ((p - 1) * p₀)))) :=
      mul_le_mul' (ENNReal.ofReal_le_ofReal hφ_le) hg_hold
    _ = ENNReal.ofReal (extrapolationNormConstUp p₀ p φ w) * weightedLpENorm p w g := by
      rw [extrapolationNormConstUp_def, ENNReal.ofReal_mul' (hφ_nn _ (one_le_arg_up hp₀ hp hw))]
      ring

/-- Quantitative upward discrete Rubio de Francia extrapolation in `ℝ≥0∞` for $1 < p_0 < p$. -/
theorem weightedLpENorm_le_extrapolationNormConstUp {p₀ p : ℝ} (hp₀ : 1 < p₀) (hp : p₀ < p)
    {φ : ℝ → ℝ} (hφ_nn : ∀ x, 1 ≤ x → 0 ≤ φ x) (hφ_mono : MonotoneOn φ (Set.Ici 1))
    {f g : ℕ+ → ℝ} (hf : ∀ k, 0 ≤ f k) (hg : ∀ k, 0 ≤ g k)
    (hinit : ∀ w₀ : ℕ+ → ℝ, IsPrefixAp p₀ w₀ →
      weightedLpENorm p₀ w₀ f ≤ ENNReal.ofReal (φ (prefixApNorm p₀ w₀)) * weightedLpENorm p₀ w₀ g)
    {w : ℕ+ → ℝ} (hw : IsPrefixAp p w) :
    weightedLpENorm p w f ≤
      ENNReal.ofReal (extrapolationNormConstUp p₀ p φ w) * weightedLpENorm p w g :=
  weightedLpENorm_le_extrapolationNormConstUp_of_one_le hp₀.le hp hφ_nn hφ_mono hf hg hinit hw

/-- Upward extrapolation preserves `MemWeightedLp p w` for all `1 ≤ p₀ < p`. -/
theorem memWeightedLp_of_extrapolationNormConstUp_of_one_le {p₀ p : ℝ} (hp₀ : 1 ≤ p₀)
    (hp : p₀ < p) {φ : ℝ → ℝ} (hφ_nn : ∀ x, 1 ≤ x → 0 ≤ φ x) (hφ_mono : MonotoneOn φ (Set.Ici 1))
    {f g : ℕ+ → ℝ} (hf : ∀ k, 0 ≤ f k) (hg : ∀ k, 0 ≤ g k)
    (hinit : ∀ w₀ : ℕ+ → ℝ, IsPrefixAp p₀ w₀ →
      weightedLpENorm p₀ w₀ f ≤ ENNReal.ofReal (φ (prefixApNorm p₀ w₀)) * weightedLpENorm p₀ w₀ g)
    {w : ℕ+ → ℝ} (hw : IsPrefixAp p w) (hg_lp : MemWeightedLp p w g) :
    MemWeightedLp p w f :=
  memWeightedLp_iff.mpr (lt_of_le_of_lt
    (weightedLpENorm_le_extrapolationNormConstUp_of_one_le hp₀ hp hφ_nn hφ_mono hf hg hinit hw)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (memWeightedLp_iff.mp hg_lp)))

/-- Real-valued `weightedLpNorm` upward extrapolation inequality for all `1 ≤ p₀ < p`. -/
theorem weightedLpNorm_le_extrapolationNormConstUp_of_one_le {p₀ p : ℝ} (hp₀ : 1 ≤ p₀)
    (hp : p₀ < p) {φ : ℝ → ℝ} (hφ_nn : ∀ x, 1 ≤ x → 0 ≤ φ x) (hφ_mono : MonotoneOn φ (Set.Ici 1))
    {f g : ℕ+ → ℝ} (hf : ∀ k, 0 ≤ f k) (hg : ∀ k, 0 ≤ g k)
    (hinit : ∀ w₀ : ℕ+ → ℝ, IsPrefixAp p₀ w₀ →
      weightedLpENorm p₀ w₀ f ≤ ENNReal.ofReal (φ (prefixApNorm p₀ w₀)) * weightedLpENorm p₀ w₀ g)
    {w : ℕ+ → ℝ} (hw : IsPrefixAp p w) (hg_lp : MemWeightedLp p w g) :
    weightedLpNorm p w f ≤ extrapolationNormConstUp p₀ p φ w * weightedLpNorm p w g := by
  have htr := ENNReal.toReal_mono
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (memWeightedLp_iff.mp hg_lp)).ne
    (weightedLpENorm_le_extrapolationNormConstUp_of_one_le hp₀ hp hφ_nn hφ_mono hf hg hinit hw)
  rwa [ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (extrapolationNormConstUp_nonneg hp₀ hp hφ_nn hw),
    ← weightedLpNorm_def, ← weightedLpNorm_def] at htr

/-- Real-valued `weightedLpNorm` upward extrapolation inequality for `1 < p₀ < p`. -/
theorem weightedLpNorm_le_extrapolationNormConstUp {p₀ p : ℝ} (hp₀ : 1 < p₀) (hp : p₀ < p)
    {φ : ℝ → ℝ} (hφ_nn : ∀ x, 1 ≤ x → 0 ≤ φ x) (hφ_mono : MonotoneOn φ (Set.Ici 1))
    {f g : ℕ+ → ℝ} (hf : ∀ k, 0 ≤ f k) (hg : ∀ k, 0 ≤ g k)
    (hinit : ∀ w₀ : ℕ+ → ℝ, IsPrefixAp p₀ w₀ →
      weightedLpENorm p₀ w₀ f ≤ ENNReal.ofReal (φ (prefixApNorm p₀ w₀)) * weightedLpENorm p₀ w₀ g)
    {w : ℕ+ → ℝ} (hw : IsPrefixAp p w) (hg_lp : MemWeightedLp p w g) :
    weightedLpNorm p w f ≤ extrapolationNormConstUp p₀ p φ w * weightedLpNorm p w g :=
  weightedLpNorm_le_extrapolationNormConstUp_of_one_le hp₀.le hp hφ_nn hφ_mono hf hg hinit hw
    hg_lp

/-! ### Section 4: Full-range sequence-pair extrapolation ($1 \le p_0$, $1 < p$) -/

/-- Full-range norm-level discrete Rubio de Francia extrapolation in `ℝ≥0∞` for `1 ≤ p₀` and
`1 < p`. -/
theorem weightedLpENorm_le_extrapolationNormConst {p₀ p : ℝ} (hp₀ : 1 ≤ p₀) (hp : 1 < p)
    {φ : ℝ → ℝ} (hφ_nn : ∀ x, 1 ≤ x → 0 ≤ φ x) (hφ_mono : MonotoneOn φ (Set.Ici 1))
    {f g : ℕ+ → ℝ} (hf : ∀ k, 0 ≤ f k) (hg : ∀ k, 0 ≤ g k)
    (hinit : ∀ w₀ : ℕ+ → ℝ, IsPrefixAp p₀ w₀ →
      weightedLpENorm p₀ w₀ f ≤ ENNReal.ofReal (φ (prefixApNorm p₀ w₀)) * weightedLpENorm p₀ w₀ g)
    {w : ℕ+ → ℝ} (hw : IsPrefixAp p w) :
    weightedLpENorm p w f ≤
      ENNReal.ofReal (extrapolationNormConst p₀ p φ w) * weightedLpENorm p w g := by
  rcases lt_trichotomy p p₀ with hlt | rfl | hgt
  · rw [extrapolationNormConst_of_lt hlt]
    exact weightedLpENorm_le_extrapolationNormConstDown hp hlt hφ_nn hφ_mono hf hg hinit hw
  · rw [extrapolationNormConst_of_eq rfl]; exact hinit w hw
  · rw [extrapolationNormConst_of_gt hgt]
    exact weightedLpENorm_le_extrapolationNormConstUp_of_one_le hp₀ hgt hφ_nn hφ_mono hf hg hinit
      hw

/-- Full-range norm-level extrapolation preserves `MemWeightedLp p w` for `1 ≤ p₀` and `1 < p`. -/
theorem memWeightedLp_of_extrapolationNormConst {p₀ p : ℝ} (hp₀ : 1 ≤ p₀) (hp : 1 < p)
    {φ : ℝ → ℝ} (hφ_nn : ∀ x, 1 ≤ x → 0 ≤ φ x) (hφ_mono : MonotoneOn φ (Set.Ici 1))
    {f g : ℕ+ → ℝ} (hf : ∀ k, 0 ≤ f k) (hg : ∀ k, 0 ≤ g k)
    (hinit : ∀ w₀ : ℕ+ → ℝ, IsPrefixAp p₀ w₀ →
      weightedLpENorm p₀ w₀ f ≤ ENNReal.ofReal (φ (prefixApNorm p₀ w₀)) * weightedLpENorm p₀ w₀ g)
    {w : ℕ+ → ℝ} (hw : IsPrefixAp p w) (hg_lp : MemWeightedLp p w g) :
    MemWeightedLp p w f :=
  memWeightedLp_iff.mpr (lt_of_le_of_lt
    (weightedLpENorm_le_extrapolationNormConst hp₀ hp hφ_nn hφ_mono hf hg hinit hw)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (memWeightedLp_iff.mp hg_lp)))

/-- Full-range real-valued `weightedLpNorm` extrapolation for `1 ≤ p₀` and `1 < p`. -/
theorem weightedLpNorm_le_extrapolationNormConst {p₀ p : ℝ} (hp₀ : 1 ≤ p₀) (hp : 1 < p)
    {φ : ℝ → ℝ} (hφ_nn : ∀ x, 1 ≤ x → 0 ≤ φ x) (hφ_mono : MonotoneOn φ (Set.Ici 1))
    {f g : ℕ+ → ℝ} (hf : ∀ k, 0 ≤ f k) (hg : ∀ k, 0 ≤ g k)
    (hinit : ∀ w₀ : ℕ+ → ℝ, IsPrefixAp p₀ w₀ →
      weightedLpENorm p₀ w₀ f ≤ ENNReal.ofReal (φ (prefixApNorm p₀ w₀)) * weightedLpENorm p₀ w₀ g)
    {w : ℕ+ → ℝ} (hw : IsPrefixAp p w) (hg_lp : MemWeightedLp p w g) :
    weightedLpNorm p w f ≤ extrapolationNormConst p₀ p φ w * weightedLpNorm p w g := by
  have htr := ENNReal.toReal_mono
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (memWeightedLp_iff.mp hg_lp)).ne
    (weightedLpENorm_le_extrapolationNormConst hp₀ hp hφ_nn hφ_mono hf hg hinit hw)
  rwa [ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (extrapolationNormConst_nonneg hp₀ hp hφ_nn hw),
    ← weightedLpNorm_def, ← weightedLpNorm_def] at htr

/-- Full-range $p$-th power-sum discrete Rubio de Francia extrapolation in `ℝ≥0∞` for `1 ≤ p₀`
and `1 < p` with `extrapolationPowerConst`. -/
theorem weightedPowerSum_le_extrapolationPowerConst {p₀ p : ℝ} (hp₀ : 1 ≤ p₀) (hp : 1 < p)
    {φ : ℝ → ℝ} (hφ_nn : ∀ x, 1 ≤ x → 0 ≤ φ x) (hφ_mono : MonotoneOn φ (Set.Ici 1))
    {f g : ℕ+ → ℝ} (hf : ∀ k, 0 ≤ f k) (hg : ∀ k, 0 ≤ g k)
    (hinit : ∀ w₀ : ℕ+ → ℝ, IsPrefixAp p₀ w₀ →
      weightedPowerSum p₀ w₀ f ≤
        ENNReal.ofReal (φ (prefixApNorm p₀ w₀)) * weightedPowerSum p₀ w₀ g)
    {w : ℕ+ → ℝ} (hw : IsPrefixAp p w) :
    weightedPowerSum p w f ≤
      ENNReal.ofReal (extrapolationPowerConst p₀ p φ w) * weightedPowerSum p w g := by
  have hp₀_pos : 0 < p₀ := lt_of_lt_of_le zero_lt_one hp₀
  have hp_pos : 0 < p := zero_lt_one.trans hp
  let φ' : ℝ → ℝ := fun x ↦ (φ x) ^ (1 / p₀)
  have hφ'_nn : ∀ x, 1 ≤ x → 0 ≤ φ' x := fun x hx ↦ Real.rpow_nonneg (hφ_nn x hx) _
  have hφ'_mono : MonotoneOn φ' (Set.Ici 1) := fun x₁ hx₁ x₂ hx₂ hle ↦
    Real.rpow_le_rpow (hφ_nn x₁ hx₁) (hφ_mono hx₁ hx₂ hle) (one_div_pos.mpr hp₀_pos).le
  have hinit_norm : ∀ w₀ : ℕ+ → ℝ, IsPrefixAp p₀ w₀ →
      weightedLpENorm p₀ w₀ f ≤
        ENNReal.ofReal (φ' (prefixApNorm p₀ w₀)) * weightedLpENorm p₀ w₀ g := fun w₀ hw₀ ↦ by
    have hr := ENNReal.rpow_le_rpow (hinit w₀ hw₀) (one_div_pos.mpr hp₀_pos).le
    rwa [← weightedLpENorm_def, ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp₀_pos).le,
      ENNReal.ofReal_rpow_of_nonneg (hφ_nn _ hw₀.one_le_norm) (one_div_pos.mpr hp₀_pos).le,
      ← weightedLpENorm_def] at hr
  have hr := ENNReal.rpow_le_rpow
    (weightedLpENorm_le_extrapolationNormConst hp₀ hp hφ'_nn hφ'_mono hf hg hinit_norm hw) hp_pos.le
  rwa [weightedLpENorm_rpow_eq_weightedPowerSum hp_pos,
    ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
    ENNReal.ofReal_rpow_of_nonneg (extrapolationNormConst_nonneg hp₀ hp hφ'_nn hw) hp_pos.le,
    weightedLpENorm_rpow_eq_weightedPowerSum hp_pos,
    ← extrapolationPowerConst_eq_rpow hp₀_pos hφ_nn hw] at hr

private theorem memWeightedLp_and_tsum_le_of_powerSum_le {p C : ℝ} (hp : 0 < p) (hC : 0 ≤ C)
    {w f g : ℕ+ → ℝ} (hw : IsPositiveWeight w) (hf : ∀ k, 0 ≤ f k) (hg : ∀ k, 0 ≤ g k)
    (hg_lp : MemWeightedLp p w g)
    (hpow : weightedPowerSum p w f ≤ ENNReal.ofReal C * weightedPowerSum p w g) :
    MemWeightedLp p w f ∧ (∑' k : ℕ+, w k * (f k) ^ p) ≤ C * ∑' k : ℕ+, w k * (g k) ^ p := by
  have hrhs_lt : ENNReal.ofReal C * weightedPowerSum p w g < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((memWeightedLp_iff_weightedPowerSum_lt_top hp).mp hg_lp)
  have hf_lp : MemWeightedLp p w f :=
    (memWeightedLp_iff_weightedPowerSum_lt_top hp).mpr (lt_of_le_of_lt hpow hrhs_lt)
  refine ⟨hf_lp, ?_⟩
  have hf_tsum : (∑' k : ℕ+, w k * (f k) ^ p) = (weightedPowerSum p w f).toReal := by
    have hcongr : (∑' k : ℕ+, w k * (f k) ^ p) = ∑' k : ℕ+, w k * |f k| ^ p :=
      tsum_congr fun k ↦ by rw [abs_of_nonneg (hf k)]
    rw [hcongr, hf_lp.tsum_weighted_rpow hp hw, weightedLpNorm_rpow_eq_toReal_weightedPowerSum hp]
  have hg_tsum : (∑' k : ℕ+, w k * (g k) ^ p) = (weightedPowerSum p w g).toReal := by
    have hcongr : (∑' k : ℕ+, w k * (g k) ^ p) = ∑' k : ℕ+, w k * |g k| ^ p :=
      tsum_congr fun k ↦ by rw [abs_of_nonneg (hg k)]
    rw [hcongr, hg_lp.tsum_weighted_rpow hp hw, weightedLpNorm_rpow_eq_toReal_weightedPowerSum hp]
  rw [hf_tsum, hg_tsum]
  have htr := ENNReal.toReal_mono hrhs_lt.ne hpow
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at htr

/-- Real series companion for full-range power-sum extrapolation: if `MemWeightedLp p w g`, then
`MemWeightedLp p w f` and `∑' k, w k * (f k) ^ p ≤ extrapolationPowerConst p₀ p φ w *
∑' k, w k * (g k) ^ p`. -/
theorem tsum_weighted_rpow_le_extrapolationPowerConst {p₀ p : ℝ} (hp₀ : 1 ≤ p₀) (hp : 1 < p)
    {φ : ℝ → ℝ} (hφ_nn : ∀ x, 1 ≤ x → 0 ≤ φ x) (hφ_mono : MonotoneOn φ (Set.Ici 1))
    {f g : ℕ+ → ℝ} (hf : ∀ k, 0 ≤ f k) (hg : ∀ k, 0 ≤ g k)
    (hinit : ∀ w₀ : ℕ+ → ℝ, IsPrefixAp p₀ w₀ →
      weightedPowerSum p₀ w₀ f ≤
        ENNReal.ofReal (φ (prefixApNorm p₀ w₀)) * weightedPowerSum p₀ w₀ g)
    {w : ℕ+ → ℝ} (hw : IsPrefixAp p w) (hg_lp : MemWeightedLp p w g) :
    MemWeightedLp p w f ∧
      (∑' k : ℕ+, w k * (f k) ^ p) ≤
        extrapolationPowerConst p₀ p φ w * ∑' k : ℕ+, w k * (g k) ^ p :=
  memWeightedLp_and_tsum_le_of_powerSum_le (zero_lt_one.trans hp)
    (extrapolationPowerConst_nonneg hp₀ hp hφ_nn hw) hw.isPositiveWeight hf hg hg_lp
    (weightedPowerSum_le_extrapolationPowerConst hp₀ hp hφ_nn hφ_mono hf hg hinit hw)

/-! ### Section 5: Main operator extrapolation ($1 \le p_0$, $1 < p$) -/

/-- Per-sequence operator power-sum extrapolation in `ℝ≥0∞` for an arbitrary operator `T` (without
linearity or sublinearity hypotheses) at a single sequence `f`. -/
theorem operator_weightedPowerSum_le_extrapolationPowerConst_single
    (T : (ℕ+ → ℝ) → (ℕ+ → ℝ)) {p₀ p : ℝ} (hp₀ : 1 ≤ p₀) (hp : 1 < p)
    {φ : ℝ → ℝ} (hφ_nn : ∀ x, 1 ≤ x → 0 ≤ φ x) (hφ_mono : MonotoneOn φ (Set.Ici 1))
    (f : ℕ+ → ℝ)
    (hinit : ∀ w₀ : ℕ+ → ℝ, IsPrefixAp p₀ w₀ →
      weightedPowerSum p₀ w₀ (T f) ≤
        ENNReal.ofReal (φ (prefixApNorm p₀ w₀)) * weightedPowerSum p₀ w₀ f)
    {w : ℕ+ → ℝ} (hw : IsPrefixAp p w) :
    weightedPowerSum p w (T f) ≤
      ENNReal.ofReal (extrapolationPowerConst p₀ p φ w) * weightedPowerSum p w f := by
  have h := weightedPowerSum_le_extrapolationPowerConst hp₀ hp hφ_nn hφ_mono
    (f := fun k ↦ |T f k|) (g := fun k ↦ |f k|) (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _)
    (fun w₀ hw₀ ↦ by simpa only [weightedPowerSum_abs] using hinit w₀ hw₀) hw
  simpa only [weightedPowerSum_abs] using h

/-- Operator-wide weighted power-sum extrapolation in `ℝ≥0∞` for an arbitrary operator
`T : (ℕ+ → ℝ) → (ℕ+ → ℝ)` across all `1 ≤ p₀`, `1 < p`, and `IsPrefixAp p w`. -/
theorem operator_weightedPowerSum_le_extrapolationPowerConst
    (T : (ℕ+ → ℝ) → (ℕ+ → ℝ)) {p₀ p : ℝ} (hp₀ : 1 ≤ p₀) (hp : 1 < p)
    {φ : ℝ → ℝ} (hφ_nn : ∀ x, 1 ≤ x → 0 ≤ φ x) (hφ_mono : MonotoneOn φ (Set.Ici 1))
    (hinit : ∀ (u : ℕ+ → ℝ) (w₀ : ℕ+ → ℝ), IsPrefixAp p₀ w₀ →
      weightedPowerSum p₀ w₀ (T u) ≤
        ENNReal.ofReal (φ (prefixApNorm p₀ w₀)) * weightedPowerSum p₀ w₀ u)
    {w : ℕ+ → ℝ} (hw : IsPrefixAp p w) (f : ℕ+ → ℝ) :
    weightedPowerSum p w (T f) ≤
      ENNReal.ofReal (extrapolationPowerConst p₀ p φ w) * weightedPowerSum p w f :=
  operator_weightedPowerSum_le_extrapolationPowerConst_single T hp₀ hp hφ_nn hφ_mono f (hinit f) hw

/-- Real series companion for operator extrapolation: if `MemWeightedLp p w f`, then
`MemWeightedLp p w (T f)` and `∑' k, |T f k| ^ p * w k ≤ extrapolationPowerConst p₀ p φ w *
∑' k, |f k| ^ p * w k`. -/
theorem operator_tsum_rpow_le_extrapolationPowerConst
    (T : (ℕ+ → ℝ) → (ℕ+ → ℝ)) {p₀ p : ℝ} (hp₀ : 1 ≤ p₀) (hp : 1 < p)
    {φ : ℝ → ℝ} (hφ_nn : ∀ x, 1 ≤ x → 0 ≤ φ x) (hφ_mono : MonotoneOn φ (Set.Ici 1))
    (hinit : ∀ (u : ℕ+ → ℝ) (w₀ : ℕ+ → ℝ), IsPrefixAp p₀ w₀ →
      weightedPowerSum p₀ w₀ (T u) ≤
        ENNReal.ofReal (φ (prefixApNorm p₀ w₀)) * weightedPowerSum p₀ w₀ u)
    {w : ℕ+ → ℝ} (hw : IsPrefixAp p w) {f : ℕ+ → ℝ} (hf_lp : MemWeightedLp p w f) :
    MemWeightedLp p w (T f) ∧
      (∑' k : ℕ+, |T f k| ^ p * w k) ≤
        extrapolationPowerConst p₀ p φ w * ∑' k : ℕ+, |f k| ^ p * w k := by
  obtain ⟨hTf_abs, htsum⟩ := tsum_weighted_rpow_le_extrapolationPowerConst hp₀ hp hφ_nn hφ_mono
    (f := fun k ↦ |T f k|) (g := fun k ↦ |f k|) (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _)
    (fun w₀ hw₀ ↦ by simpa only [weightedPowerSum_abs] using hinit f w₀ hw₀) hw
    ((memWeightedLp_abs p w f).mpr hf_lp)
  refine ⟨(memWeightedLp_abs p w (T f)).mp hTf_abs, ?_⟩
  simpa only [mul_comm (w _)] using htsum

/-- Extended $\ell_p(w)$ norm extrapolation for an arbitrary operator `T : (ℕ+ → ℝ) → (ℕ+ → ℝ)`. -/
theorem operator_weightedLpENorm_le_extrapolationNormConst
    (T : (ℕ+ → ℝ) → (ℕ+ → ℝ)) {p₀ p : ℝ} (hp₀ : 1 ≤ p₀) (hp : 1 < p)
    {φ : ℝ → ℝ} (hφ_nn : ∀ x, 1 ≤ x → 0 ≤ φ x) (hφ_mono : MonotoneOn φ (Set.Ici 1))
    (hinit : ∀ (u : ℕ+ → ℝ) (w₀ : ℕ+ → ℝ), IsPrefixAp p₀ w₀ →
      weightedLpENorm p₀ w₀ (T u) ≤
        ENNReal.ofReal (φ (prefixApNorm p₀ w₀)) * weightedLpENorm p₀ w₀ u)
    {w : ℕ+ → ℝ} (hw : IsPrefixAp p w) (f : ℕ+ → ℝ) :
    weightedLpENorm p w (T f) ≤
      ENNReal.ofReal (extrapolationNormConst p₀ p φ w) * weightedLpENorm p w f := by
  have h := weightedLpENorm_le_extrapolationNormConst hp₀ hp hφ_nn hφ_mono
    (f := fun k ↦ |T f k|) (g := fun k ↦ |f k|) (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _)
    (fun w₀ hw₀ ↦ by simpa only [weightedLpENorm_abs] using hinit f w₀ hw₀) hw
  simpa only [weightedLpENorm_abs] using h

/-- Real-valued $\ell_p(w)$ norm extrapolation for an arbitrary operator `T : (ℕ+ → ℝ) → (ℕ+ → ℝ)`
on `MemWeightedLp p w`. -/
theorem operator_weightedLpNorm_le_extrapolationNormConst
    (T : (ℕ+ → ℝ) → (ℕ+ → ℝ)) {p₀ p : ℝ} (hp₀ : 1 ≤ p₀) (hp : 1 < p)
    {φ : ℝ → ℝ} (hφ_nn : ∀ x, 1 ≤ x → 0 ≤ φ x) (hφ_mono : MonotoneOn φ (Set.Ici 1))
    (hinit : ∀ (u : ℕ+ → ℝ) (w₀ : ℕ+ → ℝ), IsPrefixAp p₀ w₀ →
      weightedLpENorm p₀ w₀ (T u) ≤
        ENNReal.ofReal (φ (prefixApNorm p₀ w₀)) * weightedLpENorm p₀ w₀ u)
    {w : ℕ+ → ℝ} (hw : IsPrefixAp p w) {f : ℕ+ → ℝ} (hf_lp : MemWeightedLp p w f) :
    MemWeightedLp p w (T f) ∧
      weightedLpNorm p w (T f) ≤ extrapolationNormConst p₀ p φ w * weightedLpNorm p w f := by
  have hen := operator_weightedLpENorm_le_extrapolationNormConst T hp₀ hp hφ_nn hφ_mono hinit hw f
  have hrhs_lt : ENNReal.ofReal (extrapolationNormConst p₀ p φ w) * weightedLpENorm p w f < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (memWeightedLp_iff.mp hf_lp)
  refine ⟨memWeightedLp_iff.mpr (lt_of_le_of_lt hen hrhs_lt), ?_⟩
  have htr := ENNReal.toReal_mono hrhs_lt.ne hen
  rwa [ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (extrapolationNormConst_nonneg hp₀ hp hφ_nn hw),
    ← weightedLpNorm_def, ← weightedLpNorm_def] at htr

end Papers.arxiv_2304_14250
