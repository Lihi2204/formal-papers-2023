module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sorin G. Gal, Constantin P. Niculescu,
   "Quantitative estimates of convergence in nonlinear operator extensions of Korovkin's
   theorems", arXiv:2302.04779 (v1), https://arxiv.org/abs/2302.04779, DOI:
   https://doi.org/10.1007/s40574-023-00397-1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04779.MainResults
public import Papers.arxiv_2302_04779.SupBernsteinOp

/-!
# Quantitative Nonlinear Bernstein Applications and Intended-Domain Benchmarks

This module formalizes Section 4 (Examples 1 and 2) of Sorin G.
Gal and Constantin P. Niculescu, *Quantitative estimates of convergence in nonlinear operator
extensions of Korovkin's theorems* (`arXiv:2302.04779v1`), together with a two-dimensional
($N = 2$) nonlinear, non-identity benchmark on $[0, 1]^2 \subset \mathbb{R}_+^2$ and a non-unital
univariate nonlinear witness ($M = 1/2 \ne 1$, $T_n(1) \ne A(1)$) demonstrating joint
inhabitation of all hypotheses of Theorems 1 and 2 and Corollary 1:

1. **Operator-class instantiations**: unitality, strong translatability, sublinearity, and weak
   nonlinearity for `Papers.arxiv_2302_04779.compOp`, `compBernsteinOp`, `maxBernsteinOp`, and
   `supBernsteinOp`.
2. **Example 1**: for $T_n(f) = \max\{B_n(f), B_{n+1}(f)\}$ and
   $A(f) = f \circ \varphi$ on $C([0, 1], \mathbb{R})$, $\mu_n^2 \le \frac{1}{4n}$,
   $\mu_n \le \frac{1}{2\sqrt{n}}$, the quantitative rate
   $\|T_n(f) - A(f)\| \le 2 \omega\bigl(f, \frac{1}{2\sqrt{n}}\bigr)$ for $n \ge 1$
   (`Papers.arxiv_2302_04779.norm_maxBernsteinOp_sub_compOp_le`), and uniform convergence
   `Papers.arxiv_2302_04779.tendsto_maxBernsteinOp`.
3. **Example 2**: for the subinterval-supremum Bernstein operator $T_n$ and
   $A(f) = f \circ \varphi$ on $C([0, 1], \mathbb{R})$, $\mu_n^2 \le \frac{4}{n}$,
   $\mu_n \le \frac{2}{\sqrt{n}}$, the quantitative rate
   $\|T_n(f) - A(f)\| \le 2 \omega\bigl(f, \frac{2}{\sqrt{n}}\bigr)$ for $n \ge 1$
   (`Papers.arxiv_2302_04779.norm_supBernsteinOp_sub_compOp_le`), and uniform convergence
   `Papers.arxiv_2302_04779.tendsto_supBernsteinOp`.
4. **Multidimensional ($N = 2$) nonlinear benchmark on $[0, 1]^2$**:
   `Papers.arxiv_2302_04779.unitSquare`, `Papers.arxiv_2302_04779.planarLimitOp`, and
   `Papers.arxiv_2302_04779.planarMaxBernsteinOp`, proving genuine nonlinearity, non-identity of
   `planarLimitOp`, Eq. (1.2), Theorem 2
   (`Papers.arxiv_2302_04779.norm_planarMaxBernsteinOp_sub_le`), and Theorem 1
   (`Papers.arxiv_2302_04779.tendsto_planarMaxBernsteinOp`).
5. **Non-unital univariate nonlinear witness (Corollary 1, Theorem 2)**:
   `Papers.arxiv_2302_04779.nonUnitalLimitOp` and `Papers.arxiv_2302_04779.nonUnitalSeqOp`,
   witnessing $M = \mathrm{korovkinConst}\,A = 1/2 \ne 1$, $T_n(1) \ne A(1)$, weak nonlinearity,
   monotonicity, genuine non-additivity, and `Papers.arxiv_2302_04779.norm_nonUnitalSeqOp_sub_le`.

## Main declarations

- `Papers.arxiv_2302_04779.isWeaklyNonlinear_compOp`, `isWeaklyNonlinear_compBernsteinOp`,
  `isWeaklyNonlinear_maxBernsteinOp`, `isWeaklyNonlinear_supBernsteinOp`
- `Papers.arxiv_2302_04779.korovkinModulusScaleIcc01_maxBernsteinOp_sq_le`,
  `korovkinModulusScaleIcc01_maxBernsteinOp_le`, `norm_maxBernsteinOp_sub_compOp_le`,
  `tendsto_maxBernsteinOp`
- `Papers.arxiv_2302_04779.korovkinModulusScaleIcc01_supBernsteinOp_sq_le`,
  `korovkinModulusScaleIcc01_supBernsteinOp_le`, `norm_supBernsteinOp_sub_compOp_le`,
  `tendsto_supBernsteinOp`
- `Papers.arxiv_2302_04779.unitSquare`, `planarLimitOp`, `planarMaxBernsteinOp`,
  `planarLimitOp_coordProj_zero_ne`, `exists_planarMaxBernsteinOp_add_ne`, `planarLimitOp_hypA`,
  `norm_planarMaxBernsteinOp_sub_le`, `tendsto_planarMaxBernsteinOp`
- `Papers.arxiv_2302_04779.nonUnitalLimitOp`, `nonUnitalSeqOp`,
  `korovkinConst_nonUnitalLimitOp`, `nonUnitalSeqOp_one_ne_limit`, `norm_nonUnitalSeqOp_sub_le`

## Source correspondence

Sorin G. Gal and Constantin P. Niculescu, *Quantitative estimates of convergence in nonlinear
operator extensions of Korovkin's theorems* (`arXiv:2302.04779v1`):
- Section 4, Example 1 (lines 581–625): `Papers.arxiv_2302_04779.isUnital_compOp`
  through `Papers.arxiv_2302_04779.tendsto_maxBernsteinOp`.
- Section 4, Example 2 (lines 627–683):
  `Papers.arxiv_2302_04779.isSublinearMap_supBernsteinOp` through
  `Papers.arxiv_2302_04779.tendsto_supBernsteinOp`.
- Multidimensional ($N = 2$) and non-unital intended-domain instantiations of Theorem 1,
  Theorem 2, and Corollary 1: `Papers.arxiv_2302_04779.unitSquare`,
  `Papers.arxiv_2302_04779.planarLimitOp`, `Papers.arxiv_2302_04779.planarMaxBernsteinOp`,
  `Papers.arxiv_2302_04779.nonUnitalLimitOp`, `Papers.arxiv_2302_04779.nonUnitalSeqOp`, and
  their accompanying witness theorems.
-/

public section

namespace Papers.arxiv_2302_04779

open Filter Set
open scoped Topology unitInterval

/-! ### 1. Operator-class instantiations for Section 4 Bernstein operators -/

section OperatorInstantiations

variable (φ : C(I, I))

/-- `compOp φ` satisfies `IsUnital`. -/
theorem isUnital_compOp : IsUnital (compOp φ) :=
  compOp_one φ

/-- `compOp φ` is strongly translatable. -/
theorem isStronglyTranslatable_compOp : IsStronglyTranslatable (compOp φ) :=
  fun _ _ ↦ by rw [compOp_add, compOp_smul]

/-- `compOp φ` is weakly nonlinear. -/
theorem isWeaklyNonlinear_compOp : IsWeaklyNonlinear (compOp φ) :=
  isWeaklyNonlinear_iff.mpr
    ⟨⟨fun f g ↦ (compOp_add φ f g).le, fun _ _ f ↦ compOp_smul φ _ f⟩,
      (isStronglyTranslatable_compOp φ).isTranslatable⟩

/-- `compBernsteinOp φ n` satisfies `IsUnital`. -/
theorem isUnital_compBernsteinOp (n : ℕ) : IsUnital (compBernsteinOp φ n) := compBernsteinOp_one φ n

/-- `compBernsteinOp φ n` is strongly translatable. -/
theorem isStronglyTranslatable_compBernsteinOp (n : ℕ) :
    IsStronglyTranslatable (compBernsteinOp φ n) :=
  fun _ _ ↦ by rw [compBernsteinOp_add, compBernsteinOp_smul]

/-- `compBernsteinOp φ n` is weakly nonlinear. -/
theorem isWeaklyNonlinear_compBernsteinOp (n : ℕ) : IsWeaklyNonlinear (compBernsteinOp φ n) :=
  isWeaklyNonlinear_iff.mpr
    ⟨⟨fun f g ↦ (compBernsteinOp_add φ n f g).le, fun _ _ f ↦ compBernsteinOp_smul φ n _ f⟩,
      (isStronglyTranslatable_compBernsteinOp φ n).isTranslatable⟩

/-- `maxBernsteinOp φ n` is a sublinear operator. -/
theorem isSublinearMap_maxBernsteinOp (n : ℕ) : Subadditive.IsSublinearMap (maxBernsteinOp φ n) :=
  ⟨maxBernsteinOp_subadditive φ n, fun _ hα f ↦ maxBernsteinOp_smul_of_nonneg φ n hα f⟩

/-- `maxBernsteinOp φ n` satisfies `IsUnital`. -/
theorem isUnital_maxBernsteinOp (n : ℕ) : IsUnital (maxBernsteinOp φ n) := maxBernsteinOp_one φ n

/-- `maxBernsteinOp φ n` is strongly translatable. -/
theorem isStronglyTranslatable_maxBernsteinOp (n : ℕ) :
    IsStronglyTranslatable (maxBernsteinOp φ n) :=
  fun _ _ ↦ by rw [maxBernsteinOp_add_const, maxBernsteinOp_one]

/-- `maxBernsteinOp φ n` is translatable. -/
theorem isTranslatable_maxBernsteinOp (n : ℕ) : IsTranslatable (maxBernsteinOp φ n) :=
  (isStronglyTranslatable_maxBernsteinOp φ n).isTranslatable

/-- `maxBernsteinOp φ n` is weakly nonlinear. -/
theorem isWeaklyNonlinear_maxBernsteinOp (n : ℕ) : IsWeaklyNonlinear (maxBernsteinOp φ n) :=
  isWeaklyNonlinear_iff.mpr ⟨isSublinearMap_maxBernsteinOp φ n, isTranslatable_maxBernsteinOp φ n⟩

/-- `supBernsteinOp φ n` is a sublinear operator. -/
theorem isSublinearMap_supBernsteinOp (n : ℕ) : Subadditive.IsSublinearMap (supBernsteinOp φ n) :=
  ⟨supBernsteinOp_subadditive φ n, fun _ hα f ↦ supBernsteinOp_smul_of_nonneg φ n hα f⟩

/-- `supBernsteinOp φ n` satisfies `IsUnital`. -/
theorem isUnital_supBernsteinOp (n : ℕ) : IsUnital (supBernsteinOp φ n) := supBernsteinOp_one φ n

/-- `supBernsteinOp φ n` is strongly translatable. -/
theorem isStronglyTranslatable_supBernsteinOp (n : ℕ) :
    IsStronglyTranslatable (supBernsteinOp φ n) :=
  fun _ _ ↦ by rw [supBernsteinOp_add_const, supBernsteinOp_one]

/-- `supBernsteinOp φ n` is translatable. -/
theorem isTranslatable_supBernsteinOp (n : ℕ) : IsTranslatable (supBernsteinOp φ n) :=
  (isStronglyTranslatable_supBernsteinOp φ n).isTranslatable

/-- `supBernsteinOp φ n` is weakly nonlinear. -/
theorem isWeaklyNonlinear_supBernsteinOp (n : ℕ) : IsWeaklyNonlinear (supBernsteinOp φ n) :=
  isWeaklyNonlinear_iff.mpr ⟨isSublinearMap_supBernsteinOp φ n, isTranslatable_supBernsteinOp φ n⟩

end OperatorInstantiations

/-! ### 2. Example 1: quantitative rate and convergence of `maxBernsteinOp` -/

section Example1

private lemma modulusOfContinuity_mono_compact {Y : Type*} [PseudoMetricSpace Y] [CompactSpace Y]
    (f : C(Y, ℝ)) : Monotone (Metric.modulusOfContinuity f) := by
  rw [Metric.modulusOfContinuity_def]
  exact Metric.modulusOfContinuityOn_mono
    (by simpa only [Set.image_univ] using (isCompact_range f.continuous).isBounded)

/-- Squared modulus-scale bound $\mu_n^2 \le \frac{1}{4n}$ for `maxBernsteinOp φ n` relative to the
composition operator `compOp φ` when $n \ge 1$. -/
theorem korovkinModulusScaleIcc01_maxBernsteinOp_sq_le (φ : C(I, I)) {n : ℕ} (hn : 1 ≤ n) :
    korovkinModulusScaleIcc01 (maxBernsteinOp φ n) (compOp φ) ^ 2 ≤ 1 / (4 * (n : ℝ)) := by
  rw [korovkinModulusScaleIcc01_sq]
  have heq : maxBernsteinOp φ n (unitIntervalMonomial 2) * compOp φ 1 -
        (2 : ℝ) • (maxBernsteinOp φ n (-unitIntervalMonomial 1) *
          compOp φ (-unitIntervalMonomial 1)) +
        maxBernsteinOp φ n 1 * compOp φ (unitIntervalMonomial 2) =
      maxBernsteinOp φ n (unitIntervalMonomial 2) * compOp φ 1 -
        (2 : ℕ) • (compOp φ (-unitIntervalMonomial 1) *
          maxBernsteinOp φ n (-unitIntervalMonomial 1)) +
        compOp φ (unitIntervalMonomial 2) * maxBernsteinOp φ n 1 := by
    rw [two_smul, two_nsmul]
    ring
  rw [heq]
  exact norm_maxBernsteinOp_quadExpr_le φ hn

/-- Modulus-scale bound $\mu_n \le \frac{1}{2\sqrt{n}}$ for `maxBernsteinOp φ n` relative to
`compOp φ` when $n \ge 1$. -/
theorem korovkinModulusScaleIcc01_maxBernsteinOp_le (φ : C(I, I)) {n : ℕ} (hn : 1 ≤ n) :
    korovkinModulusScaleIcc01 (maxBernsteinOp φ n) (compOp φ) ≤ 1 / (2 * √(n : ℝ)) := by
  have hμ_nonneg : 0 ≤ korovkinModulusScaleIcc01 (maxBernsteinOp φ n) (compOp φ) := by
    rw [korovkinModulusScaleIcc01_eq_sqrt]
    exact Real.sqrt_nonneg _
  have hsq := Real.sqrt_le_sqrt (korovkinModulusScaleIcc01_maxBernsteinOp_sq_le φ hn)
  rw [Real.sqrt_sq hμ_nonneg, Real.sqrt_div zero_le_one, Real.sqrt_one,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]] at hsq
  exact hsq

/-- Quantitative uniform approximation bound for `maxBernsteinOp`: for every continuous map
$\varphi : [0, 1] \to [0, 1]$, $n \ge 1$, and $f \in C([0, 1], \mathbb{R})$,
$\|\mathrm{maxBernsteinOp}\,\varphi\,n\,f - f \circ \varphi\| \le
2 \omega\bigl(f, \frac{1}{2\sqrt{n}}\bigr)$. -/
theorem norm_maxBernsteinOp_sub_compOp_le (φ : C(I, I)) {n : ℕ} (hn : 1 ≤ n) (f : C(I, ℝ)) :
    ‖maxBernsteinOp φ n f - compOp φ f‖ ≤
      2 * Metric.modulusOfContinuity f (1 / (2 * √(n : ℝ))) := by
  have hcor := norm_sub_le_two_mul_modulusOfContinuity_unitInterval
    (maxBernsteinOp φ) (compOp φ)
    (isWeaklyNonlinear_maxBernsteinOp φ) (maxBernsteinOp_mono φ)
    (isWeaklyNonlinear_compOp φ) (compOp_mono φ)
    (isUnital_maxBernsteinOp φ n) (isUnital_compOp φ) f
  exact hcor.trans (mul_le_mul_of_nonneg_left
    (modulusOfContinuity_mono_compact f (korovkinModulusScaleIcc01_maxBernsteinOp_le φ hn))
    zero_le_two)

/-- Uniform convergence `maxBernsteinOp φ n f → compOp φ f` in $C([0, 1], \mathbb{R})$ as
$n \to \infty$ for every continuous map $\varphi : [0, 1] \to [0, 1]$ and
$f \in C([0, 1], \mathbb{R})$. -/
theorem tendsto_maxBernsteinOp (φ : C(I, I)) (f : C(I, ℝ)) :
    Tendsto (fun n ↦ maxBernsteinOp φ n f) atTop (𝓝 (compOp φ f)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hscale : Tendsto (fun n : ℕ ↦ 1 / (2 * √(n : ℝ))) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hdenom : Tendsto (fun n : ℕ ↦ 2 * √(n : ℝ)) atTop atTop :=
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop zero_lt_two
      simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hdenom
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      change 0 < 1 / (2 * √(n : ℝ))
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      positivity
  have hlim : Tendsto (fun n : ℕ ↦ 2 * Metric.modulusOfContinuity f (1 / (2 * √(n : ℝ))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((Metric.tendsto_modulusOfContinuity_of_compactSpace f).comp hscale).const_mul (2 : ℝ)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  exact norm_maxBernsteinOp_sub_compOp_le φ hn f

end Example1

/-! ### 3. Example 2: quantitative rate and convergence of `supBernsteinOp` -/

section Example2

/-- Squared modulus-scale bound $\mu_n^2 \le \frac{4}{n}$ for `supBernsteinOp φ n` relative to
`compOp φ` when $n \ge 1$. -/
theorem korovkinModulusScaleIcc01_supBernsteinOp_sq_le (φ : C(I, I)) {n : ℕ} (hn : 1 ≤ n) :
    korovkinModulusScaleIcc01 (supBernsteinOp φ n) (compOp φ) ^ 2 ≤ 4 / (n : ℝ) := by
  rw [korovkinModulusScaleIcc01_sq]
  have heq : supBernsteinOp φ n (unitIntervalMonomial 2) * compOp φ 1 -
        (2 : ℝ) • (supBernsteinOp φ n (-unitIntervalMonomial 1) *
          compOp φ (-unitIntervalMonomial 1)) +
        supBernsteinOp φ n 1 * compOp φ (unitIntervalMonomial 2) =
      supBernsteinOp φ n (unitIntervalMonomial 2) * compOp φ 1 -
        (2 : ℕ) • (compOp φ (-unitIntervalMonomial 1) *
          supBernsteinOp φ n (-unitIntervalMonomial 1)) +
        compOp φ (unitIntervalMonomial 2) * supBernsteinOp φ n 1 := by
    rw [two_smul, two_nsmul]
    ring
  rw [heq]
  exact norm_supBernsteinOp_quadExpr_le φ hn

/-- Modulus-scale bound $\mu_n \le \frac{2}{\sqrt{n}}$ for `supBernsteinOp φ n` relative to
`compOp φ` when $n \ge 1$. -/
theorem korovkinModulusScaleIcc01_supBernsteinOp_le (φ : C(I, I)) {n : ℕ} (hn : 1 ≤ n) :
    korovkinModulusScaleIcc01 (supBernsteinOp φ n) (compOp φ) ≤ 2 / √(n : ℝ) := by
  have hμ_nonneg : 0 ≤ korovkinModulusScaleIcc01 (supBernsteinOp φ n) (compOp φ) := by
    rw [korovkinModulusScaleIcc01_eq_sqrt]
    exact Real.sqrt_nonneg _
  have hsq := Real.sqrt_le_sqrt (korovkinModulusScaleIcc01_supBernsteinOp_sq_le φ hn)
  rw [Real.sqrt_sq hμ_nonneg, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 4),
    show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]] at hsq
  exact hsq

/-- Quantitative uniform approximation bound for `supBernsteinOp`: for every continuous map
$\varphi : [0, 1] \to [0, 1]$, $n \ge 1$, and $f \in C([0, 1], \mathbb{R})$,
$\|\mathrm{supBernsteinOp}\,\varphi\,n\,f - f \circ \varphi\| \le
2 \omega\bigl(f, \frac{2}{\sqrt{n}}\bigr)$. -/
theorem norm_supBernsteinOp_sub_compOp_le (φ : C(I, I)) {n : ℕ} (hn : 1 ≤ n) (f : C(I, ℝ)) :
    ‖supBernsteinOp φ n f - compOp φ f‖ ≤
      2 * Metric.modulusOfContinuity f (2 / √(n : ℝ)) := by
  have hcor := norm_sub_le_two_mul_modulusOfContinuity_unitInterval
    (supBernsteinOp φ) (compOp φ)
    (isWeaklyNonlinear_supBernsteinOp φ) (supBernsteinOp_mono φ)
    (isWeaklyNonlinear_compOp φ) (compOp_mono φ)
    (isUnital_supBernsteinOp φ n) (isUnital_compOp φ) f
  exact hcor.trans (mul_le_mul_of_nonneg_left
    (modulusOfContinuity_mono_compact f (korovkinModulusScaleIcc01_supBernsteinOp_le φ hn))
    zero_le_two)

/-- Uniform convergence `supBernsteinOp φ n f → compOp φ f` in $C([0, 1], \mathbb{R})$ as
$n \to \infty$ for every continuous map $\varphi : [0, 1] \to [0, 1]$ and
$f \in C([0, 1], \mathbb{R})$. -/
theorem tendsto_supBernsteinOp (φ : C(I, I)) (f : C(I, ℝ)) :
    Tendsto (fun n ↦ supBernsteinOp φ n f) atTop (𝓝 (compOp φ f)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hscale : Tendsto (fun n : ℕ ↦ 2 / √(n : ℝ)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hinv : Tendsto (fun n : ℕ ↦ (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      simpa only [div_eq_mul_inv, mul_zero] using hinv.const_mul (2 : ℝ)
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      change 0 < 2 / √(n : ℝ)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      positivity
  have hlim : Tendsto (fun n : ℕ ↦ 2 * Metric.modulusOfContinuity f (2 / √(n : ℝ)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((Metric.tendsto_modulusOfContinuity_of_compactSpace f).comp hscale).const_mul (2 : ℝ)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  exact norm_supBernsteinOp_sub_compOp_le φ hn f

end Example2

/-! ### 4. Multidimensional ($N = 2$) nonlinear non-identity benchmark on $[0, 1]^2$ -/

section PlanarBenchmark

/-- The closed unit square $[0, 1]^2 \subset \mathbb{R}_+^2$ inside `EuclideanSpace ℝ (Fin 2)`. -/
def unitSquare : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | ∀ k : Fin 2, y k ∈ Set.Icc (0 : ℝ) 1}

/-- Explicit set-builder definition of `Papers.arxiv_2302_04779.unitSquare`. -/
theorem unitSquare_def :
    unitSquare = {y : EuclideanSpace ℝ (Fin 2) | ∀ k : Fin 2, y k ∈ Set.Icc (0 : ℝ) 1} := by
  unfold unitSquare; rfl

/-- Membership characterization for `Papers.arxiv_2302_04779.unitSquare`. -/
@[simp, grind =]
theorem mem_unitSquare (y : EuclideanSpace ℝ (Fin 2)) :
    y ∈ unitSquare ↔ ∀ k : Fin 2, y k ∈ Set.Icc (0 : ℝ) 1 := by
  unfold unitSquare; rfl

/-- Compactness of `unitSquare` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompact_unitSquare : IsCompact unitSquare := by
  let box : Set (Fin 2 → ℝ) := Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1
  have hbox : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm
  have heq : unitSquare = L '' box := by
    ext y
    simp only [mem_unitSquare, mem_image, box, mem_univ_pi]
    refine ⟨fun hy ↦ ⟨y.ofLp, hy, rfl⟩, ?_⟩
    rintro ⟨u, hu, rfl⟩
    exact hu
  rw [heq]
  exact hbox.image L.continuous

/-- Convexity of `unitSquare` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem convex_unitSquare : Convex ℝ unitSquare := by
  intro u hu v hv a b ha hb hab k
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact convex_Icc (0 : ℝ) 1 (hu k) (hv k) ha hb hab

/-- Nonemptiness of `unitSquare`. -/
theorem unitSquare_nonempty : unitSquare.Nonempty :=
  ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩

/-- Every point of `unitSquare` lies in the nonnegative Euclidean orthant $\mathbb{R}_+^2$. -/
theorem unitSquare_coord_nonneg : ∀ y ∈ unitSquare, ∀ k : Fin 2, 0 ≤ y k :=
  fun _ hy k ↦ (hy k).1

/-- Scoped `CompactSpace` instance on `unitSquare`. -/
scoped instance instCompactSpaceUnitSquare : CompactSpace unitSquare :=
  isCompact_iff_compactSpace.mp isCompact_unitSquare

/-- Scoped `Nonempty` instance on `unitSquare`. -/
scoped instance instNonemptyUnitSquare : Nonempty unitSquare :=
  unitSquare_nonempty.to_subtype

/-- Continuous diagonal embedding $t \mapsto (t, t)$ from $I = [0, 1]$ into `unitSquare`. -/
def unitSquareDiag : C(I, unitSquare) :=
  ⟨fun t : I ↦ ⟨WithLp.toLp 2 (fun _ : Fin 2 ↦ (t : ℝ)), (mem_unitSquare _).mpr fun _ ↦ t.2⟩,
    (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.comp
      (continuous_pi fun _ ↦ continuous_subtype_val)).subtype_mk fun t ↦
      (mem_unitSquare _).mpr fun _ ↦ t.2)⟩

/-- Definitional formula for `Papers.arxiv_2302_04779.unitSquareDiag`. -/
theorem unitSquareDiag_def :
    unitSquareDiag =
      ⟨fun t : I ↦ ⟨WithLp.toLp 2 (fun _ : Fin 2 ↦ (t : ℝ)), (mem_unitSquare _).mpr fun _ ↦ t.2⟩,
        (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.comp
          (continuous_pi fun _ ↦ continuous_subtype_val)).subtype_mk fun t ↦
          (mem_unitSquare _).mpr fun _ ↦ t.2)⟩ := by
  unfold unitSquareDiag; rfl

/-- Coordinate evaluation of `unitSquareDiag`. -/
@[simp, grind =]
theorem unitSquareDiag_coe_apply (t : I) (k : Fin 2) :
    (unitSquareDiag t : EuclideanSpace ℝ (Fin 2)) k = (t : ℝ) := by
  unfold unitSquareDiag; rfl

/-- Continuous map $y \mapsto y_0^2$ from `unitSquare` onto $I = [0, 1]$. -/
def unitSquareFirstSq : C(unitSquare, I) :=
  ⟨fun y : unitSquare ↦
      ⟨((y : EuclideanSpace ℝ (Fin 2)) 0) ^ 2,
        ⟨sq_nonneg _, by
          have h0 : 0 ≤ (y : EuclideanSpace ℝ (Fin 2)) 0 := (y.2 0).1
          have h1 : (y : EuclideanSpace ℝ (Fin 2)) 0 ≤ 1 := (y.2 0).2
          nlinarith⟩⟩,
    (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_subtype_val).pow 2).subtype_mk
      _⟩

/-- Definitional formula for `Papers.arxiv_2302_04779.unitSquareFirstSq`. -/
theorem unitSquareFirstSq_def :
    unitSquareFirstSq =
      ⟨fun y : unitSquare ↦
          ⟨((y : EuclideanSpace ℝ (Fin 2)) 0) ^ 2,
            ⟨sq_nonneg _, by
              have h0 : 0 ≤ (y : EuclideanSpace ℝ (Fin 2)) 0 := (y.2 0).1
              have h1 : (y : EuclideanSpace ℝ (Fin 2)) 0 ≤ 1 := (y.2 0).2
              nlinarith⟩⟩,
        (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp
          continuous_subtype_val).pow 2).subtype_mk _⟩ := by
  unfold unitSquareFirstSq; rfl

/-- Real-value evaluation of `unitSquareFirstSq`. -/
@[simp, grind =]
theorem unitSquareFirstSq_coe_apply (y : unitSquare) :
    (unitSquareFirstSq y : ℝ) = ((y : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 := by
  unfold unitSquareFirstSq; rfl

/-- Two-dimensional non-identity limit operator $A(f)(y_0, y_1) = f(y_0^2, y_0^2)$ on
$C([0, 1]^2, \mathbb{R})$. -/
def planarLimitOp (f : C(unitSquare, ℝ)) : C(unitSquare, ℝ) :=
  f.comp (unitSquareDiag.comp unitSquareFirstSq)

/-- Definitional unfolding of `Papers.arxiv_2302_04779.planarLimitOp`. -/
theorem planarLimitOp_def (f : C(unitSquare, ℝ)) :
    planarLimitOp f = f.comp (unitSquareDiag.comp unitSquareFirstSq) := by
  unfold planarLimitOp; rfl

/-- Pointwise evaluation of `Papers.arxiv_2302_04779.planarLimitOp`. -/
@[simp, grind =]
theorem planarLimitOp_apply (f : C(unitSquare, ℝ)) (y : unitSquare) :
    planarLimitOp f y = f (unitSquareDiag (unitSquareFirstSq y)) := by
  unfold planarLimitOp; rfl

/-- `planarLimitOp` is distinct from the identity operator on $C([0, 1]^2, \mathbb{R})$. -/
theorem planarLimitOp_coordProj_zero_ne :
    planarLimitOp (coordProj unitSquare 0) ≠ coordProj unitSquare 0 := by
  intro hEq
  let y₀ : unitSquare := unitSquareDiag ⟨1 / 2, by norm_num⟩
  have hval := congrArg (fun g : C(unitSquare, ℝ) ↦ g y₀) hEq
  simp only [planarLimitOp_apply, coordProj_apply, unitSquareDiag_coe_apply,
    unitSquareFirstSq_coe_apply, y₀] at hval
  norm_num at hval

/-- `planarLimitOp` is unital ($A(1) = 1$). -/
theorem isUnital_planarLimitOp : IsUnital planarLimitOp := by
  ext y
  rfl

/-- Pointwise strict positivity $A(1)(y) > 0$ for `planarLimitOp` on `unitSquare`. -/
theorem planarLimitOp_one_pos (y : unitSquare) : 0 < planarLimitOp 1 y :=
  zero_lt_one

/-- `planarLimitOp` is weakly nonlinear. -/
theorem isWeaklyNonlinear_planarLimitOp : IsWeaklyNonlinear planarLimitOp :=
  IsWeaklyNonlinear.of_linearMap
    (ContinuousMap.compRightAlgHom ℝ ℝ (unitSquareDiag.comp unitSquareFirstSq)).toLinearMap

/-- `planarLimitOp` is monotone. -/
theorem monotone_planarLimitOp : Monotone planarLimitOp :=
  fun _ _ hfg y ↦ hfg (unitSquareDiag (unitSquareFirstSq y))

/-- `planarLimitOp` satisfies the two-dimensional quadratic Korovkin moment identity
$A(1) A(\mathrm{pr}_0^2 + \mathrm{pr}_1^2) = A(-\mathrm{pr}_0)^2 + A(-\mathrm{pr}_1)^2$ on
`unitSquare`. -/
theorem planarLimitOp_hypA :
    planarLimitOp 1 * planarLimitOp (sumCoordProjSq unitSquare) =
      ∑ k : Fin 2, planarLimitOp (-coordProj unitSquare k) ^ 2 := by
  ext y
  simp [Fin.sum_univ_two]
  ring

/-- Sequence of genuinely nonlinear operators $T_n : C([0, 1]^2, \mathbb{R}) \to
C([0, 1]^2, \mathbb{R})$ defined by pulling back along the diagonal, applying
`maxBernsteinOp (.id I) (n + 1)`, and precomposing with `unitSquareFirstSq`. -/
noncomputable def planarMaxBernsteinOp (n : ℕ) (f : C(unitSquare, ℝ)) : C(unitSquare, ℝ) :=
  (maxBernsteinOp (.id I) (n + 1) (f.comp unitSquareDiag)).comp unitSquareFirstSq

/-- Definitional unfolding of `Papers.arxiv_2302_04779.planarMaxBernsteinOp`. -/
theorem planarMaxBernsteinOp_def (n : ℕ) (f : C(unitSquare, ℝ)) :
    planarMaxBernsteinOp n f =
      (maxBernsteinOp (.id I) (n + 1) (f.comp unitSquareDiag)).comp unitSquareFirstSq := by
  unfold planarMaxBernsteinOp; rfl

/-- Pointwise evaluation of `Papers.arxiv_2302_04779.planarMaxBernsteinOp`. -/
@[simp, grind =]
theorem planarMaxBernsteinOp_apply (n : ℕ) (f : C(unitSquare, ℝ)) (y : unitSquare) :
    planarMaxBernsteinOp n f y =
      maxBernsteinOp (.id I) (n + 1) (f.comp unitSquareDiag) (unitSquareFirstSq y) := by
  unfold planarMaxBernsteinOp; rfl

/-- Each operator `planarMaxBernsteinOp n` is genuinely nonlinear (non-additive) on
$C([0, 1]^2, \mathbb{R})$. -/
theorem exists_planarMaxBernsteinOp_add_ne (n : ℕ) :
    ∃ f g : C(unitSquare, ℝ),
      planarMaxBernsteinOp n (f + g) ≠ planarMaxBernsteinOp n f + planarMaxBernsteinOp n g := by
  obtain ⟨f₀, g₀, hne⟩ := exists_maxBernsteinOp_id_add_ne (n := n + 1) (by omega)
  let proj0 : C(unitSquare, I) :=
    ⟨fun y : unitSquare ↦ ⟨(y : EuclideanSpace ℝ (Fin 2)) 0, y.2 0⟩,
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_subtype_val).subtype_mk _⟩
  have hsec : ∀ h : C(I, ℝ), (h.comp proj0).comp unitSquareDiag = h := fun h ↦ by
    ext t
    rfl
  refine ⟨f₀.comp proj0, g₀.comp proj0, fun hEq ↦ hne ?_⟩
  ext t
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  let s : I := ⟨√(t : ℝ), ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr ht1⟩⟩
  let y : unitSquare := unitSquareDiag s
  have hfirst : unitSquareFirstSq y = t := by
    ext
    simp [y, s, Real.sq_sqrt ht0]
  have hval := congrArg (fun u : C(unitSquare, ℝ) ↦ u y) hEq
  have hadd_comp : (f₀.comp proj0 + g₀.comp proj0).comp unitSquareDiag = f₀ + g₀ := by
    ext u
    rfl
  simp only [planarMaxBernsteinOp_def, ContinuousMap.add_apply, ContinuousMap.comp_apply,
    hadd_comp, hsec f₀, hsec g₀, hfirst] at hval
  exact hval

/-- Each `planarMaxBernsteinOp n` is unital. -/
theorem isUnital_planarMaxBernsteinOp (n : ℕ) : IsUnital (planarMaxBernsteinOp n) := by
  rw [isUnital_iff, planarMaxBernsteinOp_def]
  have h1 : (1 : C(unitSquare, ℝ)).comp unitSquareDiag = 1 := by ext; rfl
  rw [h1, maxBernsteinOp_one]
  ext
  rfl

/-- Each `planarMaxBernsteinOp n` is monotone. -/
theorem monotone_planarMaxBernsteinOp (n : ℕ) : Monotone (planarMaxBernsteinOp n) :=
  fun _ _ hfg y ↦
    maxBernsteinOp_mono (.id I) (n + 1) (fun t ↦ hfg (unitSquareDiag t)) (unitSquareFirstSq y)

/-- Each `planarMaxBernsteinOp n` is weakly nonlinear. -/
theorem isWeaklyNonlinear_planarMaxBernsteinOp (n : ℕ) :
    IsWeaklyNonlinear (planarMaxBernsteinOp n) := by
  let pullDiag : C(unitSquare, ℝ) →ₗ[ℝ] C(I, ℝ) :=
    (ContinuousMap.compRightAlgHom ℝ ℝ unitSquareDiag).toLinearMap
  let pullSq : C(I, ℝ) →ₗ[ℝ] C(unitSquare, ℝ) :=
    (ContinuousMap.compRightAlgHom ℝ ℝ unitSquareFirstSq).toLinearMap
  have hDiag_wn : IsWeaklyNonlinear pullDiag := IsWeaklyNonlinear.of_linearMap pullDiag
  have hDiag_u : IsUnital pullDiag := by ext; rfl
  have hSq_wn : IsWeaklyNonlinear pullSq := IsWeaklyNonlinear.of_linearMap pullSq
  have hSq_mono : Monotone pullSq := fun _ _ h y ↦ h (unitSquareFirstSq y)
  have hmid_wn : IsWeaklyNonlinear (maxBernsteinOp (.id I) (n + 1) ∘ pullDiag) :=
    (isWeaklyNonlinear_maxBernsteinOp (.id I) (n + 1)).comp
      (maxBernsteinOp_mono (.id I) (n + 1)) hDiag_wn hDiag_u
  have hmid_u : IsUnital (maxBernsteinOp (.id I) (n + 1) ∘ pullDiag) :=
    (isUnital_maxBernsteinOp (.id I) (n + 1)).comp hDiag_u
  exact hSq_wn.comp hSq_mono hmid_wn hmid_u

/-- Quantitative nonlinear Shisha–Mond–Korovkin bound (`norm_sub_le_korovkin_quantitative`)
instantiated on the two-dimensional nonlinear sequence `planarMaxBernsteinOp` and non-identity
target operator `planarLimitOp` over $[0, 1]^2$. -/
theorem norm_planarMaxBernsteinOp_sub_le (f : C(unitSquare, ℝ)) (n : ℕ) :
    ‖planarMaxBernsteinOp n f - planarLimitOp f‖ ≤
      korovkinConst planarLimitOp *
        (‖planarMaxBernsteinOp n 1 - planarLimitOp 1‖ * ‖planarLimitOp f‖ +
          (‖planarMaxBernsteinOp n 1 * planarLimitOp 1‖ + 1) *
            Metric.modulusOfContinuity f
              (korovkinModulusScale (planarMaxBernsteinOp n) planarLimitOp)) :=
  norm_sub_le_korovkin_quantitative isCompact_unitSquare convex_unitSquare unitSquare_coord_nonneg
    planarMaxBernsteinOp planarLimitOp
    isWeaklyNonlinear_planarMaxBernsteinOp monotone_planarMaxBernsteinOp
    isWeaklyNonlinear_planarLimitOp monotone_planarLimitOp planarLimitOp_one_pos f n

/-- Uniform convergence `planarMaxBernsteinOp n f → planarLimitOp f` on $[0, 1]^2$ for every
$f \in C([0, 1]^2, \mathbb{R})$, deduced via `forall_tendsto_iff_testSet` from convergence on the
four Korovkin test functions. -/
theorem tendsto_planarMaxBernsteinOp (f : C(unitSquare, ℝ)) :
    Tendsto (fun n ↦ planarMaxBernsteinOp n f) atTop (𝓝 (planarLimitOp f)) := by
  refine (forall_tendsto_iff_testSet isCompact_unitSquare unitSquare_coord_nonneg
    planarMaxBernsteinOp planarLimitOp
    isWeaklyNonlinear_planarMaxBernsteinOp monotone_planarMaxBernsteinOp
    isWeaklyNonlinear_planarLimitOp monotone_planarLimitOp
    planarLimitOp_one_pos planarLimitOp_hypA).mpr ⟨?_, ?_, ?_⟩ f
  · refine tendsto_const_nhds.congr fun n ↦ ?_
    rw [isUnital_planarLimitOp.map_one, (isUnital_planarMaxBernsteinOp n).map_one]
  · intro k
    refine tendsto_const_nhds.congr fun n ↦ ?_
    have hdiag : (-coordProj unitSquare k).comp unitSquareDiag = -unitIntervalMonomial 1 := by
      ext t
      simp
    rw [planarMaxBernsteinOp_def, hdiag,
      maxBernsteinOp_neg_monomial_one (.id I) (by omega : 1 ≤ n + 1)]
    ext y
    simp
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    let g₂ : C(I, ℝ) := (2 : ℝ) • unitIntervalMonomial 2
    have hdiag_sq : (sumCoordProjSq unitSquare).comp unitSquareDiag = g₂ := by
      ext t
      simp [g₂]
    have hlim_I : Tendsto (fun n ↦ ‖maxBernsteinOp (.id I) (n + 1) g₂ - g₂‖) atTop (𝓝 0) := by
      have h0 : Tendsto (fun m ↦ ‖maxBernsteinOp (.id I) m g₂ - compOp (.id I) g₂‖)
          atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_maxBernsteinOp (.id I) g₂)
      have hid : compOp (.id I) g₂ = g₂ := by ext x; simp
      rw [hid] at h0
      exact h0.comp (tendsto_add_atTop_nat 1)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim_I
    refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun y ↦ ?_
    have hpt : (planarMaxBernsteinOp n (sumCoordProjSq unitSquare) -
        planarLimitOp (sumCoordProjSq unitSquare)) y =
        (maxBernsteinOp (.id I) (n + 1) g₂ - g₂) (unitSquareFirstSq y) := by
      simp only [ContinuousMap.sub_apply, planarMaxBernsteinOp_def, ContinuousMap.comp_apply,
        hdiag_sq, planarLimitOp_apply]
      congr 1
      simp [g₂]
    rw [hpt]
    exact (maxBernsteinOp (.id I) (n + 1) g₂ - g₂).norm_coe_le_norm (unitSquareFirstSq y)

end PlanarBenchmark

/-! ### 5. Non-unital univariate nonlinear intended-domain witness (Corollary 1,
  Theorem 2) -/

section NonUnitalWitness

/-- Non-unital target operator $A(f) = 2 f$ on $C([0, 1], \mathbb{R})$ with $A(1) = 2$ and
positivity constant $M = \mathrm{korovkinConst}\,A = 1/2 \ne 1$. -/
def nonUnitalLimitOp (f : C(I, ℝ)) : C(I, ℝ) := (2 : ℝ) • compOp (.id I) f

/-- Definitional unfolding of `Papers.arxiv_2302_04779.nonUnitalLimitOp`. -/
theorem nonUnitalLimitOp_def (f : C(I, ℝ)) : nonUnitalLimitOp f = (2 : ℝ) • compOp (.id I) f := by
  unfold nonUnitalLimitOp; rfl

/-- Pointwise evaluation of `Papers.arxiv_2302_04779.nonUnitalLimitOp`. -/
@[simp, grind =]
theorem nonUnitalLimitOp_apply (f : C(I, ℝ)) (x : I) : nonUnitalLimitOp f x = 2 * f x := by
  unfold nonUnitalLimitOp; simp

/-- Sequence of non-unital, genuinely nonlinear operators
$T_n(f) = (2 + (n + 1)^{-1}) \max\{B_{n+1}(f), B_{n+2}(f)\}$ on $C([0, 1], \mathbb{R})$
satisfying $T_n(1) \ne A(1)$ for every $n \in \mathbb{N}$. -/
noncomputable def nonUnitalSeqOp (n : ℕ) (f : C(I, ℝ)) : C(I, ℝ) :=
  (2 + ((n : ℝ) + 1)⁻¹) • maxBernsteinOp (.id I) (n + 1) f

/-- Definitional unfolding of `Papers.arxiv_2302_04779.nonUnitalSeqOp`. -/
theorem nonUnitalSeqOp_def (n : ℕ) (f : C(I, ℝ)) :
    nonUnitalSeqOp n f = (2 + ((n : ℝ) + 1)⁻¹) • maxBernsteinOp (.id I) (n + 1) f := by
  unfold nonUnitalSeqOp; rfl

/-- Pointwise evaluation of `Papers.arxiv_2302_04779.nonUnitalSeqOp`. -/
@[simp, grind =]
theorem nonUnitalSeqOp_apply (n : ℕ) (f : C(I, ℝ)) (x : I) :
    nonUnitalSeqOp n f x = (2 + ((n : ℝ) + 1)⁻¹) * maxBernsteinOp (.id I) (n + 1) f x := by
  unfold nonUnitalSeqOp; simp

/-- Pointwise strict positivity $A(1)(x) > 0$ for `nonUnitalLimitOp`. -/
theorem nonUnitalLimitOp_one_pos (x : I) : 0 < nonUnitalLimitOp 1 x := by
  simp only [nonUnitalLimitOp_apply, ContinuousMap.one_apply, mul_one]; norm_num

/-- Positivity constant $M = \mathrm{korovkinConst}\,\mathrm{nonUnitalLimitOp} = 1/2 \ne 1$. -/
theorem korovkinConst_nonUnitalLimitOp : korovkinConst nonUnitalLimitOp = 1 / 2 := by
  have hrng : Set.range (nonUnitalLimitOp 1) = {(2 : ℝ)} := by
    ext r
    simp only [mem_range, nonUnitalLimitOp_apply, ContinuousMap.one_apply, mul_one,
      mem_singleton_iff]
    exact ⟨fun ⟨_, hx⟩ ↦ hx.symm, fun hr ↦ ⟨0, hr.symm⟩⟩
  rw [korovkinConst_def, hrng, csInf_singleton, one_div]

/-- Each `nonUnitalSeqOp n` satisfies $T_n(1) \ne A(1)$. -/
theorem nonUnitalSeqOp_one_ne_limit (n : ℕ) : nonUnitalSeqOp n 1 ≠ nonUnitalLimitOp 1 := by
  intro hEq
  have hval := congrArg (fun g : C(I, ℝ) ↦ g 0) hEq
  simp only [nonUnitalSeqOp_apply, nonUnitalLimitOp_apply, maxBernsteinOp_one,
    ContinuousMap.one_apply, mul_one] at hval
  have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
  linarith

/-- `nonUnitalLimitOp` is weakly nonlinear. -/
theorem isWeaklyNonlinear_nonUnitalLimitOp : IsWeaklyNonlinear nonUnitalLimitOp :=
  isWeaklyNonlinear_iff.mpr
    ⟨⟨fun f g ↦ ContinuousMap.le_def.mpr fun x ↦ by simp; linarith,
      fun c _ f ↦ by ext x; simp; ring⟩,
      fun f α _ ↦ by ext x; simp; ring⟩

/-- `nonUnitalLimitOp` is monotone. -/
theorem monotone_nonUnitalLimitOp : Monotone nonUnitalLimitOp :=
  fun _ _ hfg ↦ ContinuousMap.le_def.mpr fun x ↦ by
    simp only [nonUnitalLimitOp_apply]
    exact mul_le_mul_of_nonneg_left (hfg x) zero_le_two

/-- Each `nonUnitalSeqOp n` is weakly nonlinear. -/
theorem isWeaklyNonlinear_nonUnitalSeqOp (n : ℕ) : IsWeaklyNonlinear (nonUnitalSeqOp n) := by
  have hc : (0 : ℝ) ≤ 2 + ((n : ℝ) + 1)⁻¹ := by positivity
  refine isWeaklyNonlinear_iff.mpr
    ⟨⟨fun f g ↦ ContinuousMap.le_def.mpr fun x ↦ ?_, fun a ha f ↦ ?_⟩, fun f α _ ↦ ?_⟩
  · simp only [nonUnitalSeqOp_apply, ContinuousMap.add_apply, ← mul_add]
    exact mul_le_mul_of_nonneg_left (maxBernsteinOp_subadditive (.id I) (n + 1) f g x) hc
  · ext x
    simp [maxBernsteinOp_smul_of_nonneg (.id I) (n + 1) ha f]
    ring
  · ext x
    simp [maxBernsteinOp_add_const (.id I) (n + 1) f α, maxBernsteinOp_one]
    ring

/-- Each `nonUnitalSeqOp n` is monotone. -/
theorem monotone_nonUnitalSeqOp (n : ℕ) : Monotone (nonUnitalSeqOp n) :=
  fun _ _ hfg ↦ ContinuousMap.le_def.mpr fun x ↦ by
    simp only [nonUnitalSeqOp_apply]
    exact mul_le_mul_of_nonneg_left (maxBernsteinOp_mono (.id I) (n + 1) hfg x) (by positivity)

/-- Each `nonUnitalSeqOp n` is genuinely nonlinear (non-additive) on $C([0, 1], \mathbb{R})$. -/
theorem exists_nonUnitalSeqOp_add_ne (n : ℕ) :
    ∃ f g : C(I, ℝ), nonUnitalSeqOp n (f + g) ≠ nonUnitalSeqOp n f + nonUnitalSeqOp n g := by
  obtain ⟨f, g, hne⟩ := exists_maxBernsteinOp_id_add_ne (n := n + 1) (by omega)
  have hc : (0 : ℝ) < 2 + ((n : ℝ) + 1)⁻¹ := by positivity
  refine ⟨f, g, fun hEq ↦ hne (smul_right_injective _ hc.ne' ?_)⟩
  simpa only [nonUnitalSeqOp_def, smul_add] using hEq

/-- Non-unital instantiation of Corollary 1 (`norm_sub_le_korovkin_unitInterval`) with
$M = 1/2 \ne 1$ and $T_n(1) \ne A(1)$. -/
theorem norm_nonUnitalSeqOp_sub_le (f : C(I, ℝ)) (n : ℕ) :
    ‖nonUnitalSeqOp n f - nonUnitalLimitOp f‖ ≤
      (1 / 2 : ℝ) *
        (‖nonUnitalSeqOp n 1 - nonUnitalLimitOp 1‖ * ‖nonUnitalLimitOp f‖ +
          (‖nonUnitalSeqOp n 1 * nonUnitalLimitOp 1‖ + 1) *
            Metric.modulusOfContinuity f
              (korovkinModulusScaleIcc01 (nonUnitalSeqOp n) nonUnitalLimitOp)) := by
  have h := norm_sub_le_korovkin_unitInterval nonUnitalSeqOp nonUnitalLimitOp
    isWeaklyNonlinear_nonUnitalSeqOp monotone_nonUnitalSeqOp
    isWeaklyNonlinear_nonUnitalLimitOp monotone_nonUnitalLimitOp
    nonUnitalLimitOp_one_pos f n
  rwa [korovkinConst_nonUnitalLimitOp] at h

end NonUnitalWitness

attribute [nolint defsWithUnderscore]
  unitSquare unitSquareDiag unitSquareFirstSq planarLimitOp planarMaxBernsteinOp
  nonUnitalLimitOp nonUnitalSeqOp

end Papers.arxiv_2302_04779
