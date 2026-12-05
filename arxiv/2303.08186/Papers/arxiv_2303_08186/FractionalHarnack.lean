module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateusz Dembny, Mikołaj Sierżęga, "A sharp
   Harnack bound for a nonlocal heat equation", arXiv:2303.08186,
   https://arxiv.org/abs/2303.08186. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mateusz Dembny and Mikołaj Sierżęga,
"A sharp Harnack bound for a nonlocal heat equation", arXiv:2303.08186 (v1),
https://arxiv.org/abs/2303.08186. Original paper copyright (c) 2023 Mateusz Dembny,
Mikołaj Sierżęga, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2303_08186/README.md.
-/

public import PaperLib.Analysis.PDE.FractionalHeat.Widder
public import Papers.arxiv_2303_08186.FractionalKernelRatio

/-!
# Sharp Double-Sided Fractional Harnack Bounds via Widder Representation

This module formalizes the fractional Cauchy–Poisson Harnack inequalities and supporting analytical
results in Mateusz Dembny and Mikołaj Sierżęga, *"A sharp Harnack bound for a nonlocal heat
equation"*, `arXiv:2303.08186v1`:

1. **Fundamental solution regularity**: `contDiffOn_cauchyHeatKernel1D`,
   `isSmoothFracHeatSolution1D_cauchyHeatKernel1D`, and
   `isGlobalStrongFracHeatSolution1D_cauchyHeatKernel1D`
   for `(x, t) ↦ cauchyHeatKernel1D (x - x₀) t`.
2. **Widder representation, uniqueness, and interior smoothness (`\label{rep}`, Theorem 2.1)**:
   `fracHeat_widder_semigroup_representation`, `fracHeat_widder_representation`,
   `fracHeat_widder_uniqueness`, and `fracHeat_interior_smoothness` for nonnegative strong
   solutions of `∂_t v + (-Δ)^{1/2} v = 0` on `ℝ × [τ, T)`.
3. **One-sided fractional Harnack bound (`\label{lowharnack}`, Theorem 2.3)**:
   `one_sided_fractional_harnack_bound_of_isClassical`, `one_sided_fractional_harnack_bound`, and
   `one_sided_fractional_harnack_bound_global` for positive solutions on `ℝ × (0, T)` and
   `ℝ × (0, ∞)` with `0 < t₁ < t₂`.
4. **Sharp double-sided fractional Harnack bound (`\label{FLY}`, Theorem 2.4)**:
   - Smooth multiplier form (`sharp_fractional_harnack_bound`,
     `sharp_fractional_harnack_bound_of_isSmooth`, `sharp_fractional_harnack_bound_global`,
     `sharp_fractional_harnack_bound_global_of_isSmooth`) valid for all `x₁, x₂ : ℝ` and unordered
     `0 < t₁, t₂ < T`.
   - Repaired `C_*`, `C^*` constant form (`sharp_fractional_harnack_bound_const_form`) with
     prefactor `t₂ / t₁`, critical-point ratios `C_* = (x₁ - x_*) / (x₂ - x_*)` and
     `C^* = (x₁ - x^*) / (x₂ - x^*)`, and kernel evaluations at `x_*` and `x^*`.
   - Exact attainment on fundamental solutions:
     `cauchyHeatKernel1D_attains_fractional_harnack_lower` and
     `cauchyHeatKernel1D_attains_fractional_harnack_upper`, plus a concrete global smooth positive
     counterexample (`paper_inverted_prefactor_upper_bound_counterexample`) refuting the paper's
     inverted prefactor `(t₁ / t₂) * C^*`.
5. **Global continuation and Cauchy–Poisson semigroup identity (Section 3)**:
   `isGlobalStrongFracHeatSolution1D_of_isSmoothFracHeatSolution1D` and
   `eq_cauchyPoissonSemigroup1D_of_isSmoothFracHeatSolution1D_of_nonneg`.

## Main declarations

* `Papers.arxiv_2303_08186.isSmoothFracHeatSolution1D_cauchyHeatKernel1D`,
  `Papers.arxiv_2303_08186.isGlobalStrongFracHeatSolution1D_cauchyHeatKernel1D`
* `Papers.arxiv_2303_08186.fracHeat_widder_representation`,
  `Papers.arxiv_2303_08186.fracHeat_widder_uniqueness`,
  `Papers.arxiv_2303_08186.fracHeat_interior_smoothness`
* `Papers.arxiv_2303_08186.one_sided_fractional_harnack_bound`,
  `Papers.arxiv_2303_08186.one_sided_fractional_harnack_bound_global`
* `Papers.arxiv_2303_08186.sharp_fractional_harnack_bound`,
  `Papers.arxiv_2303_08186.sharp_fractional_harnack_bound_global`,
  `Papers.arxiv_2303_08186.sharp_fractional_harnack_bound_const_form`,
  `Papers.arxiv_2303_08186.cauchyHeatKernel1D_attains_fractional_harnack_lower`,
  `Papers.arxiv_2303_08186.cauchyHeatKernel1D_attains_fractional_harnack_upper`,
  `Papers.arxiv_2303_08186.paper_inverted_prefactor_upper_bound_counterexample`
* `Papers.arxiv_2303_08186.isGlobalStrongFracHeatSolution1D_of_isSmoothFracHeatSolution1D`,
  `Papers.arxiv_2303_08186.eq_cauchyPoissonSemigroup1D_of_isSmoothFracHeatSolution1D_of_nonneg`

## Source correspondence

* Section 2 (`main.tex`, `arXiv:2303.08186v1`, lines 304–318): Theorem 2.1,
  `fracHeat_widder_semigroup_representation`, `fracHeat_widder_representation`,
  `fracHeat_widder_uniqueness`, `fracHeat_interior_smoothness`.
* Section 2 (`main.tex`, `arXiv:2303.08186v1`, lines 365–387): Theorem 2.3,
  `one_sided_fractional_harnack_bound_of_isClassical`, `one_sided_fractional_harnack_bound`,
  `one_sided_fractional_harnack_bound_global`.
* Section 2 (`main.tex`, `arXiv:2303.08186v1`, lines 404–613): Theorem 2.4,
  `sharp_fractional_harnack_bound`, `sharp_fractional_harnack_bound_of_isSmooth`,
  `sharp_fractional_harnack_bound_global`, `sharp_fractional_harnack_bound_const_form`,
  `cauchyHeatKernel1D_attains_fractional_harnack_lower`,
  `cauchyHeatKernel1D_attains_fractional_harnack_upper`,
  `paper_inverted_prefactor_upper_bound_counterexample`.
* Section 3 (`main.tex`, `arXiv:2303.08186v1`, line 617):
  `isGlobalStrongFracHeatSolution1D_of_isSmoothFracHeatSolution1D`,
  `eq_cauchyPoissonSemigroup1D_of_isSmoothFracHeatSolution1D_of_nonneg`.

## Formalization Notes

* **Temporal prefactor in lines 408, 427, 459, 548, 602, and 606 (`arXiv:2303.08186v1`)**: The
  paper states `\label{FLY}` with `(t₁ / t₂) * C_* ≤ u(x₂, t₂) / u(x₁, t₁) ≤ (t₁ / t₂) * C^*` and
  `k(x₂ - x^*, t₂) / k(x₁ - x^*, t₁) = (t₁ / t₂) * C^*`, arising from inverting
  `(t₂ - τ) / (t₁ - τ)` to `(t₁ - τ) / (t₂ - τ)` on line 548 when multiplying lines 471 and 536.
  Theorem
  `paper_inverted_prefactor_upper_bound_counterexample` constructs an explicit smooth positive
  global fundamental solution violating the upper bound `(t₁ / t₂) * C^*`, and
  `sharp_fractional_harnack_bound_const_form` establishes the repaired bound with prefactor
  `t₂ / t₁`.
* **Coincident spatial points `x₁ = x₂` (lines 412–415 and 522–525, `arXiv:2303.08186v1`)**: When
  `x₁ = x₂`, `C_*` (for `t₂ ≥ t₁`) and `C^*` (for `t₂ ≤ t₁`) have `0 / 0` form and the kernel
  ratio is non-constant for `t₁ ≠ t₂`. Theorems `sharp_fractional_harnack_bound` and
  `sharp_fractional_harnack_bound_global` formulate the bound via the rationalized multipliers
  `fracHarnackMultiplierLower` and `fracHarnackMultiplierUpper`, valid for all `x₁, x₂ ∈ ℝ`.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_08186

open PaperLib.PDE

open Filter MeasureTheory Set
open scoped Topology ContDiff

/-! ### 1. Fundamental solution regularity and positivity -/

section FundamentalSolution

/-- Joint `C^∞` smoothness of the shifted Cauchy–Poisson heat kernel
`(x, t) ↦ cauchyHeatKernel1D (x - x₀) t` on the upper half-plane `ℝ × (0, ∞)`. -/
theorem contDiffOn_cauchyHeatKernel1D (x₀ : ℝ) :
    ContDiffOn ℝ ∞ (Function.uncurry fun x t ↦ cauchyHeatKernel1D (x - x₀) t)
      (univ ×ˢ Ioi 0) := by
  have hnum : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ p.2) := contDiff_snd
  have hden : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ Real.pi * (p.2 ^ 2 + (p.1 - x₀) ^ 2)) :=
    contDiff_const.mul ((contDiff_snd.pow 2).add ((contDiff_fst.sub contDiff_const).pow 2))
  have hdiv : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ p.2 / (Real.pi * (p.2 ^ 2 + (p.1 - x₀) ^ 2)))
      (univ ×ˢ Ioi 0) :=
    hnum.contDiffOn.div hden.contDiffOn fun p hp ↦ by
      have ht : 0 < p.2 := hp.2
      positivity
  exact hdiv.congr fun p hp ↦ cauchyHeatKernel1D_eq_div hp.2.ne' (p.1 - x₀)

/-- For every source point `x₀ : ℝ` and horizon `T : ℝ`, `(x, t) ↦ cauchyHeatKernel1D (x - x₀) t`
is a smooth solution of `∂_t u + (-Δ)^{1/2} u = 0` on `ℝ × (0, T)`. -/
theorem isSmoothFracHeatSolution1D_cauchyHeatKernel1D (x₀ T : ℝ) :
    IsSmoothFracHeatSolution1D (fun x t ↦ cauchyHeatKernel1D (x - x₀) t) T := by
  rw [isSmoothFracHeatSolution1D_iff]
  exact ⟨(contDiffOn_cauchyHeatKernel1D x₀).mono (prod_mono Subset.rfl Ioo_subset_Ioi_self),
    fun x _ ht ↦ hasPVHalfLaplacian1DAt_cauchyHeatKernel1D_neg_deriv ht.1 x x₀⟩

/-- For every source point `x₀ : ℝ` and positive start time `δ > 0`,
`(x, t) ↦ cauchyHeatKernel1D (x - x₀) t` is a global strong solution on `ℝ × [δ, ∞)`. -/
theorem isGlobalStrongFracHeatSolution1D_cauchyHeatKernel1D (x₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    IsGlobalStrongFracHeatSolution1D (fun x t ↦ cauchyHeatKernel1D (x - x₀) t) δ :=
  isGlobalStrongFracHeatSolution1D_iff.mpr fun T _ ↦
    (isSmoothFracHeatSolution1D_cauchyHeatKernel1D x₀ T).isStrongFracHeatSolution1D hδ

end FundamentalSolution

/-! ### 2. Widder representation, uniqueness, and interior smoothness -/

section WidderRepresentation

/-- **Theorem 2.1 (`\label{rep}`, semigroup form)**: every nonnegative strong solution `v` of
`∂_t v + (-Δ)^{1/2} v = 0` on `ℝ × [τ, T)` coincides with its forward Cauchy–Poisson semigroup
extension `cauchyPoissonSemigroup1D τ (fun y ↦ v y τ)` throughout `ℝ × [τ, T)`. -/
theorem fracHeat_widder_semigroup_representation {v : ℝ → ℝ → ℝ} {τ T : ℝ}
    (hv : IsStrongFracHeatSolution1D v τ T) (hv_nn : ∀ x, ∀ r ∈ Ico τ T, 0 ≤ v x r)
    (x : ℝ) {t : ℝ} (ht : t ∈ Ico τ T) :
    v x t = cauchyPoissonSemigroup1D τ (fun y ↦ v y τ) x t :=
  eq_cauchyPoissonSemigroup1D_of_isStrongFracHeatSolution1D hv hv_nn x ht

/-- **Theorem 2.1 (`\label{rep}`, integral form)**: every nonnegative strong solution `v` of
`∂_t v + (-Δ)^{1/2} v = 0` on `ℝ × [τ, T)` satisfies
`v(x, t) = ∫ y, cauchyHeatKernel1D (x - y) (t - τ) * v(y, τ) dy` for `x ∈ ℝ`, `t ∈ (τ, T)`. -/
theorem fracHeat_widder_representation {v : ℝ → ℝ → ℝ} {τ T : ℝ}
    (hv : IsStrongFracHeatSolution1D v τ T) (hv_nn : ∀ x, ∀ r ∈ Ico τ T, 0 ≤ v x r)
    (x : ℝ) {t : ℝ} (ht : t ∈ Ioo τ T) :
    v x t = ∫ y, cauchyHeatKernel1D (x - y) (t - τ) * v y τ :=
  eq_integral_cauchyHeatKernel1D_of_isStrongFracHeatSolution1D hv hv_nn x ht

/-- **Theorem 2.1 (`\label{rep}`, uniqueness)**: two nonnegative strong solutions on `ℝ × [τ, T)`
sharing the same initial trace at `t = τ` agree identically on `ℝ × [τ, T)`. -/
theorem fracHeat_widder_uniqueness {v₁ v₂ : ℝ → ℝ → ℝ} {τ T : ℝ}
    (hv₁ : IsStrongFracHeatSolution1D v₁ τ T) (hv₁_nn : ∀ x, ∀ r ∈ Ico τ T, 0 ≤ v₁ x r)
    (hv₂ : IsStrongFracHeatSolution1D v₂ τ T) (hv₂_nn : ∀ x, ∀ r ∈ Ico τ T, 0 ≤ v₂ x r)
    (hinit : ∀ x, v₁ x τ = v₂ x τ) :
    EqOn (Function.uncurry v₁) (Function.uncurry v₂) (univ ×ˢ Ico τ T) :=
  eqOn_of_isStrongFracHeatSolution1D_of_nonneg hv₁ hv₁_nn hv₂ hv₂_nn hinit

/-- **Interior `C^∞` regularity (Section 2, line 318)**: every nonnegative strong solution `v` on
`ℝ × [τ, T)` is jointly `C^∞` on `ℝ × (τ, T)`. -/
theorem fracHeat_interior_smoothness {v : ℝ → ℝ → ℝ} {τ T : ℝ}
    (hv : IsStrongFracHeatSolution1D v τ T) (hv_nn : ∀ x, ∀ r ∈ Ico τ T, 0 ≤ v x r) :
    ContDiffOn ℝ ∞ (Function.uncurry v) (univ ×ˢ Ioo τ T) :=
  contDiffOn_of_isStrongFracHeatSolution1D_of_nonneg hv hv_nn

private lemma mul_le_of_isStrongFracHeatSolution1D_of_le_ratio {v : ℝ → ℝ → ℝ} {τ T t₁ t₂ : ℝ}
    (hv : IsStrongFracHeatSolution1D v τ T) (hv_nn : ∀ x, ∀ r ∈ Ico τ T, 0 ≤ v x r)
    (ht₁ : t₁ ∈ Ioo τ T) (ht₂ : t₂ ∈ Ioo τ T) (x₁ x₂ c : ℝ)
    (hbound : ∀ y : ℝ,
      c ≤ cauchyHeatKernel1D (x₂ - y) (t₂ - τ) / cauchyHeatKernel1D (x₁ - y) (t₁ - τ)) :
    c * v x₁ t₁ ≤ v x₂ t₂ := by
  have hint₁ := integrable_cauchyHeatKernel1D_mul_of_isStrongFracHeatSolution1D
    hv hv_nn le_rfl ht₁.1 ht₁.2 x₁
  have hint₂ := integrable_cauchyHeatKernel1D_mul_of_isStrongFracHeatSolution1D
    hv hv_nn le_rfl ht₂.1 ht₂.2 x₂
  rw [fracHeat_widder_representation hv hv_nn x₁ ht₁,
    fracHeat_widder_representation hv hv_nn x₂ ht₂, ← integral_const_mul]
  refine integral_mono (hint₁.const_mul c) hint₂ fun y ↦ ?_
  have hk₁_pos : 0 < cauchyHeatKernel1D (x₁ - y) (t₁ - τ) :=
    cauchyHeatKernel1D_pos (sub_pos.mpr ht₁.1) _
  have hv_τ_nn : 0 ≤ v y τ := hv_nn y τ ⟨le_rfl, ht₁.1.trans ht₁.2⟩
  have hratio := (le_div_iff₀ hk₁_pos).mp (hbound y)
  calc c * (cauchyHeatKernel1D (x₁ - y) (t₁ - τ) * v y τ)
      = (c * cauchyHeatKernel1D (x₁ - y) (t₁ - τ)) * v y τ := by ring
    _ ≤ cauchyHeatKernel1D (x₂ - y) (t₂ - τ) * v y τ :=
        mul_le_mul_of_nonneg_right hratio hv_τ_nn

private lemma le_mul_of_isStrongFracHeatSolution1D_of_ratio_le {v : ℝ → ℝ → ℝ} {τ T t₁ t₂ : ℝ}
    (hv : IsStrongFracHeatSolution1D v τ T) (hv_nn : ∀ x, ∀ r ∈ Ico τ T, 0 ≤ v x r)
    (ht₁ : t₁ ∈ Ioo τ T) (ht₂ : t₂ ∈ Ioo τ T) (x₁ x₂ c : ℝ)
    (hbound : ∀ y : ℝ,
      cauchyHeatKernel1D (x₂ - y) (t₂ - τ) / cauchyHeatKernel1D (x₁ - y) (t₁ - τ) ≤ c) :
    v x₂ t₂ ≤ c * v x₁ t₁ := by
  have hint₁ := integrable_cauchyHeatKernel1D_mul_of_isStrongFracHeatSolution1D
    hv hv_nn le_rfl ht₁.1 ht₁.2 x₁
  have hint₂ := integrable_cauchyHeatKernel1D_mul_of_isStrongFracHeatSolution1D
    hv hv_nn le_rfl ht₂.1 ht₂.2 x₂
  rw [fracHeat_widder_representation hv hv_nn x₁ ht₁,
    fracHeat_widder_representation hv hv_nn x₂ ht₂, ← integral_const_mul]
  refine integral_mono hint₂ (hint₁.const_mul c) fun y ↦ ?_
  have hk₁_pos : 0 < cauchyHeatKernel1D (x₁ - y) (t₁ - τ) :=
    cauchyHeatKernel1D_pos (sub_pos.mpr ht₁.1) _
  have hv_τ_nn : 0 ≤ v y τ := hv_nn y τ ⟨le_rfl, ht₁.1.trans ht₁.2⟩
  have hratio := (div_le_iff₀ hk₁_pos).mp (hbound y)
  calc cauchyHeatKernel1D (x₂ - y) (t₂ - τ) * v y τ
      ≤ (c * cauchyHeatKernel1D (x₁ - y) (t₁ - τ)) * v y τ :=
        mul_le_mul_of_nonneg_right hratio hv_τ_nn
    _ = c * (cauchyHeatKernel1D (x₁ - y) (t₁ - τ) * v y τ) := by ring

end WidderRepresentation

/-! ### 3. One-sided fractional Harnack bound -/

section OneSidedHarnack

/-- **Theorem 2.3 (`\label{lowharnack}`, classical solutions)**: for any positive classical
solution `u` of `∂_t u + (-Δ)^{1/2} u = 0` on `ℝ × (0, T)`, `0 < t₁ < t₂ < T`, and `x₁, x₂ : ℝ`,
`u(x₂, t₂) / u(x₁, t₁) ≥ (t₁ / t₂) * (1 / (1 + |x₂ - x₁|² / (t₂ - t₁)²))`. -/
theorem one_sided_fractional_harnack_bound_of_isClassical {u : ℝ → ℝ → ℝ} {T t₁ t₂ : ℝ}
    (hu : IsClassicalFracHeatSolution1D u T) (hpos : ∀ x, ∀ t ∈ Ioo 0 T, 0 < u x t)
    (ht₁ : 0 < t₁) (ht₁₂ : t₁ < t₂) (ht₂T : t₂ < T) (x₁ x₂ : ℝ) :
    (t₁ / t₂) * (1 / (1 + |x₂ - x₁| ^ 2 / (t₂ - t₁) ^ 2)) ≤ u x₂ t₂ / u x₁ t₁ := by
  let q : ℝ := 1 / (1 + |x₂ - x₁| ^ 2 / (t₂ - t₁) ^ 2)
  have hstep : ∀ τ ∈ Ioo 0 t₁, ((t₁ - τ) / (t₂ - τ)) * q * u x₁ t₁ ≤ u x₂ t₂ := by
    intro τ hτ
    have hu_strong := hu.isStrongFracHeatSolution1D hτ.1
    have hu_nn : ∀ x, ∀ r ∈ Ico τ T, 0 ≤ u x r :=
      fun x r hr ↦ (hpos x r ⟨hτ.1.trans_le hr.1, hr.2⟩).le
    refine mul_le_of_isStrongFracHeatSolution1D_of_le_ratio hu_strong hu_nn
      ⟨hτ.2, ht₁₂.trans ht₂T⟩ ⟨hτ.2.trans ht₁₂, ht₂T⟩ x₁ x₂ _ fun y ↦ ?_
    have hrat := cauchyHeatKernel1D_ratio_ge_inv_one_add
      (sub_pos.mpr hτ.2) (sub_lt_sub_right ht₁₂ τ) x₁ x₂ y
    rwa [show (t₂ - τ) - (t₁ - τ) = t₂ - t₁ by ring] at hrat
  have hden0 : t₂ - 0 ≠ 0 := by linarith
  have hcont : ContinuousAt (fun τ : ℝ ↦ ((t₁ - τ) / (t₂ - τ)) * q * u x₁ t₁) 0 :=
    ((ContinuousAt.div (by fun_prop) (by fun_prop) hden0).mul continuousAt_const).mul
      continuousAt_const
  have hlim := le_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_of_mem (Ioo_mem_nhdsGT ht₁) hstep)
  rw [sub_zero, sub_zero] at hlim
  exact (le_div_iff₀ (hpos x₁ t₁ ⟨ht₁, ht₁₂.trans ht₂T⟩)).mpr hlim

/-- **Theorem 2.3 (`\label{lowharnack}`, smooth solutions)**: for any smooth positive solution `u`
of `∂_t u + (-Δ)^{1/2} u = 0` on `ℝ × (0, T)`, `0 < t₁ < t₂ < T`, and `x₁, x₂ : ℝ`,
`u(x₂, t₂) / u(x₁, t₁) ≥ (t₁ / t₂) * (1 / (1 + |x₂ - x₁|² / (t₂ - t₁)²))`. -/
theorem one_sided_fractional_harnack_bound {u : ℝ → ℝ → ℝ} {T t₁ t₂ : ℝ}
    (hu : IsSmoothFracHeatSolution1D u T) (hpos : ∀ x, ∀ t ∈ Ioo 0 T, 0 < u x t)
    (ht₁ : 0 < t₁) (ht₁₂ : t₁ < t₂) (ht₂T : t₂ < T) (x₁ x₂ : ℝ) :
    (t₁ / t₂) * (1 / (1 + |x₂ - x₁| ^ 2 / (t₂ - t₁) ^ 2)) ≤ u x₂ t₂ / u x₁ t₁ :=
  one_sided_fractional_harnack_bound_of_isClassical hu.isClassicalFracHeatSolution1D
    hpos ht₁ ht₁₂ ht₂T x₁ x₂

/-- **Global one-sided fractional Harnack bound on `ℝ × (0, ∞)`** for `0 < t₁ < t₂`. -/
theorem one_sided_fractional_harnack_bound_global {u : ℝ → ℝ → ℝ} {t₁ t₂ : ℝ}
    (hu : ∀ T > 0, IsSmoothFracHeatSolution1D u T) (hpos : ∀ x, ∀ t > 0, 0 < u x t)
    (ht₁ : 0 < t₁) (ht₁₂ : t₁ < t₂) (x₁ x₂ : ℝ) :
    (t₁ / t₂) * (1 / (1 + |x₂ - x₁| ^ 2 / (t₂ - t₁) ^ 2)) ≤ u x₂ t₂ / u x₁ t₁ :=
  one_sided_fractional_harnack_bound (hu (t₂ + 1) (by linarith))
    (fun x s hs ↦ hpos x s hs.1) ht₁ ht₁₂ (lt_add_one t₂) x₁ x₂

end OneSidedHarnack

/-! ### 4. Sharp double-sided fractional Harnack bound -/

section SharpDoubleSidedHarnack

private lemma continuousAt_fracHarnackMultiplierLower_shift_zero {t₁ t₂ : ℝ} (ht₁ : 0 < t₁)
    (ht₂ : 0 < t₂) (x₁ x₂ : ℝ) :
    ContinuousAt (fun τ ↦ fracHarnackMultiplierLower x₁ x₂ (t₁ - τ) (t₂ - τ)) 0 := by
  simp only [fracHarnackMultiplierLower_def]
  have hdiscr : Continuous (fun τ : ℝ ↦ fracHarnackDiscr x₁ x₂ (t₁ - τ) (t₂ - τ)) := by
    simp only [fracHarnackDiscr_eq_sq]; fun_prop
  have hden_cont : Continuous (fun τ : ℝ ↦
      Real.sqrt (fracHarnackDiscr x₁ x₂ (t₁ - τ) (t₂ - τ)) + |x₂ - x₁| ^ 2 + (t₁ - τ) ^ 2 +
        (t₂ - τ) ^ 2) :=
    (((Real.continuous_sqrt.comp hdiscr).add continuous_const).add (by fun_prop)).add
      (by fun_prop)
  have hden0 :
      Real.sqrt (fracHarnackDiscr x₁ x₂ (t₁ - 0) (t₂ - 0)) + |x₂ - x₁| ^ 2 + (t₁ - 0) ^ 2 +
          (t₂ - 0) ^ 2 ≠ 0 := by rw [sub_zero, sub_zero]; positivity
  exact ContinuousAt.div (by fun_prop) hden_cont.continuousAt hden0

private lemma continuousAt_fracHarnackMultiplierUpper_shift_zero {t₁ t₂ : ℝ} (ht₁ : 0 < t₁)
    (ht₂ : 0 < t₂) (x₁ x₂ : ℝ) :
    ContinuousAt (fun τ ↦ fracHarnackMultiplierUpper x₁ x₂ (t₁ - τ) (t₂ - τ)) 0 := by
  simp only [fracHarnackMultiplierUpper_def]
  have hdiscr : Continuous (fun τ : ℝ ↦ fracHarnackDiscr x₁ x₂ (t₁ - τ) (t₂ - τ)) := by
    simp only [fracHarnackDiscr_eq_sq]; fun_prop
  have hnum_cont : Continuous (fun τ : ℝ ↦
      Real.sqrt (fracHarnackDiscr x₁ x₂ (t₁ - τ) (t₂ - τ)) + |x₂ - x₁| ^ 2 + (t₁ - τ) ^ 2 +
        (t₂ - τ) ^ 2) :=
    (((Real.continuous_sqrt.comp hdiscr).add continuous_const).add (by fun_prop)).add
      (by fun_prop)
  have hden0 : 2 * (t₁ - 0) * (t₂ - 0) ≠ 0 := by rw [sub_zero, sub_zero]; positivity
  exact ContinuousAt.div hnum_cont.continuousAt (by fun_prop) hden0

/-- **Theorem 2.4 (`\label{FLY}`, sharp double-sided fractional Harnack bound)**: for every
positive classical solution `u` of `∂_t u + (-Δ)^{1/2} u = 0` on `ℝ × (0, T)`, arbitrary
`0 < t₁, t₂ < T` (unordered or equal), and all `x₁, x₂ : ℝ`,
`M_*(x₁, x₂, t₁, t₂) ≤ u(x₂, t₂) / u(x₁, t₁) ≤ M^*(x₁, x₂, t₁, t₂)`. -/
theorem sharp_fractional_harnack_bound {u : ℝ → ℝ → ℝ} {T t₁ t₂ : ℝ}
    (hu : IsClassicalFracHeatSolution1D u T) (hpos : ∀ x, ∀ t ∈ Ioo 0 T, 0 < u x t)
    (ht₁ : t₁ ∈ Ioo 0 T) (ht₂ : t₂ ∈ Ioo 0 T) (x₁ x₂ : ℝ) :
    fracHarnackMultiplierLower x₁ x₂ t₁ t₂ ≤ u x₂ t₂ / u x₁ t₁ ∧
      u x₂ t₂ / u x₁ t₁ ≤ fracHarnackMultiplierUpper x₁ x₂ t₁ t₂ := by
  have hmin : 0 < min t₁ t₂ := lt_min ht₁.1 ht₂.1
  have hlow_τ : ∀ τ ∈ Ioo 0 (min t₁ t₂),
      fracHarnackMultiplierLower x₁ x₂ (t₁ - τ) (t₂ - τ) * u x₁ t₁ ≤ u x₂ t₂ := by
    intro τ hτ
    have hτt₁ : τ < t₁ := (lt_min_iff.mp hτ.2).1
    have hτt₂ : τ < t₂ := (lt_min_iff.mp hτ.2).2
    have hu_strong := hu.isStrongFracHeatSolution1D hτ.1
    have hu_nn : ∀ x, ∀ r ∈ Ico τ T, 0 ≤ u x r :=
      fun x r hr ↦ (hpos x r ⟨hτ.1.trans_le hr.1, hr.2⟩).le
    exact mul_le_of_isStrongFracHeatSolution1D_of_le_ratio hu_strong hu_nn
      ⟨hτt₁, ht₁.2⟩ ⟨hτt₂, ht₂.2⟩ x₁ x₂ _
      (fracHarnackMultiplierLower_le_cauchyHeatKernel1D_ratio
        (sub_pos.mpr hτt₁) (sub_pos.mpr hτt₂) x₁ x₂)
  have hup_τ : ∀ τ ∈ Ioo 0 (min t₁ t₂),
      u x₂ t₂ ≤ fracHarnackMultiplierUpper x₁ x₂ (t₁ - τ) (t₂ - τ) * u x₁ t₁ := by
    intro τ hτ
    have hτt₁ : τ < t₁ := (lt_min_iff.mp hτ.2).1
    have hτt₂ : τ < t₂ := (lt_min_iff.mp hτ.2).2
    have hu_strong := hu.isStrongFracHeatSolution1D hτ.1
    have hu_nn : ∀ x, ∀ r ∈ Ico τ T, 0 ≤ u x r :=
      fun x r hr ↦ (hpos x r ⟨hτ.1.trans_le hr.1, hr.2⟩).le
    exact le_mul_of_isStrongFracHeatSolution1D_of_ratio_le hu_strong hu_nn
      ⟨hτt₁, ht₁.2⟩ ⟨hτt₂, ht₂.2⟩ x₁ x₂ _
      (cauchyHeatKernel1D_ratio_le_fracHarnackMultiplierUpper
        (sub_pos.mpr hτt₁) (sub_pos.mpr hτt₂) x₁ x₂)
  have hcont_low : ContinuousAt
      (fun τ ↦ fracHarnackMultiplierLower x₁ x₂ (t₁ - τ) (t₂ - τ) * u x₁ t₁) 0 :=
    (continuousAt_fracHarnackMultiplierLower_shift_zero ht₁.1 ht₂.1 x₁ x₂).mul continuousAt_const
  have hcont_up : ContinuousAt
      (fun τ ↦ fracHarnackMultiplierUpper x₁ x₂ (t₁ - τ) (t₂ - τ) * u x₁ t₁) 0 :=
    (continuousAt_fracHarnackMultiplierUpper_shift_zero ht₁.1 ht₂.1 x₁ x₂).mul continuousAt_const
  have hlim_low := le_of_tendsto (hcont_low.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_of_mem (Ioo_mem_nhdsGT hmin) hlow_τ)
  have hlim_up := ge_of_tendsto (hcont_up.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_of_mem (Ioo_mem_nhdsGT hmin) hup_τ)
  simp only [sub_zero] at hlim_low hlim_up
  have hu₁_pos : 0 < u x₁ t₁ := hpos x₁ t₁ ht₁
  exact ⟨(le_div_iff₀ hu₁_pos).mpr hlim_low, (div_le_iff₀ hu₁_pos).mpr hlim_up⟩

/-- **Sharp double-sided fractional Harnack bound for smooth solutions on `ℝ × (0, T)`**. -/
theorem sharp_fractional_harnack_bound_of_isSmooth {u : ℝ → ℝ → ℝ} {T t₁ t₂ : ℝ}
    (hu : IsSmoothFracHeatSolution1D u T) (hpos : ∀ x, ∀ t ∈ Ioo 0 T, 0 < u x t)
    (ht₁ : t₁ ∈ Ioo 0 T) (ht₂ : t₂ ∈ Ioo 0 T) (x₁ x₂ : ℝ) :
    fracHarnackMultiplierLower x₁ x₂ t₁ t₂ ≤ u x₂ t₂ / u x₁ t₁ ∧
      u x₂ t₂ / u x₁ t₁ ≤ fracHarnackMultiplierUpper x₁ x₂ t₁ t₂ :=
  sharp_fractional_harnack_bound hu.isClassicalFracHeatSolution1D hpos ht₁ ht₂ x₁ x₂

/-- **Global sharp double-sided fractional Harnack bound** for positive classical solutions on
`ℝ × (0, ∞)` and arbitrary `t₁ > 0`, `t₂ > 0`. -/
theorem sharp_fractional_harnack_bound_global {u : ℝ → ℝ → ℝ} {t₁ t₂ : ℝ}
    (hu : ∀ T > 0, IsClassicalFracHeatSolution1D u T) (hpos : ∀ x, ∀ t > 0, 0 < u x t)
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (x₁ x₂ : ℝ) :
    fracHarnackMultiplierLower x₁ x₂ t₁ t₂ ≤ u x₂ t₂ / u x₁ t₁ ∧
      u x₂ t₂ / u x₁ t₁ ≤ fracHarnackMultiplierUpper x₁ x₂ t₁ t₂ := by
  let T : ℝ := max t₁ t₂ + 1
  exact sharp_fractional_harnack_bound (hu T (by positivity))
    (fun x s hs ↦ hpos x s hs.1) ⟨ht₁, lt_of_le_of_lt (le_max_left t₁ t₂) (lt_add_one _)⟩
    ⟨ht₂, lt_of_le_of_lt (le_max_right t₁ t₂) (lt_add_one _)⟩ x₁ x₂

/-- **Global sharp double-sided fractional Harnack bound** for smooth positive solutions on
`ℝ × (0, ∞)` and arbitrary `t₁ > 0`, `t₂ > 0`. -/
theorem sharp_fractional_harnack_bound_global_of_isSmooth {u : ℝ → ℝ → ℝ} {t₁ t₂ : ℝ}
    (hu : ∀ T > 0, IsSmoothFracHeatSolution1D u T) (hpos : ∀ x, ∀ t > 0, 0 < u x t)
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (x₁ x₂ : ℝ) :
    fracHarnackMultiplierLower x₁ x₂ t₁ t₂ ≤ u x₂ t₂ / u x₁ t₁ ∧
      u x₂ t₂ / u x₁ t₁ ≤ fracHarnackMultiplierUpper x₁ x₂ t₁ t₂ :=
  sharp_fractional_harnack_bound_global
    (fun T hT ↦ (hu T hT).isClassicalFracHeatSolution1D) hpos ht₁ ht₂ x₁ x₂

/-- **Theorem 2.4 (`\label{FLY}`, `C_*` and `C^*` form with repaired prefactor `t₂ / t₁`)**:
for `x₁ ≠ x₂` and `0 < t₁, t₂ < T`, every positive classical fractional heat solution `u` on
`ℝ × (0, T)` satisfies `(t₂ / t₁) * C_* ≤ u(x₂, t₂) / u(x₁, t₁) ≤ (t₂ / t₁) * C^*`, where
`C_* = (x₁ - x_*) / (x₂ - x_*)` and `C^* = (x₁ - x^*) / (x₂ - x^*)` satisfy
`k(x₂ - x_*, t₂) / k(x₁ - x_*, t₁) = (t₂ / t₁) * C_*` and
`k(x₂ - x^*, t₂) / k(x₁ - x^*, t₁) = (t₂ / t₁) * C^*`. -/
theorem sharp_fractional_harnack_bound_const_form {u : ℝ → ℝ → ℝ} {T t₁ t₂ x₁ x₂ : ℝ}
    (hu : IsClassicalFracHeatSolution1D u T) (hpos : ∀ x, ∀ t ∈ Ioo 0 T, 0 < u x t)
    (ht₁ : t₁ ∈ Ioo 0 T) (ht₂ : t₂ ∈ Ioo 0 T) (hx : x₁ ≠ x₂) :
    ((t₂ / t₁) * fracHarnackConstLower x₁ x₂ t₁ t₂ ≤ u x₂ t₂ / u x₁ t₁ ∧
        u x₂ t₂ / u x₁ t₁ ≤ (t₂ / t₁) * fracHarnackConstUpper x₁ x₂ t₁ t₂) ∧
      (fracHarnackConstLower x₁ x₂ t₁ t₂ =
          (x₁ - fracHarnackPointLower x₁ x₂ t₁ t₂) / (x₂ - fracHarnackPointLower x₁ x₂ t₁ t₂) ∧
        fracHarnackConstUpper x₁ x₂ t₁ t₂ =
          (x₁ - fracHarnackPointUpper x₁ x₂ t₁ t₂) / (x₂ - fracHarnackPointUpper x₁ x₂ t₁ t₂)) ∧
      (cauchyHeatKernel1D (x₂ - fracHarnackPointLower x₁ x₂ t₁ t₂) t₂ /
          cauchyHeatKernel1D (x₁ - fracHarnackPointLower x₁ x₂ t₁ t₂) t₁ =
        (t₂ / t₁) * fracHarnackConstLower x₁ x₂ t₁ t₂ ∧
        cauchyHeatKernel1D (x₂ - fracHarnackPointUpper x₁ x₂ t₁ t₂) t₂ /
          cauchyHeatKernel1D (x₁ - fracHarnackPointUpper x₁ x₂ t₁ t₂) t₁ =
        (t₂ / t₁) * fracHarnackConstUpper x₁ x₂ t₁ t₂) := by
  have hb := sharp_fractional_harnack_bound hu hpos ht₁ ht₂ x₁ x₂
  rw [← mul_fracHarnackConstLower_eq hx ht₁.1 ht₂.1,
    ← mul_fracHarnackConstUpper_eq hx ht₁.1 ht₂.1] at hb
  exact ⟨hb,
    ⟨fracHarnackConstLower_eq_point_ratio hx ht₁.1 ht₂.1,
      fracHarnackConstUpper_eq_point_ratio hx ht₁.1 ht₂.1⟩,
    ⟨cauchyHeatKernel1D_ratio_pointLower hx ht₁.1 ht₂.1,
      cauchyHeatKernel1D_ratio_pointUpper hx ht₁.1 ht₂.1⟩⟩

/-- **Sharpness of the lower fractional Harnack bound on fundamental solutions**: for `x₁ ≠ x₂`
and `t₁, t₂ > 0`, `u_*(x, t) = cauchyHeatKernel1D (x - fracHarnackPointLower x₁ x₂ t₁ t₂) t` is a
smooth positive global solution attaining exact equality in both multiplier and constant forms. -/
theorem cauchyHeatKernel1D_attains_fractional_harnack_lower {x₁ x₂ t₁ t₂ : ℝ} (hx : x₁ ≠ x₂)
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    let xStar := fracHarnackPointLower x₁ x₂ t₁ t₂
    let u := fun x t ↦ cauchyHeatKernel1D (x - xStar) t
    (∀ T > 0, IsSmoothFracHeatSolution1D u T) ∧
      (∀ x, ∀ t > 0, 0 < u x t) ∧
      u x₂ t₂ / u x₁ t₁ = fracHarnackMultiplierLower x₁ x₂ t₁ t₂ ∧
      u x₂ t₂ / u x₁ t₁ = (t₂ / t₁) * fracHarnackConstLower x₁ x₂ t₁ t₂ := by
  dsimp only
  have hpt := cauchyHeatKernel1D_ratio_pointLower hx ht₁ ht₂
  exact ⟨fun T _ ↦ isSmoothFracHeatSolution1D_cauchyHeatKernel1D _ T,
    fun x _ ht ↦ cauchyHeatKernel1D_pos ht _,
    hpt.trans (mul_fracHarnackConstLower_eq hx ht₁ ht₂), hpt⟩

/-- **Sharpness of the upper fractional Harnack bound on fundamental solutions**: for `x₁ ≠ x₂`
and `t₁, t₂ > 0`, `u^*(x, t) = cauchyHeatKernel1D (x - fracHarnackPointUpper x₁ x₂ t₁ t₂) t` is a
smooth positive global solution attaining exact equality in both multiplier and constant forms. -/
theorem cauchyHeatKernel1D_attains_fractional_harnack_upper {x₁ x₂ t₁ t₂ : ℝ} (hx : x₁ ≠ x₂)
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    let xStar := fracHarnackPointUpper x₁ x₂ t₁ t₂
    let u := fun x t ↦ cauchyHeatKernel1D (x - xStar) t
    (∀ T > 0, IsSmoothFracHeatSolution1D u T) ∧
      (∀ x, ∀ t > 0, 0 < u x t) ∧
      u x₂ t₂ / u x₁ t₁ = fracHarnackMultiplierUpper x₁ x₂ t₁ t₂ ∧
      u x₂ t₂ / u x₁ t₁ = (t₂ / t₁) * fracHarnackConstUpper x₁ x₂ t₁ t₂ := by
  dsimp only
  have hpt := cauchyHeatKernel1D_ratio_pointUpper hx ht₁ ht₂
  exact ⟨fun T _ ↦ isSmoothFracHeatSolution1D_cauchyHeatKernel1D _ T,
    fun x _ ht ↦ cauchyHeatKernel1D_pos ht _,
    hpt.trans (mul_fracHarnackConstUpper_eq hx ht₁ ht₂), hpt⟩

/-- **Counterexample to the inverted temporal prefactor in `arXiv:2303.08186v1`,
eq. `\label{FLY}`**: taking `x₁ = 0`, `x₂ = 1`, `t₁ = 1`, `t₂ = 2`, and the smooth positive global
solution `u(x, t) = cauchyHeatKernel1D (x - fracHarnackPointUpper 0 1 1 2) t`, the quotient
`u(1, 2) / u(0, 1)` strictly exceeds `(1 / 2) * C^*(0, 1, 1, 2)`. -/
theorem paper_inverted_prefactor_upper_bound_counterexample :
    ∃ (u : ℝ → ℝ → ℝ) (x₁ x₂ t₁ t₂ : ℝ),
      (∀ T > 0, IsSmoothFracHeatSolution1D u T) ∧
      (∀ x, ∀ t > 0, 0 < u x t) ∧
      0 < t₁ ∧ t₁ < t₂ ∧ x₁ ≠ x₂ ∧
      (t₁ / t₂) * fracHarnackConstUpper x₁ x₂ t₁ t₂ < u x₂ t₂ / u x₁ t₁ := by
  refine ⟨fun x t ↦ cauchyHeatKernel1D (x - fracHarnackPointUpper 0 1 1 2) t,
    0, 1, 1, 2,
    fun T _ ↦ isSmoothFracHeatSolution1D_cauchyHeatKernel1D _ T,
    fun x _ ht ↦ cauchyHeatKernel1D_pos ht _,
    zero_lt_one, one_lt_two, by norm_num,
    cauchyHeatKernel1D_ratio_pointUpper_gt_inv_mul (by norm_num) zero_lt_one one_lt_two⟩

end SharpDoubleSidedHarnack

/-! ### 5. Global continuation and Cauchy–Poisson semigroup representation -/

section GlobalContinuation

/-- **Section 3 Discussion (`main.tex`, line 617)**: every smooth solution `u` of
`∂_t u + (-Δ)^{1/2} u = 0` on `ℝ × (0, ∞)` restricts to a global strong solution on `ℝ × [τ, ∞)`
for every `τ > 0`. -/
theorem isGlobalStrongFracHeatSolution1D_of_isSmoothFracHeatSolution1D {u : ℝ → ℝ → ℝ}
    (hu : ∀ T > 0, IsSmoothFracHeatSolution1D u T) {τ : ℝ} (hτ : 0 < τ) :
    IsGlobalStrongFracHeatSolution1D u τ :=
  isGlobalStrongFracHeatSolution1D_iff.mpr fun T hT ↦
    (hu T (hτ.trans hT)).isStrongFracHeatSolution1D hτ

/-- **Section 3 global Cauchy–Poisson semigroup identity**: every smooth nonnegative solution `u`
of `∂_t u + (-Δ)^{1/2} u = 0` on `ℝ × (0, ∞)` is globally represented on `ℝ × [τ, ∞)` (`τ > 0`) by
the forward Cauchy–Poisson semigroup `cauchyPoissonSemigroup1D τ (fun y ↦ u y τ)`. -/
theorem eq_cauchyPoissonSemigroup1D_of_isSmoothFracHeatSolution1D_of_nonneg {u : ℝ → ℝ → ℝ}
    (hu : ∀ T > 0, IsSmoothFracHeatSolution1D u T) (hu_nn : ∀ x, ∀ t > 0, 0 ≤ u x t)
    {τ t : ℝ} (hτ : 0 < τ) (ht : τ ≤ t) (x : ℝ) :
    u x t = cauchyPoissonSemigroup1D τ (fun y ↦ u y τ) x t :=
  fracHeat_widder_semigroup_representation
    ((isGlobalStrongFracHeatSolution1D_of_isSmoothFracHeatSolution1D hu hτ
      ).isStrongFracHeatSolution1D (ht.trans_lt (lt_add_one t)))
    (fun y r hr ↦ hu_nn y r (hτ.trans_le hr.1)) x ⟨ht, lt_add_one t⟩

end GlobalContinuation

end Papers.arxiv_2303_08186

end
