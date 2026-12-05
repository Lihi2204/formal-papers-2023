module

public import Papers.arxiv_2312_08637.CramerReal
public import Papers.arxiv_2312_08637.SignedMeasureLemma

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.MeasureTheory.Group.IntegralConvolution

/-!
# Factor Membership in $\Theta$ and Indecomposability on the Boundary

This module formalizes Lemma `\ref{lem14}` and the accompanying remark on lines 509–530 of
Gennadiy Feldman, *Arithmetic of a certain semigroup of probability distributions on the group
$\mathbb{R} \times \mathbb{Z}(2)$* (`arXiv:2312.08637`).

## Main declarations

* `Papers.arxiv_2312_08637.thetaCharFun_params_inj_of_ne_zero`: uniqueness of the parameter tuple
  `(σ, σ', β, β', κ)` representing `thetaCharFun` when `σ, σ' ≥ 0` and `κ ≠ 0`.
* `Papers.arxiv_2312_08637.InTheta.factor_inTheta_of_ne_zero`: Step 1 of Lemma `\ref{lem14}`: if
  `μ ∈ Θ` has nonvanishing characteristic function and `μ = μ₁ ∗ μ₂` (`μ₁, μ₂ ∈ M¹`), then
  `μ₁, μ₂ ∈ Θ` with additive parameters `\eqref{14.12.10}`.
* `Papers.arxiv_2312_08637.sqrt_ratio_mul_lt_sqrt_add_ratio`,
  `Papers.arxiv_2312_08637.sq_add_div_add_le`: the key strict square-root ratio inequality
  `\eqref{31.4}` and Cauchy–Schwarz variance inequality `\eqref{31.5}`.
* `Papers.arxiv_2312_08637.InTheta.isIndecomposable_of_cond11_12_7`: Lemma `\ref{lem14}`: every
  `μ ∈ Θ` satisfying the boundary relation `Cond11_12_7` is indecomposable.
* `Papers.arxiv_2312_08637.InTheta.isInfinitelyDivisibleInTheta_of_isShiftInfinitelyDivisible`,
  `Papers.arxiv_2312_08637.InTheta.isDecomposable_of_charFunRZ2_eq_zero`,
  `Papers.arxiv_2312_08637.InTheta.charFunRZ2_ne_zero_of_isIndecomposable`: the two parts of the
  Remark on lines 509–530.

## Source correspondence

* `main.tex` (Section 3, lines 353–530):
  * Step 1 of Lemma `\ref{lem14}` (lines 364–421): `InTheta.factor_inTheta_of_ne_zero`.
  * Inequalities `\eqref{31.4}`, `\eqref{31.5}`, `\eqref{31.6}` (lines 484–503):
    `sqrt_ratio_mul_lt_sqrt_add_ratio`, `sq_add_div_add_le`.
  * Lemma `\ref{lem14}` (lines 353–508): `InTheta.isIndecomposable_of_cond11_12_7`.
  * Remark (lines 509–530): `InTheta.isInfinitelyDivisibleInTheta_of_isShiftInfinitelyDivisible`,
    `InTheta.isDecomposable_of_charFunRZ2_eq_zero`,
    `InTheta.charFunRZ2_ne_zero_of_isIndecomposable`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Complex
open scoped ENNReal NNReal Topology Papers.arxiv_2312_08637

namespace Papers.arxiv_2312_08637

/-! ### Marginals, degeneracy, and parameter uniqueness for `thetaCharFun` -/

/-- First-coordinate marginal of a convolution on `ℝ × ZMod 2` equals the convolution of the
first-coordinate marginals on `ℝ`. -/
theorem map_fst_conv (μ₁ μ₂ : Measure (ℝ × ZMod 2)) [SFinite μ₂] :
    (μ₁ ∗ μ₂).map Prod.fst = (μ₁.map Prod.fst) ∗ (μ₂.map Prod.fst) := by
  rw [Measure.conv, Measure.conv, Measure.map_map measurable_fst measurable_add,
    Measure.map_prod_map _ _ measurable_fst measurable_fst,
    Measure.map_map measurable_add (measurable_fst.prodMap measurable_fst)]
  rfl

/-- Characteristic function of the first-coordinate marginal `μ.map Prod.fst` equals
`charFunRZ2 μ s 0`. -/
theorem charFun_map_fst (μ : Measure (ℝ × ZMod 2)) [IsFiniteMeasure μ] (s : ℝ) :
    charFun (μ.map Prod.fst) s = charFunRZ2 μ s 0 := by
  rw [charFunRZ2_eq_slice μ s 0]
  simp only [↓reduceIte, one_mul]
  have hsum : μ.map Prod.fst = sliceMeasure μ 0 + sliceMeasure μ 1 := by
    refine Measure.ext fun B hB ↦ ?_
    have huniv : Prod.fst ⁻¹' B =
        ((Prod.fst ⁻¹' B) ∩ ((Set.univ : Set ℝ) ×ˢ ({0} : Set (ZMod 2)))) ∪
          ((Prod.fst ⁻¹' B) ∩ ((Set.univ : Set ℝ) ×ˢ ({1} : Set (ZMod 2)))) := by
      ext ⟨t, k⟩
      rcases zmod2_cases k with rfl | rfl <;> simp
    have hdisj : Disjoint ((Prod.fst ⁻¹' B) ∩ ((Set.univ : Set ℝ) ×ˢ ({0} : Set (ZMod 2))))
        ((Prod.fst ⁻¹' B) ∩ ((Set.univ : Set ℝ) ×ˢ ({1} : Set (ZMod 2)))) := by
      rw [Set.disjoint_left]
      rintro ⟨t, k⟩ ⟨_, _, hk0⟩ ⟨_, _, hk1⟩
      simp only [Set.mem_singleton_iff] at hk0 hk1
      rw [hk0] at hk1
      exact zero_ne_one hk1
    have hm1 : MeasurableSet ((Prod.fst ⁻¹' B) ∩ ((Set.univ : Set ℝ) ×ˢ ({1} : Set (ZMod 2)))) :=
      (measurable_fst hB).inter (MeasurableSet.univ.prod MeasurableSet.of_discrete)
    have h0 : sliceMeasure μ 0 B =
        μ ((Prod.fst ⁻¹' B) ∩ ((Set.univ : Set ℝ) ×ˢ ({0} : Set (ZMod 2)))) := by
      rw [sliceMeasure_def, Measure.map_apply measurable_fst hB,
        Measure.restrict_apply (measurable_fst hB)]
    have h1 : sliceMeasure μ 1 B =
        μ ((Prod.fst ⁻¹' B) ∩ ((Set.univ : Set ℝ) ×ˢ ({1} : Set (ZMod 2)))) := by
      rw [sliceMeasure_def, Measure.map_apply measurable_fst hB,
        Measure.restrict_apply (measurable_fst hB)]
    rw [Measure.map_apply measurable_fst hB, add_apply, h0, h1, ← measure_union hdisj hm1, ← huniv]
  have hint (k : ZMod 2) :
      Integrable (fun x : ℝ ↦ Complex.exp ((s : ℂ) * (x : ℂ) * Complex.I)) (sliceMeasure μ k) :=
    Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop)
      (ae_of_all _ fun x ↦ by simp [Complex.norm_exp])
  rw [hsum, charFun_apply_real, integral_add_measure (hint 0) (hint 1),
    ← charFun_apply_real, ← charFun_apply_real]

private lemma gaussian_exp_params_inj {σ₁ β₁ σ₂ β₂ : ℝ}
    (h : ∀ s : ℝ,
      Complex.exp (-(σ₁ : ℂ) * (s : ℂ) ^ 2 + Complex.I * (β₁ : ℂ) * (s : ℂ)) =
        Complex.exp (-(σ₂ : ℂ) * (s : ℂ) ^ 2 + Complex.I * (β₂ : ℂ) * (s : ℂ))) :
    σ₁ = σ₂ ∧ β₁ = β₂ := by
  have hσ : σ₁ = σ₂ := by
    have hn := congrArg norm (h 1)
    rw [Complex.norm_exp, Complex.norm_exp] at hn
    have hre1 : (-(σ₁ : ℂ) * ((1 : ℝ) : ℂ) ^ 2 + Complex.I * (β₁ : ℂ) * ((1 : ℝ) : ℂ)).re =
        -σ₁ := by simp
    have hre2 : (-(σ₂ : ℂ) * ((1 : ℝ) : ℂ) ^ 2 + Complex.I * (β₂ : ℂ) * ((1 : ℝ) : ℂ)).re =
        -σ₂ := by simp
    rw [hre1, hre2] at hn
    linarith [Real.exp_injective hn]
  subst hσ
  have hlin : ∀ s : ℝ, Complex.exp (Complex.I * (β₁ : ℂ) * (s : ℂ)) =
      Complex.exp (Complex.I * (β₂ : ℂ) * (s : ℂ)) := by
    intro s
    have hs := h s
    rw [Complex.exp_add, Complex.exp_add] at hs
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) hs
  have hd1 : deriv (fun s : ℝ ↦ Complex.exp (Complex.I * (β₁ : ℂ) * (s : ℂ))) 0 =
      deriv (fun s : ℝ ↦ Complex.exp (Complex.I * (β₂ : ℂ) * (s : ℂ))) 0 :=
    congrFun (congrArg deriv (funext hlin)) 0
  have hhas (β : ℝ) :
      HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (β : ℂ) * (s : ℂ)))
        (Complex.I * (β : ℂ)) 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ Complex.I * (β : ℂ) * (s : ℂ)) (Complex.I * (β : ℂ)) 0 := by
      simpa using Complex.ofRealCLM.hasDerivAt.const_mul (Complex.I * (β : ℂ))
    simpa using h1.cexp
  rw [(hhas β₁).deriv, (hhas β₂).deriv] at hd1
  have him := congrArg Complex.im hd1
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, one_mul, zero_mul] at him
  exact ⟨rfl, by linarith⟩

/-- Uniqueness of the parameter tuple `(σ, σ', β, β', κ)` for `thetaCharFun` when `κ ≠ 0`. -/
theorem thetaCharFun_params_inj_of_ne_zero {σ₁ σ₁' β₁ β₁' κ₁ σ₂ σ₂' β₂ β₂' κ₂ : ℝ}
    (hκ₁ : κ₁ ≠ 0)
    (heq : ∀ (s : ℝ) (l : ZMod 2),
      thetaCharFun σ₁ σ₁' β₁ β₁' κ₁ s l = thetaCharFun σ₂ σ₂' β₂ β₂' κ₂ s l) :
    σ₁ = σ₂ ∧ σ₁' = σ₂' ∧ β₁ = β₂ ∧ β₁' = β₂' ∧ κ₁ = κ₂ := by
  have h0 : ∀ s : ℝ,
      Complex.exp (-(σ₁ : ℂ) * (s : ℂ) ^ 2 + Complex.I * (β₁ : ℂ) * (s : ℂ)) =
        Complex.exp (-(σ₂ : ℂ) * (s : ℂ) ^ 2 + Complex.I * (β₂ : ℂ) * (s : ℂ)) := by
    intro s
    have h := heq s 0
    simpa [thetaCharFun_zero] using h
  obtain ⟨hσ, hβ⟩ := gaussian_exp_params_inj h0
  have hκ : κ₁ = κ₂ := by
    have h := heq 0 1
    simp only [thetaCharFun_one, Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, add_zero, Complex.exp_zero, mul_one,
      Complex.ofReal_inj] at h
    exact h
  subst hκ
  have h1 : ∀ s : ℝ,
      Complex.exp (-(σ₁' : ℂ) * (s : ℂ) ^ 2 + Complex.I * (β₁' : ℂ) * (s : ℂ)) =
        Complex.exp (-(σ₂' : ℂ) * (s : ℂ) ^ 2 + Complex.I * (β₂' : ℂ) * (s : ℂ)) := by
    intro s
    have h := heq s 1
    simp only [thetaCharFun_one] at h
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hκ₁) h
  obtain ⟨hσ', hβ'⟩ := gaussian_exp_params_inj h1
  exact ⟨hσ, hσ', hβ, hβ', rfl⟩

/-- A distribution in `Θ` with `σ = σ' = 0`, `β = β'`, and `|κ| = 1` is degenerate. -/
theorem isDegenerate_of_cond15_4_zero_abs_one {μ : Measure (ℝ × ZMod 2)} [IsProbabilityMeasure μ]
    {β κ : ℝ} (hκ : |κ| = 1)
    (hcf : ∀ (s : ℝ) (l : ZMod 2), charFunRZ2 μ s l = thetaCharFun 0 0 β β κ s l) :
    IsDegenerate μ := by
  rcases abs_eq zero_le_one |>.mp hκ with rfl | rfl
  · refine ⟨(β, 0), ext_of_charFunRZ2 fun s l ↦ ?_⟩
    rw [hcf s l, charFunRZ2_dirac, charVal_def]
    rcases zmod2_cases l with rfl | rfl <;> simp [thetaCharFun_zero, thetaCharFun_one, mul_comm]
  · refine ⟨(β, 1), ext_of_charFunRZ2 fun s l ↦ ?_⟩
    rw [hcf s l, charFunRZ2_dirac, charVal_def]
    rcases zmod2_cases l with rfl | rfl <;> simp [thetaCharFun_zero, thetaCharFun_one, mul_comm]

/-! ### Step 1 of Lemma `\ref{lem14}`: factors of nonvanishing `μ ∈ Θ` belong to `Θ` -/

/-- **Step 1 of Lemma `\ref{lem14}`** (lines 364–421): if `μ ∈ Θ` has nonvanishing characteristic
function and `μ = μ₁ ∗ μ₂` for probability distributions `μ₁, μ₂`, then `μ₁ ∈ Θ`, `μ₂ ∈ Θ`, both
have nonvanishing characteristic functions, and their parameters add to those of `μ`
(`\eqref{14.12.10}`). -/
theorem InTheta.factor_inTheta_of_ne_zero
    {μ μ₁ μ₂ : Measure (ℝ × ZMod 2)} (hμ : InTheta μ)
    (hne : ∀ (s : ℝ) (l : ZMod 2), charFunRZ2 μ s l ≠ 0)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (hconv : μ = μ₁ ∗ μ₂) :
    InTheta μ₁ ∧ InTheta μ₂ ∧
      (∀ (s : ℝ) (l : ZMod 2), charFunRZ2 μ₁ s l ≠ 0) ∧
      (∀ (s : ℝ) (l : ZMod 2), charFunRZ2 μ₂ s l ≠ 0) ∧
      ∃ (σ₁ σ₁' β₁ β₁' κ₁ σ₂ σ₂' β₂ β₂' κ₂ : ℝ),
        0 ≤ σ₁ ∧ 0 ≤ σ₁' ∧ 0 ≤ σ₂ ∧ 0 ≤ σ₂' ∧
        (Cond15_3 σ₁ σ₁' β₁ β₁' κ₁ ∨ Cond15_4 σ₁ σ₁' β₁ β₁' κ₁) ∧
        (Cond15_3 σ₂ σ₂' β₂ β₂' κ₂ ∨ Cond15_4 σ₂ σ₂' β₂ β₂' κ₂) ∧
        (∀ (s : ℝ) (l : ZMod 2), charFunRZ2 μ₁ s l = thetaCharFun σ₁ σ₁' β₁ β₁' κ₁ s l) ∧
        (∀ (s : ℝ) (l : ZMod 2), charFunRZ2 μ₂ s l = thetaCharFun σ₂ σ₂' β₂ β₂' κ₂ s l) ∧
        (∀ (s : ℝ) (l : ZMod 2),
          charFunRZ2 μ s l =
            thetaCharFun (σ₁ + σ₂) (σ₁' + σ₂') (β₁ + β₂) (β₁' + β₂') (κ₁ * κ₂) s l) := by
  obtain ⟨_, σ, σ', β, β', κ, hσ, hσ', _, hcf⟩ := (inTheta_def μ).mp hμ
  have hκ_ne : κ ≠ 0 := by
    intro h0
    have h := hne 0 1
    rw [hcf 0 1, thetaCharFun_one, h0, Complex.ofReal_zero, zero_mul] at h
    exact h rfl
  have hmarg_conv : (μ₁.map Prod.fst) ∗ (μ₂.map Prod.fst) = gaussianRealParam β σ := by
    rw [← map_fst_conv, ← hconv]
    refine Measure.ext_of_charFun (funext fun s ↦ ?_)
    rw [charFun_map_fst, hcf s 0, thetaCharFun_zero, charFun_gaussianRealParam β hσ s]
  obtain ⟨β₁, σ₁, β₂, σ₂, hσ₁, hσ₂, hmarg₁, hmarg₂⟩ :=
    cramer_gaussianRealParam hσ hmarg_conv
  have hcf1_0 : ∀ s : ℝ, charFunRZ2 μ₁ s 0 =
      Complex.exp (-(σ₁ : ℂ) * (s : ℂ) ^ 2 + Complex.I * (β₁ : ℂ) * (s : ℂ)) := by
    intro s
    rw [← charFun_map_fst, hmarg₁, charFun_gaussianRealParam β₁ hσ₁ s]
  have hcf2_0 : ∀ s : ℝ, charFunRZ2 μ₂ s 0 =
      Complex.exp (-(σ₂ : ℂ) * (s : ℂ) ^ 2 + Complex.I * (β₂ : ℂ) * (s : ℂ)) := by
    intro s
    rw [← charFun_map_fst, hmarg₂, charFun_gaussianRealParam β₂ hσ₂ s]
  obtain ⟨Φ₁, hΦ₁_diff, hΦ₁_ord, hΦ₁_R, _⟩ :=
    exists_entire_charFunRZ2_one_orderLE_two hσ₁ hmarg₁
  obtain ⟨Φ₂, hΦ₂_diff, hΦ₂_ord, hΦ₂_R, _⟩ :=
    exists_entire_charFunRZ2_one_orderLE_two hσ₂ hmarg₂
  have hΦ_prod_C : ∀ z : ℂ, Φ₁ z * Φ₂ z =
      (κ : ℂ) * Complex.exp (-(σ' : ℂ) * z ^ 2 + Complex.I * (β' : ℂ) * z) := by
    have han1 : AnalyticOnNhd ℂ (fun z : ℂ ↦ Φ₁ z * Φ₂ z) Set.univ := fun w _ ↦
      Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
        (Eventually.filter_mono nhdsWithin_le_nhds (Eventually.of_forall (hΦ₁_diff.mul hΦ₂_diff)))
        ((hΦ₁_diff.mul hΦ₂_diff) w).continuousAt
    have han2 : AnalyticOnNhd ℂ (fun z : ℂ ↦
        (κ : ℂ) * Complex.exp (-(σ' : ℂ) * z ^ 2 + Complex.I * (β' : ℂ) * z)) Set.univ := by
      have hd2 : Differentiable ℂ (fun z : ℂ ↦
          (κ : ℂ) * Complex.exp (-(σ' : ℂ) * z ^ 2 + Complex.I * (β' : ℂ) * z)) := by fun_prop
      exact fun w _ ↦ Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
        (Eventually.filter_mono nhdsWithin_le_nhds (Eventually.of_forall hd2)) (hd2 w).continuousAt
    have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ),
        Φ₁ w * Φ₂ w = (κ : ℂ) * Complex.exp (-(σ' : ℂ) * w ^ 2 + Complex.I * (β' : ℂ) * w) := by
      rw [Filter.frequently_iff]
      intro U hU
      rw [nhdsWithin, Filter.mem_inf_iff] at hU
      rcases hU with ⟨V, hV, W, hW, hVW⟩
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.nhds_basis_ball.mem_iff.mp hV
      have hne0 : ((δ / 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (half_pos hδ_pos).ne'
      have hmemV : ((δ / 2 : ℝ) : ℂ) ∈ V := by
        refine hδ ?_
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (half_pos hδ_pos)]
        linarith
      refine ⟨((δ / 2 : ℝ) : ℂ), hVW ▸ ⟨hmemV, hW hne0⟩, ?_⟩
      rw [hΦ₁_R (δ / 2), hΦ₂_R (δ / 2), ← charFunRZ2_conv, ← hconv, hcf (δ / 2) 1,
        thetaCharFun_one]
    exact fun z ↦ han1.eqOn_of_preconnected_of_frequently_eq han2 isPreconnected_univ
      (mem_univ 0) hfreq (mem_univ z)
  have hΦ₁_ne : ∀ z : ℂ, Φ₁ z ≠ 0 := by
    intro z hz
    have h := hΦ_prod_C z
    rw [hz, zero_mul] at h
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hκ_ne) (Complex.exp_ne_zero _) h.symm
  have hΦ₂_ne : ∀ z : ℂ, Φ₂ z ≠ 0 := by
    intro z hz
    have h := hΦ_prod_C z
    rw [hz, mul_zero] at h
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hκ_ne) (Complex.exp_ne_zero _) h.symm
  obtain ⟨σ₁', β₁', κ₁, hσ₁', hκ₁_ne, hcf₁⟩ :=
    eq_thetaCharFun_of_charFunRZ2_zero_eq_gaussian hσ₁ hcf1_0 hΦ₁_diff hΦ₁_ord hΦ₁_R hΦ₁_ne
  obtain ⟨σ₂', β₂', κ₂, hσ₂', hκ₂_ne, hcf₂⟩ :=
    eq_thetaCharFun_of_charFunRZ2_zero_eq_gaussian hσ₂ hcf2_0 hΦ₂_diff hΦ₂_ord hΦ₂_R hΦ₂_ne
  have hnonneg₁ : 0 ≤ thetaSignedMeasure σ₁ σ₁' β₁ β₁' κ₁ := by
    have hsame : μ₁.toSignedMeasure = thetaSignedMeasure σ₁ σ₁' β₁ β₁' κ₁ := by
      have heq_meas :
          μ₁ + thetaNegMeasure σ₁ σ₁' β₁ β₁' κ₁ = thetaPosMeasure σ₁ σ₁' β₁ β₁' κ₁ := by
        refine ext_of_charFunRZ2 fun s l ↦ ?_
        rw [charFunRZ2_add, hcf₁ s l]
        have hsub := charFunSignedRZ2_thetaSignedMeasure hσ₁ hσ₁' β₁ β₁' κ₁ s l
        rw [thetaSignedMeasure_def, charFunSignedRZ2_toSignedMeasure_sub] at hsub
        rw [← hsub]
        ring
      have hsm :
          (μ₁ + thetaNegMeasure σ₁ σ₁' β₁ β₁' κ₁).toSignedMeasure =
            (thetaPosMeasure σ₁ σ₁' β₁ β₁' κ₁).toSignedMeasure := by
        congr 1
      rw [Measure.toSignedMeasure_add] at hsm
      rw [thetaSignedMeasure_def]
      exact eq_sub_of_add_eq hsm
    rw [← hsame]
    exact Measure.zero_le_toSignedMeasure μ₁
  have hnonneg₂ : 0 ≤ thetaSignedMeasure σ₂ σ₂' β₂ β₂' κ₂ := by
    have hsame : μ₂.toSignedMeasure = thetaSignedMeasure σ₂ σ₂' β₂ β₂' κ₂ := by
      have heq_meas :
          μ₂ + thetaNegMeasure σ₂ σ₂' β₂ β₂' κ₂ = thetaPosMeasure σ₂ σ₂' β₂ β₂' κ₂ := by
        refine ext_of_charFunRZ2 fun s l ↦ ?_
        rw [charFunRZ2_add, hcf₂ s l]
        have hsub := charFunSignedRZ2_thetaSignedMeasure hσ₂ hσ₂' β₂ β₂' κ₂ s l
        rw [thetaSignedMeasure_def, charFunSignedRZ2_toSignedMeasure_sub] at hsub
        rw [← hsub]
        ring
      have hsm :
          (μ₂ + thetaNegMeasure σ₂ σ₂' β₂ β₂' κ₂).toSignedMeasure =
            (thetaPosMeasure σ₂ σ₂' β₂ β₂' κ₂).toSignedMeasure := by
        congr 1
      rw [Measure.toSignedMeasure_add] at hsm
      rw [thetaSignedMeasure_def]
      exact eq_sub_of_add_eq hsm
    rw [← hsame]
    exact Measure.zero_le_toSignedMeasure μ₂
  have hcond₁ : Cond15_3 σ₁ σ₁' β₁ β₁' κ₁ ∨ Cond15_4 σ₁ σ₁' β₁ β₁' κ₁ :=
    (zero_le_thetaSignedMeasure_iff_of_ne_zero hσ₁ hσ₁' β₁ β₁' κ₁ hκ₁_ne).mp hnonneg₁
  have hcond₂ : Cond15_3 σ₂ σ₂' β₂ β₂' κ₂ ∨ Cond15_4 σ₂ σ₂' β₂ β₂' κ₂ :=
    (zero_le_thetaSignedMeasure_iff_of_ne_zero hσ₂ hσ₂' β₂ β₂' κ₂ hκ₂_ne).mp hnonneg₂
  have hne₁ : ∀ (s : ℝ) (l : ZMod 2), charFunRZ2 μ₁ s l ≠ 0 := by
    intro s l
    rw [hcf₁ s l]
    rcases zmod2_cases l with rfl | rfl
    · rw [thetaCharFun_zero]; exact Complex.exp_ne_zero _
    · rw [thetaCharFun_one]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hκ₁_ne) (Complex.exp_ne_zero _)
  have hne₂ : ∀ (s : ℝ) (l : ZMod 2), charFunRZ2 μ₂ s l ≠ 0 := by
    intro s l
    rw [hcf₂ s l]
    rcases zmod2_cases l with rfl | rfl
    · rw [thetaCharFun_zero]; exact Complex.exp_ne_zero _
    · rw [thetaCharFun_one]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hκ₂_ne) (Complex.exp_ne_zero _)
  have hcf_sum : ∀ (s : ℝ) (l : ZMod 2),
      charFunRZ2 μ s l =
        thetaCharFun (σ₁ + σ₂) (σ₁' + σ₂') (β₁ + β₂) (β₁' + β₂') (κ₁ * κ₂) s l := by
    intro s l
    rw [hconv, charFunRZ2_conv, hcf₁ s l, hcf₂ s l, thetaCharFun_mul]
  exact ⟨(inTheta_def μ₁).mpr ⟨inferInstance, σ₁, σ₁', β₁, β₁', κ₁, hσ₁, hσ₁', hcond₁, hcf₁⟩,
    (inTheta_def μ₂).mpr ⟨inferInstance, σ₂, σ₂', β₂, β₂', κ₂, hσ₂, hσ₂', hcond₂, hcf₂⟩,
    hne₁, hne₂, σ₁, σ₁', β₁, β₁', κ₁, σ₂, σ₂', β₂, β₂', κ₂,
    hσ₁, hσ₁', hσ₂, hσ₂', hcond₁, hcond₂, hcf₁, hcf₂, hcf_sum⟩

/-! ### Real-analytic inequalities `\eqref{31.4}` and `\eqref{31.5}` and Lemma `\ref{lem14}` -/

/-- Inequality `\eqref{31.4}`: for `0 < σ₁' < σ₁` and `0 < σ₂' < σ₂`,
`√(σ₁'/σ₁) * √(σ₂'/σ₂) < √((σ₁' + σ₂') / (σ₁ + σ₂))`. -/
theorem sqrt_ratio_mul_lt_sqrt_add_ratio {σ₁ σ₁' σ₂ σ₂' : ℝ}
    (hσ₁' : 0 < σ₁') (h1 : σ₁' < σ₁) (hσ₂' : 0 < σ₂') (h2 : σ₂' < σ₂) :
    Real.sqrt (σ₁' / σ₁) * Real.sqrt (σ₂' / σ₂) <
      Real.sqrt ((σ₁' + σ₂') / (σ₁ + σ₂)) := by
  have hσ₁ : 0 < σ₁ := hσ₁'.trans h1
  have hσ₂ : 0 < σ₂ := hσ₂'.trans h2
  have hlhs_nonneg : 0 ≤ Real.sqrt (σ₁' / σ₁) * Real.sqrt (σ₂' / σ₂) := by positivity
  rw [← Real.sqrt_mul (div_nonneg hσ₁'.le hσ₁.le),
    Real.sqrt_lt_sqrt_iff (mul_nonneg (div_nonneg hσ₁'.le hσ₁.le) (div_nonneg hσ₂'.le hσ₂.le))]
  rw [div_mul_div_comm, div_lt_div_iff₀ (mul_pos hσ₁ hσ₂) (add_pos hσ₁ hσ₂)]
  have hdiff :
      (σ₁' + σ₂') * (σ₁ * σ₂) - (σ₁' * σ₂') * (σ₁ + σ₂) =
        σ₁' * σ₁ * (σ₂ - σ₂') + σ₂' * σ₂ * (σ₁ - σ₁') := by ring
  have hpos : 0 < σ₁' * σ₁ * (σ₂ - σ₂') + σ₂' * σ₂ * (σ₁ - σ₁') := by
    have ht1 : 0 < σ₁' * σ₁ * (σ₂ - σ₂') :=
      mul_pos (mul_pos hσ₁' hσ₁) (sub_pos.mpr h2)
    have ht2 : 0 < σ₂' * σ₂ * (σ₁ - σ₁') :=
      mul_pos (mul_pos hσ₂' hσ₂) (sub_pos.mpr h1)
    linarith
  exact sub_pos.mp (hdiff.symm ▸ hpos)

/-- Inequality `\eqref{31.5}`: for `a, b ∈ ℝ` and `c, d > 0`,
`(a + b)^2 / (c + d) ≤ a^2 / c + b^2 / d`. -/
theorem sq_add_div_add_le (a b : ℝ) {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    (a + b) ^ 2 / (c + d) ≤ a ^ 2 / c + b ^ 2 / d := by
  have hcd : 0 < c + d := add_pos hc hd
  have hid : (a ^ 2 / c + b ^ 2 / d) - (a + b) ^ 2 / (c + d) =
      (a * d - b * c) ^ 2 / (c * d * (c + d)) := by
    field_simp [hc.ne', hd.ne', hcd.ne']
    ring
  have hnonneg : 0 ≤ (a * d - b * c) ^ 2 / (c * d * (c + d)) := by positivity
  linarith

private lemma not_cond11_12_7_split_with_left_strict
    {μ₂ : Measure (ℝ × ZMod 2)} [IsProbabilityMeasure μ₂]
    (hnd₂ : ¬ IsDegenerate μ₂)
    {σ₁ σ₁' β₁ β₁' κ₁ σ₂ σ₂' β₂ β₂' κ₂ : ℝ}
    (hσ₂ : 0 ≤ σ₂)
    (hcond₁ : Cond15_3 σ₁ σ₁' β₁ β₁' κ₁ ∨ Cond15_4 σ₁ σ₁' β₁ β₁' κ₁)
    (hcond₂ : Cond15_3 σ₂ σ₂' β₂ β₂' κ₂ ∨ Cond15_4 σ₂ σ₂' β₂ β₂' κ₂)
    (hcf₂ : ∀ (s : ℝ) (l : ZMod 2), charFunRZ2 μ₂ s l = thetaCharFun σ₂ σ₂' β₂ β₂' κ₂ s l)
    (hleft : σ₁' < σ₁)
    (hbound : Cond11_12_7 (σ₁ + σ₂) (σ₁' + σ₂') (β₁ + β₂) (β₁' + β₂') (κ₁ * κ₂)) :
    False := by
  have h15_3₁ : Cond15_3 σ₁ σ₁' β₁ β₁' κ₁ := by
    rcases hcond₁ with h | h
    · exact h
    · obtain ⟨hσeq, _, _⟩ := (cond15_4_def _ _ _ _ _).mp h
      linarith
  obtain ⟨hσ₁'_pos, hσ₁'_lt, hκ₁_pos, hκ₁_le⟩ := (cond15_3_def _ _ _ _ _).mp h15_3₁
  obtain ⟨_, _, hκ_eq⟩ := (cond11_12_7_def _ _ _ _ _).mp hbound
  rcases hcond₂ with h15_3₂ | h15_4₂
  · obtain ⟨hσ₂'_pos, hσ₂'_lt, hκ₂_pos, hκ₂_le⟩ := (cond15_3_def _ _ _ _ _).mp h15_3₂
    have hsqrt_lt := sqrt_ratio_mul_lt_sqrt_add_ratio hσ₁'_pos hσ₁'_lt hσ₂'_pos hσ₂'_lt
    have hsq_le := sq_add_div_add_le (β₁ - β₁') (β₂ - β₂')
      (sub_pos.mpr hσ₁'_lt) (sub_pos.mpr hσ₂'_lt)
    have hexp_le :
        Real.exp (-((β₁ - β₁') ^ 2 / (4 * (σ₁ - σ₁')))) *
          Real.exp (-((β₂ - β₂') ^ 2 / (4 * (σ₂ - σ₂')))) ≤
            Real.exp (-(((β₁ + β₂) - (β₁' + β₂')) ^ 2 / (4 * ((σ₁ + σ₂) - (σ₁' + σ₂'))))) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 : ((β₁ + β₂) - (β₁' + β₂')) ^ 2 / (4 * ((σ₁ + σ₂) - (σ₁' + σ₂'))) =
          (((β₁ - β₁') + (β₂ - β₂')) ^ 2 / ((σ₁ - σ₁') + (σ₂ - σ₂'))) / 4 := by
        field_simp
        ring
      have h2 : (β₁ - β₁') ^ 2 / (4 * (σ₁ - σ₁')) + (β₂ - β₂') ^ 2 / (4 * (σ₂ - σ₂')) =
          ((β₁ - β₁') ^ 2 / (σ₁ - σ₁') + (β₂ - β₂') ^ 2 / (σ₂ - σ₂')) / 4 := by
        field_simp
      linarith
    have hprod_strict :
        (Real.sqrt (σ₁' / σ₁) * Real.exp (-((β₁ - β₁') ^ 2 / (4 * (σ₁ - σ₁'))))) *
          (Real.sqrt (σ₂' / σ₂) * Real.exp (-((β₂ - β₂') ^ 2 / (4 * (σ₂ - σ₂'))))) <
            Real.sqrt ((σ₁' + σ₂') / (σ₁ + σ₂)) *
              Real.exp (-(((β₁ + β₂) - (β₁' + β₂')) ^ 2 / (4 * ((σ₁ + σ₂) - (σ₁' + σ₂'))))) := by
      calc (Real.sqrt (σ₁' / σ₁) * Real.exp (-((β₁ - β₁') ^ 2 / (4 * (σ₁ - σ₁'))))) *
              (Real.sqrt (σ₂' / σ₂) * Real.exp (-((β₂ - β₂') ^ 2 / (4 * (σ₂ - σ₂')))))
          = (Real.sqrt (σ₁' / σ₁) * Real.sqrt (σ₂' / σ₂)) *
              (Real.exp (-((β₁ - β₁') ^ 2 / (4 * (σ₁ - σ₁')))) *
                Real.exp (-((β₂ - β₂') ^ 2 / (4 * (σ₂ - σ₂'))))) := by ring
        _ ≤ (Real.sqrt (σ₁' / σ₁) * Real.sqrt (σ₂' / σ₂)) *
              Real.exp (-(((β₁ + β₂) - (β₁' + β₂')) ^ 2 / (4 * ((σ₁ + σ₂) - (σ₁' + σ₂'))))) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ < Real.sqrt ((σ₁' + σ₂') / (σ₁ + σ₂)) *
              Real.exp (-(((β₁ + β₂) - (β₁' + β₂')) ^ 2 / (4 * ((σ₁ + σ₂) - (σ₁' + σ₂'))))) :=
            mul_lt_mul_of_pos_right hsqrt_lt (Real.exp_pos _)
    have hprod_ge :
        Real.sqrt ((σ₁' + σ₂') / (σ₁ + σ₂)) *
          Real.exp (-(((β₁ + β₂) - (β₁' + β₂')) ^ 2 / (4 * ((σ₁ + σ₂) - (σ₁' + σ₂'))))) ≤
            (Real.sqrt (σ₁' / σ₁) * Real.exp (-((β₁ - β₁') ^ 2 / (4 * (σ₁ - σ₁'))))) *
              (Real.sqrt (σ₂' / σ₂) * Real.exp (-((β₂ - β₂') ^ 2 / (4 * (σ₂ - σ₂'))))) := by
      calc Real.sqrt ((σ₁' + σ₂') / (σ₁ + σ₂)) *
              Real.exp (-(((β₁ + β₂) - (β₁' + β₂')) ^ 2 / (4 * ((σ₁ + σ₂) - (σ₁' + σ₂')))))
          = |κ₁ * κ₂| := hκ_eq.symm
        _ = |κ₁| * |κ₂| := abs_mul κ₁ κ₂
        _ ≤ (Real.sqrt (σ₁' / σ₁) * Real.exp (-((β₁ - β₁') ^ 2 / (4 * (σ₁ - σ₁'))))) *
              (Real.sqrt (σ₂' / σ₂) * Real.exp (-((β₂ - β₂') ^ 2 / (4 * (σ₂ - σ₂'))))) :=
            mul_le_mul hκ₁_le hκ₂_le hκ₂_pos.le (by positivity)
    linarith
  · obtain ⟨hσ₂_eq, hβ₂_eq, hκ₂_le⟩ := (cond15_4_def _ _ _ _ _).mp h15_4₂
    subst hσ₂_eq hβ₂_eq
    have hexp_eq :
        Real.exp (-(((β₁ + β₂) - (β₁' + β₂)) ^ 2 / (4 * ((σ₁ + σ₂) - (σ₁' + σ₂))))) =
          Real.exp (-((β₁ - β₁') ^ 2 / (4 * (σ₁ - σ₁')))) := by
      congr 2
      ring
    have habs_le : |κ₁ * κ₂| ≤ |κ₁| := by
      rw [abs_mul]
      nlinarith [abs_nonneg κ₁]
    rcases eq_or_lt_of_le hσ₂ with rfl | hσ₂_pos
    · simp only [add_zero] at hκ_eq
      have hκ_eq' : |κ₁ * κ₂| =
          Real.sqrt (σ₁' / σ₁) * Real.exp (-((β₁ - β₁') ^ 2 / (4 * (σ₁ - σ₁')))) := by
        rw [hκ_eq]
        congr 3
        ring
      have hκ₁_eq : |κ₁| = |κ₁ * κ₂| := by
        rw [hκ_eq']
        exact le_antisymm hκ₁_le (by rw [← hκ_eq']; exact habs_le)
      have hκ₂_abs1 : |κ₂| = 1 := by
        rw [abs_mul] at hκ₁_eq
        exact mul_left_cancel₀ hκ₁_pos.ne' (hκ₁_eq.symm.trans (mul_one |κ₁|).symm)
      exact hnd₂ (isDegenerate_of_cond15_4_zero_abs_one hκ₂_abs1 hcf₂)
    · have hsqrt_le : Real.sqrt ((σ₁' + σ₂) / (σ₁ + σ₂)) ≤ Real.sqrt (σ₁' / σ₁) := by
        have hexp_pos : 0 < Real.exp (-((β₁ - β₁') ^ 2 / (4 * (σ₁ - σ₁')))) := Real.exp_pos _
        have h1 : Real.sqrt ((σ₁' + σ₂) / (σ₁ + σ₂)) *
            Real.exp (-((β₁ - β₁') ^ 2 / (4 * (σ₁ - σ₁')))) ≤
              Real.sqrt (σ₁' / σ₁) * Real.exp (-((β₁ - β₁') ^ 2 / (4 * (σ₁ - σ₁')))) := by
          calc Real.sqrt ((σ₁' + σ₂) / (σ₁ + σ₂)) *
                  Real.exp (-((β₁ - β₁') ^ 2 / (4 * (σ₁ - σ₁'))))
              = |κ₁ * κ₂| := by rw [hκ_eq, hexp_eq]
            _ ≤ |κ₁| := habs_le
            _ ≤ Real.sqrt (σ₁' / σ₁) * Real.exp (-((β₁ - β₁') ^ 2 / (4 * (σ₁ - σ₁')))) :=
                hκ₁_le
        exact le_of_mul_le_mul_right h1 hexp_pos
      have hσ₁_pos : 0 < σ₁ := hσ₁'_pos.trans hσ₁'_lt
      have hratio_le : (σ₁' + σ₂) / (σ₁ + σ₂) ≤ σ₁' / σ₁ :=
        (Real.sqrt_le_sqrt_iff (div_nonneg hσ₁'_pos.le hσ₁_pos.le)).mp hsqrt_le
      rw [div_le_div_iff₀ (add_pos hσ₁_pos hσ₂_pos) hσ₁_pos] at hratio_le
      nlinarith

/-- **Lemma `\ref{lem14}`** (lines 353–508): every distribution `μ ∈ Θ` whose parameters satisfy
the boundary condition `Cond11_12_7` is indecomposable in `M¹(ℝ × ZMod 2)`. -/
theorem InTheta.isIndecomposable_of_cond11_12_7
    {μ : Measure (ℝ × ZMod 2)} [IsProbabilityMeasure μ]
    {σ σ' β β' κ : ℝ} (h11 : Cond11_12_7 σ σ' β β' κ)
    (hcf : ∀ (s : ℝ) (l : ZMod 2), charFunRZ2 μ s l = thetaCharFun σ σ' β β' κ s l) :
    IsIndecomposable μ := by
  obtain ⟨hσ'_pos, hσ'_lt, hκ_eq⟩ := (cond11_12_7_def _ _ _ _ _).mp h11
  have hσ_pos : 0 < σ := hσ'_pos.trans hσ'_lt
  have hκ_pos : 0 < |κ| := by
    rw [hκ_eq]
    exact mul_pos (Real.sqrt_pos.mpr (div_pos hσ'_pos hσ_pos)) (Real.exp_pos _)
  have hκ_ne : κ ≠ 0 := abs_pos.mp hκ_pos
  have hμ_theta : InTheta μ :=
    (inTheta_def μ).mpr ⟨inferInstance, σ, σ', β, β', κ, hσ_pos.le, hσ'_pos.le,
      Or.inl h11.cond15_3, hcf⟩
  have hne : ∀ (s : ℝ) (l : ZMod 2), charFunRZ2 μ s l ≠ 0 := by
    intro s l
    rw [hcf s l]
    rcases zmod2_cases l with rfl | rfl
    · rw [thetaCharFun_zero]; exact Complex.exp_ne_zero _
    · rw [thetaCharFun_one]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hκ_ne) (Complex.exp_ne_zero _)
  have hnondeg : ¬ IsDegenerate μ := by
    rintro ⟨x, rfl⟩
    have hn := congrArg norm (hcf 1 0)
    rw [charFunRZ2_dirac, norm_charVal, thetaCharFun_zero, Complex.norm_exp] at hn
    simp at hn
    have hlt1 : Real.exp (-σ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hσ_pos)
    linarith
  refine (isIndecomposable_def μ).mpr ⟨inferInstance, hnondeg, fun μ₁ hfac ↦ ?_⟩
  obtain ⟨hprob₁, μ₂, hprob₂, hconv⟩ := (isFactor_def μ₁ μ).mp hfac
  by_cases hdeg₁ : IsDegenerate μ₁
  · exact Or.inl hdeg₁
  by_cases hdeg₂ : IsDegenerate μ₂
  · right
    obtain ⟨x, rfl⟩ := (isDegenerate_def μ₂).mp hdeg₂
    refine ⟨-x, ?_⟩
    calc μ₁ = μ₁ ∗ Measure.dirac 0 := (Measure.conv_dirac_zero μ₁).symm
      _ = μ₁ ∗ Measure.dirac (x + -x) := by rw [add_neg_cancel]
      _ = μ₁ ∗ (Measure.dirac x ∗ Measure.dirac (-x)) := by rw [Measure.dirac_conv_dirac]
      _ = (μ₁ ∗ Measure.dirac x) ∗ Measure.dirac (-x) := (Measure.conv_assoc _ _ _).symm
      _ = μ ∗ Measure.dirac (-x) := by rw [← hconv]
  exfalso
  obtain ⟨_, _, _, _, σ₁, σ₁', β₁, β₁', κ₁, σ₂, σ₂', β₂, β₂', κ₂,
    _, _, hσ₂, _, hcond₁, hcond₂, hcf₁, hcf₂, hcf_sum⟩ :=
    hμ_theta.factor_inTheta_of_ne_zero hne hconv
  have hcf_eq : ∀ (s : ℝ) (l : ZMod 2),
      thetaCharFun (σ₁ + σ₂) (σ₁' + σ₂') (β₁ + β₂) (β₁' + β₂') (κ₁ * κ₂) s l =
        thetaCharFun σ σ' β β' κ s l := by
    intro s l
    rw [← hcf_sum s l, hcf s l]
  have hκ₁_ne : κ₁ ≠ 0 := by
    intro h0
    have h := hcf₁ 0 1
    rw [thetaCharFun_one, h0, Complex.ofReal_zero, zero_mul] at h
    have hne1 := hne 0 1
    rw [hconv, charFunRZ2_conv, h, zero_mul] at hne1
    exact hne1 rfl
  have hκ₂_ne : κ₂ ≠ 0 := by
    intro h0
    have h := hcf₂ 0 1
    rw [thetaCharFun_one, h0, Complex.ofReal_zero, zero_mul] at h
    have hne1 := hne 0 1
    rw [hconv, charFunRZ2_conv, h, mul_zero] at hne1
    exact hne1 rfl
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ :=
    thetaCharFun_params_inj_of_ne_zero (mul_ne_zero hκ₁_ne hκ₂_ne) hcf_eq
  rcases lt_or_ge σ₁' σ₁ with hleft | hright
  · exact not_cond11_12_7_split_with_left_strict hdeg₂ hσ₂ hcond₁ hcond₂ hcf₂ hleft h11
  · have hleft₂ : σ₂' < σ₂ := by linarith
    have h11' : Cond11_12_7 (σ₂ + σ₁) (σ₂' + σ₁') (β₂ + β₁) (β₂' + β₁') (κ₂ * κ₁) := by
      simpa only [add_comm, mul_comm] using h11
    have hσ₁ : 0 ≤ σ₁ := by
      rcases hcond₁ with h | h
      · obtain ⟨h1, h2, _⟩ := (cond15_3_def _ _ _ _ _).mp h
        exact h1.le.trans h2.le
      · obtain ⟨hσeq, _, _⟩ := (cond15_4_def _ _ _ _ _).mp h
        rcases hcond₂ with h2 | h2
        · linarith [(cond15_3_def _ _ _ _ _).mp h2 |>.1, (cond15_3_def _ _ _ _ _).mp h2 |>.2.1]
        · linarith [(cond15_4_def _ _ _ _ _).mp h2 |>.1]
    exact not_cond11_12_7_split_with_left_strict hdeg₁ hσ₁ hcond₂ hcond₁ hcf₁ hleft₂ h11'

/-! ### Remark on lines 509–530 -/

private lemma charFun_real_convolutionPower (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (n : ℕ) (s : ℝ) :
    charFun (ν.convolutionPower n) s = (charFun ν s) ^ n := by
  induction n with
  | zero =>
    rw [Measure.convolutionPower_zero, charFun_dirac, pow_zero]
    simp
  | succ k ih =>
    rw [Measure.convolutionPower_succ, charFun_conv, ih, pow_succ]

/-- First assertion of the Remark (lines 510–521): if `μ ∈ Θ` is shift-infinitely-divisible in
`M¹(ℝ × ZMod 2)`, then `μ` is infinitely divisible within the semigroup `Θ`. -/
theorem InTheta.isInfinitelyDivisibleInTheta_of_isShiftInfinitelyDivisible
    {μ : Measure (ℝ × ZMod 2)} (hμ : InTheta μ) (hid : IsShiftInfinitelyDivisible μ) :
    IsInfinitelyDivisibleInTheta μ := by
  refine (isInfinitelyDivisibleInTheta_def μ).mpr ⟨hμ, fun n hn ↦ ?_⟩
  obtain ⟨_, hroot⟩ := (isShiftInfinitelyDivisible_def μ).mp hid
  obtain ⟨μₙ, xₙ, hprobₙ, heq⟩ := hroot n hn
  refine ⟨μₙ, xₙ, ?_, heq⟩
  by_cases hvanish : ∃ (s : ℝ) (l : ZMod 2), charFunRZ2 μ s l = 0
  · obtain ⟨_, σ, σ', β, β', κ, hσ, _, _, hcf⟩ := (inTheta_def μ).mp hμ
    obtain ⟨s₀, l₀, hs₀⟩ := hvanish
    rw [hcf s₀ l₀] at hs₀
    have hκ0 : κ = 0 := by
      rcases zmod2_cases l₀ with rfl | rfl
      · rw [thetaCharFun_zero] at hs₀
        exact False.elim (Complex.exp_ne_zero _ hs₀)
      · rw [thetaCharFun_one] at hs₀
        rcases mul_eq_zero.mp hs₀ with h0 | hexp
        · exact Complex.ofReal_eq_zero.mp h0
        · exact False.elim (Complex.exp_ne_zero _ hexp)
    have hμ_eq : μ = gaussianEmbedded β σ ∗ haarZ2 := by
      refine ext_of_charFunRZ2 fun s l ↦ ?_
      rw [hcf s l, charFunRZ2_conv, charFunRZ2_gaussianEmbedded β hσ s l,
        charFunRZ2_haarZ2 s l, hκ0]
      rcases zmod2_cases l with rfl | rfl <;> simp [thetaCharFun_zero, thetaCharFun_one]
    have hcfₙ_0 : ∀ s : ℝ, charFunRZ2 μₙ s 0 =
        Complex.exp (-((σ / n : ℝ) : ℂ) * (s : ℂ) ^ 2 +
          Complex.I * (((β - xₙ.1) / n : ℝ) : ℂ) * (s : ℂ)) := by
      have hconv_pow : μₙ.convolutionPower n = gaussianEmbedded (β - xₙ.1) σ ∗ haarZ2 := by
        calc μₙ.convolutionPower n
            = (μₙ.convolutionPower n ∗ Measure.dirac xₙ) ∗ Measure.dirac (-xₙ) := by
              rw [Measure.conv_assoc, Measure.dirac_conv_dirac, add_neg_cancel,
                Measure.conv_dirac_zero]
          _ = (gaussianEmbedded β σ ∗ haarZ2) ∗ Measure.dirac (-xₙ) := by rw [← heq, hμ_eq]
          _ = (gaussianEmbedded β σ ∗ Measure.dirac (-xₙ)) ∗ haarZ2 := by
              rw [Measure.conv_assoc, Measure.conv_comm haarZ2, ← Measure.conv_assoc]
          _ = gaussianEmbedded (β - xₙ.1) σ ∗ haarZ2 := by
              refine ext_of_charFunRZ2 fun s l ↦ ?_
              simp only [charFunRZ2_conv, charFunRZ2_gaussianEmbedded, charFunRZ2_haarZ2,
                charFunRZ2_dirac, hσ, charVal_def]
              rcases zmod2_cases l with rfl | rfl
              · simp [← Complex.exp_add]; congr 1; ring
              · simp [one_ne_zero]
      have hmarg_pow : (μₙ.map Prod.fst).convolutionPower n =
          gaussianRealParam (β - xₙ.1) σ := by
        have hmap_pow : ∀ k : ℕ, (μₙ.convolutionPower k).map Prod.fst =
            (μₙ.map Prod.fst).convolutionPower k := by
          intro k
          induction k with
          | zero =>
            rw [Measure.convolutionPower_zero, Measure.convolutionPower_zero,
              Measure.map_dirac]
            rfl
          | succ k ih =>
            rw [Measure.convolutionPower_succ, Measure.convolutionPower_succ, map_fst_conv, ih]
        rw [← hmap_pow n, hconv_pow]
        refine Measure.ext_of_charFun (funext fun s ↦ ?_)
        rw [charFun_map_fst, charFunRZ2_conv, charFunRZ2_gaussianEmbedded (β - xₙ.1) hσ s 0,
          charFunRZ2_haarZ2 s 0, charFun_gaussianRealParam (β - xₙ.1) hσ s]
        simp
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      rw [Measure.convolutionPower_succ] at hmarg_pow
      obtain ⟨_, _, β₁, σ₁, _, hσ₁, _, hmargₙ⟩ := cramer_gaussianRealParam hσ hmarg_pow
      have hpow_cf := congrArg (fun ρ : Measure ℝ ↦ charFun ρ 1) hmarg_pow
      rw [← Measure.convolutionPower_succ, charFun_real_convolutionPower, hmargₙ,
        charFun_gaussianRealParam β₁ hσ₁ 1, charFun_gaussianRealParam (β - xₙ.1) hσ 1,
        ← Complex.exp_nat_mul] at hpow_cf
      have hσ₁_eq : σ₁ = σ / (k + 1 : ℕ) := by
        have hre := congrArg norm hpow_cf
        rw [Complex.norm_exp, Complex.norm_exp] at hre
        have hre1 : (((k + 1 : ℕ) : ℂ) * (-(σ₁ : ℂ) * ((1 : ℝ) : ℂ) ^ 2 +
            Complex.I * (β₁ : ℂ) * ((1 : ℝ) : ℂ))).re = -((k + 1 : ℕ) : ℝ) * σ₁ := by
          simp; ring
        have hre2 : (-(σ : ℂ) * ((1 : ℝ) : ℂ) ^ 2 +
            Complex.I * ((β - xₙ.1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ)).re = -σ := by simp
        rw [hre1, hre2] at hre
        have hinj := Real.exp_injective hre
        have hne_k : (((k + 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        field_simp [hne_k] at hinj ⊢
        linarith
      have hβ₁_eq : β₁ = (β - xₙ.1) / (k + 1 : ℕ) := by
        have hlin : ∀ s : ℝ,
            Complex.exp (Complex.I * ((((k + 1 : ℕ) : ℝ) * β₁ : ℝ) : ℂ) * (s : ℂ)) =
              Complex.exp (Complex.I * ((β - xₙ.1 : ℝ) : ℂ) * (s : ℂ)) := by
          intro s
          have hs := congrArg (fun ρ : Measure ℝ ↦ charFun ρ s) hmarg_pow
          rw [← Measure.convolutionPower_succ, charFun_real_convolutionPower, hmargₙ,
            charFun_gaussianRealParam β₁ hσ₁ s, charFun_gaussianRealParam (β - xₙ.1) hσ s,
            hσ₁_eq, ← Complex.exp_nat_mul] at hs
          have hne_k : (((k + 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
          have hre_part :
              ((k + 1 : ℕ) : ℂ) * (-((σ / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * (s : ℂ) ^ 2 +
                Complex.I * (β₁ : ℂ) * (s : ℂ)) =
              -(σ : ℂ) * (s : ℂ) ^ 2 +
                Complex.I * ((((k + 1 : ℕ) : ℝ) * β₁ : ℝ) : ℂ) * (s : ℂ) := by
            push_cast
            field_simp [hne_k]
          rw [hre_part, Complex.exp_add, Complex.exp_add] at hs
          exact mul_left_cancel₀ (Complex.exp_ne_zero _) hs
        have hmul_eq := (gaussian_exp_params_inj (σ₁ := 0) (σ₂ := 0)
          (β₁ := ((k + 1 : ℕ) : ℝ) * β₁) (β₂ := β - xₙ.1) (by simpa using hlin)).2
        have hne_k : (((k + 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        rw [eq_div_iff hne_k]
        linarith
      intro s
      rw [← charFun_map_fst, hmargₙ, charFun_gaussianRealParam β₁ hσ₁ s, hσ₁_eq, hβ₁_eq]
    have hcfₙ_1 : ∀ s : ℝ, charFunRZ2 μₙ s 1 = 0 := by
      intro s
      have hs := congrArg (fun ρ : Measure (ℝ × ZMod 2) ↦ charFunRZ2 ρ s 1) heq
      rw [hμ_eq, charFunRZ2_conv, charFunRZ2_haarZ2 s 1, charFunRZ2_conv,
        charFunRZ2_convolutionPower, charFunRZ2_dirac] at hs
      simp only [↓reduceIte, one_ne_zero, mul_zero] at hs
      have hdir_ne : charVal xₙ (s, 1) ≠ 0 := by
        rw [charVal_def]
        refine mul_ne_zero (Complex.exp_ne_zero _) ?_
        rcases zmod2_cases xₙ.2 with hk | hk <;> simp [hk]
      exact (pow_eq_zero_iff hn.ne').mp ((mul_eq_zero.mp hs.symm).resolve_right hdir_ne)
    refine (inTheta_def μₙ).mpr ⟨hprobₙ, σ / n, σ / n, (β - xₙ.1) / n, (β - xₙ.1) / n, 0,
      div_nonneg hσ (Nat.cast_nonneg n), div_nonneg hσ (Nat.cast_nonneg n),
      Or.inr ⟨rfl, rfl, by simp⟩, fun s l ↦ ?_⟩
    rcases zmod2_cases l with rfl | rfl
    · rw [hcfₙ_0 s, thetaCharFun_zero]
    · rw [hcfₙ_1 s, thetaCharFun_one, Complex.ofReal_zero, zero_mul]
  · push Not at hvanish
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hconv' : μ = μₙ ∗ (μₙ.convolutionPower k ∗ Measure.dirac xₙ) := by
      rw [heq, Measure.convolutionPower_succ, Measure.conv_comm (μₙ.convolutionPower k),
        Measure.conv_assoc]
    exact (hμ.factor_inTheta_of_ne_zero hvanish hconv').1

/-- Second assertion of the Remark (lines 523–529): if `μ ∈ Θ` has a vanishing characteristic
function, then `μ` is decomposable (both in `M¹(ℝ × ZMod 2)` and within `Θ`). -/
theorem InTheta.isDecomposable_of_charFunRZ2_eq_zero
    {μ : Measure (ℝ × ZMod 2)} (hμ : InTheta μ)
    (hvanish : ∃ (s : ℝ) (l : ZMod 2), charFunRZ2 μ s l = 0) :
    IsDecomposable μ := by
  obtain ⟨hprob, σ, σ', β, β', κ, hσ, _, _, hcf⟩ := (inTheta_def μ).mp hμ
  obtain ⟨s₀, l₀, hs₀⟩ := hvanish
  rw [hcf s₀ l₀] at hs₀
  have hκ0 : κ = 0 := by
    rcases zmod2_cases l₀ with rfl | rfl
    · rw [thetaCharFun_zero] at hs₀
      exact False.elim (Complex.exp_ne_zero _ hs₀)
    · rw [thetaCharFun_one] at hs₀
      rcases mul_eq_zero.mp hs₀ with h0 | hexp
      · exact Complex.ofReal_eq_zero.mp h0
      · exact False.elim (Complex.exp_ne_zero _ hexp)
  let ω₀ : Measure (ZMod 2) :=
    (ENNReal.ofReal (3 / 4) • Measure.dirac 0) + (ENNReal.ofReal (1 / 4) • Measure.dirac 1)
  have hω₀_prob : IsProbabilityMeasure ω₀ := by
    refine ⟨?_⟩
    simp only [ω₀, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    norm_num
  let μ₁ : Measure (ℝ × ZMod 2) := gaussianEmbedded β σ ∗ ω₀.map embedZ2
  have hcf₁ : ∀ (s : ℝ) (l : ZMod 2), charFunRZ2 μ₁ s l = thetaCharFun σ σ β β (1 / 2) s l := by
    intro s l
    dsimp [μ₁]
    rw [charFunRZ2_conv, charFunRZ2_gaussianEmbedded β hσ s l, charFunRZ2_map_embedZ2 ω₀ s l]
    have hω₀0 : (ω₀ {0}).toReal = 3 / 4 := by
      rw [show ω₀ {0} = ENNReal.ofReal (3 / 4) by simp [ω₀]]
      exact ENNReal.toReal_ofReal (by norm_num)
    have hω₀1 : (ω₀ {1}).toReal = 1 / 4 := by
      rw [show ω₀ {1} = ENNReal.ofReal (1 / 4) by simp [ω₀]]
      exact ENNReal.toReal_ofReal (by norm_num)
    rw [hω₀0, hω₀1]
    rcases zmod2_cases l with rfl | rfl <;> norm_num [thetaCharFun_zero, thetaCharFun_one, mul_comm]
  have hnd₁ : ¬ IsDegenerate μ₁ := by
    rintro ⟨x, hx⟩
    have hn := congrArg norm (hcf₁ 0 1)
    rw [hx, charFunRZ2_dirac, norm_charVal, thetaCharFun_one] at hn
    simp at hn
  have hnd₂ : ¬ IsDegenerate haarZ2 := by
    rintro ⟨x, hx⟩
    have hn := congrArg norm (charFunRZ2_haarZ2 0 1)
    rw [hx, charFunRZ2_dirac, norm_charVal] at hn
    simp at hn
  have hdecomp : μ = μ₁ ∗ haarZ2 := by
    refine ext_of_charFunRZ2 fun s l ↦ ?_
    rw [hcf s l, charFunRZ2_conv, hcf₁ s l, charFunRZ2_haarZ2 s l, hκ0]
    rcases zmod2_cases l with rfl | rfl <;> simp [thetaCharFun_zero, thetaCharFun_one]
  exact (isDecomposable_def μ).mpr ⟨hprob, μ₁, haarZ2, inferInstance, hnd₁, inferInstance, hnd₂,
    hdecomp⟩

/-- If `μ ∈ Θ` is indecomposable, its characteristic function never vanishes (lines 525–526). -/
theorem InTheta.charFunRZ2_ne_zero_of_isIndecomposable
    {μ : Measure (ℝ × ZMod 2)} (hμ : InTheta μ) (hind : IsIndecomposable μ)
    (s : ℝ) (l : ZMod 2) :
    charFunRZ2 μ s l ≠ 0 := by
  intro h0
  obtain ⟨_, σ, σ', β, β', κ, hσ, _, _, hcf⟩ := (inTheta_def μ).mp hμ
  obtain ⟨_, _, hfac⟩ := (isIndecomposable_def μ).mp hind
  have hκ0 : κ = 0 := by
    have hs₀ := h0
    rw [hcf s l] at hs₀
    rcases zmod2_cases l with rfl | rfl
    · rw [thetaCharFun_zero] at hs₀
      exact False.elim (Complex.exp_ne_zero _ hs₀)
    · rw [thetaCharFun_one] at hs₀
      rcases mul_eq_zero.mp hs₀ with h0' | hexp
      · exact Complex.ofReal_eq_zero.mp h0'
      · exact False.elim (Complex.exp_ne_zero _ hexp)
  let ω₀ : Measure (ZMod 2) :=
    (ENNReal.ofReal (3 / 4) • Measure.dirac 0) + (ENNReal.ofReal (1 / 4) • Measure.dirac 1)
  have hω₀_prob : IsProbabilityMeasure ω₀ := by
    refine ⟨?_⟩
    simp only [ω₀, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    norm_num
  let μ₁ : Measure (ℝ × ZMod 2) := gaussianEmbedded β σ ∗ ω₀.map embedZ2
  have hcf₁ : ∀ (t : ℝ) (k : ZMod 2), charFunRZ2 μ₁ t k = thetaCharFun σ σ β β (1 / 2) t k := by
    intro t k
    dsimp [μ₁]
    rw [charFunRZ2_conv, charFunRZ2_gaussianEmbedded β hσ t k, charFunRZ2_map_embedZ2 ω₀ t k]
    have hω₀0 : (ω₀ {0}).toReal = 3 / 4 := by
      rw [show ω₀ {0} = ENNReal.ofReal (3 / 4) by simp [ω₀]]
      exact ENNReal.toReal_ofReal (by norm_num)
    have hω₀1 : (ω₀ {1}).toReal = 1 / 4 := by
      rw [show ω₀ {1} = ENNReal.ofReal (1 / 4) by simp [ω₀]]
      exact ENNReal.toReal_ofReal (by norm_num)
    rw [hω₀0, hω₀1]
    rcases zmod2_cases k with rfl | rfl <;> norm_num [thetaCharFun_zero, thetaCharFun_one, mul_comm]
  have hdecomp : μ = μ₁ ∗ haarZ2 := by
    refine ext_of_charFunRZ2 fun t k ↦ ?_
    rw [hcf t k, charFunRZ2_conv, hcf₁ t k, charFunRZ2_haarZ2 t k, hκ0]
    rcases zmod2_cases k with rfl | rfl <;> simp [thetaCharFun_zero, thetaCharFun_one]
  rcases hfac μ₁ ((isFactor_def μ₁ μ).mpr ⟨inferInstance, haarZ2, inferInstance, hdecomp⟩) with
    hdeg | ⟨x, hx⟩
  · obtain ⟨x, hx⟩ := (isDegenerate_def μ₁).mp hdeg
    have hn := congrArg norm (hcf₁ 0 1)
    rw [hx, charFunRZ2_dirac, norm_charVal, thetaCharFun_one] at hn
    simp at hn
  · have h1 := congrArg (fun ρ ↦ charFunRZ2 ρ 0 1) hx
    rw [hcf₁ 0 1, charFunRZ2_conv, hcf 0 1, thetaCharFun_one, thetaCharFun_one, hκ0] at h1
    simp at h1

end Papers.arxiv_2312_08637
