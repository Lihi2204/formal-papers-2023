module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masha Naslidnyk, Motonobu Kanagawa, Toni
   Karvonen, Maren Mahsereci, "Comparing Scale Parameter Estimators for Gaussian Process
   Interpolation with the Brownian Motion Prior: Leave-One-Out Cross Validation and Maximum
   Likelihood", arXiv:2307.07466 (v1), https://arxiv.org/abs/2307.07466, DOI:
   https://doi.org/10.1137/23M1586884. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticProcess.FractionalBrownian
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2307_07466.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Hölder Spaces, Fractional Brownian Motion Kernels, and Quadratic Variation

This module formalizes Sections 3.3–3.5 of `arXiv:2307.07466v1`: Hölder spaces
$C^{l, \alpha}([0, T])$ and their strict inclusion hierarchy, fractional and integrated fractional
Brownian motion covariance kernels $k_{0, H}$ and $k_{1, H}$ with closed-form double-integral
evaluation and positive semidefiniteness, and functions of finite quadratic variation along
partition sequences including vanishing quadratic variation when $l + \alpha > 1 / 2$.

## Main declarations

* `Papers.arxiv_2307_07466.MemHolderSpace`, `Papers.arxiv_2307_07466.memHolderSpace_mono`,
  `Papers.arxiv_2307_07466.memHolderSpace_one_of_contDiffOn_succ`,
  `Papers.arxiv_2307_07466.exists_memHolderSpace_one_not_contDiffOn_succ`,
  `Papers.arxiv_2307_07466.exists_memHolderSpace_not_memHolderSpace_of_lt`,
  `Papers.arxiv_2307_07466.smoothnessOrder`, `Papers.arxiv_2307_07466.smoothnessExponent`:
  Hölder spaces $C^{l, \alpha}([0, T])$, strict inclusions, and smoothness functionals.
* `Papers.arxiv_2307_07466.fbmKernel`, `Papers.arxiv_2307_07466.fbmKernel_half`,
  `Papers.arxiv_2307_07466.ifbmKernel`, `Papers.arxiv_2307_07466.ifbmKernelExplicit`,
  `Papers.arxiv_2307_07466.ifbmKernel_eq_ifbmKernelExplicit`,
  `Papers.arxiv_2307_07466.gpPriorKernel`,
  `Papers.arxiv_2307_07466.isCovarianceKernel_gpPriorKernel`: fBM and iFBM kernels, explicit
  double integral, and positive semidefiniteness.
* `Papers.arxiv_2307_07466.quadVarSum`, `Papers.arxiv_2307_07466.HasQuadraticVariation`,
  `Papers.arxiv_2307_07466.quadVariation`,
  `Papers.arxiv_2307_07466.hasQuadraticVariation_zero_of_memHolderSpace`:
  quadratic variation along partition sequences and Proposition 6 (`res:qv_of_smooth_functions`).

## Source correspondence

* `main.tex` (`arXiv:2307.07466v1`):
  * Section 3.3 `\label{def:holder-continuity}`, strict inclusions
    (`main.tex:488-489`), and `\label{eq:smoothness-1037}`.
  * Section 3.4 `\label{eq:fbm-def}` and `\label{eq:iFBM-kernel-explicit}`.
  * Section 3.5 Definition `\label{eq:quadratic-variation}` and Proposition
    `\label{res:qv_of_smooth_functions}`.

## Formalization Notes

None in this module.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped Asymptotics BigOperators NNReal Topology

namespace Papers.arxiv_2307_07466

/-! ### 1. Hölder spaces $C^{l, \alpha}([0, T])$ and strict inclusions -/

section HolderSpaces

/-- Helper constructing `HolderOnWith C r f s` from the real `dist` inequality on `s`. -/
lemma holderOnWith_of_dist_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C r : ℝ≥0} {f : X → Y} {s : Set X}
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ (C : ℝ) * dist x y ^ (r : ℝ)) :
    HolderOnWith C r f s := by
  intro x hx y hy
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg r.coe_nonneg,
    ← ENNReal.ofReal_mul C.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (h x hx y hy)

/-- **Hölder Space Membership**: a function $f : \mathbb{R}
\to \mathbb{R}$ belongs to the Hölder space $C^{l, \alpha}([0, T])$ ($l \in \mathbb{N}$,
$0 < \alpha \le 1$) if $f \in C^l([0, T])$ (`ContDiffOn ℝ l f (Icc 0 T)`) and its $l$-th
derivative within `[0, T]` is $\alpha$-Hölder continuous (`HolderOnWith`) on `[0, T]`. -/
def MemHolderSpace (l : ℕ) (α : ℝ≥0) (T : ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ l f (Icc 0 T) ∧
    ∃ L : ℝ≥0, HolderOnWith L α (iteratedDerivWithin l f (Icc 0 T)) (Icc 0 T)

@[simp]
lemma memHolderSpace_iff {l : ℕ} {α : ℝ≥0} {T : ℝ} {f : ℝ → ℝ} :
    MemHolderSpace l α T f ↔
      ContDiffOn ℝ l f (Icc 0 T) ∧
        ∃ L : ℝ≥0, HolderOnWith L α (iteratedDerivWithin l f (Icc 0 T)) (Icc 0 T) := by rfl

lemma memHolderSpace_zero_iff {α : ℝ≥0} (hα : 0 < α) {T : ℝ} {f : ℝ → ℝ} :
    MemHolderSpace 0 α T f ↔ ∃ L : ℝ≥0, HolderOnWith L α f (Icc 0 T) := by
  rw [memHolderSpace_iff]
  simp only [Nat.cast_zero, contDiffOn_zero, iteratedDerivWithin_zero]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨L, hL⟩ ↦ ⟨hL.continuousOn hα, ⟨L, hL⟩⟩⟩

lemma holderOnWith_mono_exp {T : ℝ} (hT : 0 ≤ T) {α₁ α₂ L : ℝ≥0} (hα : α₂ ≤ α₁)
    {g : ℝ → ℝ} (hg : HolderOnWith L α₁ g (Icc 0 T)) :
    ∃ L' : ℝ≥0, HolderOnWith L' α₂ g (Icc 0 T) := by
  by_cases hT0 : T = 0
  · subst hT0
    refine ⟨0, fun x hx y hy ↦ ?_⟩
    have hx0 : x = 0 := le_antisymm hx.2 hx.1
    have hy0 : y = 0 := le_antisymm hy.2 hy.1
    subst hx0; subst hy0
    simp
  let TN : ℝ≥0 := ⟨T, hT⟩
  refine ⟨L * TN ^ ((α₁ : ℝ) - (α₂ : ℝ)), holderOnWith_of_dist_le fun x hx y hy ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy
    rw [dist_self]
    positivity
  have hd_pos : 0 < dist x y := dist_pos.mpr hxy
  have hd_le : dist x y ≤ T := by
    rw [Real.dist_eq]
    exact abs_sub_le_iff.mpr ⟨by linarith [hx.2, hy.1], by linarith [hy.2, hx.1]⟩
  have hrpow_le : dist x y ^ ((α₁ : ℝ) - (α₂ : ℝ)) ≤ T ^ ((α₁ : ℝ) - (α₂ : ℝ)) :=
    Real.rpow_le_rpow hd_pos.le hd_le (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hα))
  calc dist (g x) (g y) ≤ (L : ℝ) * dist x y ^ (α₁ : ℝ) := hg.dist_le hx hy
    _ = (L : ℝ) * (dist x y ^ ((α₁ : ℝ) - (α₂ : ℝ)) * dist x y ^ (α₂ : ℝ)) := by
        rw [← Real.rpow_add hd_pos, sub_add_cancel]
    _ ≤ (L : ℝ) * ((T ^ ((α₁ : ℝ) - (α₂ : ℝ))) * dist x y ^ (α₂ : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hrpow_le (Real.rpow_nonneg hd_pos.le _)) L.coe_nonneg
    _ = ↑(L * TN ^ ((α₁ : ℝ) - (α₂ : ℝ))) * dist x y ^ (α₂ : ℝ) := by
        have hTN : ((TN ^ ((α₁ : ℝ) - (α₂ : ℝ)) : ℝ≥0) : ℝ) = T ^ ((α₁ : ℝ) - (α₂ : ℝ)) := by
          rw [NNReal.coe_rpow]; rfl
        rw [NNReal.coe_mul, hTN]
        ring

/-- Every $C^{l + 1}([0, T])$ function lies in $C^{l, 1}([0, T])$. -/
theorem memHolderSpace_one_of_contDiffOn_succ {l : ℕ} {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (l + 1 : ℕ) f (Icc 0 T)) :
    MemHolderSpace l 1 T f := by
  have hu : UniqueDiffOn ℝ (Icc 0 T) := uniqueDiffOn_Icc hT
  rcases (contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin hu).mp hf with ⟨hf_l, hg_c1⟩
  set g := iteratedDerivWithin l f (Icc 0 T)
  set g' := derivWithin g (Icc 0 T)
  have hg'_cont : ContinuousOn g' (Icc 0 T) := hg_c1.continuousOn_derivWithin hu le_rfl
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg'_cont
  let MN : ℝ≥0 := ⟨max M 0, le_max_right _ _⟩
  refine ⟨hf_l, MN, holderOnWith_of_dist_le fun x hx y hy ↦ ?_⟩
  simp only [NNReal.coe_one, Real.rpow_one]
  have hconv : Convex ℝ (Icc 0 T) := convex_Icc 0 T
  have hdiff : ∀ z ∈ Icc 0 T, DifferentiableWithinAt ℝ g (Icc 0 T) z :=
    fun z hz ↦ (hg_c1.differentiableOn one_ne_zero) z hz
  have hbound : ∀ z ∈ Icc 0 T, ‖derivWithin g (Icc 0 T) z‖ ≤ (MN : ℝ) :=
    fun z hz ↦ (hM z hz).trans (le_max_left M 0)
  simpa [dist_eq_norm] using
    Convex.norm_image_sub_le_of_norm_derivWithin_le hdiff hbound hconv hy hx

/-- Monotonicity of Hölder spaces $C^{l_1, \alpha_1}([0, T]) \subseteq C^{l_2, \alpha_2}([0, T])$
when $l_1 > l_2$ (with $\alpha_2 \le 1$) or $l_1 = l_2$ and $\alpha_1 \ge \alpha_2$. -/
theorem memHolderSpace_mono {l₁ l₂ : ℕ} {α₁ α₂ : ℝ≥0} {T : ℝ} (hT : 0 < T)
    (hα₂ : α₂ ≤ 1)
    (hord : l₂ < l₁ ∨ (l₁ = l₂ ∧ α₂ ≤ α₁)) {f : ℝ → ℝ}
    (hf : MemHolderSpace l₁ α₁ T f) :
    MemHolderSpace l₂ α₂ T f := by
  rcases hord with hlt | ⟨rfl, hα⟩
  · have hf_succ : ContDiffOn ℝ (l₂ + 1 : ℕ) f (Icc 0 T) :=
      hf.1.of_le (by exact_mod_cast Nat.succ_le_of_lt hlt)
    have h1 := memHolderSpace_one_of_contDiffOn_succ hT hf_succ
    exact ⟨h1.1, holderOnWith_mono_exp hT.le hα₂ h1.2.choose_spec⟩
  · exact ⟨hf.1, holderOnWith_mono_exp hT.le hα hf.2.choose_spec⟩

private lemma iteratedIntegral_derivWithin {T : ℝ} (hT : 0 < T) {g₀ : ℝ → ℝ}
    (hg₀ : Continuous g₀) (k : ℕ) :
    let step : (ℝ → ℝ) → ℝ → ℝ := fun g x ↦ ∫ t in (0 : ℝ)..x, g t
    Continuous (step^[k] g₀) ∧
      (∀ m ≤ k, ContDiff ℝ m (step^[k] g₀)) ∧
      EqOn (iteratedDerivWithin k (step^[k] g₀) (Icc 0 T)) g₀ (Icc 0 T) := by
  intro step
  induction k with
  | zero =>
    refine ⟨hg₀, fun m hm ↦ ?_, fun _ _ ↦ rfl⟩
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
    simpa using (contDiff_zero (𝕜 := ℝ)).mpr hg₀
  | succ k ih =>
    rcases ih with ⟨hcont_k, hcd_k, hiter_k⟩
    have hhasDeriv (x : ℝ) : HasDerivAt (step (step^[k] g₀)) (step^[k] g₀ x) x :=
      intervalIntegral.integral_hasDerivAt_right
        (hcont_k.intervalIntegrable 0 x)
        (hcont_k.stronglyMeasurableAtFilter volume (𝓝 x))
        hcont_k.continuousAt
    have hderiv_eq : deriv (step (step^[k] g₀)) = step^[k] g₀ :=
      funext fun x ↦ (hhasDeriv x).deriv
    have hcd_succ : ContDiff ℝ (k + 1 : ℕ) (step (step^[k] g₀)) := by
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      refine ⟨fun x ↦ (hhasDeriv x).differentiableAt, by simp, ?_⟩
      rw [hderiv_eq]
      exact hcd_k k le_rfl
    rw [Function.iterate_succ_apply' step k g₀]
    refine ⟨hcd_succ.continuous, fun m hm ↦ hcd_succ.of_le (by exact_mod_cast hm), ?_⟩
    intro x hx
    have hu : UniqueDiffOn ℝ (Icc 0 T) := uniqueDiffOn_Icc hT
    rw [iteratedDerivWithin_succ']
    have hd1 : EqOn (derivWithin (step (step^[k] g₀)) (Icc 0 T)) (step^[k] g₀) (Icc 0 T) :=
      fun y hy ↦ ((hhasDeriv y).hasDerivWithinAt).derivWithin (hu y hy)
    rw [iteratedDerivWithin_congr hd1 hx]
    exact hiter_k hx

/-- Strictness of $C^{l + 1}([0, T]) \subsetneq C^{l, 1}([0, T])$: for every
$l \in \mathbb{N}$ and $T > 0$, there exists $f \in C^{l, 1}([0, T])$ that is not in
$C^{l + 1}([0, T])$. -/
theorem exists_memHolderSpace_one_not_contDiffOn_succ (l : ℕ) {T : ℝ} (hT : 0 < T) :
    ∃ f : ℝ → ℝ, MemHolderSpace l 1 T f ∧ ¬ ContDiffOn ℝ (l + 1 : ℕ) f (Icc 0 T) := by
  let g₀ : ℝ → ℝ := fun x ↦ |x - T / 2|
  have hg₀_lip : LipschitzWith 1 g₀ :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simp only [g₀, NNReal.coe_one, one_mul, Real.dist_eq]
      exact (abs_abs_sub_abs_le_abs_sub _ _).trans_eq (by ring_nf)
  rcases iteratedIntegral_derivWithin hT hg₀_lip.continuous l with ⟨_, hcd_l, hiter_l⟩
  let step : (ℝ → ℝ) → ℝ → ℝ := fun g x ↦ ∫ t in (0 : ℝ)..x, g t
  refine ⟨step^[l] g₀, ⟨(hcd_l l le_rfl).contDiffOn, 1, ?_⟩, ?_⟩
  · refine holderOnWith_of_dist_le fun x hx y hy ↦ ?_
    rw [hiter_l hx, hiter_l hy, NNReal.coe_one, Real.rpow_one]
    exact hg₀_lip.dist_le_mul x y
  · intro hcontra
    have hu : UniqueDiffOn ℝ (Icc 0 T) := uniqueDiffOn_Icc hT
    have hg_c1 : ContDiffOn ℝ 1 (iteratedDerivWithin l (step^[l] g₀) (Icc 0 T)) (Icc 0 T) :=
      ((contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin hu).mp hcontra).2
    have hg₀_c1 : ContDiffOn ℝ 1 g₀ (Icc 0 T) := hg_c1.congr hiter_l.symm
    have hmid_mem : Icc 0 T ∈ 𝓝 (T / 2) := Icc_mem_nhds (by linarith) (by linarith)
    have hdiff_mid : DifferentiableAt ℝ g₀ (T / 2) :=
      ((hg₀_c1.differentiableOn one_ne_zero) (T / 2) ⟨by linarith, by linarith⟩).differentiableAt
        hmid_mem
    have hright : HasDerivWithinAt g₀ 1 (Ici (T / 2)) (T / 2) := by
      have h1 : HasDerivWithinAt (fun x : ℝ ↦ x - T / 2) 1 (Ici (T / 2)) (T / 2) :=
        ((hasDerivAt_id (T / 2)).sub_const (T / 2)).hasDerivWithinAt
      refine h1.congr (fun x (hx : T / 2 ≤ x) ↦ abs_of_nonneg (by linarith)) ?_
      simp [g₀]
    have hleft : HasDerivWithinAt g₀ (-1) (Iic (T / 2)) (T / 2) := by
      have h1 : HasDerivWithinAt (fun x : ℝ ↦ -(x - T / 2)) (-1) (Iic (T / 2)) (T / 2) :=
        (((hasDerivAt_id (T / 2)).sub_const (T / 2)).neg).hasDerivWithinAt
      refine h1.congr (fun x (hx : x ≤ T / 2) ↦ abs_of_nonpos (by linarith)) ?_
      simp [g₀]
    have hd_r := hright.derivWithin (uniqueDiffWithinAt_Ici (T / 2))
    have hd_l := hleft.derivWithin (uniqueDiffWithinAt_Iic (T / 2))
    have heq_r :=
      hdiff_mid.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici (T / 2))
    have heq_l :=
      hdiff_mid.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic (T / 2))
    linarith

/-- Strictness of $C^{l, \alpha_1}([0, T]) \subsetneq C^{l, \alpha_2}([0, T])$ when
$0 < \alpha_2 < \alpha_1 \le 1$. -/
theorem exists_memHolderSpace_not_memHolderSpace_of_lt (l : ℕ) {α₁ α₂ : ℝ≥0}
    (hα₂_pos : 0 < α₂) (hα_lt : α₂ < α₁) (hα₁_le : α₁ ≤ 1) {T : ℝ} (hT : 0 < T) :
    ∃ f : ℝ → ℝ, MemHolderSpace l α₂ T f ∧ ¬ MemHolderSpace l α₁ T f := by
  have hα₂_le : (α₂ : ℝ) ≤ 1 :=
    (NNReal.coe_lt_coe.mpr hα_lt).le.trans (NNReal.coe_le_coe.mpr hα₁_le)
  have hα₂_rpos : 0 < (α₂ : ℝ) := NNReal.coe_pos.mpr hα₂_pos
  let g₀ : ℝ → ℝ := fun x ↦ (max x 0) ^ (α₂ : ℝ)
  have hg₀_cont : Continuous g₀ :=
    (continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr hα₂_rpos.le
  have hg₀_subadd {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
      y ^ (α₂ : ℝ) - x ^ (α₂ : ℝ) ≤ (y - x) ^ (α₂ : ℝ) := by
    by_cases hy0 : y = 0
    · have hx0 : x = 0 := le_antisymm (hy0 ▸ hxy) hx
      simp [hx0, hy0, Real.zero_rpow hα₂_rpos.ne']
    have hy_pos : 0 < y := lt_of_le_of_ne (hx.trans hxy) (Ne.symm hy0)
    have h1 : x / y ≤ (x / y) ^ (α₂ : ℝ) :=
      Real.self_le_rpow_of_le_one (div_nonneg hx hy_pos.le)
        ((div_le_one hy_pos).mpr hxy) hα₂_le
    have h2 : (y - x) / y ≤ ((y - x) / y) ^ (α₂ : ℝ) :=
      Real.self_le_rpow_of_le_one (div_nonneg (sub_nonneg.mpr hxy) hy_pos.le)
        ((div_le_one hy_pos).mpr (by linarith)) hα₂_le
    have hsum : 1 ≤ (x / y) ^ (α₂ : ℝ) + ((y - x) / y) ^ (α₂ : ℝ) := by
      have hadd : x / y + (y - x) / y = 1 := by field_simp [hy_pos.ne']; ring
      linarith
    have hmul := mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg hy_pos.le (α₂ : ℝ))
    rw [one_mul, add_mul, ← Real.mul_rpow (div_nonneg hx hy_pos.le) hy_pos.le,
      ← Real.mul_rpow (div_nonneg (sub_nonneg.mpr hxy) hy_pos.le) hy_pos.le,
      div_mul_cancel₀ _ hy_pos.ne', div_mul_cancel₀ _ hy_pos.ne'] at hmul
    linarith
  have hg₀_hold : HolderOnWith 1 α₂ g₀ (Icc 0 T) := by
    refine holderOnWith_of_dist_le fun x hx y hy ↦ ?_
    simp only [g₀, max_eq_left hx.1, max_eq_left hy.1, NNReal.coe_one, one_mul, Real.dist_eq]
    rcases le_total x y with hxy | hyx
    · rw [abs_of_nonpos (sub_nonpos.mpr (Real.rpow_le_rpow hx.1 hxy hα₂_rpos.le)), neg_sub,
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact hg₀_subadd hx.1 hxy
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hy.1 hyx hα₂_rpos.le)),
        abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact hg₀_subadd hy.1 hyx
  rcases iteratedIntegral_derivWithin hT hg₀_cont l with ⟨_, hcd_l, hiter_l⟩
  let step : (ℝ → ℝ) → ℝ → ℝ := fun g x ↦ ∫ t in (0 : ℝ)..x, g t
  refine ⟨step^[l] g₀, ⟨(hcd_l l le_rfl).contDiffOn, 1, ?_⟩, ?_⟩
  · refine holderOnWith_of_dist_le fun x hx y hy ↦ ?_
    rw [hiter_l hx, hiter_l hy]
    exact hg₀_hold.dist_le hx hy
  · rintro ⟨_, L, hL⟩
    have hdiff : 0 < (α₁ : ℝ) - (α₂ : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr hα_lt)
    have hseq : ∀ n : ℕ, (1 : ℝ) ≤ (L : ℝ) * (T / ((n : ℝ) + 1)) ^ ((α₁ : ℝ) - (α₂ : ℝ)) := by
      intro n
      let xn : ℝ := T / ((n : ℝ) + 1)
      have hxn_pos : 0 < xn := div_pos hT (by positivity)
      have h1_le : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hxn_le : xn ≤ T := div_le_self hT.le h1_le
      have hxn_mem : xn ∈ Icc 0 T := ⟨hxn_pos.le, hxn_le⟩
      have h0_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
      have hd := hL.dist_le hxn_mem h0_mem
      rw [hiter_l hxn_mem, hiter_l h0_mem] at hd
      simp only [g₀, max_eq_left hxn_pos.le, max_self, Real.zero_rpow hα₂_rpos.ne',
        Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg hxn_pos.le _),
        abs_of_nonneg hxn_pos.le] at hd
      have hpos_pow : 0 < xn ^ (α₂ : ℝ) := Real.rpow_pos_of_pos hxn_pos _
      change 1 ≤ (L : ℝ) * xn ^ ((α₁ : ℝ) - (α₂ : ℝ))
      rw [Real.rpow_sub hxn_pos, mul_div_assoc', le_div_iff₀ hpos_pow, one_mul]
      exact hd
    have htend : Tendsto (fun n : ℕ ↦ (L : ℝ) * (T / ((n : ℝ) + 1)) ^ ((α₁ : ℝ) - (α₂ : ℝ)))
        atTop (𝓝 0) := by
      have ht0 : Tendsto (fun n : ℕ ↦ T / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [Real.zero_rpow hdiff.ne'] using
        (ht0.rpow_const (Or.inr hdiff.le)).const_mul (L : ℝ)
    have hle0 : (1 : ℝ) ≤ 0 := ge_of_tendsto htend (Eventually.of_forall hseq)
    linarith

/-- Smoothness order $l[f] = \sup \{l \in \mathbb{N} : f \in C^l([0, T])\}$,
well-defined for functions whose differentiability
orders on `[0, T]` are bounded above. -/
noncomputable def smoothnessOrder (T : ℝ) (f : ℝ → ℝ) : ℕ :=
  sSup {l : ℕ | ContDiffOn ℝ l f (Icc 0 T)}

/-- Smoothness Hölder exponent $\alpha[f] = \sup \{\alpha \in (0, 1] :
f \in C^{l[f], \alpha}([0, T])\}$. -/
noncomputable def smoothnessExponent (T : ℝ) (f : ℝ → ℝ) : ℝ :=
  sSup {α : ℝ | ∃ αN : ℝ≥0, (αN : ℝ) = α ∧ 0 < αN ∧ αN ≤ 1 ∧
    MemHolderSpace (smoothnessOrder T f) αN T f}

end HolderSpaces

/-! ### 2. Fractional and integrated fractional Brownian motion kernels -/

section FBMKernels

/-- Fractional Brownian motion kernel $k_{0, H}(x, x') =
(|x|^{2H} + |x'|^{2H} - |x - x'|^{2H}) / 2$. -/
noncomputable def fbmKernel (H : ℝ) (x x' : ℝ) : ℝ :=
  (|x| ^ (2 * H) + |x'| ^ (2 * H) - |x - x'| ^ (2 * H)) / 2

lemma fbmKernel_def (H x x' : ℝ) :
    fbmKernel H x x' = (|x| ^ (2 * H) + |x'| ^ (2 * H) - |x - x'| ^ (2 * H)) / 2 := by rfl

lemma fbmKernel_symm (H x x' : ℝ) : fbmKernel H x x' = fbmKernel H x' x := by
  simp only [fbmKernel_def, abs_sub_comm]; ring

/-- On `[0, ∞)`, `fbmKernel H` coincides with `ProbabilityTheory.fbmCov H`. -/
lemma fbmKernel_eq_fbmCov {H x x' : ℝ} (hx : 0 ≤ x) (hx' : 0 ≤ x') :
    fbmKernel H x x' = fbmCov H x.toNNReal x'.toNNReal := by
  rw [fbmKernel_def, fbmCov_apply, Real.coe_toNNReal x hx, Real.coe_toNNReal x' hx',
    abs_of_nonneg hx, abs_of_nonneg hx', abs_sub_comm]
  ring

/-- At Hurst exponent $H = 1 / 2$, `fbmKernel (1 / 2)` on `[0, ∞)` equals the Brownian motion
kernel $\min(x, x')$. -/
theorem fbmKernel_half {x x' : ℝ} (hx : 0 ≤ x) (hx' : 0 ≤ x') :
    fbmKernel (1 / 2) x x' = bmKernel x x' := by
  rw [fbmKernel_eq_fbmCov hx hx', fbmCov_half, Real.coe_toNNReal x hx, Real.coe_toNNReal x' hx',
    bmKernel_apply]

/-- Integrated fractional Brownian motion kernel defined by double integration
$k_{1, H}(x, x') = \int_0^x \int_0^{x'} k_{0, H}(z, z') \, \mathrm{d}z' \, \mathrm{d}z$. -/
noncomputable def ifbmKernel (H : ℝ) (x x' : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..x, ∫ z' in (0 : ℝ)..x', fbmKernel H z z'

@[simp]
lemma ifbmKernel_zero (H : ℝ) : ifbmKernel H 0 0 = 0 := by
  simp [ifbmKernel]

/-- Explicit algebraic form of the integrated fractional Brownian motion kernel. -/
noncomputable def ifbmKernelExplicit (H : ℝ) (x x' : ℝ) : ℝ :=
  (1 / (2 * (2 * H + 1))) *
    (x' * x ^ (2 * H + 1) + x * (x') ^ (2 * H + 1) -
      (1 / (2 * (H + 1))) * (x ^ (2 * H + 2) + (x') ^ (2 * H + 2) - |x - x'| ^ (2 * H + 2)))

lemma ifbmKernelExplicit_def (H x x' : ℝ) :
    ifbmKernelExplicit H x x' =
      (1 / (2 * (2 * H + 1))) *
        (x' * x ^ (2 * H + 1) + x * (x') ^ (2 * H + 1) -
          (1 / (2 * (H + 1))) *
            (x ^ (2 * H + 2) + (x') ^ (2 * H + 2) - |x - x'| ^ (2 * H + 2))) :=
  rfl

lemma ifbmKernelExplicit_symm (H x x' : ℝ) :
    ifbmKernelExplicit H x x' = ifbmKernelExplicit H x' x := by
  simp only [ifbmKernelExplicit, abs_sub_comm]; ring

private lemma integral_rpow_zero_to {p a : ℝ} (hp : 0 < p) :
    ∫ t in (0 : ℝ)..a, t ^ p = a ^ (p + 1) / (p + 1) := by
  rw [integral_rpow (Or.inl (by linarith : -1 < p)),
    Real.zero_rpow (by positivity : p + 1 ≠ 0), sub_zero]

private lemma integral_rpow_nonneg_to {p a b : ℝ} (hp : 0 < p) (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, t ^ p = (b ^ (p + 1) - a ^ (p + 1)) / (p + 1) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ p) (Icc 0 b) :=
    ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hp.le
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ t ^ p) volume 0 a :=
    (hcont.mono (Icc_subset_Icc_right hab)).intervalIntegrable_of_Icc ha
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ t ^ p) volume a b :=
    (hcont.mono (Icc_subset_Icc_left ha)).intervalIntegrable_of_Icc hab
  have hsum := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  rw [integral_rpow_zero_to hp, integral_rpow_zero_to hp] at hsum
  linarith [sub_div (b ^ (p + 1)) (a ^ (p + 1)) (p + 1)]

private lemma integral_sub_rpow_zero_to {p u v : ℝ} (hp : 0 < p) (hu : 0 ≤ u) (huv : u ≤ v) :
    ∫ z in (0 : ℝ)..u, (v - z) ^ p = (v ^ (p + 1) - (v - u) ^ (p + 1)) / (p + 1) := by
  rw [intervalIntegral.integral_comp_sub_left (fun t ↦ t ^ p) v, sub_zero,
    integral_rpow_nonneg_to hp (sub_nonneg.mpr huv) (by linarith)]

private lemma integral_abs_sub_rpow_le {p z v : ℝ} (hp : 0 < p) (hz0 : 0 ≤ z) (hzv : z ≤ v) :
    ∫ z' in (0 : ℝ)..v, |z - z'| ^ p =
      (z ^ (p + 1) + (v - z) ^ (p + 1)) / (p + 1) := by
  have hcont : Continuous (fun z' : ℝ ↦ |z - z'| ^ p) :=
    Continuous.rpow_const (continuous_const.sub continuous_id).abs fun _ ↦ Or.inr hp.le
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 z) (hcont.intervalIntegrable z v)]
  have h1 : ∫ z' in (0 : ℝ)..z, |z - z'| ^ p = z ^ (p + 1) / (p + 1) := by
    have hcongr : EqOn (fun z' : ℝ ↦ |z - z'| ^ p) (fun z' : ℝ ↦ (z - z') ^ p) (uIcc 0 z) := by
      intro z' hz'
      rw [uIcc_of_le hz0] at hz'
      dsimp only
      rw [abs_of_nonneg (by linarith [hz'.2])]
    rw [intervalIntegral.integral_congr hcongr, integral_sub_rpow_zero_to hp hz0 le_rfl,
      sub_self, Real.zero_rpow (by positivity), sub_zero]
  have h2 : ∫ z' in z..v, |z - z'| ^ p = (v - z) ^ (p + 1) / (p + 1) := by
    have hcongr : EqOn (fun z' : ℝ ↦ |z - z'| ^ p) (fun z' : ℝ ↦ (z' - z) ^ p) (uIcc z v) := by
      intro z' hz'
      rw [uIcc_of_le hzv] at hz'
      dsimp only
      rw [abs_sub_comm, abs_of_nonneg (by linarith [hz'.1])]
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_comp_sub_right (fun u ↦ u ^ p) z, sub_self,
      integral_rpow_zero_to hp]
  rw [h1, h2, add_div]

private lemma integral_abs_sub_rpow_ge {p z v : ℝ} (hp : 0 < p) (hv0 : 0 ≤ v) (hvz : v ≤ z) :
    ∫ z' in (0 : ℝ)..v, |z - z'| ^ p =
      (z ^ (p + 1) - (z - v) ^ (p + 1)) / (p + 1) := by
  have hcongr : EqOn (fun z' : ℝ ↦ |z - z'| ^ p) (fun z' : ℝ ↦ (z - z') ^ p) (uIcc 0 v) := by
    intro z' hz'
    rw [uIcc_of_le hv0] at hz'
    dsimp only
    rw [abs_of_nonneg (by linarith [hz'.2])]
  rw [intervalIntegral.integral_congr hcongr, integral_sub_rpow_zero_to hp hv0 hvz]

private lemma ifbmKernel_eq_explicit_of_le {H u v : ℝ} (hH : 0 < H) (hu : 0 ≤ u) (huv : u ≤ v) :
    ifbmKernel H u v = ifbmKernelExplicit H u v := by
  have hv : 0 ≤ v := hu.trans huv
  have hp : 0 < 2 * H := by positivity
  have hp1 : 0 < 2 * H + 1 := by positivity
  have hinner (z : ℝ) (hz : z ∈ uIcc 0 u) :
      (∫ z' in (0 : ℝ)..v, fbmKernel H z z') =
        (v * z ^ (2 * H) + v ^ (2 * H + 1) / (2 * H + 1) -
          (z ^ (2 * H + 1) + (v - z) ^ (2 * H + 1)) / (2 * H + 1)) / 2 := by
    rw [uIcc_of_le hu] at hz
    have hcongr : EqOn (fun z' : ℝ ↦ fbmKernel H z z')
        (fun z' : ℝ ↦ ((z ^ (2 * H) + (z') ^ (2 * H) - |z - z'| ^ (2 * H)) / 2))
        (uIcc 0 v) := by
      intro z' hz'
      rw [uIcc_of_le hv] at hz'
      simp [fbmKernel_def, abs_of_nonneg hz.1, abs_of_nonneg hz'.1]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_div]
    congr 1
    have hi1 : IntervalIntegrable (fun _ : ℝ ↦ z ^ (2 * H)) volume 0 v :=
      continuous_const.intervalIntegrable 0 v
    have hi2 : IntervalIntegrable (fun z' : ℝ ↦ (z') ^ (2 * H)) volume 0 v :=
      (ContinuousOn.rpow_const continuousOn_id
        (fun _ _ ↦ Or.inr hp.le)).intervalIntegrable_of_Icc hv
    have hi3 : IntervalIntegrable (fun z' : ℝ ↦ |z - z'| ^ (2 * H)) volume 0 v :=
      (Continuous.rpow_const (continuous_const.sub continuous_id).abs
        (fun _ ↦ Or.inr hp.le)).intervalIntegrable 0 v
    rw [intervalIntegral.integral_sub (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      integral_rpow_zero_to hp, integral_abs_sub_rpow_le hp hz.1 (hz.2.trans huv)]
  rw [ifbmKernel, intervalIntegral.integral_congr hinner, intervalIntegral.integral_div]
  have hj1 : IntervalIntegrable (fun z : ℝ ↦ v * z ^ (2 * H)) volume 0 u :=
    ((ContinuousOn.rpow_const continuousOn_id
      (fun _ _ ↦ Or.inr hp.le)).const_smul v).intervalIntegrable_of_Icc hu
  have hj2 : IntervalIntegrable (fun _ : ℝ ↦ v ^ (2 * H + 1) / (2 * H + 1)) volume 0 u :=
    continuous_const.intervalIntegrable 0 u
  have hj3a : IntervalIntegrable (fun z : ℝ ↦ z ^ (2 * H + 1)) volume 0 u :=
    (ContinuousOn.rpow_const continuousOn_id (fun _ _ ↦ Or.inr hp1.le)).intervalIntegrable_of_Icc hu
  have hj3b : IntervalIntegrable (fun z : ℝ ↦ (v - z) ^ (2 * H + 1)) volume 0 u :=
    (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
      (fun _ _ ↦ Or.inr hp1.le)).intervalIntegrable_of_Icc hu
  have hj3 : IntervalIntegrable
      (fun z : ℝ ↦ (z ^ (2 * H + 1) + (v - z) ^ (2 * H + 1)) / (2 * H + 1)) volume 0 u :=
    (hj3a.add hj3b).div_const _
  rw [intervalIntegral.integral_sub (hj1.add hj2) hj3, intervalIntegral.integral_add hj1 hj2,
    intervalIntegral.integral_const_mul, integral_rpow_zero_to hp,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    intervalIntegral.integral_div, intervalIntegral.integral_add hj3a hj3b,
    integral_rpow_zero_to hp1, integral_sub_rpow_zero_to hp1 hu huv]
  rw [ifbmKernelExplicit, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv)]
  have h1 : (2 * H + 1 : ℝ) ≠ 0 := by positivity
  have h2 : (H + 1 : ℝ) ≠ 0 := by positivity
  have h3 : (2 * H + 1 + 1 : ℝ) = 2 * H + 2 := by ring
  rw [h3]
  field_simp [h1, h2]
  ring

/-- **Explicit Evaluation of the Integrated fBM Kernel**: for $H > 0$ and $x, x' \ge 0$,
the double integral `ifbmKernel H x x'`
equals `ifbmKernelExplicit H x x'`. -/
theorem ifbmKernel_eq_ifbmKernelExplicit {H x x' : ℝ} (hH : 0 < H) (hx : 0 ≤ x) (hx' : 0 ≤ x') :
    ifbmKernel H x x' = ifbmKernelExplicit H x x' := by
  rcases le_total x x' with hle | hge
  · exact ifbmKernel_eq_explicit_of_le hH hx hle
  · have hp : 0 < 2 * H := by positivity
    have hp1 : 0 < 2 * H + 1 := by positivity
    let φ (z : ℝ) : ℝ := ∫ z' in (0 : ℝ)..x', fbmKernel H z z'
    have hφ_le (z : ℝ) (hz : z ∈ Icc 0 x') :
        φ z = (x' * z ^ (2 * H) + (x') ^ (2 * H + 1) / (2 * H + 1) -
          (z ^ (2 * H + 1) + (x' - z) ^ (2 * H + 1)) / (2 * H + 1)) / 2 := by
      have hcongr : EqOn (fun z' : ℝ ↦ fbmKernel H z z')
          (fun z' : ℝ ↦ ((z ^ (2 * H) + (z') ^ (2 * H) - |z - z'| ^ (2 * H)) / 2))
          (uIcc 0 x') := by
        intro z' hz'
        rw [uIcc_of_le hx'] at hz'
        simp [fbmKernel_def, abs_of_nonneg hz.1, abs_of_nonneg hz'.1]
      dsimp only [φ]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_div]
      congr 1
      have hi1 : IntervalIntegrable (fun _ : ℝ ↦ z ^ (2 * H)) volume 0 x' :=
        continuous_const.intervalIntegrable 0 x'
      have hi2 : IntervalIntegrable (fun z' : ℝ ↦ (z') ^ (2 * H)) volume 0 x' :=
        (ContinuousOn.rpow_const continuousOn_id
          (fun _ _ ↦ Or.inr hp.le)).intervalIntegrable_of_Icc hx'
      have hi3 : IntervalIntegrable (fun z' : ℝ ↦ |z - z'| ^ (2 * H)) volume 0 x' :=
        (Continuous.rpow_const (continuous_const.sub continuous_id).abs
          (fun _ ↦ Or.inr hp.le)).intervalIntegrable 0 x'
      rw [intervalIntegral.integral_sub (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul,
        integral_rpow_zero_to hp, integral_abs_sub_rpow_le hp hz.1 hz.2]
    have hφ_ge (z : ℝ) (hz : z ∈ Icc x' x) :
        φ z = (x' * z ^ (2 * H) + (x') ^ (2 * H + 1) / (2 * H + 1) -
          (z ^ (2 * H + 1) - (z - x') ^ (2 * H + 1)) / (2 * H + 1)) / 2 := by
      have hz0 : 0 ≤ z := hx'.trans hz.1
      have hcongr : EqOn (fun z' : ℝ ↦ fbmKernel H z z')
          (fun z' : ℝ ↦ ((z ^ (2 * H) + (z') ^ (2 * H) - |z - z'| ^ (2 * H)) / 2))
          (uIcc 0 x') := by
        intro z' hz'
        rw [uIcc_of_le hx'] at hz'
        simp [fbmKernel_def, abs_of_nonneg hz0, abs_of_nonneg hz'.1]
      dsimp only [φ]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_div]
      congr 1
      have hi1 : IntervalIntegrable (fun _ : ℝ ↦ z ^ (2 * H)) volume 0 x' :=
        continuous_const.intervalIntegrable 0 x'
      have hi2 : IntervalIntegrable (fun z' : ℝ ↦ (z') ^ (2 * H)) volume 0 x' :=
        (ContinuousOn.rpow_const continuousOn_id
          (fun _ _ ↦ Or.inr hp.le)).intervalIntegrable_of_Icc hx'
      have hi3 : IntervalIntegrable (fun z' : ℝ ↦ |z - z'| ^ (2 * H)) volume 0 x' :=
        (Continuous.rpow_const (continuous_const.sub continuous_id).abs
          (fun _ ↦ Or.inr hp.le)).intervalIntegrable 0 x'
      rw [intervalIntegral.integral_sub (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul,
        integral_rpow_zero_to hp, integral_abs_sub_rpow_ge hp hx' hz.1]
    have hφ_int1 : IntervalIntegrable φ volume 0 x' := by
      rw [intervalIntegrable_congr
        (fun z hz ↦ hφ_le z (Ioc_subset_Icc_self (uIoc_of_le hx' ▸ hz)))]
      have hj1 : IntervalIntegrable (fun z : ℝ ↦ x' * z ^ (2 * H)) volume 0 x' :=
        ((ContinuousOn.rpow_const continuousOn_id
          (fun _ _ ↦ Or.inr hp.le)).const_smul x').intervalIntegrable_of_Icc hx'
      have hj2 : IntervalIntegrable (fun _ : ℝ ↦ (x') ^ (2 * H + 1) / (2 * H + 1)) volume 0 x' :=
        continuous_const.intervalIntegrable 0 x'
      have hj3a : IntervalIntegrable (fun z : ℝ ↦ z ^ (2 * H + 1)) volume 0 x' :=
        (ContinuousOn.rpow_const continuousOn_id
          (fun _ _ ↦ Or.inr hp1.le)).intervalIntegrable_of_Icc hx'
      have hj3b : IntervalIntegrable (fun z : ℝ ↦ (x' - z) ^ (2 * H + 1)) volume 0 x' :=
        (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
          (fun _ _ ↦ Or.inr hp1.le)).intervalIntegrable_of_Icc hx'
      exact ((hj1.add hj2).sub ((hj3a.add hj3b).div_const _)).div_const 2
    have hφ_int2 : IntervalIntegrable φ volume x' x := by
      rw [intervalIntegrable_congr
        (fun z hz ↦ hφ_ge z (Ioc_subset_Icc_self (uIoc_of_le hge ▸ hz)))]
      have hj1 : IntervalIntegrable (fun z : ℝ ↦ x' * z ^ (2 * H)) volume x' x :=
        ((ContinuousOn.rpow_const continuousOn_id
          (fun _ _ ↦ Or.inr hp.le)).const_smul x').intervalIntegrable_of_Icc hge
      have hj2 : IntervalIntegrable (fun _ : ℝ ↦ (x') ^ (2 * H + 1) / (2 * H + 1)) volume x' x :=
        continuous_const.intervalIntegrable x' x
      have hj3a : IntervalIntegrable (fun z : ℝ ↦ z ^ (2 * H + 1)) volume x' x :=
        (ContinuousOn.rpow_const continuousOn_id
          (fun _ _ ↦ Or.inr hp1.le)).intervalIntegrable_of_Icc hge
      have hj3b : IntervalIntegrable (fun z : ℝ ↦ (z - x') ^ (2 * H + 1)) volume x' x :=
        (ContinuousOn.rpow_const (continuousOn_id.sub continuousOn_const)
          (fun _ _ ↦ Or.inr hp1.le)).intervalIntegrable_of_Icc hge
      exact ((hj1.add hj2).sub ((hj3a.sub hj3b).div_const _)).div_const 2
    change ∫ z in (0 : ℝ)..x, φ z = ifbmKernelExplicit H x x'
    rw [← intervalIntegral.integral_add_adjacent_intervals hφ_int1 hφ_int2]
    have hpart1 : ∫ z in (0 : ℝ)..x', φ z = ifbmKernelExplicit H x' x' :=
      ifbmKernel_eq_explicit_of_le hH hx' le_rfl
    rw [hpart1]
    have hpart2 : ∫ z in x'..x, φ z =
        ((x' * ((x ^ (2 * H + 1) - (x') ^ (2 * H + 1)) / (2 * H + 1)) +
          (x - x') * ((x') ^ (2 * H + 1) / (2 * H + 1)) -
          (((x ^ (2 * H + 2) - (x') ^ (2 * H + 2)) / (2 * H + 2) -
            (x - x') ^ (2 * H + 2) / (2 * H + 2)) / (2 * H + 1))) / 2) := by
      rw [intervalIntegral.integral_congr (uIcc_of_le hge ▸ fun z hz ↦ hφ_ge z hz),
        intervalIntegral.integral_div]
      congr 1
      have hj1 : IntervalIntegrable (fun z : ℝ ↦ x' * z ^ (2 * H)) volume x' x :=
        ((ContinuousOn.rpow_const continuousOn_id
          (fun _ _ ↦ Or.inr hp.le)).const_smul x').intervalIntegrable_of_Icc hge
      have hj2 : IntervalIntegrable (fun _ : ℝ ↦ (x') ^ (2 * H + 1) / (2 * H + 1)) volume x' x :=
        continuous_const.intervalIntegrable x' x
      have hj3a : IntervalIntegrable (fun z : ℝ ↦ z ^ (2 * H + 1)) volume x' x :=
        (ContinuousOn.rpow_const continuousOn_id
          (fun _ _ ↦ Or.inr hp1.le)).intervalIntegrable_of_Icc hge
      have hj3b : IntervalIntegrable (fun z : ℝ ↦ (z - x') ^ (2 * H + 1)) volume x' x :=
        (ContinuousOn.rpow_const (continuousOn_id.sub continuousOn_const)
          (fun _ _ ↦ Or.inr hp1.le)).intervalIntegrable_of_Icc hge
      rw [intervalIntegral.integral_sub (hj1.add hj2) ((hj3a.sub hj3b).div_const _),
        intervalIntegral.integral_add hj1 hj2, intervalIntegral.integral_const_mul,
        integral_rpow_nonneg_to hp hx' hge, intervalIntegral.integral_const, smul_eq_mul,
        intervalIntegral.integral_div, intervalIntegral.integral_sub hj3a hj3b,
        integral_rpow_nonneg_to hp1 hx' hge,
        intervalIntegral.integral_comp_sub_right (fun u ↦ u ^ (2 * H + 1)) x', sub_self,
        integral_rpow_zero_to hp1]
      have h3 : (2 * H + 1 + 1 : ℝ) = 2 * H + 2 := by ring
      rw [h3]
    rw [hpart2, ifbmKernelExplicit, ifbmKernelExplicit, sub_self, abs_zero,
      Real.zero_rpow (by positivity), abs_of_nonneg (sub_nonneg.mpr hge)]
    have h1 : (2 * H + 1 : ℝ) ≠ 0 := by positivity
    have h2 : (H + 1 : ℝ) ≠ 0 := by positivity
    have h3 : (2 * H + 2 : ℝ) ≠ 0 := by positivity
    field_simp [h1, h2, h3]
    ring

/-- Family of true-process covariance kernels $k_{l, H}$ (`l = 0` for fBM, `l = 1` for iFBM) on
`[0, ∞)`. -/
noncomputable def gpPriorKernel (l : ℕ) (H : ℝ) (x x' : ℝ) : ℝ :=
  match l with
  | 0 => fbmKernel H (max x 0) (max x' 0)
  | _ => ifbmKernel H (max x 0) (max x' 0)

@[simp]
lemma gpPriorKernel_zero {H x x' : ℝ} (hx : 0 ≤ x) (hx' : 0 ≤ x') :
    gpPriorKernel 0 H x x' = fbmKernel H x x' := by
  simp [gpPriorKernel, max_eq_left hx, max_eq_left hx']

@[simp]
lemma gpPriorKernel_one {H x x' : ℝ} (hx : 0 ≤ x) (hx' : 0 ≤ x') :
    gpPriorKernel 1 H x x' = ifbmKernel H x x' := by
  simp [gpPriorKernel, max_eq_left hx, max_eq_left hx']

private lemma sum_adjacent_intervals_zero_to {f : ℝ → ℝ} {a : ℝ}
    (hf : Continuous f) {M : ℕ} (hM : 1 ≤ M) :
    ∫ x in (0 : ℝ)..a, f x =
      ∑ p ∈ Finset.range M, ∫ x in ((p : ℝ) * a / (M : ℝ))..(((p + 1 : ℕ) : ℝ) * a / (M : ℝ)),
        f x := by
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hrec : ∀ k ≤ M, ∫ x in (0 : ℝ)..((k : ℝ) * a / (M : ℝ)), f x =
      ∑ p ∈ Finset.range k,
        ∫ x in ((p : ℝ) * a / (M : ℝ))..(((p + 1 : ℕ) : ℝ) * a / (M : ℝ)), f x := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hk),
        intervalIntegral.integral_add_adjacent_intervals
          (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  have h := hrec M le_rfl
  rwa [mul_div_cancel_left₀ _ hMR.ne'] at h

private lemma continuous_integral_snd {F : ℝ × ℝ → ℝ} (hF : Continuous F) {u v : ℝ}
    (huv : u ≤ v) :
    Continuous (fun z : ℝ ↦ ∫ z' in u..v, F (z, z')) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  rw [Metric.continuousAt_iff]
  intro η hη
  have hlen_pos : 0 < v - u + 1 := by linarith
  let Qbox : Set (ℝ × ℝ) := Icc (z₀ - 1) (z₀ + 1) ×ˢ Icc u v
  have hQuc : UniformContinuousOn F Qbox :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hF.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hQuc
  obtain ⟨γ, hγ_pos, hγ⟩ := hQuc (η / (2 * (v - u + 1))) (div_pos hη (by positivity))
  refine ⟨min γ 1, lt_min hγ_pos zero_lt_one, fun z hz ↦ ?_⟩
  have hz1 : |z - z₀| < 1 := (Real.dist_eq z z₀ ▸ hz).trans_le (min_le_right _ _)
  have hzγ : dist z z₀ < γ := hz.trans_le (min_le_left _ _)
  have hi1 : IntervalIntegrable (fun z' ↦ F (z, z')) volume u v :=
    (hF.comp₂ continuous_const continuous_id).intervalIntegrable u v
  have hi2 : IntervalIntegrable (fun z' ↦ F (z₀, z')) volume u v :=
    (hF.comp₂ continuous_const continuous_id).intervalIntegrable u v
  rw [Real.dist_eq, ← intervalIntegral.integral_sub hi1 hi2]
  have hn := intervalIntegral.norm_integral_le_of_norm_le_const (a := u) (b := v)
    (f := fun z' ↦ F (z, z') - F (z₀, z'))
    (C := η / (2 * (v - u + 1))) fun z' hz' ↦ by
      rw [uIoc_of_le huv] at hz'
      have hm1 : (z, z') ∈ Qbox :=
        ⟨⟨by linarith [abs_lt.mp hz1], by linarith [abs_lt.mp hz1]⟩, hz'.1.le, hz'.2⟩
      have hm2 : (z₀, z') ∈ Qbox := ⟨⟨by linarith, by linarith⟩, hz'.1.le, hz'.2⟩
      have hd : dist (z, z') (z₀, z') < γ := by simp [Prod.dist_eq, hzγ]
      rw [Real.norm_eq_abs, ← Real.dist_eq]
      exact (hγ (z, z') hm1 (z₀, z') hm2 hd).le
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr huv)] at hn
  have hle_eta : η / (2 * (v - u + 1)) * (v - u) ≤ η / 2 := by
    calc η / (2 * (v - u + 1)) * (v - u)
        ≤ η / (2 * (v - u + 1)) * (v - u + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = η / 2 := by field_simp [hlen_pos.ne']
  linarith

private lemma tendsto_double_riemann_fbmKernel {H a b : ℝ} (hH : 0 < H) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Tendsto (fun M : ℕ ↦
      (a / (M + 1 : ℝ)) * (b / (M + 1 : ℝ)) *
        ∑ p ∈ Finset.range (M + 1), ∑ q ∈ Finset.range (M + 1),
          fbmCov H ((p : ℝ) * a / (M + 1 : ℝ)).toNNReal ((q : ℝ) * b / (M + 1 : ℝ)).toNNReal)
      atTop (𝓝 (ifbmKernel H a b)) := by
  by_cases ha0 : a = 0
  · subst ha0; simp [ifbmKernel]
  by_cases hb0 : b = 0
  · subst hb0; simp [ifbmKernel]
  have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  have hp2 : 0 ≤ 2 * H := by positivity
  let F : ℝ × ℝ → ℝ := fun z ↦ fbmKernel H z.1 z.2
  have hF_cont : Continuous F :=
    (((continuous_fst.abs.rpow_const fun _ ↦ Or.inr hp2).add
      (continuous_snd.abs.rpow_const fun _ ↦ Or.inr hp2)).sub
      ((continuous_fst.sub continuous_snd).abs.rpow_const fun _ ↦ Or.inr hp2)).div_const 2
  let Kbox : Set (ℝ × ℝ) := Icc 0 a ×ˢ Icc 0 b
  have huc : UniformContinuousOn F Kbox :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hF_cont.continuousOn
  have hφ_cont : Continuous (fun z : ℝ ↦ ∫ z' in (0 : ℝ)..b, fbmKernel H z z') :=
    continuous_integral_snd hF_cont hb
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / (2 * (a * b))) (div_pos hε (by positivity))
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (max (a / δ) (b / δ))
  refine ⟨M₀, fun M hM ↦ ?_⟩
  let N : ℕ := M + 1
  have hN1 : 1 ≤ N := Nat.succ_pos M
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN_gt : max (a / δ) (b / δ) < (N : ℝ) :=
    hM₀.trans_le (Nat.cast_le.mpr (Nat.le_succ_of_le hM))
  have hstep_a : a / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hNR_pos, mul_comm]
    exact (div_lt_iff₀ hδ_pos).mp ((le_max_left _ _).trans_lt hN_gt)
  have hstep_b : b / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hNR_pos, mul_comm]
    exact (div_lt_iff₀ hδ_pos).mp ((le_max_right _ _).trans_lt hN_gt)
  let xpt (p : ℕ) : ℝ := (p : ℝ) * a / (N : ℝ)
  let ypt (q : ℕ) : ℝ := (q : ℝ) * b / (N : ℝ)
  have hdecomp : ifbmKernel H a b =
      ∑ p ∈ Finset.range N, ∑ q ∈ Finset.range N,
        ∫ z in xpt p..xpt (p + 1), ∫ z' in ypt q..ypt (q + 1), F (z, z') := by
    rw [ifbmKernel, sum_adjacent_intervals_zero_to hφ_cont hN1]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hinner_eq (z : ℝ) :
        (∫ z' in (0 : ℝ)..b, fbmKernel H z z') =
          ∑ q ∈ Finset.range N, ∫ z' in ypt q..ypt (q + 1), F (z, z') :=
      sum_adjacent_intervals_zero_to (hF_cont.comp₂ continuous_const continuous_id) hN1
    simp_rw [hinner_eq]
    rw [intervalIntegral.integral_finsetSum]
    intro q _
    have hyq_le : ypt q ≤ ypt (q + 1) := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ q)) hb) hNR_pos.le
    exact (continuous_integral_snd hF_cont hyq_le).intervalIntegrable _ _
  have hsum_eq : (a / (N : ℝ)) * (b / (N : ℝ)) *
      ∑ p ∈ Finset.range N, ∑ q ∈ Finset.range N,
        fbmCov H (xpt p).toNNReal (ypt q).toNNReal =
      ∑ p ∈ Finset.range N, ∑ q ∈ Finset.range N,
        (a / (N : ℝ)) * (b / (N : ℝ)) * F (xpt p, ypt q) := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    have hxp_nn : 0 ≤ xpt p := div_nonneg (mul_nonneg (Nat.cast_nonneg p) ha) hNR_pos.le
    have hyq_nn : 0 ≤ ypt q := div_nonneg (mul_nonneg (Nat.cast_nonneg q) hb) hNR_pos.le
    rw [← fbmKernel_eq_fbmCov hxp_nn hyq_nn]
  have hgoal_eq :
      (a / (M + 1 : ℝ)) * (b / (M + 1 : ℝ)) *
        ∑ p ∈ Finset.range (M + 1), ∑ q ∈ Finset.range (M + 1),
          fbmCov H ((p : ℝ) * a / (M + 1 : ℝ)).toNNReal ((q : ℝ) * b / (M + 1 : ℝ)).toNNReal =
      (a / (N : ℝ)) * (b / (N : ℝ)) *
        ∑ p ∈ Finset.range N, ∑ q ∈ Finset.range N,
          fbmCov H (xpt p).toNNReal (ypt q).toNNReal := by
    dsimp [N, xpt, ypt]; push_cast; rfl
  rw [hgoal_eq, hsum_eq, hdecomp, Real.dist_eq, ← Finset.sum_sub_distrib]
  have hcell (p q : ℕ) (hp : p ∈ Finset.range N) (hq : q ∈ Finset.range N) :
      |(a / (N : ℝ)) * (b / (N : ℝ)) * F (xpt p, ypt q) -
          ∫ z in xpt p..xpt (p + 1), ∫ z' in ypt q..ypt (q + 1), F (z, z')| ≤
        (a / (N : ℝ)) * (b / (N : ℝ)) * (ε / (2 * (a * b))) := by
    have hpN : p < N := Finset.mem_range.mp hp
    have hqN : q < N := Finset.mem_range.mp hq
    have hx_step : xpt (p + 1) - xpt p = a / (N : ℝ) := by
      dsimp [xpt]; push_cast; ring
    have hy_step : ypt (q + 1) - ypt q = b / (N : ℝ) := by
      dsimp [ypt]; push_cast; ring
    have hx_le : xpt p ≤ xpt (p + 1) := by linarith [div_pos ha_pos hNR_pos]
    have hy_le : ypt q ≤ ypt (q + 1) := by linarith [div_pos hb_pos hNR_pos]
    have hconst : (a / (N : ℝ)) * (b / (N : ℝ)) * F (xpt p, ypt q) =
        ∫ z in xpt p..xpt (p + 1), ∫ z' in ypt q..ypt (q + 1), F (xpt p, ypt q) := by
      simp only [intervalIntegral.integral_const, hx_step, hy_step, smul_eq_mul]
      ring
    rw [hconst, abs_sub_comm]
    have hinner_diff (z : ℝ) (hz : z ∈ Icc (xpt p) (xpt (p + 1))) :
        |(∫ z' in ypt q..ypt (q + 1), F (z, z')) -
            (∫ z' in ypt q..ypt (q + 1), F (xpt p, ypt q))| ≤
          (b / (N : ℝ)) * (ε / (2 * (a * b))) := by
      have hi1 : IntervalIntegrable (fun z' ↦ F (z, z')) volume (ypt q) (ypt (q + 1)) :=
        (hF_cont.comp₂ continuous_const continuous_id).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun _ ↦ F (xpt p, ypt q)) volume (ypt q) (ypt (q + 1)) :=
        continuous_const.intervalIntegrable _ _
      rw [← intervalIntegral.integral_sub hi1 hi2]
      have hn := intervalIntegral.norm_integral_le_of_norm_le_const (a := ypt q)
        (b := ypt (q + 1)) (f := fun z' ↦ F (z, z') - F (xpt p, ypt q))
        (C := ε / (2 * (a * b))) fun z' hz' ↦ by
          rw [uIoc_of_le hy_le] at hz'
          have hxp_0 : 0 ≤ xpt p := div_nonneg (mul_nonneg (Nat.cast_nonneg p) ha) hNR_pos.le
          have hxp_a : xpt (p + 1) ≤ a := by
            dsimp [xpt]
            rw [div_le_iff₀ hNR_pos]
            have hp1_le : ((p + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.succ_le_of_lt hpN)
            nlinarith
          have hyq_0 : 0 ≤ ypt q := div_nonneg (mul_nonneg (Nat.cast_nonneg q) hb) hNR_pos.le
          have hyq_b : ypt (q + 1) ≤ b := by
            dsimp [ypt]
            rw [div_le_iff₀ hNR_pos]
            have hq1_le : ((q + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.succ_le_of_lt hqN)
            nlinarith
          have hm1 : (z, z') ∈ Kbox :=
            ⟨⟨hxp_0.trans hz.1, hz.2.trans hxp_a⟩, hyq_0.trans hz'.1.le, hz'.2.trans hyq_b⟩
          have hm2 : (xpt p, ypt q) ∈ Kbox :=
            ⟨⟨hxp_0, hx_le.trans hxp_a⟩, hyq_0, hy_le.trans hyq_b⟩
          have hdx : dist z (xpt p) < δ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hz.1)]
            linarith [hz.2]
          have hdy : dist z' (ypt q) < δ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hz'.1.le)]
            linarith [hz'.2]
          have hd : dist (z, z') (xpt p, ypt q) < δ := max_lt hdx hdy
          rw [Real.norm_eq_abs, ← Real.dist_eq]
          exact (hδ (z, z') hm1 (xpt p, ypt q) hm2 hd).le
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hy_le), hy_step, mul_comm] at hn
      exact hn
    have hcont_g : Continuous (fun z : ℝ ↦ ∫ z' in ypt q..ypt (q + 1), F (z, z')) :=
      continuous_integral_snd hF_cont hy_le
    rw [← intervalIntegral.integral_sub (hcont_g.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)]
    have hn_outer := intervalIntegral.norm_integral_le_of_norm_le_const (a := xpt p)
      (b := xpt (p + 1)) (C := (b / (N : ℝ)) * (ε / (2 * (a * b)))) fun z hz ↦ by
        rw [uIoc_of_le hx_le] at hz
        exact Real.norm_eq_abs _ ▸ hinner_diff z ⟨hz.1.le, hz.2⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx_le), hx_step] at hn_outer
    linarith [hn_outer]
  calc |∑ p ∈ Finset.range N, ((∑ q ∈ Finset.range N,
          (a / (N : ℝ)) * (b / (N : ℝ)) * F (xpt p, ypt q)) -
        (∑ q ∈ Finset.range N,
          ∫ z in xpt p..xpt (p + 1), ∫ z' in ypt q..ypt (q + 1), F (z, z')))|
      ≤ ∑ p ∈ Finset.range N, ∑ q ∈ Finset.range N,
          |(a / (N : ℝ)) * (b / (N : ℝ)) * F (xpt p, ypt q) -
            ∫ z in xpt p..xpt (p + 1), ∫ z' in ypt q..ypt (q + 1), F (z, z')| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
        rw [← Finset.sum_sub_distrib]
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ Finset.range N, ∑ q ∈ Finset.range N,
          (a / (N : ℝ)) * (b / (N : ℝ)) * (ε / (2 * (a * b))) :=
        Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun q hq ↦ hcell p q hp hq
    _ = ε / 2 := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp [hNR_pos.ne', ha_pos.ne', hb_pos.ne']
    _ < ε := half_lt_self hε

/-- Positive semidefiniteness (`ProbabilityTheory.IsCovarianceKernel`) of both `gpPriorKernel 0 H`
and `gpPriorKernel 1 H` for every $H \in (0, 1]$. -/
theorem isCovarianceKernel_gpPriorKernel {l : ℕ} (hl : l = 0 ∨ l = 1) {H : ℝ}
    (hH0 : 0 < H) (hH1 : H ≤ 1) :
    IsCovarianceKernel (gpPriorKernel l H) := by
  rcases hl with rfl | rfl
  · have htonn (u : ℝ) : (max u 0).toNNReal = u.toNNReal := by
      rcases le_total 0 u with hu | hu
      · simp [max_eq_left hu]
      · simp [max_eq_right hu, Real.toNNReal_of_nonpos hu]
    have hcov : gpPriorKernel 0 H = fun x x' : ℝ ↦ fbmCov H x.toNNReal x'.toNNReal := by
      ext x x'
      simp [gpPriorKernel, fbmKernel_eq_fbmCov (le_max_right x 0) (le_max_right x' 0), htonn]
    rw [hcov]
    exact (isCovarianceKernel_fbmCov hH0 hH1).comp (fun x : ℝ ↦ x.toNNReal)
  · rw [isCovarianceKernel_iff]
    intro I
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun c ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm]
      ext i j
      simp only [Matrix.transpose_apply, Matrix.of_apply, gpPriorKernel,
        ifbmKernel_eq_ifbmKernelExplicit hH0 (le_max_right _ _) (le_max_right _ _),
        ifbmKernelExplicit_symm]
    · simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
      classical
      let a (i : I) : ℝ := max i.1 0
      let R (M : ℕ) : ℝ :=
        ∑ i : I, ∑ j : I, c i * c j *
          ((a i / (M + 1 : ℝ)) * (a j / (M + 1 : ℝ)) *
            ∑ p ∈ Finset.range (M + 1), ∑ q ∈ Finset.range (M + 1),
              fbmCov H ((p : ℝ) * a i / (M + 1 : ℝ)).toNNReal
                ((q : ℝ) * a j / (M + 1 : ℝ)).toNNReal)
      have hR_nonneg (M : ℕ) : 0 ≤ R M := by
        let φ (pi : Fin (M + 1) × I) : ℝ≥0 := ((pi.1.1 : ℝ) * a pi.2 / (M + 1 : ℝ)).toNNReal
        let w (pi : Fin (M + 1) × I) : ℝ := c pi.2 * (a pi.2 / (M + 1 : ℝ))
        have hpsd := ((isCovarianceKernel_fbmCov hH0 hH1).comp φ) Finset.univ
        have hnn := hpsd.dotProduct_mulVec_nonneg
          (fun u : (Finset.univ : Finset (Fin (M + 1) × I)) ↦ w u.1)
        simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum] at hnn
        have hsum_eq :
            (∑ u : (Finset.univ : Finset (Fin (M + 1) × I)),
              ∑ v : (Finset.univ : Finset (Fin (M + 1) × I)),
                w u.1 * (fbmCov H (φ u.1) (φ v.1) * w v.1)) = R M := by
          let eUniv : (Finset.univ : Finset (Fin (M + 1) × I)) ≃ Fin (M + 1) × I :=
            { toFun := Subtype.val
              invFun := fun x ↦ ⟨x, Finset.mem_univ x⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
          have he1 :
              (∑ u : (Finset.univ : Finset (Fin (M + 1) × I)),
                ∑ v : (Finset.univ : Finset (Fin (M + 1) × I)),
                  w u.1 * (fbmCov H (φ u.1) (φ v.1) * w v.1)) =
              ∑ pi : Fin (M + 1) × I, ∑ qj : Fin (M + 1) × I,
                w pi * (fbmCov H (φ pi) (φ qj) * w qj) := by
            refine (Equiv.sum_comp eUniv (fun pi ↦
              ∑ v : (Finset.univ : Finset (Fin (M + 1) × I)),
                w pi * (fbmCov H (φ pi) (φ v.1) * w v.1))).trans ?_
            refine Finset.sum_congr rfl fun pi _ ↦ ?_
            exact Equiv.sum_comp eUniv (fun qj ↦ w pi * (fbmCov H (φ pi) (φ qj) * w qj))
          rw [he1]
          dsimp [w, φ, R]
          simp_rw [Fintype.sum_prod_type]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hswap : (∑ p : Fin (M + 1), ∑ q : Fin (M + 1), ∑ j : I,
                c i * (a i / (M + 1 : ℝ)) *
                  (fbmCov H ((p.1 : ℝ) * a i / (M + 1 : ℝ)).toNNReal
                    ((q.1 : ℝ) * a j / (M + 1 : ℝ)).toNNReal *
                    (c j * (a j / (M + 1 : ℝ))))) =
              ∑ j : I, ∑ p : Fin (M + 1), ∑ q : Fin (M + 1),
                c i * (a i / (M + 1 : ℝ)) *
                  (fbmCov H ((p.1 : ℝ) * a i / (M + 1 : ℝ)).toNNReal
                    ((q.1 : ℝ) * a j / (M + 1 : ℝ)).toNNReal *
                    (c j * (a j / (M + 1 : ℝ)))) := by
            refine (Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm).trans Finset.sum_comm
          rw [hswap]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          let g (p q : ℕ) : ℝ :=
            c i * (a i / (M + 1 : ℝ)) *
              (fbmCov H ((p : ℝ) * a i / (M + 1 : ℝ)).toNNReal
                ((q : ℝ) * a j / (M + 1 : ℝ)).toNNReal *
                (c j * (a j / (M + 1 : ℝ))))
          change (∑ p : Fin (M + 1), ∑ q : Fin (M + 1), g p q) = _
          rw [Fin.sum_univ_eq_sum_range (fun p ↦ ∑ q : Fin (M + 1), g p q) (M + 1)]
          refine (Finset.sum_congr rfl fun p _ ↦
            Fin.sum_univ_eq_sum_range (fun q ↦ g p q) (M + 1)).trans ?_
          simp only [g, Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
        rwa [← hsum_eq]
      have htend_finset : ∀ s : Finset I,
          Tendsto (fun M : ℕ ↦ ∑ i ∈ s, ∑ j ∈ Finset.univ, c i *
            (gpPriorKernel 1 H i.1 j.1 * c j) * 0 +
            ∑ i ∈ s, ∑ j : I, c i * c j *
              ((a i / (M + 1 : ℝ)) * (a j / (M + 1 : ℝ)) *
                ∑ p ∈ Finset.range (M + 1), ∑ q ∈ Finset.range (M + 1),
                  fbmCov H ((p : ℝ) * a i / (M + 1 : ℝ)).toNNReal
                    ((q : ℝ) * a j / (M + 1 : ℝ)).toNNReal))
            atTop
            (𝓝 (∑ i ∈ s, ∑ j : I, c i * (gpPriorKernel 1 H i.1 j.1 * c j))) := by
        intro s
        simp only [mul_zero, Finset.sum_const_zero, zero_add]
        refine Finset.induction_on s (by simp) fun i s hi ih ↦ ?_
        simp_rw [Finset.sum_insert hi]
        refine Tendsto.add ?_ ih
        refine Finset.induction_on (Finset.univ : Finset I) (by simp) fun j t hj ihj ↦ ?_
        simp_rw [Finset.sum_insert hj]
        refine Tendsto.add ?_ ihj
        have hcell := (tendsto_double_riemann_fbmKernel (a := a i) (b := a j) hH0
          (le_max_right i.1 0) (le_max_right j.1 0)).const_mul (c i * c j)
        have heq_lim : c i * c j * ifbmKernel H (a i) (a j) =
            c i * (gpPriorKernel 1 H i.1 j.1 * c j) := by
          rw [show gpPriorKernel 1 H i.1 j.1 = ifbmKernel H (a i) (a j) from rfl]; ring
        rwa [heq_lim] at hcell
      have htend := htend_finset Finset.univ
      simp only [mul_zero, Finset.sum_const_zero, zero_add] at htend
      exact ge_of_tendsto htend (Eventually.of_forall hR_nonneg)

end FBMKernels

/-! ### 3. Functions of finite quadratic variation -/

section QuadraticVariation

/-- Discrete quadratic variation sum $\sum_{n=0}^{N-1} [f(x_{N, n+1}) - f(x_{N, n})]^2$ along
a partition `P : Fin (N + 1) → ℝ`. -/
def quadVarSum {N : ℕ} (P : Fin (N + 1) → ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ n : Fin N, (f (P n.succ) - f (P n.castSucc)) ^ 2

@[simp]
lemma quadVarSum_def {N : ℕ} (P : Fin (N + 1) → ℝ) (f : ℝ → ℝ) :
    quadVarSum P f = ∑ n : Fin N, (f (P n.succ) - f (P n.castSucc)) ^ 2 := by rfl

lemma quadVarSum_nonneg {N : ℕ} (P : Fin (N + 1) → ℝ) (f : ℝ → ℝ) :
    0 ≤ quadVarSum P f :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- **Finite Quadratic Variation**: a function $f$ has
finite quadratic variation `v` along a sequence of partitions `P` whose mesh sizes tend to zero
if `quadVarSum (P N) f → v` as `N → ∞`. -/
def HasQuadraticVariation (P : (N : ℕ) → Fin (N + 1) → ℝ) (f : ℝ → ℝ) (v : ℝ) : Prop :=
  Tendsto (fun N ↦ meshSize (P N)) atTop (𝓝 0) ∧
    Tendsto (fun N ↦ quadVarSum (P N) f) atTop (𝓝 v)

/-- Limit quadratic variation value $V^2(f, \mathcal{P}) = \lim_{N \to \infty}
\sum_{n=0}^{N-1} [f(x_{N, n+1}) - f(x_{N, n})]^2$. -/
noncomputable def quadVariation (P : (N : ℕ) → Fin (N + 1) → ℝ) (f : ℝ → ℝ) : ℝ :=
  limUnder atTop (fun N ↦ quadVarSum (P N) f)

lemma HasQuadraticVariation.quadVariation_eq {P : (N : ℕ) → Fin (N + 1) → ℝ} {f : ℝ → ℝ} {v : ℝ}
    (h : HasQuadraticVariation P f v) : quadVariation P f = v :=
  h.2.limUnder_eq

/-- **Vanishing Quadratic Variation of Smooth Functions**:
if $\|\mathcal{P}_N\| = \mathcal{O}(N^{-1})$ and
$f \in C^{l, \alpha}([0, T])$ with $l + \alpha > 1 / 2$ ($0 < \alpha$, $T > 0$), then $f$ has
finite quadratic variation $V^2(f, \mathcal{P}) = 0$. -/
theorem hasQuadraticVariation_zero_of_memHolderSpace {T : ℝ} (hT : 0 < T)
    {P : (N : ℕ) → Fin (N + 1) → ℝ}
    (hP : ∀ N ≥ 1, IsIntervalPartition T N (P N))
    (hmesh : (fun N ↦ meshSize (P N)) =O[atTop] (fun N : ℕ ↦ (N : ℝ)⁻¹))
    {l : ℕ} {α : ℝ≥0} (hα_pos : 0 < α)
    (hsmooth : (1 / 2 : ℝ) < (l : ℝ) + (α : ℝ)) {f : ℝ → ℝ}
    (hf : MemHolderSpace l α T f) :
    HasQuadraticVariation P f 0 ∧ quadVariation P f = 0 := by
  -- Reduce to `C^{0, β}([0, T])` for `β := if l = 0 then α else 1 > 1 / 2`:
  let β : ℝ≥0 := if l = 0 then α else 1
  have hβ_gt : (1 / 2 : ℝ) < (β : ℝ) := by
    by_cases hl : l = 0
    · subst hl; simpa [β] using hsmooth
    · simp [β, hl]; norm_num
  have hβ_pos : 0 < β := by
    by_cases hl : l = 0
    · simp [β, hl, hα_pos]
    · simp [β, hl]
  have hf_β : MemHolderSpace 0 β T f := by
    by_cases hl : l = 0
    · subst hl; simpa [β] using hf
    · have hl_pos : 0 < l := Nat.pos_of_ne_zero hl
      simpa [β, hl] using memHolderSpace_mono hT le_rfl (Or.inl hl_pos) hf
  obtain ⟨L, hL⟩ := (memHolderSpace_zero_iff hβ_pos).mp hf_β
  obtain ⟨C, hC_pos, hC⟩ := hmesh.exists_pos
  rw [Asymptotics.isBigOWith_iff] at hC
  have hmesh_zero : Tendsto (fun N ↦ meshSize (P N)) atTop (𝓝 0) := by
    have hC0 : Tendsto (fun N : ℕ ↦ C * (N : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul C
    refine squeeze_zero_norm' ?_ hC0
    filter_upwards [hC, eventually_ge_atTop 1] with N hCN _
    simpa [Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) N))] using hCN
  have hqv_zero : Tendsto (fun N ↦ quadVarSum (P N) f) atTop (𝓝 0) := by
    have hexp_neg : 2 * (β : ℝ) - 1 > 0 := by linarith
    have hpow_zero : Tendsto
        (fun N : ℕ ↦ ((L : ℝ) ^ 2 * C ^ (2 * (β : ℝ))) * ((N : ℝ)⁻¹) ^ (2 * (β : ℝ) - 1))
        atTop (𝓝 0) := by
      have ht0 : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa [Real.zero_rpow hexp_neg.ne'] using
        (ht0.rpow_const (Or.inr hexp_neg.le)).const_mul ((L : ℝ) ^ 2 * C ^ (2 * (β : ℝ)))
    refine squeeze_zero' (Eventually.of_forall fun N ↦ quadVarSum_nonneg (P N) f) ?_ hpow_zero
    filter_upwards [hC, eventually_ge_atTop 1] with N hCN hN
    have hPN := hP N hN
    have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hm_pos : 0 < meshSize (P N) := meshSize_pos hN hPN
    rw [Real.norm_of_nonneg hm_pos.le,
      Real.norm_of_nonneg (inv_nonneg.mpr hNR_pos.le)] at hCN
    have hterm (n : Fin N) :
        (f (P N n.succ) - f (P N n.castSucc)) ^ 2 ≤
          (L : ℝ) ^ 2 * (C * (N : ℝ)⁻¹) ^ (2 * (β : ℝ)) := by
      have hd := hL.dist_le (mem_Icc_of_isIntervalPartition hPN n.succ)
        (mem_Icc_of_isIntervalPartition hPN n.castSucc)
      have hstep_pos : 0 < stepSize (P N) n := stepSize_pos hPN n
      rw [Real.dist_eq, Real.dist_eq, ← stepSize_apply (P N) n, abs_of_nonneg hstep_pos.le] at hd
      have hsq : |f (P N n.succ) - f (P N n.castSucc)| ^ 2 ≤
          ((L : ℝ) * stepSize (P N) n ^ (β : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hd 2
      rw [sq_abs, mul_pow, ← Real.rpow_natCast (stepSize (P N) n ^ (β : ℝ)),
        ← Real.rpow_mul hstep_pos.le] at hsq
      calc (f (P N n.succ) - f (P N n.castSucc)) ^ 2
          ≤ (L : ℝ) ^ 2 * stepSize (P N) n ^ ((β : ℝ) * 2) := by exact_mod_cast hsq
        _ = (L : ℝ) ^ 2 * stepSize (P N) n ^ (2 * (β : ℝ)) := by ring_nf
        _ ≤ (L : ℝ) ^ 2 * (C * (N : ℝ)⁻¹) ^ (2 * (β : ℝ)) := by
            gcongr
            exact (stepSize_le_meshSize (P N) n).trans hCN
    calc quadVarSum (P N) f
        ≤ ∑ _ : Fin N, (L : ℝ) ^ 2 * (C * (N : ℝ)⁻¹) ^ (2 * (β : ℝ)) :=
          Finset.sum_le_sum fun n _ ↦ hterm n
      _ = (N : ℝ) * ((L : ℝ) ^ 2 * (C * (N : ℝ)⁻¹) ^ (2 * (β : ℝ))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = ((L : ℝ) ^ 2 * C ^ (2 * (β : ℝ))) * ((N : ℝ) * ((N : ℝ)⁻¹) ^ (2 * (β : ℝ))) := by
          rw [Real.mul_rpow hC_pos.le (inv_nonneg.mpr hNR_pos.le)]
          ring
      _ = ((L : ℝ) ^ 2 * C ^ (2 * (β : ℝ))) * ((N : ℝ)⁻¹) ^ (2 * (β : ℝ) - 1) := by
          congr 1
          have hinv_pos : 0 < (N : ℝ)⁻¹ := inv_pos.mpr hNR_pos
          rw [Real.rpow_sub hinv_pos, Real.rpow_one, div_inv_eq_mul, mul_comm]
  have hres : HasQuadraticVariation P f 0 := ⟨hmesh_zero, hqv_zero⟩
  exact ⟨hres, hres.quadVariation_eq⟩

end QuadraticVariation

end Papers.arxiv_2307_07466
