module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Börgers, Bruce Boghosian, Natasa
   Dragovic, Anna Haensch, "A blue sky bifurcation in the dynamics of political candidates",
   arXiv:2302.07993 (v2), https://arxiv.org/abs/2302.07993. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07993.Model

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Topology.Order.OrderClosed

/-!
# Abstention Vote-Share Calculus and Regularity

This module establishes the calculus, substitution, regularity, and integration-by-parts results
for the abstention vote shares `voteShareLeft`, `voteShareRight` and their partial derivatives
`partialVoteShareLeft`, `partialVoteShareRight` defined in `Papers.«arxiv-2302.07993».Model`,
using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Integrability & Coordinate Substitution**: Lebesgue integrability of products of bounded
   continuous functions (in particular `f.pdf` and `deriv f.pdf`) with scaled loyalty kernels,
   shift substitutions `y = ℓ - x` / `y = x - r`, and scaled substitutions `u = y / γ`.
2. **Differentiation**: `HasDerivAt` for `ℓ ↦ voteShareLeft f.pdf g.kernel γ ℓ r` and
   `r ↦ voteShareRight f.pdf g.kernel γ ℓ r` across all `ℓ, r : ℝ` and `γ > 0`, together with the
   substituted derivative formulas when `ℓ ≤ r`.
3. **Uniform Bounds & Joint Continuity**: explicit uniform bounds and joint continuity of
   `partialVoteShareLeft` and `partialVoteShareRight` in `(γ, ℓ, r)` on `{q | 0 < q.1}` and in
   `(ℓ, r)` on `ℝ × ℝ`.
4. **Exponential Kernel Integration by Parts & Regularity**: integration-by-parts identities and
   `ContDiffOn ℝ 1` regularity on `{p : ℝ × ℝ | p.1 < p.2}` for `g₀(z) = exp(-z)`.

## Main declarations

- `Papers.«arxiv-2302.07993».voteShareLeft_eq_Ici_sub`,
  `Papers.«arxiv-2302.07993».voteShareRight_eq_Ici_sub`
- `Papers.«arxiv-2302.07993».voteShareLeft_eq_subst`,
  `Papers.«arxiv-2302.07993».voteShareRight_eq_subst`
- `Papers.«arxiv-2302.07993».partialVoteShareLeft_eq_subst`,
  `Papers.«arxiv-2302.07993».partialVoteShareRight_eq_subst`
- `Papers.«arxiv-2302.07993».hasDerivAt_voteShareLeft`,
  `Papers.«arxiv-2302.07993».hasDerivAt_voteShareRight`
- `Papers.«arxiv-2302.07993».abs_partialVoteShareLeft_le`,
  `Papers.«arxiv-2302.07993».abs_partialVoteShareRight_le`
- `Papers.«arxiv-2302.07993».continuous_partialVoteShareLeft`,
  `Papers.«arxiv-2302.07993».continuous_partialVoteShareRight`
- `Papers.«arxiv-2302.07993».partialVoteShareLeft_exp_eq_ibp`,
  `Papers.«arxiv-2302.07993».partialVoteShareRight_exp_eq_ibp`
- `Papers.«arxiv-2302.07993».contDiffOn_partialVoteShareLeft_exp`,
  `Papers.«arxiv-2302.07993».contDiffOn_partialVoteShareRight_exp`

## Source correspondence

- `BBDH.tex` (`arXiv:2302.07993v2`, submitted 2023-02-15,
  updated 2023-10-23):
  - Section 4.2 Lemma (`\label{eq:partial_S_L_partial_ell}`,
    `\label{eq:partial_S_L_partial_ell0}`, `\label{eq:partial_S_R_partial_r}`,
    `\label{eq:partial_S_R_partial_r0}`): `hasDerivAt_voteShareLeft`,
    `hasDerivAt_voteShareLeft_subst`, `hasDerivAt_voteShareRight`,
    `hasDerivAt_voteShareRight_subst`, `partialVoteShareLeft_eq_subst`,
    `partialVoteShareRight_eq_subst`
  - Section 4.4 (`\label{stop}`): `voteShareLeft_eq_subst`
  - Section 5 ODE regularity: `abs_partialVoteShareLeft_le`, `abs_partialVoteShareRight_le`,
    `continuous_partialVoteShareLeft`, `continuous_partialVoteShareRight`,
    `partialVoteShareLeft_exp_eq_ibp`, `partialVoteShareRight_exp_eq_ibp`,
    `contDiffOn_partialVoteShareLeft_exp`, `contDiffOn_partialVoteShareRight_exp`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2302_07993

open Filter MeasureTheory Set Topology
open scoped Topology

/-! ### 1. Integrability and Coordinate Substitution -/

private lemma continuous_kernel_abs_div (g : LoyaltyKernel) {γ : ℝ} (hγ : 0 < γ) :
    Continuous (fun y : ℝ ↦ g.kernel (|y| / γ)) := by
  have hfun : (fun y : ℝ ↦ g.kernel (|y| / γ)) = fun y ↦ g.kernel |(y / γ)| := by
    ext y
    rw [abs_div, abs_of_pos hγ]
  rw [hfun]
  exact g.continuous_abs.comp (continuous_id.div_const γ)

private lemma integrable_mul_scaled_abs_of_bound {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hbound : ∃ M : ℝ, ∀ x, |φ x| ≤ M) (g : LoyaltyKernel) {γ : ℝ} (hγ : 0 < γ) (c : ℝ) :
    Integrable (fun x ↦ φ x * g.kernel (|c - x| / γ)) volume := by
  obtain ⟨M, hM⟩ := hbound
  have hcont_k : Continuous (fun x : ℝ ↦ g.kernel (|c - x| / γ)) :=
    (continuous_kernel_abs_div g hγ).comp (continuous_const.sub continuous_id)
  have hdom : Integrable (fun x : ℝ ↦ M * g.scaled γ |x - c|) volume :=
    ((g.integrable_scaled_abs hγ).comp_sub_right c).const_mul M
  refine hdom.mono' (hφ.mul hcont_k).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  have hkn : 0 ≤ g.kernel (|c - x| / γ) := g.nonneg (div_nonneg (abs_nonneg _) hγ.le)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hkn, LoyaltyKernel.scaled_apply, abs_sub_comm x c]
  exact mul_le_mul_of_nonneg_right (hM x) hkn

private lemma integrable_affine_mul_kernel_abs_of_bound {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hbound : ∃ M : ℝ, ∀ x, |φ x| ≤ M) (g : LoyaltyKernel) (c σ : ℝ) :
    Integrable (fun u ↦ φ (c + σ * u) * g.kernel |u|) volume := by
  obtain ⟨M, hM⟩ := hbound
  have hcont : Continuous (fun u : ℝ ↦ φ (c + σ * u) * g.kernel |u|) :=
    (hφ.comp (continuous_const.add (continuous_const.mul continuous_id))).mul g.continuous_abs
  refine (g.integrable_abs.const_mul M).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun u ↦ ?_)
  have hkn : 0 ≤ g.kernel |u| := g.nonneg (abs_nonneg u)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hkn]
  exact mul_le_mul_of_nonneg_right (hM _) hkn

private lemma integrable_affine_mul_scaled_abs_of_bound {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hbound : ∃ M : ℝ, ∀ x, |φ x| ≤ M) (g : LoyaltyKernel) {γ : ℝ} (hγ : 0 < γ)
    (c σ : ℝ) : Integrable (fun y ↦ φ (c + σ * y) * g.kernel (|y| / γ)) volume := by
  obtain ⟨M, hM⟩ := hbound
  have hcont : Continuous (fun y : ℝ ↦ φ (c + σ * y) * g.kernel (|y| / γ)) :=
    (hφ.comp (continuous_const.add (continuous_const.mul continuous_id))).mul
      (continuous_kernel_abs_div g hγ)
  have hdom : Integrable (fun y : ℝ ↦ M * g.scaled γ |y|) volume :=
    (g.integrable_scaled_abs hγ).const_mul M
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
  have hkn : 0 ≤ g.kernel (|y| / γ) := g.nonneg (div_nonneg (abs_nonneg _) hγ.le)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hkn, LoyaltyKernel.scaled_apply]
  exact mul_le_mul_of_nonneg_right (hM _) hkn

/-- Lebesgue integrability of $x \mapsto f(x) g_0(|\ell - x| / \gamma)$ on $\mathbb{R}$. -/
lemma integrable_mul_scaled_abs_left (f : PositiveC1Density) (g : LoyaltyKernel)
    {γ : ℝ} (hγ : 0 < γ) (ℓ : ℝ) :
    Integrable (fun x ↦ f.pdf x * g.kernel (|ℓ - x| / γ)) volume :=
  integrable_mul_scaled_abs_of_bound f.continuous f.bounded g hγ ℓ

/-- Lebesgue integrability of $x \mapsto f(x) g_0(|r - x| / \gamma)$ on $\mathbb{R}$. -/
lemma integrable_mul_scaled_abs_right (f : PositiveC1Density) (g : LoyaltyKernel)
    {γ : ℝ} (hγ : 0 < γ) (r : ℝ) :
    Integrable (fun x ↦ f.pdf x * g.kernel (|r - x| / γ)) volume :=
  integrable_mul_scaled_abs_left f g hγ r

/-- Lebesgue integrability of $x \mapsto f'(x) g_0(|\ell - x| / \gamma)$ on $\mathbb{R}$. -/
lemma integrable_deriv_mul_scaled_abs_left (f : PositiveC1Density) (g : LoyaltyKernel)
    {γ : ℝ} (hγ : 0 < γ) (ℓ : ℝ) :
    Integrable (fun x ↦ deriv f.pdf x * g.kernel (|ℓ - x| / γ)) volume :=
  integrable_mul_scaled_abs_of_bound f.continuous_deriv f.deriv_bounded g hγ ℓ

/-- Lebesgue integrability of $x \mapsto f'(x) g_0(|r - x| / \gamma)$ on $\mathbb{R}$. -/
lemma integrable_deriv_mul_scaled_abs_right (f : PositiveC1Density) (g : LoyaltyKernel)
    {γ : ℝ} (hγ : 0 < γ) (r : ℝ) :
    Integrable (fun x ↦ deriv f.pdf x * g.kernel (|r - x| / γ)) volume :=
  integrable_deriv_mul_scaled_abs_left f g hγ r

/-- Lebesgue integrability of $u \mapsto f(\ell - \gamma u) g_0(|u|)$ on $\mathbb{R}$. -/
lemma integrable_comp_sub_mul_kernel_abs (f : PositiveC1Density) (g : LoyaltyKernel)
    (γ ℓ : ℝ) : Integrable (fun u ↦ f.pdf (ℓ - γ * u) * g.kernel |u|) volume := by
  simpa [sub_eq_add_neg, neg_mul] using
    integrable_affine_mul_kernel_abs_of_bound f.continuous f.bounded g ℓ (-γ)

/-- Lebesgue integrability of $u \mapsto f(r + \gamma u) g_0(|u|)$ on $\mathbb{R}$. -/
lemma integrable_comp_add_mul_kernel_abs (f : PositiveC1Density) (g : LoyaltyKernel)
    (γ r : ℝ) : Integrable (fun u ↦ f.pdf (r + γ * u) * g.kernel |u|) volume :=
  integrable_affine_mul_kernel_abs_of_bound f.continuous f.bounded g r γ

/-- Lebesgue integrability of $u \mapsto f'(\ell - \gamma u) g_0(|u|)$ on $\mathbb{R}$. -/
lemma integrable_deriv_comp_sub_mul_kernel_abs (f : PositiveC1Density) (g : LoyaltyKernel)
    (γ ℓ : ℝ) : Integrable (fun u ↦ deriv f.pdf (ℓ - γ * u) * g.kernel |u|) volume := by
  simpa [sub_eq_add_neg, neg_mul] using
    integrable_affine_mul_kernel_abs_of_bound f.continuous_deriv f.deriv_bounded g ℓ (-γ)

/-- Lebesgue integrability of $u \mapsto f'(r + \gamma u) g_0(|u|)$ on $\mathbb{R}$. -/
lemma integrable_deriv_comp_add_mul_kernel_abs (f : PositiveC1Density) (g : LoyaltyKernel)
    (γ r : ℝ) : Integrable (fun u ↦ deriv f.pdf (r + γ * u) * g.kernel |u|) volume :=
  integrable_affine_mul_kernel_abs_of_bound f.continuous_deriv f.deriv_bounded g r γ

private lemma integral_Iic_shift_sub (φ g₀ : ℝ → ℝ) (γ ℓ r : ℝ) :
    ∫ x in Iic ((ℓ + r) / 2), φ x * g₀ (|ℓ - x| / γ) =
      ∫ y in Ici ((ℓ - r) / 2), φ (ℓ - y) * g₀ (|y| / γ) := by
  let h : Homeomorph ℝ ℝ := (Homeomorph.neg ℝ).trans (Homeomorph.addLeft ℓ)
  have hmp : MeasurePreserving h volume volume :=
    (MeasureTheory.measurePreserving_add_left volume ℓ).comp
      (Measure.measurePreserving_neg volume)
  have hval : ∀ y : ℝ, h y = ℓ - y := fun y ↦ by
    change ℓ + -y = ℓ - y
    ring
  have himg : h ⁻¹' Iic ((ℓ + r) / 2) = Ici ((ℓ - r) / 2) := by
    ext y
    simp only [mem_preimage, mem_Iic, mem_Ici, hval]
    constructor <;> intro hy <;> linarith
  have hsub := hmp.setIntegral_preimage_emb h.measurableEmbedding
    (fun x ↦ φ x * g₀ (|ℓ - x| / γ)) (Iic ((ℓ + r) / 2))
  rw [himg] at hsub
  rw [← hsub]
  refine setIntegral_congr_fun measurableSet_Ici fun y _ ↦ ?_
  rw [hval, sub_sub_cancel]

private lemma integral_Ici_shift_add (φ g₀ : ℝ → ℝ) (γ ℓ r : ℝ) :
    ∫ x in Ici ((ℓ + r) / 2), φ x * g₀ (|r - x| / γ) =
      ∫ y in Ici ((ℓ - r) / 2), φ (r + y) * g₀ (|y| / γ) := by
  let h : Homeomorph ℝ ℝ := Homeomorph.addLeft r
  have hmp : MeasurePreserving h volume volume :=
    MeasureTheory.measurePreserving_add_left volume r
  have hval : ∀ y : ℝ, h y = r + y := fun _ ↦ rfl
  have himg : h ⁻¹' Ici ((ℓ + r) / 2) = Ici ((ℓ - r) / 2) := by
    ext y
    simp only [mem_preimage, mem_Ici, hval]
    constructor <;> intro hy <;> linarith
  have hsub := hmp.setIntegral_preimage_emb h.measurableEmbedding
    (fun x ↦ φ x * g₀ (|r - x| / γ)) (Ici ((ℓ + r) / 2))
  rw [himg] at hsub
  rw [← hsub]
  refine setIntegral_congr_fun measurableSet_Ici fun y _ ↦ ?_
  rw [hval, sub_add_cancel_left, abs_neg]

private lemma integral_Ici_scale_mul (F : ℝ → ℝ) {γ : ℝ} (hγ : 0 < γ) (a : ℝ) :
    ∫ y in Ici a, F y = γ * ∫ u in Ici (a / γ), F (γ * u) := by
  rw [MeasureTheory.integral_Ici_eq_integral_Ioi,
    MeasureTheory.integral_Ici_eq_integral_Ioi]
  have hcomp := MeasureTheory.integral_comp_mul_left_Ioi F (a / γ) hγ
  rw [mul_div_cancel₀ a hγ.ne', smul_eq_mul] at hcomp
  rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hγ.ne', one_mul]

/-- Shift substitution $y = \ell - x$ for `voteShareLeft`. -/
lemma voteShareLeft_eq_Ici_sub (f : PositiveC1Density) (g : LoyaltyKernel) (γ ℓ r : ℝ) :
    voteShareLeft f.pdf g.kernel γ ℓ r =
      ∫ y in Ici ((ℓ - r) / 2), f.pdf (ℓ - y) * g.kernel (|y| / γ) := by
  rw [voteShareLeft_apply, integral_Iic_shift_sub]

/-- Shift substitution $y = x - r$ for `voteShareRight`. -/
lemma voteShareRight_eq_Ici_sub (f : PositiveC1Density) (g : LoyaltyKernel) (γ ℓ r : ℝ) :
    voteShareRight f.pdf g.kernel γ ℓ r =
      ∫ y in Ici ((ℓ - r) / 2), f.pdf (r + y) * g.kernel (|y| / γ) := by
  rw [voteShareRight_apply, integral_Ici_shift_add]

/-- Integral coordinate substitution $u = (\ell - x) / \gamma$ on $(-\infty, (\ell+r)/2]$. -/
lemma integral_Iic_mul_scaled_abs_eq_subst (φ g₀ : ℝ → ℝ) {γ : ℝ} (hγ : 0 < γ) (ℓ r : ℝ) :
    ∫ x in Iic ((ℓ + r) / 2), φ x * g₀ (|ℓ - x| / γ) =
      γ * ∫ u in Ici (-((r - ℓ) / (2 * γ))), φ (ℓ - γ * u) * g₀ |u| := by
  rw [integral_Iic_shift_sub, integral_Ici_scale_mul _ hγ ((ℓ - r) / 2),
    show (ℓ - r) / 2 / γ = -((r - ℓ) / (2 * γ)) by ring]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ici fun u _ ↦ ?_
  rw [abs_mul, abs_of_pos hγ, mul_div_cancel_left₀ _ hγ.ne']

/-- Integral coordinate substitution $u = (x - r) / \gamma$ on $[(\ell+r)/2, \infty)$. -/
lemma integral_Ici_mul_scaled_abs_eq_subst (φ g₀ : ℝ → ℝ) {γ : ℝ} (hγ : 0 < γ) (ℓ r : ℝ) :
    ∫ x in Ici ((ℓ + r) / 2), φ x * g₀ (|r - x| / γ) =
      γ * ∫ u in Ici (-((r - ℓ) / (2 * γ))), φ (r + γ * u) * g₀ |u| := by
  rw [integral_Ici_shift_add, integral_Ici_scale_mul _ hγ ((ℓ - r) / 2),
    show (ℓ - r) / 2 / γ = -((r - ℓ) / (2 * γ)) by ring]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ici fun u _ ↦ ?_
  rw [abs_mul, abs_of_pos hγ, mul_div_cancel_left₀ _ hγ.ne']

/-- Scaled substitution $u = (\ell - x) / \gamma$ for `voteShareLeft`. -/
lemma voteShareLeft_eq_subst (f : PositiveC1Density) (g : LoyaltyKernel)
    {γ : ℝ} (hγ : 0 < γ) (ℓ r : ℝ) :
    voteShareLeft f.pdf g.kernel γ ℓ r =
      γ * ∫ u in Ici (-((r - ℓ) / (2 * γ))), f.pdf (ℓ - γ * u) * g.kernel |u| := by
  rw [voteShareLeft_apply, integral_Iic_mul_scaled_abs_eq_subst _ _ hγ]

/-- Scaled substitution $u = (x - r) / \gamma$ for `voteShareRight`. -/
lemma voteShareRight_eq_subst (f : PositiveC1Density) (g : LoyaltyKernel)
    {γ : ℝ} (hγ : 0 < γ) (ℓ r : ℝ) :
    voteShareRight f.pdf g.kernel γ ℓ r =
      γ * ∫ u in Ici (-((r - ℓ) / (2 * γ))), f.pdf (r + γ * u) * g.kernel |u| := by
  rw [voteShareRight_apply, integral_Ici_mul_scaled_abs_eq_subst _ _ hγ]

/-- Equivalence of the $x$-coordinate and $u$-coordinate formulas for `partialVoteShareLeft`
when $\ell \le r$. -/
lemma partialVoteShareLeft_eq_subst (f : PositiveC1Density) (g : LoyaltyKernel)
    {γ : ℝ} (hγ : 0 < γ) {ℓ r : ℝ} (hℓr : ℓ ≤ r) :
    partialVoteShareLeft f.pdf g.kernel γ ℓ r =
      partialVoteShareLeftSubst f.pdf g.kernel γ ℓ r := by
  rw [partialVoteShareLeft_apply, partialVoteShareLeftSubst_apply,
    abs_of_nonneg (sub_nonneg.mpr hℓr), integral_Iic_mul_scaled_abs_eq_subst _ _ hγ]

/-- Equivalence of the $x$-coordinate and $u$-coordinate formulas for `partialVoteShareRight`
when $\ell \le r$. -/
lemma partialVoteShareRight_eq_subst (f : PositiveC1Density) (g : LoyaltyKernel)
    {γ : ℝ} (hγ : 0 < γ) {ℓ r : ℝ} (hℓr : ℓ ≤ r) :
    partialVoteShareRight f.pdf g.kernel γ ℓ r =
      partialVoteShareRightSubst f.pdf g.kernel γ ℓ r := by
  rw [partialVoteShareRight_apply, partialVoteShareRightSubst_apply,
    abs_of_nonneg (sub_nonneg.mpr hℓr), integral_Ici_mul_scaled_abs_eq_subst _ _ hγ]

/-! ### 2. Differentiation of Vote Shares -/

private lemma hasDerivAt_integral_Ici_affine (f : PositiveC1Density) (g : LoyaltyKernel)
    {γ : ℝ} (hγ : 0 < γ) (σ a₀ x₀ : ℝ) :
    HasDerivAt
      (fun x ↦ ∫ y in Ici a₀, f.pdf (x + σ * y) * g.kernel (|y| / γ))
      (∫ y in Ici a₀, deriv f.pdf (x₀ + σ * y) * g.kernel (|y| / γ)) x₀ := by
  obtain ⟨M', _, hM'⟩ := f.exists_deriv_bound_pos
  let μ : Measure ℝ := volume.restrict (Ici a₀)
  let F : ℝ → ℝ → ℝ := fun x y ↦ f.pdf (x + σ * y) * g.kernel (|y| / γ)
  let F' : ℝ → ℝ → ℝ := fun x y ↦ deriv f.pdf (x + σ * y) * g.kernel (|y| / γ)
  let bound : ℝ → ℝ := fun y ↦ M' * g.kernel (|y| / γ)
  have hcont_k := continuous_kernel_abs_div g hγ
  have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) μ :=
    Eventually.of_forall fun x ↦ ((f.continuous.comp (continuous_const.add
      (continuous_const.mul continuous_id))).mul hcont_k).aestronglyMeasurable
  have hF_int : Integrable (F x₀) μ :=
    (integrable_affine_mul_scaled_abs_of_bound f.continuous f.bounded g hγ x₀ σ).integrableOn
  have hF'_meas : AEStronglyMeasurable (F' x₀) μ :=
    ((f.continuous_deriv.comp (continuous_const.add
      (continuous_const.mul continuous_id))).mul hcont_k).aestronglyMeasurable
  have h_bound : ∀ᵐ y ∂μ, ∀ x ∈ (univ : Set ℝ), ‖F' x y‖ ≤ bound y := by
    refine Eventually.of_forall fun y x _ ↦ ?_
    have hkn : 0 ≤ g.kernel (|y| / γ) := g.nonneg (div_nonneg (abs_nonneg _) hγ.le)
    simp only [F', bound, Real.norm_eq_abs, abs_mul, abs_of_nonneg hkn]
    exact mul_le_mul_of_nonneg_right (hM' _) hkn
  have bound_int : Integrable bound μ := by
    have hdom : Integrable bound volume := by
      simpa [bound, LoyaltyKernel.scaled_apply] using (g.integrable_scaled_abs hγ).const_mul M'
    exact hdom.integrableOn
  have h_diff : ∀ᵐ y ∂μ, ∀ x ∈ (univ : Set ℝ), HasDerivAt (fun x ↦ F x y) (F' x y) x := by
    refine Eventually.of_forall fun y x _ ↦ ?_
    have harg : HasDerivAt (fun x ↦ x + σ * y) 1 x := (hasDerivAt_id x).add_const (σ * y)
    have hd := ((f.hasDerivAt (x + σ * y)).comp x harg).mul_const (g.kernel (|y| / γ))
    simpa only [F, F', Function.comp_def, mul_one] using hd
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    Filter.univ_mem hF_meas hF_int hF'_meas h_bound bound_int h_diff).2

private lemma hasDerivAt_intervalIntegral_remainder_zero (f : PositiveC1Density)
    (g : LoyaltyKernel) {γ : ℝ} (hγ : 0 < γ) (σ x₀ : ℝ) {a : ℝ → ℝ}
    {a' : ℝ} (ha : HasDerivAt a a' x₀) :
    HasDerivAt
      (fun x ↦ ∫ y in a x₀..a x,
        (f.pdf (x + σ * y) * g.kernel (|y| / γ) -
          f.pdf (x₀ + σ * y) * g.kernel (|y| / γ)))
      0 x₀ := by
  obtain ⟨M', _, hM'⟩ := f.exists_deriv_bound_pos
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  simp only [intervalIntegral.integral_same, sub_zero, smul_zero]
  have hdiff_f : ∀ z ∈ (univ : Set ℝ), DifferentiableAt ℝ f.pdf z :=
    fun z _ ↦ f.differentiable z
  have hbound_f : ∀ z ∈ (univ : Set ℝ), ‖deriv f.pdf z‖ ≤ M' := fun z _ ↦ by
    simpa [Real.norm_eq_abs] using hM' z
  have hlip : ∀ h : ℝ,
      ‖∫ y in a x₀..a (x₀ + h),
        (f.pdf (x₀ + h + σ * y) * g.kernel (|y| / γ) -
          f.pdf (x₀ + σ * y) * g.kernel (|y| / γ))‖ ≤
        (M' * |h|) * |a (x₀ + h) - a x₀| := by
    intro h
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y _ ↦ ?_
    have hz : 0 ≤ |y| / γ := div_nonneg (abs_nonneg _) hγ.le
    have hkn : 0 ≤ g.kernel (|y| / γ) := g.nonneg hz
    have hmv := convex_univ.norm_image_sub_le_of_norm_deriv_le hdiff_f hbound_f
      (mem_univ (x₀ + σ * y)) (mem_univ (x₀ + h + σ * y))
    rw [Real.norm_eq_abs, show (x₀ + h + σ * y) - (x₀ + σ * y) = h by ring] at hmv
    calc ‖f.pdf (x₀ + h + σ * y) * g.kernel (|y| / γ) -
          f.pdf (x₀ + σ * y) * g.kernel (|y| / γ)‖
        = |f.pdf (x₀ + h + σ * y) - f.pdf (x₀ + σ * y)| * g.kernel (|y| / γ) := by
          rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hkn]
      _ ≤ (M' * |h|) * 1 := mul_le_mul hmv (g.le_one hz) hkn (by positivity)
      _ = M' * |h| := mul_one _
  have ha_bigO : (fun h : ℝ ↦ a (x₀ + h) - a x₀) =O[𝓝 0] (fun h : ℝ ↦ h) := by
    have ho : (fun h : ℝ ↦ a (x₀ + h) - a x₀ - h • a') =o[𝓝 0] (fun h : ℝ ↦ h) :=
      hasDerivAt_iff_isLittleO_nhds_zero.mp ha
    have hlin : (fun h : ℝ ↦ h • a') =O[𝓝 0] (fun h : ℝ ↦ h) := by
      refine Asymptotics.IsBigO.of_bound |a'| (Eventually.of_forall fun h ↦ ?_)
      rw [smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm]
    simpa [sub_add_cancel] using ho.isBigO.add hlin
  have h1 : (fun h : ℝ ↦ M' * |h|) =o[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
    rw [Asymptotics.isLittleO_one_iff]
    have hc : Continuous (fun h : ℝ ↦ M' * |h|) := continuous_const.mul continuous_abs
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto
  have hprod : (fun h : ℝ ↦ (M' * |h|) * |a (x₀ + h) - a x₀|) =o[𝓝 0] (fun h : ℝ ↦ h) := by
    have h2 : (fun h : ℝ ↦ |a (x₀ + h) - a x₀|) =O[𝓝 0] (fun h : ℝ ↦ h) := by
      simpa [Real.norm_eq_abs] using ha_bigO.norm_left
    simpa [one_mul] using h1.mul_isBigO h2
  refine Asymptotics.IsBigO.trans_isLittleO ?_ hprod
  refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun h ↦ ?_)
  rw [one_mul, Real.norm_of_nonneg (mul_nonneg (by positivity) (abs_nonneg _))]
  exact hlip h

private lemma hasDerivAt_integral_Ici_shift (f : PositiveC1Density) (g : LoyaltyKernel)
    {γ : ℝ} (hγ : 0 < γ) (σ x₀ : ℝ) {a : ℝ → ℝ} {a' : ℝ} (ha : HasDerivAt a a' x₀) :
    HasDerivAt
      (fun x ↦ ∫ y in Ici (a x), f.pdf (x + σ * y) * g.kernel (|y| / γ))
      ((∫ y in Ici (a x₀), deriv f.pdf (x₀ + σ * y) * g.kernel (|y| / γ)) -
        f.pdf (x₀ + σ * a x₀) * g.kernel (|a x₀| / γ) * a') x₀ := by
  let F : ℝ → ℝ → ℝ := fun x y ↦ f.pdf (x + σ * y) * g.kernel (|y| / γ)
  have hcont : ∀ x : ℝ, Continuous (F x) := fun x ↦
    (f.continuous.comp (continuous_const.add (continuous_const.mul continuous_id))).mul
      (continuous_kernel_abs_div g hγ)
  have hfun : (fun x ↦ ∫ y in Ici (a x), F x y) =
      fun x ↦ (∫ y in Ici (a x₀), F x y) -
        ((∫ y in a x₀..a x, F x₀ y) + ∫ y in a x₀..a x, (F x y - F x₀ y)) := by
    ext x
    have hi1 : IntegrableOn (F x) (Ici (a x₀)) volume :=
      (integrable_affine_mul_scaled_abs_of_bound f.continuous f.bounded g hγ x σ).integrableOn
    have hi2 : IntegrableOn (F x) (Ici (a x)) volume :=
      (integrable_affine_mul_scaled_abs_of_bound f.continuous f.bounded g hγ x σ).integrableOn
    have hsplit := intervalIntegral.integral_Ici_sub_Ici' hi1 hi2
    have hdiff_cont : Continuous (fun y ↦ F x y - F x₀ y) := (hcont x).sub (hcont x₀)
    have hadd := intervalIntegral.integral_add
      ((hcont x₀).intervalIntegrable (μ := volume) (a x₀) (a x))
      (hdiff_cont.intervalIntegrable (μ := volume) (a x₀) (a x))
    have hsum : (fun y ↦ F x₀ y + (F x y - F x₀ y)) = F x := by ext y; ring
    rw [hsum] at hadd
    linarith
  rw [hfun]
  have hd1 := hasDerivAt_integral_Ici_affine f g hγ σ (a x₀) x₀
  have hftc : HasDerivAt (fun u ↦ ∫ y in a x₀..u, F x₀ y) (F x₀ (a x₀)) (a x₀) :=
    intervalIntegral.integral_hasDerivAt_right
      ((hcont x₀).intervalIntegrable (μ := volume) (a x₀) (a x₀))
      ((hcont x₀).stronglyMeasurableAtFilter volume (𝓝 (a x₀))) (hcont x₀).continuousAt
  have hd2a : HasDerivAt (fun x ↦ ∫ y in a x₀..a x, F x₀ y) (F x₀ (a x₀) * a') x₀ :=
    hftc.comp x₀ ha
  have hd2b := hasDerivAt_intervalIntegral_remainder_zero f g hγ σ x₀ ha
  have htot := hd1.sub (hd2a.add hd2b)
  convert htot using 1
  simp [F]

/-- Differentiation of $\ell \mapsto S_L(\ell, r)$ at any $(\ell, r) \in \mathbb{R}^2$
for $\gamma > 0$. -/
lemma hasDerivAt_voteShareLeft (f : PositiveC1Density) (g : LoyaltyKernel)
    {γ : ℝ} (hγ : 0 < γ) (ℓ r : ℝ) :
    HasDerivAt (fun x ↦ voteShareLeft f.pdf g.kernel γ x r)
      (partialVoteShareLeft f.pdf g.kernel γ ℓ r) ℓ := by
  have hfun : (fun x ↦ voteShareLeft f.pdf g.kernel γ x r) =
      fun x ↦ ∫ y in Ici ((x - r) / 2), f.pdf (x + (-1 : ℝ) * y) * g.kernel (|y| / γ) := by
    ext x
    rw [voteShareLeft_eq_Ici_sub]
    simp [sub_eq_add_neg]
  have ha : HasDerivAt (fun x : ℝ ↦ (x - r) / 2) (1 / 2) ℓ := by
    simpa using ((hasDerivAt_id ℓ).sub_const r).div_const 2
  have hd := hasDerivAt_integral_Ici_shift f g hγ (-1) ℓ ha
  rw [hfun]
  convert hd using 1
  rw [partialVoteShareLeft_apply]
  have hint :
      ∫ y in Ici ((ℓ - r) / 2), deriv f.pdf (ℓ + (-1 : ℝ) * y) * g.kernel (|y| / γ) =
        ∫ x in Iic ((ℓ + r) / 2), deriv f.pdf x * g.kernel (|ℓ - x| / γ) := by
    simpa [sub_eq_add_neg] using (integral_Iic_shift_sub (deriv f.pdf) g.kernel γ ℓ r).symm
  have h1 : ℓ + (-1 : ℝ) * ((ℓ - r) / 2) = (ℓ + r) / 2 := by ring
  have h2 : |(ℓ - r) / 2| / γ = |r - ℓ| / (2 * γ) := by
    rw [abs_div, show |(2 : ℝ)| = 2 by norm_num, abs_sub_comm ℓ r, div_div]
  rw [hint, h1, h2]
  ring

/-- Differentiated form of `voteShareLeft` in the substituted $u$-coordinate when $\ell \le r$. -/
lemma hasDerivAt_voteShareLeft_subst (f : PositiveC1Density) (g : LoyaltyKernel)
    {γ : ℝ} (hγ : 0 < γ) {ℓ r : ℝ} (hℓr : ℓ ≤ r) :
    HasDerivAt (fun x ↦ voteShareLeft f.pdf g.kernel γ x r)
      (partialVoteShareLeftSubst f.pdf g.kernel γ ℓ r) ℓ := by
  rw [← partialVoteShareLeft_eq_subst f g hγ hℓr]
  exact hasDerivAt_voteShareLeft f g hγ ℓ r

/-- Differentiation of $r \mapsto S_R(\ell, r)$ at any $(\ell, r) \in \mathbb{R}^2$
for $\gamma > 0$. -/
lemma hasDerivAt_voteShareRight (f : PositiveC1Density) (g : LoyaltyKernel)
    {γ : ℝ} (hγ : 0 < γ) (ℓ r : ℝ) :
    HasDerivAt (fun x ↦ voteShareRight f.pdf g.kernel γ ℓ x)
      (partialVoteShareRight f.pdf g.kernel γ ℓ r) r := by
  have hfun : (fun x ↦ voteShareRight f.pdf g.kernel γ ℓ x) =
      fun x ↦ ∫ y in Ici ((ℓ - x) / 2), f.pdf (x + (1 : ℝ) * y) * g.kernel (|y| / γ) := by
    ext x
    rw [voteShareRight_eq_Ici_sub]
    simp
  have ha : HasDerivAt (fun x : ℝ ↦ (ℓ - x) / 2) (-(1 / 2 : ℝ)) r := by
    have hd := ((hasDerivAt_id r).neg.const_add ℓ).div_const 2
    convert hd using 1
    · ext x; simp [sub_eq_add_neg]
    · norm_num
  have hd := hasDerivAt_integral_Ici_shift f g hγ 1 r ha
  rw [hfun]
  convert hd using 1
  rw [partialVoteShareRight_apply]
  have hint :
      ∫ y in Ici ((ℓ - r) / 2), deriv f.pdf (r + (1 : ℝ) * y) * g.kernel (|y| / γ) =
        ∫ x in Ici ((ℓ + r) / 2), deriv f.pdf x * g.kernel (|r - x| / γ) := by
    simpa using (integral_Ici_shift_add (deriv f.pdf) g.kernel γ ℓ r).symm
  have h1 : r + (1 : ℝ) * ((ℓ - r) / 2) = (ℓ + r) / 2 := by ring
  have h2 : |(ℓ - r) / 2| / γ = |r - ℓ| / (2 * γ) := by
    rw [abs_div, show |(2 : ℝ)| = 2 by norm_num, abs_sub_comm ℓ r, div_div]
  rw [hint, h1, h2]
  ring

/-- Differentiated form of `voteShareRight` in the substituted $u$-coordinate
when $\ell \le r$. -/
lemma hasDerivAt_voteShareRight_subst (f : PositiveC1Density) (g : LoyaltyKernel)
    {γ : ℝ} (hγ : 0 < γ) {ℓ r : ℝ} (hℓr : ℓ ≤ r) :
    HasDerivAt (fun x ↦ voteShareRight f.pdf g.kernel γ ℓ x)
      (partialVoteShareRightSubst f.pdf g.kernel γ ℓ r) r := by
  rw [← partialVoteShareRight_eq_subst f g hγ hℓr]
  exact hasDerivAt_voteShareRight f g hγ ℓ r

/-! ### 3. Uniform Bounds and Joint Continuity of Partial Vote Shares -/

private lemma abs_integral_set_deriv_mul_scaled_le (f : PositiveC1Density) (g : LoyaltyKernel)
    {γ : ℝ} (hγ : 0 < γ) {M' : ℝ} (hM' : ∀ x, |deriv f.pdf x| ≤ M')
    (c : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    |∫ x in s, deriv f.pdf x * g.kernel (|c - x| / γ)| ≤ 2 * γ * M' := by
  have hint_full : Integrable (fun x ↦ M' * g.scaled γ |x - c|) volume :=
    ((g.integrable_scaled_abs hγ).comp_sub_right c).const_mul M'
  have hint_f : IntegrableOn (fun x ↦ deriv f.pdf x * g.kernel (|c - x| / γ)) s volume :=
    (integrable_deriv_mul_scaled_abs_left f g hγ c).integrableOn
  calc |∫ x in s, deriv f.pdf x * g.kernel (|c - x| / γ)|
      = ‖∫ x in s, deriv f.pdf x * g.kernel (|c - x| / γ)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x in s, ‖deriv f.pdf x * g.kernel (|c - x| / γ)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in s, M' * g.scaled γ |x - c| := by
        refine setIntegral_mono_on hint_f.norm hint_full.integrableOn hs fun x _ ↦ ?_
        have hkn : 0 ≤ g.kernel (|c - x| / γ) := g.nonneg (div_nonneg (abs_nonneg _) hγ.le)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hkn, LoyaltyKernel.scaled_apply,
          abs_sub_comm x c]
        exact mul_le_mul_of_nonneg_right (hM' x) hkn
    _ ≤ ∫ x : ℝ, M' * g.scaled γ |x - c| := by
        refine setIntegral_le_integral hint_full (Eventually.of_forall fun x ↦ ?_)
        exact mul_nonneg ((abs_nonneg _).trans (hM' 0)) (g.scaled_nonneg hγ (abs_nonneg _))
    _ = M' * ∫ x : ℝ, g.scaled γ |x| := by
        rw [integral_const_mul, integral_sub_right_eq_self (fun x ↦ g.scaled γ |x|) c]
    _ = 2 * γ * M' := by
        rw [g.integral_scaled_abs hγ]
        ring

/-- Uniform bound on $|\partial S_L / \partial \ell|$ in terms of bounds on $|f|$ and $|f'|$. -/
lemma abs_partialVoteShareLeft_le (f : PositiveC1Density) (g : LoyaltyKernel)
    {γ : ℝ} (hγ : 0 < γ) {M M' : ℝ} (hM : ∀ x, |f.pdf x| ≤ M)
    (hM' : ∀ x, |deriv f.pdf x| ≤ M') (ℓ r : ℝ) :
    |partialVoteShareLeft f.pdf g.kernel γ ℓ r| ≤ M / 2 + 2 * γ * M' := by
  rw [partialVoteShareLeft_apply]
  have h1 : |-(1 / 2 : ℝ) * f.pdf ((ℓ + r) / 2) * g.kernel (|r - ℓ| / (2 * γ))| ≤ M / 2 := by
    have hz : 0 ≤ |r - ℓ| / (2 * γ) := div_nonneg (abs_nonneg _) (by positivity)
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc (1 / 2 : ℝ) * |f.pdf ((ℓ + r) / 2)| * |g.kernel (|r - ℓ| / (2 * γ))|
        ≤ (1 / 2 : ℝ) * M * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hM _) (by norm_num))
            (g.abs_le_one hz) (abs_nonneg _)
            (mul_nonneg (by norm_num) ((abs_nonneg _).trans (hM 0)))
      _ = M / 2 := by ring
  have h2 := abs_integral_set_deriv_mul_scaled_le f g hγ hM' ℓ
    (s := Iic ((ℓ + r) / 2)) measurableSet_Iic
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- Uniform bound on $|\partial S_R / \partial r|$ in terms of bounds on $|f|$ and $|f'|$. -/
lemma abs_partialVoteShareRight_le (f : PositiveC1Density) (g : LoyaltyKernel)
    {γ : ℝ} (hγ : 0 < γ) {M M' : ℝ} (hM : ∀ x, |f.pdf x| ≤ M)
    (hM' : ∀ x, |deriv f.pdf x| ≤ M') (ℓ r : ℝ) :
    |partialVoteShareRight f.pdf g.kernel γ ℓ r| ≤ M / 2 + 2 * γ * M' := by
  rw [partialVoteShareRight_apply]
  have h1 : |(1 / 2 : ℝ) * f.pdf ((ℓ + r) / 2) * g.kernel (|r - ℓ| / (2 * γ))| ≤ M / 2 := by
    have hz : 0 ≤ |r - ℓ| / (2 * γ) := div_nonneg (abs_nonneg _) (by positivity)
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc (1 / 2 : ℝ) * |f.pdf ((ℓ + r) / 2)| * |g.kernel (|r - ℓ| / (2 * γ))|
        ≤ (1 / 2 : ℝ) * M * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hM _) (by norm_num))
            (g.abs_le_one hz) (abs_nonneg _)
            (mul_nonneg (by norm_num) ((abs_nonneg _).trans (hM 0)))
      _ = M / 2 := by ring
  have h2 := abs_integral_set_deriv_mul_scaled_le f g hγ hM' r
    (s := Ici ((ℓ + r) / 2)) measurableSet_Ici
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- Existence of a strict positive global bound on $|\partial S_L / \partial \ell|$. -/
lemma exists_bound_partialVoteShareLeft (f : PositiveC1Density) (g : LoyaltyKernel)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ B > 0, ∀ ℓ r, |partialVoteShareLeft f.pdf g.kernel γ ℓ r| ≤ B := by
  obtain ⟨M, _, hM⟩ := f.exists_bound_pos
  obtain ⟨M', _, hM'⟩ := f.exists_deriv_bound_pos
  exact ⟨M / 2 + 2 * γ * M', by positivity, abs_partialVoteShareLeft_le f g hγ hM hM'⟩

/-- Existence of a strict positive global bound on $|\partial S_R / \partial r|$. -/
lemma exists_bound_partialVoteShareRight (f : PositiveC1Density) (g : LoyaltyKernel)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ B > 0, ∀ ℓ r, |partialVoteShareRight f.pdf g.kernel γ ℓ r| ≤ B := by
  obtain ⟨M, _, hM⟩ := f.exists_bound_pos
  obtain ⟨M', _, hM'⟩ := f.exists_deriv_bound_pos
  exact ⟨M / 2 + 2 * γ * M', by positivity, abs_partialVoteShareRight_le f g hγ hM hM'⟩

private lemma continuousOn_Ici_indicator_affine_integral {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hbound : ∃ M : ℝ, ∀ x, |φ x| ≤ M) (g : LoyaltyKernel)
    (c : (ℝ × ℝ × ℝ) → ℝ) (hc : Continuous c) (σ : ℝ) :
    ContinuousOn
      (fun q : ℝ × ℝ × ℝ ↦
        ∫ u in Ici (-((q.2.2 - q.2.1) / (2 * q.1))),
          φ (c q + σ * q.1 * u) * g.kernel |u|)
      {q : ℝ × ℝ × ℝ | 0 < q.1} := by
  obtain ⟨M, hM⟩ := hbound
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  let a : (ℝ × ℝ × ℝ) → ℝ := fun q ↦ -((q.2.2 - q.2.1) / (2 * q.1))
  let F : (ℝ × ℝ × ℝ) → ℝ → ℝ := fun q u ↦
    (Ici (a q)).indicator (fun u ↦ φ (c q + σ * q.1 * u) * g.kernel |u|) u
  have heq :
      (fun q : ℝ × ℝ × ℝ ↦
        ∫ u in Ici (a q), φ (c q + σ * q.1 * u) * g.kernel |u|) =
        fun q ↦ ∫ u : ℝ, F q u := by
    ext q
    rw [MeasureTheory.integral_indicator measurableSet_Ici]
  rw [heq]
  intro q₀ hq₀
  change Tendsto (fun q ↦ ∫ u : ℝ, F q u) (𝓝[{q : ℝ × ℝ × ℝ | 0 < q.1}] q₀)
    (𝓝 (∫ u : ℝ, F q₀ u))
  have ha_cont : ContinuousOn a {q : ℝ × ℝ × ℝ | 0 < q.1} := by
    refine ContinuousOn.neg ?_
    refine ContinuousOn.div ((continuous_snd.comp continuous_snd).sub
      (continuous_fst.comp continuous_snd)).continuousOn
      (continuous_const.mul continuous_fst).continuousOn fun q hq ↦
        mul_ne_zero two_ne_zero (ne_of_gt hq)
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun u ↦ M * g.kernel |u|) ?_ ?_ (g.integrable_abs.const_mul M) ?_
  · refine Eventually.of_forall fun q ↦ ?_
    have hcont_u : Continuous (fun u ↦ φ (c q + σ * q.1 * u) * g.kernel |u|) :=
      (hφ.comp (continuous_const.add (continuous_const.mul continuous_id))).mul g.continuous_abs
    exact hcont_u.aestronglyMeasurable.indicator measurableSet_Ici
  · refine Eventually.of_forall fun q ↦ Eventually.of_forall fun u ↦ ?_
    have hkn : 0 ≤ g.kernel |u| := g.nonneg (abs_nonneg u)
    by_cases hu : u ∈ Ici (a q)
    · dsimp only [F]
      rw [indicator_of_mem hu, Real.norm_eq_abs, abs_mul, abs_of_nonneg hkn]
      exact mul_le_mul_of_nonneg_right (hM _) hkn
    · dsimp only [F]
      rw [indicator_of_notMem hu, norm_zero]
      exact mul_nonneg hM0 hkn
  · have hae : ∀ᵐ u ∂volume, u ≠ a q₀ := by
      rw [ae_iff]
      simp [measure_singleton]
    refine hae.mono fun u hu ↦ ?_
    have hcont_val : Tendsto (fun q ↦ φ (c q + σ * q.1 * u) * g.kernel |u|)
        (𝓝[{q : ℝ × ℝ × ℝ | 0 < q.1}] q₀)
        (𝓝 (φ (c q₀ + σ * q₀.1 * u) * g.kernel |u|)) := by
      have harg : Continuous (fun q : ℝ × ℝ × ℝ ↦ c q + σ * q.1 * u) :=
        hc.add ((continuous_const.mul continuous_fst).mul continuous_const)
      exact ((hφ.comp harg).mul continuous_const).continuousAt.continuousWithinAt
    rcases lt_or_gt_of_ne hu with hlt | hgt
    · have hev : ∀ᶠ q in 𝓝[{q : ℝ × ℝ × ℝ | 0 < q.1}] q₀, u < a q :=
        (ha_cont q₀ hq₀).eventually (Ioi_mem_nhds hlt)
      have hzero : ∀ᶠ q in 𝓝[{q : ℝ × ℝ × ℝ | 0 < q.1}] q₀, F q u = 0 :=
        hev.mono fun q hq ↦ by dsimp only [F]; rw [indicator_of_notMem (notMem_Ici.mpr hq)]
      have h0 : F q₀ u = 0 := by dsimp only [F]; rw [indicator_of_notMem (notMem_Ici.mpr hlt)]
      rw [h0]
      exact tendsto_const_nhds.congr' (hzero.mono fun _ h ↦ h.symm)
    · have hev : ∀ᶠ q in 𝓝[{q : ℝ × ℝ × ℝ | 0 < q.1}] q₀, a q < u :=
        (ha_cont q₀ hq₀).eventually (Iio_mem_nhds hgt)
      have hone : ∀ᶠ q in 𝓝[{q : ℝ × ℝ × ℝ | 0 < q.1}] q₀,
          F q u = φ (c q + σ * q.1 * u) * g.kernel |u| :=
        hev.mono fun q hq ↦ by dsimp only [F]; rw [indicator_of_mem (mem_Ici.mpr hq.le)]
      have h1 : F q₀ u = φ (c q₀ + σ * q₀.1 * u) * g.kernel |u| := by
        dsimp only [F]; rw [indicator_of_mem (mem_Ici.mpr hgt.le)]
      rw [h1]
      exact hcont_val.congr' (hone.mono fun _ h ↦ h.symm)

private lemma continuousOn_boundary_kernel_param (f : PositiveC1Density) (g : LoyaltyKernel) :
    ContinuousOn
      (fun q : ℝ × ℝ × ℝ ↦
        f.pdf ((q.2.1 + q.2.2) / 2) * g.kernel (|q.2.2 - q.2.1| / (2 * q.1)))
      {q : ℝ × ℝ × ℝ | 0 < q.1} := by
  have hf_cont : Continuous (fun q : ℝ × ℝ × ℝ ↦ f.pdf ((q.2.1 + q.2.2) / 2)) :=
    f.continuous.comp (((continuous_fst.comp continuous_snd).add
      (continuous_snd.comp continuous_snd)).div_const 2)
  have harg_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ |q.2.2 - q.2.1| / (2 * q.1))
      {q : ℝ × ℝ × ℝ | 0 < q.1} :=
    ContinuousOn.div (continuous_abs.comp ((continuous_snd.comp continuous_snd).sub
      (continuous_fst.comp continuous_snd))).continuousOn
      (continuous_const.mul continuous_fst).continuousOn fun q hq ↦
        mul_ne_zero two_ne_zero (ne_of_gt hq)
  have harg_mem : ∀ q ∈ {q : ℝ × ℝ × ℝ | 0 < q.1},
      |q.2.2 - q.2.1| / (2 * q.1) ∈ Ici (0 : ℝ) := fun q hq ↦ by
    change 0 < q.1 at hq
    exact div_nonneg (abs_nonneg _) (mul_pos two_pos hq).le
  have hk_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ g.kernel (|q.2.2 - q.2.1| / (2 * q.1)))
      {q : ℝ × ℝ × ℝ | 0 < q.1} :=
    g.continuousOn.comp harg_cont harg_mem
  intro q hq
  exact (hf_cont.continuousAt.continuousWithinAt).mul (hk_cont q hq)

/-- Joint continuity of $(\gamma, \ell, r) \mapsto \partial S_L / \partial \ell$ on
$\{\gamma > 0\} \times \mathbb{R}^2$. -/
lemma continuousOn_partialVoteShareLeft_param (f : PositiveC1Density) (g : LoyaltyKernel) :
    ContinuousOn
      (fun q : ℝ × ℝ × ℝ ↦ partialVoteShareLeft f.pdf g.kernel q.1 q.2.1 q.2.2)
      {q : ℝ × ℝ × ℝ | 0 < q.1} := by
  have heq : EqOn
      (fun q : ℝ × ℝ × ℝ ↦ partialVoteShareLeft f.pdf g.kernel q.1 q.2.1 q.2.2)
      (fun q : ℝ × ℝ × ℝ ↦
        -(1 / 2 : ℝ) * (f.pdf ((q.2.1 + q.2.2) / 2) *
            g.kernel (|q.2.2 - q.2.1| / (2 * q.1))) +
          q.1 * ∫ u in Ici (-((q.2.2 - q.2.1) / (2 * q.1))),
            deriv f.pdf (q.2.1 + (-1 : ℝ) * q.1 * u) * g.kernel |u|)
      {q : ℝ × ℝ × ℝ | 0 < q.1} := by
    intro q hq
    dsimp only
    rw [partialVoteShareLeft_apply, integral_Iic_mul_scaled_abs_eq_subst _ _ hq]
    have hint : ∫ u in Ici (-((q.2.2 - q.2.1) / (2 * q.1))),
          deriv f.pdf (q.2.1 - q.1 * u) * g.kernel |u| =
        ∫ u in Ici (-((q.2.2 - q.2.1) / (2 * q.1))),
          deriv f.pdf (q.2.1 + (-1 : ℝ) * q.1 * u) * g.kernel |u| := by
      refine setIntegral_congr_fun measurableSet_Ici fun u _ ↦ ?_
      ring_nf
    rw [hint]
    ring
  refine ContinuousOn.congr ?_ heq
  have h1 := continuousOn_boundary_kernel_param f g
  have h2 := continuousOn_Ici_indicator_affine_integral f.continuous_deriv f.deriv_bounded g
    (fun q ↦ q.2.1) (continuous_fst.comp continuous_snd) (-1)
  intro q hq
  exact (continuousWithinAt_const.mul (h1 q hq)).add
    (continuous_fst.continuousWithinAt.mul (h2 q hq))

/-- Joint continuity of $(\gamma, \ell, r) \mapsto \partial S_R / \partial r$ on
$\{\gamma > 0\} \times \mathbb{R}^2$. -/
lemma continuousOn_partialVoteShareRight_param (f : PositiveC1Density) (g : LoyaltyKernel) :
    ContinuousOn
      (fun q : ℝ × ℝ × ℝ ↦ partialVoteShareRight f.pdf g.kernel q.1 q.2.1 q.2.2)
      {q : ℝ × ℝ × ℝ | 0 < q.1} := by
  have heq : EqOn
      (fun q : ℝ × ℝ × ℝ ↦ partialVoteShareRight f.pdf g.kernel q.1 q.2.1 q.2.2)
      (fun q : ℝ × ℝ × ℝ ↦
        (1 / 2 : ℝ) * (f.pdf ((q.2.1 + q.2.2) / 2) *
            g.kernel (|q.2.2 - q.2.1| / (2 * q.1))) +
          q.1 * ∫ u in Ici (-((q.2.2 - q.2.1) / (2 * q.1))),
            deriv f.pdf (q.2.2 + (1 : ℝ) * q.1 * u) * g.kernel |u|)
      {q : ℝ × ℝ × ℝ | 0 < q.1} := by
    intro q hq
    dsimp only
    rw [partialVoteShareRight_apply, integral_Ici_mul_scaled_abs_eq_subst _ _ hq]
    have hint : ∫ u in Ici (-((q.2.2 - q.2.1) / (2 * q.1))),
          deriv f.pdf (q.2.2 + q.1 * u) * g.kernel |u| =
        ∫ u in Ici (-((q.2.2 - q.2.1) / (2 * q.1))),
          deriv f.pdf (q.2.2 + (1 : ℝ) * q.1 * u) * g.kernel |u| := by
      refine setIntegral_congr_fun measurableSet_Ici fun u _ ↦ ?_
      ring_nf
    rw [hint]
    ring
  refine ContinuousOn.congr ?_ heq
  have h1 := continuousOn_boundary_kernel_param f g
  have h2 := continuousOn_Ici_indicator_affine_integral f.continuous_deriv f.deriv_bounded g
    (fun q ↦ q.2.2) (continuous_snd.comp continuous_snd) 1
  intro q hq
  exact (continuousWithinAt_const.mul (h1 q hq)).add
    (continuous_fst.continuousWithinAt.mul (h2 q hq))

/-- Joint continuity of $(\ell, r) \mapsto \partial S_L / \partial \ell$ on $\mathbb{R}^2$
for fixed $\gamma > 0$. -/
lemma continuous_partialVoteShareLeft (f : PositiveC1Density) (g : LoyaltyKernel)
    {γ : ℝ} (hγ : 0 < γ) :
    Continuous (fun p : ℝ × ℝ ↦ partialVoteShareLeft f.pdf g.kernel γ p.1 p.2) := by
  rw [continuousOn_univ.symm]
  refine (continuousOn_partialVoteShareLeft_param f g).comp
    (continuous_const.prodMk continuous_id).continuousOn fun p _ ↦ hγ

/-- Joint continuity of $(\ell, r) \mapsto \partial S_R / \partial r$ on $\mathbb{R}^2$
for fixed $\gamma > 0$. -/
lemma continuous_partialVoteShareRight (f : PositiveC1Density) (g : LoyaltyKernel)
    {γ : ℝ} (hγ : 0 < γ) :
    Continuous (fun p : ℝ × ℝ ↦ partialVoteShareRight f.pdf g.kernel γ p.1 p.2) := by
  rw [continuousOn_univ.symm]
  refine (continuousOn_partialVoteShareRight_param f g).comp
    (continuous_const.prodMk continuous_id).continuousOn fun p _ ↦ hγ

/-! ### 4. Exponential Kernel Integration by Parts and Regularity -/

private lemma integrable_exp_neg_abs_div {γ : ℝ} (hγ : 0 < γ) (c : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (-|c - x| / γ)) volume := by
  have hexp_abs : Integrable (fun u : ℝ ↦ Real.exp (-|u|)) volume := by
    have hpos : IntegrableOn (fun u : ℝ ↦ Real.exp (-|u|)) (Ioi 0) volume := by
      refine (integrableOn_exp_neg_Ioi 0).congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
      dsimp only
      rw [abs_of_pos hu]
    have hneg : IntegrableOn (fun u : ℝ ↦ Real.exp (-|u|)) (Iic 0) volume := by
      refine (integrableOn_exp_Iic 0).congr_fun (fun u hu ↦ ?_) measurableSet_Iic
      rw [abs_of_nonpos hu, neg_neg]
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact hneg.union hpos
  have hscaled := (hexp_abs.comp_div hγ.ne').comp_sub_right c
  convert hscaled using 1
  ext x
  rw [abs_div, abs_of_pos hγ, abs_sub_comm x c, neg_div]

private lemma integrable_mul_exp_neg_abs_div {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hbound : ∃ M : ℝ, ∀ x, |φ x| ≤ M) {γ : ℝ} (hγ : 0 < γ) (c : ℝ) :
    Integrable (fun x : ℝ ↦ φ x * Real.exp (-|c - x| / γ)) volume := by
  obtain ⟨M, hM⟩ := hbound
  have hcont_k : Continuous (fun x : ℝ ↦ Real.exp (-|c - x| / γ)) :=
    Real.continuous_exp.comp
      (((continuous_abs.comp (continuous_const.sub continuous_id)).neg).div_const γ)
  refine ((integrable_exp_neg_abs_div hγ c).const_mul M).mono'
    (hφ.mul hcont_k).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  have hexp_pos : 0 ≤ Real.exp (-|c - x| / γ) := (Real.exp_pos _).le
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hexp_pos]
  exact mul_le_mul_of_nonneg_right (hM x) hexp_pos

private lemma integrableOn_mul_exp_div_Iic {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hbound : ∃ M : ℝ, ∀ x, |φ x| ≤ M) {γ : ℝ} (hγ : 0 < γ) (c : ℝ) :
    IntegrableOn (fun x : ℝ ↦ φ x * Real.exp (x / γ)) (Iic c) volume := by
  obtain ⟨M, hM⟩ := hbound
  have hcont : Continuous (fun x : ℝ ↦ φ x * Real.exp (x / γ)) :=
    hφ.mul (Real.continuous_exp.comp (continuous_id.div_const γ))
  have hdom : IntegrableOn (fun x : ℝ ↦ M * Real.exp (γ⁻¹ * x)) (Iic c) volume :=
    (integrableOn_exp_mul_Iic (inv_pos.mpr hγ) c).const_mul M
  refine hdom.mono' hcont.aestronglyMeasurable.restrict ?_
  refine ae_restrict_of_forall_mem measurableSet_Iic fun x _ ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, div_eq_inv_mul]
  have hexp_pos : 0 ≤ Real.exp (γ⁻¹ * x) := (Real.exp_pos _).le
  rw [abs_of_nonneg hexp_pos]
  exact mul_le_mul_of_nonneg_right (hM x) hexp_pos

private lemma integrableOn_mul_exp_neg_div_Ici {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hbound : ∃ M : ℝ, ∀ x, |φ x| ≤ M) {γ : ℝ} (hγ : 0 < γ) (c : ℝ) :
    IntegrableOn (fun x : ℝ ↦ φ x * Real.exp (-x / γ)) (Ici c) volume := by
  obtain ⟨M, hM⟩ := hbound
  have hcont : Continuous (fun x : ℝ ↦ φ x * Real.exp (-x / γ)) :=
    hφ.mul (Real.continuous_exp.comp (continuous_id.neg.div_const γ))
  have hexp_ici : IntegrableOn (fun x : ℝ ↦ Real.exp (-γ⁻¹ * x)) (Ici c) volume :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr hγ)) c)
  have hdom : IntegrableOn (fun x : ℝ ↦ M * Real.exp (-γ⁻¹ * x)) (Ici c) volume :=
    hexp_ici.const_mul M
  refine hdom.mono' hcont.aestronglyMeasurable.restrict ?_
  refine ae_restrict_of_forall_mem measurableSet_Ici fun x _ ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, show -x / γ = -γ⁻¹ * x by ring]
  have hexp_pos : 0 ≤ Real.exp (-γ⁻¹ * x) := (Real.exp_pos _).le
  rw [abs_of_nonneg hexp_pos]
  exact mul_le_mul_of_nonneg_right (hM x) hexp_pos

private lemma integrableOn_mul_exp_sub_Iic (f : PositiveC1Density) {γ : ℝ} (hγ : 0 < γ)
    (ℓ c : ℝ) : IntegrableOn (fun x ↦ f.pdf x * Real.exp ((x - ℓ) / γ)) (Iic c) volume := by
  have hfun : (fun x ↦ f.pdf x * Real.exp ((x - ℓ) / γ)) =
      fun x ↦ Real.exp (-ℓ / γ) * (f.pdf x * Real.exp (x / γ)) := by
    ext x
    rw [show (x - ℓ) / γ = -ℓ / γ + x / γ by ring, Real.exp_add]
    ring
  rw [hfun]
  exact (integrableOn_mul_exp_div_Iic f.continuous f.bounded hγ c).const_mul _

private lemma integrableOn_mul_exp_neg_sub_Ici (f : PositiveC1Density) {γ : ℝ} (hγ : 0 < γ)
    (r c : ℝ) : IntegrableOn (fun x ↦ f.pdf x * Real.exp (-(x - r) / γ)) (Ici c) volume := by
  have hfun : (fun x ↦ f.pdf x * Real.exp (-(x - r) / γ)) =
      fun x ↦ Real.exp (r / γ) * (f.pdf x * Real.exp (-x / γ)) := by
    ext x
    rw [show -(x - r) / γ = r / γ + -x / γ by ring, Real.exp_add]
    ring
  rw [hfun]
  exact (integrableOn_mul_exp_neg_div_Ici f.continuous f.bounded hγ c).const_mul _

private lemma ibp_exp_seg (f : PositiveC1Density) (k c a b : ℝ) :
    ∫ x in a..b, deriv f.pdf x * Real.exp (k * (x - c)) =
      f.pdf b * Real.exp (k * (b - c)) - f.pdf a * Real.exp (k * (a - c)) -
        k * ∫ x in a..b, f.pdf x * Real.exp (k * (x - c)) := by
  let v : ℝ → ℝ := fun x ↦ Real.exp (k * (x - c))
  let v' : ℝ → ℝ := fun x ↦ k * Real.exp (k * (x - c))
  have hu : ∀ x ∈ Set.uIcc a b, HasDerivAt f.pdf (deriv f.pdf x) x := fun x _ ↦ f.hasDerivAt x
  have hv : ∀ x ∈ Set.uIcc a b, HasDerivAt v (v' x) x := fun x _ ↦ by
    have harg : HasDerivAt (fun x ↦ k * (x - c)) k x := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id x).sub_const c).const_mul k
    simpa only [v, v', Function.comp_def, mul_comm] using
      (Real.hasDerivAt_exp (k * (x - c))).comp x harg
  have hu' : IntervalIntegrable (deriv f.pdf) volume a b :=
    f.continuous_deriv.intervalIntegrable a b
  have hv' : IntervalIntegrable v' volume a b :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const)))).intervalIntegrable a b
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  have hmul : ∫ x in a..b, f.pdf x * v' x =
      k * ∫ x in a..b, f.pdf x * Real.exp (k * (x - c)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp [v']
    ring
  rw [hmul] at hibp
  linarith

private lemma ibp_exp_Iic (f : PositiveC1Density) {γ : ℝ} (hγ : 0 < γ) (ℓ : ℝ) :
    ∫ x in Iic ℓ, deriv f.pdf x * Real.exp ((x - ℓ) / γ) =
      f.pdf ℓ - γ⁻¹ * ∫ x in Iic ℓ, f.pdf x * Real.exp ((x - ℓ) / γ) := by
  obtain ⟨M, _, hM⟩ := f.exists_bound_pos
  have hint_df :
      IntegrableOn (fun x ↦ deriv f.pdf x * Real.exp ((x - ℓ) / γ)) (Iic ℓ) volume := by
    refine (integrable_mul_exp_neg_abs_div f.continuous_deriv f.deriv_bounded hγ
      ℓ).integrableOn.congr_fun (fun x hx ↦ ?_) measurableSet_Iic
    dsimp only
    rw [abs_of_nonneg (sub_nonneg.mpr hx)]
    ring_nf
  have hint_f : IntegrableOn (fun x ↦ f.pdf x * Real.exp ((x - ℓ) / γ)) (Iic ℓ) volume :=
    integrableOn_mul_exp_sub_Iic f hγ ℓ ℓ
  have hlim1 : Tendsto (fun a : ℝ ↦ ∫ x in a..ℓ, deriv f.pdf x * Real.exp ((x - ℓ) / γ))
      atBot (𝓝 (∫ x in Iic ℓ, deriv f.pdf x * Real.exp ((x - ℓ) / γ))) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Iic ℓ hint_df tendsto_id
  have hlim2 : Tendsto (fun a : ℝ ↦ f.pdf ℓ - f.pdf a * Real.exp ((a - ℓ) / γ) -
      γ⁻¹ * ∫ x in a..ℓ, f.pdf x * Real.exp ((x - ℓ) / γ))
      atBot (𝓝 (f.pdf ℓ - 0 - γ⁻¹ * ∫ x in Iic ℓ, f.pdf x * Real.exp ((x - ℓ) / γ))) := by
    have hbdry : Tendsto (fun a : ℝ ↦ f.pdf a * Real.exp ((a - ℓ) / γ)) atBot (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hsub : Tendsto (fun a : ℝ ↦ a - ℓ) atBot atBot :=
        tendsto_atBot.mpr fun B ↦ eventually_atBot.mpr ⟨B + ℓ, fun a ha ↦ by linarith⟩
      have harg : Tendsto (fun a : ℝ ↦ (a - ℓ) / γ) atBot atBot := hsub.atBot_div_const hγ
      have hexp0 : Tendsto (fun a : ℝ ↦ M * Real.exp ((a - ℓ) / γ)) atBot (𝓝 0) := by
        simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp harg)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp0
        (fun a ↦ norm_nonneg _) (fun a ↦ ?_)
      have hexp_pos : 0 ≤ Real.exp ((a - ℓ) / γ) := (Real.exp_pos _).le
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hexp_pos]
      exact mul_le_mul_of_nonneg_right (hM a) hexp_pos
    have hint_lim : Tendsto (fun a : ℝ ↦ ∫ x in a..ℓ, f.pdf x * Real.exp ((x - ℓ) / γ))
        atBot (𝓝 (∫ x in Iic ℓ, f.pdf x * Real.exp ((x - ℓ) / γ))) :=
      MeasureTheory.intervalIntegral_tendsto_integral_Iic ℓ hint_f tendsto_id
    exact (tendsto_const_nhds.sub hbdry).sub (tendsto_const_nhds.mul hint_lim)
  have heq_a : ∀ a : ℝ,
      ∫ x in a..ℓ, deriv f.pdf x * Real.exp ((x - ℓ) / γ) =
        f.pdf ℓ - f.pdf a * Real.exp ((a - ℓ) / γ) -
          γ⁻¹ * ∫ x in a..ℓ, f.pdf x * Real.exp ((x - ℓ) / γ) := by
    intro a
    have hseg := ibp_exp_seg f γ⁻¹ ℓ a ℓ
    simpa [div_eq_inv_mul] using hseg
  have hres := tendsto_nhds_unique (hlim1.congr heq_a) hlim2
  linarith

private lemma ibp_exp_Ici (f : PositiveC1Density) {γ : ℝ} (hγ : 0 < γ) (r : ℝ) :
    ∫ x in Ici r, deriv f.pdf x * Real.exp (-(x - r) / γ) =
      -f.pdf r + γ⁻¹ * ∫ x in Ici r, f.pdf x * Real.exp (-(x - r) / γ) := by
  obtain ⟨M, _, hM⟩ := f.exists_bound_pos
  have hint_df :
      IntegrableOn (fun x ↦ deriv f.pdf x * Real.exp (-(x - r) / γ)) (Ioi r) volume := by
    refine (integrable_mul_exp_neg_abs_div f.continuous_deriv f.deriv_bounded hγ
      r).integrableOn.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [abs_sub_comm r x, abs_of_nonneg (sub_nonneg.mpr hx.le)]
  have hint_f : IntegrableOn (fun x ↦ f.pdf x * Real.exp (-(x - r) / γ)) (Ioi r) volume :=
    (integrableOn_mul_exp_neg_sub_Ici f hγ r r).mono_set Ioi_subset_Ici_self
  have hlim1 : Tendsto (fun b : ℝ ↦ ∫ x in r..b, deriv f.pdf x * Real.exp (-(x - r) / γ))
      atTop (𝓝 (∫ x in Ioi r, deriv f.pdf x * Real.exp (-(x - r) / γ))) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi r hint_df tendsto_id
  have hlim2 : Tendsto (fun b : ℝ ↦ f.pdf b * Real.exp (-(b - r) / γ) - f.pdf r +
      γ⁻¹ * ∫ x in r..b, f.pdf x * Real.exp (-(x - r) / γ))
      atTop (𝓝 (0 - f.pdf r + γ⁻¹ * ∫ x in Ioi r, f.pdf x * Real.exp (-(x - r) / γ))) := by
    have hbdry : Tendsto (fun b : ℝ ↦ f.pdf b * Real.exp (-(b - r) / γ)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hsub : Tendsto (fun b : ℝ ↦ b - r) atTop atTop :=
        tendsto_atTop.mpr fun B ↦ eventually_atTop.mpr ⟨B + r, fun b hb ↦ by linarith⟩
      have harg : Tendsto (fun b : ℝ ↦ -(b - r) / γ) atTop atBot :=
        (tendsto_neg_atTop_atBot.comp hsub).atBot_div_const hγ
      have hexp0 : Tendsto (fun b : ℝ ↦ M * Real.exp (-(b - r) / γ)) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp harg)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp0
        (fun b ↦ norm_nonneg _) (fun b ↦ ?_)
      have hexp_pos : 0 ≤ Real.exp (-(b - r) / γ) := (Real.exp_pos _).le
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hexp_pos]
      exact mul_le_mul_of_nonneg_right (hM b) hexp_pos
    have hint_lim : Tendsto (fun b : ℝ ↦ ∫ x in r..b, f.pdf x * Real.exp (-(x - r) / γ))
        atTop (𝓝 (∫ x in Ioi r, f.pdf x * Real.exp (-(x - r) / γ))) :=
      MeasureTheory.intervalIntegral_tendsto_integral_Ioi r hint_f tendsto_id
    exact (hbdry.sub tendsto_const_nhds).add (tendsto_const_nhds.mul hint_lim)
  have heq_b : ∀ b : ℝ,
      ∫ x in r..b, deriv f.pdf x * Real.exp (-(x - r) / γ) =
        f.pdf b * Real.exp (-(b - r) / γ) - f.pdf r +
          γ⁻¹ * ∫ x in r..b, f.pdf x * Real.exp (-(x - r) / γ) := by
    intro b
    have hseg := ibp_exp_seg f (-γ⁻¹) r r b
    have h1 : (fun x ↦ deriv f.pdf x * Real.exp (-γ⁻¹ * (x - r))) =
        fun x ↦ deriv f.pdf x * Real.exp (-(x - r) / γ) := by
      ext x; congr 2; ring
    have h2 : (fun x ↦ f.pdf x * Real.exp (-γ⁻¹ * (x - r))) =
        fun x ↦ f.pdf x * Real.exp (-(x - r) / γ) := by
      ext x; congr 2; ring
    rw [h1, h2] at hseg
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one, neg_mul, sub_neg_eq_add] at hseg
    rw [show -(γ⁻¹ * (b - r)) = -(b - r) / γ by ring] at hseg
    linarith
  have hres := tendsto_nhds_unique (hlim1.congr heq_b) hlim2
  rw [MeasureTheory.integral_Ici_eq_integral_Ioi, MeasureTheory.integral_Ici_eq_integral_Ioi]
  linarith

/-- Integration-by-parts formula for $\partial S_L / \partial \ell$ with exponential kernel
$g_0(z) = e^{-z}$ when $\ell \le r$ and $\gamma > 0$. -/
lemma partialVoteShareLeft_exp_eq_ibp (f : PositiveC1Density) {γ : ℝ} (hγ : 0 < γ)
    {ℓ r : ℝ} (hℓr : ℓ ≤ r) :
    partialVoteShareLeft f.pdf (fun z ↦ Real.exp (-z)) γ ℓ r =
      (1 / 2) * f.pdf ((ℓ + r) / 2) * Real.exp (-(r - ℓ) / (2 * γ)) +
        γ⁻¹ * ((∫ x in Icc ℓ ((ℓ + r) / 2), f.pdf x * Real.exp (-(x - ℓ) / γ)) -
          ∫ x in Iic ℓ, f.pdf x * Real.exp ((x - ℓ) / γ)) := by
  let m : ℝ := (ℓ + r) / 2
  have hℓm : ℓ ≤ m := by simp only [m]; linarith
  have hfull : Integrable (fun x ↦ deriv f.pdf x * Real.exp (-|ℓ - x| / γ)) volume :=
    integrable_mul_exp_neg_abs_div f.continuous_deriv f.deriv_bounded hγ ℓ
  have hsplit : ∫ x in Iic m, deriv f.pdf x * Real.exp (-|ℓ - x| / γ) =
      (∫ x in Iic ℓ, deriv f.pdf x * Real.exp (-|ℓ - x| / γ)) +
        ∫ x in ℓ..m, deriv f.pdf x * Real.exp (-|ℓ - x| / γ) := by
    have h := intervalIntegral.integral_Iic_sub_Iic hfull.integrableOn hfull.integrableOn
      (a := ℓ) (b := m)
    linarith
  have h1 : ∫ x in Iic ℓ, deriv f.pdf x * Real.exp (-|ℓ - x| / γ) =
      ∫ x in Iic ℓ, deriv f.pdf x * Real.exp ((x - ℓ) / γ) := by
    refine setIntegral_congr_fun measurableSet_Iic fun x hx ↦ ?_
    rw [abs_of_nonneg (sub_nonneg.mpr hx)]
    ring_nf
  have h2 : ∫ x in ℓ..m, deriv f.pdf x * Real.exp (-|ℓ - x| / γ) =
      ∫ x in ℓ..m, deriv f.pdf x * Real.exp (-(x - ℓ) / γ) := by
    rw [intervalIntegral.integral_of_le hℓm, intervalIntegral.integral_of_le hℓm]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    rw [abs_sub_comm ℓ x, abs_of_nonneg (sub_nonneg.mpr hx.1.le)]
  have hibp_seg : ∫ x in ℓ..m, deriv f.pdf x * Real.exp (-(x - ℓ) / γ) =
      f.pdf m * Real.exp (-(r - ℓ) / (2 * γ)) - f.pdf ℓ +
        γ⁻¹ * ∫ x in Icc ℓ m, f.pdf x * Real.exp (-(x - ℓ) / γ) := by
    have hseg := ibp_exp_seg f (-γ⁻¹) ℓ ℓ m
    have ha : (fun x ↦ deriv f.pdf x * Real.exp (-γ⁻¹ * (x - ℓ))) =
        fun x ↦ deriv f.pdf x * Real.exp (-(x - ℓ) / γ) := by
      ext x; congr 2; ring
    have hb : (fun x ↦ f.pdf x * Real.exp (-γ⁻¹ * (x - ℓ))) =
        fun x ↦ f.pdf x * Real.exp (-(x - ℓ) / γ) := by
      ext x; congr 2; ring
    rw [ha, hb] at hseg
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hℓm]
    rw [show -γ⁻¹ * (m - ℓ) = -(r - ℓ) / (2 * γ) by simp [m]; ring] at hseg
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one, neg_mul, sub_neg_eq_add] at hseg
    exact hseg
  rw [partialVoteShareLeft_apply]
  have habs : -(|r - ℓ| / (2 * γ)) = -(r - ℓ) / (2 * γ) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hℓr)]
    ring
  have hneg_div : (fun x ↦ deriv f.pdf x * Real.exp (-(|ℓ - x| / γ))) =
      fun x ↦ deriv f.pdf x * Real.exp (-|ℓ - x| / γ) := by
    ext x; rw [neg_div]
  simp only [habs]
  rw [hneg_div]
  change -(1 / 2 : ℝ) * f.pdf m * Real.exp (-(r - ℓ) / (2 * γ)) +
      ∫ x in Iic m, deriv f.pdf x * Real.exp (-|ℓ - x| / γ) = _
  rw [hsplit, h1, h2, ibp_exp_Iic f hγ ℓ, hibp_seg]
  ring

/-- Integration-by-parts formula for $\partial S_R / \partial r$ with exponential kernel
$g_0(z) = e^{-z}$ when $\ell \le r$ and $\gamma > 0$. -/
lemma partialVoteShareRight_exp_eq_ibp (f : PositiveC1Density) {γ : ℝ} (hγ : 0 < γ)
    {ℓ r : ℝ} (hℓr : ℓ ≤ r) :
    partialVoteShareRight f.pdf (fun z ↦ Real.exp (-z)) γ ℓ r =
      -(1 / 2) * f.pdf ((ℓ + r) / 2) * Real.exp (-(r - ℓ) / (2 * γ)) +
        γ⁻¹ * ((∫ x in Ici r, f.pdf x * Real.exp (-(x - r) / γ)) -
          ∫ x in Icc ((ℓ + r) / 2) r, f.pdf x * Real.exp ((x - r) / γ)) := by
  let m : ℝ := (ℓ + r) / 2
  have hmr : m ≤ r := by simp only [m]; linarith
  have hfull : Integrable (fun x ↦ deriv f.pdf x * Real.exp (-|r - x| / γ)) volume :=
    integrable_mul_exp_neg_abs_div f.continuous_deriv f.deriv_bounded hγ r
  have hsplit : ∫ x in Ici m, deriv f.pdf x * Real.exp (-|r - x| / γ) =
      (∫ x in m..r, deriv f.pdf x * Real.exp (-|r - x| / γ)) +
        ∫ x in Ici r, deriv f.pdf x * Real.exp (-|r - x| / γ) := by
    have h := intervalIntegral.integral_Ici_sub_Ici' hfull.integrableOn hfull.integrableOn
      (a := m) (b := r)
    linarith
  have h1 : ∫ x in Ici r, deriv f.pdf x * Real.exp (-|r - x| / γ) =
      ∫ x in Ici r, deriv f.pdf x * Real.exp (-(x - r) / γ) := by
    refine setIntegral_congr_fun measurableSet_Ici fun x hx ↦ ?_
    rw [abs_sub_comm r x, abs_of_nonneg (sub_nonneg.mpr hx)]
  have h2 : ∫ x in m..r, deriv f.pdf x * Real.exp (-|r - x| / γ) =
      ∫ x in m..r, deriv f.pdf x * Real.exp ((x - r) / γ) := by
    rw [intervalIntegral.integral_of_le hmr, intervalIntegral.integral_of_le hmr]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    rw [abs_of_nonneg (sub_nonneg.mpr hx.2)]
    ring_nf
  have hibp_seg : ∫ x in m..r, deriv f.pdf x * Real.exp ((x - r) / γ) =
      f.pdf r - f.pdf m * Real.exp (-(r - ℓ) / (2 * γ)) -
        γ⁻¹ * ∫ x in Icc m r, f.pdf x * Real.exp ((x - r) / γ) := by
    have hseg := ibp_exp_seg f γ⁻¹ r m r
    have ha : (fun x ↦ deriv f.pdf x * Real.exp (γ⁻¹ * (x - r))) =
        fun x ↦ deriv f.pdf x * Real.exp ((x - r) / γ) := by
      ext x; congr 2; ring
    have hb : (fun x ↦ f.pdf x * Real.exp (γ⁻¹ * (x - r))) =
        fun x ↦ f.pdf x * Real.exp ((x - r) / γ) := by
      ext x; congr 2; ring
    rw [ha, hb] at hseg
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hmr]
    rw [show γ⁻¹ * (m - r) = -(r - ℓ) / (2 * γ) by simp [m]; ring] at hseg
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at hseg
    exact hseg
  rw [partialVoteShareRight_apply]
  have habs : -(|r - ℓ| / (2 * γ)) = -(r - ℓ) / (2 * γ) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hℓr)]
    ring
  have hneg_div : (fun x ↦ deriv f.pdf x * Real.exp (-(|r - x| / γ))) =
      fun x ↦ deriv f.pdf x * Real.exp (-|r - x| / γ) := by
    ext x; rw [neg_div]
  simp only [habs]
  rw [hneg_div]
  change (1 / 2 : ℝ) * f.pdf m * Real.exp (-(r - ℓ) / (2 * γ)) +
      ∫ x in Ici m, deriv f.pdf x * Real.exp (-|r - x| / γ) = _
  rw [hsplit, h1, h2, ibp_exp_Ici f hγ r, hibp_seg]
  ring

private lemma contDiff_one_antideriv {φ : ℝ → ℝ} (hφ : Continuous φ) :
    ContDiff ℝ 1 (fun t : ℝ ↦ ∫ x in (0 : ℝ)..t, φ x) := by
  let Φ : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..t, φ x
  have hderiv : ∀ t : ℝ, HasDerivAt Φ (φ t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hφ.intervalIntegrable 0 t)
      (hφ.stronglyMeasurableAtFilter volume (𝓝 t)) hφ.continuousAt
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hderiv t).differentiableAt, ?_⟩
  have heq : deriv Φ = φ := funext fun t ↦ (hderiv t).deriv
  rwa [heq]

/-- Continuous differentiability ($C^1$) of $(\ell, r) \mapsto \partial S_L / \partial \ell$
for the exponential kernel $g_0(z) = e^{-z}$ on the open half-plane $\{\ell < r\}$. -/
lemma contDiffOn_partialVoteShareLeft_exp (f : PositiveC1Density) {γ : ℝ} (hγ : 0 < γ) :
    ContDiffOn ℝ 1
      (fun p : ℝ × ℝ ↦ partialVoteShareLeft f.pdf (fun z ↦ Real.exp (-z)) γ p.1 p.2)
      {p : ℝ × ℝ | p.1 < p.2} := by
  let φ₁ : ℝ → ℝ := fun x ↦ f.pdf x * Real.exp (-x / γ)
  let φ₂ : ℝ → ℝ := fun x ↦ f.pdf x * Real.exp (x / γ)
  have hφ₁_cont : Continuous φ₁ :=
    f.continuous.mul (Real.continuous_exp.comp (continuous_id.neg.div_const γ))
  have hφ₂_cont : Continuous φ₂ :=
    f.continuous.mul (Real.continuous_exp.comp (continuous_id.div_const γ))
  let Φ₁ : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..t, φ₁ x
  let Φ₂ : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..t, φ₂ x
  have hΦ₁ : ContDiff ℝ 1 Φ₁ := contDiff_one_antideriv hφ₁_cont
  have hΦ₂ : ContDiff ℝ 1 Φ₂ := contDiff_one_antideriv hφ₂_cont
  let C₁ : ℝ := ∫ x in Iic (0 : ℝ), φ₂ x
  let smooth : ℝ × ℝ → ℝ := fun p ↦
    (1 / 2 : ℝ) * f.pdf ((p.1 + p.2) / 2) * Real.exp (-(p.2 - p.1) / (2 * γ)) +
      γ⁻¹ * (Real.exp (p.1 / γ) * (Φ₁ ((p.1 + p.2) / 2) - Φ₁ p.1) -
        Real.exp (-p.1 / γ) * (C₁ + Φ₂ p.1))
  have hsmooth : ContDiff ℝ 1 smooth := by
    have hmid : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (p.1 + p.2) / 2) :=
      (contDiff_fst.add contDiff_snd).div_const 2
    have h1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦
        (1 / 2 : ℝ) * f.pdf ((p.1 + p.2) / 2) * Real.exp (-(p.2 - p.1) / (2 * γ))) :=
      (contDiff_const.mul (f.contDiff.comp hmid)).mul
        (Real.contDiff_exp.comp (((contDiff_snd.sub contDiff_fst).neg).div_const (2 * γ)))
    have h2 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦
        Real.exp (p.1 / γ) * (Φ₁ ((p.1 + p.2) / 2) - Φ₁ p.1)) :=
      (Real.contDiff_exp.comp (contDiff_fst.div_const γ)).mul
        ((hΦ₁.comp hmid).sub (hΦ₁.comp contDiff_fst))
    have h3 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦
        Real.exp (-p.1 / γ) * (C₁ + Φ₂ p.1)) :=
      (Real.contDiff_exp.comp (contDiff_fst.neg.div_const γ)).mul
        (contDiff_const.add (hΦ₂.comp contDiff_fst))
    exact h1.add (contDiff_const.mul (h2.sub h3))
  refine hsmooth.contDiffOn.congr fun p hp ↦ ?_
  have hlt : p.1 < p.2 := hp
  have hpm : p.1 ≤ (p.1 + p.2) / 2 := by linarith
  rw [partialVoteShareLeft_exp_eq_ibp f hγ hlt.le]
  have hint_seg : ∫ x in Icc p.1 ((p.1 + p.2) / 2), f.pdf x * Real.exp (-(x - p.1) / γ) =
      Real.exp (p.1 / γ) * (Φ₁ ((p.1 + p.2) / 2) - Φ₁ p.1) := by
    have hfactor :
        ∫ x in Icc p.1 ((p.1 + p.2) / 2), f.pdf x * Real.exp (-(x - p.1) / γ) =
          Real.exp (p.1 / γ) * ∫ x in p.1..((p.1 + p.2) / 2), φ₁ x := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hpm,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp only [φ₁]
      rw [show -(x - p.1) / γ = p.1 / γ + -x / γ by ring, Real.exp_add]
      ring
    rw [hfactor]
    have hsub := intervalIntegral.integral_interval_sub_left
      (hφ₁_cont.intervalIntegrable (μ := volume) 0 ((p.1 + p.2) / 2))
      (hφ₁_cont.intervalIntegrable (μ := volume) 0 p.1)
    change Real.exp (p.1 / γ) * ∫ x in p.1..((p.1 + p.2) / 2), φ₁ x =
      Real.exp (p.1 / γ) * (Φ₁ ((p.1 + p.2) / 2) - Φ₁ p.1)
    rw [← hsub]
  have hint_iic : ∫ x in Iic p.1, f.pdf x * Real.exp ((x - p.1) / γ) =
      Real.exp (-p.1 / γ) * (C₁ + Φ₂ p.1) := by
    have hfactor : ∫ x in Iic p.1, f.pdf x * Real.exp ((x - p.1) / γ) =
        Real.exp (-p.1 / γ) * ∫ x in Iic p.1, φ₂ x := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Iic fun x _ ↦ ?_
      simp only [φ₂]
      rw [show (x - p.1) / γ = -p.1 / γ + x / γ by ring, Real.exp_add]
      ring
    have hi0 : IntegrableOn φ₂ (Iic 0) volume :=
      integrableOn_mul_exp_div_Iic f.continuous f.bounded hγ 0
    have hi1 : IntegrableOn φ₂ (Iic p.1) volume :=
      integrableOn_mul_exp_div_Iic f.continuous f.bounded hγ p.1
    have hsplit := intervalIntegral.integral_Iic_sub_Iic hi0 hi1
    rw [hfactor]
    congr 1
    linarith [hsplit]
  dsimp only [smooth]
  rw [hint_seg, hint_iic]

/-- Continuous differentiability ($C^1$) of $(\ell, r) \mapsto \partial S_R / \partial r$
for the exponential kernel $g_0(z) = e^{-z}$ on the open half-plane $\{\ell < r\}$. -/
lemma contDiffOn_partialVoteShareRight_exp (f : PositiveC1Density) {γ : ℝ} (hγ : 0 < γ) :
    ContDiffOn ℝ 1
      (fun p : ℝ × ℝ ↦ partialVoteShareRight f.pdf (fun z ↦ Real.exp (-z)) γ p.1 p.2)
      {p : ℝ × ℝ | p.1 < p.2} := by
  let φ₁ : ℝ → ℝ := fun x ↦ f.pdf x * Real.exp (-x / γ)
  let φ₂ : ℝ → ℝ := fun x ↦ f.pdf x * Real.exp (x / γ)
  have hφ₁_cont : Continuous φ₁ :=
    f.continuous.mul (Real.continuous_exp.comp (continuous_id.neg.div_const γ))
  have hφ₂_cont : Continuous φ₂ :=
    f.continuous.mul (Real.continuous_exp.comp (continuous_id.div_const γ))
  let Φ₁ : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..t, φ₁ x
  let Φ₂ : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..t, φ₂ x
  have hΦ₁ : ContDiff ℝ 1 Φ₁ := contDiff_one_antideriv hφ₁_cont
  have hΦ₂ : ContDiff ℝ 1 Φ₂ := contDiff_one_antideriv hφ₂_cont
  let C₂ : ℝ := ∫ x in Ici (0 : ℝ), φ₁ x
  let smooth : ℝ × ℝ → ℝ := fun p ↦
    -(1 / 2 : ℝ) * f.pdf ((p.1 + p.2) / 2) * Real.exp (-(p.2 - p.1) / (2 * γ)) +
      γ⁻¹ * (Real.exp (p.2 / γ) * (C₂ - Φ₁ p.2) -
        Real.exp (-p.2 / γ) * (Φ₂ p.2 - Φ₂ ((p.1 + p.2) / 2)))
  have hsmooth : ContDiff ℝ 1 smooth := by
    have hmid : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (p.1 + p.2) / 2) :=
      (contDiff_fst.add contDiff_snd).div_const 2
    have h1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦
        -(1 / 2 : ℝ) * f.pdf ((p.1 + p.2) / 2) * Real.exp (-(p.2 - p.1) / (2 * γ))) :=
      (contDiff_const.mul (f.contDiff.comp hmid)).mul
        (Real.contDiff_exp.comp (((contDiff_snd.sub contDiff_fst).neg).div_const (2 * γ)))
    have h2 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ Real.exp (p.2 / γ) * (C₂ - Φ₁ p.2)) :=
      (Real.contDiff_exp.comp (contDiff_snd.div_const γ)).mul
        (contDiff_const.sub (hΦ₁.comp contDiff_snd))
    have h3 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦
        Real.exp (-p.2 / γ) * (Φ₂ p.2 - Φ₂ ((p.1 + p.2) / 2))) :=
      (Real.contDiff_exp.comp (contDiff_snd.neg.div_const γ)).mul
        ((hΦ₂.comp contDiff_snd).sub (hΦ₂.comp hmid))
    exact h1.add (contDiff_const.mul (h2.sub h3))
  refine hsmooth.contDiffOn.congr fun p hp ↦ ?_
  have hlt : p.1 < p.2 := hp
  have hmp : (p.1 + p.2) / 2 ≤ p.2 := by linarith
  rw [partialVoteShareRight_exp_eq_ibp f hγ hlt.le]
  have hint_ici : ∫ x in Ici p.2, f.pdf x * Real.exp (-(x - p.2) / γ) =
      Real.exp (p.2 / γ) * (C₂ - Φ₁ p.2) := by
    have hfactor : ∫ x in Ici p.2, f.pdf x * Real.exp (-(x - p.2) / γ) =
        Real.exp (p.2 / γ) * ∫ x in Ici p.2, φ₁ x := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ici fun x _ ↦ ?_
      simp only [φ₁]
      rw [show -(x - p.2) / γ = p.2 / γ + -x / γ by ring, Real.exp_add]
      ring
    have hi0 : IntegrableOn φ₁ (Ici 0) volume :=
      integrableOn_mul_exp_neg_div_Ici f.continuous f.bounded hγ 0
    have hi2 : IntegrableOn φ₁ (Ici p.2) volume :=
      integrableOn_mul_exp_neg_div_Ici f.continuous f.bounded hγ p.2
    have hsplit := intervalIntegral.integral_Ici_sub_Ici' hi0 hi2
    rw [hfactor]
    congr 1
    linarith [hsplit]
  have hint_seg : ∫ x in Icc ((p.1 + p.2) / 2) p.2, f.pdf x * Real.exp ((x - p.2) / γ) =
      Real.exp (-p.2 / γ) * (Φ₂ p.2 - Φ₂ ((p.1 + p.2) / 2)) := by
    have hfactor :
        ∫ x in Icc ((p.1 + p.2) / 2) p.2, f.pdf x * Real.exp ((x - p.2) / γ) =
          Real.exp (-p.2 / γ) * ∫ x in ((p.1 + p.2) / 2)..p.2, φ₂ x := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hmp,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp only [φ₂]
      rw [show (x - p.2) / γ = -p.2 / γ + x / γ by ring, Real.exp_add]
      ring
    rw [hfactor]
    have hsub := intervalIntegral.integral_interval_sub_left
      (hφ₂_cont.intervalIntegrable (μ := volume) 0 p.2)
      (hφ₂_cont.intervalIntegrable (μ := volume) 0 ((p.1 + p.2) / 2))
    change Real.exp (-p.2 / γ) * ∫ x in ((p.1 + p.2) / 2)..p.2, φ₂ x =
      Real.exp (-p.2 / γ) * (Φ₂ p.2 - Φ₂ ((p.1 + p.2) / 2))
    rw [← hsub]
  dsimp only [smooth]
  rw [hint_ici, hint_seg]

/-- Continuous differentiability ($C^1$) of $\ell \mapsto \partial S_L / \partial \ell$
for the exponential kernel $g_0(z) = e^{-z}$ on $(-\infty, r)$ for fixed $r$. -/
lemma contDiffOn_partialVoteShareLeft_exp_left (f : PositiveC1Density) {γ : ℝ} (hγ : 0 < γ)
    (r : ℝ) :
    ContDiffOn ℝ 1
      (fun ℓ : ℝ ↦ partialVoteShareLeft f.pdf (fun z ↦ Real.exp (-z)) γ ℓ r)
      (Iio r) :=
  (contDiffOn_partialVoteShareLeft_exp f hγ).comp
    (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hℓ ↦ hℓ

/-- Continuous differentiability ($C^1$) of $r \mapsto \partial S_R / \partial r$
for the exponential kernel $g_0(z) = e^{-z}$ on $(\ell, \infty)$ for fixed $\ell$. -/
lemma contDiffOn_partialVoteShareRight_exp_right (f : PositiveC1Density) {γ : ℝ} (hγ : 0 < γ)
    (ℓ : ℝ) :
    ContDiffOn ℝ 1
      (fun r : ℝ ↦ partialVoteShareRight f.pdf (fun z ↦ Real.exp (-z)) γ ℓ r)
      (Ioi ℓ) :=
  (contDiffOn_partialVoteShareRight_exp f hγ).comp
    (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hr ↦ hr

end Papers.arxiv_2302_07993
