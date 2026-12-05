module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Winfried Lohmiller, Philipp Gassert,
   Jean-Jacques Slotine, "MinMax Networks", arXiv:2306.09253 (v1),
   https://arxiv.org/abs/2306.09253v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_09253.TangentContraction
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Discrete-Time Constrained Contraction Theory

This module formalizes metric-orthogonal constrained discrete-time updates and global exponential
contraction (Theorem 1) from Section 2 of
Lohmiller, Gassert, and Slotine, "MinMax Networks" (`arXiv:2306.09253v1`), building on
`Papers.arxiv_2306_09253.TangentContraction` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2306_09253.IsMetricConstrainedStep`, `isMetricConstrainedStep_iff`,
  `isMetricConstrainedStep_one_iff`, `isMetricConstrainedStep_of_diagonal_isotropic`,
  `isMetricConstrainedStep_inner_sub_nonneg`, and `isMetricConstrainedStep_metric_norm_sub_le`.
- `Papers.arxiv_2306_09253.f_sub_metric_norm_le` and
  `Papers.arxiv_2306_09253.norm_sub_le_of_tangent_upper_contracting`.
- `Papers.arxiv_2306_09253.discrete_constrained_contraction_metric_of_step_rates`,
  `discrete_constrained_contraction_metric`, `discrete_constrained_contraction_metric_tendsto_zero`,
  `discrete_constrained_contraction`, `discrete_constrained_contraction_tendsto_zero`,
  `discrete_constrained_contraction_of_opNorm_le`, and
  `discrete_unconstrained_metric_lower_bound`.

## Formalization notes

- Counterexamples showing the necessity of metric-orthogonal steps for non-isotropic metrics,
  the failure of global geodesic contraction for state-dependent metrics, and the failure of
  Theorem 1's lower bound $\sigma_{\min}^k$ under active constraints are collected in
  `Papers.arxiv_2306_09253.ContractionCounterexamples`.
-/

public section

namespace Papers.arxiv_2306_09253

open scoped RealInnerProductSpace Matrix

section ConstrainedMetricContraction

variable {ι κ : Type*}

/-- Metric-orthogonal constrained discrete-time transition in metric ${\bf M}^{i+1}$:
${\bf x}^{i+1} = {\bf f}({\bf x}^i, i) + \sum_{l \in \mathcal{A}} \lambda_l ({\bf M}^{i+1})^{-1}
{\bf g}_l(i+1)$ with feasibility, active-set equality, and $\lambda_l \le 0$. -/
def IsMetricConstrainedStep [Fintype ι] [DecidableEq ι] [Fintype κ]
    (M : ℕ → Matrix ι ι ℝ) (f : EuclideanSpace ℝ ι → ℕ → EuclideanSpace ℝ ι)
    (g : ℕ → κ → EuclideanSpace ℝ ι) (h : ℕ → κ → ℝ)
    (i : ℕ) (x xNext : EuclideanSpace ℝ ι) (A : Finset κ) (lam : κ → ℝ) : Prop :=
  xNext = f x i + ∑ l ∈ A, lam l • Matrix.toEuclideanLin (M (i + 1))⁻¹ (g (i + 1) l) ∧
  IsFeasibleState g h (i + 1) xNext ∧
  (∀ l ∈ A, l ∈ activeConstraints g h (i + 1) xNext) ∧
  (∀ l ∈ A, lam l ≤ 0) ∧
  (∀ l ∉ A, lam l = 0)

@[simp]
theorem isMetricConstrainedStep_iff [Fintype ι] [DecidableEq ι] [Fintype κ]
    (M : ℕ → Matrix ι ι ℝ) (f : EuclideanSpace ℝ ι → ℕ → EuclideanSpace ℝ ι)
    (g : ℕ → κ → EuclideanSpace ℝ ι) (h : ℕ → κ → ℝ)
    (i : ℕ) (x xNext : EuclideanSpace ℝ ι) (A : Finset κ) (lam : κ → ℝ) :
    IsMetricConstrainedStep M f g h i x xNext A lam ↔
      xNext = f x i + ∑ l ∈ A, lam l • Matrix.toEuclideanLin (M (i + 1))⁻¹ (g (i + 1) l) ∧
      IsFeasibleState g h (i + 1) xNext ∧
      (∀ l ∈ A, l ∈ activeConstraints g h (i + 1) xNext) ∧
      (∀ l ∈ A, lam l ≤ 0) ∧
      (∀ l ∉ A, lam l = 0) :=
  Iff.rfl

/-- For ${\bf M} = {\bf I}$, `IsMetricConstrainedStep` coincides with `IsConstrainedStep`. -/
theorem isMetricConstrainedStep_one_iff [Fintype ι] [DecidableEq ι] [Fintype κ]
    (f : EuclideanSpace ℝ ι → ℕ → EuclideanSpace ℝ ι) (g : ℕ → κ → EuclideanSpace ℝ ι)
    (h : ℕ → κ → ℝ) (i : ℕ) (x xNext : EuclideanSpace ℝ ι) (A : Finset κ) (lam : κ → ℝ) :
    IsMetricConstrainedStep (fun _ ↦ 1) f g h i x xNext A lam ↔
      IsConstrainedStep f g h i x xNext A lam := by
  have h1 : (1 : Matrix ι ι ℝ)⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.one_mul 1)
  simp [h1, Matrix.toLpLin_one]

/-- Isotropic metric bridge: when ${\bf M}^{i+1} = c {\bf I}$ with $c > 0$, any Euclidean
`IsConstrainedStep` is an `IsMetricConstrainedStep` with multipliers rescaled by `c`. -/
theorem isMetricConstrainedStep_of_diagonal_isotropic [Fintype ι] [DecidableEq ι] [Fintype κ]
    {M : ℕ → Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → ℕ → EuclideanSpace ℝ ι}
    {g : ℕ → κ → EuclideanSpace ℝ ι} {h : ℕ → κ → ℝ}
    {i : ℕ} {x xNext : EuclideanSpace ℝ ι} {A : Finset κ} {lam : κ → ℝ}
    {c : ℝ} (hc : 0 < c) (hM : M (i + 1) = c • (1 : Matrix ι ι ℝ))
    (hstep : IsConstrainedStep f g h i x xNext A lam) :
    IsMetricConstrainedStep M f g h i x xNext A (fun l ↦ c * lam l) := by
  rcases (isConstrainedStep_iff f g h i x xNext A lam).mp hstep with
    ⟨hxNext, hfeas, hact, hlam, hzero⟩
  have hinv : (M (i + 1))⁻¹ = c⁻¹ • (1 : Matrix ι ι ℝ) := by
    rw [hM]; refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc.ne', one_smul,
      Matrix.one_mul]
  refine ⟨?_, hfeas, hact, fun l hl ↦ mul_nonpos_of_nonneg_of_nonpos hc.le (hlam l hl),
    fun l hl ↦ by simp [hzero l hl]⟩
  rw [hxNext, hinv]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hterm : (c * lam l) •
      Matrix.toEuclideanLin (c⁻¹ • (1 : Matrix ι ι ℝ)) (g (i + 1) l) = lam l • g (i + 1) l := by
    rw [map_smul, LinearMap.smul_apply, Matrix.toLpLin_one, LinearMap.id_apply, smul_smul,
      mul_right_comm c (lam l) c⁻¹, mul_inv_cancel₀ hc.ne', one_mul]
  exact hterm.symm

/-- Metric variational inequality for `IsMetricConstrainedStep` when ${\bf M}^{i+1} \succ 0$. -/
theorem isMetricConstrainedStep_inner_sub_nonneg [Fintype ι] [DecidableEq ι] [Fintype κ]
    {M : ℕ → Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → ℕ → EuclideanSpace ℝ ι}
    {g : ℕ → κ → EuclideanSpace ℝ ι} {h : ℕ → κ → ℝ}
    {i : ℕ} {x xNext z : EuclideanSpace ℝ ι} {A : Finset κ} {lam : κ → ℝ}
    (hM_pd : (M (i + 1)).PosDef) (hstep : IsMetricConstrainedStep M f g h i x xNext A lam)
    (hz : IsFeasibleState g h (i + 1) z) :
    0 ≤ ⟪Matrix.toEuclideanLin (M (i + 1)) (xNext - f x i), z - xNext⟫ := by
  rcases hstep with ⟨hxNext, _, hact, hlam, _⟩
  have hdiff : xNext - f x i =
      ∑ l ∈ A, lam l • Matrix.toEuclideanLin (M (i + 1))⁻¹ (g (i + 1) l) :=
    sub_eq_of_eq_add (hxNext.trans (add_comm _ _))
  have hM_mul : M (i + 1) * (M (i + 1))⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM_pd.det_pos.ne')
  have hlin_inv : ∀ v : EuclideanSpace ℝ ι,
      Matrix.toEuclideanLin (M (i + 1)) (Matrix.toEuclideanLin (M (i + 1))⁻¹ v) = v := fun v ↦ by
    have h0 := LinearMap.congr_fun (Matrix.toLpLin_mul 2 2 2 (M (i + 1)) (M (i + 1))⁻¹) v
    rw [hM_mul, Matrix.toLpLin_one, LinearMap.id_apply] at h0; exact h0.symm
  rw [hdiff, map_sum, sum_inner]
  refine Finset.sum_nonneg fun l hl ↦ ?_
  rw [map_smul, hlin_inv, inner_smul_left, RCLike.conj_to_real]
  have hact_l : ⟪g (i + 1) l, xNext⟫ + h (i + 1) l = 0 := by
    simpa [mem_activeConstraints_iff] using hact l hl
  have hz_l : ⟪g (i + 1) l, z⟫ + h (i + 1) l ≤ 0 := (isFeasibleState_iff g h (i + 1) z).mp hz l
  exact mul_nonneg_of_nonpos_of_nonpos (hlam l hl) (by rw [inner_sub_right]; linarith)

/-- Firm non-expansiveness in the ${\bf M}^{i+1}$-norm for `IsMetricConstrainedStep`. -/
theorem isMetricConstrainedStep_metric_norm_sub_le [Fintype ι] [DecidableEq ι] [Fintype κ]
    {M : ℕ → Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → ℕ → EuclideanSpace ℝ ι}
    {g : ℕ → κ → EuclideanSpace ℝ ι} {h : ℕ → κ → ℝ}
    {i : ℕ} {x₁ x₂ x₁Next x₂Next : EuclideanSpace ℝ ι} {A₁ A₂ : Finset κ} {lam₁ lam₂ : κ → ℝ}
    (hM_pd : (M (i + 1)).PosDef)
    (hstep₁ : IsMetricConstrainedStep M f g h i x₁ x₁Next A₁ lam₁)
    (hstep₂ : IsMetricConstrainedStep M f g h i x₂ x₂Next A₂ lam₂) :
    Real.sqrt ⟪x₁Next - x₂Next, Matrix.toEuclideanLin (M (i + 1)) (x₁Next - x₂Next)⟫ ≤
      Real.sqrt ⟪f x₁ i - f x₂ i, Matrix.toEuclideanLin (M (i + 1)) (f x₁ i - f x₂ i)⟫ := by
  have hpsd := hM_pd.posSemidef
  have h1 := isMetricConstrainedStep_inner_sub_nonneg hM_pd hstep₁ hstep₂.2.1
  have h2 := isMetricConstrainedStep_inner_sub_nonneg hM_pd hstep₂ hstep₁.2.1
  have hquad : ⟪x₁Next - x₂Next, Matrix.toEuclideanLin (M (i + 1)) (x₁Next - x₂Next)⟫ ≤
      ⟪f x₁ i - f x₂ i, Matrix.toEuclideanLin (M (i + 1)) (x₁Next - x₂Next)⟫ := by
    rw [real_inner_comm] at h1 h2
    rw [posSemidef_inner_symm hpsd] at h1 h2
    rw [← neg_sub x₁Next x₂Next, map_neg, inner_neg_right] at h1
    have hdiff : 0 ≤ ⟪(f x₁ i - f x₂ i) - (x₁Next - x₂Next),
        Matrix.toEuclideanLin (M (i + 1)) (x₁Next - x₂Next)⟫ := by
      have heq : (f x₁ i - f x₂ i) - (x₁Next - x₂Next) =
          (x₂Next - f x₂ i) - (x₁Next - f x₁ i) := by abel
      rw [heq, inner_sub_left]
      linarith
    rw [inner_sub_left] at hdiff
    linarith
  have hcs := posSemidef_cauchy_schwarz hpsd (f x₁ i - f x₂ i) (x₁Next - x₂Next)
  set a := Real.sqrt ⟪x₁Next - x₂Next, Matrix.toEuclideanLin (M (i + 1)) (x₁Next - x₂Next)⟫
  set b := Real.sqrt ⟪f x₁ i - f x₂ i, Matrix.toEuclideanLin (M (i + 1)) (f x₁ i - f x₂ i)⟫
  have ha_sq := Real.sq_sqrt (posSemidef_inner_nonneg hpsd (x₁Next - x₂Next))
  have hb_sq := Real.sq_sqrt (posSemidef_inner_nonneg hpsd (f x₁ i - f x₂ i))
  by_cases ha0 : a = 0
  · rw [ha0]; exact Real.sqrt_nonneg _
  · have ha_pos : 0 < a := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm ha0)
    have hsq : a ^ 4 ≤ (b * a) ^ 2 := by
      calc a ^ 4 = (a ^ 2) ^ 2 := by ring
        _ ≤ ⟪f x₁ i - f x₂ i, Matrix.toEuclideanLin (M (i + 1)) (x₁Next - x₂Next)⟫ ^ 2 := by
          rw [ha_sq]; nlinarith [posSemidef_inner_nonneg hpsd (x₁Next - x₂Next)]
        _ ≤ b ^ 2 * a ^ 2 := by rw [hb_sq, ha_sq]; exact hcs
        _ = (b * a) ^ 2 := by ring
    have hb_nn : 0 ≤ b := Real.sqrt_nonneg _
    have ha2_le : a ^ 2 ≤ b * a := by
      nlinarith [sq_nonneg a, mul_nonneg hb_nn ha_pos.le]
    nlinarith

private lemma segment_mem_feasibleSet_and_diff_mem_activeTangent [Fintype ι] [Fintype κ]
    {g : ℕ → κ → EuclideanSpace ℝ ι} {h : ℕ → κ → ℝ} {i : ℕ} {x₁ x₂ : EuclideanSpace ℝ ι}
    (hx₁ : IsFeasibleState g h i x₁) (hx₂ : IsFeasibleState g h i x₂) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) :
    IsFeasibleState g h i ((1 - s) • x₁ + s • x₂) ∧
    (x₂ - x₁) ∈ activeTangentSubspace g i (activeConstraints g h i ((1 - s) • x₁ + s • x₂)) := by
  refine ⟨(mem_feasibleSet_iff g h i).mp (convex_feasibleSet g h i
    ((mem_feasibleSet_iff g h i).mpr hx₁) ((mem_feasibleSet_iff g h i).mpr hx₂)
    (sub_nonneg.mpr hs1.le) hs0.le (by ring)),
    (mem_activeTangentSubspace_iff g i _ (x₂ - x₁)).mpr fun l hl ↦ ?_⟩
  rw [mem_activeConstraints_iff, linearConstraintVal_apply, inner_add_right,
    inner_smul_right, inner_smul_right] at hl
  have hexp : (1 - s) * (⟪g i l, x₁⟫ + h i l) + s * (⟪g i l, x₂⟫ + h i l) = 0 := by linarith
  have ht1 := mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hs1).le
    ((isFeasibleState_iff g h i x₁).mp hx₁ l)
  have ht2 := mul_nonpos_of_nonneg_of_nonpos hs0.le ((isFeasibleState_iff g h i x₂).mp hx₂ l)
  have hz1 : ⟪g i l, x₁⟫ + h i l = 0 := by nlinarith
  have hz2 : ⟪g i l, x₂⟫ + h i l = 0 := by nlinarith
  rw [inner_sub_right]; linarith

/-- One-step metric contraction bound for the unconstrained update ${\bf f}(\cdot, i)$ over the
convex feasible set when the Fréchet derivative satisfies `IsTangentMetricUpperContracting` at
every feasible point along the connecting segment. -/
theorem f_sub_metric_norm_le [Fintype ι] [DecidableEq ι] [Fintype κ]
    {M : ℕ → Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → ℕ → EuclideanSpace ℝ ι}
    {g : ℕ → κ → EuclideanSpace ℝ ι} {h : ℕ → κ → ℝ} {i : ℕ} {σMax : ℝ} (hσ : 0 ≤ σMax)
    (hM_next : (M (i + 1)).PosSemidef) (hM_curr : (M i).PosSemidef)
    (hf_diff : ∀ z : EuclideanSpace ℝ ι,
      IsFeasibleState g h i z → DifferentiableAt ℝ (fun w ↦ f w i) z)
    (hJ : ∀ z : EuclideanSpace ℝ ι, IsFeasibleState g h i z →
      IsTangentMetricUpperContracting g M (fderiv ℝ (fun w ↦ f w i) z)
        i (activeConstraints g h i z) σMax)
    {x₁ x₂ : EuclideanSpace ℝ ι} (hx₁ : IsFeasibleState g h i x₁)
    (hx₂ : IsFeasibleState g h i x₂) :
    Real.sqrt ⟪f x₂ i - f x₁ i, Matrix.toEuclideanLin (M (i + 1)) (f x₂ i - f x₁ i)⟫ ≤
      σMax * Real.sqrt ⟪x₂ - x₁, Matrix.toEuclideanLin (M i) (x₂ - x₁)⟫ := by
  let w := f x₂ i - f x₁ i
  set r := Real.sqrt ⟪w, Matrix.toEuclideanLin (M (i + 1)) w⟫
  by_cases hr0 : r = 0
  · rw [hr0]; exact mul_nonneg hσ (Real.sqrt_nonneg _)
  · have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr0)
    let γ : ℝ → EuclideanSpace ℝ ι := fun s ↦ (1 - s) • x₁ + s • x₂
    let L : EuclideanSpace ℝ ι →L[ℝ] ℝ :=
      (innerSL ℝ w).comp (Matrix.toEuclideanLin (M (i + 1))).toContinuousLinearMap
    let ψ : ℝ → ℝ := fun s ↦ L (f (γ s) i)
    have hγ_feas : ∀ s ∈ Set.Icc (0 : ℝ) 1, IsFeasibleState g h i (γ s) := fun s hs ↦
      (mem_feasibleSet_iff g h i).mp (convex_feasibleSet g h i
        ((mem_feasibleSet_iff g h i).mpr hx₁) ((mem_feasibleSet_iff g h i).mpr hx₂)
        (sub_nonneg.mpr hs.2) hs.1 (by ring))
    have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (x₂ - x₁) s := fun s ↦ by
      have h1 := ((hasDerivAt_id s).const_sub (1 : ℝ)).smul_const x₁
      have h2 := (hasDerivAt_id s).smul_const x₂
      have hadd := h1.add h2
      have hfn : ((fun y ↦ (1 - id y) • x₁) + fun y ↦ id y • x₂) = γ := rfl
      have hder : (-1 : ℝ) • x₁ + (1 : ℝ) • x₂ = x₂ - x₁ := by
        rw [neg_smul, one_smul, one_smul, neg_add_eq_sub]
      rwa [hfn, hder] at hadd
    have hψ_cont : ContinuousOn ψ (Set.Icc (0 : ℝ) 1) := fun s hs ↦
      ((L.continuous.continuousAt.comp (hf_diff (γ s) (hγ_feas s hs)).continuousAt).comp
        (hγ_deriv s).continuousAt).continuousWithinAt
    have hψ_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt ψ (L (fderiv ℝ (fun z ↦ f z i) (γ s) (x₂ - x₁))) s := fun s hs ↦
      L.hasFDerivAt.comp_hasDerivAt s
        ((hf_diff (γ s) (hγ_feas s ⟨hs.1.le, hs.2.le⟩)).hasFDerivAt.comp_hasDerivAt s
          (hγ_deriv s))
    obtain ⟨s, hs, hs_eq⟩ := exists_hasDerivAt_eq_slope ψ _ (by norm_num : (0 : ℝ) < 1)
      hψ_cont hψ_deriv
    have hr_sq : r ^ 2 = ⟪w, Matrix.toEuclideanLin (M (i + 1)) (fderiv ℝ (fun z ↦ f z i) (γ s)
        (x₂ - x₁))⟫ := by
      have hL_sub : ψ 1 - ψ 0 = L w := by simp [ψ, γ, w, map_sub]
      rw [sub_zero, div_one] at hs_eq
      rw [Real.sq_sqrt (posSemidef_inner_nonneg hM_next w)]
      change L w = _
      rw [← hL_sub, ← hs_eq]
      rfl
    obtain ⟨hs_feas, hs_tang⟩ :=
      segment_mem_feasibleSet_and_diff_mem_activeTangent hx₁ hx₂ hs.1 hs.2
    have htan := (isTangentMetricUpperContracting_iff ..).mp (hJ (γ s) hs_feas) (x₂ - x₁) hs_tang
    have hcs := posSemidef_cauchy_schwarz hM_next w (fderiv ℝ (fun z ↦ f z i) (γ s) (x₂ - x₁))
    have hr_mul : r ^ 4 ≤
      r ^ 2 * (σMax ^ 2 * ⟪x₂ - x₁, Matrix.toEuclideanLin (M i) (x₂ - x₁)⟫) := by
      calc r ^ 4 = (r ^ 2) ^ 2 := by ring
        _ ≤ ⟪w, Matrix.toEuclideanLin (M (i + 1)) w⟫ *
              ⟪fderiv ℝ (fun z ↦ f z i) (γ s) (x₂ - x₁), Matrix.toEuclideanLin (M (i + 1))
                (fderiv ℝ (fun z ↦ f z i) (γ s) (x₂ - x₁))⟫ := by rw [hr_sq]; exact hcs
        _ = r ^ 2 * ⟪fderiv ℝ (fun z ↦ f z i) (γ s) (x₂ - x₁), Matrix.toEuclideanLin (M (i + 1))
              (fderiv ℝ (fun z ↦ f z i) (γ s) (x₂ - x₁))⟫ := by
          rw [Real.sq_sqrt (posSemidef_inner_nonneg hM_next w)]
        _ ≤ r ^ 2 * (σMax ^ 2 * ⟪x₂ - x₁, Matrix.toEuclideanLin (M i) (x₂ - x₁)⟫) :=
          mul_le_mul_of_nonneg_left htan (sq_nonneg r)
    have hr_sq_pos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
    have hle_sq : r ^ 2 ≤
      (σMax * Real.sqrt ⟪x₂ - x₁, Matrix.toEuclideanLin (M i) (x₂ - x₁)⟫) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (posSemidef_inner_nonneg hM_curr (x₂ - x₁))]; nlinarith
    nlinarith [mul_nonneg hσ (Real.sqrt_nonneg ⟪x₂ - x₁, Matrix.toEuclideanLin (M i) (x₂ - x₁)⟫)]

/-- Euclidean one-step contraction bound for the unconstrained update ${\bf f}(\cdot, i)$ over
the feasible set under Euclidean tangent-space differential upper contraction. -/
theorem norm_sub_le_of_tangent_upper_contracting [Fintype ι] [DecidableEq ι] [Fintype κ]
    {f : EuclideanSpace ℝ ι → ℕ → EuclideanSpace ℝ ι}
    {g : ℕ → κ → EuclideanSpace ℝ ι} {h : ℕ → κ → ℝ} {i : ℕ} {σMax : ℝ} (hσ : 0 ≤ σMax)
    (hf_diff : ∀ z : EuclideanSpace ℝ ι,
      IsFeasibleState g h i z → DifferentiableAt ℝ (fun w ↦ f w i) z)
    (hJ : ∀ z : EuclideanSpace ℝ ι, IsFeasibleState g h i z →
      IsTangentMetricUpperContracting g (fun _ ↦ 1) (fderiv ℝ (fun w ↦ f w i) z)
        i (activeConstraints g h i z) σMax)
    {x₁ x₂ : EuclideanSpace ℝ ι} (hx₁ : IsFeasibleState g h i x₁)
    (hx₂ : IsFeasibleState g h i x₂) :
    ‖f x₂ i - f x₁ i‖ ≤ σMax * ‖x₂ - x₁‖ := by
  have hmetric := f_sub_metric_norm_le (M := fun _ ↦ (1 : Matrix ι ι ℝ)) hσ
    Matrix.PosDef.one.posSemidef Matrix.PosDef.one.posSemidef hf_diff hJ hx₁ hx₂
  have hnorm : ∀ v : EuclideanSpace ℝ ι,
      Real.sqrt ⟪v, Matrix.toEuclideanLin (1 : Matrix ι ι ℝ) v⟫ = ‖v‖ := fun v ↦ by
    rw [Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg v)]
  simpa only [hnorm] using hmetric

/-- Time-varying Riemannian/metric formulation of discrete-time constrained contraction: global
contraction of metric-constrained trajectories under positive-definite metrics ${\bf M}^i$ and
step-dependent tangent-space contraction rates $\sigma_{\max}(i) \ge 0$. -/
theorem discrete_constrained_contraction_metric_of_step_rates
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    {M : ℕ → Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → ℕ → EuclideanSpace ℝ ι}
    {g : ℕ → κ → EuclideanSpace ℝ ι} {h : ℕ → κ → ℝ}
    {σMax : ℕ → ℝ} (hσ : ∀ i : ℕ, 0 ≤ σMax i) (hM_pd : ∀ i : ℕ, (M i).PosDef)
    (hf_diff : ∀ i : ℕ, ∀ z : EuclideanSpace ℝ ι,
      IsFeasibleState g h i z → DifferentiableAt ℝ (fun w ↦ f w i) z)
    (hJ : ∀ i : ℕ, ∀ z : EuclideanSpace ℝ ι, IsFeasibleState g h i z →
      IsTangentMetricUpperContracting g M (fderiv ℝ (fun w ↦ f w i) z)
        i (activeConstraints g h i z) (σMax i))
    {x₁ x₂ : ℕ → EuclideanSpace ℝ ι}
    (hx₁₀ : IsFeasibleState g h 0 (x₁ 0)) (hx₂₀ : IsFeasibleState g h 0 (x₂ 0))
    (htraj₁ : ∀ i : ℕ, ∃ (A : Finset κ) (lam : κ → ℝ),
      IsMetricConstrainedStep M f g h i (x₁ i) (x₁ (i + 1)) A lam)
    (htraj₂ : ∀ i : ℕ, ∃ (A : Finset κ) (lam : κ → ℝ),
      IsMetricConstrainedStep M f g h i (x₂ i) (x₂ (i + 1)) A lam) :
    ∀ k : ℕ, Real.sqrt ⟪x₁ k - x₂ k, Matrix.toEuclideanLin (M k) (x₁ k - x₂ k)⟫ ≤
      (∏ r ∈ Finset.range k, σMax r) *
        Real.sqrt ⟪x₁ 0 - x₂ 0, Matrix.toEuclideanLin (M 0) (x₁ 0 - x₂ 0)⟫ := by
  have hfeas₁ : ∀ i : ℕ, IsFeasibleState g h i (x₁ i) := fun i ↦ by
    induction i with
    | zero => exact hx₁₀
    | succ i _ => rcases htraj₁ i with ⟨_, _, hs⟩; exact hs.2.1
  have hfeas₂ : ∀ i : ℕ, IsFeasibleState g h i (x₂ i) := fun i ↦ by
    induction i with
    | zero => exact hx₂₀
    | succ i _ => rcases htraj₂ i with ⟨_, _, hs⟩; exact hs.2.1
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rcases htraj₁ k with ⟨_, _, hstep₁⟩
    rcases htraj₂ k with ⟨_, _, hstep₂⟩
    have hstep_le := isMetricConstrainedStep_metric_norm_sub_le (hM_pd (k + 1)) hstep₁ hstep₂
    have hf_le := f_sub_metric_norm_le (hσ k) (hM_pd (k + 1)).posSemidef (hM_pd k).posSemidef
      (hf_diff k) (hJ k) (hfeas₂ k) (hfeas₁ k)
    calc Real.sqrt ⟪x₁ (k + 1) - x₂ (k + 1),
            Matrix.toEuclideanLin (M (k + 1)) (x₁ (k + 1) - x₂ (k + 1))⟫
        ≤ Real.sqrt ⟪f (x₁ k) k - f (x₂ k) k,
            Matrix.toEuclideanLin (M (k + 1)) (f (x₁ k) k - f (x₂ k) k)⟫ := hstep_le
      _ ≤ σMax k * Real.sqrt ⟪x₁ k - x₂ k, Matrix.toEuclideanLin (M k) (x₁ k - x₂ k)⟫ := hf_le
      _ ≤ σMax k * ((∏ r ∈ Finset.range k, σMax r) *
            Real.sqrt ⟪x₁ 0 - x₂ 0, Matrix.toEuclideanLin (M 0) (x₁ 0 - x₂ 0)⟫) :=
          mul_le_mul_of_nonneg_left ih (hσ k)
      _ = (∏ r ∈ Finset.range (k + 1), σMax r) *
            Real.sqrt ⟪x₁ 0 - x₂ 0, Matrix.toEuclideanLin (M 0) (x₁ 0 - x₂ 0)⟫ := by
          rw [Finset.prod_range_succ, mul_comm (∏ r ∈ Finset.range k, σMax r) (σMax k),
            mul_assoc]

/-- Riemannian/metric formulation of discrete-time constrained contraction: global exponential
contraction of metric-constrained trajectories under positive-definite metrics ${\bf M}^i$ and
tangent-space differential upper contraction `IsTangentMetricUpperContracting`. -/
theorem discrete_constrained_contraction_metric [Fintype ι] [DecidableEq ι] [Fintype κ]
    {M : ℕ → Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → ℕ → EuclideanSpace ℝ ι}
    {g : ℕ → κ → EuclideanSpace ℝ ι} {h : ℕ → κ → ℝ}
    {σMax : ℝ} (hσ : 0 ≤ σMax) (hM_pd : ∀ i : ℕ, (M i).PosDef)
    (hf_diff : ∀ i : ℕ, ∀ z : EuclideanSpace ℝ ι,
      IsFeasibleState g h i z → DifferentiableAt ℝ (fun w ↦ f w i) z)
    (hJ : ∀ i : ℕ, ∀ z : EuclideanSpace ℝ ι, IsFeasibleState g h i z →
      IsTangentMetricUpperContracting g M (fderiv ℝ (fun w ↦ f w i) z)
        i (activeConstraints g h i z) σMax)
    {x₁ x₂ : ℕ → EuclideanSpace ℝ ι}
    (hx₁₀ : IsFeasibleState g h 0 (x₁ 0)) (hx₂₀ : IsFeasibleState g h 0 (x₂ 0))
    (htraj₁ : ∀ i : ℕ, ∃ (A : Finset κ) (lam : κ → ℝ),
      IsMetricConstrainedStep M f g h i (x₁ i) (x₁ (i + 1)) A lam)
    (htraj₂ : ∀ i : ℕ, ∃ (A : Finset κ) (lam : κ → ℝ),
      IsMetricConstrainedStep M f g h i (x₂ i) (x₂ (i + 1)) A lam) :
    ∀ k : ℕ, Real.sqrt ⟪x₁ k - x₂ k, Matrix.toEuclideanLin (M k) (x₁ k - x₂ k)⟫ ≤
      σMax ^ k * Real.sqrt ⟪x₁ 0 - x₂ 0, Matrix.toEuclideanLin (M 0) (x₁ 0 - x₂ 0)⟫ := by
  have h := discrete_constrained_contraction_metric_of_step_rates (σMax := fun _ ↦ σMax)
    (fun _ ↦ hσ) hM_pd hf_diff hJ hx₁₀ hx₂₀ htraj₁ htraj₂
  intro k
  simpa only [Finset.prod_const, Finset.card_range] using h k

/-- Convergence to zero of the ${\bf M}^k$-distance between two metric-constrained trajectories
when `0 ≤ σMax < 1`. -/
theorem discrete_constrained_contraction_metric_tendsto_zero
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    {M : ℕ → Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → ℕ → EuclideanSpace ℝ ι}
    {g : ℕ → κ → EuclideanSpace ℝ ι} {h : ℕ → κ → ℝ}
    {σMax : ℝ} (hσ : 0 ≤ σMax) (hσ1 : σMax < 1) (hM_pd : ∀ i : ℕ, (M i).PosDef)
    (hf_diff : ∀ i : ℕ, ∀ z : EuclideanSpace ℝ ι,
      IsFeasibleState g h i z → DifferentiableAt ℝ (fun w ↦ f w i) z)
    (hJ : ∀ i : ℕ, ∀ z : EuclideanSpace ℝ ι, IsFeasibleState g h i z →
      IsTangentMetricUpperContracting g M (fderiv ℝ (fun w ↦ f w i) z)
        i (activeConstraints g h i z) σMax)
    {x₁ x₂ : ℕ → EuclideanSpace ℝ ι}
    (hx₁₀ : IsFeasibleState g h 0 (x₁ 0)) (hx₂₀ : IsFeasibleState g h 0 (x₂ 0))
    (htraj₁ : ∀ i : ℕ, ∃ (A : Finset κ) (lam : κ → ℝ),
      IsMetricConstrainedStep M f g h i (x₁ i) (x₁ (i + 1)) A lam)
    (htraj₂ : ∀ i : ℕ, ∃ (A : Finset κ) (lam : κ → ℝ),
      IsMetricConstrainedStep M f g h i (x₂ i) (x₂ (i + 1)) A lam) :
    Filter.Tendsto
      (fun k : ℕ ↦ Real.sqrt ⟪x₁ k - x₂ k, Matrix.toEuclideanLin (M k) (x₁ k - x₂ k)⟫)
      Filter.atTop (nhds 0) := by
  have hle := discrete_constrained_contraction_metric hσ hM_pd hf_diff hJ hx₁₀ hx₂₀ htraj₁ htraj₂
  have hpow : Filter.Tendsto
      (fun k : ℕ ↦
        σMax ^ k * Real.sqrt ⟪x₁ 0 - x₂ 0, Matrix.toEuclideanLin (M 0) (x₁ 0 - x₂ 0)⟫)
      Filter.atTop (nhds 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hσ hσ1).mul_const
        (Real.sqrt ⟪x₁ 0 - x₂ 0, Matrix.toEuclideanLin (M 0) (x₁ 0 - x₂ 0)⟫)
  exact squeeze_zero (fun _ ↦ Real.sqrt_nonneg _) hle hpow

/-- Euclidean global exponential contraction of discrete-time linearly inequality-constrained
trajectories under `IsTangentMetricUpperContracting`. -/
theorem discrete_constrained_contraction [Fintype ι] [DecidableEq ι] [Fintype κ]
    {f : EuclideanSpace ℝ ι → ℕ → EuclideanSpace ℝ ι}
    {g : ℕ → κ → EuclideanSpace ℝ ι} {h : ℕ → κ → ℝ}
    {σMax : ℝ} (hσ : 0 ≤ σMax)
    (hf_diff : ∀ i : ℕ, ∀ z : EuclideanSpace ℝ ι,
      IsFeasibleState g h i z → DifferentiableAt ℝ (fun w ↦ f w i) z)
    (hJ : ∀ i : ℕ, ∀ z : EuclideanSpace ℝ ι, IsFeasibleState g h i z →
      IsTangentMetricUpperContracting g (fun _ ↦ 1) (fderiv ℝ (fun w ↦ f w i) z)
        i (activeConstraints g h i z) σMax)
    {x₁ x₂ : ℕ → EuclideanSpace ℝ ι}
    (hx₁₀ : IsFeasibleState g h 0 (x₁ 0)) (hx₂₀ : IsFeasibleState g h 0 (x₂ 0))
    (htraj₁ : ∀ i : ℕ, ∃ (A : Finset κ) (lam : κ → ℝ),
      IsConstrainedStep f g h i (x₁ i) (x₁ (i + 1)) A lam)
    (htraj₂ : ∀ i : ℕ, ∃ (A : Finset κ) (lam : κ → ℝ),
      IsConstrainedStep f g h i (x₂ i) (x₂ (i + 1)) A lam) :
    ∀ k : ℕ, ‖x₁ k - x₂ k‖ ≤ σMax ^ k * ‖x₁ 0 - x₂ 0‖ := by
  have hmetric := discrete_constrained_contraction_metric (M := fun _ ↦ (1 : Matrix ι ι ℝ)) hσ
    (fun _ ↦ Matrix.PosDef.one) hf_diff hJ hx₁₀ hx₂₀
    (fun i ↦ let ⟨A, lam, hs⟩ := htraj₁ i
      ⟨A, lam, (isMetricConstrainedStep_one_iff f g h i _ _ A lam).mpr hs⟩)
    (fun i ↦ let ⟨A, lam, hs⟩ := htraj₂ i
      ⟨A, lam, (isMetricConstrainedStep_one_iff f g h i _ _ A lam).mpr hs⟩)
  have hnorm : ∀ v : EuclideanSpace ℝ ι,
      Real.sqrt ⟪v, Matrix.toEuclideanLin (1 : Matrix ι ι ℝ) v⟫ = ‖v‖ := fun v ↦ by
    rw [Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg v)]
  intro k; simpa only [hnorm] using hmetric k

/-- Convergence to zero of the Euclidean distance between two constrained trajectories when
`0 ≤ σMax < 1`. -/
theorem discrete_constrained_contraction_tendsto_zero [Fintype ι] [DecidableEq ι] [Fintype κ]
    {f : EuclideanSpace ℝ ι → ℕ → EuclideanSpace ℝ ι}
    {g : ℕ → κ → EuclideanSpace ℝ ι} {h : ℕ → κ → ℝ}
    {σMax : ℝ} (hσ : 0 ≤ σMax) (hσ1 : σMax < 1)
    (hf_diff : ∀ i : ℕ, ∀ z : EuclideanSpace ℝ ι,
      IsFeasibleState g h i z → DifferentiableAt ℝ (fun w ↦ f w i) z)
    (hJ : ∀ i : ℕ, ∀ z : EuclideanSpace ℝ ι, IsFeasibleState g h i z →
      IsTangentMetricUpperContracting g (fun _ ↦ 1) (fderiv ℝ (fun w ↦ f w i) z)
        i (activeConstraints g h i z) σMax)
    {x₁ x₂ : ℕ → EuclideanSpace ℝ ι}
    (hx₁₀ : IsFeasibleState g h 0 (x₁ 0)) (hx₂₀ : IsFeasibleState g h 0 (x₂ 0))
    (htraj₁ : ∀ i : ℕ, ∃ (A : Finset κ) (lam : κ → ℝ),
      IsConstrainedStep f g h i (x₁ i) (x₁ (i + 1)) A lam)
    (htraj₂ : ∀ i : ℕ, ∃ (A : Finset κ) (lam : κ → ℝ),
      IsConstrainedStep f g h i (x₂ i) (x₂ (i + 1)) A lam) :
    Filter.Tendsto (fun k : ℕ ↦ ‖x₁ k - x₂ k‖) Filter.atTop (nhds 0) := by
  have hle := discrete_constrained_contraction hσ hf_diff hJ hx₁₀ hx₂₀ htraj₁ htraj₂
  have hpow : Filter.Tendsto (fun k : ℕ ↦ σMax ^ k * ‖x₁ 0 - x₂ 0‖) Filter.atTop (nhds 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hσ hσ1).mul_const ‖x₁ 0 - x₂ 0‖
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hle hpow

/-- Convenience corollary of `discrete_constrained_contraction` under a full-space operator-norm
bound on the Fréchet derivative over `feasibleSet`. -/
theorem discrete_constrained_contraction_of_opNorm_le [Fintype ι] [Fintype κ]
    {f : EuclideanSpace ℝ ι → ℕ → EuclideanSpace ℝ ι}
    {g : ℕ → κ → EuclideanSpace ℝ ι} {h : ℕ → κ → ℝ} {σMax : ℝ} (hσ : 0 ≤ σMax)
    (hf_diff : ∀ i : ℕ, ∀ x : EuclideanSpace ℝ ι,
      IsFeasibleState g h i x → DifferentiableAt ℝ (fun z ↦ f z i) x)
    (hf_bound : ∀ i : ℕ, ∀ x : EuclideanSpace ℝ ι,
      IsFeasibleState g h i x → ‖fderiv ℝ (fun z ↦ f z i) x‖ ≤ σMax)
    {x₁ x₂ : ℕ → EuclideanSpace ℝ ι}
    (hx₁₀ : IsFeasibleState g h 0 (x₁ 0)) (hx₂₀ : IsFeasibleState g h 0 (x₂ 0))
    (htraj₁ : ∀ i : ℕ, ∃ (A : Finset κ) (lam : κ → ℝ),
      IsConstrainedStep f g h i (x₁ i) (x₁ (i + 1)) A lam)
    (htraj₂ : ∀ i : ℕ, ∃ (A : Finset κ) (lam : κ → ℝ),
      IsConstrainedStep f g h i (x₂ i) (x₂ (i + 1)) A lam) :
    ∀ k : ℕ, ‖x₁ k - x₂ k‖ ≤ σMax ^ k * ‖x₁ 0 - x₂ 0‖ := by
  classical
  refine discrete_constrained_contraction hσ hf_diff ?_ hx₁₀ hx₂₀ htraj₁ htraj₂
  intro i z hz
  rw [isTangentMetricUpperContracting_iff]
  intro dx _
  have hone : ∀ v : EuclideanSpace ℝ ι,
      ⟪v, Matrix.toEuclideanLin (1 : Matrix ι ι ℝ) v⟫ = ‖v‖ ^ 2 := fun v ↦ by
    rw [Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq]
  rw [hone, hone]
  have hle := (ContinuousLinearMap.le_opNorm _ dx).trans
    (mul_le_mul_of_nonneg_right (hf_bound i z hz) (norm_nonneg dx))
  calc ‖fderiv ℝ (fun w ↦ f w i) z dx‖ ^ 2 ≤ (σMax * ‖dx‖) ^ 2 := by
        nlinarith [norm_nonneg (fderiv ℝ (fun w ↦ f w i) z dx), mul_nonneg hσ (norm_nonneg dx)]
    _ = σMax ^ 2 * ‖dx‖ ^ 2 := by ring

/-- Two-sided discrete-time metric contraction/expansion rate for unconstrained affine steps
along active tangent subspaces: when ${\bf f}({\bf x}, i) = {\bf J}_i {\bf x} + {\bf b}_i$
satisfies `IsTangentMetricContracting` with constants `σMin, σMax ≥ 0`, both the lower and upper
exponential metric bounds hold simultaneously. -/
theorem discrete_unconstrained_metric_lower_bound [Fintype ι] [DecidableEq ι]
    {M : ℕ → Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → ℕ → EuclideanSpace ℝ ι}
    {g : ℕ → κ → EuclideanSpace ℝ ι}
    {J : ℕ → EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι} {b : ℕ → EuclideanSpace ℝ ι}
    {A : ℕ → Finset κ} {σMin σMax : ℝ} (hσMin : 0 ≤ σMin) (hσMax : 0 ≤ σMax)
    (hM_psd : ∀ i : ℕ, (M i).PosSemidef)
    (hf_aff : ∀ (i : ℕ) (x : EuclideanSpace ℝ ι), f x i = J i x + b i)
    (hJ : ∀ i : ℕ, IsTangentMetricContracting g M (J i) i (A i) σMin σMax)
    {x₁ x₂ : ℕ → EuclideanSpace ℝ ι}
    (htraj₁ : ∀ i : ℕ, x₁ (i + 1) = f (x₁ i) i)
    (htraj₂ : ∀ i : ℕ, x₂ (i + 1) = f (x₂ i) i)
    (hdiff_tang : ∀ i : ℕ, x₁ i - x₂ i ∈ activeTangentSubspace g i (A i)) :
    ∀ k : ℕ,
      σMin ^ k * Real.sqrt ⟪x₁ 0 - x₂ 0, Matrix.toEuclideanLin (M 0) (x₁ 0 - x₂ 0)⟫ ≤
        Real.sqrt ⟪x₁ k - x₂ k, Matrix.toEuclideanLin (M k) (x₁ k - x₂ k)⟫ ∧
      Real.sqrt ⟪x₁ k - x₂ k, Matrix.toEuclideanLin (M k) (x₁ k - x₂ k)⟫ ≤
        σMax ^ k * Real.sqrt ⟪x₁ 0 - x₂ 0, Matrix.toEuclideanLin (M 0) (x₁ 0 - x₂ 0)⟫ := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : x₁ (k + 1) - x₂ (k + 1) = J k (x₁ k - x₂ k) := by
      rw [htraj₁ k, htraj₂ k, hf_aff k (x₁ k), hf_aff k (x₂ k), add_sub_add_right_eq_sub, map_sub]
    obtain ⟨hlo, hhi⟩ := (isTangentMetricContracting_iff ..).mp (hJ k) (x₁ k - x₂ k) (hdiff_tang k)
    have hnn := posSemidef_inner_nonneg (hM_psd k) (x₁ k - x₂ k)
    have hlo_sqrt : σMin * Real.sqrt ⟪x₁ k - x₂ k, Matrix.toEuclideanLin (M k) (x₁ k - x₂ k)⟫ ≤
        Real.sqrt ⟪x₁ (k + 1) - x₂ (k + 1),
          Matrix.toEuclideanLin (M (k + 1)) (x₁ (k + 1) - x₂ (k + 1))⟫ := by
      rw [hstep, ← Real.sqrt_sq hσMin, ← Real.sqrt_mul' _ hnn]
      exact Real.sqrt_le_sqrt hlo
    have hhi_sqrt : Real.sqrt ⟪x₁ (k + 1) - x₂ (k + 1),
          Matrix.toEuclideanLin (M (k + 1)) (x₁ (k + 1) - x₂ (k + 1))⟫ ≤
        σMax * Real.sqrt ⟪x₁ k - x₂ k, Matrix.toEuclideanLin (M k) (x₁ k - x₂ k)⟫ := by
      rw [hstep, ← Real.sqrt_sq hσMax, ← Real.sqrt_mul' _ hnn]
      exact Real.sqrt_le_sqrt hhi
    refine ⟨?_, ?_⟩
    · calc σMin ^ (k + 1) * Real.sqrt ⟪x₁ 0 - x₂ 0, Matrix.toEuclideanLin (M 0) (x₁ 0 - x₂ 0)⟫
          = σMin * (σMin ^ k *
              Real.sqrt ⟪x₁ 0 - x₂ 0, Matrix.toEuclideanLin (M 0) (x₁ 0 - x₂ 0)⟫) := by ring
        _ ≤ σMin * Real.sqrt ⟪x₁ k - x₂ k, Matrix.toEuclideanLin (M k) (x₁ k - x₂ k)⟫ :=
            mul_le_mul_of_nonneg_left ih.1 hσMin
        _ ≤ _ := hlo_sqrt
    · calc _ ≤ σMax * Real.sqrt ⟪x₁ k - x₂ k, Matrix.toEuclideanLin (M k) (x₁ k - x₂ k)⟫ :=
            hhi_sqrt
        _ ≤ σMax * (σMax ^ k *
              Real.sqrt ⟪x₁ 0 - x₂ 0, Matrix.toEuclideanLin (M 0) (x₁ 0 - x₂ 0)⟫) :=
            mul_le_mul_of_nonneg_left ih.2 hσMax
        _ = σMax ^ (k + 1) *
              Real.sqrt ⟪x₁ 0 - x₂ 0, Matrix.toEuclideanLin (M 0) (x₁ 0 - x₂ 0)⟫ := by ring

end ConstrainedMetricContraction

end Papers.arxiv_2306_09253
