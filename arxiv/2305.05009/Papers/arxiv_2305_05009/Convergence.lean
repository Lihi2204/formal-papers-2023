module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jong Gwang Kim, "A New Lagrangian-Based
   First-Order Method for Nonconvex Constrained Optimization", arXiv:2305.05009,
   https://arxiv.org/abs/2305.05009. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2305_05009.Algorithm

import PaperLib.Optimization.NonlinearProgramming.MeritFunction
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Convergence Analysis of the P-Lagrangian Alternating Direction Algorithm

Formalization of Section 4 of Jong Gwang Kim, *A New Lagrangian-Based First-Order Method for
Nonconvex Constrained Optimization* (`arXiv:2305.05009`): the descent lemma for `pLagrangian`
(Lemma 2), iterate difference relations (Lemma 3), approximate sufficient decrease (Lemma 4),
convergence of the P-Lagrangian sequence and boundedness of all primal-dual iterates (Theorem 1),
square-summability and asymptotic regularity of successive differences (Lemma 5), and limit-point
stationarity with KKT equivalence and conditional KKT convergence (Theorem 2).

## Main declarations

- `Papers.«arxiv-2305.05009».lipschitzOnWith_grad_pLagrangian`,
  `Papers.«arxiv-2305.05009».pLagrangian_descent`: Lemma 2 (`lem_descent`).
- `Papers.«arxiv-2305.05009».norm_muIter_succ_sub_sq_le`,
  `Papers.«arxiv-2305.05009».norm_lamIter_succ_sub_sq_le`,
  `Papers.«arxiv-2305.05009».norm_muIter_succ_sub_lam_sq_eq`: Lemma 3 (`lem_iter_rel`).
- `Papers.«arxiv-2305.05009».pLagrangian_sufficient_decrease`: Lemma 4
  (`thm_sufficient_decrease`).
- `Papers.«arxiv-2305.05009».pLagrangian_tendsto_and_bounded`,
  `Papers.«arxiv-2305.05009».pLagrangian_tendsto_and_bounded_of_isBounded`: Theorem 1
  (`lem_Lagrangian_converge`).
- `Papers.«arxiv-2305.05009».summable_and_tendsto_norm_iter_succ_sub_zero`: Lemma 5
  (`thm_boundedness`).
- `Papers.«arxiv-2305.05009».exists_subseq_tendsto_pLagIter`,
  `Papers.«arxiv-2305.05009».limitPoint_stationary_of_pLagIter`,
  `Papers.«arxiv-2305.05009».limitPoint_isKKTPoint_iff`,
  `Papers.«arxiv-2305.05009».limitPoint_isKKTPoint_of_zBound`,
  `Papers.«arxiv-2305.05009».thm_sub_convergence`,
  `Papers.«arxiv-2305.05009».thm_sub_convergence_of_zBound`,
  `Papers.«arxiv-2305.05009».thm_sub_convergence_of_isBounded`,
  `Papers.«arxiv-2305.05009».thm_sub_convergence_of_zBound_of_isBounded`: Theorem 2
  (`thm_sub_convergence`, repaired primal stationarity and conditional KKT convergence).

## Source correspondence

- `\label{lem_descent}`: `lipschitzOnWith_grad_pLagrangian`, `pLagrangian_descent`.
- `\label{lem_iter_rel}`: `norm_muIter_succ_sub_sq_le`, `norm_lamIter_succ_sub_sq_le`,
  `norm_muIter_succ_sub_lam_sq_eq`.
- `\label{thm_sufficient_decrease}`: `pLagrangian_sufficient_decrease`.
- `\label{lem_Lagrangian_converge}`: `pLagrangian_tendsto_and_bounded`,
  `pLagrangian_tendsto_and_bounded_of_isBounded`.
- `\label{thm_boundedness}`: `summable_and_tendsto_norm_iter_succ_sub_zero`.
- `\label{thm_sub_convergence}`: `exists_subseq_tendsto_pLagIter`,
  `limitPoint_stationary_of_pLagIter`, `limitPoint_isKKTPoint_iff`,
  `limitPoint_isKKTPoint_of_zBound`, `thm_sub_convergence`, `thm_sub_convergence_of_zBound`,
  `thm_sub_convergence_of_isBounded`, `thm_sub_convergence_of_zBound_of_isBounded`.

## Formalization notes

See `README.md#formalization-notes` for details: Lemma 4 and Theorem 1 implicitly rely on a
uniform Lipschitz constant `L_p` along iterates (and consistent initialization at `k = 0`), while
Theorem 2's unconditional feasibility claim `c(x̄) = 0` fails on linear-constrained compact
examples; `limitPoint_stationary_of_pLagIter` proves the sharp unconditional stationarity and
multiplier relation, and `limitPoint_isKKTPoint_of_zBound` recovers KKT under the paper's Remark 1
bound.
-/

@[expose] public section

open Filter Set
open scoped InnerProductSpace RealInnerProductSpace Topology BigOperators NNReal

namespace Papers.arxiv_2305_05009

/-! ### 1. Descent Lemma for `pLagrangian` (Lemma 2) -/

section DescentLemma

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- For any fixed `(z, λ, μ)`, if `∇f` is `Lf`-Lipschitz and `Dc` is `Lc'`-Lipschitz on `X`, then
the partial gradient `y ↦ ∇_x L_β(y, z, λ, μ)` is `(Lf + ‖λ‖ * Lc')`-Lipschitz on `X`. -/
theorem lipschitzOnWith_grad_pLagrangian {X : Set E} {f : E → ℝ} {c : E → F}
    {Lf Lc' : ℝ≥0} (α β : ℝ) (z lam mu : F)
    (hf_diff : ∀ x ∈ X, DifferentiableAt ℝ f x) (hc_diff : ∀ x ∈ X, DifferentiableAt ℝ c x)
    (hf_lip : LipschitzOnWith Lf (gradient f) X)
    (hc_lip : LipschitzOnWith Lc' (fderiv ℝ c) X) :
    LipschitzOnWith (Lf + Real.toNNReal ‖lam‖ * Lc')
      (fun y ↦ gradient (fun w ↦ pLagrangian f c α β w z lam mu) y) X := by
  refine lipschitzOnWith_iff_dist_le_mul.mpr fun x₁ hx₁ x₂ hx₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_add, NNReal.coe_mul,
    Real.coe_toNNReal _ (norm_nonneg lam),
    gradient_pLagrangian_x f c α β z lam mu (hf_diff x₁ hx₁) (hc_diff x₁ hx₁),
    gradient_pLagrangian_x f c α β z lam mu (hf_diff x₂ hx₂) (hc_diff x₂ hx₂)]
  have hdiff_eq : (gradient f x₁ + (fderiv ℝ c x₁).adjoint lam) -
      (gradient f x₂ + (fderiv ℝ c x₂).adjoint lam) =
      (gradient f x₁ - gradient f x₂) +
        (fderiv ℝ c x₁ - fderiv ℝ c x₂).adjoint lam := by
    rw [map_sub, sub_apply]
    abel
  have hf_bound : ‖gradient f x₁ - gradient f x₂‖ ≤ (Lf : ℝ) * ‖x₁ - x₂‖ := by
    simpa only [dist_eq_norm] using hf_lip.dist_le_mul x₁ hx₁ x₂ hx₂
  have hc_bound : ‖(fderiv ℝ c x₁ - fderiv ℝ c x₂).adjoint lam‖ ≤
      ‖lam‖ * (Lc' : ℝ) * ‖x₁ - x₂‖ := by
    have h1 := ContinuousLinearMap.le_opNorm (fderiv ℝ c x₁ - fderiv ℝ c x₂).adjoint lam
    rw [LinearIsometryEquiv.norm_map] at h1
    have h2 : ‖fderiv ℝ c x₁ - fderiv ℝ c x₂‖ ≤ (Lc' : ℝ) * ‖x₁ - x₂‖ := by
      simpa only [dist_eq_norm] using hc_lip.dist_le_mul x₁ hx₁ x₂ hx₂
    calc
      ‖(fderiv ℝ c x₁ - fderiv ℝ c x₂).adjoint lam‖
          ≤ ‖fderiv ℝ c x₁ - fderiv ℝ c x₂‖ * ‖lam‖ := h1
      _ ≤ ((Lc' : ℝ) * ‖x₁ - x₂‖) * ‖lam‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg lam)
      _ = ‖lam‖ * (Lc' : ℝ) * ‖x₁ - x₂‖ := by ring
  rw [hdiff_eq]
  calc
    ‖(gradient f x₁ - gradient f x₂) + (fderiv ℝ c x₁ - fderiv ℝ c x₂).adjoint lam‖
        ≤ ‖gradient f x₁ - gradient f x₂‖ +
          ‖(fderiv ℝ c x₁ - fderiv ℝ c x₂).adjoint lam‖ := norm_add_le _ _
    _ ≤ (Lf : ℝ) * ‖x₁ - x₂‖ + ‖lam‖ * (Lc' : ℝ) * ‖x₁ - x₂‖ := add_le_add hf_bound hc_bound
    _ = ((Lf : ℝ) + ‖lam‖ * (Lc' : ℝ)) * ‖x₁ - x₂‖ := by ring

/-- Quadratic descent inequality for `pLagrangian`: for any fixed `(z, λ, μ)` and any Lipschitz
constant `L_p` of `y ↦ ∇_x L_β(y, z, λ, μ)` on a convex set `X`,
`L_β(x₁, z, λ, μ) ≤ L_β(x₂, z, λ, μ) + ⟪∇_x L_β(x₂, z, λ, μ), x₁ - x₂⟫ + (L_p / 2) * ‖x₁ - x₂‖ ^ 2`
for all `x₁, x₂ ∈ X`. -/
theorem pLagrangian_descent {X : Set E} (hconv : Convex ℝ X) {f : E → ℝ} {c : E → F}
    (α β : ℝ) (z lam mu : F) {Lp : ℝ}
    (hf_diff : ∀ x ∈ X, DifferentiableAt ℝ f x) (hc_diff : ∀ x ∈ X, DifferentiableAt ℝ c x)
    (hlip : ∀ y ∈ X, ∀ w ∈ X,
      ‖gradient (fun u ↦ pLagrangian f c α β u z lam mu) y -
        gradient (fun u ↦ pLagrangian f c α β u z lam mu) w‖ ≤ Lp * ‖y - w‖)
    {x₁ x₂ : E} (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X) :
    pLagrangian f c α β x₁ z lam mu ≤
      pLagrangian f c α β x₂ z lam mu +
        ⟪gradient (fun u ↦ pLagrangian f c α β u z lam mu) x₂, x₁ - x₂⟫_ℝ +
        (Lp / 2) * ‖x₁ - x₂‖ ^ 2 := by
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x₂ + t • (x₁ - x₂) ∈ X := fun t ht ↦ by
    have heq : x₂ + t • (x₁ - x₂) = (1 - t) • x₂ + t • x₁ := by
      rw [smul_sub, sub_smul, one_smul]; abel
    rw [heq]
    exact hconv hx₂ hx₁ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hdiff_L : ∀ y ∈ X, DifferentiableAt ℝ (fun u ↦ pLagrangian f c α β u z lam mu) y :=
    fun y hy ↦ (hasGradientAt_pLagrangian_x f c α β z lam mu (hf_diff y hy).hasGradientAt
      (hc_diff y hy).hasFDerivAt).differentiableAt
  have hdesc := Optimization.descent_lemma_of_gradient_lipschitzOn_segment zero_le_one hseg
    hdiff_L hlip
  simpa using hdesc

end DescentLemma

/-! ### 2. Iterate Difference Relations (Lemma 3) -/

section IterateRelations

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

omit [InnerProductSpace ℝ F] in
private lemma norm_add_sq_le_two_mul_sq_add (u v : F) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h1 : ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
  have h2 : ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 := by nlinarith [norm_nonneg (u + v)]
  nlinarith [sq_nonneg (‖u‖ - ‖v‖)]

/-- One-step squared-difference bound for the auxiliary multiplier sequence:
`‖μ_{k+1} - μ_k‖ ^ 2 ≤ (γ_k / ρ) * ‖λ_k - μ_k‖ ^ 2 ≤ δ_k`. -/
theorem norm_muIter_succ_sub_sq_le (X : Set E) (f : E → ℝ) (c : E → F) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (η : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {s₀ : PLagState E F} (hδ₀ : 0 ≤ s₀.delta) (hδ₁ : s₀.delta ≤ 1) (k : ℕ) :
    let s := pLagIter X f c α β η r s₀ k
    let sNext := pLagIter X f c α β η r s₀ (k + 1)
    let gam := gammaStep α β s.lam s.mu s.delta
    ‖sNext.mu - s.mu‖ ^ 2 ≤ (gam / rhoParam α β) * ‖s.lam - s.mu‖ ^ 2 ∧
      (gam / rhoParam α β) * ‖s.lam - s.mu‖ ^ 2 ≤ s.delta := by
  intro s sNext gam
  have hrho_pos := rhoParam_pos hα hβ
  have hδk_nn : 0 ≤ s.delta := by
    change 0 ≤ (pLagIter X f c α β η r s₀ k).delta
    rw [deltaIter_eq]; exact mul_nonneg (pow_nonneg hr0 k) hδ₀
  have hδk_le : s.delta ≤ 1 := deltaIter_le_one X f c α β η hr0 hr1 hδ₁ k
  have hgam_div : gam / rhoParam α β = s.delta / (‖s.lam - s.mu‖ ^ 2 + 1) := by
    dsimp only [gam]
    rw [gammaStep_def]
    field_simp [hrho_pos.ne']
  have hgam_nn : 0 ≤ gam / rhoParam α β := by rw [hgam_div]; positivity
  have hgam_le : gam / rhoParam α β ≤ 1 := by
    rw [hgam_div, div_le_one (by positivity)]
    nlinarith [sq_nonneg ‖s.lam - s.mu‖]
  have hdiff : sNext.mu - s.mu = (gam / rhoParam α β) • (s.lam - s.mu) := by
    change (pLagIter X f c α β η r s₀ (k + 1)).mu - s.mu = _
    rw [muIter_succ_eq, add_sub_cancel_left]
  have hsq : ‖sNext.mu - s.mu‖ ^ 2 = (gam / rhoParam α β) ^ 2 * ‖s.lam - s.mu‖ ^ 2 := by
    rw [hdiff, norm_smul, Real.norm_of_nonneg hgam_nn, mul_pow]
  refine ⟨?_, ?_⟩
  · rw [hsq]
    have hpow : (gam / rhoParam α β) ^ 2 ≤ gam / rhoParam α β := by nlinarith
    exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
  · rw [hgam_div]
    have hfrac : ‖s.lam - s.mu‖ ^ 2 / (‖s.lam - s.mu‖ ^ 2 + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    calc
      s.delta / (‖s.lam - s.mu‖ ^ 2 + 1) * ‖s.lam - s.mu‖ ^ 2
          = s.delta * (‖s.lam - s.mu‖ ^ 2 / (‖s.lam - s.mu‖ ^ 2 + 1)) := by ring
      _ ≤ s.delta * 1 := mul_le_mul_of_nonneg_left hfrac hδk_nn
      _ = s.delta := mul_one _

/-- One-step squared-difference bound for the multiplier sequence:
`‖λ_{k+1} - λ_k‖ ^ 2 ≤ 2 * ρ ^ 2 * L_c ^ 2 * ‖x_{k+1} - x_k‖ ^ 2 + 2 * δ_k`
provided `x_k ∈ X` and `λ_k = λ̂(x_k, μ_k)` (both automatic for `k ≥ 1`). -/
theorem norm_lamIter_succ_sub_sq_le {X : Set E} (hne : X.Nonempty) (hclosed : IsClosed X)
    (hconv : Convex ℝ X) (f : E → ℝ) {c : E → F} {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (η : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {s₀ : PLagState E F} (hδ₀ : 0 ≤ s₀.delta)
    (hδ₁ : s₀.delta ≤ 1) {Lc : ℝ} (hc_lip : ∀ x ∈ X, ∀ y ∈ X, ‖c x - c y‖ ≤ Lc * ‖x - y‖)
    (k : ℕ) (hxk : (pLagIter X f c α β η r s₀ k).x ∈ X)
    (hlamk : (pLagIter X f c α β η r s₀ k).lam =
      lambdaHat c α β (pLagIter X f c α β η r s₀ k).x (pLagIter X f c α β η r s₀ k).mu) :
    let s := pLagIter X f c α β η r s₀ k
    let sNext := pLagIter X f c α β η r s₀ (k + 1)
    ‖sNext.lam - s.lam‖ ^ 2 ≤
      2 * (rhoParam α β) ^ 2 * Lc ^ 2 * ‖sNext.x - s.x‖ ^ 2 + 2 * s.delta := by
  intro s sNext
  have hrho_pos := rhoParam_pos hα hβ
  have hxNext : sNext.x ∈ X := xIter_succ_mem hne hclosed hconv f c α β η r s₀ k
  have hlamNext : sNext.lam = lambdaHat c α β sNext.x sNext.mu :=
    lamIter_succ_eq_lambdaHat X f c α β η r s₀ k
  have hdiff : sNext.lam - s.lam =
      (sNext.mu - s.mu) + rhoParam α β • (c sNext.x - c s.x) := by
    rw [hlamNext, hlamk, lambdaHat_def, lambdaHat_def, smul_sub]
    abel
  have hmu_sq : ‖sNext.mu - s.mu‖ ^ 2 ≤ s.delta :=
    let h := norm_muIter_succ_sub_sq_le X f c hα hβ η hr0 hr1 hδ₀ hδ₁ k
    h.1.trans h.2
  have hc_bound : ‖rhoParam α β • (c sNext.x - c s.x)‖ ≤
      rhoParam α β * Lc * ‖sNext.x - s.x‖ := by
    rw [norm_smul, Real.norm_of_nonneg hrho_pos.le, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hc_lip sNext.x hxNext s.x hxk) hrho_pos.le
  have hc_sq : ‖rhoParam α β • (c sNext.x - c s.x)‖ ^ 2 ≤
      (rhoParam α β) ^ 2 * Lc ^ 2 * ‖sNext.x - s.x‖ ^ 2 := by
    have hpow := pow_le_pow_left₀ (norm_nonneg _) hc_bound 2
    nlinarith
  rw [hdiff]
  have hsplit := norm_add_sq_le_two_mul_sq_add (sNext.mu - s.mu)
    (rhoParam α β • (c sNext.x - c s.x))
  linarith

/-- Exact identity relating `‖μ_{k+1} - λ_k‖ ^ 2` to `‖λ_k - μ_k‖ ^ 2`:
`‖μ_{k+1} - λ_k‖ ^ 2 = (1 - γ_k / ρ) ^ 2 * ‖λ_k - μ_k‖ ^ 2`. -/
theorem norm_muIter_succ_sub_lam_sq_eq (X : Set E) (f : E → ℝ) (c : E → F) (α β η r : ℝ)
    (s₀ : PLagState E F) (k : ℕ) :
    let s := pLagIter X f c α β η r s₀ k
    let sNext := pLagIter X f c α β η r s₀ (k + 1)
    let gam := gammaStep α β s.lam s.mu s.delta
    ‖sNext.mu - s.lam‖ ^ 2 = (1 - gam / rhoParam α β) ^ 2 * ‖s.lam - s.mu‖ ^ 2 := by
  intro s sNext gam
  have hdiff : sNext.mu - s.lam = -(1 - gam / rhoParam α β) • (s.lam - s.mu) := by
    have hmu : sNext.mu = s.mu + (gam / rhoParam α β) • (s.lam - s.mu) :=
      muIter_succ_eq X f c α β η r s₀ k
    rw [hmu, neg_smul, sub_smul, one_smul]
    abel
  rw [hdiff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq]

end IterateRelations

/-! ### 3. Approximate Sufficient Decrease of `pLagrangian` (Lemma 4) -/

section SufficientDecrease

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- One-step approximate sufficient decrease of `L_β(x_k, z_k, λ_k, μ_k)` at step `k` when
`x_k ∈ X`, `λ_k = λ̂(x_k, μ_k)`, `z_k = ẑ(λ_k, μ_k)` (all automatic for `k ≥ 1`), and
`∇_x L_β(·, z_k, λ_k, μ_k)` is `L_p`-Lipschitz on `X`. -/
theorem pLagrangian_sufficient_decrease {X : Set E} (hclosed : IsClosed X) (hconv : Convex ℝ X)
    {f : E → ℝ} {c : E → F} {α β η r : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hη : 0 < η)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {s₀ : PLagState E F} (hδ₀ : 0 ≤ s₀.delta) (hδ₁ : s₀.delta ≤ 1)
    {Lc Lp : ℝ} (hf_diff : ∀ x ∈ X, DifferentiableAt ℝ f x)
    (hc_diff : ∀ x ∈ X, DifferentiableAt ℝ c x)
    (hc_lip : ∀ x ∈ X, ∀ y ∈ X, ‖c x - c y‖ ≤ Lc * ‖x - y‖)
    (k : ℕ)
    (hxk : (pLagIter X f c α β η r s₀ k).x ∈ X)
    (hlamk : (pLagIter X f c α β η r s₀ k).lam =
      lambdaHat c α β (pLagIter X f c α β η r s₀ k).x (pLagIter X f c α β η r s₀ k).mu)
    (hzk : (pLagIter X f c α β η r s₀ k).z =
      zHat α (pLagIter X f c α β η r s₀ k).lam (pLagIter X f c α β η r s₀ k).mu)
    (hlip_k : ∀ y ∈ X, ∀ w ∈ X,
      ‖gradient (fun u ↦ pLagrangian f c α β u (pLagIter X f c α β η r s₀ k).z
          (pLagIter X f c α β η r s₀ k).lam (pLagIter X f c α β η r s₀ k).mu) y -
        gradient (fun u ↦ pLagrangian f c α β u (pLagIter X f c α β η r s₀ k).z
          (pLagIter X f c α β η r s₀ k).lam (pLagIter X f c α β η r s₀ k).mu) w‖ ≤
        Lp * ‖y - w‖) :
    let s := pLagIter X f c α β η r s₀ k
    let sNext := pLagIter X f c α β η r s₀ (k + 1)
    pLagrangian f c α β sNext.x sNext.z sNext.lam sNext.mu ≤
      pLagrangian f c α β s.x s.z s.lam s.mu -
        (1 / 2) * (η - Lp - 2 * rhoParam α β * Lc ^ 2) * ‖sNext.x - s.x‖ ^ 2 +
        2 * s.delta / rhoParam α β := by
  intro s sNext
  have hrho_pos := rhoParam_pos hα hβ
  have hne : X.Nonempty := ⟨s.x, hxk⟩
  have hxNext : sNext.x ∈ X := xIter_succ_mem hne hclosed hconv f c α β η r s₀ k
  have hpart1 :
      pLagrangian f c α β sNext.x s.z s.lam s.mu - pLagrangian f c α β s.x s.z s.lam s.mu ≤
        -((1 / 2) * (η - Lp)) * ‖sNext.x - s.x‖ ^ 2 := by
    have hdesc := pLagrangian_descent hconv α β s.z s.lam s.mu hf_diff hc_diff hlip_k hxNext hxk
    have hproj : sNext.x = Optimization.metricProj X
        (s.x - η⁻¹ • gradient (fun w ↦ pLagrangian f c α β w s.z s.lam s.mu) s.x) :=
      xIter_succ_eq X f c α β η r s₀ k
    have hvi := inner_grad_pLagrangian_metricProj_le hclosed hconv f c α β hη hxk s.z s.lam s.mu
    have hvi' : ⟪gradient (fun w ↦ pLagrangian f c α β w s.z s.lam s.mu) s.x,
        sNext.x - s.x⟫_ℝ ≤ -(η / 2) * ‖sNext.x - s.x‖ ^ 2 := by
      simpa [hproj] using hvi
    linarith
  have hcNext : c sNext.x = (rhoParam α β)⁻¹ • (sNext.lam - sNext.mu) := by
    have hlamNext : sNext.lam = sNext.mu + rhoParam α β • c sNext.x :=
      lamIter_succ_eq_lambdaHat X f c α β η r s₀ k
    rw [hlamNext, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hrho_pos.ne', one_smul]
  have hpart2_eq :
      pLagrangian f c α β sNext.x sNext.z sNext.lam sNext.mu -
          pLagrangian f c α β sNext.x s.z s.lam s.mu =
        (1 / (2 * rhoParam α β)) *
          (‖sNext.lam - s.lam‖ ^ 2 + ‖s.lam - s.mu‖ ^ 2 - ‖sNext.mu - s.lam‖ ^ 2) := by
    have hzNext : sNext.z = zHat α sNext.lam sNext.mu := zIter_succ_eq_zHat X f c α β η r s₀ k
    rw [hzNext, hzk, pLagrangian_zHat_eq_reducedPLagrangian f c hα hβ,
      pLagrangian_zHat_eq_reducedPLagrangian f c hα hβ, reducedPLagrangian_def,
      reducedPLagrangian_def]
    have hinner_diff : ⟪sNext.lam, c sNext.x⟫_ℝ - ⟪s.lam, c sNext.x⟫_ℝ =
        (1 / (2 * rhoParam α β)) *
          (‖sNext.lam - s.lam‖ ^ 2 + ‖sNext.lam - sNext.mu‖ ^ 2 - ‖sNext.mu - s.lam‖ ^ 2) := by
      rw [← inner_sub_left, hcNext, real_inner_smul_right]
      have hpol : 2 * ⟪sNext.lam - s.lam, sNext.lam - sNext.mu⟫_ℝ =
          ‖sNext.lam - s.lam‖ ^ 2 + ‖sNext.lam - sNext.mu‖ ^ 2 - ‖sNext.mu - s.lam‖ ^ 2 := by
        have hsub : (sNext.lam - s.lam) - (sNext.lam - sNext.mu) = sNext.mu - s.lam := by abel
        have hsq := norm_sub_sq_real (sNext.lam - s.lam) (sNext.lam - sNext.mu)
        rw [hsub] at hsq
        linarith
      have hpol' : ⟪sNext.lam - s.lam, sNext.lam - sNext.mu⟫_ℝ =
          (‖sNext.lam - s.lam‖ ^ 2 + ‖sNext.lam - sNext.mu‖ ^ 2 - ‖sNext.mu - s.lam‖ ^ 2) / 2 := by
        linarith
      rw [hpol']
      field_simp [hrho_pos.ne']
    linarith
  have hlam_rel := norm_lamIter_succ_sub_sq_le hne hclosed hconv f hα hβ η hr0 hr1 hδ₀ hδ₁ hc_lip
    k hxk hlamk
  have hmu_lam := norm_muIter_succ_sub_lam_sq_eq X f c α β η r s₀ k
  have hmu_rel := norm_muIter_succ_sub_sq_le X f c hα hβ η hr0 hr1 hδ₀ hδ₁ k
  set gam := gammaStep α β s.lam s.mu s.delta
  have hgam_nn : 0 ≤ gam / rhoParam α β := by
    dsimp only [gam]
    rw [gammaStep_def]
    have hδk_nn : 0 ≤ s.delta := by
      change 0 ≤ (pLagIter X f c α β η r s₀ k).delta
      rw [deltaIter_eq]; exact mul_nonneg (pow_nonneg hr0 k) hδ₀
    positivity
  have hdiff_mu : ‖s.lam - s.mu‖ ^ 2 - ‖sNext.mu - s.lam‖ ^ 2 ≤ 2 * s.delta := by
    rw [hmu_lam]
    have h1 : (1 - (1 - gam / rhoParam α β) ^ 2) * ‖s.lam - s.mu‖ ^ 2 =
        (2 * (gam / rhoParam α β) - (gam / rhoParam α β) ^ 2) * ‖s.lam - s.mu‖ ^ 2 := by ring
    have h2 : (2 * (gam / rhoParam α β) - (gam / rhoParam α β) ^ 2) * ‖s.lam - s.mu‖ ^ 2 ≤
        2 * ((gam / rhoParam α β) * ‖s.lam - s.mu‖ ^ 2) := by
      nlinarith [sq_nonneg (gam / rhoParam α β), sq_nonneg ‖s.lam - s.mu‖]
    calc
      ‖s.lam - s.mu‖ ^ 2 - (1 - gam / rhoParam α β) ^ 2 * ‖s.lam - s.mu‖ ^ 2
          = (1 - (1 - gam / rhoParam α β) ^ 2) * ‖s.lam - s.mu‖ ^ 2 := by ring
      _ ≤ 2 * ((gam / rhoParam α β) * ‖s.lam - s.mu‖ ^ 2) := by linarith
      _ ≤ 2 * s.delta := mul_le_mul_of_nonneg_left hmu_rel.2 two_pos.le
  have hpart2 :
      pLagrangian f c α β sNext.x sNext.z sNext.lam sNext.mu -
          pLagrangian f c α β sNext.x s.z s.lam s.mu ≤
        rhoParam α β * Lc ^ 2 * ‖sNext.x - s.x‖ ^ 2 + 2 * s.delta / rhoParam α β := by
    rw [hpart2_eq]
    have hnum : ‖sNext.lam - s.lam‖ ^ 2 + ‖s.lam - s.mu‖ ^ 2 - ‖sNext.mu - s.lam‖ ^ 2 ≤
        2 * (rhoParam α β) ^ 2 * Lc ^ 2 * ‖sNext.x - s.x‖ ^ 2 + 4 * s.delta := by
      linarith [hlam_rel, hdiff_mu]
    have hdiv := mul_le_mul_of_nonneg_left hnum
      (show 0 ≤ 1 / (2 * rhoParam α β) by positivity)
    calc
      (1 / (2 * rhoParam α β)) *
          (‖sNext.lam - s.lam‖ ^ 2 + ‖s.lam - s.mu‖ ^ 2 - ‖sNext.mu - s.lam‖ ^ 2)
          ≤ (1 / (2 * rhoParam α β)) *
            (2 * (rhoParam α β) ^ 2 * Lc ^ 2 * ‖sNext.x - s.x‖ ^ 2 + 4 * s.delta) := hdiv
      _ = rhoParam α β * Lc ^ 2 * ‖sNext.x - s.x‖ ^ 2 + 2 * s.delta / rhoParam α β := by
        field_simp [hrho_pos.ne']; ring
  linarith

end SufficientDecrease

/-! ### 4. Convergence of `pLagrangian`, Boundedness, and Regularity (Theorem 1 & Lemma 5) -/

section ConvergenceHelpers

/-- Lower bound on `L_β(x_k, z_k, λ_k, μ_k)` in terms of `f(x_k)` and `‖μ_k‖ ^ 2` whenever
`λ_k = λ̂(x_k, μ_k)` and `z_k = ẑ(λ_k, μ_k)` (automatic for `k ≥ 1`). -/
theorem pLagrangian_ge_obj_sub_norm_mu_sq {E F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (f : E → ℝ) (c : E → F) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (x : E) (mu : F) :
    f x - (1 / (2 * rhoParam α β)) * ‖mu‖ ^ 2 ≤
      pLagrangian f c α β x (zHat α (lambdaHat c α β x mu) mu) (lambdaHat c α β x mu) mu := by
  have hrho_pos := rhoParam_pos hα hβ
  rw [pLagrangian_zHat_eq_reducedPLagrangian f c hα hβ,
    reducedPLagrangian_lambdaHat_eq f c α β hα hβ]
  have hsq : 0 ≤ (1 / (2 * rhoParam α β)) * ‖mu + rhoParam α β • c x‖ ^ 2 := by positivity
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hrho_pos.le,
    mul_pow, mul_add, mul_add] at hsq
  have h1 : (1 / (2 * rhoParam α β)) * ‖mu‖ ^ 2 +
      (1 / (2 * rhoParam α β)) * (2 * (rhoParam α β * ⟪mu, c x⟫_ℝ)) +
      (1 / (2 * rhoParam α β)) * ((rhoParam α β) ^ 2 * ‖c x‖ ^ 2) =
      (1 / (2 * rhoParam α β)) * ‖mu‖ ^ 2 + ⟪mu, c x⟫_ℝ + (rhoParam α β / 2) * ‖c x‖ ^ 2 := by
    field_simp [hrho_pos.ne']
  linarith

/-- Coercivity helper: if `f` tends to `+∞` along `cocompact E ⊓ 𝓟 X`, then every sublevel set
`{x ∈ X | f x ≤ M}` is bounded. -/
theorem isBounded_sublevel_of_tendsto_cocompact {E : Type*} [NormedAddCommGroup E]
    {X : Set E} {f : E → ℝ} (hf : Tendsto f (cocompact E ⊓ 𝓟 X) atTop) (M : ℝ) :
    Bornology.IsBounded {x ∈ X | f x ≤ M} := by
  have hevt : ∀ᶠ x in cocompact E, x ∈ X → M + 1 ≤ f x := by
    simpa [eventually_inf_principal] using (tendsto_atTop.mp hf) (M + 1)
  change {x : E | x ∈ X → M + 1 ≤ f x} ∈ cocompact E at hevt
  rcases Filter.mem_cocompact.mp hevt with ⟨K, hK_cpt, hK⟩
  refine hK_cpt.isBounded.subset fun x ⟨hxX, hfx⟩ ↦ ?_
  by_contra hxK
  have := hK hxK hxX
  linarith

private lemma pLagrangian_succ_ge_sub_norm_mu_sq
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (X : Set E) (f : E → ℝ) (c : E → F) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (η : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {s₀ : PLagState E F} (hδ₀ : 0 ≤ s₀.delta) (m : ℕ) :
    let s := pLagIter X f c α β η r s₀ (m + 1)
    f s.x - (1 / (2 * rhoParam α β)) * (‖s₀.mu‖ + s₀.delta / (2 * (1 - r))) ^ 2 ≤
      pLagrangian f c α β s.x s.z s.lam s.mu := by
  intro s
  have hrho_pos := rhoParam_pos hα hβ
  have hge := pLagrangian_ge_obj_sub_norm_mu_sq f c hα hβ s.x s.mu
  have hz : s.z = zHat α s.lam s.mu := zIter_succ_eq_zHat X f c α β η r s₀ m
  have hlam : s.lam = lambdaHat c α β s.x s.mu := lamIter_succ_eq_lambdaHat X f c α β η r s₀ m
  have hmu_sq : ‖s.mu‖ ^ 2 ≤ (‖s₀.mu‖ + s₀.delta / (2 * (1 - r))) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_muIter_le X f c hα hβ η hr0 hr1 hδ₀ (m + 1)) 2
  have h1 := mul_le_mul_of_nonneg_left hmu_sq (show 0 ≤ 1 / (2 * rhoParam α β) by positivity)
  rw [hz, hlam]
  linarith

end ConvergenceHelpers

section ConvergenceAndBoundedness

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
private lemma isBounded_range_xIter_of_a4 {X : Set E} (hne : X.Nonempty) (hclosed : IsClosed X)
    (hconv : Convex ℝ X) {f : E → ℝ} {c : E → F} {α β η r : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hr0 : 0 ≤ r) (hr1 : r < 1)
    {s₀ : PLagState E F} (hδ₀ : 0 ≤ s₀.delta) {L_ub : ℝ}
    (hL_ub : ∀ k ≥ 1,
      let s := pLagIter X f c α β η r s₀ k
      pLagrangian f c α β s.x s.z s.lam s.mu ≤ L_ub)
    (ha4 : Bornology.IsBounded X ∨ ∀ M : ℝ, Bornology.IsBounded {x ∈ X | f x ≤ M}) :
    Bornology.IsBounded (Set.range fun k ↦ (pLagIter X f c α β η r s₀ k).x) := by
  let s : ℕ → PLagState E F := pLagIter X f c α β η r s₀
  rcases ha4 with hX_bdd | hcoerc
  · obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hX_bdd
    rw [Metric.isBounded_iff_subset_closedBall (0 : E)]
    refine ⟨max C ‖s₀.x‖, ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    cases k with
    | zero => exact le_max_right C ‖s₀.x‖
    | succ m =>
      have hmem := hC (xIter_succ_mem hne hclosed hconv f c α β η r s₀ m)
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      exact hmem.trans (le_max_left C ‖s₀.x‖)
  · have hrho_pos := rhoParam_pos hα hβ
    let M_mu : ℝ := ‖s₀.mu‖ + s₀.delta / (2 * (1 - r))
    let Mf : ℝ := L_ub + (1 / (2 * rhoParam α β)) * M_mu ^ 2
    obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp (hcoerc Mf)
    rw [Metric.isBounded_iff_subset_closedBall (0 : E)]
    refine ⟨max C ‖s₀.x‖, ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    cases k with
    | zero => exact le_max_right C ‖s₀.x‖
    | succ m =>
      have hxm : (s (m + 1)).x ∈ X := xIter_succ_mem hne hclosed hconv f c α β η r s₀ m
      have hge := pLagrangian_succ_ge_sub_norm_mu_sq X f c hα hβ η hr0 hr1 hδ₀ m
      have hL_le := hL_ub (m + 1) (by omega)
      have hf_le : f (s (m + 1)).x ≤ Mf := by dsimp only [Mf]; linarith
      have hmem := hC ⟨hxm, hf_le⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      exact hmem.trans (le_max_left C ‖s₀.x‖)

omit [CompleteSpace F] in
private lemma isBounded_range_lam_z_of_x {X : Set E} (hne : X.Nonempty) (hclosed : IsClosed X)
    (hconv : Convex ℝ X) {f : E → ℝ} {c : E → F} {α β η r : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hr0 : 0 ≤ r) (hr1 : r < 1)
    {s₀ : PLagState E F} (hδ₀ : 0 ≤ s₀.delta) {Lc : ℝ}
    (hc_lip : ∀ x ∈ X, ∀ y ∈ X, ‖c x - c y‖ ≤ Lc * ‖x - y‖)
    (hx_bdd : Bornology.IsBounded (Set.range fun k ↦ (pLagIter X f c α β η r s₀ k).x)) :
    Bornology.IsBounded (Set.range fun k ↦ (pLagIter X f c α β η r s₀ k).lam) ∧
      Bornology.IsBounded (Set.range fun k ↦ (pLagIter X f c α β η r s₀ k).z) := by
  let s : ℕ → PLagState E F := pLagIter X f c α β η r s₀
  have hrho_pos := rhoParam_pos hα hβ
  let M_mu : ℝ := ‖s₀.mu‖ + s₀.delta / (2 * (1 - r))
  have hmu_le : ∀ k : ℕ, ‖(s k).mu‖ ≤ M_mu := fun k ↦
    norm_muIter_le X f c hα hβ η hr0 hr1 hδ₀ k
  have hlam_bdd : Bornology.IsBounded (Set.range fun k ↦ (s k).lam) := by
    obtain ⟨Cx, hCx⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hx_bdd
    obtain ⟨x₀, hx₀⟩ := hne
    have hcx_bdd : ∀ k : ℕ, k ≥ 1 → ‖c (s k).x‖ ≤ ‖c x₀‖ + |Lc| * (Cx + ‖x₀‖) := by
      intro k hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have hxm : (s (m + 1)).x ∈ X :=
        xIter_succ_mem ⟨x₀, hx₀⟩ hclosed hconv f c α β η r s₀ m
      have hdist : ‖(s (m + 1)).x‖ ≤ Cx := by
        have hmem := hCx ⟨m + 1, rfl⟩
        rwa [Metric.mem_closedBall, dist_zero_right] at hmem
      have hsub_norm : ‖(s (m + 1)).x - x₀‖ ≤ Cx + ‖x₀‖ :=
        (norm_sub_le _ _).trans (add_le_add hdist le_rfl)
      have hlip := hc_lip (s (m + 1)).x hxm x₀ hx₀
      have htri : ‖c (s (m + 1)).x‖ ≤ ‖c x₀‖ + ‖c (s (m + 1)).x - c x₀‖ := by
        simpa [sub_add_cancel] using norm_add_le (c x₀) (c (s (m + 1)).x - c x₀)
      have hmul : Lc * ‖(s (m + 1)).x - x₀‖ ≤ |Lc| * (Cx + ‖x₀‖) :=
        (mul_le_mul_of_nonneg_right (le_abs_self Lc) (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left hsub_norm (abs_nonneg Lc))
      linarith
    rw [Metric.isBounded_iff_subset_closedBall (0 : F)]
    refine ⟨max (M_mu + rhoParam α β * (‖c x₀‖ + |Lc| * (Cx + ‖x₀‖))) ‖s₀.lam‖, ?_⟩
    rintro _ ⟨k, rfl⟩
    simp only [Metric.mem_closedBall, dist_zero_right]
    cases k with
    | zero => exact le_max_right _ _
    | succ m =>
      have hlam_eq : (s (m + 1)).lam = (s (m + 1)).mu + rhoParam α β • c (s (m + 1)).x :=
        lamIter_succ_eq_lambdaHat X f c α β η r s₀ m
      have htri : ‖(s (m + 1)).lam‖ ≤ ‖(s (m + 1)).mu‖ + rhoParam α β * ‖c (s (m + 1)).x‖ := by
        rw [hlam_eq]
        calc
          ‖(s (m + 1)).mu + rhoParam α β • c (s (m + 1)).x‖
              ≤ ‖(s (m + 1)).mu‖ + ‖rhoParam α β • c (s (m + 1)).x‖ := norm_add_le _ _
          _ = ‖(s (m + 1)).mu‖ + rhoParam α β * ‖c (s (m + 1)).x‖ := by
            rw [norm_smul, Real.norm_of_nonneg hrho_pos.le]
      have hmu_m := hmu_le (m + 1)
      have hcx_m := mul_le_mul_of_nonneg_left (hcx_bdd (m + 1) (by omega)) hrho_pos.le
      exact (by linarith : ‖(s (m + 1)).lam‖ ≤ _).trans (le_max_left _ _)
  have hz_bdd : Bornology.IsBounded (Set.range fun k ↦ (s k).z) := by
    obtain ⟨Clam, hClam⟩ := (Metric.isBounded_iff_subset_closedBall (0 : F)).mp hlam_bdd
    rw [Metric.isBounded_iff_subset_closedBall (0 : F)]
    refine ⟨max (α⁻¹ * (Clam + M_mu)) ‖s₀.z‖, ?_⟩
    rintro _ ⟨k, rfl⟩
    simp only [Metric.mem_closedBall, dist_zero_right]
    cases k with
    | zero => exact le_max_right _ _
    | succ m =>
      have hz_eq : (s (m + 1)).z = α⁻¹ • ((s (m + 1)).lam - (s (m + 1)).mu) :=
        zIter_succ_eq_zHat X f c α β η r s₀ m
      have hlam_m : ‖(s (m + 1)).lam‖ ≤ Clam := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hClam ⟨m + 1, rfl⟩
      have hnorm : ‖(s (m + 1)).z‖ ≤ α⁻¹ * (Clam + M_mu) := by
        rw [hz_eq, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hα).le]
        exact mul_le_mul_of_nonneg_left
          ((norm_sub_le _ _).trans (add_le_add hlam_m (hmu_le (m + 1)))) (inv_pos.mpr hα).le
      exact hnorm.trans (le_max_left _ _)
  exact ⟨hlam_bdd, hz_bdd⟩

/-- Under differentiability of `f` and `c`, Lipschitz continuity of `c`, uniform Lipschitz constant
`L_p` of `∇_x L_β(·, z_k, λ_k, μ_k)` along iterates `k ≥ 1`, step-size condition
`η > L_p + 2 * ρ * L_c ^ 2`, objective lower boundedness on `X`, and boundedness of `X` or of all
sublevel sets `{x ∈ X | f x ≤ M}`, the P-Lagrangian sequence `{L_β(x_k, z_k, λ_k, μ_k)}`
converges to a finite limit and the full primal-dual iterate sequence `{(x_k, z_k, λ_k, μ_k)}` is
bounded. -/
theorem pLagrangian_tendsto_and_bounded {X : Set E} (hne : X.Nonempty) (hclosed : IsClosed X)
    (hconv : Convex ℝ X) {f : E → ℝ} {c : E → F} {α β η r : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hr0 : 0 ≤ r) (hr1 : r < 1)
    {s₀ : PLagState E F} (hδ₀ : 0 ≤ s₀.delta) (hδ₁ : s₀.delta ≤ 1)
    {Lc Lp : ℝ} (hLp_nn : 0 ≤ Lp) (hη_gt : Lp + 2 * rhoParam α β * Lc ^ 2 < η)
    (hf_diff : ∀ x ∈ X, DifferentiableAt ℝ f x)
    (hc_diff : ∀ x ∈ X, DifferentiableAt ℝ c x)
    (hc_lip : ∀ x ∈ X, ∀ y ∈ X, ‖c x - c y‖ ≤ Lc * ‖x - y‖)
    (hlip_iter : ∀ k ≥ 1, ∀ y ∈ X, ∀ w ∈ X,
      ‖gradient (fun u ↦ pLagrangian f c α β u (pLagIter X f c α β η r s₀ k).z
          (pLagIter X f c α β η r s₀ k).lam (pLagIter X f c α β η r s₀ k).mu) y -
        gradient (fun u ↦ pLagrangian f c α β u (pLagIter X f c α β η r s₀ k).z
          (pLagIter X f c α β η r s₀ k).lam (pLagIter X f c α β η r s₀ k).mu) w‖ ≤
        Lp * ‖y - w‖)
    (hf_bddBelow : BddBelow (f '' X))
    (ha4 : Bornology.IsBounded X ∨ ∀ M : ℝ, Bornology.IsBounded {x ∈ X | f x ≤ M}) :
    (∃ L_lim : ℝ, Tendsto (fun k ↦
      let s := pLagIter X f c α β η r s₀ k
      pLagrangian f c α β s.x s.z s.lam s.mu) atTop (𝓝 L_lim)) ∧
      Bornology.IsBounded (Set.range fun k ↦ (pLagIter X f c α β η r s₀ k).x) ∧
      Bornology.IsBounded (Set.range fun k ↦ (pLagIter X f c α β η r s₀ k).z) ∧
      Bornology.IsBounded (Set.range fun k ↦ (pLagIter X f c α β η r s₀ k).lam) ∧
      Bornology.IsBounded (Set.range fun k ↦ (pLagIter X f c α β η r s₀ k).mu) := by
  have hrho_pos := rhoParam_pos hα hβ
  have hη_pos : 0 < η := by
    have : 0 ≤ Lp + 2 * rhoParam α β * Lc ^ 2 := by positivity
    linarith
  let s : ℕ → PLagState E F := pLagIter X f c α β η r s₀
  let Lseq : ℕ → ℝ := fun k ↦ pLagrangian f c α β (s k).x (s k).z (s k).lam (s k).mu
  have hdec_simple : ∀ k ≥ 1, Lseq (k + 1) ≤ Lseq k + 2 * (s k).delta / rhoParam α β := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hd := pLagrangian_sufficient_decrease hclosed hconv hα hβ hη_pos hr0 hr1.le hδ₀ hδ₁
      hf_diff hc_diff hc_lip (m + 1)
      (xIter_succ_mem hne hclosed hconv f c α β η r s₀ m)
      (lamIter_succ_eq_lambdaHat X f c α β η r s₀ m)
      (zIter_succ_eq_zHat X f c α β η r s₀ m)
      (hlip_iter (m + 1) hk)
    have hnonneg : 0 ≤ (1 / 2) * (η - Lp - 2 * rhoParam α β * Lc ^ 2) *
        ‖(s (m + 1 + 1)).x - (s (m + 1)).x‖ ^ 2 := by
      have hpos : 0 < η - Lp - 2 * rhoParam α β * Lc ^ 2 := by linarith
      positivity
    dsimp only [Lseq] at hd ⊢
    linarith
  obtain ⟨fMin, hfMin⟩ := hf_bddBelow
  have hf_ge : ∀ x ∈ X, fMin ≤ f x := fun x hx ↦ hfMin ⟨x, hx, rfl⟩
  let M_mu : ℝ := ‖s₀.mu‖ + s₀.delta / (2 * (1 - r))
  have hL_ge : ∀ k ≥ 1, fMin - (1 / (2 * rhoParam α β)) * M_mu ^ 2 ≤ Lseq k := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hxm : (s (m + 1)).x ∈ X := xIter_succ_mem hne hclosed hconv f c α β η r s₀ m
    have hge := pLagrangian_succ_ge_sub_norm_mu_sq X f c hα hβ η hr0 hr1 hδ₀ m
    linarith [hf_ge _ hxm]
  let tail : ℕ → ℝ := fun k ↦ (2 * s₀.delta / (rhoParam α β * (1 - r))) * r ^ k
  have htail_diff : ∀ k : ℕ, tail k - tail (k + 1) = 2 * (s k).delta / rhoParam α β := fun k ↦ by
    have hδk : (s k).delta = r ^ k * s₀.delta := deltaIter_eq X f c α β η r s₀ k
    rw [hδk]
    dsimp only [tail]
    rw [pow_succ]
    have h1mr : 1 - r ≠ 0 := (sub_pos.mpr hr1).ne'
    field_simp [hrho_pos.ne', h1mr]
  have htail_nn : ∀ k : ℕ, 0 ≤ tail k := fun k ↦ by
    have h1mr : 0 < 1 - r := sub_pos.mpr hr1
    dsimp only [tail]
    exact mul_nonneg (div_nonneg (by positivity) (mul_pos hrho_pos h1mr).le) (pow_nonneg hr0 k)
  let A : ℕ → ℝ := fun k ↦ Lseq (k + 1) + tail (k + 1)
  have hA_anti : Antitone A := antitone_nat_of_succ_le fun k ↦ by
    dsimp only [A]
    linarith [hdec_simple (k + 1) (by omega), htail_diff (k + 1)]
  have hA_bdd : BddBelow (Set.range A) := by
    refine ⟨fMin - (1 / (2 * rhoParam α β)) * M_mu ^ 2, ?_⟩
    rintro _ ⟨k, rfl⟩
    dsimp only [A]
    linarith [hL_ge (k + 1) (by omega), htail_nn (k + 1)]
  have hA_tendsto : Tendsto A atTop (𝓝 (⨅ k, A k)) := tendsto_atTop_ciInf hA_anti hA_bdd
  have htail_tendsto : Tendsto (fun k ↦ tail (k + 1)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ ↦ r ^ (k + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp (tendsto_add_atTop_nat 1)
    simpa [tail] using (tendsto_const_nhds.mul hpow)
  have hL_tendsto : Tendsto Lseq atTop (𝓝 (⨅ k, A k)) :=
    (tendsto_add_atTop_iff_nat 1).mp (by simpa [A, sub_zero] using hA_tendsto.sub htail_tendsto)
  have hL_ub : ∀ k ≥ 1, Lseq k ≤ Lseq 1 + tail 1 := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hAm : A m ≤ A 0 := hA_anti (Nat.zero_le m)
    dsimp only [A] at hAm
    rw [zero_add] at hAm
    change Lseq (m + 1) ≤ Lseq 1 + tail 1
    linarith [htail_nn (m + 1)]
  have hx_bdd := isBounded_range_xIter_of_a4 hne hclosed hconv hα hβ hr0 hr1 hδ₀ hL_ub ha4
  have hlam_z := isBounded_range_lam_z_of_x hne hclosed hconv hα hβ hr0 hr1 hδ₀ hc_lip hx_bdd
  exact ⟨⟨⨅ k, A k, hL_tendsto⟩, hx_bdd, hlam_z.2, hlam_z.1,
    isBounded_range_muIter X f c hα hβ η hr0 hr1 hδ₀⟩

omit [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] in
private lemma bddBelow_of_isBounded_lipschitzOnWith_grad
    {X : Set E} (hne : X.Nonempty) (hconv : Convex ℝ X) (hX_bdd : Bornology.IsBounded X)
    {f : E → ℝ} {Lf : ℝ≥0} (hf_diff : ∀ x ∈ X, DifferentiableAt ℝ f x)
    (hf_lip : LipschitzOnWith Lf (gradient f) X) :
    BddBelow (f '' X) := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hX_bdd
  have hx₀_R : ‖x₀‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR hx₀
  have hR_nn : 0 ≤ R := (norm_nonneg x₀).trans hx₀_R
  set D : ℝ := 2 * R
  have hD_nn : 0 ≤ D := by positivity
  refine ⟨f x₀ - (‖gradient f x₀‖ + (Lf : ℝ) * D) * D - ((Lf : ℝ) / 2) * D ^ 2, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hx_R : ‖x‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
  have hdist : ‖x₀ - x‖ ≤ D := by
    calc
      ‖x₀ - x‖ ≤ ‖x₀‖ + ‖x‖ := norm_sub_le x₀ x
      _ ≤ R + R := add_le_add hx₀_R hx_R
      _ = D := by ring
  have hdist' : ‖x - x₀‖ ≤ D := by simpa [norm_sub_rev] using hdist
  have hgrad0 : ∀ (y : E) (hy : y ∈ X),
      gradient (fun u ↦ pLagrangian f (fun _ ↦ (0 : ℝ)) 1 0 u 0 0 0) y = gradient f y := by
    intro y hy
    rw [gradient_pLagrangian_x f (fun _ ↦ (0 : ℝ)) 1 0 0 0 0 (hf_diff y hy)
      (differentiableAt_const 0)]
    simp
  have hdesc := pLagrangian_descent hconv 1 0 (0 : ℝ) 0 0 hf_diff
    (fun _ _ ↦ differentiableAt_const 0)
    (fun y hy w hw ↦ by
      rw [hgrad0 y hy, hgrad0 w hw]
      simpa [dist_eq_norm] using hf_lip.dist_le_mul y hy w hw)
    hx₀ hx
  have hL_eq : ∀ u : E, pLagrangian f (fun _ ↦ (0 : ℝ)) 1 0 u 0 0 0 = f u := fun u ↦ by
    simp [pLagrangian_def]
  have hfun_eq : (fun u ↦ pLagrangian f (fun _ ↦ (0 : ℝ)) 1 0 u 0 0 0) = f := funext hL_eq
  rw [hL_eq x₀, hL_eq x, hfun_eq] at hdesc
  have hgrad_x : ‖gradient f x‖ ≤ ‖gradient f x₀‖ + (Lf : ℝ) * D := by
    have hlip_x : ‖gradient f x - gradient f x₀‖ ≤ (Lf : ℝ) * ‖x - x₀‖ := by
      simpa [dist_eq_norm] using hf_lip.dist_le_mul x hx x₀ hx₀
    calc
      ‖gradient f x‖ ≤ ‖gradient f x₀‖ + ‖gradient f x - gradient f x₀‖ := by
        simpa [sub_add_cancel] using norm_add_le (gradient f x₀) (gradient f x - gradient f x₀)
      _ ≤ ‖gradient f x₀‖ + (Lf : ℝ) * ‖x - x₀‖ := add_le_add le_rfl hlip_x
      _ ≤ ‖gradient f x₀‖ + (Lf : ℝ) * D :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hdist' Lf.coe_nonneg)
  have hinner : ⟪gradient f x, x₀ - x⟫_ℝ ≤ (‖gradient f x₀‖ + (Lf : ℝ) * D) * D := by
    have hcs : ⟪gradient f x, x₀ - x⟫_ℝ ≤ ‖gradient f x‖ * ‖x₀ - x‖ :=
      real_inner_le_norm _ _
    have hmul : ‖gradient f x‖ * ‖x₀ - x‖ ≤ (‖gradient f x₀‖ + (Lf : ℝ) * D) * D :=
      mul_le_mul hgrad_x hdist (norm_nonneg _) (by positivity)
    exact hcs.trans hmul
  have hsq : ((Lf : ℝ) / 2) * ‖x₀ - x‖ ^ 2 ≤ ((Lf : ℝ) / 2) * D ^ 2 := by
    have hpow := pow_le_pow_left₀ (norm_nonneg _) hdist 2
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  linarith only [hdesc, hinner, hsq]

private lemma lip_iter_of_isBounded {X : Set E} (hne : X.Nonempty)
    (hclosed : IsClosed X) (hconv : Convex ℝ X) {f : E → ℝ} {c : E → F} {α β η r : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hr0 : 0 ≤ r) (hr1 : r < 1) {s₀ : PLagState E F}
    (hδ₀ : 0 ≤ s₀.delta) {Lf Lc' : ℝ≥0} {Mc : ℝ}
    (hf_diff : ∀ x ∈ X, DifferentiableAt ℝ f x)
    (hc_diff : ∀ x ∈ X, DifferentiableAt ℝ c x)
    (hf_lip : LipschitzOnWith Lf (gradient f) X)
    (hc_grad_lip : LipschitzOnWith Lc' (fderiv ℝ c) X)
    (hMc : ∀ x ∈ X, ‖c x‖ ≤ Mc) :
    ∀ k ≥ 1, ∀ y ∈ X, ∀ w ∈ X,
      ‖gradient (fun u ↦ pLagrangian f c α β u (pLagIter X f c α β η r s₀ k).z
          (pLagIter X f c α β η r s₀ k).lam (pLagIter X f c α β η r s₀ k).mu) y -
        gradient (fun u ↦ pLagrangian f c α β u (pLagIter X f c α β η r s₀ k).z
          (pLagIter X f c α β η r s₀ k).lam (pLagIter X f c α β η r s₀ k).mu) w‖ ≤
        ((Lf : ℝ) +
          (‖s₀.mu‖ + s₀.delta / (2 * (1 - r)) + rhoParam α β * Mc) * (Lc' : ℝ)) *
          ‖y - w‖ := by
  intro k hk y hy w hw
  have hrho_pos := rhoParam_pos hα hβ
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  set sm := pLagIter X f c α β η r s₀ (m + 1)
  have hxm : sm.x ∈ X := xIter_succ_mem hne hclosed hconv f c α β η r s₀ m
  have hlam_eq : sm.lam = sm.mu + rhoParam α β • c sm.x :=
    lamIter_succ_eq_lambdaHat X f c α β η r s₀ m
  have hmu_le := norm_muIter_le X f c hα hβ η hr0 hr1 hδ₀ (m + 1)
  have hlam_le : ‖sm.lam‖ ≤ ‖s₀.mu‖ + s₀.delta / (2 * (1 - r)) + rhoParam α β * Mc := by
    rw [hlam_eq]
    calc
      ‖sm.mu + rhoParam α β • c sm.x‖
          ≤ ‖sm.mu‖ + ‖rhoParam α β • c sm.x‖ := norm_add_le _ _
      _ = ‖sm.mu‖ + rhoParam α β * ‖c sm.x‖ := by rw [norm_smul, Real.norm_of_nonneg hrho_pos.le]
      _ ≤ ‖s₀.mu‖ + s₀.delta / (2 * (1 - r)) + rhoParam α β * Mc :=
        add_le_add hmu_le (mul_le_mul_of_nonneg_left (hMc sm.x hxm) hrho_pos.le)
  have hgrad_lip := lipschitzOnWith_grad_pLagrangian α β sm.z sm.lam sm.mu hf_diff hc_diff
    hf_lip hc_grad_lip
  have hdist := hgrad_lip.dist_le_mul y hy w hw
  rw [dist_eq_norm, dist_eq_norm] at hdist
  simp only [NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal _ (norm_nonneg _)] at hdist
  have hle_Lp : (Lf : ℝ) + ‖sm.lam‖ * (Lc' : ℝ) ≤
      (Lf : ℝ) + (‖s₀.mu‖ + s₀.delta / (2 * (1 - r)) + rhoParam α β * Mc) * (Lc' : ℝ) :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_right hlam_le Lc'.coe_nonneg)
  exact hdist.trans (mul_le_mul_of_nonneg_right hle_Lp (norm_nonneg _))

omit [InnerProductSpace ℝ F] [CompleteSpace F] in
private lemma bounded_setup_bounds {X : Set E} (hne : X.Nonempty) (hconv : Convex ℝ X)
    (hX_bdd : Bornology.IsBounded X) {f : E → ℝ} {c : E → F} {α β r : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hr1 : r < 1) {s₀ : PLagState E F} (hδ₀ : 0 ≤ s₀.delta)
    {Lf : ℝ≥0} (Lc' : ℝ≥0) {Mc : ℝ}
    (hf_diff : ∀ x ∈ X, DifferentiableAt ℝ f x)
    (hf_lip : LipschitzOnWith Lf (gradient f) X)
    (hMc : ∀ x ∈ X, ‖c x‖ ≤ Mc) :
    0 ≤ (Lf : ℝ) + (‖s₀.mu‖ + s₀.delta / (2 * (1 - r)) + rhoParam α β * Mc) * (Lc' : ℝ) ∧
      BddBelow (f '' X) := by
  have hrho_pos := rhoParam_pos hα hβ
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  have hmc_nn : 0 ≤ Mc := by obtain ⟨x₀, hx₀⟩ := hne; exact (norm_nonneg _).trans (hMc x₀ hx₀)
  exact ⟨by positivity, bddBelow_of_isBounded_lipschitzOnWith_grad hne hconv hX_bdd hf_diff hf_lip⟩

/-- Specialization of `pLagrangian_tendsto_and_bounded` to bounded `X`: an explicit uniform
Lipschitz constant `L_p` on `X` and objective lower bound follow directly from Lipschitzness of
`∇f`, `Dc`, and `c` together with a bound `Mc` on `‖c x‖` over `X`. -/
theorem pLagrangian_tendsto_and_bounded_of_isBounded {X : Set E} (hne : X.Nonempty)
    (hclosed : IsClosed X) (hconv : Convex ℝ X) (hX_bdd : Bornology.IsBounded X)
    {f : E → ℝ} {c : E → F} {α β η r : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hr0 : 0 ≤ r) (hr1 : r < 1) {s₀ : PLagState E F} (hδ₀ : 0 ≤ s₀.delta) (hδ₁ : s₀.delta ≤ 1)
    {Lf Lc' : ℝ≥0} {Lc : ℝ}
    (hf_diff : ∀ x ∈ X, DifferentiableAt ℝ f x)
    (hc_diff : ∀ x ∈ X, DifferentiableAt ℝ c x)
    (hf_lip : LipschitzOnWith Lf (gradient f) X)
    (hc_grad_lip : LipschitzOnWith Lc' (fderiv ℝ c) X)
    (hc_lip : ∀ x ∈ X, ∀ y ∈ X, ‖c x - c y‖ ≤ Lc * ‖x - y‖)
    (hη_gt : ∃ Mc : ℝ, (∀ x ∈ X, ‖c x‖ ≤ Mc) ∧
      ((Lf : ℝ) + (‖s₀.mu‖ + s₀.delta / (2 * (1 - r)) + rhoParam α β * Mc) * (Lc' : ℝ)) +
        2 * rhoParam α β * Lc ^ 2 < η) :
    (∃ L_lim : ℝ, Tendsto (fun k ↦
      let s := pLagIter X f c α β η r s₀ k
      pLagrangian f c α β s.x s.z s.lam s.mu) atTop (𝓝 L_lim)) ∧
      Bornology.IsBounded (Set.range fun k ↦ (pLagIter X f c α β η r s₀ k).x) ∧
      Bornology.IsBounded (Set.range fun k ↦ (pLagIter X f c α β η r s₀ k).z) ∧
      Bornology.IsBounded (Set.range fun k ↦ (pLagIter X f c α β η r s₀ k).lam) ∧
      Bornology.IsBounded (Set.range fun k ↦ (pLagIter X f c α β η r s₀ k).mu) := by
  rcases hη_gt with ⟨Mc, hMc, hη⟩
  have hsetup := bounded_setup_bounds hne hconv hX_bdd hα hβ hr1 hδ₀ Lc' hf_diff hf_lip hMc
  exact pLagrangian_tendsto_and_bounded hne hclosed hconv hα hβ hr0 hr1 hδ₀ hδ₁ hsetup.1 hη
    hf_diff hc_diff hc_lip
    (lip_iter_of_isBounded hne hclosed hconv hα hβ hr0 hr1 hδ₀ hf_diff hc_diff hf_lip
      hc_grad_lip hMc)
    hsetup.2 (Or.inl hX_bdd)

private lemma tendsto_norm_zero_of_summable_sq {H : Type*} [NormedAddCommGroup H] {u : ℕ → H}
    (hu : Summable fun k ↦ ‖u k‖ ^ 2) : Tendsto (fun k ↦ ‖u k‖) atTop (𝓝 0) := by
  have hsq : Tendsto (fun k ↦ ‖u k‖ ^ 2) atTop (𝓝 0) := hu.tendsto_atTop_zero
  have hsqrt : Tendsto (fun k ↦ √(‖u k‖ ^ 2)) atTop (𝓝 √0) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

/-- On nonempty closed convex `X`, under differentiability of `f` and `c`, Lipschitz continuity of
`c`, uniform Lipschitz constant `L_p` along iterates `k ≥ 1`, step-size condition
`η > L_p + 2 * ρ * L_c ^ 2`, and `BddBelow (f '' X)`, the squared successive differences of
`x_k`, `z_k`, `λ_k`, and `μ_k` are summable and all four difference norms tend to `0`. -/
theorem summable_and_tendsto_norm_iter_succ_sub_zero {X : Set E} (hne : X.Nonempty)
    (hclosed : IsClosed X) (hconv : Convex ℝ X) {f : E → ℝ} {c : E → F} {α β η r : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hr0 : 0 ≤ r) (hr1 : r < 1)
    {s₀ : PLagState E F} (hδ₀ : 0 ≤ s₀.delta) (hδ₁ : s₀.delta ≤ 1)
    {Lc Lp : ℝ} (hLp_nn : 0 ≤ Lp) (hη_gt : Lp + 2 * rhoParam α β * Lc ^ 2 < η)
    (hf_diff : ∀ x ∈ X, DifferentiableAt ℝ f x)
    (hc_diff : ∀ x ∈ X, DifferentiableAt ℝ c x)
    (hc_lip : ∀ x ∈ X, ∀ y ∈ X, ‖c x - c y‖ ≤ Lc * ‖x - y‖)
    (hlip_iter : ∀ k ≥ 1, ∀ y ∈ X, ∀ w ∈ X,
      ‖gradient (fun u ↦ pLagrangian f c α β u (pLagIter X f c α β η r s₀ k).z
          (pLagIter X f c α β η r s₀ k).lam (pLagIter X f c α β η r s₀ k).mu) y -
        gradient (fun u ↦ pLagrangian f c α β u (pLagIter X f c α β η r s₀ k).z
          (pLagIter X f c α β η r s₀ k).lam (pLagIter X f c α β η r s₀ k).mu) w‖ ≤
        Lp * ‖y - w‖)
    (hf_bddBelow : BddBelow (f '' X)) :
    let s := pLagIter X f c α β η r s₀
    (Summable (fun k ↦ ‖(s (k + 1)).x - (s k).x‖ ^ 2) ∧
      Summable (fun k ↦ ‖(s (k + 1)).z - (s k).z‖ ^ 2) ∧
      Summable (fun k ↦ ‖(s (k + 1)).lam - (s k).lam‖ ^ 2) ∧
      Summable (fun k ↦ ‖(s (k + 1)).mu - (s k).mu‖ ^ 2)) ∧
    (Tendsto (fun k ↦ ‖(s (k + 1)).x - (s k).x‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖(s (k + 1)).z - (s k).z‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖(s (k + 1)).lam - (s k).lam‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖(s (k + 1)).mu - (s k).mu‖) atTop (𝓝 0)) := by
  intro s
  have hrho_pos := rhoParam_pos hα hβ
  have hC_pos : 0 < (1 / 2) * (η - Lp - 2 * rhoParam α β * Lc ^ 2) := by
    have : 0 < η - Lp - 2 * rhoParam α β * Lc ^ 2 := by linarith
    positivity
  have hη_pos : 0 < η := by
    have : 0 ≤ Lp + 2 * rhoParam α β * Lc ^ 2 := by positivity
    linarith
  let C : ℝ := (1 / 2) * (η - Lp - 2 * rhoParam α β * Lc ^ 2)
  let Lseq : ℕ → ℝ := fun k ↦ pLagrangian f c α β (s k).x (s k).z (s k).lam (s k).mu
  obtain ⟨fMin, hfMin⟩ := hf_bddBelow
  have hf_ge : ∀ x ∈ X, fMin ≤ f x := fun x hx ↦ hfMin ⟨x, hx, rfl⟩
  let M_mu : ℝ := ‖s₀.mu‖ + s₀.delta / (2 * (1 - r))
  have hL_ge : ∀ k ≥ 1, fMin - (1 / (2 * rhoParam α β)) * M_mu ^ 2 ≤ Lseq k := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hxm : (s (m + 1)).x ∈ X := xIter_succ_mem hne hclosed hconv f c α β η r s₀ m
    have hge := pLagrangian_succ_ge_sub_norm_mu_sq X f c hα hβ η hr0 hr1 hδ₀ m
    linarith [hf_ge _ hxm]
  have hdec : ∀ m : ℕ, C * ‖(s (m + 2)).x - (s (m + 1)).x‖ ^ 2 ≤
      Lseq (m + 1) - Lseq (m + 2) + 2 * (s (m + 1)).delta / rhoParam α β := fun m ↦ by
    have hd := pLagrangian_sufficient_decrease hclosed hconv hα hβ hη_pos hr0 hr1.le hδ₀ hδ₁
      hf_diff hc_diff hc_lip (m + 1)
      (xIter_succ_mem hne hclosed hconv f c α β η r s₀ m)
      (lamIter_succ_eq_lambdaHat X f c α β η r s₀ m)
      (zIter_succ_eq_zHat X f c α β η r s₀ m)
      (hlip_iter (m + 1) (by omega))
    dsimp only [C, Lseq] at hd ⊢
    linarith
  have hsum_le : ∀ N : ℕ, ∑ m ∈ Finset.range N, ‖(s (m + 2)).x - (s (m + 1)).x‖ ^ 2 ≤
      (Lseq 1 - (fMin - (1 / (2 * rhoParam α β)) * M_mu ^ 2) +
        (2 * s₀.delta / rhoParam α β) * (1 - r)⁻¹) / C := by
    intro N
    have htel : C * ∑ m ∈ Finset.range N, ‖(s (m + 2)).x - (s (m + 1)).x‖ ^ 2 ≤
        Lseq 1 - Lseq (N + 1) + ∑ m ∈ Finset.range N, 2 * (s (m + 1)).delta / rhoParam α β := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, mul_add, Finset.sum_range_succ]
        have hstep := hdec N
        linarith
    have hgeom : ∑ m ∈ Finset.range N, 2 * (s (m + 1)).delta / rhoParam α β ≤
        (2 * s₀.delta / rhoParam α β) * (1 - r)⁻¹ := by
      have hrew : ∑ m ∈ Finset.range N, 2 * (s (m + 1)).delta / rhoParam α β =
          (2 * s₀.delta / rhoParam α β) * ∑ m ∈ Finset.range N, r ^ (m + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hδ : (s (m + 1)).delta = r ^ (m + 1) * s₀.delta :=
          deltaIter_eq X f c α β η r s₀ (m + 1)
        rw [hδ]; ring
      have hpow_le : ∑ m ∈ Finset.range N, r ^ (m + 1) ≤ (1 - r)⁻¹ := by
        have hle_sum :
            ∑ m ∈ Finset.range N, r ^ (m + 1) ≤ ∑ m ∈ Finset.range (N + 1), r ^ m := by
          rw [Finset.sum_range_succ']
          linarith [pow_nonneg hr0 0]
        have hgeom_eq : (∑ m ∈ Finset.range (N + 1), r ^ m) * (1 - r) = 1 - r ^ (N + 1) :=
          geom_sum_mul_neg r (N + 1)
        have h1mr : 0 < 1 - r := sub_pos.mpr hr1
        have hbound : ∑ m ∈ Finset.range (N + 1), r ^ m ≤ (1 - r)⁻¹ := by
          rw [← one_div, le_div_iff₀ h1mr, hgeom_eq]
          linarith [pow_nonneg hr0 (N + 1)]
        exact hle_sum.trans hbound
      rw [hrew]
      exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
    rw [le_div_iff₀ hC_pos, mul_comm]
    dsimp only [C] at htel
    linarith [hL_ge (N + 1) (by omega)]
  have hx_shift : Summable fun k ↦ ‖(s (k + 2)).x - (s (k + 1)).x‖ ^ 2 :=
    summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hsum_le
  have hx_sum : Summable fun k ↦ ‖(s (k + 1)).x - (s k).x‖ ^ 2 :=
    (summable_nat_add_iff 1).mp (by simpa [Nat.add_assoc] using hx_shift)
  have hdelta_sum : Summable fun k ↦ (s k).delta := by
    have heq : (fun k ↦ (s k).delta) = fun k ↦ r ^ k * s₀.delta :=
      funext (deltaIter_eq X f c α β η r s₀)
    rw [heq]
    exact (summable_geometric_of_lt_one hr0 hr1).mul_right s₀.delta
  have hmu_sum : Summable fun k ↦ ‖(s (k + 1)).mu - (s k).mu‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦
      let h := norm_muIter_succ_sub_sq_le X f c hα hβ η hr0 hr1.le hδ₀ hδ₁ k
      h.1.trans h.2) hdelta_sum
  have hlam_shift : Summable fun k ↦ ‖(s (k + 2)).lam - (s (k + 1)).lam‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      ((hx_shift.mul_left (2 * (rhoParam α β) ^ 2 * Lc ^ 2)).add
        (((summable_nat_add_iff 1).mpr hdelta_sum).mul_left 2))
    exact norm_lamIter_succ_sub_sq_le hne hclosed hconv f hα hβ η hr0 hr1.le hδ₀ hδ₁ hc_lip (k + 1)
      (xIter_succ_mem hne hclosed hconv f c α β η r s₀ k)
      (lamIter_succ_eq_lambdaHat X f c α β η r s₀ k)
  have hlam_sum : Summable fun k ↦ ‖(s (k + 1)).lam - (s k).lam‖ ^ 2 :=
    (summable_nat_add_iff 1).mp (by simpa [Nat.add_assoc] using hlam_shift)
  have hz_shift : Summable fun k ↦ ‖(s (k + 2)).z - (s (k + 1)).z‖ ^ 2 := by
    have hmu_shift : Summable fun k ↦ ‖(s (k + 2)).mu - (s (k + 1)).mu‖ ^ 2 :=
      (summable_nat_add_iff 1).mpr hmu_sum
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      ((hlam_shift.add hmu_shift).mul_left (2 * α⁻¹ ^ 2))
    have hz1 : (s (k + 1)).z = α⁻¹ • ((s (k + 1)).lam - (s (k + 1)).mu) :=
      zIter_succ_eq_zHat X f c α β η r s₀ k
    have hz2 : (s (k + 2)).z = α⁻¹ • ((s (k + 2)).lam - (s (k + 2)).mu) :=
      zIter_succ_eq_zHat X f c α β η r s₀ (k + 1)
    have hdiff : (s (k + 2)).z - (s (k + 1)).z =
        α⁻¹ • (((s (k + 2)).lam - (s (k + 1)).lam) - ((s (k + 2)).mu - (s (k + 1)).mu)) := by
      rw [hz1, hz2, ← smul_sub]
      congr 1
      abel
    rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hα).le, mul_pow]
    have hsub := norm_add_sq_le_two_mul_sq_add ((s (k + 2)).lam - (s (k + 1)).lam)
      (-((s (k + 2)).mu - (s (k + 1)).mu))
    rw [norm_neg, ← sub_eq_add_neg] at hsub
    nlinarith [sq_nonneg α⁻¹]
  have hz_sum : Summable fun k ↦ ‖(s (k + 1)).z - (s k).z‖ ^ 2 :=
    (summable_nat_add_iff 1).mp (by simpa [Nat.add_assoc] using hz_shift)
  exact ⟨⟨hx_sum, hz_sum, hlam_sum, hmu_sum⟩,
    tendsto_norm_zero_of_summable_sq hx_sum,
    tendsto_norm_zero_of_summable_sq hz_sum,
    tendsto_norm_zero_of_summable_sq hlam_sum,
    tendsto_norm_zero_of_summable_sq hmu_sum⟩

end ConvergenceAndBoundedness

/-! ### 5. Limit-Point Existence, Primal Stationarity, and Conditional KKT (Theorem 2) -/

section LimitPoints

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

private lemma tendsto_add_one_of_tendsto_norm_sub {H : Type*} [NormedAddCommGroup H]
    {u : ℕ → H} {uBar : H} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hu : Tendsto (fun j ↦ u (φ j)) atTop (𝓝 uBar))
    (hdu : Tendsto (fun k ↦ ‖u (k + 1) - u k‖) atTop (𝓝 0)) :
    Tendsto (fun j ↦ u (φ j + 1)) atTop (𝓝 uBar) := by
  have hd_sub : Tendsto (fun j ↦ u (φ j + 1) - u (φ j)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (hdu.comp hφ.tendsto_atTop)
  simpa using hu.add hd_sub

/-- Every limit point `(x̄, z̄, λ̄, μ̄)` of `{(x_k, z_k, λ_k, μ_k)}` satisfies `x̄ ∈ X`, the
normal-cone inclusion `-(∇f(x̄) + (Dc(x̄))^* λ̄) ∈ N_X(x̄)` (equivalently
`x̄ = P_X[x̄ - η⁻¹ ∇_x L_β(x̄, z̄, λ̄, μ̄)]`), and the multiplier/perturbation identities
`λ̄ - μ̄ = ρ • c(x̄)` and `z̄ = ẑ(λ̄, μ̄)`. -/
theorem limitPoint_stationary_of_pLagIter {X : Set E} (hne : X.Nonempty) (hclosed : IsClosed X)
    (hconv : Convex ℝ X) {f : E → ℝ} {c : E → F} {α β η r : ℝ} (hη : 0 < η)
    (hf_diff : ∀ x ∈ X, DifferentiableAt ℝ f x)
    (hc_diff : ∀ x ∈ X, DifferentiableAt ℝ c x)
    (hgrad_f_cont : ContinuousOn (gradient f) X)
    (hfderiv_c_cont : ContinuousOn (fderiv ℝ c) X)
    (hc_cont : ContinuousOn c X)
    {s₀ : PLagState E F}
    (hdiff_x : Tendsto (fun k ↦ ‖(pLagIter X f c α β η r s₀ (k + 1)).x -
      (pLagIter X f c α β η r s₀ k).x‖) atTop (𝓝 0))
    {xBar : E} {zBar lamBar muBar : F} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hx_lim : Tendsto (fun j ↦ (pLagIter X f c α β η r s₀ (φ j)).x) atTop (𝓝 xBar))
    (hz_lim : Tendsto (fun j ↦ (pLagIter X f c α β η r s₀ (φ j)).z) atTop (𝓝 zBar))
    (hlam_lim : Tendsto (fun j ↦ (pLagIter X f c α β η r s₀ (φ j)).lam) atTop (𝓝 lamBar))
    (hmu_lim : Tendsto (fun j ↦ (pLagIter X f c α β η r s₀ (φ j)).mu) atTop (𝓝 muBar)) :
    xBar ∈ X ∧
      -(gradient f xBar + (fderiv ℝ c xBar).adjoint lamBar) ∈ Optimization.normalCone X xBar ∧
      lamBar - muBar = rhoParam α β • c xBar ∧
      zBar = zHat α lamBar muBar := by
  let s := pLagIter X f c α β η r s₀
  have hx_succ_lim : Tendsto (fun j ↦ (s (φ j + 1)).x) atTop (𝓝 xBar) :=
    tendsto_add_one_of_tendsto_norm_sub (u := fun k ↦ (s k).x) hφ hx_lim hdiff_x
  have hx_ev_mem : ∀ᶠ j in atTop, (s (φ j)).x ∈ X := by
    refine eventually_atTop.mpr ⟨1, fun j hj ↦ ?_⟩
    have hφj : 1 ≤ φ j := hj.trans (hφ.id_le j)
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : φ j ≠ 0)
    change (pLagIter X f c α β η r s₀ (φ j)).x ∈ X
    rw [hm]
    exact xIter_succ_mem hne hclosed hconv f c α β η r s₀ m
  have hxBar : xBar ∈ X := hclosed.mem_of_tendsto hx_lim hx_ev_mem
  have hx_within : Tendsto (fun j ↦ (s (φ j)).x) atTop (𝓝[X] xBar) :=
    tendsto_nhdsWithin_iff.mpr ⟨hx_lim, hx_ev_mem⟩
  have hgrad_f_lim : Tendsto (fun j ↦ gradient f (s (φ j)).x) atTop (𝓝 (gradient f xBar)) :=
    (hgrad_f_cont.continuousWithinAt hxBar).tendsto.comp hx_within
  have hfderiv_c_lim :
      Tendsto (fun j ↦ fderiv ℝ c (s (φ j)).x) atTop (𝓝 (fderiv ℝ c xBar)) :=
    (hfderiv_c_cont.continuousWithinAt hxBar).tendsto.comp hx_within
  have hadj_lim : Tendsto (fun j ↦ (fderiv ℝ c (s (φ j)).x).adjoint (s (φ j)).lam) atTop
      (𝓝 ((fderiv ℝ c xBar).adjoint lamBar)) := by
    have hcont_adj : Continuous (fun p : (E →L[ℝ] F) × F ↦ p.1.adjoint p.2) :=
      ((LinearIsometryEquiv.continuous ContinuousLinearMap.adjoint).comp
        continuous_fst).clm_apply continuous_snd
    exact (hcont_adj.continuousAt.tendsto).comp (hfderiv_c_lim.prodMk_nhds hlam_lim)
  have hgx_lim : Tendsto
      (fun j ↦ gradient (fun y ↦ pLagrangian f c α β y (s (φ j)).z (s (φ j)).lam (s (φ j)).mu)
        (s (φ j)).x) atTop
      (𝓝 (gradient f xBar + (fderiv ℝ c xBar).adjoint lamBar)) := by
    have hev : ∀ᶠ j in atTop,
        gradient (fun y ↦ pLagrangian f c α β y (s (φ j)).z (s (φ j)).lam (s (φ j)).mu)
          (s (φ j)).x =
        gradient f (s (φ j)).x + (fderiv ℝ c (s (φ j)).x).adjoint (s (φ j)).lam := by
      filter_upwards [hx_ev_mem] with j hj
      exact gradient_pLagrangian_x f c α β _ _ _ (hf_diff _ hj) (hc_diff _ hj)
    exact (hgrad_f_lim.add hadj_lim).congr' (hev.mono fun _ h ↦ h.symm)
  have hproj_lim : Tendsto (fun j ↦ (s (φ j + 1)).x) atTop
      (𝓝 (Optimization.metricProj X
        (xBar - η⁻¹ • (gradient f xBar + (fderiv ℝ c xBar).adjoint lamBar)))) := by
    have harg : Tendsto (fun j ↦ (s (φ j)).x - η⁻¹ •
        gradient (fun y ↦ pLagrangian f c α β y (s (φ j)).z (s (φ j)).lam (s (φ j)).mu)
          (s (φ j)).x) atTop
        (𝓝 (xBar - η⁻¹ • (gradient f xBar + (fderiv ℝ c xBar).adjoint lamBar))) :=
      hx_lim.sub (tendsto_const_nhds.smul hgx_lim)
    exact ((Optimization.continuous_metricProj X).tendsto _).comp harg
  have hproj_eq : xBar = Optimization.metricProj X
      (xBar - η⁻¹ • (gradient f xBar + (fderiv ℝ c xBar).adjoint lamBar)) :=
    tendsto_nhds_unique hx_succ_lim hproj_lim
  have hnormal : -(gradient f xBar + (fderiv ℝ c xBar).adjoint lamBar) ∈
      Optimization.normalCone X xBar := by
    set g : E := gradient f xBar + (fderiv ℝ c xBar).adjoint lamBar
    have htfae := Optimization.criticality_tfae hclosed hconv hxBar (η⁻¹ • g)
    have hsmul : -(η⁻¹ • g) ∈ Optimization.normalCone X xBar :=
      (htfae.out 1 3).mp hproj_eq.symm
    rw [← smul_neg] at hsmul
    simpa [smul_smul, hη.ne'] using Optimization.smul_mem_normalCone hη.le hsmul
  have hc_lim : Tendsto (fun j ↦ c (s (φ j)).x) atTop (𝓝 (c xBar)) :=
    (hc_cont.continuousWithinAt hxBar).tendsto.comp hx_within
  have hlam_ev : ∀ᶠ j in atTop,
      (s (φ j)).lam = (s (φ j)).mu + rhoParam α β • c (s (φ j)).x := by
    refine eventually_atTop.mpr ⟨1, fun j hj ↦ ?_⟩
    have hφj : 1 ≤ φ j := hj.trans (hφ.id_le j)
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : φ j ≠ 0)
    change (pLagIter X f c α β η r s₀ (φ j)).lam =
      (pLagIter X f c α β η r s₀ (φ j)).mu +
        rhoParam α β • c (pLagIter X f c α β η r s₀ (φ j)).x
    rw [hm]
    exact lamIter_succ_eq_lambdaHat X f c α β η r s₀ m
  have hlam_rel_lim : lamBar = muBar + rhoParam α β • c xBar := by
    have h1 : Tendsto (fun j ↦ (s (φ j)).mu + rhoParam α β • c (s (φ j)).x)
        atTop (𝓝 lamBar) := hlam_lim.congr' hlam_ev
    have h2 : Tendsto (fun j ↦ (s (φ j)).mu + rhoParam α β • c (s (φ j)).x)
        atTop (𝓝 (muBar + rhoParam α β • c xBar)) :=
      hmu_lim.add (tendsto_const_nhds.smul hc_lim)
    exact tendsto_nhds_unique h1 h2
  have hz_ev : ∀ᶠ j in atTop,
      (s (φ j)).z = α⁻¹ • ((s (φ j)).lam - (s (φ j)).mu) := by
    refine eventually_atTop.mpr ⟨1, fun j hj ↦ ?_⟩
    have hφj : 1 ≤ φ j := hj.trans (hφ.id_le j)
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : φ j ≠ 0)
    change (pLagIter X f c α β η r s₀ (φ j)).z =
      zHat α (pLagIter X f c α β η r s₀ (φ j)).lam (pLagIter X f c α β η r s₀ (φ j)).mu
    rw [hm]
    exact zIter_succ_eq_zHat X f c α β η r s₀ m
  have hz_rel_lim : zBar = zHat α lamBar muBar := by
    have h1 : Tendsto (fun j ↦ α⁻¹ • ((s (φ j)).lam - (s (φ j)).mu))
        atTop (𝓝 zBar) := hz_lim.congr' hz_ev
    have h2 : Tendsto (fun j ↦ α⁻¹ • ((s (φ j)).lam - (s (φ j)).mu))
        atTop (𝓝 (zHat α lamBar muBar)) :=
      tendsto_const_nhds.smul (hlam_lim.sub hmu_lim)
    exact tendsto_nhds_unique h1 h2
  exact ⟨hxBar, hnormal, sub_eq_of_eq_add' hlam_rel_lim, hz_rel_lim⟩

/-- Characterization of KKT optimality at any limit point `(x̄, z̄, λ̄, μ̄)` satisfying the
conclusions of `limitPoint_stationary_of_pLagIter`:
`IsKKTPoint X f c x̄ λ̄ ↔ c(x̄) = 0 ↔ z̄ = 0 ↔ λ̄ = μ̄`. -/
theorem limitPoint_isKKTPoint_iff {X : Set E} {f : E → ℝ} {c : E → F} {α β : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) {xBar : E} {zBar lamBar muBar : F}
    (hstat : -(gradient f xBar + (fderiv ℝ c xBar).adjoint lamBar) ∈
      Optimization.normalCone X xBar)
    (hlam_mu : lamBar - muBar = rhoParam α β • c xBar)
    (hz_eq : zBar = zHat α lamBar muBar) :
    List.TFAE
      [ IsKKTPoint X f c xBar lamBar,
        c xBar = 0,
        zBar = 0,
        lamBar = muBar ] := by
  have hrho_ne : rhoParam α β ≠ 0 := (rhoParam_pos hα hβ).ne'
  tfae_have 1 ↔ 2 := by
    rw [isKKTPoint_iff]
    exact ⟨fun h ↦ h.1, fun hc ↦ ⟨hc, hstat⟩⟩
  tfae_have 2 ↔ 4 := by
    rw [← sub_eq_zero (a := lamBar), hlam_mu, smul_eq_zero, or_iff_right hrho_ne]
  tfae_have 3 ↔ 4 := by
    rw [hz_eq, zHat_def, smul_eq_zero, or_iff_right (inv_ne_zero hα.ne'), sub_eq_zero]
  tfae_finish

/-- Conditional KKT convergence at any limit point: if in addition
`‖z_{k+1}‖ ≤ C * ‖z_{k+1} - z_k‖` for all `k` (and `‖z_{k+1} - z_k‖ → 0`), then any limit point
`(x̄, z̄, λ̄, μ̄)` satisfies `IsKKTPoint X f c x̄ λ̄`, `z̄ = 0`, and `λ̄ = μ̄`. -/
theorem limitPoint_isKKTPoint_of_zBound {X : Set E} (hne : X.Nonempty) (hclosed : IsClosed X)
    (hconv : Convex ℝ X) {f : E → ℝ} {c : E → F} {α β η r : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hη : 0 < η)
    (hf_diff : ∀ x ∈ X, DifferentiableAt ℝ f x)
    (hc_diff : ∀ x ∈ X, DifferentiableAt ℝ c x)
    (hgrad_f_cont : ContinuousOn (gradient f) X)
    (hfderiv_c_cont : ContinuousOn (fderiv ℝ c) X)
    (hc_cont : ContinuousOn c X)
    {s₀ : PLagState E F}
    (hdiff_x : Tendsto (fun k ↦ ‖(pLagIter X f c α β η r s₀ (k + 1)).x -
      (pLagIter X f c α β η r s₀ k).x‖) atTop (𝓝 0))
    (hdiff_z : Tendsto (fun k ↦ ‖(pLagIter X f c α β η r s₀ (k + 1)).z -
      (pLagIter X f c α β η r s₀ k).z‖) atTop (𝓝 0))
    (hz_bound : ∃ C : ℝ, ∀ k, ‖(pLagIter X f c α β η r s₀ (k + 1)).z‖ ≤
      C * ‖(pLagIter X f c α β η r s₀ (k + 1)).z - (pLagIter X f c α β η r s₀ k).z‖)
    {xBar : E} {zBar lamBar muBar : F} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hx_lim : Tendsto (fun j ↦ (pLagIter X f c α β η r s₀ (φ j)).x) atTop (𝓝 xBar))
    (hz_lim : Tendsto (fun j ↦ (pLagIter X f c α β η r s₀ (φ j)).z) atTop (𝓝 zBar))
    (hlam_lim : Tendsto (fun j ↦ (pLagIter X f c α β η r s₀ (φ j)).lam) atTop (𝓝 lamBar))
    (hmu_lim : Tendsto (fun j ↦ (pLagIter X f c α β η r s₀ (φ j)).mu) atTop (𝓝 muBar)) :
    IsKKTPoint X f c xBar lamBar ∧ zBar = 0 ∧ lamBar = muBar := by
  obtain ⟨_, hstat, hlam_mu, hz_eq⟩ := limitPoint_stationary_of_pLagIter hne hclosed hconv
    hη hf_diff hc_diff hgrad_f_cont hfderiv_c_cont hc_cont hdiff_x hφ hx_lim hz_lim
    hlam_lim hmu_lim
  rcases hz_bound with ⟨C, hC⟩
  have hz_norm_zero : Tendsto (fun k ↦ ‖(pLagIter X f c α β η r s₀ (k + 1)).z‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_const_nhds.mul hdiff_z) (fun _ ↦ norm_nonneg _) hC
  have hz_succ_zero : Tendsto (fun k ↦ (pLagIter X f c α β η r s₀ (k + 1)).z) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hz_norm_zero
  have hz_zero : Tendsto (fun k ↦ (pLagIter X f c α β η r s₀ k).z) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mp hz_succ_zero
  have hzBar0 : zBar = 0 := tendsto_nhds_unique hz_lim (hz_zero.comp hφ.tendsto_atTop)
  have htfae := limitPoint_isKKTPoint_iff hα hβ hstat hlam_mu hz_eq
  exact ⟨(htfae.out 1 3).mpr hzBar0, hzBar0, (htfae.out 4 3).mpr hzBar0⟩

end LimitPoints

private lemma bddBelow_of_a4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {X : Set E} (hclosed : IsClosed X) {f : E → ℝ}
    (hf_diff : ∀ x ∈ X, DifferentiableAt ℝ f x)
    (ha4 : Bornology.IsBounded X ∨
      (BddBelow (f '' X) ∧ ∀ M : ℝ, Bornology.IsBounded {x ∈ X | f x ≤ M})) :
    BddBelow (f '' X) := by
  rcases ha4 with hX_bdd | ⟨hf_bdd, _⟩
  · exact (Metric.isCompact_of_isClosed_isBounded hclosed hX_bdd).bddBelow_image
      fun x hx ↦ (hf_diff x hx).continuousAt.continuousWithinAt
  · exact hf_bdd

section SubsequentialConvergence

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [ProperSpace F]

omit [InnerProductSpace ℝ E] [ProperSpace E] [InnerProductSpace ℝ F] [ProperSpace F] in
private lemma continuousOn_of_norm_sub_le {X : Set E} {c : E → F} {Lc : ℝ}
    (hc_lip : ∀ x ∈ X, ∀ y ∈ X, ‖c x - c y‖ ≤ Lc * ‖x - y‖) : ContinuousOn c X := by
  have hlip : LipschitzOnWith (Real.toNNReal (max Lc 0)) c X := by
    refine lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (le_max_right Lc 0)]
    exact (hc_lip x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_left Lc 0) (norm_nonneg _))
  exact hlip.continuousOn

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [ProperSpace F] in
private lemma eta_pos_of_lt {α β Lc Lp η : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hLp_nn : 0 ≤ Lp)
    (hη_gt : Lp + 2 * rhoParam α β * Lc ^ 2 < η) : 0 < η := by
  have : 0 ≤ Lp + 2 * rhoParam α β * Lc ^ 2 := by
    have hrho_pos := rhoParam_pos hα hβ
    positivity
  linarith

/-- In proper Hilbert spaces `E` and `F`, under boundedness of `pLagIter`, the iterate sequence
`{(x_k, z_k, λ_k, μ_k)}` has at least one convergent subsequence
`(x_{φ j}, z_{φ j}, λ_{φ j}, μ_{φ j}) → (x̄, z̄, λ̄, μ̄)`. -/
theorem exists_subseq_tendsto_pLagIter
    {X : Set E} (hne : X.Nonempty) (hclosed : IsClosed X) (hconv : Convex ℝ X)
    {f : E → ℝ} {c : E → F} {α β η r : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hr0 : 0 ≤ r) (hr1 : r < 1)
    {s₀ : PLagState E F} (hδ₀ : 0 ≤ s₀.delta) (hδ₁ : s₀.delta ≤ 1)
    {Lc Lp : ℝ} (hLp_nn : 0 ≤ Lp) (hη_gt : Lp + 2 * rhoParam α β * Lc ^ 2 < η)
    (hf_diff : ∀ x ∈ X, DifferentiableAt ℝ f x)
    (hc_diff : ∀ x ∈ X, DifferentiableAt ℝ c x)
    (hc_lip : ∀ x ∈ X, ∀ y ∈ X, ‖c x - c y‖ ≤ Lc * ‖x - y‖)
    (hlip_iter : ∀ k ≥ 1, ∀ y ∈ X, ∀ w ∈ X,
      ‖gradient (fun u ↦ pLagrangian f c α β u (pLagIter X f c α β η r s₀ k).z
          (pLagIter X f c α β η r s₀ k).lam (pLagIter X f c α β η r s₀ k).mu) y -
        gradient (fun u ↦ pLagrangian f c α β u (pLagIter X f c α β η r s₀ k).z
          (pLagIter X f c α β η r s₀ k).lam (pLagIter X f c α β η r s₀ k).mu) w‖ ≤
        Lp * ‖y - w‖)
    (ha4 : Bornology.IsBounded X ∨
      (BddBelow (f '' X) ∧ ∀ M : ℝ, Bornology.IsBounded {x ∈ X | f x ≤ M})) :
    let s := pLagIter X f c α β η r s₀
    ∃ (xBar : E) (zBar lamBar muBar : F) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun j ↦ (s (φ j)).x) atTop (𝓝 xBar) ∧
      Tendsto (fun j ↦ (s (φ j)).z) atTop (𝓝 zBar) ∧
      Tendsto (fun j ↦ (s (φ j)).lam) atTop (𝓝 lamBar) ∧
      Tendsto (fun j ↦ (s (φ j)).mu) atTop (𝓝 muBar) := by
  intro s
  have hf_bddBelow : BddBelow (f '' X) := bddBelow_of_a4 hclosed hf_diff ha4
  have ha4' : Bornology.IsBounded X ∨ ∀ M : ℝ, Bornology.IsBounded {x ∈ X | f x ≤ M} :=
    ha4.elim Or.inl fun h ↦ Or.inr h.2
  have h1 := pLagrangian_tendsto_and_bounded hne hclosed hconv hα hβ hr0 hr1 hδ₀ hδ₁ hLp_nn hη_gt
    hf_diff hc_diff hc_lip hlip_iter hf_bddBelow ha4'
  obtain ⟨_, hx_bdd, hz_bdd, hlam_bdd, hmu_bdd⟩ := h1
  let seq : ℕ → E × F × F × F := fun k ↦ ((s k).x, (s k).z, (s k).lam, (s k).mu)
  have hseq_bdd : Bornology.IsBounded (Set.range seq) := by
    have hsub : Set.range seq ⊆
        (Set.range fun k ↦ (s k).x) ×ˢ ((Set.range fun k ↦ (s k).z) ×ˢ
          ((Set.range fun k ↦ (s k).lam) ×ˢ (Set.range fun k ↦ (s k).mu))) := by
      rintro _ ⟨k, rfl⟩
      exact ⟨⟨k, rfl⟩, ⟨k, rfl⟩, ⟨k, rfl⟩, ⟨k, rfl⟩⟩
    exact (hx_bdd.prod (hz_bdd.prod (hlam_bdd.prod hmu_bdd))).subset hsub
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E × F × F × F)).mp hseq_bdd
  have hmem : ∀ k, seq k ∈ Metric.closedBall (0 : E × F × F × F) R :=
    fun k ↦ hR ⟨k, rfl⟩
  obtain ⟨p, _, φ, hφ_mono, hφ_tendsto⟩ :=
    (isCompact_closedBall (0 : E × F × F × F) R).tendsto_subseq hmem
  refine ⟨p.1, p.2.1, p.2.2.1, p.2.2.2, φ, hφ_mono, ?_, ?_, ?_, ?_⟩
  · exact (continuous_fst.continuousAt.tendsto).comp hφ_tendsto
  · exact (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hφ_tendsto
  · exact (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp
      hφ_tendsto
  · exact (continuous_snd.comp (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp
      hφ_tendsto

private lemma thm_sub_convergence_core
    {X : Set E} (hne : X.Nonempty) (hclosed : IsClosed X) (hconv : Convex ℝ X)
    {f : E → ℝ} {c : E → F} {α β η r : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hr0 : 0 ≤ r) (hr1 : r < 1)
    {s₀ : PLagState E F} (hδ₀ : 0 ≤ s₀.delta) (hδ₁ : s₀.delta ≤ 1)
    {Lc Lp : ℝ} (hLp_nn : 0 ≤ Lp) (hη_gt : Lp + 2 * rhoParam α β * Lc ^ 2 < η)
    (hf_diff : ∀ x ∈ X, DifferentiableAt ℝ f x)
    (hc_diff : ∀ x ∈ X, DifferentiableAt ℝ c x)
    (hc_lip : ∀ x ∈ X, ∀ y ∈ X, ‖c x - c y‖ ≤ Lc * ‖x - y‖)
    (hlip_iter : ∀ k ≥ 1, ∀ y ∈ X, ∀ w ∈ X,
      ‖gradient (fun u ↦ pLagrangian f c α β u (pLagIter X f c α β η r s₀ k).z
          (pLagIter X f c α β η r s₀ k).lam (pLagIter X f c α β η r s₀ k).mu) y -
        gradient (fun u ↦ pLagrangian f c α β u (pLagIter X f c α β η r s₀ k).z
          (pLagIter X f c α β η r s₀ k).lam (pLagIter X f c α β η r s₀ k).mu) w‖ ≤
        Lp * ‖y - w‖)
    (ha4 : Bornology.IsBounded X ∨
      (BddBelow (f '' X) ∧ ∀ M : ℝ, Bornology.IsBounded {x ∈ X | f x ≤ M})) :
    0 < η ∧ ContinuousOn c X ∧
      (∃ (xBar : E) (zBar lamBar muBar : F) (φ : ℕ → ℕ), StrictMono φ ∧
        Tendsto (fun j ↦ (pLagIter X f c α β η r s₀ (φ j)).x) atTop (𝓝 xBar) ∧
        Tendsto (fun j ↦ (pLagIter X f c α β η r s₀ (φ j)).z) atTop (𝓝 zBar) ∧
        Tendsto (fun j ↦ (pLagIter X f c α β η r s₀ (φ j)).lam) atTop (𝓝 lamBar) ∧
        Tendsto (fun j ↦ (pLagIter X f c α β η r s₀ (φ j)).mu) atTop (𝓝 muBar)) ∧
      Tendsto (fun k ↦ ‖(pLagIter X f c α β η r s₀ (k + 1)).x -
        (pLagIter X f c α β η r s₀ k).x‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖(pLagIter X f c α β η r s₀ (k + 1)).z -
        (pLagIter X f c α β η r s₀ k).z‖) atTop (𝓝 0) :=
  ⟨eta_pos_of_lt hα hβ hLp_nn hη_gt, continuousOn_of_norm_sub_le hc_lip,
    exists_subseq_tendsto_pLagIter hne hclosed hconv hα hβ hr0 hr1 hδ₀ hδ₁ hLp_nn hη_gt
      hf_diff hc_diff hc_lip hlip_iter ha4,
    let hreg := summable_and_tendsto_norm_iter_succ_sub_zero hne hclosed hconv hα hβ hr0 hr1
      hδ₀ hδ₁ hLp_nn hη_gt hf_diff hc_diff hc_lip hlip_iter (bddBelow_of_a4 hclosed hf_diff ha4)
    ⟨hreg.2.1, hreg.2.2.1⟩⟩

/-- Subsequential convergence to primal stationarity in proper Hilbert spaces `E` and `F`: under
differentiability and continuous derivatives of `f` and `c`, Lipschitz `c`, uniform `L_p` along
iterates `k ≥ 1`, `η > L_p + 2 * ρ * L_c ^ 2`, and either boundedness of `X` or lower boundedness
and bounded sublevel sets of `f` on `X`, the iterate sequence `{(x_k, z_k, λ_k, μ_k)}` has at
least one convergent subsequence, and every limit point `(x̄, z̄, λ̄, μ̄)` satisfies `x̄ ∈ X`,
`-(∇f(x̄) + (Dc(x̄))^* λ̄) ∈ N_X(x̄)`, `λ̄ - μ̄ = ρ • c(x̄)`, and `z̄ = ẑ(λ̄, μ̄)`. -/
theorem thm_sub_convergence
    {X : Set E} (hne : X.Nonempty) (hclosed : IsClosed X) (hconv : Convex ℝ X)
    {f : E → ℝ} {c : E → F} {α β η r : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hr0 : 0 ≤ r) (hr1 : r < 1)
    {s₀ : PLagState E F} (hδ₀ : 0 ≤ s₀.delta) (hδ₁ : s₀.delta ≤ 1)
    {Lc Lp : ℝ} (hLp_nn : 0 ≤ Lp) (hη_gt : Lp + 2 * rhoParam α β * Lc ^ 2 < η)
    (hf_diff : ∀ x ∈ X, DifferentiableAt ℝ f x)
    (hc_diff : ∀ x ∈ X, DifferentiableAt ℝ c x)
    (hgrad_f_cont : ContinuousOn (gradient f) X)
    (hfderiv_c_cont : ContinuousOn (fderiv ℝ c) X)
    (hc_lip : ∀ x ∈ X, ∀ y ∈ X, ‖c x - c y‖ ≤ Lc * ‖x - y‖)
    (hlip_iter : ∀ k ≥ 1, ∀ y ∈ X, ∀ w ∈ X,
      ‖gradient (fun u ↦ pLagrangian f c α β u (pLagIter X f c α β η r s₀ k).z
          (pLagIter X f c α β η r s₀ k).lam (pLagIter X f c α β η r s₀ k).mu) y -
        gradient (fun u ↦ pLagrangian f c α β u (pLagIter X f c α β η r s₀ k).z
          (pLagIter X f c α β η r s₀ k).lam (pLagIter X f c α β η r s₀ k).mu) w‖ ≤
        Lp * ‖y - w‖)
    (ha4 : Bornology.IsBounded X ∨
      (BddBelow (f '' X) ∧ ∀ M : ℝ, Bornology.IsBounded {x ∈ X | f x ≤ M})) :
    (∃ (xBar : E) (zBar lamBar muBar : F) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun j ↦ (pLagIter X f c α β η r s₀ (φ j)).x) atTop (𝓝 xBar) ∧
      Tendsto (fun j ↦ (pLagIter X f c α β η r s₀ (φ j)).z) atTop (𝓝 zBar) ∧
      Tendsto (fun j ↦ (pLagIter X f c α β η r s₀ (φ j)).lam) atTop (𝓝 lamBar) ∧
      Tendsto (fun j ↦ (pLagIter X f c α β η r s₀ (φ j)).mu) atTop (𝓝 muBar)) ∧
    (∀ (xBar : E) (zBar lamBar muBar : F) (φ : ℕ → ℕ), StrictMono φ →
      Tendsto (fun j ↦ (pLagIter X f c α β η r s₀ (φ j)).x) atTop (𝓝 xBar) →
      Tendsto (fun j ↦ (pLagIter X f c α β η r s₀ (φ j)).z) atTop (𝓝 zBar) →
      Tendsto (fun j ↦ (pLagIter X f c α β η r s₀ (φ j)).lam) atTop (𝓝 lamBar) →
      Tendsto (fun j ↦ (pLagIter X f c α β η r s₀ (φ j)).mu) atTop (𝓝 muBar) →
      xBar ∈ X ∧
        -(gradient f xBar + (fderiv ℝ c xBar).adjoint lamBar) ∈
          Optimization.normalCone X xBar ∧
        lamBar - muBar = rhoParam α β • c xBar ∧
        zBar = zHat α lamBar muBar) := by
  have hcore := thm_sub_convergence_core hne hclosed hconv hα hβ hr0 hr1 hδ₀ hδ₁ hLp_nn hη_gt
    hf_diff hc_diff hc_lip hlip_iter ha4
  exact ⟨hcore.2.2.1, fun _ _ _ _ _ hφ hx hz hlam hmu ↦ limitPoint_stationary_of_pLagIter hne
    hclosed hconv hcore.1 hf_diff hc_diff hgrad_f_cont hfderiv_c_cont hcore.2.1 hcore.2.2.2.1
    hφ hx hz hlam hmu⟩

/-- Subsequential convergence to KKT points in proper Hilbert spaces `E` and `F` under the
hypotheses of `thm_sub_convergence` together with the asymptotic difference bound
`∃ C, ∀ k, ‖z_{k+1}‖ ≤ C * ‖z_{k+1} - z_k‖`: there exists a convergent subsequence and every
limit point `(x̄, z̄, λ̄, μ̄)` satisfies `IsKKTPoint X f c x̄ λ̄`, `z̄ = 0`, and `λ̄ = μ̄`. -/
theorem thm_sub_convergence_of_zBound
    {X : Set E} (hne : X.Nonempty) (hclosed : IsClosed X) (hconv : Convex ℝ X)
    {f : E → ℝ} {c : E → F} {α β η r : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hr0 : 0 ≤ r) (hr1 : r < 1)
    {s₀ : PLagState E F} (hδ₀ : 0 ≤ s₀.delta) (hδ₁ : s₀.delta ≤ 1)
    {Lc Lp : ℝ} (hLp_nn : 0 ≤ Lp) (hη_gt : Lp + 2 * rhoParam α β * Lc ^ 2 < η)
    (hf_diff : ∀ x ∈ X, DifferentiableAt ℝ f x)
    (hc_diff : ∀ x ∈ X, DifferentiableAt ℝ c x)
    (hgrad_f_cont : ContinuousOn (gradient f) X)
    (hfderiv_c_cont : ContinuousOn (fderiv ℝ c) X)
    (hc_lip : ∀ x ∈ X, ∀ y ∈ X, ‖c x - c y‖ ≤ Lc * ‖x - y‖)
    (hlip_iter : ∀ k ≥ 1, ∀ y ∈ X, ∀ w ∈ X,
      ‖gradient (fun u ↦ pLagrangian f c α β u (pLagIter X f c α β η r s₀ k).z
          (pLagIter X f c α β η r s₀ k).lam (pLagIter X f c α β η r s₀ k).mu) y -
        gradient (fun u ↦ pLagrangian f c α β u (pLagIter X f c α β η r s₀ k).z
          (pLagIter X f c α β η r s₀ k).lam (pLagIter X f c α β η r s₀ k).mu) w‖ ≤
        Lp * ‖y - w‖)
    (ha4 : Bornology.IsBounded X ∨
      (BddBelow (f '' X) ∧ ∀ M : ℝ, Bornology.IsBounded {x ∈ X | f x ≤ M}))
    (hz_bound : ∃ C : ℝ, ∀ k, ‖(pLagIter X f c α β η r s₀ (k + 1)).z‖ ≤
      C * ‖(pLagIter X f c α β η r s₀ (k + 1)).z - (pLagIter X f c α β η r s₀ k).z‖) :
    (∃ (xBar : E) (zBar lamBar muBar : F) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun j ↦ (pLagIter X f c α β η r s₀ (φ j)).x) atTop (𝓝 xBar) ∧
      Tendsto (fun j ↦ (pLagIter X f c α β η r s₀ (φ j)).z) atTop (𝓝 zBar) ∧
      Tendsto (fun j ↦ (pLagIter X f c α β η r s₀ (φ j)).lam) atTop (𝓝 lamBar) ∧
      Tendsto (fun j ↦ (pLagIter X f c α β η r s₀ (φ j)).mu) atTop (𝓝 muBar)) ∧
    (∀ (xBar : E) (zBar lamBar muBar : F) (φ : ℕ → ℕ), StrictMono φ →
      Tendsto (fun j ↦ (pLagIter X f c α β η r s₀ (φ j)).x) atTop (𝓝 xBar) →
      Tendsto (fun j ↦ (pLagIter X f c α β η r s₀ (φ j)).z) atTop (𝓝 zBar) →
      Tendsto (fun j ↦ (pLagIter X f c α β η r s₀ (φ j)).lam) atTop (𝓝 lamBar) →
      Tendsto (fun j ↦ (pLagIter X f c α β η r s₀ (φ j)).mu) atTop (𝓝 muBar) →
      IsKKTPoint X f c xBar lamBar ∧ zBar = 0 ∧ lamBar = muBar) := by
  have hcore := thm_sub_convergence_core hne hclosed hconv hα hβ hr0 hr1 hδ₀ hδ₁ hLp_nn hη_gt
    hf_diff hc_diff hc_lip hlip_iter ha4
  exact ⟨hcore.2.2.1, fun _ _ _ _ _ hφ hx hz hlam hmu ↦ limitPoint_isKKTPoint_of_zBound hne
    hclosed hconv hα hβ hcore.1 hf_diff hc_diff hgrad_f_cont hfderiv_c_cont hcore.2.1
    hcore.2.2.2.1 hcore.2.2.2.2 hz_bound hφ hx hz hlam hmu⟩

/-- Specialization of `thm_sub_convergence` to bounded `X`, deriving the uniform Lipschitz constant
`L_p` and continuity of `∇f` and `Dc` directly from `LipschitzOnWith` hypotheses and a bound `Mc`
on `‖c x‖` over `X`. -/
theorem thm_sub_convergence_of_isBounded
    {X : Set E} (hne : X.Nonempty) (hclosed : IsClosed X) (hconv : Convex ℝ X)
    (hX_bdd : Bornology.IsBounded X) {f : E → ℝ} {c : E → F} {α β η r : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hr0 : 0 ≤ r) (hr1 : r < 1)
    {s₀ : PLagState E F} (hδ₀ : 0 ≤ s₀.delta) (hδ₁ : s₀.delta ≤ 1)
    {Lf Lc' : ℝ≥0} {Lc : ℝ}
    (hf_diff : ∀ x ∈ X, DifferentiableAt ℝ f x)
    (hc_diff : ∀ x ∈ X, DifferentiableAt ℝ c x)
    (hf_lip : LipschitzOnWith Lf (gradient f) X)
    (hc_grad_lip : LipschitzOnWith Lc' (fderiv ℝ c) X)
    (hc_lip : ∀ x ∈ X, ∀ y ∈ X, ‖c x - c y‖ ≤ Lc * ‖x - y‖)
    (hη_gt : ∃ Mc : ℝ, (∀ x ∈ X, ‖c x‖ ≤ Mc) ∧
      ((Lf : ℝ) + (‖s₀.mu‖ + s₀.delta / (2 * (1 - r)) + rhoParam α β * Mc) * (Lc' : ℝ)) +
        2 * rhoParam α β * Lc ^ 2 < η) :
    (∃ (xBar : E) (zBar lamBar muBar : F) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun j ↦ (pLagIter X f c α β η r s₀ (φ j)).x) atTop (𝓝 xBar) ∧
      Tendsto (fun j ↦ (pLagIter X f c α β η r s₀ (φ j)).z) atTop (𝓝 zBar) ∧
      Tendsto (fun j ↦ (pLagIter X f c α β η r s₀ (φ j)).lam) atTop (𝓝 lamBar) ∧
      Tendsto (fun j ↦ (pLagIter X f c α β η r s₀ (φ j)).mu) atTop (𝓝 muBar)) ∧
    (∀ (xBar : E) (zBar lamBar muBar : F) (φ : ℕ → ℕ), StrictMono φ →
      Tendsto (fun j ↦ (pLagIter X f c α β η r s₀ (φ j)).x) atTop (𝓝 xBar) →
      Tendsto (fun j ↦ (pLagIter X f c α β η r s₀ (φ j)).z) atTop (𝓝 zBar) →
      Tendsto (fun j ↦ (pLagIter X f c α β η r s₀ (φ j)).lam) atTop (𝓝 lamBar) →
      Tendsto (fun j ↦ (pLagIter X f c α β η r s₀ (φ j)).mu) atTop (𝓝 muBar) →
      xBar ∈ X ∧
        -(gradient f xBar + (fderiv ℝ c xBar).adjoint lamBar) ∈
          Optimization.normalCone X xBar ∧
        lamBar - muBar = rhoParam α β • c xBar ∧
        zBar = zHat α lamBar muBar) := by
  rcases hη_gt with ⟨Mc, hMc, hη⟩
  have hsetup := bounded_setup_bounds hne hconv hX_bdd hα hβ hr1 hδ₀ Lc' hf_diff hf_lip hMc
  exact thm_sub_convergence hne hclosed hconv hα hβ hr0 hr1 hδ₀ hδ₁ hsetup.1 hη hf_diff hc_diff
    hf_lip.continuousOn hc_grad_lip.continuousOn hc_lip
    (lip_iter_of_isBounded hne hclosed hconv hα hβ hr0 hr1 hδ₀ hf_diff hc_diff hf_lip
      hc_grad_lip hMc)
    (Or.inl hX_bdd)

/-- Specialization of `thm_sub_convergence_of_zBound` to bounded `X`, deriving the uniform
Lipschitz constant `L_p` and continuity of `∇f` and `Dc` directly from `LipschitzOnWith`
hypotheses and a bound `Mc` on `‖c x‖` over `X`. -/
theorem thm_sub_convergence_of_zBound_of_isBounded
    {X : Set E} (hne : X.Nonempty) (hclosed : IsClosed X) (hconv : Convex ℝ X)
    (hX_bdd : Bornology.IsBounded X) {f : E → ℝ} {c : E → F} {α β η r : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hr0 : 0 ≤ r) (hr1 : r < 1)
    {s₀ : PLagState E F} (hδ₀ : 0 ≤ s₀.delta) (hδ₁ : s₀.delta ≤ 1)
    {Lf Lc' : ℝ≥0} {Lc : ℝ}
    (hf_diff : ∀ x ∈ X, DifferentiableAt ℝ f x)
    (hc_diff : ∀ x ∈ X, DifferentiableAt ℝ c x)
    (hf_lip : LipschitzOnWith Lf (gradient f) X)
    (hc_grad_lip : LipschitzOnWith Lc' (fderiv ℝ c) X)
    (hc_lip : ∀ x ∈ X, ∀ y ∈ X, ‖c x - c y‖ ≤ Lc * ‖x - y‖)
    (hη_gt : ∃ Mc : ℝ, (∀ x ∈ X, ‖c x‖ ≤ Mc) ∧
      ((Lf : ℝ) + (‖s₀.mu‖ + s₀.delta / (2 * (1 - r)) + rhoParam α β * Mc) * (Lc' : ℝ)) +
        2 * rhoParam α β * Lc ^ 2 < η)
    (hz_bound : ∃ C : ℝ, ∀ k, ‖(pLagIter X f c α β η r s₀ (k + 1)).z‖ ≤
      C * ‖(pLagIter X f c α β η r s₀ (k + 1)).z - (pLagIter X f c α β η r s₀ k).z‖) :
    (∃ (xBar : E) (zBar lamBar muBar : F) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun j ↦ (pLagIter X f c α β η r s₀ (φ j)).x) atTop (𝓝 xBar) ∧
      Tendsto (fun j ↦ (pLagIter X f c α β η r s₀ (φ j)).z) atTop (𝓝 zBar) ∧
      Tendsto (fun j ↦ (pLagIter X f c α β η r s₀ (φ j)).lam) atTop (𝓝 lamBar) ∧
      Tendsto (fun j ↦ (pLagIter X f c α β η r s₀ (φ j)).mu) atTop (𝓝 muBar)) ∧
    (∀ (xBar : E) (zBar lamBar muBar : F) (φ : ℕ → ℕ), StrictMono φ →
      Tendsto (fun j ↦ (pLagIter X f c α β η r s₀ (φ j)).x) atTop (𝓝 xBar) →
      Tendsto (fun j ↦ (pLagIter X f c α β η r s₀ (φ j)).z) atTop (𝓝 zBar) →
      Tendsto (fun j ↦ (pLagIter X f c α β η r s₀ (φ j)).lam) atTop (𝓝 lamBar) →
      Tendsto (fun j ↦ (pLagIter X f c α β η r s₀ (φ j)).mu) atTop (𝓝 muBar) →
      IsKKTPoint X f c xBar lamBar ∧ zBar = 0 ∧ lamBar = muBar) := by
  rcases hη_gt with ⟨Mc, hMc, hη⟩
  have hsetup := bounded_setup_bounds hne hconv hX_bdd hα hβ hr1 hδ₀ Lc' hf_diff hf_lip hMc
  exact thm_sub_convergence_of_zBound hne hclosed hconv hα hβ hr0 hr1 hδ₀ hδ₁ hsetup.1 hη
    hf_diff hc_diff hf_lip.continuousOn hc_grad_lip.continuousOn hc_lip
    (lip_iter_of_isBounded hne hclosed hconv hα hβ hr0 hr1 hδ₀ hf_diff hc_diff hf_lip
      hc_grad_lip hMc)
    (Or.inl hX_bdd) hz_bound

end SubsequentialConvergence

end Papers.arxiv_2305_05009
