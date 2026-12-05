module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhan Thanh Nguyen, Van-Dinh Nguyen, Hieu
   Van Nguyen, Qingqing Wu, Antti Tolli, Symeon Chatzinotas, Markku Juntti, "Fairness
   Enhancement of UAV Systems with Hybrid Active-Passive RIS", arXiv:2306.14008 (v1),
   https://arxiv.org/abs/2306.14008. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.SuccessiveConvex.Majorants
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2306_14008.ApproximationLemma
public import Papers.arxiv_2306_14008.ProblemFormulation
public import Papers.arxiv_2306_14008.StaticBeamformingSubproblem
public import Papers.arxiv_2306_14008.StaticLocationSlacks
public import Papers.arxiv_2306_14008.SystemModel

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Static-UAV Location Convex SCA Subproblem

Formalization of the convexified SCA approximation `\label{subprob_loc_1}` (`\label{cons_v1hat}`,
`\label{cons_v0bar_2}`--`\label{cons_pris_loc_approx}`, lines 385–425 of `arXiv:2306.14008v1`)
for the static-UAV location optimization subproblem:

1. **Majorized Channel Bounds**: sign-branched convex tangent bounds `locNumMajorant`
   (`\eqref{eq_ahat_approx}`) and `locDenMajorant` (`\eqref{eq_acheck_approx}`).
2. **Convex Location SCA Subproblem**: feasible set `IsStaticLocApproxFeasible` anchored at
   `(v₀, s₀)`, feasibility/objective soundness `staticLocApprox_sound`, anchor tightness
   `staticLocApprox_tight`, and global joint convexity `convex_staticLocApproxFeasible` in
   `(v, s)`.
3. **Active RIS Power Constraint Erratum Counterexample**: `staticRisPowerApproxLiteral` and
   `staticRisPowerApproxLiteral_counterexample` proving that the extra `∑ k` summation printed in
   `\eqref{cons_pris_loc_approx}` (line 411) renders active-power-tight iterates infeasible for
   `K ≥ 2`.

## Main declarations

- `Papers.arxiv_2306_14008.locNumMajorant`,
  `Papers.arxiv_2306_14008.locDenMajorant`,
  `Papers.arxiv_2306_14008.IsStaticLocApproxFeasible`,
  `Papers.arxiv_2306_14008.staticLocApprox_sound`,
  `Papers.arxiv_2306_14008.staticLocApprox_tight`,
  `Papers.arxiv_2306_14008.convex_staticLocApproxFeasible`.
- `Papers.arxiv_2306_14008.staticRisPowerApproxLiteral`,
  `Papers.arxiv_2306_14008.staticRisPowerApproxLiteral_counterexample`,
  `Papers.arxiv_2306_14008.locNumMajorantLiteral`,
  `Papers.arxiv_2306_14008.locNumMajorantLiteral_counterexample`,
  `Papers.arxiv_2306_14008.locDenMajorantLiteral`,
  `Papers.arxiv_2306_14008.locDenMajorantLiteral_counterexample`.

## Source correspondence

Corresponds to Section III-B, equations `\eqref{cons_v1hat}`--`\eqref{subprob_loc_1}` (lines
385–425) of `main.tex` (`arXiv:2306.14008v1`).

## Formalization Notes

1. **Extraneous summation over `k` in `\label{cons_pris_loc_approx}` (line 411 of
   `arXiv:2306.14008v1`)**: `c_{3,n} \triangleq \zeta_0 \|\mathbf{g}_{1,n}\|^2 \sum_{k=1}^K
   \|\mathbf{w}_k\|^2` already sums over `k`, so the inner `\sum_{k=1}^K` in
   `\eqref{cons_pris_loc_approx}` (`staticRisPowerApproxLiteral`) multiplies signal power by `K`
   and makes active-power-tight iterates infeasible for `K \ge 2`
   (`staticRisPowerApproxLiteral_counterexample`). `IsStaticLocApproxFeasible` omits the extra sum.
2. **Bilinear majorant signs for `c_{2,kk} \le 0` and `c_{2,kj} \le 0` in `\eqref{eq_ahat_approx}`
   and `\eqref{eq_acheck_approx}` (lines 398 and 404 of `arXiv:2306.14008v1`)**: When
   `c_{2,kk} \le 0`, `\eqref{eq_ahat}` requires
   `+|c_{2,kk}| F_{\mathtt{bil}}(\bar{v}_{0,k}, \bar{v}_1; +1, \bar{v}_{0,k}^{(i)},
   \bar{v}_1^{(i)})` (`locNumMajorantLiteral_counterexample`); when `c_{2,kj} \le 0`,
   `\eqref{eq_acheck}` requires
   `+|c_{2,kj}| F_{\mathtt{bil}}(\hat{v}_{0,k}, \hat{v}_1; -1, \hat{v}_{0,k}^{(i)},
   \hat{v}_1^{(i)})` (`locDenMajorantLiteral_counterexample`).
-/

@[expose] public section

open scoped ComplexConjugate InnerProductSpace Matrix

namespace Papers.arxiv_2306_14008

private lemma convex_le_of_convexOn_univ {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (c : ℝ) : Convex ℝ {x : E | f x ≤ c} := by
  simpa using hf.convex_le c

private lemma convex_affine_Ioi {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (L : E →ₗ[ℝ] ℝ) (c : ℝ) : Convex ℝ {x : E | 0 < L x + c} := by
  have h : {x : E | 0 < L x + c} = L ⁻¹' Set.Ioi (-c) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi]
    constructor <;> intro h <;> linarith
  exact h ▸ (convex_Ioi (-c)).linear_preimage L

private lemma convex_affine_le_log_affine {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (L₁ L₂ : E →ₗ[ℝ] ℝ) (c₁ c₂ : ℝ) :
    Convex ℝ {x : E | 0 < L₁ x + c₁ ∧ L₂ x + c₂ ≤ Real.log (L₁ x + c₁)} := by
  rintro x ⟨hx₁, hx₂⟩ y ⟨hy₁, hy₂⟩ a b ha hb hab
  have hcomb : 0 < L₁ (a • x + b • y) + c₁ := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [show a * L₁ x + b * L₁ y + c₁ = a * (L₁ x + c₁) + b * (L₁ y + c₁) by
      linear_combination -c₁ * hab]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_add] at hab; subst hab; simpa using hy₁
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx₁) (mul_nonneg hb hy₁.le)
  refine ⟨hcomb, ?_⟩
  let u := L₁ x + c₁; let v := L₁ y + c₁; let m := L₁ (a • x + b • y) + c₁
  have hm_eq : a * u + b * v = m := by
    calc a * u + b * v = a * (L₁ x + c₁) + b * (L₁ y + c₁) := rfl
      _ = a * L₁ x + b * L₁ y + (a + b) * c₁ := by ring
      _ = m := by
        rw [hab, one_mul]; dsimp [m]; rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hlu := Optimization.log_le_logLinearMajorant hx₁ hcomb
  have hlv := Optimization.log_le_logLinearMajorant hy₁ hcomb
  rw [Optimization.logLinearMajorant_apply] at hlu hlv
  have hlog : a * Real.log u + b * Real.log v ≤ Real.log m := by
    calc a * Real.log u + b * Real.log v
        ≤ a * (Real.log m + (u - m) / m) + b * (Real.log m + (v - m) / m) :=
          add_le_add (mul_le_mul_of_nonneg_left hlu ha) (mul_le_mul_of_nonneg_left hlv hb)
      _ = (a + b) * Real.log m + ((a * u + b * v) - (a + b) * m) / m := by ring
      _ = Real.log m := by rw [hab, one_mul, one_mul, hm_eq, sub_self, zero_div, add_zero]
  have haff : L₂ (a • x + b • y) + c₂ = a * (L₂ x + c₂) + b * (L₂ y + c₂) := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; linear_combination -c₂ * hab
  rw [haff]; exact (add_le_add (mul_le_mul_of_nonneg_left hx₂ ha)
    (mul_le_mul_of_nonneg_left hy₂ hb)).trans hlog

private lemma convex_forall {E ι : Type*} [AddCommMonoid E] [Module ℝ E] {p : ι → E → Prop}
    (hp : ∀ i, Convex ℝ {x | p i x}) : Convex ℝ {x | ∀ i, p i x} := by
  rw [Set.ofPred_forall]; exact convex_iInter hp

private lemma convexOn_norm_sub {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E) : ConvexOn ℝ Set.univ (fun x : E ↦ ‖x - u‖) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hsub : (a • x + b • y) - u = a • (x - u) + b • (y - u) := by
    calc (a • x + b • y) - u = (a • x + b • y) - (a + b) • u := by rw [hab, one_smul]
      _ = a • (x - u) + b • (y - u) := by rw [add_smul, smul_sub, smul_sub]; abel
  dsimp only; rw [hsub]; exact (norm_add_le (a • (x - u)) (b • (y - u))).trans
    (by rw [norm_smul_of_nonneg ha, norm_smul_of_nonneg hb]; rfl)

private lemma convexOn_sq_real : ConvexOn ℝ Set.univ (fun x : ℝ ↦ x ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hsq : (a * x + b * y) ^ 2 = a * x ^ 2 + b * y ^ 2 - a * b * (x - y) ^ 2 := by
    have ha2 : a ^ 2 = a - a * b := by linear_combination a * hab
    have hb2 : b ^ 2 = b - a * b := by linear_combination b * hab
    rw [show (a * x + b * y) ^ 2 = a ^ 2 * x ^ 2 + 2 * a * b * x * y + b ^ 2 * y ^ 2
      by ring, ha2, hb2]; ring
  have hrem : 0 ≤ a * b * (x - y) ^ 2 := by positivity
  simp only [smul_eq_mul]; linarith

private lemma convex_ris_power_sq {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {N : ℕ} (xSq : E → ℝ) (hxSq : ConvexOn ℝ Set.univ xSq) (α : Fin N → ℂ)
    (activeSet : Finset (Fin N)) (sigmaR2 : ℝ) (c3 : Fin N → ℝ) (hc3 : ∀ n, 0 ≤ c3 n)
    (pMax : ℝ) :
    Convex ℝ {q : E | ∑ n ∈ activeSet, ‖α n‖ ^ 2 * (sigmaR2 + c3 n * xSq q) ≤ pMax} := by
  refine convex_le_of_convexOn_univ ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩ pMax
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  have hn := hxSq.2 (by simp : p ∈ _) (by simp : q ∈ _) ha hb hab
  rw [smul_eq_mul, smul_eq_mul] at hn
  have h1 : 0 ≤ ‖α n‖ ^ 2 := sq_nonneg _; have h2 : 0 ≤ c3 n := hc3 n
  calc ‖α n‖ ^ 2 * (sigmaR2 + c3 n * xSq (a • p + b • q))
      ≤ ‖α n‖ ^ 2 * (sigmaR2 + c3 n * (a * xSq p + b * xSq q)) := by gcongr
    _ = (a + b) * (‖α n‖ ^ 2 * sigmaR2) + ‖α n‖ ^ 2 * c3 n * (a * xSq p + b * xSq q) := by
        rw [hab, one_mul]; ring
    _ = a * (‖α n‖ ^ 2 * (sigmaR2 + c3 n * xSq p)) +
          b * (‖α n‖ ^ 2 * (sigmaR2 + c3 n * xSq q)) := by ring

private lemma convex_dist_lower {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (vL : E →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) (xL : E →ₗ[ℝ] ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) (c x₀ : ℝ) :
    Convex ℝ {q : E | ‖vL q - u‖ + FPow (xL q) c x₀ ≤ 0} :=
  convex_le_of_convexOn_univ
    (((convexOn_norm_sub u).comp_linearMap vL).add ((convexOn_FPow c x₀).comp_linearMap xL)) 0

private lemma convex_dist_upper {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (vL : E →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) (xL : E →ₗ[ℝ] ℝ)
    (v₀ u : EuclideanSpace ℝ (Fin 3)) (c x₀ : ℝ) :
    Convex ℝ {q : E | (0 < xL q ∧ FPow (xL q) c x₀ < 0) ∧
      Optimization.negNormSqMajorant (𝕜 := ℝ) (vL q) v₀ u ≤ (FPow (xL q) c x₀)⁻¹} := by
  let dom := {q : E | 0 < xL q ∧ FPow (xL q) c x₀ < 0}
  have hDom : Convex ℝ dom := by
    have hEq : {x : ℝ | 0 < x ∧ FPow x c x₀ < 0} =
        Set.Ioi (0 : ℝ) ∩ {x : ℝ | x ∈ Set.univ ∧ FPow x c x₀ < 0} := by ext x; simp
    exact (hEq ▸ (convex_Ioi (0 : ℝ)).inter ((convexOn_FPow c x₀).convex_lt 0)).linear_preimage xL
  have hq := (Optimization.convexOn_negNormSqMajorant (𝕜 := ℝ) v₀ u).comp_linearMap vL
  have hf1 : ConvexOn ℝ dom (fun q : E ↦ Optimization.negNormSqMajorant (𝕜 := ℝ) (vL q) v₀ u) :=
    ⟨hDom, fun x _ y _ a b ha hb hab ↦ hq.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab⟩
  have hf2 : ConvexOn ℝ dom (fun q : E ↦ -(FPow (xL q) c x₀)⁻¹) := by
    refine ⟨hDom, fun x hx y hy a b ha hb hab ↦ ?_⟩
    simp only [FPow_apply, smul_eq_mul, map_add, map_smul] at hx hy ⊢
    exact (Optimization.convexOn_neg_inv_powerMajorant x₀ c).2 hx hy ha hb hab
  have hEq : {q : E | (0 < xL q ∧ FPow (xL q) c x₀ < 0) ∧
      Optimization.negNormSqMajorant (𝕜 := ℝ) (vL q) v₀ u ≤ (FPow (xL q) c x₀)⁻¹} =
      {q ∈ dom | Optimization.negNormSqMajorant (𝕜 := ℝ) (vL q) v₀ u +
        -(FPow (xL q) c x₀)⁻¹ ≤ 0} := by
    ext q; simp only [Set.mem_ofPred_eq, dom]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  rw [hEq]; exact (hf1.add hf2).convex_le 0

/-- Majorized numerator bound for `\eqref{eq_ahat_approx}`. -/
noncomputable def locNumMajorant (c0 c1 c2 v0h v1h v0b v1b v0h₀ v1h₀ v0b₀ v1b₀ : ℝ) : ℝ :=
  c0 * Optimization.negNormSqMajorant (𝕜 := ℝ) v0h v0h₀ 0 +
    c1 * Optimization.negNormSqMajorant (𝕜 := ℝ) v1h v1h₀ 0 +
    if 0 < c2 then |c2| * FBilNeg v0h v1h v0h₀ v1h₀ else |c2| * FBilPos v0b v1b v0b₀ v1b₀

/-- Definitional equality for `locNumMajorant`. -/
theorem locNumMajorant_def (c0 c1 c2 v0h v1h v0b v1b v0h₀ v1h₀ v0b₀ v1b₀ : ℝ) :
    locNumMajorant c0 c1 c2 v0h v1h v0b v1b v0h₀ v1h₀ v0b₀ v1b₀ =
      c0 * Optimization.negNormSqMajorant (𝕜 := ℝ) v0h v0h₀ 0 +
        c1 * Optimization.negNormSqMajorant (𝕜 := ℝ) v1h v1h₀ 0 +
        if 0 < c2 then |c2| * FBilNeg v0h v1h v0h₀ v1h₀ else |c2| * FBilPos v0b v1b v0b₀ v1b₀ := rfl

/-- Majorized denominator bound for `\eqref{eq_acheck_approx}`. -/
noncomputable def locDenMajorant (c0 c1 c2 v0h v1h v0b v1b v0h₀ v1h₀ v0b₀ v1b₀ : ℝ) : ℝ :=
  c0 * v0b ^ 2 + c1 * v1b ^ 2 +
    if 0 < c2 then |c2| * FBilPos v0b v1b v0b₀ v1b₀ else |c2| * FBilNeg v0h v1h v0h₀ v1h₀

/-- Definitional equality for `locDenMajorant`. -/
theorem locDenMajorant_def (c0 c1 c2 v0h v1h v0b v1b v0h₀ v1h₀ v0b₀ v1b₀ : ℝ) :
    locDenMajorant c0 c1 c2 v0h v1h v0b v1b v0h₀ v1h₀ v0b₀ v1b₀ =
      c0 * v0b ^ 2 + c1 * v1b ^ 2 +
        if 0 < c2 then |c2| * FBilPos v0b v1b v0b₀ v1b₀ else |c2| * FBilNeg v0h v1h v0h₀ v1h₀ := rfl

private lemma locNumMajorant_sound {c0 c1 c2 v0h v1h v0b v1b v0h₀ v1h₀ v0b₀ v1b₀ : ℝ}
    (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) (hv0b₀ : 0 < v0b₀) (hv1b₀ : 0 < v1b₀) :
    -locNumMajorant c0 c1 c2 v0h v1h v0b v1b v0h₀ v1h₀ v0b₀ v1b₀ ≤
      locNumSlackBound c0 c1 c2 v0h v1h v0b v1b := by
  have hq0 : -(v0h ^ 2) ≤ Optimization.negNormSqMajorant (𝕜 := ℝ) v0h v0h₀ 0 := by
    simpa [Real.norm_eq_abs, sq_abs] using Optimization.neg_norm_sub_sq_le (𝕜 := ℝ) v0h v0h₀ 0
  have hq1 : -(v1h ^ 2) ≤ Optimization.negNormSqMajorant (𝕜 := ℝ) v1h v1h₀ 0 := by
    simpa [Real.norm_eq_abs, sq_abs] using Optimization.neg_norm_sub_sq_le (𝕜 := ℝ) v1h v1h₀ 0
  have h0 : -(c0 * Optimization.negNormSqMajorant (𝕜 := ℝ) v0h v0h₀ 0) ≤
      c0 * v0h ^ 2 := by nlinarith
  have h1 : -(c1 * Optimization.negNormSqMajorant (𝕜 := ℝ) v1h v1h₀ 0) ≤
      c1 * v1h ^ 2 := by nlinarith
  by_cases hc2 : 0 < c2
  · have hb := lemma_approx_bil_neg v0h v1h v0h₀ v1h₀; rw [fBil_apply, neg_one_mul, neg_mul] at hb
    have h2 : -(|c2| * FBilNeg v0h v1h v0h₀ v1h₀) ≤ |c2| * (v0h * v1h) := by
      have := mul_le_mul_of_nonneg_left hb (abs_nonneg c2); linarith
    simp only [locNumMajorant, hc2, ↓reduceIte]; rw [locNumSlackBound_def]; simp only [hc2,
      ↓reduceIte]; linarith
  · have hb := lemma_approx_bil_pos v0b v1b hv0b₀ hv1b₀; rw [fBil_apply, one_mul] at hb
    have h2 : -(|c2| * FBilPos v0b v1b v0b₀ v1b₀) ≤ -(|c2| * (v0b * v1b)) := by
      have := mul_le_mul_of_nonneg_left hb (abs_nonneg c2); linarith
    simp only [locNumMajorant, hc2, ↓reduceIte]; rw [locNumSlackBound_def]; simp only [hc2,
      ↓reduceIte]; linarith

private lemma locDenMajorant_sound {c0 c1 c2 v0h v1h v0b v1b v0h₀ v1h₀ v0b₀ v1b₀ : ℝ}
    (hv0b₀ : 0 < v0b₀) (hv1b₀ : 0 < v1b₀) :
    locDenSlackBound c0 c1 c2 v0h v1h v0b v1b ≤
      locDenMajorant c0 c1 c2 v0h v1h v0b v1b v0h₀ v1h₀ v0b₀ v1b₀ := by
  by_cases hc2 : 0 < c2
  · have hb := lemma_approx_bil_pos v0b v1b hv0b₀ hv1b₀; rw [fBil_apply, one_mul] at hb
    have := mul_le_mul_of_nonneg_left hb (abs_nonneg c2)
    simp only [locDenMajorant, hc2, ↓reduceIte]; rw [locDenSlackBound_def]; simp only [hc2,
      ↓reduceIte]; linarith
  · have hb := lemma_approx_bil_neg v0h v1h v0h₀ v1h₀; rw [fBil_apply, neg_one_mul, neg_mul] at hb
    have := mul_le_mul_of_nonneg_left hb (abs_nonneg c2)
    simp only [locDenMajorant, hc2, ↓reduceIte]; rw [locDenSlackBound_def]; simp only [hc2,
      ↓reduceIte]; linarith

private lemma locNumMajorant_self {c0 c1 c2 v0h₀ v1h₀ v0b₀ v1b₀ : ℝ}
    (hv0b₀ : v0b₀ ≠ 0) (hv1b₀ : v1b₀ ≠ 0) :
    locNumMajorant c0 c1 c2 v0h₀ v1h₀ v0b₀ v1b₀ v0h₀ v1h₀ v0b₀ v1b₀ =
      -locNumSlackBound c0 c1 c2 v0h₀ v1h₀ v0b₀ v1b₀ := by
  have hq0 : Optimization.negNormSqMajorant (𝕜 := ℝ) v0h₀ v0h₀ 0 = -(v0h₀ ^ 2) := by
    rw [Optimization.negNormSqMajorant_self]; simp [Real.norm_eq_abs, sq_abs]
  have hq1 : Optimization.negNormSqMajorant (𝕜 := ℝ) v1h₀ v1h₀ 0 = -(v1h₀ ^ 2) := by
    rw [Optimization.negNormSqMajorant_self]; simp [Real.norm_eq_abs, sq_abs]
  rw [locNumMajorant_def, locNumSlackBound_def, hq0, hq1]; split_ifs
  · rw [FBilNeg_self, fBil_apply, neg_one_mul, neg_mul]; ring
  · rw [FBilPos_self hv0b₀ hv1b₀, fBil_apply, one_mul]; ring

private lemma locDenMajorant_self (c0 c1 c2 v0h₀ v1h₀ v0b₀ v1b₀ : ℝ)
    (hv0b₀ : v0b₀ ≠ 0) (hv1b₀ : v1b₀ ≠ 0) :
    locDenMajorant c0 c1 c2 v0h₀ v1h₀ v0b₀ v1b₀ v0h₀ v1h₀ v0b₀ v1b₀ =
      locDenSlackBound c0 c1 c2 v0h₀ v1h₀ v0b₀ v1b₀ := by
  rw [locDenMajorant_def, locDenSlackBound_def]; split_ifs
  · rw [FBilPos_self hv0b₀ hv1b₀, fBil_apply, one_mul]
  · rw [FBilNeg_self, fBil_apply, neg_one_mul, neg_mul]; ring

/-- Feasibility predicate for the convex UAV location SCA subproblem `\label{subprob_loc_1}`
with repaired bilinear majorant signs and repaired active RIS power constraint
`\label{cons_pris_loc_approx}`. -/
def IsStaticLocApproxFeasible (net : StaticNetwork)
    (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (α : Fin net.N → ℂ)
    (v₀ : EuclideanSpace ℝ (Fin 3)) (s₀ : StaticLocSlacks net.K) (τ : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) (s : StaticLocSlacks net.K) : Prop :=
  (∀ k, 0 < s.v0Hat k ∧ ‖v - net.ueLoc k‖ + FPow (s.v0Hat k) (-2 / net.eps0) (s₀.v0Hat k) ≤ 0) ∧
    (∀ k, 0 < s.v0Bar k ∧ FPow (s.v0Bar k) (4 / net.eps0) (s₀.v0Bar k) < 0 ∧
      Optimization.negNormSqMajorant (𝕜 := ℝ) v v₀ (net.ueLoc k) ≤
        (FPow (s.v0Bar k) (4 / net.eps0) (s₀.v0Bar k))⁻¹) ∧
    (0 < s.v1Hat ∧ ‖v - net.risLoc‖ + FPow s.v1Hat (-2 / net.eps1) s₀.v1Hat ≤ 0) ∧
    (0 < s.v1Bar ∧ FPow s.v1Bar (4 / net.eps1) s₀.v1Bar < 0 ∧
      Optimization.negNormSqMajorant (𝕜 := ℝ) v v₀ net.risLoc ≤
        (FPow s.v1Bar (4 / net.eps1) s₀.v1Bar)⁻¹) ∧
    (∀ k, 0 < staticNoiseVar net ⟨v, w, α⟩ k + s.aHat k + ∑ j ∈ Finset.univ.erase k, s.aBar k j) ∧
    (∀ k, 0 < staticNoiseVar net ⟨v, w, α⟩ k + ∑ j ∈ Finset.univ.erase k, s.aBar k j) ∧
    (∀ k, τ + Optimization.logLinearMajorant
        (staticNoiseVar net ⟨v, w, α⟩ k + ∑ j ∈ Finset.univ.erase k, s.aBar k j)
        (staticNoiseVar net ⟨v₀, w, α⟩ k + ∑ j ∈ Finset.univ.erase k, s₀.aBar k j) ≤
      Real.log (staticNoiseVar net ⟨v, w, α⟩ k + s.aHat k +
        ∑ j ∈ Finset.univ.erase k, s.aBar k j)) ∧
    (∀ k, s.aHat k + locNumMajorant (locCoeff0 net w k k) (locCoeff1 net α w k k)
      (locCoeff2 net α w k k) (s.v0Hat k) s.v1Hat (s.v0Bar k) s.v1Bar
      (s₀.v0Hat k) s₀.v1Hat (s₀.v0Bar k) s₀.v1Bar ≤ 0) ∧
    (∀ k j, j ≠ k → locDenMajorant (locCoeff0 net w k j) (locCoeff1 net α w k j)
      (locCoeff2 net α w k j) (s.v0Hat k) s.v1Hat (s.v0Bar k) s.v1Bar
      (s₀.v0Hat k) s₀.v1Hat (s₀.v0Bar k) s₀.v1Bar ≤ s.aBar k j) ∧
    ∑ n ∈ net.activeSet, ‖α n‖ ^ 2 *
      (net.sigmaR2 + locPowerCoeff net w n * s.v1Bar ^ 2) ≤ net.pMaxRis

/-- Definitional equality for `IsStaticLocApproxFeasible`. -/
theorem isStaticLocApproxFeasible_def (net : StaticNetwork)
    (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (α : Fin net.N → ℂ)
    (v₀ : EuclideanSpace ℝ (Fin 3)) (s₀ : StaticLocSlacks net.K) (τ : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) (s : StaticLocSlacks net.K) :
    IsStaticLocApproxFeasible net w α v₀ s₀ τ v s =
      ((∀ k, 0 < s.v0Hat k ∧
          ‖v - net.ueLoc k‖ + FPow (s.v0Hat k) (-2 / net.eps0) (s₀.v0Hat k) ≤ 0) ∧
        (∀ k, 0 < s.v0Bar k ∧ FPow (s.v0Bar k) (4 / net.eps0) (s₀.v0Bar k) < 0 ∧
          Optimization.negNormSqMajorant (𝕜 := ℝ) v v₀ (net.ueLoc k) ≤
            (FPow (s.v0Bar k) (4 / net.eps0) (s₀.v0Bar k))⁻¹) ∧
        (0 < s.v1Hat ∧ ‖v - net.risLoc‖ + FPow s.v1Hat (-2 / net.eps1) s₀.v1Hat ≤ 0) ∧
        (0 < s.v1Bar ∧ FPow s.v1Bar (4 / net.eps1) s₀.v1Bar < 0 ∧
          Optimization.negNormSqMajorant (𝕜 := ℝ) v v₀ net.risLoc ≤
            (FPow s.v1Bar (4 / net.eps1) s₀.v1Bar)⁻¹) ∧
        (∀ k, 0 < staticNoiseVar net ⟨v, w, α⟩ k + s.aHat k +
          ∑ j ∈ Finset.univ.erase k, s.aBar k j) ∧
        (∀ k, 0 < staticNoiseVar net ⟨v, w, α⟩ k + ∑ j ∈ Finset.univ.erase k, s.aBar k j) ∧
        (∀ k, τ + Optimization.logLinearMajorant
            (staticNoiseVar net ⟨v, w, α⟩ k + ∑ j ∈ Finset.univ.erase k, s.aBar k j)
            (staticNoiseVar net ⟨v₀, w, α⟩ k + ∑ j ∈ Finset.univ.erase k, s₀.aBar k j) ≤
          Real.log (staticNoiseVar net ⟨v, w, α⟩ k + s.aHat k +
            ∑ j ∈ Finset.univ.erase k, s.aBar k j)) ∧
        (∀ k, s.aHat k + locNumMajorant (locCoeff0 net w k k) (locCoeff1 net α w k k)
          (locCoeff2 net α w k k) (s.v0Hat k) s.v1Hat (s.v0Bar k) s.v1Bar
          (s₀.v0Hat k) s₀.v1Hat (s₀.v0Bar k) s₀.v1Bar ≤ 0) ∧
        (∀ k j, j ≠ k → locDenMajorant (locCoeff0 net w k j) (locCoeff1 net α w k j)
          (locCoeff2 net α w k j) (s.v0Hat k) s.v1Hat (s.v0Bar k) s.v1Bar
          (s₀.v0Hat k) s₀.v1Hat (s₀.v0Bar k) s₀.v1Bar ≤ s.aBar k j) ∧
        ∑ n ∈ net.activeSet, ‖α n‖ ^ 2 *
          (net.sigmaR2 + locPowerCoeff net w n * s.v1Bar ^ 2) ≤ net.pMaxRis) := rfl

/-- Unfolding characterization of `IsStaticLocApproxFeasible`. -/
@[simp, grind =]
theorem isStaticLocApproxFeasible_iff (net : StaticNetwork)
    (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (α : Fin net.N → ℂ)
    (v₀ : EuclideanSpace ℝ (Fin 3)) (s₀ : StaticLocSlacks net.K) (τ : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) (s : StaticLocSlacks net.K) :
    IsStaticLocApproxFeasible net w α v₀ s₀ τ v s ↔
      (∀ k, 0 < s.v0Hat k ∧
          ‖v - net.ueLoc k‖ + FPow (s.v0Hat k) (-2 / net.eps0) (s₀.v0Hat k) ≤ 0) ∧
        (∀ k, 0 < s.v0Bar k ∧ FPow (s.v0Bar k) (4 / net.eps0) (s₀.v0Bar k) < 0 ∧
          Optimization.negNormSqMajorant (𝕜 := ℝ) v v₀ (net.ueLoc k) ≤
            (FPow (s.v0Bar k) (4 / net.eps0) (s₀.v0Bar k))⁻¹) ∧
        (0 < s.v1Hat ∧ ‖v - net.risLoc‖ + FPow s.v1Hat (-2 / net.eps1) s₀.v1Hat ≤ 0) ∧
        (0 < s.v1Bar ∧ FPow s.v1Bar (4 / net.eps1) s₀.v1Bar < 0 ∧
          Optimization.negNormSqMajorant (𝕜 := ℝ) v v₀ net.risLoc ≤
            (FPow s.v1Bar (4 / net.eps1) s₀.v1Bar)⁻¹) ∧
        (∀ k, 0 < staticNoiseVar net ⟨v, w, α⟩ k + s.aHat k +
          ∑ j ∈ Finset.univ.erase k, s.aBar k j) ∧
        (∀ k, 0 < staticNoiseVar net ⟨v, w, α⟩ k + ∑ j ∈ Finset.univ.erase k, s.aBar k j) ∧
        (∀ k, τ + Optimization.logLinearMajorant
            (staticNoiseVar net ⟨v, w, α⟩ k + ∑ j ∈ Finset.univ.erase k, s.aBar k j)
            (staticNoiseVar net ⟨v₀, w, α⟩ k + ∑ j ∈ Finset.univ.erase k, s₀.aBar k j) ≤
          Real.log (staticNoiseVar net ⟨v, w, α⟩ k + s.aHat k +
            ∑ j ∈ Finset.univ.erase k, s.aBar k j)) ∧
        (∀ k, s.aHat k + locNumMajorant (locCoeff0 net w k k) (locCoeff1 net α w k k)
          (locCoeff2 net α w k k) (s.v0Hat k) s.v1Hat (s.v0Bar k) s.v1Bar
          (s₀.v0Hat k) s₀.v1Hat (s₀.v0Bar k) s₀.v1Bar ≤ 0) ∧
        (∀ k j, j ≠ k → locDenMajorant (locCoeff0 net w k j) (locCoeff1 net α w k j)
          (locCoeff2 net α w k j) (s.v0Hat k) s.v1Hat (s.v0Bar k) s.v1Bar
          (s₀.v0Hat k) s₀.v1Hat (s₀.v0Bar k) s₀.v1Bar ≤ s.aBar k j) ∧
        ∑ n ∈ net.activeSet, ‖α n‖ ^ 2 *
          (net.sigmaR2 + locPowerCoeff net w n * s.v1Bar ^ 2) ≤ net.pMaxRis := Iff.rfl

private lemma loc_dist_bounds_of_approx {d xHat xBar xHat₀ xBar₀ eps : ℝ}
    (hEpsPos : 0 < eps) (hEpsLt : eps < 4)
    (hxHat : 0 < xHat) (hxHat₀ : 0 < xHat₀) (hxBar : 0 < xBar) (hxBar₀ : 0 < xBar₀)
    (hNeg : FPow xBar (4 / eps) xBar₀ < 0) (hLower : d + FPow xHat (-2 / eps) xHat₀ ≤ 0)
    (hUpper : -(d ^ 2) ≤ (FPow xBar (4 / eps) xBar₀)⁻¹) (hdNonneg : 0 ≤ d) :
    d ≠ 0 ∧ xHat ≤ d ^ (-eps / 2) ∧ d ^ (-eps / 2) ≤ xBar := by
  have h4 : 1 < 4 / eps := by rw [lt_div_iff₀ hEpsPos]; linarith
  have hInv : (FPow xBar (4 / eps) xBar₀)⁻¹ ≤ -(xBar ^ (-(4 / eps))) := by
    rw [FPow_apply] at hNeg ⊢; exact Optimization.inv_powerMajorant_le_neg_rpow hxBar hxBar₀ h4 hNeg
  have hd2 : xBar ^ (-(4 / eps)) ≤ d ^ 2 := by linarith
  have hxBarPowPos : 0 < xBar ^ (-(4 / eps)) := Real.rpow_pos_of_pos hxBar _
  have hdPos : 0 < d := by
    by_contra hd0; have hdeq : d = 0 := le_antisymm (not_lt.mp hd0) hdNonneg
    rw [hdeq] at hd2; norm_num at hd2; linarith
  refine ⟨hdPos.ne', ?_, ?_⟩
  · have hPow := lemma_approx_power hxHat hxHat₀
      (Or.inr (div_neg_of_neg_of_pos (by norm_num : (-2 : ℝ) < 0) hEpsPos))
    rw [fPow_apply] at hPow
    have heq : xHat = (xHat ^ (-2 / eps)) ^ (-eps / 2) := by
      rw [← Real.rpow_mul hxHat.le, show (-2 / eps) * (-eps / 2) = 1 by field_simp [hEpsPos.ne'],
        Real.rpow_one]
    rw [heq]; exact Real.rpow_le_rpow_of_nonpos hdPos (by linarith) (by linarith)
  · have hdPowPos : 0 < d ^ (-eps / 2) := Real.rpow_pos_of_pos hdPos _
    have hd2Eq : d ^ 2 = (d ^ (-eps / 2)) ^ (-(4 / eps)) := by
      rw [← Real.rpow_mul hdPos.le, ← Real.rpow_natCast]; congr 1; field_simp [hEpsPos.ne']; ring
    rw [hd2Eq] at hd2
    have hL : (xBar ^ (-(4 / eps))) ^ (-(eps / 4)) = xBar := by
      rw [← Real.rpow_mul hxBar.le,
        show (-(4 / eps)) * (-(eps / 4)) = 1 by field_simp [hEpsPos.ne'], Real.rpow_one]
    have hR : ((d ^ (-eps / 2)) ^ (-(4 / eps))) ^ (-(eps / 4)) = d ^ (-eps / 2) := by
      rw [← Real.rpow_mul hdPowPos.le,
        show (-(4 / eps)) * (-(eps / 4)) = 1 by field_simp [hEpsPos.ne'], Real.rpow_one]
    have hle' := Real.rpow_le_rpow_of_nonpos hxBarPowPos hd2
      (neg_nonpos.mpr (div_nonneg hEpsPos.le (by norm_num : (0 : ℝ) ≤ 4)))
    rwa [hL, hR] at hle'

private lemma loc_dist_tight {d xHat xBar eps : ℝ}
    (hEpsPos : 0 < eps) (hdPos : 0 < d) (hxHat : 0 < xHat)
    (h1 : xHat ≤ d ^ (-eps / 2)) (h2 : d ^ (-eps / 2) ≤ xBar) :
    d + FPow xHat (-2 / eps) xHat ≤ 0 ∧ -(d ^ 2) ≤ (FPow xBar (4 / eps) xBar)⁻¹ := by
  have hxBar : 0 < xBar := (Real.rpow_pos_of_pos hdPos _).trans_le h2
  refine ⟨?_, ?_⟩
  · rw [FPow_apply, Optimization.powerMajorant_self hxHat]
    have hle := Real.rpow_le_rpow_of_nonpos hxHat h1
      (div_neg_of_neg_of_pos (by norm_num : (-2 : ℝ) < 0) hEpsPos).le
    have hid : (d ^ (-eps / 2)) ^ (-2 / eps) = d := by
      rw [← Real.rpow_mul hdPos.le, show (-eps / 2) * (-2 / eps) = 1 by field_simp [hEpsPos.ne'],
        Real.rpow_one]
    rw [hid] at hle; linarith
  · rw [FPow_apply, Optimization.powerMajorant_self hxBar]
    have hxPos : 0 < d ^ (-eps / 2) := Real.rpow_pos_of_pos hdPos _
    have hPow := Real.rpow_le_rpow hxPos.le h2 (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) hEpsPos.le)
    have hid : (d ^ (-eps / 2)) ^ (4 / eps) = (d ^ 2)⁻¹ := by
      rw [← Real.rpow_mul hdPos.le, ← Real.rpow_natCast, ← Real.rpow_neg hdPos.le]
      congr 1; field_simp [hEpsPos.ne']; ring
    rw [hid] at hPow
    have hInv := inv_anti₀ (inv_pos.mpr (sq_pos_of_pos hdPos)) hPow
    rw [inv_inv] at hInv; rw [inv_neg]; linarith

/-- Soundness of the convex UAV location SCA subproblem under `0 < eps0 < 4` and `0 < eps1 < 4`. -/
theorem staticLocApprox_sound {net : StaticNetwork}
    {w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)} {α : Fin net.N → ℂ}
    {v₀ : EuclideanSpace ℝ (Fin 3)} {s₀ : StaticLocSlacks net.K} {τ₀ τ : ℝ}
    {v : EuclideanSpace ℝ (Fin 3)} {s : StaticLocSlacks net.K}
    (hWell : IsStaticWellPosed net) (hEps0 : net.eps0 < 4) (hEps1 : net.eps1 < 4)
    (hUav : ∑ k, ‖w k‖ ^ 2 ≤ net.pMaxUav) (hPass : ∀ n, n ∉ net.activeSet → ‖α n‖ ≤ 1)
    (hAct : ∀ n, n ∈ net.activeSet → ‖α n‖ ≤ net.aMax)
    (hAnchor : IsStaticLocSlackFeasible net w α τ₀ v₀ s₀)
    (hFeas : IsStaticLocApproxFeasible net w α v₀ s₀ τ v s) :
    IsStaticFeasible net ⟨v, w, α⟩ ∧ ∀ k, τ ≤ staticRate net ⟨v, w, α⟩ k := by
  have hWell' := hWell; rw [isStaticWellPosed_iff] at hWell'
  rcases hWell' with ⟨_, _, _, hZeta, hEps0Pos, hEps1Pos, _, _, _, _, hU, hR, hRisUe⟩
  rw [isStaticLocSlackFeasible_iff] at hAnchor
  rcases hAnchor with ⟨hSep₀, hv0₀, hv1₀, _, haBar₀, _, _⟩
  have hSep₀Norm := (isStaticSeparated_iff_norm_pos net v₀).mp hSep₀
  have hs₀_v0bPos : ∀ k, 0 < s₀.v0Bar k := fun k ↦
    (Real.rpow_pos_of_pos (hSep₀Norm.1 k) _).trans_le (hv0₀ k).2.2
  have hs₀_v1bPos : 0 < s₀.v1Bar := (Real.rpow_pos_of_pos hSep₀Norm.2.1 _).trans_le hv1₀.2.2
  rw [isStaticLocApproxFeasible_iff] at hFeas
  rcases hFeas with ⟨hV0h, hV0b, hV1h, hV1b, hLogNumPos, hLogDenPos, hRate, haHat, haBar, hRis⟩
  have hv0B : ∀ k, v ≠ net.ueLoc k ∧ s.v0Hat k ≤ ‖v - net.ueLoc k‖ ^ (-net.eps0 / 2) ∧
      ‖v - net.ueLoc k‖ ^ (-net.eps0 / 2) ≤ s.v0Bar k := fun k ↦ by
    obtain ⟨hne, h1, h2⟩ := loc_dist_bounds_of_approx hEps0Pos hEps0 (hV0h k).1 (hv0₀ k).1
      (hV0b k).1 (hs₀_v0bPos k) (hV0b k).2.1 (hV0h k).2
      ((Optimization.neg_norm_sub_sq_le (𝕜 := ℝ) v v₀ (net.ueLoc k)).trans (hV0b k).2.2)
      (norm_nonneg _)
    exact ⟨sub_ne_zero.mp (norm_ne_zero_iff.mp hne), h1, h2⟩
  obtain ⟨hne1, h1_1, h2_1⟩ := loc_dist_bounds_of_approx hEps1Pos hEps1 hV1h.1 hv1₀.1
    hV1b.1 hs₀_v1bPos hV1b.2.1 hV1h.2
    ((Optimization.neg_norm_sub_sq_le (𝕜 := ℝ) v v₀ net.risLoc).trans hV1b.2.2) (norm_nonneg _)
  refine staticLocSlacks_sound hWell hUav hPass hAct
    ⟨⟨fun k ↦ (hv0B k).1, sub_ne_zero.mp (norm_ne_zero_iff.mp hne1), hRisUe⟩,
      fun k ↦ ⟨(hV0h k).1, (hv0B k).2.1, (hv0B k).2.2⟩, ⟨hV1h.1, h1_1, h2_1⟩,
      fun k ↦ ?_, fun k j hjk ↦ ?_, fun k ↦ ?_, hRis⟩
  · have hMaj := locNumMajorant_sound (c2 := locCoeff2 net α w k k)
      (locCoeff0_nonneg hZeta.le w k k) (locCoeff1_nonneg hZeta.le α w k k)
      (hs₀_v0bPos k) hs₀_v1bPos (v0h := s.v0Hat k) (v1h := s.v1Hat)
      (v0b := s.v0Bar k) (v1b := s.v1Bar) (v0h₀ := s₀.v0Hat k) (v1h₀ := s₀.v1Hat)
    linarith [haHat k, hMaj]
  · have hMaj := locDenMajorant_sound (hs₀_v0bPos k) hs₀_v1bPos
      (c0 := locCoeff0 net w k j) (c1 := locCoeff1 net α w k j) (c2 := locCoeff2 net α w k j)
      (v0h := s.v0Hat k) (v1h := s.v1Hat) (v0b := s.v0Bar k) (v1b := s.v1Bar)
      (v0h₀ := s₀.v0Hat k) (v1h₀ := s₀.v1Hat)
    linarith [haBar k j hjk, hMaj]
  · generalize huEq : staticNoiseVar net ⟨v, w, α⟩ k + ∑ j ∈ Finset.univ.erase k, s.aBar k j = u
    have huPos : 0 < u := huEq ▸ hLogDenPos k
    have hnumPos : 0 < u + s.aHat k := by
      have h := hLogNumPos k; rw [add_assoc, add_comm (s.aHat k), ← add_assoc, huEq] at h; exact h
    let u₀ := staticNoiseVar net ⟨v₀, w, α⟩ k + ∑ j ∈ Finset.univ.erase k, s₀.aBar k j
    have hu₀Pos : 0 < u₀ := by
      dsimp [u₀]
      rw [show staticNoiseVar net ⟨v₀, w, α⟩ k = staticNoiseVar net ⟨v, w, α⟩ k by
        rw [staticNoiseVar_def, staticNoiseVar_def]]
      exact add_pos_of_pos_of_nonneg (staticNoiseVar_pos net ⟨v, w, α⟩ hU hR k)
        (Finset.sum_nonneg fun j hj ↦ locSlack_aBar_nonneg hZeta.le hv0₀ hv1₀
          haBar₀ k j (Finset.ne_of_mem_erase hj))
    have hDivEq : 1 + s.aHat k / u = (u + s.aHat k) / u := by rw [add_div, div_self huPos.ne']
    have hLogU := Optimization.log_le_logLinearMajorant huPos hu₀Pos
    have hRateK := hRate k; rw [add_assoc, add_comm (s.aHat k), ← add_assoc, huEq] at hRateK
    refine ⟨hDivEq ▸ div_pos hnumPos huPos, ?_⟩
    rw [hDivEq, Real.log_div hnumPos.ne' huPos.ne']; linarith

/-- Anchor tightness of `IsStaticLocApproxFeasible` at any slack-feasible `(v₀, s₀)`. -/
theorem staticLocApprox_tight {net : StaticNetwork}
    {w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)} {α : Fin net.N → ℂ}
    {τ : ℝ} {v₀ : EuclideanSpace ℝ (Fin 3)} {s₀ : StaticLocSlacks net.K}
    (hWell : IsStaticWellPosed net) (hAnchor : IsStaticLocSlackFeasible net w α τ v₀ s₀) :
    IsStaticLocApproxFeasible net w α v₀ s₀ τ v₀ s₀ := by
  rw [isStaticWellPosed_iff] at hWell
  rcases hWell with ⟨_, _, _, hZeta, hEps0Pos, hEps1Pos, _, _, _, _, hU, hR, _⟩
  rw [isStaticLocSlackFeasible_iff] at hAnchor
  rcases hAnchor with ⟨hSep, hv0, hv1, haHat, haBar, hRate, hRis⟩
  have hSepNorm := (isStaticSeparated_iff_norm_pos net v₀).mp hSep
  have hv0bPos : ∀ k, 0 < s₀.v0Bar k := fun k ↦
    (Real.rpow_pos_of_pos (hSepNorm.1 k) _).trans_le (hv0 k).2.2
  have hv1bPos : 0 < s₀.v1Bar := (Real.rpow_pos_of_pos hSepNorm.2.1 _).trans_le hv1.2.2
  have hDenPos : ∀ k, 0 < staticNoiseVar net ⟨v₀, w, α⟩ k +
      ∑ j ∈ Finset.univ.erase k, s₀.aBar k j := fun k ↦
    add_pos_of_pos_of_nonneg (staticNoiseVar_pos net ⟨v₀, w, α⟩ hU hR k)
      (Finset.sum_nonneg fun j hj ↦ locSlack_aBar_nonneg hZeta.le hv0 hv1 haBar k j
        (Finset.ne_of_mem_erase hj))
  have hNumPos : ∀ k, 0 < staticNoiseVar net ⟨v₀, w, α⟩ k + s₀.aHat k +
      ∑ j ∈ Finset.univ.erase k, s₀.aBar k j := fun k ↦ by
    let u := staticNoiseVar net ⟨v₀, w, α⟩ k + ∑ j ∈ Finset.univ.erase k, s₀.aBar k j
    have hu : 0 < u := hDenPos k
    have hMul : staticNoiseVar net ⟨v₀, w, α⟩ k + s₀.aHat k +
        ∑ j ∈ Finset.univ.erase k, s₀.aBar k j = u * (1 + s₀.aHat k / u) := by
      dsimp [u]; rw [mul_add, mul_div_cancel₀ _ hu.ne']; ring
    rw [hMul]; exact mul_pos hu (hRate k).1
  rw [isStaticLocApproxFeasible_iff]
  refine ⟨fun k ↦ ⟨(hv0 k).1,
      (loc_dist_tight hEps0Pos (hSepNorm.1 k) (hv0 k).1 (hv0 k).2.1 (hv0 k).2.2).1⟩,
    fun k ↦ ⟨(Optimization.self_mem_neg_powerMajorant_domain (hv0bPos k) (4 / net.eps0)).1,
      (Optimization.self_mem_neg_powerMajorant_domain (hv0bPos k) (4 / net.eps0)).2, ?_⟩,
    ⟨hv1.1, (loc_dist_tight hEps1Pos hSepNorm.2.1 hv1.1 hv1.2.1 hv1.2.2).1⟩,
    ⟨(Optimization.self_mem_neg_powerMajorant_domain hv1bPos (4 / net.eps1)).1,
      (Optimization.self_mem_neg_powerMajorant_domain hv1bPos (4 / net.eps1)).2, ?_⟩,
    hNumPos, hDenPos, fun k ↦ ?_, fun k ↦ ?_, fun k j hjk ↦ ?_, hRis⟩
  · rw [Optimization.negNormSqMajorant_self (𝕜 := ℝ) v₀ (net.ueLoc k)]
    exact (loc_dist_tight hEps0Pos (hSepNorm.1 k) (hv0 k).1 (hv0 k).2.1 (hv0 k).2.2).2
  · rw [Optimization.negNormSqMajorant_self (𝕜 := ℝ) v₀ net.risLoc]
    exact (loc_dist_tight hEps1Pos hSepNorm.2.1 hv1.1 hv1.2.1 hv1.2.2).2
  · let u := staticNoiseVar net ⟨v₀, w, α⟩ k + ∑ j ∈ Finset.univ.erase k, s₀.aBar k j
    have hu : 0 < u := hDenPos k; rw [Optimization.logLinearMajorant_self hu.ne']
    have hMul : staticNoiseVar net ⟨v₀, w, α⟩ k + s₀.aHat k +
        ∑ j ∈ Finset.univ.erase k, s₀.aBar k j = u * (1 + s₀.aHat k / u) := by
      dsimp [u]; rw [mul_add, mul_div_cancel₀ _ hu.ne']; ring
    rw [hMul, Real.log_mul hu.ne' (hRate k).1.ne']; linarith [(hRate k).2]
  · rw [locNumMajorant_self (hv0bPos k).ne' hv1bPos.ne']; linarith [haHat k]
  · rw [locDenMajorant_self _ _ _ _ _ _ _ (hv0bPos k).ne' hv1bPos.ne']; exact haBar k j hjk

private lemma convex_loc_linear_pos (net : StaticNetwork)
    (v₀ : EuclideanSpace ℝ (Fin 3)) (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt))
    (α : Fin net.N → ℂ)
    (L : Fin net.K → (EuclideanSpace ℝ (Fin 3) × StaticLocSlacks net.K) →ₗ[ℝ] ℝ) :
    Convex ℝ {q : EuclideanSpace ℝ (Fin 3) × StaticLocSlacks net.K |
      ∀ k, 0 < staticNoiseVar net ⟨q.1, w, α⟩ k + L k q} := convex_forall fun k ↦ by
  have hEq : {q : EuclideanSpace ℝ (Fin 3) × StaticLocSlacks net.K |
      0 < staticNoiseVar net ⟨q.1, w, α⟩ k + L k q} =
      {q | 0 < L k q + staticNoiseVar net ⟨v₀, w, α⟩ k} := by
    ext q; simp only [Set.mem_ofPred_eq]
    rw [show staticNoiseVar net ⟨q.1, w, α⟩ k = staticNoiseVar net ⟨v₀, w, α⟩ k by
      rw [staticNoiseVar_def, staticNoiseVar_def], add_comm]
  exact hEq ▸ convex_affine_Ioi (L k) (staticNoiseVar net ⟨v₀, w, α⟩ k)

/-- Convexity of the feasible set of `(v, s)` for `IsStaticLocApproxFeasible`. -/
theorem convex_staticLocApproxFeasible (net : StaticNetwork)
    (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (α : Fin net.N → ℂ)
    (v₀ : EuclideanSpace ℝ (Fin 3)) (s₀ : StaticLocSlacks net.K) (τ : ℝ)
    (hWell : IsStaticWellPosed net)
    (hs₀_v0b : ∀ k, 0 < s₀.v0Bar k) (hs₀_v1b : 0 < s₀.v1Bar)
    (hs₀_den : ∀ k, 0 < staticNoiseVar net ⟨v₀, w, α⟩ k + ∑ j ∈ Finset.univ.erase k, s₀.aBar k j) :
    Convex ℝ {q : EuclideanSpace ℝ (Fin 3) × StaticLocSlacks net.K |
      IsStaticLocApproxFeasible net w α v₀ s₀ τ q.1 q.2} := by
  let Q := EuclideanSpace ℝ (Fin 3) × StaticLocSlacks net.K
  rw [isStaticWellPosed_iff] at hWell
  rcases hWell with ⟨_, _, _, hZeta, _, _, _, _, _, _, _, _, _⟩
  let vL : Q →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun q ↦ q.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let v0hL : Fin net.K → Q →ₗ[ℝ] ℝ := fun k ↦
    { toFun := fun q ↦ q.2.v0Hat k, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let v0bL : Fin net.K → Q →ₗ[ℝ] ℝ := fun k ↦
    { toFun := fun q ↦ q.2.v0Bar k, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let v1hL : Q →ₗ[ℝ] ℝ :=
    { toFun := fun q ↦ q.2.v1Hat, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let v1bL : Q →ₗ[ℝ] ℝ :=
    { toFun := fun q ↦ q.2.v1Bar, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let aHatL : Fin net.K → Q →ₗ[ℝ] ℝ := fun k ↦
    { toFun := fun q ↦ q.2.aHat k, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let aBarL : Fin net.K → Fin net.K → Q →ₗ[ℝ] ℝ := fun k j ↦
    { toFun := fun q ↦ q.2.aBar k j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have h1 := convex_forall fun k ↦ ((convex_Ioi (0 : ℝ)).linear_preimage (v0hL k)).inter
    (convex_dist_lower vL (v0hL k) (net.ueLoc k) (-2 / net.eps0) (s₀.v0Hat k))
  have h2 := convex_forall fun k ↦ convex_dist_upper vL (v0bL k) v₀ (net.ueLoc k) (4 / net.eps0)
    (s₀.v0Bar k)
  have h3 := ((convex_Ioi (0 : ℝ)).linear_preimage v1hL).inter
    (convex_dist_lower vL v1hL net.risLoc (-2 / net.eps1) s₀.v1Hat)
  have h4 := convex_dist_upper vL v1bL v₀ net.risLoc (4 / net.eps1) s₀.v1Bar
  have h5 := convex_loc_linear_pos net v₀ w α
    (fun k ↦ aHatL k + ∑ j ∈ Finset.univ.erase k, aBarL k j)
  have h6 := convex_loc_linear_pos net v₀ w α (fun k ↦ ∑ j ∈ Finset.univ.erase k, aBarL k j)
  have h7 : Convex ℝ {q : Q | ∀ k, 0 < staticNoiseVar net ⟨q.1, w, α⟩ k + q.2.aHat k +
      ∑ j ∈ Finset.univ.erase k, q.2.aBar k j ∧
      τ + Optimization.logLinearMajorant
        (staticNoiseVar net ⟨q.1, w, α⟩ k + ∑ j ∈ Finset.univ.erase k, q.2.aBar k j)
        (staticNoiseVar net ⟨v₀, w, α⟩ k + ∑ j ∈ Finset.univ.erase k, s₀.aBar k j) ≤
      Real.log (staticNoiseVar net ⟨q.1, w, α⟩ k + q.2.aHat k +
        ∑ j ∈ Finset.univ.erase k, q.2.aBar k j)} := convex_forall fun k ↦ by
    let u₀ := staticNoiseVar net ⟨v₀, w, α⟩ k + ∑ j ∈ Finset.univ.erase k, s₀.aBar k j
    have hu₀ : u₀ ≠ 0 := (hs₀_den k).ne'
    let L₁ : Q →ₗ[ℝ] ℝ := aHatL k + ∑ j ∈ Finset.univ.erase k, aBarL k j
    let L₂ : Q →ₗ[ℝ] ℝ := u₀⁻¹ • (∑ j ∈ Finset.univ.erase k, aBarL k j)
    let c₁ : ℝ := staticNoiseVar net ⟨v₀, w, α⟩ k
    let c₂ : ℝ := τ + Real.log u₀ + (staticNoiseVar net ⟨v₀, w, α⟩ k - u₀) / u₀
    have hEq : {q : Q | 0 < staticNoiseVar net ⟨q.1, w, α⟩ k + q.2.aHat k +
        ∑ j ∈ Finset.univ.erase k, q.2.aBar k j ∧
        τ + Optimization.logLinearMajorant
          (staticNoiseVar net ⟨q.1, w, α⟩ k + ∑ j ∈ Finset.univ.erase k, q.2.aBar k j) u₀ ≤
        Real.log (staticNoiseVar net ⟨q.1, w, α⟩ k + q.2.aHat k +
          ∑ j ∈ Finset.univ.erase k, q.2.aBar k j)} =
        {q : Q | 0 < L₁ q + c₁ ∧ L₂ q + c₂ ≤ Real.log (L₁ q + c₁)} := by
      ext q; simp only [Set.mem_ofPred_eq, Optimization.logLinearMajorant_apply, L₁, L₂, c₁, c₂,
        LinearMap.add_apply, LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply,
        aHatL, aBarL, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
      rw [show staticNoiseVar net ⟨q.1, w, α⟩ k = staticNoiseVar net ⟨v₀, w, α⟩ k by
        rw [staticNoiseVar_def, staticNoiseVar_def]]
      have hA : staticNoiseVar net ⟨v₀, w, α⟩ k + q.2.aHat k +
          ∑ j ∈ Finset.univ.erase k, q.2.aBar k j =
          q.2.aHat k + (∑ j ∈ Finset.univ.erase k, q.2.aBar k j) +
            staticNoiseVar net ⟨v₀, w, α⟩ k := by ring
      have hB : τ + (Real.log u₀ +
          (staticNoiseVar net ⟨v₀, w, α⟩ k + ∑ j ∈ Finset.univ.erase k, q.2.aBar k j - u₀) / u₀) =
          u₀⁻¹ * (∑ j ∈ Finset.univ.erase k, q.2.aBar k j) +
            (τ + Real.log u₀ + (staticNoiseVar net ⟨v₀, w, α⟩ k - u₀) / u₀) := by
        field_simp [hu₀]; ring
      rw [hA, hB]
    exact hEq ▸ convex_affine_le_log_affine L₁ L₂ c₁ c₂
  have h8 : Convex ℝ {q : Q | ∀ k, q.2.aHat k +
      locNumMajorant (locCoeff0 net w k k) (locCoeff1 net α w k k) (locCoeff2 net α w k k)
        (q.2.v0Hat k) q.2.v1Hat (q.2.v0Bar k) q.2.v1Bar
        (s₀.v0Hat k) s₀.v1Hat (s₀.v0Bar k) s₀.v1Bar ≤ 0} := convex_forall fun k ↦ by
    let c2 := locCoeff2 net α w k k
    have ha := (convexOn_id convex_univ).comp_linearMap (aHatL k)
    have hq0 := ((Optimization.convexOn_negNormSqMajorant (𝕜 := ℝ) (s₀.v0Hat k)
      (0 : ℝ)).comp_linearMap (v0hL k)).smul (locCoeff0_nonneg hZeta.le w k k)
    have hq1 := ((Optimization.convexOn_negNormSqMajorant (𝕜 := ℝ) s₀.v1Hat
      (0 : ℝ)).comp_linearMap v1hL).smul (locCoeff1_nonneg hZeta.le α w k k)
    have hbil : ConvexOn ℝ Set.univ (fun q : Q ↦
        if 0 < c2 then |c2| * FBilNeg (q.2.v0Hat k) q.2.v1Hat (s₀.v0Hat k) s₀.v1Hat
        else |c2| * FBilPos (q.2.v0Bar k) q.2.v1Bar (s₀.v0Bar k) s₀.v1Bar) := by
      split_ifs
      · exact ((convexOn_FBilNeg (s₀.v0Hat k) s₀.v1Hat).comp_linearMap
          { toFun := fun q : Q ↦ (q.2.v0Hat k, q.2.v1Hat),
            map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }).smul (abs_nonneg c2)
      · exact ((convexOn_FBilPos (hs₀_v0b k) hs₀_v1b).comp_linearMap
          { toFun := fun q : Q ↦ (q.2.v0Bar k, q.2.v1Bar),
            map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }).smul (abs_nonneg c2)
    have hSum := ha.add (hq0.add (hq1.add hbil))
    refine fun p hp q hq a b ha' hb hab ↦ ?_
    have h := hSum.2 (by simp : p ∈ _) (by simp : q ∈ _) ha' hb hab
    dsimp only [Pi.add_apply, Function.comp_apply, id_eq, aHatL, v0hL, v1hL,
      LinearMap.coe_mk, AddHom.coe_mk, c2] at h
    simp only [Set.mem_ofPred_eq, locNumMajorant, smul_eq_mul, add_assoc] at hp hq h ⊢
    linarith [mul_nonpos_of_nonneg_of_nonpos ha' hp, mul_nonpos_of_nonneg_of_nonpos hb hq]
  have h9 : Convex ℝ {q : Q | ∀ k j, j ≠ k →
      locDenMajorant (locCoeff0 net w k j) (locCoeff1 net α w k j) (locCoeff2 net α w k j)
        (q.2.v0Hat k) q.2.v1Hat (q.2.v0Bar k) q.2.v1Bar
        (s₀.v0Hat k) s₀.v1Hat (s₀.v0Bar k) s₀.v1Bar ≤ q.2.aBar k j} :=
    convex_forall fun k ↦ convex_forall fun j ↦ by
      by_cases hjk : j ≠ k
      · have hPosSet : {q : Q | j ≠ k → locDenMajorant (locCoeff0 net w k j)
            (locCoeff1 net α w k j) (locCoeff2 net α w k j) (q.2.v0Hat k) q.2.v1Hat
            (q.2.v0Bar k) q.2.v1Bar (s₀.v0Hat k) s₀.v1Hat (s₀.v0Bar k) s₀.v1Bar ≤ q.2.aBar k j} =
            {q : Q | locDenMajorant (locCoeff0 net w k j) (locCoeff1 net α w k j)
            (locCoeff2 net α w k j) (q.2.v0Hat k) q.2.v1Hat (q.2.v0Bar k) q.2.v1Bar
            (s₀.v0Hat k) s₀.v1Hat (s₀.v0Bar k) s₀.v1Bar ≤ q.2.aBar k j} := by
          ext q; exact ⟨fun h ↦ h hjk, fun h _ ↦ h⟩
        rw [hPosSet]
        let c2 := locCoeff2 net α w k j
        have hsq0 :=
          (convexOn_sq_real.comp_linearMap (v0bL k)).smul (locCoeff0_nonneg hZeta.le w k j)
        have hsq1 := (convexOn_sq_real.comp_linearMap v1bL).smul (locCoeff1_nonneg hZeta.le α w k j)
        have hbil : ConvexOn ℝ Set.univ (fun q : Q ↦
            if 0 < c2 then |c2| * FBilPos (q.2.v0Bar k) q.2.v1Bar (s₀.v0Bar k) s₀.v1Bar
            else |c2| * FBilNeg (q.2.v0Hat k) q.2.v1Hat (s₀.v0Hat k) s₀.v1Hat) := by
          split_ifs
          · exact ((convexOn_FBilPos (hs₀_v0b k) hs₀_v1b).comp_linearMap
              { toFun := fun q : Q ↦ (q.2.v0Bar k, q.2.v1Bar),
                map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }).smul (abs_nonneg c2)
          · exact ((convexOn_FBilNeg (s₀.v0Hat k) s₀.v1Hat).comp_linearMap
              { toFun := fun q : Q ↦ (q.2.v0Hat k, q.2.v1Hat),
                map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }).smul (abs_nonneg c2)
        have hSum := hsq0.add (hsq1.add hbil)
        refine fun p hp q hq a b ha' hb hab ↦ ?_
        rw [Set.mem_ofPred_eq] at hp hq ⊢
        have h := hSum.2 (Set.mem_univ p) (Set.mem_univ q) ha' hb hab
        dsimp only [Pi.add_apply, Function.comp_apply, v0bL, v1bL, LinearMap.coe_mk,
          AddHom.coe_mk] at h
        change locDenMajorant (locCoeff0 net w k j) (locCoeff1 net α w k j)
            (locCoeff2 net α w k j) ((a • p + b • q).2.v0Hat k) (a • p + b • q).2.v1Hat
            ((a • p + b • q).2.v0Bar k) (a • p + b • q).2.v1Bar
            (s₀.v0Hat k) s₀.v1Hat (s₀.v0Bar k) s₀.v1Bar ≤ (a • p + b • q).2.aBar k j
        calc locDenMajorant (locCoeff0 net w k j) (locCoeff1 net α w k j)
              (locCoeff2 net α w k j) ((a • p + b • q).2.v0Hat k) (a • p + b • q).2.v1Hat
              ((a • p + b • q).2.v0Bar k) (a • p + b • q).2.v1Bar
              (s₀.v0Hat k) s₀.v1Hat (s₀.v0Bar k) s₀.v1Bar
            ≤ a * locDenMajorant (locCoeff0 net w k j) (locCoeff1 net α w k j)
                (locCoeff2 net α w k j) (p.2.v0Hat k) p.2.v1Hat
                (p.2.v0Bar k) p.2.v1Bar (s₀.v0Hat k) s₀.v1Hat (s₀.v0Bar k) s₀.v1Bar +
              b * locDenMajorant (locCoeff0 net w k j) (locCoeff1 net α w k j)
                (locCoeff2 net α w k j) (q.2.v0Hat k) q.2.v1Hat
                (q.2.v0Bar k) q.2.v1Bar (s₀.v0Hat k) s₀.v1Hat (s₀.v0Bar k) s₀.v1Bar := by
              simpa only [locDenMajorant, smul_eq_mul, add_assoc, c2, mul_add] using h
          _ ≤ a * p.2.aBar k j + b * q.2.aBar k j :=
              add_le_add (mul_le_mul_of_nonneg_left hp ha') (mul_le_mul_of_nonneg_left hq hb)
          _ = (a • p + b • q).2.aBar k j := rfl
      · have hU : {q : Q | j ≠ k → locDenMajorant (locCoeff0 net w k j)
            (locCoeff1 net α w k j) (locCoeff2 net α w k j) (q.2.v0Hat k) q.2.v1Hat
            (q.2.v0Bar k) q.2.v1Bar (s₀.v0Hat k) s₀.v1Hat (s₀.v0Bar k) s₀.v1Bar ≤ q.2.aBar k j} =
            Set.univ := by ext q; simp [hjk]
        exact hU ▸ convex_univ
  have h10 := convex_ris_power_sq (fun q : Q ↦ q.2.v1Bar ^ 2)
    (convexOn_sq_real.comp_linearMap v1bL) α net.activeSet net.sigmaR2
    (locPowerCoeff net w) (locPowerCoeff_nonneg hZeta.le w) net.pMaxRis
  have hAll := h1.inter (h2.inter (h3.inter (h4.inter (h5.inter (h6.inter (h7.inter
    (h8.inter (h9.inter h10))))))))
  convert hAll using 1
  ext q
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi, Set.mem_ofPred_eq,
    isStaticLocApproxFeasible_iff, LinearMap.add_apply, LinearMap.coe_sum, Finset.sum_apply,
    vL, v0hL, v0bL, v1hL, v1bL, aHatL, aBarL, LinearMap.coe_mk, AddHom.coe_mk, add_assoc]
  refine ⟨fun ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ ↦
      ⟨c1, fun k ↦ ⟨⟨(c2 k).1, (c2 k).2.1⟩, (c2 k).2.2⟩, c3, ⟨⟨c4.1, c4.2.1⟩, c4.2.2⟩,
        c5, c6, fun k ↦ ⟨(c5 k), (c7 k)⟩, c8, c9, c10⟩,
    fun ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ ↦
      ⟨b1, fun k ↦ ⟨(b2 k).1.1, (b2 k).1.2, (b2 k).2⟩, b3, ⟨b4.1.1, b4.1.2, b4.2⟩,
        b5, b6, fun k ↦ (b7 k).2, b8, b9, b10⟩⟩

/-- Literal RIS power surrogate from `\eqref{cons_pris_loc_approx}` (line 411) with extra `∑ k`. -/
noncomputable def staticRisPowerApproxLiteral (net : StaticNetwork)
    (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (α : Fin net.N → ℂ)
    (s : StaticLocSlacks net.K) : ℝ :=
  ∑ n ∈ net.activeSet, ‖α n‖ ^ 2 *
    (net.sigmaR2 + ∑ _k : Fin net.K, locPowerCoeff net w n * s.v1Bar ^ 2)

/-- Definitional equality for `staticRisPowerApproxLiteral`. -/
theorem staticRisPowerApproxLiteral_def (net : StaticNetwork)
    (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (α : Fin net.N → ℂ)
    (s : StaticLocSlacks net.K) :
    staticRisPowerApproxLiteral net w α s =
      ∑ n ∈ net.activeSet, ‖α n‖ ^ 2 *
        (net.sigmaR2 + ∑ _k : Fin net.K, locPowerCoeff net w n * s.v1Bar ^ 2) := rfl

/-- Counterexample showing `staticRisPowerApproxLiteral > net.pMaxRis` (`4 > 2`) for `K = 2`. -/
theorem staticRisPowerApproxLiteral_counterexample :
    ∃ (net : StaticNetwork) (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt))
      (α : Fin net.N → ℂ) (v₀ : EuclideanSpace ℝ (Fin 3)) (s₀ : StaticLocSlacks net.K),
      IsStaticWellPosed net ∧ net.K = 2 ∧
      IsStaticFeasible net ⟨v₀, w, α⟩ ∧
      s₀.v1Bar = ‖v₀ - net.risLoc‖ ^ (-net.eps1 / 2) ∧
      staticRisPower net ⟨v₀, w, α⟩ = net.pMaxRis ∧
      net.pMaxRis < staticRisPowerApproxLiteral net w α s₀ := by
  let ue : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
    fun k ↦ if k = 0 then !₂[1, 0, 0] else !₂[-1, 0, 0]
  let net : StaticNetwork :=
    { K := 2, N := 1, Nt := 1, activeSet := {0}, risLoc := 0, ueLoc := ue,
      g0 := fun _ ↦ 0, G1 := 1, g2 := fun _ ↦ 0, zeta0 := 1, eps0 := 2, eps1 := 2, eps2 := 2,
      pMaxUav := 2, pMaxRis := 2, aMax := 1, sigmaU2 := 1, sigmaR2 := 0 }
  let w : Fin 2 → EuclideanSpace ℂ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 1
  let α : Fin 1 → ℂ := fun _ ↦ 1
  let v₀ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]
  have hv0Norm : ‖v₀‖ = 1 := by
    have h1 : ‖v₀‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, v₀]
    nlinarith [norm_nonneg v₀]
  have hv0NeUe : ∀ k : Fin 2, v₀ ≠ net.ueLoc k := by
    intro k h; have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) h
    have hk : k = 0 ∨ k = 1 := by omega
    rcases hk with rfl | rfl <;> norm_num [v₀, net, ue] at h2
  have hv0NeRis : v₀ ≠ net.risLoc := by
    intro h; have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) h
    norm_num [v₀, net] at h2
  have hRisNeUe : ∀ k : Fin 2, net.risLoc ≠ net.ueLoc k := by
    intro k h; have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) h
    have hk : k = 0 ∨ k = 1 := by omega
    rcases hk with rfl | rfl <;> norm_num [net, ue] at h0
  let s₀ : StaticLocSlacks 2 :=
    { v0Hat := fun _ ↦ 1, v0Bar := fun _ ↦ 1, v1Hat := 1, v1Bar := 1,
      aHat := fun _ ↦ 0, aBar := fun _ _ ↦ 0 }
  refine ⟨net, w, α, v₀, s₀, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, le_rfl, hRisNeUe⟩
  · refine ⟨⟨hv0NeUe, hv0NeRis, hRisNeUe⟩, by norm_num [Fin.sum_univ_two, w], ?_, ?_, ?_⟩
    · intro n hn; have hn0 : n = 0 := Fin.eq_zero n; subst hn0; exact absurd (by simp [net]) hn
    · intro n _; have hn0 : n = 0 := Fin.eq_zero n; subst hn0; simp [net, α]
    · rw [staticRisPower_def]; simp [net, α, w, hv0Norm]
  · simp [s₀, net, hv0Norm]
  · rw [staticRisPower_def]; simp [net, α, w, hv0Norm]
  · rw [staticRisPowerApproxLiteral_def]; simp [net, α, w, s₀]

/-- Literal numerator majorant bound from `\eqref{eq_ahat_approx}` (line 398 of
`arXiv:2306.14008v1`), which prints `-|c2| * FBilNeg` when `c2 ≤ 0` instead of
`+|c2| * FBilPos`. -/
noncomputable def locNumMajorantLiteral
    (c0 c1 c2 v0h v1h v0b v1b v0h₀ v1h₀ v0b₀ v1b₀ : ℝ) : ℝ :=
  c0 * Optimization.negNormSqMajorant (𝕜 := ℝ) v0h v0h₀ 0 +
    c1 * Optimization.negNormSqMajorant (𝕜 := ℝ) v1h v1h₀ 0 +
    if 0 < c2 then |c2| * FBilPos v0h v1h v0h₀ v1h₀ else -(|c2| * FBilNeg v0b v1b v0b₀ v1b₀)

theorem locNumMajorantLiteral_def
    (c0 c1 c2 v0h v1h v0b v1b v0h₀ v1h₀ v0b₀ v1b₀ : ℝ) :
    locNumMajorantLiteral c0 c1 c2 v0h v1h v0b v1b v0h₀ v1h₀ v0b₀ v1b₀ =
      c0 * Optimization.negNormSqMajorant (𝕜 := ℝ) v0h v0h₀ 0 +
        c1 * Optimization.negNormSqMajorant (𝕜 := ℝ) v1h v1h₀ 0 +
        if 0 < c2 then |c2| * FBilPos v0h v1h v0h₀ v1h₀
        else -(|c2| * FBilNeg v0b v1b v0b₀ v1b₀) := rfl

/-- Literal denominator majorant bound from `\eqref{eq_acheck_approx}` (line 404 of
`arXiv:2306.14008v1`), which prints `-|c2| * FBilNeg` when `c2 ≤ 0` instead of
`+|c2| * FBilNeg`. -/
noncomputable def locDenMajorantLiteral
    (c0 c1 c2 v0h v1h v0b v1b v0h₀ v1h₀ v0b₀ v1b₀ : ℝ) : ℝ :=
  c0 * v0b ^ 2 + c1 * v1b ^ 2 +
    if 0 < c2 then |c2| * FBilPos v0b v1b v0b₀ v1b₀ else -(|c2| * FBilNeg v0h v1h v0h₀ v1h₀)

theorem locDenMajorantLiteral_def
    (c0 c1 c2 v0h v1h v0b v1b v0h₀ v1h₀ v0b₀ v1b₀ : ℝ) :
    locDenMajorantLiteral c0 c1 c2 v0h v1h v0b v1b v0h₀ v1h₀ v0b₀ v1b₀ =
      c0 * v0b ^ 2 + c1 * v1b ^ 2 +
        if 0 < c2 then |c2| * FBilPos v0b v1b v0b₀ v1b₀
        else -(|c2| * FBilNeg v0h v1h v0h₀ v1h₀) := rfl

private noncomputable abbrev bilErrataNet : StaticNetwork where
  K := 2; N := 1; Nt := 1; activeSet := ∅; risLoc := 0
  ueLoc := fun k ↦ if k = 0 then !₂[1, 0, 0] else !₂[-1, 0, 0]
  g0 := fun _ ↦ EuclideanSpace.single 0 1
  G1 := 1
  g2 := fun _ ↦ EuclideanSpace.single 0 1
  zeta0 := 1; eps0 := 2; eps1 := 2; eps2 := 2
  pMaxUav := 2; pMaxRis := 1; aMax := 1; sigmaU2 := 1; sigmaR2 := 0

private noncomputable abbrev bilErrataW : Fin 2 → EuclideanSpace ℂ (Fin 1) :=
  fun k ↦ if k = 0 then EuclideanSpace.single 0 1 else EuclideanSpace.single 0 (-1)

private noncomputable abbrev bilErrataAlpha : Fin 1 → ℂ := fun _ ↦ -1
private noncomputable abbrev bilErrataV0 : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]

private lemma bilErrataV0_norm : ‖bilErrataV0‖ = 1 := by
  have h1 : ‖bilErrataV0‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]
  nlinarith [norm_nonneg bilErrataV0]

private lemma bilErrata_norm_ue (k : Fin 2) : ‖bilErrataV0 - bilErrataNet.ueLoc k‖ = √2 := by
  have hsq : ‖bilErrataV0 - bilErrataNet.ueLoc k‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    fin_cases k <;> simp <;> norm_num
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma bilErrata_norm_ris_ue (k : Fin 2) :
    ‖bilErrataNet.risLoc - bilErrataNet.ueLoc k‖ = 1 := by
  have hsq : ‖bilErrataNet.risLoc - bilErrataNet.ueLoc k‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    fin_cases k <;> simp
  nlinarith [norm_nonneg (bilErrataNet.risLoc - bilErrataNet.ueLoc k)]

private lemma bilErrata_wellPosed : IsStaticWellPosed bilErrataNet := by
  refine ⟨by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, fun k h ↦ ?_⟩
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) h
  fin_cases k <;> simp at h0

private lemma bilErrata_risUe_0 :
    risUeChannel 1 2 0 !₂[1, 0, 0] (EuclideanSpace.single 0 (1 : ℂ) : EuclideanSpace ℂ (Fin 1)) =
      EuclideanSpace.single 0 (1 : ℂ) := by
  ext n; fin_cases n
  have h1 : ‖(0 : EuclideanSpace ℝ (Fin 3)) - !₂[1, 0, 0]‖ = 1 := bilErrata_norm_ris_ue 0
  rw [risUeChannel_apply, h1]; simp

private lemma bilErrata_lin_single (c : ℂ) :
    Matrix.toEuclideanLin (risMatrix bilErrataAlpha)
        (EuclideanSpace.single 0 c : EuclideanSpace ℂ (Fin 1)) =
      EuclideanSpace.single 0 (-c) := by
  ext i; fin_cases i
  simp [Matrix.toLpLin_apply, bilErrataAlpha]

private lemma bilErrata_feasible :
    IsStaticFeasible bilErrataNet ⟨bilErrataV0, bilErrataW, bilErrataAlpha⟩ := by
  refine ⟨⟨fun k h ↦ ?_, fun h ↦ ?_, bilErrata_wellPosed.2.2.2.2.2.2.2.2.2.2.2.2⟩,
    ?_, fun _ _ ↦ by norm_num [bilErrataAlpha], fun _ h ↦ by simp at h,
    by rw [staticRisPower_def]; simp⟩
  · have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) h
    fin_cases k <;> simp at h2
  · have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) h
    norm_num at h2
  · simp [Fin.sum_univ_two, bilErrataW]; norm_num

private lemma bilErrata_c2_00 :
    locCoeff2 bilErrataNet bilErrataAlpha bilErrataW 0 0 = -2 := by
  rw [locCoeff2_apply]
  simp [bilErrata_risUe_0, bilErrataW, bilErrata_lin_single, PiLp.inner_apply]

private lemma bilErrata_c2_01 :
    locCoeff2 bilErrataNet bilErrataAlpha bilErrataW 0 1 = -2 := by
  rw [locCoeff2_apply]
  simp [bilErrata_risUe_0, bilErrataW, bilErrata_lin_single, PiLp.inner_apply]

/-- Counterexample showing that for `c_{2,00} < 0` on a well-posed feasible network, the literal
printed surrogate `locNumMajorantLiteral` (`\eqref{eq_ahat_approx}`, line 398) violates slack
majorization `locNumSlackBound < -locNumMajorantLiteral`, invalidating SCA soundness. -/
theorem locNumMajorantLiteral_counterexample :
    ∃ (net : StaticNetwork) (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt))
      (α : Fin net.N → ℂ) (v₀ : EuclideanSpace ℝ (Fin 3))
      (s₀ s : StaticLocSlacks net.K) (k : Fin net.K),
      IsStaticWellPosed net ∧ IsStaticFeasible net ⟨v₀, w, α⟩ ∧
      s₀ = canonicalStaticLocSlacks net w α v₀ ∧
      0 < s.v0Hat k ∧ s.v0Hat k ≤ ‖v₀ - net.ueLoc k‖ ^ (-net.eps0 / 2) ∧
      ‖v₀ - net.ueLoc k‖ ^ (-net.eps0 / 2) ≤ s.v0Bar k ∧
      0 < s.v1Hat ∧ s.v1Hat ≤ ‖v₀ - net.risLoc‖ ^ (-net.eps1 / 2) ∧
      ‖v₀ - net.risLoc‖ ^ (-net.eps1 / 2) ≤ s.v1Bar ∧
      locCoeff2 net α w k k < 0 ∧
      locNumSlackBound (locCoeff0 net w k k) (locCoeff1 net α w k k)
          (locCoeff2 net α w k k) (s.v0Hat k) s.v1Hat (s.v0Bar k) s.v1Bar <
        -(locNumMajorantLiteral (locCoeff0 net w k k) (locCoeff1 net α w k k)
          (locCoeff2 net α w k k) (s.v0Hat k) s.v1Hat (s.v0Bar k) s.v1Bar
          (s₀.v0Hat k) s₀.v1Hat (s₀.v0Bar k) s₀.v1Bar) := by
  let s₀ := canonicalStaticLocSlacks bilErrataNet bilErrataW bilErrataAlpha bilErrataV0
  let s : StaticLocSlacks 2 :=
    { s₀ with v0Bar := fun _ ↦ 2, v1Bar := 2 }
  have hc0 : locCoeff0 bilErrataNet bilErrataW 0 0 = 1 := by
    rw [locCoeff0_apply]; simp [bilErrataW]
  have hc1 : locCoeff1 bilErrataNet bilErrataAlpha bilErrataW 0 0 = 1 := by
    rw [locCoeff1_apply]
    simp [bilErrata_risUe_0, bilErrataW, bilErrata_lin_single, PiLp.inner_apply]
  have hDist0_le : ‖bilErrataV0 - bilErrataNet.ueLoc 0‖ ^ (-bilErrataNet.eps0 / 2) ≤ 2 := by
    have h1 : ‖bilErrataV0 - bilErrataNet.ueLoc 0‖ ^ (-bilErrataNet.eps0 / 2) ≤ 1 := by
      refine Real.rpow_le_one_of_one_le_of_nonpos ?_ (by norm_num)
      rw [bilErrata_norm_ue 0]
      exact Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  have hDist1 : ‖bilErrataV0 - bilErrataNet.risLoc‖ ^ (-bilErrataNet.eps1 / 2) = 1 := by
    simp [bilErrataV0_norm]
  refine ⟨bilErrataNet, bilErrataW, bilErrataAlpha, bilErrataV0, s₀, s, 0,
    bilErrata_wellPosed, bilErrata_feasible, rfl, ?_, le_rfl, hDist0_le, ?_, le_rfl, ?_,
    by rw [bilErrata_c2_00]; norm_num, ?_⟩
  · exact Real.rpow_pos_of_pos (by rw [bilErrata_norm_ue 0]; positivity) _
  · exact Real.rpow_pos_of_pos (by simp [bilErrataV0_norm]) _
  · rw [hDist1]; norm_num [s]
  · rw [locNumSlackBound_def, locNumMajorantLiteral_def, hc0, hc1, bilErrata_c2_00]
    have hF0 : Optimization.negNormSqMajorant (𝕜 := ℝ) (s.v0Hat 0) (s₀.v0Hat 0) 0 =
        -(s₀.v0Hat 0 ^ 2) := by
      have hEq : s.v0Hat 0 = s₀.v0Hat 0 := rfl
      rw [hEq, Optimization.negNormSqMajorant_self]; simp [Real.norm_eq_abs, sq_abs]
    have hF1 : Optimization.negNormSqMajorant (𝕜 := ℝ) s.v1Hat s₀.v1Hat 0 = -(s₀.v1Hat ^ 2) := by
      have hEq : s.v1Hat = s₀.v1Hat := rfl
      rw [hEq, Optimization.negNormSqMajorant_self]; simp [Real.norm_eq_abs, sq_abs]
    have hs0_v0h : s₀.v0Hat 0 = √2 ^ (-1 : ℝ) := by
      dsimp only [s₀]
      rw [canonicalStaticLocSlacks_def]; dsimp only; rw [bilErrata_norm_ue 0]; norm_num
    have hs0_v0b : s₀.v0Bar 0 = √2 ^ (-1 : ℝ) := hs0_v0h
    have hs0_v1h : s₀.v1Hat = 1 := by
      dsimp only [s₀]
      rw [canonicalStaticLocSlacks_def]; dsimp only; simp [bilErrataV0_norm]
    have hs0_v1b : s₀.v1Bar = 1 := hs0_v1h
    have hfb : FBilNeg (s.v0Bar 0) s.v1Bar (s₀.v0Bar 0) s₀.v1Bar =
        ((2 - 2 : ℝ) ^ 2 + (s₀.v0Bar 0 + 1) ^ 2 - 2 * (s₀.v0Bar 0 + 1) * (2 + 2)) / 4 := by
      simp only [FBilNeg_apply, Optimization.negBilinearMajorant_apply, s, hs0_v1b]; ring
    have hPos : 0 < s₀.v0Bar 0 := by
      rw [hs0_v0b]; exact Real.rpow_pos_of_pos (by positivity) _
    have hSq : s₀.v0Bar 0 ^ 2 < 1 := by
      rw [hs0_v0b, Real.rpow_neg_one, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [hF0, hF1, hfb]
    have hs_v0h : s.v0Hat 0 = s₀.v0Bar 0 := rfl
    have hs_v1h : s.v1Hat = 1 := hs0_v1h
    have hs_v0b : s.v0Bar 0 = 2 := rfl
    have hs_v1b : s.v1Bar = 2 := rfl
    rw [hs_v0h, hs_v1h, hs_v0b, hs_v1b]
    norm_num
    nlinarith [sq_nonneg (s₀.v0Bar 0 - 3), hPos, hSq]

/-- Counterexample showing that for `c_{2,01} < 0` on a well-posed feasible network, the literal
printed surrogate `locDenMajorantLiteral` (`\eqref{eq_acheck_approx}`, line 404) strictly exceeds
the exact denominator slack bound even at the expansion anchor `s₀`. -/
theorem locDenMajorantLiteral_counterexample :
    ∃ (net : StaticNetwork) (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt))
      (α : Fin net.N → ℂ) (v₀ : EuclideanSpace ℝ (Fin 3))
      (s₀ : StaticLocSlacks net.K) (k j : Fin net.K),
      j ≠ k ∧ IsStaticWellPosed net ∧ IsStaticFeasible net ⟨v₀, w, α⟩ ∧
      s₀ = canonicalStaticLocSlacks net w α v₀ ∧
      locCoeff2 net α w k j < 0 ∧
      locDenSlackBound (locCoeff0 net w k j) (locCoeff1 net α w k j)
          (locCoeff2 net α w k j) (s₀.v0Hat k) s₀.v1Hat (s₀.v0Bar k) s₀.v1Bar <
        locDenMajorantLiteral (locCoeff0 net w k j) (locCoeff1 net α w k j)
          (locCoeff2 net α w k j) (s₀.v0Hat k) s₀.v1Hat (s₀.v0Bar k) s₀.v1Bar
          (s₀.v0Hat k) s₀.v1Hat (s₀.v0Bar k) s₀.v1Bar := by
  let s₀ := canonicalStaticLocSlacks bilErrataNet bilErrataW bilErrataAlpha bilErrataV0
  refine ⟨bilErrataNet, bilErrataW, bilErrataAlpha, bilErrataV0, s₀, 0, 1,
    by decide, bilErrata_wellPosed, bilErrata_feasible, rfl,
    by rw [bilErrata_c2_01]; norm_num, ?_⟩
  rw [locDenSlackBound_def, locDenMajorantLiteral_def, bilErrata_c2_01]
  have hpos0 : 0 < s₀.v0Hat 0 := by
    dsimp only [s₀]
    rw [canonicalStaticLocSlacks_def]; dsimp only
    exact Real.rpow_pos_of_pos (by rw [bilErrata_norm_ue 0]; positivity) _
  have hpos1 : 0 < s₀.v1Hat := by
    dsimp only [s₀]
    rw [canonicalStaticLocSlacks_def]; dsimp only
    exact Real.rpow_pos_of_pos (by simp [bilErrataV0_norm]) _
  have hv0 : s₀.v0Bar 0 = s₀.v0Hat 0 := rfl
  have hv1 : s₀.v1Bar = s₀.v1Hat := rfl
  rw [hv0, hv1, FBilNeg_self, fBil_apply]
  norm_num; nlinarith [mul_pos hpos0 hpos1]

end Papers.arxiv_2306_14008

end
