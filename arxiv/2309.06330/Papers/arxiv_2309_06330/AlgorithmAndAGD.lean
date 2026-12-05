module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingwang Li, Housheng Su, "Decentralized
   Constraint-Coupled Optimization with Inexact Oracle", arXiv:2309.06330,
   https://arxiv.org/abs/2309.06330. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06330.KeyLMI

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Per-Agent Stopping Criterion, Nesterov AGD (`alg:AGD`), and `Lemma inner_iteration`

Formalizes the local inner subproblem (`inner_problem`, `iDDGT.tex:631-633`), the per-agent
error and gradient-norm stopping conditions (`iDDGT.tex:759-773`), Nesterov's constant-momentum
Accelerated Gradient Descent (`alg:AGD`, `iDDGT.tex:734-748`) wired to
`Optimization.dualFGMIter`, the repaired sufficient iteration count (`Lemma inner_iteration`,
`iDDGT.tex:776-778`) covering both `μ_i < l_i` and `μ_i = l_i`, and two Case-1 counterexamples
for the missing `+ A_i^⊤ λ_i^k` term and the false necessity claim at `μ_i = l_i`.

## Main declarations

* `innerSubObj`, `innerSubGrad`, `inner_error_i_implies_inner_error`,
  `grad_norm_stopping_sufficient`.
* `agdBeta`, `agdBeta_eq_nesterov`, `agdIter`, `agdExtrap`, `agdIter_recurrence`,
  `inner_iteration`, `inner_iteration_stacked`.
* `inner_iteration_missing_dual_term_counterexample`,
  `inner_iteration_false_necessity_counterexample`.
-/

public section

noncomputable section

open scoped BigOperators InnerProductSpace Matrix RealInnerProductSpace
open Filter Set

namespace Papers.arxiv_2309_06330

/-! ### 1. Local Inner Subproblem and Stopping Criteria -/

section InnerSubproblem

/-- Local inner objective `F_i^k(x_i) = f_i(x_i) + ⟪λ_i^k, A_i x_i - (1/n) b⟫`
(`iDDGT.tex:632, 764`). -/
def innerSubObj {n p : ℕ} {d : Fin n → ℕ}
    (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (b lam_i : EuclideanSpace ℝ (Fin p)) (i : Fin n)
    (xi : EuclideanSpace ℝ (Fin (d i))) : ℝ :=
  f i xi + ⟪lam_i, localCLM A i xi - (n : ℝ)⁻¹ • b⟫_ℝ

theorem innerSubObj_def {n p : ℕ} {d : Fin n → ℕ}
    (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (b lam_i : EuclideanSpace ℝ (Fin p)) (i : Fin n)
    (xi : EuclideanSpace ℝ (Fin (d i))) :
    innerSubObj f A b lam_i i xi = f i xi + ⟪lam_i, localCLM A i xi - (n : ℝ)⁻¹ • b⟫_ℝ := by
  unfold innerSubObj; rfl

/-- Gradient `∇F_i^k(x_i) = ∇f_i(x_i) + A_i^⊤ λ_i^k` (`iDDGT.tex:767`, repaired `∇f_i`). -/
def innerSubGrad {n p : ℕ} {d : Fin n → ℕ}
    (g : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin (d i)))
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (lam_i : EuclideanSpace ℝ (Fin p)) (i : Fin n)
    (xi : EuclideanSpace ℝ (Fin (d i))) : EuclideanSpace ℝ (Fin (d i)) :=
  g i xi + (localCLM A i).adjoint lam_i

theorem innerSubGrad_def {n p : ℕ} {d : Fin n → ℕ}
    (g : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin (d i)))
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (lam_i : EuclideanSpace ℝ (Fin p)) (i : Fin n)
    (xi : EuclideanSpace ℝ (Fin (d i))) :
    innerSubGrad g A lam_i i xi = g i xi + (localCLM A i).adjoint lam_i := by
  unfold innerSubGrad; rfl

section SubproblemProps

variable {n p : ℕ} {d : Fin n → ℕ}
  {f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ}
  {g : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin (d i))}
  {μ l : Fin n → ℝ}

theorem strongConvexOn_innerSubObj (h : AgentSmoothStrongConvex (n := n) (d := d) f g μ l)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (b lam_i : EuclideanSpace ℝ (Fin p)) (i : Fin n) :
    StrongConvexOn Set.univ (μ i) (innerSubObj f A b lam_i i) := by
  refine ⟨convex_univ, fun x _ y _ a b_ ha hb hab ↦ ?_⟩
  have hsc := (h.strongConvex i).2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [innerSubObj_def, map_add, map_smul, smul_eq_mul] at hsc ⊢
  have hid : a • localCLM A i x + b_ • localCLM A i y - (n : ℝ)⁻¹ • b =
      a • (localCLM A i x - (n : ℝ)⁻¹ • b) + b_ • (localCLM A i y - (n : ℝ)⁻¹ • b) := by
    rw [smul_sub, smul_sub]
    have h1 : a • ((n : ℝ)⁻¹ • b) + b_ • ((n : ℝ)⁻¹ • b) = (n : ℝ)⁻¹ • b := by
      rw [← add_smul, hab, one_smul]
    calc a • localCLM A i x + b_ • localCLM A i y - (n : ℝ)⁻¹ • b
        = a • localCLM A i x + b_ • localCLM A i y -
            (a • ((n : ℝ)⁻¹ • b) + b_ • ((n : ℝ)⁻¹ • b)) := by rw [h1]
      _ = (a • localCLM A i x - a • ((n : ℝ)⁻¹ • b)) +
            (b_ • localCLM A i y - b_ • ((n : ℝ)⁻¹ • b)) := by abel
  rw [hid, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  linarith

theorem hasLipschitzGrad_innerSubObj (h : AgentSmoothStrongConvex (n := n) (d := d) f g μ l)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (b lam_i : EuclideanSpace ℝ (Fin p)) (i : Fin n) :
    TauCeti.HasLipschitzGrad (l i)
      (innerSubObj f A b lam_i i) (innerSubGrad g A lam_i i) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨(h.l_pos i).le, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hd1 := (h.lipschitzGrad i).hasFDerivAt x
    have hd2 : HasFDerivAt
        (fun xi : EuclideanSpace ℝ (Fin (d i)) ↦
          ⟪lam_i, localCLM A i xi - (n : ℝ)⁻¹ • b⟫_ℝ)
        (innerSL ℝ ((localCLM A i).adjoint lam_i)) x := by
      have hsub := ((innerSL ℝ lam_i).comp (localCLM A i)).hasFDerivAt (x := x) |>.sub
        (hasFDerivAt_const (𝕜 := ℝ) ⟪lam_i, (n : ℝ)⁻¹ • b⟫_ℝ x)
      refine (hsub.congr_of_eventuallyEq (Eventually.of_forall fun xi ↦ ?_) ).congr_fderiv ?_
      · simp [inner_sub_right]
      · ext v
        change ⟪lam_i, localCLM A i v⟫_ℝ - 0 = ⟪(localCLM A i).adjoint lam_i, v⟫_ℝ
        rw [sub_zero]
        exact (ContinuousLinearMap.adjoint_inner_left (localCLM A i) v lam_i).symm
    refine (hd1.add hd2).congr_of_eventuallyEq (Eventually.of_forall fun xi ↦ ?_) |>.congr_fderiv ?_
    · simp [innerSubObj_def]
    · ext v
      simp [innerSubGrad_def]
  · simpa [innerSubGrad_def, add_sub_add_right_eq_sub] using (h.lipschitzGrad i).lipschitz x y

theorem innerSubGrad_primalBlockOpt (h : AgentSmoothStrongConvex (n := n) (d := d) f g μ l)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (lam_i : EuclideanSpace ℝ (Fin p)) (i : Fin n) :
    innerSubGrad g A lam_i i (primalBlockOpt f A lam_i i) = 0 := by
  rw [innerSubGrad_def, grad_primalBlockOpt h A lam_i i, neg_add_cancel]

theorem innerSubObj_isMinOn_primalBlockOpt (h : AgentSmoothStrongConvex (n := n) (d := d) f g μ l)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (b lam_i : EuclideanSpace ℝ (Fin p)) (i : Fin n) :
    IsMinOn (innerSubObj f A b lam_i i) Set.univ (primalBlockOpt f A lam_i i) := by
  intro xi _
  change innerSubObj f A b lam_i i (primalBlockOpt f A lam_i i) ≤ innerSubObj f A b lam_i i xi
  simp only [innerSubObj_def]
  exact primalBlockOpt_isMinOn h A b lam_i i (mem_univ xi)

end SubproblemProps

/-- **Remark (`iDDGT.tex:759-762`)**: satisfying per-agent accuracy `‖x_i^{k+1} - x_i^*(λ_i^k)‖ ≤
δ^{k+1} / √n` for every agent `i` implies the stacked error bound `inner_error`. -/
theorem inner_error_i_implies_inner_error {n p : ℕ} [NeZero n] {d : Fin n → ℕ}
    (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (lam_k : StackedZ n p) (x_next : StackedX d) {δ_next : ℝ} (hδ : 0 ≤ δ_next)
    (hi : ∀ i : Fin n, ‖x_next i - primalBlockOpt f A (lam_k i) i‖ ≤ δ_next / Real.sqrt n) :
    ‖x_next - primalFullOpt f A lam_k‖ ≤ δ_next := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsq_le : ‖x_next - primalFullOpt f A lam_k‖ ^ 2 ≤ δ_next ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hterm : ∀ i : Fin n,
        ‖(x_next - primalFullOpt f A lam_k) i‖ ^ 2 ≤ δ_next ^ 2 / n := fun i ↦ by
      rw [PiLp.sub_apply, primalFullOpt_apply]
      have hp := pow_le_pow_left₀ (norm_nonneg _) (hi i) 2
      rwa [div_pow, Real.sq_sqrt hn_pos.le] at hp
    calc ∑ i : Fin n, ‖(x_next - primalFullOpt f A lam_k) i‖ ^ 2
        ≤ ∑ _i : Fin n, (δ_next ^ 2 / n) := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = n * (δ_next ^ 2 / n) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = δ_next ^ 2 := mul_div_cancel₀ (δ_next ^ 2) hn_pos.ne'
  exact le_of_sq_le_sq hsq_le hδ

/-- **Remark (`iDDGT.tex:764-772`, repaired `∇f_i`)**: the local gradient stopping condition
`‖∇f_i(x_i^{k+1}) + A_i^⊤ λ_i^k‖ ≤ μ δ^{k+1} / √n` implies
`‖x_i^{k+1} - x_i^*(λ_i^k)‖ ≤ δ^{k+1} / √n`. -/
theorem grad_norm_stopping_sufficient {n p : ℕ} [NeZero n] {d : Fin n → ℕ}
    {f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {g : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin (d i))}
    {μ l : Fin n → ℝ} (h : AgentSmoothStrongConvex (n := n) (d := d) f g μ l)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (b lam_i : EuclideanSpace ℝ (Fin p)) (i : Fin n)
    {xi : EuclideanSpace ℝ (Fin (d i))} {δ_next : ℝ}
    (hstop : ‖innerSubGrad g A lam_i i xi‖ ≤ muMin μ * δ_next / Real.sqrt n) :
    ‖xi - primalBlockOpt f A lam_i i‖ ≤ δ_next / Real.sqrt n := by
  have hcoerc := convex_property (strongConvexOn_innerSubObj h A b lam_i i)
    (hasLipschitzGrad_innerSubObj h A b lam_i i).hasFDerivAt xi (primalBlockOpt f A lam_i i)
  rw [innerSubGrad_primalBlockOpt h A lam_i i, sub_zero] at hcoerc
  have hμm_pos : 0 < muMin μ := muMin_pos h
  have hle : muMin μ * ‖xi - primalBlockOpt f A lam_i i‖ ≤
      muMin μ * (δ_next / Real.sqrt n) := by
    calc muMin μ * ‖xi - primalBlockOpt f A lam_i i‖
        ≤ μ i * ‖xi - primalBlockOpt f A lam_i i‖ :=
          mul_le_mul_of_nonneg_right (muMin_le μ i) (norm_nonneg _)
      _ ≤ ‖innerSubGrad g A lam_i i xi‖ := hcoerc
      _ ≤ muMin μ * δ_next / Real.sqrt n := hstop
      _ = muMin μ * (δ_next / Real.sqrt n) := by ring
  exact le_of_mul_le_mul_left hle hμm_pos

end InnerSubproblem

/-! ### 2. Nesterov's AGD (`alg:AGD`) and Repaired `Lemma inner_iteration` -/

section AGDAndInnerIteration

/-- Nesterov constant momentum `(√κ - 1) / (√κ + 1)` with `κ = l_i / μ_i` (`alg:AGD`,
`iDDGT.tex:739, 745`). -/
def agdBeta (μ_i l_i : ℝ) : ℝ :=
  (Real.sqrt (l_i / μ_i) - 1) / (Real.sqrt (l_i / μ_i) + 1)

theorem agdBeta_def (μ_i l_i : ℝ) :
    agdBeta μ_i l_i = (Real.sqrt (l_i / μ_i) - 1) / (Real.sqrt (l_i / μ_i) + 1) := by
  unfold agdBeta; rfl

theorem agdBeta_eq_nesterov {μ_i l_i : ℝ} (hμ : 0 < μ_i) (hμl : μ_i ≤ l_i) :
    agdBeta μ_i l_i = (1 - Real.sqrt (μ_i / l_i)) / (1 + Real.sqrt (μ_i / l_i)) := by
  have hl : 0 < l_i := hμ.trans_le hμl
  let q := Real.sqrt (μ_i / l_i)
  let κ := Real.sqrt (l_i / μ_i)
  have hq_pos : 0 < q := Real.sqrt_pos.mpr (div_pos hμ hl)
  have hκ_pos : 0 < κ := Real.sqrt_pos.mpr (div_pos hl hμ)
  have hqκ : q * κ = 1 := by
    change Real.sqrt (μ_i / l_i) * Real.sqrt (l_i / μ_i) = 1
    rw [← Real.sqrt_mul (div_pos hμ hl).le,
      show (μ_i / l_i) * (l_i / μ_i) = 1 by field_simp [hμ.ne', hl.ne'],
      Real.sqrt_one]
  rw [agdBeta_def]
  change (κ - 1) / (κ + 1) = (1 - q) / (1 + q)
  have h1 : κ + 1 ≠ 0 := by linarith
  have h2 : 1 + q ≠ 0 := by linarith
  field_simp [h1, h2]
  nlinarith

/-- Iterated Nesterov AGD sequence (`alg:AGD`, `iDDGT.tex:734-748`) realized via
`Optimization.dualFGMIter`. -/
def agdIter {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ_i l_i : ℝ) (grad : E → E) (x0 : E) (k : ℕ) : E :=
  (Optimization.dualFGMIter (1 / l_i) (agdBeta μ_i l_i) grad x0 k).cur

theorem agdIter_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ_i l_i : ℝ) (grad : E → E) (x0 : E) (k : ℕ) :
    agdIter μ_i l_i grad x0 k =
      (Optimization.dualFGMIter (1 / l_i) (agdBeta μ_i l_i) grad x0 k).cur := by
  unfold agdIter; rfl

/-- Nesterov extrapolated point `y^k = x^k + β (x^k - x^{k-1})` in `alg:AGD` lines `742, 745`. -/
def agdExtrap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ_i l_i : ℝ) (grad : E → E) (x0 : E) (k : ℕ) : E :=
  Optimization.dualFGMExtrap (agdBeta μ_i l_i)
    (Optimization.dualFGMIter (1 / l_i) (agdBeta μ_i l_i) grad x0 k)

theorem agdIter_recurrence {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ_i l_i : ℝ) (grad : E → E) (x0 : E) :
    agdIter μ_i l_i grad x0 0 = x0 ∧
      agdExtrap μ_i l_i grad x0 0 = x0 ∧
      (∀ k : ℕ, agdIter μ_i l_i grad x0 (k + 1) =
        agdExtrap μ_i l_i grad x0 k - (1 / l_i) • grad (agdExtrap μ_i l_i grad x0 k)) ∧
      (∀ k : ℕ, agdExtrap μ_i l_i grad x0 (k + 1) =
        agdIter μ_i l_i grad x0 (k + 1) +
          agdBeta μ_i l_i • (agdIter μ_i l_i grad x0 (k + 1) - agdIter μ_i l_i grad x0 k)) := by
  refine ⟨by simp [agdIter_def], by simp [agdExtrap], fun k ↦ by
    simp [agdIter_def, agdExtrap], fun k ↦ by
    simp [agdIter_def, agdExtrap, Optimization.dualFGMExtrap_def]⟩

private lemma agdIter_eq_min_of_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ' : ℝ} (hμ : 0 < μ') {Φ : E → ℝ} {gΦ : E → E}
    (hsc : StrongConvexOn Set.univ μ' Φ) (hsm : TauCeti.HasLipschitzGrad μ' Φ gΦ)
    {xStar : E} (hgStar : gΦ xStar = 0) (x0 : E) :
    ∀ k : ℕ, 1 ≤ k → agdIter μ' μ' gΦ x0 k = xStar := by
  have hlin : ∀ u : E, gΦ u = μ' • (u - xStar) := fun u ↦ by
    have h1 := hsc.add_inner_add_half_le_of_hasFDerivAt (hsm.hasFDerivAt u) xStar
    have h2 := hsc.add_inner_add_half_le_of_hasFDerivAt (hsm.hasFDerivAt xStar) u
    rw [hgStar, inner_zero_left, add_zero] at h2
    rw [show xStar - u = -(u - xStar) by abel, inner_neg_right, norm_neg] at h1
    have hcoerc : μ' * ‖u - xStar‖ ^ 2 ≤ ⟪gΦ u, u - xStar⟫_ℝ := by linarith
    have hlip := hsm.lipschitz u xStar
    rw [hgStar, sub_zero] at hlip
    have hsq_lip : ‖gΦ u‖ ^ 2 ≤ μ' ^ 2 * ‖u - xStar‖ ^ 2 := by
      have hp := pow_le_pow_left₀ (norm_nonneg _) hlip 2
      rwa [mul_pow] at hp
    have hdiff_sq : ‖gΦ u - μ' • (u - xStar)‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hμ.le, real_inner_smul_right, mul_pow]
      nlinarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hdiff_sq (sq_nonneg _))))
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [agdIter_def, Optimization.dualFGMIter_succ, Optimization.dualFGMStep_cur]
  set w := Optimization.dualFGMExtrap (agdBeta μ' μ')
    (Optimization.dualFGMIter (1 / μ') (agdBeta μ' μ') gΦ x0 m)
  rw [hlin w, smul_smul, one_div_mul_cancel hμ.ne', one_smul]
  abel

private lemma agdIter_fixed_point {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ_i l_i : ℝ) {grad : E → E} {xStar : E} (hg : grad xStar = 0) :
    ∀ k : ℕ, Optimization.dualFGMIter (1 / l_i) (agdBeta μ_i l_i) grad xStar k =
      Optimization.dualFGMInit xStar
  | 0 => rfl
  | k + 1 => by
    rw [Optimization.dualFGMIter_succ, agdIter_fixed_point μ_i l_i hg k]
    ext <;> simp [Optimization.dualFGMStep_def, hg]

/-- **Repaired `Lemma inner_iteration`** (`iDDGT.tex:776-778`, proof `1109-1127`):
Under `Assumption 1 (convex)`, when agent `i` applies Nesterov's AGD (`alg:AGD`) to the local
inner problem `innerSubObj f A b lam_i i`, any number of iterations `T` with
`T ≥ √(l_i/μ_i) ln(n (l_i + μ_i) ‖∇f_i(x_0) + A_i^⊤ λ_i^k‖^2 / ((δ^{k+1})^2 μ^3))`
(or any `T ≥ 0` if `∇f_i(x_0) + A_i^⊤ λ_i^k = 0`) suffices to achieve
`‖x_i^T - x_i^*(λ_i^k)‖ ≤ δ^{k+1} / √n`, covering both `μ_i < l_i` and `μ_i = l_i`. -/
theorem inner_iteration {n p : ℕ} [NeZero n] {d : Fin n → ℕ} [∀ i, NeZero (d i)]
    {f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {g : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin (d i))}
    {μ l : Fin n → ℝ} (h : AgentSmoothStrongConvex (n := n) (d := d) f g μ l)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (b lam_i : EuclideanSpace ℝ (Fin p)) (i : Fin n)
    (x0 : EuclideanSpace ℝ (Fin (d i))) {δ_next : ℝ} (hδ : 0 < δ_next) {T : ℕ}
    (hT : innerSubGrad g A lam_i i x0 = 0 ∨
      Real.sqrt (l i / μ i) * Real.log
        ((n : ℝ) * (l i + μ i) * ‖innerSubGrad g A lam_i i x0‖ ^ 2 /
          (δ_next ^ 2 * muMin μ ^ 3)) ≤ (T : ℝ)) :
    ‖agdIter (μ i) (l i) (innerSubGrad g A lam_i i) x0 T - primalBlockOpt f A lam_i i‖ ≤
      δ_next / Real.sqrt n := by
  let F_i := innerSubObj f A b lam_i i
  let gF_i := innerSubGrad g A lam_i i
  let xStar := primalBlockOpt f A lam_i i
  have hsc := strongConvexOn_innerSubObj h A b lam_i i
  have hsm := hasLipschitzGrad_innerSubObj h A b lam_i i
  have hgStar : gF_i xStar = 0 := innerSubGrad_primalBlockOpt h A lam_i i
  have hmin : IsMinOn F_i Set.univ xStar := innerSubObj_isMinOn_primalBlockOpt h A b lam_i i
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hμ_pos : 0 < μ i := h.mu_pos i
  have hl_pos : 0 < l i := h.l_pos i
  have hμl : μ i ≤ l i := mu_le_l_of_neZero h i
  have hμm_pos : 0 < muMin μ := muMin_pos h
  have hμm_le : muMin μ ≤ μ i := muMin_le μ i
  rcases hT with hg0 | hlog
  · have hx0_eq : x0 = xStar := by
      have hcoerc := convex_property hsc hsm.hasFDerivAt x0 xStar
      rw [hg0, innerSubGrad_primalBlockOpt h A lam_i i, sub_zero, norm_zero] at hcoerc
      have hnrm0 : ‖x0 - xStar‖ ≤ 0 := by nlinarith
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hnrm0 (norm_nonneg _)))
    have hiter : agdIter (μ i) (l i) gF_i x0 T = xStar := by
      rw [hx0_eq, agdIter_def, agdIter_fixed_point (μ i) (l i) hgStar T]
      rfl
    rw [hiter, sub_self, norm_zero]
    positivity
  · have hx0_ne_or_eq : gF_i x0 = 0 ∨ gF_i x0 ≠ 0 := eq_or_ne _ 0
    rcases hx0_ne_or_eq with hg0 | hg0_ne
    · have hx0_eq : x0 = xStar := by
        have hcoerc := convex_property hsc hsm.hasFDerivAt x0 xStar
        rw [show innerSubGrad g A lam_i i x0 = 0 from hg0,
          innerSubGrad_primalBlockOpt h A lam_i i, sub_zero, norm_zero] at hcoerc
        have hnrm0 : ‖x0 - xStar‖ ≤ 0 := by nlinarith
        exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hnrm0 (norm_nonneg _)))
      have hiter : agdIter (μ i) (l i) gF_i x0 T = xStar := by
        rw [hx0_eq, agdIter_def, agdIter_fixed_point (μ i) (l i) hgStar T]
        rfl
      rw [hiter, sub_self, norm_zero]
      positivity
    · have hnorm_g0 : 0 < ‖gF_i x0‖ := norm_pos_iff.mpr hg0_ne
      have hx0_grad_bd : ‖x0 - xStar‖ ≤ ‖gF_i x0‖ / μ i := by
        have hcoerc := convex_property hsc hsm.hasFDerivAt x0 xStar
        rw [innerSubGrad_primalBlockOpt h A lam_i i, sub_zero] at hcoerc
        exact (le_div_iff₀' hμ_pos).mpr hcoerc
      rcases hμl.eq_or_lt with hμ_eq_l | hμ_lt_l
      · by_cases hT0 : T = 0
        · subst hT0
          simp only [Nat.cast_zero] at hlog
          have hκ_pos : 0 < Real.sqrt (l i / μ i) := Real.sqrt_pos.mpr (div_pos hl_pos hμ_pos)
          have hlog_nonpos : Real.log ((n : ℝ) * (l i + μ i) * ‖gF_i x0‖ ^ 2 /
              (δ_next ^ 2 * muMin μ ^ 3)) ≤ 0 :=
            nonpos_of_mul_nonpos_right hlog hκ_pos
          have harg_pos : 0 < (n : ℝ) * (l i + μ i) * ‖gF_i x0‖ ^ 2 /
              (δ_next ^ 2 * muMin μ ^ 3) := by positivity
          have hratio_le : (n : ℝ) * (l i + μ i) * ‖gF_i x0‖ ^ 2 /
              (δ_next ^ 2 * muMin μ ^ 3) ≤ 1 := (Real.log_nonpos_iff harg_pos.le).mp hlog_nonpos
          have hsq_g0 : (n : ℝ) * (l i + μ i) * ‖gF_i x0‖ ^ 2 ≤ δ_next ^ 2 * muMin μ ^ 3 :=
            (div_le_one (by positivity)).mp hratio_le
          have hμ_inv : (l i + μ i) / μ i ^ 3 ≥ 1 / μ i ^ 2 := by
            have h2μ : 2 * μ i ≤ l i + μ i := by linarith
            rw [ge_iff_le, div_le_div_iff₀ (pow_pos hμ_pos 2) (pow_pos hμ_pos 3)]
            nlinarith [pow_pos hμ_pos 2]
          have hpow3 : muMin μ ^ 3 ≤ μ i ^ 3 := pow_le_pow_left₀ hμm_pos.le hμm_le 3
          have hsq0 : ‖x0 - xStar‖ ^ 2 ≤ (δ_next / Real.sqrt n) ^ 2 := by
            have hx0_sq : ‖x0 - xStar‖ ^ 2 ≤ ‖gF_i x0‖ ^ 2 / μ i ^ 2 := by
              have hp := pow_le_pow_left₀ (norm_nonneg _) hx0_grad_bd 2
              rwa [div_pow] at hp
            have h1 : (n : ℝ) * (1 / μ i ^ 2) * ‖gF_i x0‖ ^ 2 ≤
                (n : ℝ) * ((l i + μ i) / μ i ^ 3) * ‖gF_i x0‖ ^ 2 := by
              gcongr
            have h2 : (n : ℝ) * ((l i + μ i) / μ i ^ 3) * ‖gF_i x0‖ ^ 2 ≤
                (n : ℝ) * ((l i + μ i) / muMin μ ^ 3) * ‖gF_i x0‖ ^ 2 := by
              gcongr
            have h3 : (n : ℝ) * ((l i + μ i) / muMin μ ^ 3) * ‖gF_i x0‖ ^ 2 ≤ δ_next ^ 2 := by
              rw [show (n : ℝ) * ((l i + μ i) / muMin μ ^ 3) * ‖gF_i x0‖ ^ 2 =
                  ((n : ℝ) * (l i + μ i) * ‖gF_i x0‖ ^ 2) / muMin μ ^ 3 by ring]
              exact (div_le_iff₀ (pow_pos hμm_pos 3)).mpr hsq_g0
            have hmul_n : (n : ℝ) * ‖x0 - xStar‖ ^ 2 ≤ δ_next ^ 2 := by
              calc (n : ℝ) * ‖x0 - xStar‖ ^ 2
                  ≤ (n : ℝ) * (‖gF_i x0‖ ^ 2 / μ i ^ 2) :=
                    mul_le_mul_of_nonneg_left hx0_sq hn_pos.le
                _ = (n : ℝ) * (1 / μ i ^ 2) * ‖gF_i x0‖ ^ 2 := by ring
                _ ≤ δ_next ^ 2 := h1.trans (h2.trans h3)
            rw [div_pow, Real.sq_sqrt hn_pos.le, le_div_iff₀ hn_pos]
            linarith
          rw [agdIter_def, Optimization.dualFGMIter_zero, Optimization.dualFGMInit_cur]
          exact le_of_sq_le_sq hsq0 (by positivity)
        · have hT1 : 1 ≤ T := Nat.one_le_iff_ne_zero.mpr hT0
          have hiter := agdIter_eq_min_of_eq hμ_pos hsc (hμ_eq_l ▸ hsm) hgStar x0 T hT1
          have hiter' : agdIter (μ i) (l i) gF_i x0 T = xStar := by
            simpa [hμ_eq_l] using hiter
          rw [hiter', sub_self, norm_zero]
          positivity
      · let q := Real.sqrt (μ i / l i)
        have hq_mem := Optimization.sqrt_div_mem_Ioo hμ_pos hμ_lt_l
        have hq_pos : 0 < q := hq_mem.1
        have hq_lt : q < 1 := hq_mem.2
        have hS_univ : ∀ y ∈ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin (d i)))),
            gF_i y ∈ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin (d i)))) := fun _ _ ↦ trivial
        have hagd := Optimization.dualFGMIter_sub_le_norm_sq hμ_pos hμ_lt_l hsm
          (by simpa using hsc) hS_univ (yStar := xStar) trivial hgStar (y0 := x0) trivial T
        dsimp only at hagd
        rw [← agdBeta_eq_nesterov hμ_pos hμ_lt_l.le, ← agdIter_def] at hagd
        have hgrow := hsc.half_mul_norm_sub_sq_le_of_isMin hmin
          (agdIter (μ i) (l i) gF_i x0 T)
        have hqT_nonneg : 0 ≤ (1 - q) ^ T := pow_nonneg (sub_nonneg.mpr hq_lt.le) T
        have hnorm_sq_rate : ‖agdIter (μ i) (l i) gF_i x0 T - xStar‖ ^ 2 ≤
            (1 - q) ^ T * ((l i + μ i) / μ i ^ 3 * ‖gF_i x0‖ ^ 2) := by
          have h1 : (μ i / 2) * ‖agdIter (μ i) (l i) gF_i x0 T - xStar‖ ^ 2 ≤
              (1 - q) ^ T * ((l i + μ i) / 2 * ‖x0 - xStar‖ ^ 2) := hgrow.trans hagd
          have hx0_sq : ‖x0 - xStar‖ ^ 2 ≤ ‖gF_i x0‖ ^ 2 / μ i ^ 2 := by
            have hp := pow_le_pow_left₀ (norm_nonneg _) hx0_grad_bd 2
            rwa [div_pow] at hp
          have h2 : (1 - q) ^ T * ((l i + μ i) / 2 * ‖x0 - xStar‖ ^ 2) ≤
              (1 - q) ^ T * ((l i + μ i) / 2 * (‖gF_i x0‖ ^ 2 / μ i ^ 2)) := by
            gcongr
          have h3 : (μ i / 2) * ‖agdIter (μ i) (l i) gF_i x0 T - xStar‖ ^ 2 ≤
              (μ i / 2) * ((1 - q) ^ T * ((l i + μ i) / μ i ^ 3 * ‖gF_i x0‖ ^ 2)) := by
            calc (μ i / 2) * ‖agdIter (μ i) (l i) gF_i x0 T - xStar‖ ^ 2
                ≤ (1 - q) ^ T * ((l i + μ i) / 2 * (‖gF_i x0‖ ^ 2 / μ i ^ 2)) := h1.trans h2
              _ = (μ i / 2) * ((1 - q) ^ T * ((l i + μ i) / μ i ^ 3 * ‖gF_i x0‖ ^ 2)) := by
                  field_simp [hμ_pos.ne']
          exact le_of_mul_le_mul_left h3 (by positivity)
        have hpow_exp : (1 - q) ^ T ≤ Real.exp (-q * (T : ℝ)) := by
          have h1 : 1 - q ≤ Real.exp (-q) := by linarith [Real.add_one_le_exp (-q)]
          have h2 := pow_le_pow_left₀ (sub_nonneg.mpr hq_lt.le) h1 T
          calc (1 - q) ^ T
              ≤ Real.exp (-q) ^ T := h2
            _ = Real.exp ((T : ℝ) * -q) := (Real.exp_nat_mul (-q) T).symm
            _ = Real.exp (-q * (T : ℝ)) := by ring_nf
        let ratio := (n : ℝ) * (l i + μ i) * ‖gF_i x0‖ ^ 2 / (δ_next ^ 2 * muMin μ ^ 3)
        have hratio_pos : 0 < ratio := by positivity
        have hqκ_one : q * Real.sqrt (l i / μ i) = 1 := by
          change Real.sqrt (μ i / l i) * Real.sqrt (l i / μ i) = 1
          rw [← Real.sqrt_mul (div_pos hμ_pos hl_pos).le,
            show (μ i / l i) * (l i / μ i) = 1 by field_simp [hμ_pos.ne', hl_pos.ne'],
            Real.sqrt_one]
        have hlog_bd : Real.log ratio ≤ q * (T : ℝ) := by
          have hm := mul_le_mul_of_nonneg_left hlog hq_pos.le
          rw [← mul_assoc, hqκ_one, one_mul] at hm
          exact hm
        have hexp_bd : Real.exp (-q * (T : ℝ)) ≤ ratio⁻¹ := by
          have hneg : -q * (T : ℝ) ≤ -Real.log ratio := by linarith
          calc Real.exp (-q * (T : ℝ))
              ≤ Real.exp (-Real.log ratio) := Real.exp_le_exp.mpr hneg
            _ = (Real.exp (Real.log ratio))⁻¹ := Real.exp_neg _
            _ = ratio⁻¹ := by rw [Real.exp_log hratio_pos]
        have hpow_bd : (1 - q) ^ T ≤ ratio⁻¹ := hpow_exp.trans hexp_bd
        have hμ_pow3 : muMin μ ^ 3 ≤ μ i ^ 3 := pow_le_pow_left₀ hμm_pos.le hμm_le 3
        have hrate_mu : (l i + μ i) / μ i ^ 3 * ‖gF_i x0‖ ^ 2 ≤
            (l i + μ i) / muMin μ ^ 3 * ‖gF_i x0‖ ^ 2 := by
          gcongr
        have hsq_final : ‖agdIter (μ i) (l i) gF_i x0 T - xStar‖ ^ 2 ≤
            (δ_next / Real.sqrt n) ^ 2 := by
          have hmul_bd : (n : ℝ) * ‖agdIter (μ i) (l i) gF_i x0 T - xStar‖ ^ 2 ≤
              ratio⁻¹ * ((n : ℝ) * ((l i + μ i) / muMin μ ^ 3 * ‖gF_i x0‖ ^ 2)) := by
            have h1 := mul_le_mul_of_nonneg_left (hnorm_sq_rate.trans
              (mul_le_mul_of_nonneg_left hrate_mu hqT_nonneg)) hn_pos.le
            have h2 : (n : ℝ) * ((1 - q) ^ T * ((l i + μ i) / muMin μ ^ 3 * ‖gF_i x0‖ ^ 2)) ≤
                (n : ℝ) * (ratio⁻¹ * ((l i + μ i) / muMin μ ^ 3 * ‖gF_i x0‖ ^ 2)) := by
              gcongr
            linarith [h1, h2]
          have hprod_eq :
              ratio⁻¹ * ((n : ℝ) * ((l i + μ i) / muMin μ ^ 3 * ‖gF_i x0‖ ^ 2)) =
                δ_next ^ 2 := by
            dsimp only [ratio]
            field_simp [hn_pos.ne', (show l i + μ i ≠ 0 by positivity),
              hg0_ne, hδ.ne', hμm_pos.ne', norm_ne_zero_iff.mpr hg0_ne]
          rw [div_pow, Real.sq_sqrt hn_pos.le, le_div_iff₀ hn_pos]
          linarith
        exact le_of_sq_le_sq hsq_final (by positivity)

theorem inner_iteration_stacked {n p : ℕ} [NeZero n] {d : Fin n → ℕ} [∀ i, NeZero (d i)]
    {f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {g : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin (d i))}
    {μ l : Fin n → ℝ} (h : AgentSmoothStrongConvex (n := n) (d := d) f g μ l)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) (lam_k : StackedZ n p)
    (x0 : StackedX d) {δ_next : ℝ} (hδ : 0 < δ_next) (T : Fin n → ℕ)
    (hT : ∀ i : Fin n, innerSubGrad g A (lam_k i) i (x0 i) = 0 ∨
      Real.sqrt (l i / μ i) * Real.log
        ((n : ℝ) * (l i + μ i) * ‖innerSubGrad g A (lam_k i) i (x0 i)‖ ^ 2 /
          (δ_next ^ 2 * muMin μ ^ 3)) ≤ (T i : ℝ)) :
    ‖WithLp.toLp 2 (fun i : Fin n ↦
        agdIter (μ i) (l i) (innerSubGrad g A (lam_k i) i) (x0 i) (T i)) -
      primalFullOpt f A lam_k‖ ≤ δ_next :=
  inner_error_i_implies_inner_error f A lam_k _ hδ.le fun i ↦
    inner_iteration h A b (lam_k i) i (x0 i) hδ (hT i)

end AGDAndInnerIteration

/-! ### 3. Case-1 Counterexamples for `Lemma inner_iteration` -/

section InnerIterationCounterexamples

/-- **Case-1 counterexample (`inner_iteration` missing `+ A_i^⊤ λ_i^k`)**:
with `n = 1, p = 1, d_0 = 1, f_0(x) = x^2 / 2` (`μ_0 = 1, l_0 = 2`), `A_0 = I_1, b = 0,
λ_0^k = [100], x_0^{k+1,0} = [1], δ^{k+1} = 1`, we have `∇f_0(x_0) = [1] ≠ 0`, the logarithm
argument in the literal formula equals `3 > 1`, and `T = 2 > 0` satisfies
`√(l_0/μ_0) ln(n(l_0+μ_0) ‖∇f_0(x_0)‖^2 / ((δ^{k+1})^2 μ^3)) = √2 ln 3 < 2 = T`, yet
`‖x_0^2 - x_0^*(λ_0^k)‖ > 20 > 1`. -/
theorem inner_iteration_missing_dual_term_counterexample :
    let d : Fin 1 → ℕ := fun _ ↦ 1
    let f : ∀ i : Fin 1, EuclideanSpace ℝ (Fin (d i)) → ℝ := fun _ x ↦ ‖x‖ ^ 2 / 2
    let g : ∀ i : Fin 1, EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin (d i)) :=
      fun _ x ↦ x
    let μ : Fin 1 → ℝ := fun _ ↦ 1
    let l : Fin 1 → ℝ := fun _ ↦ 2
    let A : ∀ i : Fin 1, Matrix (Fin 1) (Fin (d i)) ℝ := fun _ ↦ 1
    let lam_i : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![100]
    let x0 : EuclideanSpace ℝ (Fin (d 0)) := WithLp.toLp 2 ![1]
    let δ_next : ℝ := 1
    let T : ℕ := 2
    AgentSmoothStrongConvex f g μ l ∧ 0 < δ_next ∧ 0 < T ∧ g 0 x0 ≠ 0 ∧
      0 < (1 : ℝ) * (l 0 + μ 0) * ‖g 0 x0‖ ^ 2 / (δ_next ^ 2 * muMin μ ^ 3) ∧
      Real.sqrt (l 0 / μ 0) * Real.log
        ((1 : ℝ) * (l 0 + μ 0) * ‖g 0 x0‖ ^ 2 / (δ_next ^ 2 * muMin μ ^ 3)) ≤ (T : ℝ) ∧
      δ_next / Real.sqrt (1 : ℕ) <
        ‖agdIter (μ 0) (l 0) (innerSubGrad g A lam_i 0) x0 T -
          primalBlockOpt f A lam_i 0‖ := by
  intro d f g μ l A lam_i x0 δ_next T
  have hsc : ∀ i : Fin 1, StrongConvexOn Set.univ (1 : ℝ) (f i) := fun _ ↦ by
    rw [strongConvexOn_iff_convex, show (fun u : EuclideanSpace ℝ (Fin 1) ↦
      f 0 u - 1 / 2 * ‖u‖ ^ 2) = fun _ ↦ (0 : ℝ) from funext fun u ↦ by dsimp [f]; ring]
    exact convexOn_const (0 : ℝ) convex_univ
  have hsm : ∀ i : Fin 1, TauCeti.HasLipschitzGrad (2 : ℝ) (f i) (g i) :=
    fun _ ↦ TauCeti.hasLipschitzGrad_half_norm_sq.mono (by norm_num)
  have hAssump : AgentSmoothStrongConvex f g μ l :=
    ⟨fun _ ↦ zero_lt_one, fun _ ↦ by norm_num [l], hsc, hsm⟩
  have hadj : (localCLM A 0).adjoint lam_i = lam_i := by
    refine ext_inner_right ℝ fun u ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    have hAe : localCLM A 0 u = u := by
      ext k; simp [localCLM_apply, A, Matrix.toEuclideanLin]
    rw [hAe, real_inner_comm]
  have hopt : primalBlockOpt f A lam_i 0 = WithLp.toLp 2 ![-100] := by
    have hg := grad_primalBlockOpt hAssump A lam_i 0
    rw [hadj] at hg
    ext j
    have hv := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v j) hg
    simp only [g, lam_i, PiLp.neg_apply] at hv
    rw [hv]
    simp [Fin.eq_zero j]
  have hgrad_eval : ∀ u : EuclideanSpace ℝ (Fin 1),
      (innerSubGrad g A lam_i 0 u) 0 = u 0 + 100 := fun u ↦ by
    rw [innerSubGrad_def, PiLp.add_apply, hadj]
    simp [g, lam_i]
  have hg0_sq : ‖g 0 x0‖ ^ 2 = 1 := by
    simp [g, x0, EuclideanSpace.norm_sq_eq]
  have hg0_ne : g 0 x0 ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
    simp [g, x0] at h1
  have hμm : muMin μ = 1 := by rw [muMin_def]; simp [μ]
  have harg_eq :
      (1 : ℝ) * (l 0 + μ 0) * ‖g 0 x0‖ ^ 2 / (δ_next ^ 2 * muMin μ ^ 3) = 3 := by
    rw [hg0_sq, hμm]
    norm_num [l, μ, δ_next]
  have hlog_bd : Real.sqrt (l 0 / μ 0) * Real.log
      ((1 : ℝ) * (l 0 + μ 0) * ‖g 0 x0‖ ^ 2 / (δ_next ^ 2 * muMin μ ^ 3)) ≤ (T : ℝ) := by
    rw [harg_eq]
    norm_num [l, μ, T]
    have h14 : (14 / 10 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hsum := Real.sum_le_exp_of_nonneg (Real.sqrt_nonneg 2) 3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum
    simp only [Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one,
      Nat.cast_ofNat, pow_zero, pow_one, div_one] at hsum
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hexp3 : (3 : ℝ) < Real.exp (Real.sqrt 2) := by linarith
    have hlog_lt : Real.log 3 < Real.sqrt 2 :=
      (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp3
    have hmul : Real.sqrt 2 * Real.log 3 ≤ Real.sqrt 2 * Real.sqrt 2 :=
      mul_le_mul_of_nonneg_left hlog_lt.le (Real.sqrt_nonneg 2)
    rwa [Real.mul_self_sqrt (by norm_num)] at hmul
  obtain ⟨hx0_eq, hy0_eq, hx_step, hy_step⟩ :=
    agdIter_recurrence (μ 0) (l 0) (innerSubGrad g A lam_i 0) x0
  have hx0_val : agdIter (μ 0) (l 0) (innerSubGrad g A lam_i 0) x0 0 0 = 1 := by
    rw [hx0_eq]; simp [x0]
  have hy0_val : agdExtrap (μ 0) (l 0) (innerSubGrad g A lam_i 0) x0 0 0 = 1 := by
    rw [hy0_eq]; simp [x0]
  have hx1_val : agdIter (μ 0) (l 0) (innerSubGrad g A lam_i 0) x0 1 0 = -99 / 2 := by
    rw [hx_step 0, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hgrad_eval, hy0_val]
    norm_num [l]
  have hβ_le : agdBeta (μ 0) (l 0) ≤ 1 / 5 := by
    rw [agdBeta_def]
    norm_num [μ, l]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hsqrt_le : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  have hy1_ge : (-596 / 10 : ℝ) ≤ agdExtrap (μ 0) (l 0) (innerSubGrad g A lam_i 0) x0 1 0 := by
    rw [hy_step 0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, hx1_val, hx0_val]
    have hmul := mul_le_mul_of_nonpos_right hβ_le (by norm_num : (-99 / 2 - 1 : ℝ) ≤ 0)
    linarith
  have hx2_ge : (-798 / 10 : ℝ) ≤ agdIter (μ 0) (l 0) (innerSubGrad g A lam_i 0) x0 2 0 := by
    rw [hx_step 1, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hgrad_eval]
    norm_num [l]
    linarith
  have hdiff_gt : (1 : ℝ) <
      ‖agdIter (μ 0) (l 0) (innerSubGrad g A lam_i 0) x0 T - primalBlockOpt f A lam_i 0‖ := by
    have hcoord : (20 : ℝ) <
        (agdIter (μ 0) (l 0) (innerSubGrad g A lam_i 0) x0 T - primalBlockOpt f A lam_i 0) 0 := by
      rw [PiLp.sub_apply, hopt]
      change (20 : ℝ) < agdIter (μ 0) (l 0) (innerSubGrad g A lam_i 0) x0 2 0 - (-100)
      linarith
    have hle_norm :
        ‖(agdIter (μ 0) (l 0) (innerSubGrad g A lam_i 0) x0 T - primalBlockOpt f A lam_i 0) 0‖ ≤
          ‖agdIter (μ 0) (l 0) (innerSubGrad g A lam_i 0) x0 T - primalBlockOpt f A lam_i 0‖ :=
      PiLp.norm_apply_le _ 0
    rw [Real.norm_of_nonneg (by linarith)] at hle_norm
    linarith
  refine ⟨hAssump, zero_lt_one, by norm_num [T], hg0_ne, ?_, hlog_bd, ?_⟩
  · rw [harg_eq]; norm_num
  · simpa [δ_next] using hdiff_gt

/-- **Case-1 counterexample (`inner_iteration` false necessity at `μ_i = l_i`)**:
with `n = 1, p = 1, d_0 = 1, f_0(x) = x^2 / 2` (`μ_0 = l_0 = 1`), `A_0 = I_1, b = 0, λ_0^k = 0,
x_0^{k+1,0} = [10], δ^{k+1} = 1`, the literal lower bound
`√(l_0/μ_0) ln(n(l_0+μ_0) ‖∇f_0(x0)‖^2 / ((δ^{k+1})^2 μ^3)) = ln 200 > 1`, yet `T = 1`
already satisfies `‖x_0^1 - x_0^*(λ_0^k)‖ = 0 ≤ δ^{k+1} / √1`. -/
theorem inner_iteration_false_necessity_counterexample :
    let d : Fin 1 → ℕ := fun _ ↦ 1
    let f : ∀ i : Fin 1, EuclideanSpace ℝ (Fin (d i)) → ℝ := fun _ x ↦ ‖x‖ ^ 2 / 2
    let g : ∀ i : Fin 1, EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin (d i)) :=
      fun _ x ↦ x
    let μ : Fin 1 → ℝ := fun _ ↦ 1
    let l : Fin 1 → ℝ := fun _ ↦ 1
    let A : ∀ i : Fin 1, Matrix (Fin 1) (Fin (d i)) ℝ := fun _ ↦ 1
    let lam_i : EuclideanSpace ℝ (Fin 1) := 0
    let x0 : EuclideanSpace ℝ (Fin (d 0)) := WithLp.toLp 2 ![10]
    let δ_next : ℝ := 1
    let T : ℕ := 1
    AgentSmoothStrongConvex f g μ l ∧ 0 < δ_next ∧
      (T : ℝ) < Real.sqrt (l 0 / μ 0) * Real.log
        ((1 : ℝ) * (l 0 + μ 0) * ‖innerSubGrad g A lam_i 0 x0‖ ^ 2 /
          (δ_next ^ 2 * muMin μ ^ 3)) ∧
      ‖agdIter (μ 0) (l 0) (innerSubGrad g A lam_i 0) x0 T -
          primalBlockOpt f A lam_i 0‖ ≤ δ_next / Real.sqrt (1 : ℕ) := by
  intro d f g μ l A lam_i x0 δ_next T
  have hsc : ∀ i : Fin 1, StrongConvexOn Set.univ (1 : ℝ) (f i) := fun _ ↦ by
    rw [strongConvexOn_iff_convex, show (fun u : EuclideanSpace ℝ (Fin 1) ↦
      f 0 u - 1 / 2 * ‖u‖ ^ 2) = fun _ ↦ (0 : ℝ) from funext fun u ↦ by dsimp [f]; ring]
    exact convexOn_const (0 : ℝ) convex_univ
  have hsm : ∀ i : Fin 1, TauCeti.HasLipschitzGrad (1 : ℝ) (f i) (g i) :=
    fun _ ↦ TauCeti.hasLipschitzGrad_half_norm_sq
  have hAssump : AgentSmoothStrongConvex f g μ l :=
    ⟨fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, hsc, hsm⟩
  have hopt : primalBlockOpt f A lam_i 0 = 0 := by
    have hg := grad_primalBlockOpt hAssump A lam_i 0
    simpa [g, lam_i] using hg
  have hgrad0 : ‖innerSubGrad g A lam_i 0 x0‖ ^ 2 = 100 := by
    rw [innerSubGrad_def]
    simp only [lam_i, map_zero, add_zero, g, EuclideanSpace.norm_sq_eq, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs, sq_abs]
    norm_num [x0]
  have hμm : muMin μ = 1 := by rw [muMin_def]; simp [μ]
  have hlt : (T : ℝ) < Real.sqrt (l 0 / μ 0) * Real.log
      ((1 : ℝ) * (l 0 + μ 0) * ‖innerSubGrad g A lam_i 0 x0‖ ^ 2 /
        (δ_next ^ 2 * muMin μ ^ 3)) := by
    rw [hgrad0, hμm]
    simp only [l, μ, div_self (one_ne_zero), Real.sqrt_one, one_mul, δ_next, T]
    norm_num
    have hexp : Real.exp 1 < 200 := by
      have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      linarith
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp
  have hiter0 : agdIter (μ 0) (l 0) (innerSubGrad g A lam_i 0) x0 T = 0 := by
    have h1 := agdIter_eq_min_of_eq (μ' := 1) zero_lt_one
      (strongConvexOn_innerSubObj hAssump A 0 lam_i 0)
      (hasLipschitzGrad_innerSubObj hAssump A 0 lam_i 0)
      (innerSubGrad_primalBlockOpt hAssump A lam_i 0) x0 T le_rfl
    simpa [μ, l, hopt] using h1
  refine ⟨hAssump, zero_lt_one, hlt, ?_⟩
  rw [hiter0, hopt, sub_self, norm_zero]
  positivity

end InnerIterationCounterexamples

end Papers.arxiv_2309_06330

end
