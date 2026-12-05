module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianzhou Luo, Dingchuan Yang, Ke Wei,
   "Improved Complexity Analysis of the Sinkhorn and Greenkhorn Algorithms for Optimal
   Transport", arXiv:2305.14939, https://arxiv.org/abs/2305.14939. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_14939.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Kantorovich Optimality, Entropic Primal-Dual Characterization, and Discrete Pinsker

This module proves existence of an optimal Kantorovich transport plan, exact scaling identities
between the entropic primal and dual objectives and `Matrix.relEntropy` / `Matrix.relEntropyDual`,
existence and uniqueness of the diagonal-scaling primal optimum (`\eqref{solution:uvform}`,
`\eqref{uvconstraints}`), dual attainment, and the discrete Pinsker inequality under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2305_14939.exists_kantorovichOptimal` (Section 1, `\eqref{Kan}`): existence of an
  optimal Kantorovich transport plan.
* `Papers.arxiv_2305_14939.entropicDualObj_eq_relEntropyDual`,
  `Papers.arxiv_2305_14939.entropicPrimalObj_eq_relEntropy`: exact scaling identities to
  `TauCeti`'s relative entropy and dual functional.
* `Papers.arxiv_2305_14939.entropicPrimalOptimal_iff_isDiagonalScaling`,
  `Papers.arxiv_2305_14939.exists_unique_entropicPrimalOptimal`: uniqueness and diagonal-scaling
  characterization of the entropic regularized Kantorovich optimum (`\eqref{entroKan}`,
  `\eqref{solution:uvform}`, `\eqref{uvconstraints}`).
* `Papers.arxiv_2305_14939.exists_entropicDualOptimal`: attainment of the entropic dual maximum
  (`\eqref{dualentro}`).
* `Papers.arxiv_2305_14939.two_mul_klDivVec_ge_sq_l1NormVec`: discrete Pinsker inequality
  `‖a - b‖₁ ^ 2 ≤ 2 * KL(a ‖ b)` for probability vectors.

## Source correspondence

* Section 1 (`\eqref{Kan}`, `\eqref{entroKan}`, Pinsker's inequality) and Section 2
  (`\eqref{solution:uvform}`, `\eqref{uvconstraints}`, `\eqref{dualentro}`): all results in this
  module.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2305_14939

section KantorovichAndDuality

variable {ι κ : Type*}

/-- For any probability vectors `a` and `b` and any real cost matrix `C`, there exists a
transport plan `Pstar` attaining the minimum Kantorovich transport cost `⟨C, Pstar⟩` over the
transportation polytope. -/
theorem exists_kantorovichOptimal [Fintype ι] [Fintype κ] {a : ι → ℝ} {b : κ → ℝ}
    (ha : IsProbVec a) (hb : IsProbVec b) (C : Matrix ι κ ℝ) :
    ∃ Pstar : Matrix ι κ ℝ, IsKantorovichOptimal C a b Pstar := by
  obtain ⟨ha0, hasum⟩ := (isProbVec_iff a).1 ha
  obtain ⟨hb0, hbsum⟩ := (isProbVec_iff b).1 hb
  have hmass : ∑ i, a i = ∑ j, b j := hasum.trans hbsum.symm
  have hA : ∑ i, a i ≠ 0 := hasum ▸ one_ne_zero
  let P₀ : Matrix ι κ ℝ := Matrix.of fun i j ↦ a i * (b j * (∑ k, a k)⁻¹)
  have hne : {P : Matrix ι κ ℝ | (∀ i j, 0 ≤ P i j) ∧ Matrix.HasMarginals P a b}.Nonempty :=
    ⟨P₀, ⟨fun i j ↦ mul_nonneg (ha0 i)
      (mul_nonneg (hb0 j) (inv_nonneg.mpr (hasum ▸ zero_le_one))),
      Matrix.hasMarginals_mul_mul_inv hmass hA⟩⟩
  have hcont : Continuous (fun P : Matrix ι κ ℝ ↦ matInner C P) := by
    simp only [matInner_def]; fun_prop
  obtain ⟨Pstar, hPstar, hmin⟩ :=
    (Matrix.isCompact_setOf_nonneg_hasMarginals a b).exists_isMinOn
      (f := fun P ↦ matInner C P) hne hcont.continuousOn
  exact ⟨Pstar, (isKantorovichOptimal_iff C a b Pstar).2 ⟨(isTransportPlan_iff a b Pstar).2 hPstar,
    fun P hP ↦ isMinOn_iff.mp hmin P ((isTransportPlan_iff a b P).1 hP)⟩⟩

/-- For positive regularization `γ`, the entropic dual objective `entropicDualObj C a b γ f g`
equals `γ * (gibbsKernel C γ).relEntropyDual a b (f / γ) (g / γ) - γ * ∑ i, a i`. -/
theorem entropicDualObj_eq_relEntropyDual [Fintype ι] [Fintype κ] (C : Matrix ι κ ℝ)
    (a : ι → ℝ) (b : κ → ℝ) {γ : ℝ} (hγ : 0 < γ) (f : ι → ℝ) (g : κ → ℝ) :
    entropicDualObj C a b γ f g =
      γ * (gibbsKernel C γ).relEntropyDual a b (fun i ↦ f i / γ) (fun j ↦ g j / γ) -
        γ * ∑ i, a i := by
  have hγ0 : γ ≠ 0 := hγ.ne'
  rw [entropicDualObj_def, Matrix.relEntropyDual_def]
  have h1 : γ * ∑ i, a i * (f i / γ) = ∑ i, f i * a i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by field_simp
  have h2 : γ * ∑ j, b j * (g j / γ) = ∑ j, g j * b j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by field_simp
  have h3 : ∑ i, ∑ j, Real.exp (f i / γ) * gibbsKernel C γ i j * Real.exp (g j / γ) =
      ∑ i, ∑ j, Real.exp ((f i + g j - C i j) / γ) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [gibbsKernel_apply, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [h3]; linarith [h1, h2]

/-- For positive regularization `γ`, the entropic regularized primal objective
`entropicPrimalObj C γ P` equals `γ * P.relEntropy (gibbsKernel C γ) - γ * ∑ i, ∑ j, P i j`. -/
theorem entropicPrimalObj_eq_relEntropy [Fintype ι] [Fintype κ] (C : Matrix ι κ ℝ)
    {γ : ℝ} (hγ : 0 < γ) (P : Matrix ι κ ℝ) :
    entropicPrimalObj C γ P =
      γ * P.relEntropy (gibbsKernel C γ) - γ * ∑ i, ∑ j, P i j := by
  have hγ0 : γ ≠ 0 := hγ.ne'
  rw [entropicPrimalObj_def, matInner_def, discreteEntropy_def, Matrix.relEntropy_def, mul_neg,
    sub_neg_eq_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [gibbsKernel_apply, Real.log_exp]
  have hterm : γ * (P i j * (-C i j / γ)) = -(C i j * P i j) := by field_simp
  linarith [hterm]

/-- Characterization of the entropic regularized Kantorovich primal optimizer
(`\eqref{solution:uvform}`, `\eqref{uvconstraints}`): a transport plan `P ∈ Π(a, b)` minimizes
`entropicPrimalObj C γ` iff `P = diag(u) K diag(v)` for positive vectors `u, v` satisfying
`u ⊙ (K v) = a` and `v ⊙ (Kᵀ u) = b`. -/
theorem entropicPrimalOptimal_iff_isDiagonalScaling [Fintype ι] [Fintype κ]
    {a : ι → ℝ} {b : κ → ℝ} (ha : IsPosProbVec a) (hb : IsPosProbVec b)
    (C : Matrix ι κ ℝ) {γ : ℝ} (hγ : 0 < γ) {P : Matrix ι κ ℝ}
    (hP : IsTransportPlan a b P) :
    (∀ Q : Matrix ι κ ℝ, IsTransportPlan a b Q →
        entropicPrimalObj C γ P ≤ entropicPrimalObj C γ Q) ↔
      ∃ (u : ι → ℝ) (v : κ → ℝ), (∀ i, 0 < u i) ∧ (∀ j, 0 < v j) ∧
        Matrix.IsDiagonalScaling P (gibbsKernel C γ) u v ∧
        (∀ i, u i * Matrix.mulVec (gibbsKernel C γ) v i = a i) ∧
        (∀ j, v j * Matrix.mulVec (gibbsKernel C γ).transpose u j = b j) := by
  obtain ⟨ha_pos, _⟩ := (isPosProbVec_iff a).1 ha
  obtain ⟨hb_pos, _⟩ := (isPosProbVec_iff b).1 hb
  obtain ⟨hP_nonneg, hP_marg⟩ := (isTransportPlan_iff a b P).1 hP
  let K := gibbsKernel C γ
  have hK : ∀ i j, 0 < K i j := gibbsKernel_pos C γ
  have hmin_iff : (∀ Q : Matrix ι κ ℝ, IsTransportPlan a b Q →
      entropicPrimalObj C γ P ≤ entropicPrimalObj C γ Q) ↔
      (∀ Q : Matrix ι κ ℝ, (∀ i j, 0 ≤ Q i j) → Matrix.HasMarginals Q a b →
        P.relEntropy K ≤ Q.relEntropy K) := by
    constructor
    · intro h Q hQ0 hQ_marg
      have hPQ := h Q ((isTransportPlan_iff a b Q).2 ⟨hQ0, hQ_marg⟩)
      rw [entropicPrimalObj_eq_relEntropy C hγ P, entropicPrimalObj_eq_relEntropy C hγ Q,
        hP_marg.sum_sum_eq, hQ_marg.sum_sum_eq, sub_le_sub_iff_right] at hPQ
      exact (mul_le_mul_iff_of_pos_left hγ).mp hPQ
    · intro h Q hQ
      obtain ⟨hQ0, hQ_marg⟩ := (isTransportPlan_iff a b Q).1 hQ
      rw [entropicPrimalObj_eq_relEntropy C hγ P, entropicPrimalObj_eq_relEntropy C hγ Q,
        hP_marg.sum_sum_eq, hQ_marg.sum_sum_eq, sub_le_sub_iff_right]
      exact mul_le_mul_of_nonneg_left (h Q hQ0 hQ_marg) hγ.le
  rw [hmin_iff, Matrix.relEntropy_minOn_iff_exists_isDiagonalScaling hK ha_pos hb_pos hP_nonneg
    hP_marg]
  constructor
  · rintro ⟨u, v, hu, hv, hscal⟩
    refine ⟨u, v, hu, hv, hscal, fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [Matrix.mulVec_apply_eq_sum, Finset.mul_sum,
        ← ((Matrix.hasMarginals_def _ _ _).1 hP_marg).1 i]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [(Matrix.isDiagonalScaling_def _ _ _ _).1 hscal i j]; ring
    · rw [Matrix.mulVec_apply_eq_sum, Finset.mul_sum,
        ← ((Matrix.hasMarginals_def _ _ _).1 hP_marg).2 j]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [Matrix.transpose_apply]
        rw [(Matrix.isDiagonalScaling_def _ _ _ _).1 hscal i j]; ring
  · rintro ⟨u, v, hu, hv, hscal, _, _⟩
    exact ⟨u, v, hu, hv, hscal⟩

/-- Existence and uniqueness of the solution to the entropic regularized Kantorovich problem
(`\eqref{entroKan}`, `\eqref{solution:uvform}`, `\eqref{uvconstraints}`). -/
theorem exists_unique_entropicPrimalOptimal [Fintype ι] [Fintype κ]
    {a : ι → ℝ} {b : κ → ℝ} (ha : IsPosProbVec a) (hb : IsPosProbVec b)
    (C : Matrix ι κ ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ∃! P : Matrix ι κ ℝ,
      IsTransportPlan a b P ∧
        ∀ Q : Matrix ι κ ℝ, IsTransportPlan a b Q →
          entropicPrimalObj C γ P ≤ entropicPrimalObj C γ Q := by
  obtain ⟨ha_pos, ha_sum⟩ := (isPosProbVec_iff a).1 ha
  obtain ⟨hb_pos, hb_sum⟩ := (isPosProbVec_iff b).1 hb
  let K := gibbsKernel C γ
  have hK : ∀ i j, 0 < K i j := gibbsKernel_pos C γ
  obtain ⟨u, v, hu, hv, hrow, hcol⟩ :=
    Matrix.exists_sinkhorn_scaling hK ha_pos hb_pos (ha_sum.trans hb_sum.symm)
  let P : Matrix ι κ ℝ := diagScalingMat K u v
  have hP_scal : Matrix.IsDiagonalScaling P K u v :=
    (Matrix.isDiagonalScaling_def _ _ _ _).2 fun i j ↦ diagScalingMat_apply K u v i j
  have hP_nonneg : ∀ i j, 0 ≤ P i j := fun i j ↦ (hP_scal.pos hK hu hv i j).le
  have hP_marg : Matrix.HasMarginals P a b := hP_scal.hasMarginals a b hrow hcol
  have hP_plan : IsTransportPlan a b P := (isTransportPlan_iff a b P).2 ⟨hP_nonneg, hP_marg⟩
  have hP_opt : ∀ Q, IsTransportPlan a b Q → entropicPrimalObj C γ P ≤ entropicPrimalObj C γ Q :=
    (entropicPrimalOptimal_iff_isDiagonalScaling ha hb C hγ hP_plan).2
      ⟨u, v, hu, hv, hP_scal, fun i ↦ by
          rw [Matrix.mulVec_apply_eq_sum, Finset.mul_sum, ← hrow i]
          exact Finset.sum_congr rfl fun j _ ↦ by ring,
        fun j ↦ by
          rw [Matrix.mulVec_apply_eq_sum, Finset.mul_sum, ← hcol j]
          exact Finset.sum_congr rfl fun i _ ↦ by
            simp only [Matrix.transpose_apply]; ring⟩
  refine ⟨P, ⟨hP_plan, hP_opt⟩, fun Q ⟨hQ_plan, hQ_opt⟩ ↦ ?_⟩
  obtain ⟨u', v', hu', hv', hQ_scal, _, _⟩ :=
    (entropicPrimalOptimal_iff_isDiagonalScaling ha hb C hγ hQ_plan).1 hQ_opt
  exact hQ_scal.eq_of_hasMarginals hP_scal hK hu' hv' hu hv
    ((isTransportPlan_iff a b Q).1 hQ_plan).2 hP_marg

/-- For strictly positive probability marginals `a` and `b`, any real cost matrix `C`, and
positive regularization `γ`, there exist dual potentials `(fstar, gstar)` maximizing
`entropicDualObj C a b γ` over all `(f, g)` such that the induced Gibbs scaling matrix
`P_opt i j = exp ((fstar i + gstar j - C i j) / γ)` is a transport plan with marginals `a` and
`b`. -/
theorem exists_entropicDualOptimal [Fintype ι] [Fintype κ] {a : ι → ℝ} {b : κ → ℝ}
    (ha : IsPosProbVec a) (hb : IsPosProbVec b) (C : Matrix ι κ ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ (fstar : ι → ℝ) (gstar : κ → ℝ),
      (∀ (f : ι → ℝ) (g : κ → ℝ),
        entropicDualObj C a b γ f g ≤ entropicDualObj C a b γ fstar gstar) ∧
      IsTransportPlan a b
        (Matrix.of fun i j ↦ Real.exp ((fstar i + gstar j - C i j) / γ)) := by
  have hγ0 : γ ≠ 0 := hγ.ne'
  obtain ⟨ha_pos, ha_sum⟩ := (isPosProbVec_iff a).1 ha
  obtain ⟨hb_pos, hb_sum⟩ := (isPosProbVec_iff b).1 hb
  let K : Matrix ι κ ℝ := gibbsKernel C γ
  have hK : ∀ i j, 0 < K i j := gibbsKernel_pos C γ
  obtain ⟨u, v, hu, hv, hrow, hcol⟩ :=
    Matrix.exists_sinkhorn_scaling hK ha_pos hb_pos (ha_sum.trans hb_sum.symm)
  let fstar : ι → ℝ := fun i ↦ γ * Real.log (u i)
  let gstar : κ → ℝ := fun j ↦ γ * Real.log (v j)
  let P_opt : Matrix ι κ ℝ := Matrix.of fun i j ↦ Real.exp ((fstar i + gstar j - C i j) / γ)
  have hP_scal : Matrix.IsDiagonalScaling P_opt K u v :=
    (Matrix.isDiagonalScaling_def _ _ _ _).2 fun i j ↦ by
      simp only [P_opt, fstar, gstar, K, Matrix.of_apply, gibbsKernel_apply]
      have hexp : (γ * Real.log (u i) + γ * Real.log (v j) - C i j) / γ =
          Real.log (u i) + (-C i j / γ) + Real.log (v j) := by field_simp; ring
      rw [hexp, Real.exp_add, Real.exp_add, Real.exp_log (hu i), Real.exp_log (hv j)]
  have hP_nonneg : ∀ i j, 0 ≤ P_opt i j := fun i j ↦ (Real.exp_pos _).le
  have hP_marg : Matrix.HasMarginals P_opt a b := hP_scal.hasMarginals a b hrow hcol
  refine ⟨fstar, gstar, fun f g ↦ ?_, (isTransportPlan_iff _ _ _).2 ⟨hP_nonneg, hP_marg⟩⟩
  rw [entropicDualObj_eq_relEntropyDual C a b hγ f g,
    entropicDualObj_eq_relEntropyDual C a b hγ fstar gstar]
  have hfstar : (fun i ↦ fstar i / γ) = fun i ↦ Real.log (u i) :=
    funext fun i ↦ mul_div_cancel_left₀ _ hγ0
  have hgstar : (fun j ↦ gstar j / γ) = fun j ↦ Real.log (v j) :=
    funext fun j ↦ mul_div_cancel_left₀ _ hγ0
  rw [hfstar, hgstar, hP_scal.relEntropyDual_eq_relEntropy hu hv hP_marg]
  have hweak :=
    Matrix.relEntropyDual_le_relEntropy hK hP_nonneg hP_marg (fun i ↦ f i / γ) (fun j ↦ g j / γ)
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left hweak hγ.le) _

end KantorovichAndDuality

section DiscretePinsker

variable {ι : Type*}

private theorem three_mul_sub_one_sq_le_mul_log {t : ℝ} (ht : 0 ≤ t) :
    3 * (t - 1) ^ 2 ≤ (4 + 2 * t) * (t * Real.log t - t + 1) := by
  rcases eq_or_lt_of_le ht with rfl | ht0
  · simp; norm_num
  · let g : ℝ → ℝ := fun x ↦ (x + 1) * Real.log x - 2 * (x - 1)
    let f : ℝ → ℝ := fun x ↦ (4 + 2 * x) * (x * Real.log x - x + 1) - 3 * (x - 1) ^ 2
    have hg_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt g (Real.log x + 1 / x - 1) x := by
      intro x hx; have hx0 : x ≠ 0 := hx.ne'
      have h1 : HasDerivAt (fun x ↦ x + 1) 1 x := (hasDerivAt_id x).add_const 1
      have h2 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0
      have h3 : HasDerivAt (fun x ↦ 2 * (x - 1)) 2 x := by
        simpa using ((hasDerivAt_id x).sub_const 1).const_mul 2
      convert (h1.mul h2).sub h3 using 1; field_simp; ring
    have hg_mono : MonotoneOn g (Set.Ioi (0 : ℝ)) :=
      monotoneOn_of_deriv_nonneg (convex_Ioi 0)
        (fun x hx ↦ (hg_deriv x hx).continuousAt.continuousWithinAt)
        (fun x hx ↦ by
          rw [interior_Ioi] at hx; exact (hg_deriv x hx).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ by
          rw [interior_Ioi] at hx; rw [(hg_deriv x hx).deriv]
          have hlog := Real.log_le_sub_one_of_pos (one_div_pos.mpr hx)
          rw [Real.log_div one_ne_zero hx.ne', Real.log_one, zero_sub] at hlog; linarith)
    have hf_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt f (4 * g x) x := by
      intro x hx; have hx0 : x ≠ 0 := hx.ne'
      have h1 : HasDerivAt (fun x ↦ 4 + 2 * x) 2 x := by
        simpa using ((hasDerivAt_id x).const_mul 2).const_add 4
      have hmul : HasDerivAt (fun x ↦ x * Real.log x) (1 * Real.log x + x * x⁻¹) x :=
        (hasDerivAt_id x).mul (Real.hasDerivAt_log hx0)
      have hsub : HasDerivAt (fun x ↦ x * Real.log x - x) ((1 * Real.log x + x * x⁻¹) - 1) x :=
        hmul.sub (hasDerivAt_id x)
      have h2 : HasDerivAt (fun x ↦ x * Real.log x - x + 1) (Real.log x) x := by
        convert hsub.add_const 1 using 1; field_simp; ring
      have h3 : HasDerivAt (fun x ↦ 3 * (x - 1) ^ 2) (6 * (x - 1)) x := by
        have hsq : HasDerivAt (fun x ↦ (x - 1) ^ 2) (2 * (x - 1) ^ 1 * 1) x :=
          ((hasDerivAt_id x).sub_const 1).pow 2
        convert hsq.const_mul 3 using 1; ring
      convert (h1.mul h2).sub h3 using 1; dsimp [g]; ring
    have hg1 : g 1 = 0 := by simp [g]
    have hf1 : f 1 = 0 := by simp [f]
    have hf_nonneg : 0 ≤ f t := by
      rcases le_total 1 t with h1t | ht1
      · have hf_mono : MonotoneOn f (Set.Ici (1 : ℝ)) :=
          monotoneOn_of_deriv_nonneg (convex_Ici 1)
            (fun x hx ↦
              (hf_deriv x (lt_of_lt_of_le zero_lt_one hx)).continuousAt.continuousWithinAt)
            (fun x hx ↦ by
              rw [interior_Ici] at hx
              exact (hf_deriv x (lt_trans zero_lt_one hx)).differentiableAt.differentiableWithinAt)
            (fun x hx ↦ by
              rw [interior_Ici] at hx; have hx0 := lt_trans zero_lt_one hx
              rw [(hf_deriv x hx0).deriv]
              have hgx : 0 ≤ g x := hg1 ▸ hg_mono zero_lt_one hx0 hx.le; linarith)
        exact hf1 ▸ hf_mono Set.self_mem_Ici h1t h1t
      · have hf_anti : AntitoneOn f (Set.Ioc (0 : ℝ) 1) :=
          antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
            (fun x hx ↦ (hf_deriv x hx.1).continuousAt.continuousWithinAt)
            (fun x hx ↦ by
              rw [interior_Ioc] at hx
              exact (hf_deriv x hx.1).differentiableAt.differentiableWithinAt)
            (fun x hx ↦ by
              rw [interior_Ioc] at hx; rw [(hf_deriv x hx.1).deriv]
              have hgx : g x ≤ 0 := hg1 ▸ hg_mono hx.1 zero_lt_one hx.2.le; linarith)
        exact hf1 ▸ hf_anti ⟨ht0, ht1⟩ (Set.right_mem_Ioc.mpr zero_lt_one) ht1
    dsimp [f] at hf_nonneg; linarith

private theorem three_mul_sq_sub_le_scalarKL {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : y = 0 → x = 0) :
    3 * (x - y) ^ 2 ≤ (4 * y + 2 * x) * scalarKL x y := by
  rcases eq_or_lt_of_le hy with rfl | hy0
  · simp [hxy rfl]
  · have h1 := three_mul_sub_one_sq_le_mul_log (div_nonneg hx hy0.le)
    have hmul := mul_le_mul_of_nonneg_left h1 (sq_nonneg y)
    have hyne : y ≠ 0 := hy0.ne'
    have hlhs : y ^ 2 * (3 * (x / y - 1) ^ 2) = 3 * (x - y) ^ 2 := by field_simp
    have hrhs : y ^ 2 * ((4 + 2 * (x / y)) * ((x / y) * Real.log (x / y) - x / y + 1)) =
        (4 * y + 2 * x) * scalarKL x y := by rw [scalarKL_def]; field_simp; ring
    linarith

/-- Discrete Pinsker's inequality: for probability vectors `a` and `b` with `a` absolutely
continuous with respect to `b` (`b i = 0 → a i = 0`), the squared `ℓ₁`-distance
`‖a - b‖₁ ^ 2` is bounded above by `2 * KL(a ‖ b)`. -/
theorem two_mul_klDivVec_ge_sq_l1NormVec [Fintype ι] {a b : ι → ℝ}
    (ha : IsProbVec a) (hb : IsProbVec b) (hab : ∀ i, b i = 0 → a i = 0) :
    l1NormVec (fun i ↦ a i - b i) ^ 2 ≤ 2 * klDivVec a b := by
  obtain ⟨ha_nonneg, ha_sum⟩ := (isProbVec_iff a).1 ha
  obtain ⟨hb_nonneg, hb_sum⟩ := (isProbVec_iff b).1 hb
  let u : ι → ℝ := fun i ↦ |a i - b i|
  let w : ι → ℝ := fun i ↦ 4 * b i + 2 * a i
  have hw_nonneg : ∀ i, 0 ≤ w i := fun i ↦ by dsimp [w]; linarith [hb_nonneg i, ha_nonneg i]
  have hw_zero : ∀ i, w i = 0 → u i = 0 := fun i hwi ↦ by
    have hbi : b i = 0 := by dsimp [w] at hwi; linarith [hb_nonneg i, ha_nonneg i]
    simp [u, hbi, hab i hbi]
  have hfactor : ∀ i, u i = (u i / Real.sqrt (w i)) * Real.sqrt (w i) := fun i ↦ by
    by_cases hwi : w i = 0
    · simp [hwi, hw_zero i hwi]
    · exact (div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr
        (lt_of_le_of_ne (hw_nonneg i) (Ne.symm hwi)))).symm
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i ↦ u i / Real.sqrt (w i)) (fun i ↦ Real.sqrt (w i))
  have hterm_le : ∀ i, (u i / Real.sqrt (w i)) ^ 2 ≤ (1 / 3 : ℝ) * scalarKL (a i) (b i) := by
    intro i; by_cases hwi : w i = 0
    · have hbi : b i = 0 := by dsimp [w] at hwi; linarith [hb_nonneg i, ha_nonneg i]
      simp [hwi, hbi, hab i hbi]
    · have hwpos : 0 < w i := lt_of_le_of_ne (hw_nonneg i) (Ne.symm hwi)
      rw [div_pow, Real.sq_sqrt (hw_nonneg i), div_le_iff₀ hwpos]
      have hkl := three_mul_sq_sub_le_scalarKL (ha_nonneg i) (hb_nonneg i) (hab i)
      have husq : u i ^ 2 = (a i - b i) ^ 2 := sq_abs (a i - b i)
      dsimp [w] at *; linarith
  have hsum_sq_u : ∑ i, (u i / Real.sqrt (w i)) ^ 2 ≤ (1 / 3 : ℝ) * klDivVec a b := by
    rw [klDivVec_def, Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ hterm_le i
  have hsum_w : ∑ i, Real.sqrt (w i) ^ 2 = 6 := by
    calc ∑ i, Real.sqrt (w i) ^ 2
        = ∑ i, w i := Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hw_nonneg i)
      _ = 4 * (∑ i, b i) + 2 * (∑ i, a i) := by
        simp only [w, Finset.sum_add_distrib, Finset.mul_sum]
      _ = 6 := by rw [hb_sum, ha_sum]; ring
  have hkl_nonneg : 0 ≤ ∑ i, (u i / Real.sqrt (w i)) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  rw [l1NormVec_def]; change (∑ i, u i) ^ 2 ≤ 2 * klDivVec a b
  rw [Finset.sum_congr rfl fun i _ ↦ hfactor i]
  calc (∑ i, (u i / Real.sqrt (w i)) * Real.sqrt (w i)) ^ 2
      ≤ (∑ i, (u i / Real.sqrt (w i)) ^ 2) * (∑ i, Real.sqrt (w i) ^ 2) := hcs
    _ = (∑ i, (u i / Real.sqrt (w i)) ^ 2) * 6 := by rw [hsum_w]
    _ ≤ ((1 / 3 : ℝ) * klDivVec a b) * 6 := by linarith
    _ = 2 * klDivVec a b := by ring

end DiscretePinsker

end Papers.arxiv_2305_14939
