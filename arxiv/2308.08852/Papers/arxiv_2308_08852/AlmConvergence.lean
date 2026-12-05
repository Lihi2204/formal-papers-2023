module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengjing Wang, Peipei Tang, Wenling He,
   Meixia Lin, "Learning the Hub Graphical Lasso Model with the Structured Sparsity via an
   Efficient Algorithm", arXiv:2308.08852, https://arxiv.org/abs/2308.08852, DOI:
   https://doi.org/10.1007/s10915-025-02922-0. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2308_08852/README.md.
-/

public import Papers.arxiv_2308_08852.AlmSetup

import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Augmented Lagrangian Method (Phase II): Stopping Criteria and Convergence (Theorem 2)

Formalizes the stopping-criterion implications (`(A') → (A)`, `(B') → (B)`, resolvent error
bounds, and `(A')` primal feasibility), Theorem 2(i)–(ii) global and asymptotically superlinear
convergence of Phase II (Algorithm 2) of the discriminated hub graphical lasso algorithm, and the
formal counterexample witness showing Theorem 2(i) requires solution-set nonemptiness / Slater CQ.
Uses only standard Lean axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2308_08852

open Filter Set Topology
open scoped Matrix InnerProductSpace Matrix.Norms.Frobenius NNReal Topology Gradient

section
variable {p : ℕ}

/-! ### Private Helpers -/

private lemma ereal_sub_coe_le_self (a : EReal) {r : ℝ} (hr : 0 ≤ r) : a - (r : EReal) ≤ a := by
  simpa using EReal.sub_le_sub (le_rfl : a ≤ a) (EReal.coe_nonneg.mpr hr)

private lemma isBounded_range_of_tendsto {E : Type*} [NormedAddCommGroup E] {u : ℕ → E} {a : E}
    (hu : Tendsto u atTop (𝓝 a)) : Bornology.IsBounded (Set.range u) := by
  rw [isBounded_iff_forall_norm_le]
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hu) 1 zero_lt_one
  refine ⟨max (‖a‖ + 1) ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    fun k ↦ ‖u k‖), fun _ ⟨k, hk⟩ ↦ hk ▸ ?_⟩
  by_cases hk' : k ≤ N
  · exact (Finset.le_sup' (fun i ↦ ‖u i‖) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk'))).trans
      (le_max_right _ _)
  · have hlt := hN k (le_of_not_ge hk'); rw [dist_eq_norm] at hlt
    exact (by linarith [norm_sub_norm_le (u k) a] : ‖u k‖ ≤ ‖a‖ + 1).trans (le_max_left _ _)

private lemma metricNorm_id_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (x : H) :
    MonotoneOperator.metricNorm (ContinuousLinearMap.id ℝ H) x = ‖x‖ := by
  rw [MonotoneOperator.metricNorm_def, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg x)]

private lemma primalSpace_metricInfDist_eq {S : Set (PrimalSpace p)} (hS : S.Nonempty)
    (x : PrimalSpace p) :
    MonotoneOperator.metricInfDist (ContinuousLinearMap.id ℝ (PrimalSpace p)) x S =
      Metric.infDist x S := by
  have hM := MonotoneOperator.isMetricOperator_id (H := PrimalSpace p)
  have h1 := MonotoneOperator.metricInfDist_le_sqrt_upper_mul_infDist hM hS x
  have h2 := MonotoneOperator.sqrt_lower_mul_infDist_le_metricInfDist hM hS x
  rw [Real.sqrt_one, one_mul] at h1 h2
  exact le_antisymm h1 h2

/-! ### Stopping-Criterion Implications and Resolvent Error Bounds -/

section MinimaxAndStopping
variable {S : SymMatrix p} {D : Finset (Fin p)} {lam₁ lam₂ lam₃ lam₄ lam₅ σ : ℝ}

theorem almStoppingA_of_almStoppingA' {ε : ℝ} (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂) (h₃ : 0 ≤ lam₃)
    (h₄ : 0 ≤ lam₄) (h₅ : 0 ≤ lam₅) (hσ : 0 < σ) {X_P_k X_P_next : PrimalSpace p}
    {X_D_next : DualSpace p}
    (hA' : almStoppingA' S D lam₁ lam₂ lam₃ lam₄ lam₅ σ ε X_P_k X_P_next X_D_next) :
    almStoppingA S D lam₁ lam₂ lam₃ lam₄ lam₅ σ ε X_P_k X_D_next := by
  rw [almStoppingA_iff, iInf_almDualSubObj_eq_almPrimalSubObj_resolvent h₁ h₂ h₃ h₄ h₅ hσ]
  exact (EReal.sub_le_sub le_rfl
    ((almPrimalSubObj_resolvent_isMax (S := S) (D := D) h₁ h₂ h₃ h₄ h₅ hσ X_P_k).2.2 _)).trans
    ((almStoppingA'_iff ..).mp hA')

theorem almStoppingB_of_almStoppingB' {δ : ℝ} (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂) (h₃ : 0 ≤ lam₃)
    (h₄ : 0 ≤ lam₄) (h₅ : 0 ≤ lam₅) (hσ : 0 < σ) {X_P_k X_P_next : PrimalSpace p}
    {X_D_next : DualSpace p}
    (hB' : almStoppingB' S D lam₁ lam₂ lam₃ lam₄ lam₅ σ δ X_P_k X_P_next X_D_next) :
    almStoppingB S D lam₁ lam₂ lam₃ lam₄ lam₅ σ δ X_P_k X_P_next X_D_next := by
  rw [almStoppingB_iff, iInf_almDualSubObj_eq_almPrimalSubObj_resolvent h₁ h₂ h₃ h₄ h₅ hσ]
  exact (EReal.sub_le_sub le_rfl
    ((almPrimalSubObj_resolvent_isMax (S := S) (D := D) h₁ h₂ h₃ h₄ h₅ hσ X_P_k).2.2 _)).trans
    ((almStoppingB'_iff ..).mp hB')

private lemma norm_almPrimalUpdate_sub_resolvent_le_of_sub_iInf {r : ℝ} (h₁ : 0 ≤ lam₁)
    (h₂ : 0 ≤ lam₂) (h₃ : 0 ≤ lam₃) (h₄ : 0 ≤ lam₄) (h₅ : 0 ≤ lam₅) (hσ : 0 < σ) (hr : 0 ≤ r)
    {X_P_k : PrimalSpace p} {X_D_next : DualSpace p}
    (hgap : almDualSubObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ X_P_k X_D_next -
        (⨅ X_D : DualSpace p, almDualSubObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ X_P_k X_D) ≤
        ((r ^ 2 / (2 * σ) : ℝ) : EReal)) :
    ‖almPrimalUpdate S σ X_P_k X_D_next -
        MonotoneOperator.precondResolvent (ContinuousLinearMap.id ℝ (PrimalSpace p))
          (dhglSubdiffOp S D lam₁ lam₂ lam₃ lam₄ lam₅) σ X_P_k‖ ≤ r := by
  set p_k := MonotoneOperator.precondResolvent (ContinuousLinearMap.id ℝ (PrimalSpace p))
    (dhglSubdiffOp S D lam₁ lam₂ lam₃ lam₄ lam₅) σ X_P_k
  obtain ⟨hgp_bot, hgp_top, _⟩ := almPrimalSubObj_resolvent_isMax (S := S) (D := D) h₁ h₂ h₃ h₄ h₅
    hσ X_P_k
  rw [iInf_almDualSubObj_eq_almPrimalSubObj_resolvent h₁ h₂ h₃ h₄ h₅ hσ] at hgap
  have hquad := almPrimalSubObj_le_almDualSubObj_sub_quad (S := S) (D := D) (lam₁ := lam₁)
    (lam₂ := lam₂) (lam₃ := lam₃) (lam₄ := lam₄) (lam₅ := lam₅) hσ X_P_k p_k X_D_next
  have hf_bot := almDualSubObj_ne_bot (S := S) (D := D) h₁ h₂ h₃ h₄ h₅ hσ X_P_k X_D_next
  have hf_top : almDualSubObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ X_P_k X_D_next ≠ ⊤ := fun htop ↦ by
    rw [htop, ← EReal.coe_toReal hgp_top hgp_bot, EReal.top_sub_coe] at hgap
    exact (EReal.coe_lt_top _).not_ge hgap
  rw [← EReal.coe_toReal hf_top hf_bot, ← EReal.coe_toReal hgp_top hgp_bot, ← EReal.coe_sub,
    EReal.coe_le_coe_iff] at hgap hquad
  refine (sq_le_sq₀ (norm_nonneg _) hr).mp ?_; rw [norm_sub_rev]
  have hm := mul_le_mul_of_nonneg_left
    (show (1 / (2 * σ)) * ‖p_k - almPrimalUpdate S σ X_P_k X_D_next‖ ^ 2 ≤ r ^ 2 / (2 * σ) by
      linarith) (show 0 ≤ 2 * σ by positivity)
  rwa [show 2 * σ * (1 / (2 * σ) * ‖p_k - almPrimalUpdate S σ X_P_k X_D_next‖ ^ 2) =
    ‖p_k - almPrimalUpdate S σ X_P_k X_D_next‖ ^ 2 by field_simp [hσ.ne'],
    show 2 * σ * (r ^ 2 / (2 * σ)) = r ^ 2 by field_simp [hσ.ne']] at hm

/-- Stopping criterion `(A)` yields `‖X_P^{k+1} - P_{σ_k T_f}(X_P^k)‖ ≤ ε_k`. -/
theorem norm_almPrimalUpdate_sub_resolvent_le_of_stoppingA {ε : ℝ} (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂)
    (h₃ : 0 ≤ lam₃) (h₄ : 0 ≤ lam₄) (h₅ : 0 ≤ lam₅) (hσ : 0 < σ) (hε : 0 ≤ ε)
    {X_P_k : PrimalSpace p} {X_D_next : DualSpace p}
    (hA : almStoppingA S D lam₁ lam₂ lam₃ lam₄ lam₅ σ ε X_P_k X_D_next) :
    ‖almPrimalUpdate S σ X_P_k X_D_next -
        MonotoneOperator.precondResolvent (ContinuousLinearMap.id ℝ (PrimalSpace p))
          (dhglSubdiffOp S D lam₁ lam₂ lam₃ lam₄ lam₅) σ X_P_k‖ ≤ ε :=
  norm_almPrimalUpdate_sub_resolvent_le_of_sub_iInf h₁ h₂ h₃ h₄ h₅ hσ hε
    ((almStoppingA_iff ..).mp hA)

/-- Stopping criterion `(B)` yields `‖X_P^{k+1} - P_{σ_k T_f}(X_P^k)‖ ≤ δ_k ‖X_P^{k+1} - X_P^k‖`. -/
theorem norm_almPrimalUpdate_sub_resolvent_le_of_stoppingB {δ : ℝ} (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂)
    (h₃ : 0 ≤ lam₃) (h₄ : 0 ≤ lam₄) (h₅ : 0 ≤ lam₅) (hσ : 0 < σ) (hδ : 0 ≤ δ)
    {X_P_k : PrimalSpace p} {X_D_next : DualSpace p}
    (hB : almStoppingB S D lam₁ lam₂ lam₃ lam₄ lam₅ σ δ X_P_k
      (almPrimalUpdate S σ X_P_k X_D_next) X_D_next) :
    ‖almPrimalUpdate S σ X_P_k X_D_next -
        MonotoneOperator.precondResolvent (ContinuousLinearMap.id ℝ (PrimalSpace p))
          (dhglSubdiffOp S D lam₁ lam₂ lam₃ lam₄ lam₅) σ X_P_k‖ ≤
      δ * ‖almPrimalUpdate S σ X_P_k X_D_next - X_P_k‖ :=
  norm_almPrimalUpdate_sub_resolvent_le_of_sub_iInf h₁ h₂ h₃ h₄ h₅ hσ
    (mul_nonneg hδ (norm_nonneg _)) <| by
      rw [almStoppingB_iff] at hB; simpa only [mul_pow, mul_div_right_comm] using hB

/-- Any iterate satisfying `(A')` must satisfy exact primal feasibility `X_P^{k+1} ∈ F_P`
(which under Algorithm 2 Steps 2–3 is equivalent to `∇Φ_k(Y^{k+1}) = 0`). -/
theorem mem_primalLinearSet_of_almStoppingA' {ε : ℝ} (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂) (h₃ : 0 ≤ lam₃)
    (h₄ : 0 ≤ lam₄) (h₅ : 0 ≤ lam₅) (hσ : 0 < σ) {X_P_k X_P_next : PrimalSpace p}
    {X_D_next : DualSpace p}
    (hA' : almStoppingA' S D lam₁ lam₂ lam₃ lam₄ lam₅ σ ε X_P_k X_P_next X_D_next) :
    X_P_next ∈ primalLinearSet p := by
  by_contra hnot
  have hf_bot := almDualSubObj_ne_bot (S := S) (D := D) h₁ h₂ h₃ h₄ h₅ hσ X_P_k X_D_next
  rw [almStoppingA'_iff, almPrimalSubObj_eq_bot_of_not_feasible S D lam₁ lam₂ lam₃ lam₄ lam₅ σ
    X_P_k hnot, sub_eq_add_neg, EReal.neg_bot, EReal.add_top_of_ne_bot hf_bot] at hA'
  exact (EReal.coe_lt_top _).not_ge hA'

end MinimaxAndStopping

/-! ### Theorem 2: Global Convergence and Asymptotically Superlinear Rate -/

section Theorem2
variable {S : SymMatrix p} {D : Finset (Fin p)} {lam₁ lam₂ lam₃ lam₄ lam₅ : ℝ}

/-- Uniqueness of the optimal solution to the dual problem `(D)` under `HasDualSlaterCQ`,
by strict convexity of `-log det(Ω)` and affine coupling of `(Y, Γ, Λ)` to `Ω`. -/
theorem isDualOptimal_unique (hslater : HasDualSlaterCQ S D lam₁ lam₂ lam₃ lam₄ lam₅)
    {X₁ X₂ : DualSpace p} (hX₁ : IsDualOptimal S D lam₁ lam₂ lam₃ lam₄ lam₅ X₁)
    (hX₂ : IsDualOptimal S D lam₁ lam₂ lam₃ lam₄ lam₅ X₂) : X₁ = X₂ := by
  obtain ⟨X₀, hΩ₀, hX₀_feas, hQ₀, hR₀⟩ := (hasDualSlaterCQ_iff ..).mp hslater
  obtain ⟨hX₁_feas, hX₁_min⟩ := (isDualOptimal_iff ..).mp hX₁
  obtain ⟨hX₂_feas, hX₂_min⟩ := (isDualOptimal_iff ..).mp hX₂
  have h0_top : dualMinObj D lam₁ lam₂ lam₃ lam₄ lam₅ (dualOmega X₀) (dualGamma X₀)
      (dualLambda X₀) ≠ ⊤ := (dualMinObj_ne_top_iff ..).mpr ⟨hΩ₀, hQ₀.ne, hR₀.ne⟩
  obtain ⟨hΩ₁, hΓ₁, hΛ₁⟩ := (dualMinObj_ne_top_iff ..).mp fun htop ↦ h0_top <| top_le_iff.mp <| by
    have hle := isMinOn_iff.mp hX₁_min X₀ hX₀_feas; rwa [htop] at hle
  obtain ⟨hΩ₂, hΓ₂, hΛ₂⟩ := (dualMinObj_ne_top_iff ..).mp fun htop ↦ h0_top <| top_le_iff.mp <| by
    have hle := isMinOn_iff.mp hX₂_min X₀ hX₀_feas; rwa [htop] at hle
  have hval_eq := le_antisymm (isMinOn_iff.mp hX₁_min X₂ hX₂_feas)
    (isMinOn_iff.mp hX₂_min X₁ hX₁_feas)
  have hΛ1_eq : dualLambda X₁ = symSumAdjCLM p (dualY X₁) :=
    sub_eq_zero.mp ((mem_dualFeasibleSet_iff S X₁).mp hX₁_feas).2.2.1
  have hΛ2_eq : dualLambda X₂ = symSumAdjCLM p (dualY X₂) :=
    sub_eq_zero.mp ((mem_dualFeasibleSet_iff S X₂).mp hX₂_feas).2.2.1
  have hΩ_eq : dualOmega X₁ = dualOmega X₂ := by
    by_contra hne
    let Xm : DualSpace p := mkDual ((1 / 2 : ℝ) • dualY X₁ + (1 / 2 : ℝ) • dualY X₂)
      ((1 / 2 : ℝ) • dualOmega X₁ + (1 / 2 : ℝ) • dualOmega X₂)
      ((1 / 2 : ℝ) • dualGamma X₁ + (1 / 2 : ℝ) • dualGamma X₂)
      ((1 / 2 : ℝ) • dualLambda X₁ + (1 / 2 : ℝ) • dualLambda X₂)
    have hΩm_pd : (dualOmega Xm : Matrix (Fin p) (Fin p) ℝ).PosDef := by
      rw [dualOmega_mkDual, Submodule.coe_add, Submodule.coe_smul_of_tower,
        Submodule.coe_smul_of_tower]
      exact (hΩ₁.smul (by norm_num)).add (hΩ₂.smul (by norm_num))
    have hXm_feas : Xm ∈ dualFeasibleSet S := by
      refine (mem_dualFeasibleSet_iff S Xm).mpr ⟨?_, ?_, ?_, hΩm_pd.posSemidef⟩
      · rw [dualOmega_mkDual, dualY_mkDual, dualOmega_eq_of_mem_dualFeasibleSet hX₁_feas,
          dualOmega_eq_of_mem_dualFeasibleSet hX₂_feas]; module
      · rw [dualGamma_mkDual, dualY_mkDual, dualGamma_eq_of_mem_dualFeasibleSet hX₁_feas,
          dualGamma_eq_of_mem_dualFeasibleSet hX₂_feas, sub_self]
      · rw [dualLambda_mkDual, dualY_mkDual, map_add, map_smul, map_smul, hΛ1_eq, hΛ2_eq, sub_self]
    have hΓm0 := glConjugate_eq_zero_of_ne_top (lt_of_le_of_lt (by
      simpa [Xm] using convex_epigraph_glConjugate lam₁ (x := (dualGamma X₁, 0))
        (by simp [glConjugate_eq_zero_of_ne_top hΓ₁]) (y := (dualGamma X₂, 0))
        (by simp [glConjugate_eq_zero_of_ne_top hΓ₂]) (a := 1 / 2) (b := 1 / 2)
        (by norm_num) (by norm_num) (by norm_num) : glConjugate lam₁ (dualGamma Xm) ≤ (0 : EReal))
      EReal.zero_lt_top).ne
    have hΛm0 := hubGroupConjugate_eq_zero_of_ne_top (lt_of_le_of_lt (by
      simpa [Xm] using convex_epigraph_hubGroupConjugate D lam₂ lam₃ lam₄ lam₅
        (x := (dualLambda X₁, 0)) (by simp [hubGroupConjugate_eq_zero_of_ne_top hΛ₁])
        (y := (dualLambda X₂, 0)) (by simp [hubGroupConjugate_eq_zero_of_ne_top hΛ₂])
        (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num) :
        hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ (dualLambda Xm) ≤ (0 : EReal)) EReal.zero_lt_top).ne
    have hlt := Matrix.neg_log_det_convex_combination_lt hΩ₁ hΩ₂ (fun h ↦ hne (Subtype.ext h))
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have hle := isMinOn_iff.mp hX₁_min Xm hXm_feas
    simp only [dualMinObj_def, symNegLogDet_of_posDef hΩ₁, symNegLogDet_of_posDef hΩ₂,
      symNegLogDet_of_posDef hΩm_pd, glConjugate_eq_zero_of_ne_top hΓ₁,
      glConjugate_eq_zero_of_ne_top hΓ₂, hΓm0, hubGroupConjugate_eq_zero_of_ne_top hΛ₁,
      hubGroupConjugate_eq_zero_of_ne_top hΛ₂, hΛm0, add_zero, ← EReal.coe_natCast,
      ← EReal.coe_sub, EReal.coe_le_coe_iff, EReal.coe_eq_coe_iff] at hval_eq hle
    simp only [Xm, dualOmega_mkDual, Submodule.coe_add, Submodule.coe_smul_of_tower] at hle
    linarith
  have hY_eq : dualY X₁ = dualY X₂ := by
    have h1 := dualOmega_eq_of_mem_dualFeasibleSet hX₁_feas
    have h2 := dualOmega_eq_of_mem_dualFeasibleSet hX₂_feas
    rw [hΩ_eq] at h1; exact add_left_cancel (h1.symm.trans h2)
  exact dualSpace_ext hY_eq hΩ_eq
    ((dualGamma_eq_of_mem_dualFeasibleSet hX₁_feas).trans
      (hY_eq.trans (dualGamma_eq_of_mem_dualFeasibleSet hX₂_feas).symm))
    (hΛ1_eq.trans ((congrArg (symSumAdjCLM p) hY_eq).trans hΛ2_eq.symm))

private lemma alm_pppa_hyp_A (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂) (h₃ : 0 ≤ lam₃) (h₄ : 0 ≤ lam₄)
    (h₅ : 0 ≤ lam₅) {σ ε : ℕ → ℝ} (hσ_pos : ∀ k, 0 < σ k) (hε_nn : ∀ k, 0 ≤ ε k)
    {X_P : ℕ → PrimalSpace p} {X_D : ℕ → DualSpace p}
    (hupd : ∀ k, X_P (k + 1) = almPrimalUpdate S (σ k) (X_P k) (X_D (k + 1)))
    (hA : ∀ k, almStoppingA S D lam₁ lam₂ lam₃ lam₄ lam₅ (σ k) (ε k) (X_P k) (X_D (k + 1))) :
    ∀ k, MonotoneOperator.metricNorm (ContinuousLinearMap.id ℝ (PrimalSpace p))
      (X_P (k + 1) - MonotoneOperator.precondResolvent (ContinuousLinearMap.id ℝ (PrimalSpace p))
        (dhglSubdiffOp S D lam₁ lam₂ lam₃ lam₄ lam₅) (σ k) (X_P k)) ≤ ε k := fun k ↦
  le_of_eq_of_le (metricNorm_id_eq _) <| by
    rw [hupd k]
    exact norm_almPrimalUpdate_sub_resolvent_le_of_stoppingA h₁ h₂ h₃ h₄ h₅ (hσ_pos k) (hε_nn k)
      (hA k)

/-- **Theorem 2(i)** (global convergence under criterion `(A)`): under Slater CQ, bounded-below
penalty parameters `σ_k ≥ σ₀ > 0`, and nonnegative summable `{ε_k}`, the primal sequence `{X_P^k}`
is bounded and converges to an optimal solution of `(P)`, and the dual sequence `{X_D^k}` is bounded
and converges to the unique optimal solution of `(D)`. -/
theorem alm_global_convergence {σ₀ : ℝ} (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂) (h₃ : 0 ≤ lam₃)
    (h₄ : 0 ≤ lam₄) (h₅ : 0 ≤ lam₅) (h₂₃ : 0 < lam₂ + lam₃) (h₄₅ : 0 < lam₄ + lam₅)
    (hslater : HasDualSlaterCQ S D lam₁ lam₂ lam₃ lam₄ lam₅)
    {σ ε : ℕ → ℝ} (hσ₀ : 0 < σ₀) (hσ_ge : ∀ k, σ₀ ≤ σ k) (hε_nn : ∀ k, 0 ≤ ε k)
    (hε_sum : Summable ε) {X_P : ℕ → PrimalSpace p} {X_D : ℕ → DualSpace p}
    (hupd : ∀ k, X_P (k + 1) = almPrimalUpdate S (σ k) (X_P k) (X_D (k + 1)))
    (hA : ∀ k, almStoppingA S D lam₁ lam₂ lam₃ lam₄ lam₅ (σ k) (ε k) (X_P k) (X_D (k + 1))) :
    Bornology.IsBounded (Set.range X_P) ∧ Bornology.IsBounded (Set.range X_D) ∧
      (∃ X_P_bar, IsPrimalOptimal S D lam₁ lam₂ lam₃ lam₄ lam₅ X_P_bar ∧
        Tendsto X_P atTop (𝓝 X_P_bar)) ∧
      (∃ X_D_bar, IsDualOptimal S D lam₁ lam₂ lam₃ lam₄ lam₅ X_D_bar ∧
        (∀ X_D', IsDualOptimal S D lam₁ lam₂ lam₃ lam₄ lam₅ X_D' → X_D' = X_D_bar) ∧
        Tendsto X_D atTop (𝓝 X_D_bar)) := by
  have hσ_pos : ∀ k, 0 < σ k := fun k ↦ hσ₀.trans_le (hσ_ge k)
  obtain ⟨Θ0, Z0, V0, Y0, Ω0, hkkt0⟩ :=
    exists_isDhglKKT_of_hasDualSlaterCQ h₁ h₂ h₃ h₄ h₅ h₂₃ h₄₅ hslater
  obtain ⟨hP0_opt, hD0_opt, hsd0⟩ := isPrimalOptimal_and_isDualOptimal_of_isDhglKKT hkkt0
  set X_D_bar := mkDual Y0 Ω0 Y0 (symSumAdjCLM p Y0)
  have hΛ_ne : (MonotoneOperator.zeroSet (dhglSubdiffOp S D lam₁ lam₂ lam₃ lam₄ lam₅)).Nonempty :=
    ⟨mkPrimal Θ0 Z0 V0, (mem_zeroSet_dhglSubdiffOp_iff _).mpr hP0_opt⟩
  have hT := isMaximalMonotone_dhglSubdiffOp S D h₁ h₂ h₃ h₄ h₅
  have hM := MonotoneOperator.isMetricOperator_id (H := PrimalSpace p)
  have hA_ppa := alm_pppa_hyp_A h₁ h₂ h₃ h₄ h₅ hσ_pos hε_nn hupd hA
  have hP_bdd := MonotoneOperator.pppa_isBounded_range hM hT hΛ_ne hσ_pos hε_nn hε_sum hA_ppa
  obtain ⟨X_P_bar, hPbar_zero, hP_tend⟩ :=
    MonotoneOperator.pppa_tendsto_zeroSet hM hT hΛ_ne hσ₀ hσ_ge hε_nn hε_sum hA_ppa
  let r : ℕ → PrimalSpace p := fun k ↦ almDualResidual S (X_D (k + 1))
  have hr_eq (k : ℕ) : r k = (σ k)⁻¹ • (X_P k - X_P (k + 1)) := by
    have h1 := hupd k; rw [almPrimalUpdate_def] at h1
    rw [show X_P k - X_P (k + 1) = σ k • r k by rw [h1]; abel, inv_smul_smul₀ (hσ_pos k).ne']
  have hr_zero : Tendsto r atTop (𝓝 0) := by
    have hdiff : Tendsto (fun k ↦ ‖X_P k - X_P (k + 1)‖) atTop (𝓝 0) := by
      simpa using (hP_tend.sub (hP_tend.comp (tendsto_add_atTop_nat 1))).norm
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) (by simpa using hdiff.const_mul σ₀⁻¹))
    rw [hr_eq k, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hσ_pos k).le)]
    exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ (hσ_pos k) hσ₀).mpr (hσ_ge k)) (norm_nonneg _)
  have hP0_eq : primalObj S D lam₁ lam₂ lam₃ lam₄ lam₅ Θ0 Z0 V0 =
      primalExtObj S D lam₁ lam₂ lam₃ lam₄ lam₅ (mkPrimal Θ0 Z0 V0) := by
    rw [primalExtObj_of_mem ((mem_primalLinearSet_iff _).mpr
        ((mem_primalFeasibleSet_iff _).mp ((isPrimalOptimal_iff ..).mp hP0_opt).1).1),
      primalTheta_mkPrimal, primalZ_mkPrimal, primalV_mkPrimal]
  have hP0_top : primalExtObj S D lam₁ lam₂ lam₃ lam₄ lam₅ (mkPrimal Θ0 Z0 V0) ≠ ⊤ := by
    rw [← hP0_eq, primalObj_def, symNegLogDet_of_posDef hkkt0.posDef_theta, ← EReal.coe_add]
    exact EReal.coe_ne_top _
  set vStar : ℝ := (primalExtObj S D lam₁ lam₂ lam₃ lam₄ lam₅ (mkPrimal Θ0 Z0 V0)).toReal
  have hD0_val : dualMinObj D lam₁ lam₂ lam₃ lam₄ lam₅ (dualOmega X_D_bar) (dualGamma X_D_bar)
      (dualLambda X_D_bar) = ((-vStar : ℝ) : EReal) := by
    have h1 : dualMaxObj D lam₁ lam₂ lam₃ lam₄ lam₅ Y0 Ω0 (symSumAdjCLM p Y0) =
        (vStar : EReal) := by
      rw [← hsd0, hP0_eq, EReal.coe_toReal hP0_top (primalExtObj_ne_bot _ _ _ _ _ _ _ _)]
    rw [dualMaxObj_eq_neg_dualMinObj] at h1
    simpa [X_D_bar, ← EReal.coe_neg] using congrArg Neg.neg h1
  have hDk_props (k : ℕ) :
      (dualOmega (X_D (k + 1)) : Matrix (Fin p) (Fin p) ℝ).PosDef ∧
      glConjugate lam₁ (dualGamma (X_D (k + 1))) = 0 ∧
      hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ (dualLambda (X_D (k + 1))) = 0 ∧
      -Real.log (dualOmega (X_D (k + 1)) : Matrix (Fin p) (Fin p) ℝ).det - (p : ℝ) ≤
        -vStar + ε k ^ 2 / (2 * σ k) + ⟪X_P k, r k⟫_ℝ := by
    set p_k := MonotoneOperator.precondResolvent (ContinuousLinearMap.id ℝ (PrimalSpace p))
      (dhglSubdiffOp S D lam₁ lam₂ lam₃ lam₄ lam₅) (σ k) (X_P k)
    have hAk := hA k
    rw [almStoppingA_iff, iInf_almDualSubObj_eq_almPrimalSubObj_resolvent h₁ h₂ h₃ h₄ h₅
      (hσ_pos k)] at hAk
    obtain ⟨hgp_bot, hgp_top, _⟩ :=
      almPrimalSubObj_resolvent_isMax (S := S) (D := D) h₁ h₂ h₃ h₄ h₅ (hσ_pos k) (X_P k)
    have hgp_le : almPrimalSubObj S D lam₁ lam₂ lam₃ lam₄ lam₅ (σ k) (X_P k) p_k ≤
        ((-vStar : ℝ) : EReal) := by
      have h0_sub : (0 : PrimalSpace p) ∈ TauCeti.subdifferential (innerₗ (PrimalSpace p))
          (primalExtObj S D lam₁ lam₂ lam₃ lam₄ lam₅) (mkPrimal Θ0 Z0 V0) := by
        have h := MonotoneOperator.mem_zeroSet_iff.mp
          ((mem_zeroSet_dhglSubdiffOp_iff _).mpr hP0_opt)
        rwa [dhglSubdiffOp_def] at h
      have hmin := (isMinOn_iff.mp ((VariationalAnalysis.zero_mem_subdifferential_iff_isMinOn
        (innerₗ (PrimalSpace p)) (isProperPotential_primalExtObj S D lam₁ lam₂ lam₃ lam₄ lam₅)).mp
        h0_sub)) p_k (mem_univ p_k)
      have hneg := EReal.neg_le_neg_iff.mpr hmin
      rw [← EReal.coe_toReal hP0_top (primalExtObj_ne_bot _ _ _ _ _ _ _ _), ← EReal.coe_neg] at hneg
      rw [almPrimalSubObj_def]
      exact (ereal_sub_coe_le_self _
        (mul_nonneg (div_nonneg zero_le_one (by linarith [hσ_pos k])) (sq_nonneg _))).trans hneg
    have hf_bot := almDualSubObj_ne_bot (S := S) (D := D) h₁ h₂ h₃ h₄ h₅ (hσ_pos k) (X_P k)
      (X_D (k + 1))
    have hf_top : almDualSubObj S D lam₁ lam₂ lam₃ lam₄ lam₅ (σ k) (X_P k) (X_D (k + 1)) ≠ ⊤ :=
      fun htop ↦ by
        rw [htop, ← EReal.coe_toReal hgp_top hgp_bot, EReal.top_sub_coe] at hAk
        exact (EReal.coe_lt_top _).not_ge hAk
    have hf_le : almDualSubObj S D lam₁ lam₂ lam₃ lam₄ lam₅ (σ k) (X_P k) (X_D (k + 1)) ≤
        ((-vStar + ε k ^ 2 / (2 * σ k) : ℝ) : EReal) := by
      rw [← EReal.coe_toReal hf_top hf_bot, ← EReal.coe_toReal hgp_top hgp_bot, ← EReal.coe_sub,
        EReal.coe_le_coe_iff] at hAk
      rw [← EReal.coe_toReal hgp_top hgp_bot, EReal.coe_le_coe_iff] at hgp_le
      rw [← EReal.coe_toReal hf_top hf_bot, EReal.coe_le_coe_iff]; linarith
    obtain ⟨hΩk, hΓk, hΛk⟩ := (dualMinObj_ne_top_iff ..).mp fun htop ↦ hf_top <| by
      rw [almDualSubObj_def, dualAugLagrangian_def, dualLagrangian_def, htop, EReal.top_sub_coe,
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    have hΓ0 := glConjugate_eq_zero_of_ne_top hΓk
    have hΛ0 := hubGroupConjugate_eq_zero_of_ne_top hΛk
    refine ⟨hΩk, hΓ0, hΛ0, ?_⟩
    have hinn : ⟪X_P k, r k⟫_ℝ =
        ⟪primalTheta (X_P k), S - dualOmega (X_D (k + 1)) + dualY (X_D (k + 1))⟫_ℝ +
          ⟪primalZ (X_P k), dualGamma (X_D (k + 1)) - dualY (X_D (k + 1))⟫_ℝ +
          ⟪primalV (X_P k), dualLambda (X_D (k + 1)) - symSumAdjCLM p (dualY (X_D (k + 1)))⟫_ℝ := by
      rw [inner_primalSpace, primalTheta_almDualResidual, primalZ_almDualResidual,
        primalV_almDualResidual]
    rw [almDualSubObj_def, dualAugLagrangian_def, dualLagrangian_def, dualMinObj_def,
      symNegLogDet_of_posDef hΩk, hΓ0, hΛ0, add_zero, add_zero, ← EReal.coe_natCast,
      ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff] at hf_le
    have hσk := (hσ_pos k).le
    linarith [show 0 ≤ (σ k / 2) * ‖S - dualOmega (X_D (k + 1)) + dualY (X_D (k + 1))‖ ^ 2 +
      (σ k / 2) * ‖dualGamma (X_D (k + 1)) - dualY (X_D (k + 1))‖ ^ 2 +
      (σ k / 2) * ‖dualLambda (X_D (k + 1)) - symSumAdjCLM p (dualY (X_D (k + 1)))‖ ^ 2 by
        positivity]
  obtain ⟨M_Q, hM_Q⟩ := isBounded_iff_forall_norm_le.mp (isCompact_dom_glConjugate h₁).isBounded
  obtain ⟨M_R, hM_R⟩ :=
    isBounded_iff_forall_norm_le.mp (isCompact_dom_hubGroupConjugate h₂ h₃ h₄ h₅).isBounded
  obtain ⟨M_r, hM_r⟩ := isBounded_iff_forall_norm_le.mp (isBounded_range_of_tendsto hr_zero)
  let B : ℝ := max 0 M_Q + max 0 M_R + max 0 M_r + ‖S‖ + 1
  have hB_nn : 0 ≤ B := by
    dsimp only [B]; linarith [le_max_left (0 : ℝ) M_Q, le_max_left (0 : ℝ) M_R,
      le_max_left (0 : ℝ) M_r, norm_nonneg S]
  have hD_comp_bdd (k : ℕ) :
      ‖dualY (X_D (k + 1))‖ ≤ B ∧ ‖dualOmega (X_D (k + 1))‖ ≤ 2 * B ∧
      ‖dualGamma (X_D (k + 1))‖ ≤ B ∧ ‖dualLambda (X_D (k + 1))‖ ≤ B := by
    have hΓ_m : ‖dualGamma (X_D (k + 1))‖ ≤ max 0 M_Q :=
      (hM_Q _ (show glConjugate lam₁ _ < ⊤ by
        rw [(hDk_props k).2.1]; exact EReal.zero_lt_top)).trans (le_max_right 0 M_Q)
    have hΛ_m : ‖dualLambda (X_D (k + 1))‖ ≤ max 0 M_R :=
      (hM_R _ (show hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ _ < ⊤ by
        rw [(hDk_props k).2.2.1]; exact EReal.zero_lt_top)).trans (le_max_right 0 M_R)
    have hn_r := norm_primalSpace_sq (r k)
    rw [primalTheta_almDualResidual, primalZ_almDualResidual, primalV_almDualResidual] at hn_r
    have hrk_sq := (sq_le_sq₀ (norm_nonneg _) (le_max_left 0 M_r)).mpr
      ((hM_r _ (mem_range_self k)).trans (le_max_right 0 M_r))
    have hr1 : ‖S - dualOmega (X_D (k + 1)) + dualY (X_D (k + 1))‖ ≤ max 0 M_r :=
      (sq_le_sq₀ (norm_nonneg _) (le_max_left 0 M_r)).mp (by
        nlinarith [sq_nonneg ‖dualGamma (X_D (k + 1)) - dualY (X_D (k + 1))‖,
          sq_nonneg ‖dualLambda (X_D (k + 1)) - symSumAdjCLM p (dualY (X_D (k + 1)))‖])
    have hr2 : ‖dualGamma (X_D (k + 1)) - dualY (X_D (k + 1))‖ ≤ max 0 M_r :=
      (sq_le_sq₀ (norm_nonneg _) (le_max_left 0 M_r)).mp (by
        nlinarith [sq_nonneg ‖S - dualOmega (X_D (k + 1)) + dualY (X_D (k + 1))‖,
          sq_nonneg ‖dualLambda (X_D (k + 1)) - symSumAdjCLM p (dualY (X_D (k + 1)))‖])
    have hY_le : ‖dualY (X_D (k + 1))‖ ≤ B := by
      have h1 : ‖dualY (X_D (k + 1))‖ ≤ ‖dualGamma (X_D (k + 1))‖ +
          ‖dualGamma (X_D (k + 1)) - dualY (X_D (k + 1))‖ :=
        (congrArg norm (show dualY (X_D (k + 1)) = dualGamma (X_D (k + 1)) -
          (dualGamma (X_D (k + 1)) - dualY (X_D (k + 1))) by abel)).trans_le (norm_sub_le _ _)
      dsimp only [B]; linarith [norm_nonneg S, le_max_left (0 : ℝ) M_R]
    have hΩ_le : ‖dualOmega (X_D (k + 1))‖ ≤ 2 * B := by
      have h1 : ‖dualOmega (X_D (k + 1))‖ ≤ ‖S‖ + ‖dualY (X_D (k + 1))‖ +
          ‖S - dualOmega (X_D (k + 1)) + dualY (X_D (k + 1))‖ :=
        (congrArg norm (show dualOmega (X_D (k + 1)) = (S + dualY (X_D (k + 1))) -
          (S - dualOmega (X_D (k + 1)) + dualY (X_D (k + 1))) by abel)).trans_le <|
          (norm_sub_le _ _).trans (by linarith [norm_add_le S (dualY (X_D (k + 1)))])
      dsimp only [B] at hY_le ⊢; linarith [le_max_left (0 : ℝ) M_Q, le_max_left (0 : ℝ) M_R]
    exact ⟨hY_le, hΩ_le,
      by dsimp only [B]; linarith [le_max_left (0 : ℝ) M_R, le_max_left (0 : ℝ) M_r, norm_nonneg S],
      by dsimp only [B]; linarith [le_max_left (0 : ℝ) M_Q, le_max_left (0 : ℝ) M_r, norm_nonneg S]⟩
  have hD_bdd : Bornology.IsBounded (Set.range X_D) := by
    have hsucc : Bornology.IsBounded (Set.range fun k ↦ X_D (k + 1)) := by
      rw [isBounded_iff_forall_norm_le]; refine ⟨4 * B, fun _ ⟨k, hk⟩ ↦ hk ▸ ?_⟩
      obtain ⟨hY, hΩ, hΓ, hΛ⟩ := hD_comp_bdd k
      refine (sq_le_sq₀ (norm_nonneg _) (by linarith)).mp ?_
      rw [norm_dualSpace_sq]; nlinarith [norm_nonneg (dualY (X_D (k + 1))),
        norm_nonneg (dualOmega (X_D (k + 1))), norm_nonneg (dualGamma (X_D (k + 1))),
        norm_nonneg (dualLambda (X_D (k + 1)))]
    exact ((Bornology.isBounded_singleton (x := X_D 0)).union hsucc).subset fun _ ⟨k, hk⟩ ↦ by
      cases k with | zero => exact Or.inl hk.symm | succ k => exact Or.inr ⟨k, hk⟩
  have hD_succ_tend : Tendsto (fun k ↦ X_D (k + 1)) atTop (𝓝 X_D_bar) := by
    by_contra hnot
    have hnot' := mt Metric.tendsto_atTop.mpr hnot; push Not at hnot'
    obtain ⟨δ₀, hδ₀_pos, hfreq⟩ := hnot'
    let ψ : ℕ → ℕ := Nat.rec (Classical.choose (hfreq 0)) fun _ prev ↦
      Classical.choose (hfreq (prev + 1))
    have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun n ↦
      Nat.lt_of_succ_le (Classical.choose_spec (hfreq (ψ n + 1))).1
    have hψ_far (n : ℕ) : δ₀ ≤ dist (X_D (ψ n + 1)) X_D_bar := by
      cases n with
      | zero => exact (Classical.choose_spec (hfreq 0)).2
      | succ n => exact (Classical.choose_spec (hfreq (ψ n + 1))).2
    obtain ⟨Ys, _, φ₁, hφ₁, hY1⟩ := (isCompact_closedBall (0 : SymMatrix p) B).tendsto_subseq
      fun n ↦ Metric.mem_closedBall.mpr ((dist_zero_right _).trans_le (hD_comp_bdd (ψ n)).1)
    obtain ⟨Ωs, _, φ₂, hφ₂, hΩ2⟩ := (isCompact_closedBall (0 : SymMatrix p) (2 * B)).tendsto_subseq
      fun n ↦ Metric.mem_closedBall.mpr ((dist_zero_right _).trans_le (hD_comp_bdd (ψ (φ₁ n))).2.1)
    obtain ⟨Γs, _, φ₃, hφ₃, hΓ3⟩ := (isCompact_closedBall (0 : SymMatrix p) B).tendsto_subseq
      fun n ↦ Metric.mem_closedBall.mpr
        ((dist_zero_right _).trans_le (hD_comp_bdd (ψ (φ₁ (φ₂ n)))).2.2.1)
    obtain ⟨Λs, _, φ₄, hφ₄, hΛ_tend⟩ :=
      (isCompact_closedBall (0 : Matrix (Fin p) (Fin p) ℝ) B).tendsto_subseq fun n ↦
        Metric.mem_closedBall.mpr
          ((dist_zero_right _).trans_le (hD_comp_bdd (ψ (φ₁ (φ₂ (φ₃ n))))).2.2.2)
    let φ := φ₁ ∘ φ₂ ∘ φ₃ ∘ φ₄
    have hsub_mono : StrictMono (ψ ∘ φ) := hψ_mono.comp (hφ₁.comp (hφ₂.comp (hφ₃.comp hφ₄)))
    set X_DStar := mkDual Ys Ωs Γs Λs
    have hY_tend : Tendsto (fun n ↦ dualY (X_D (ψ (φ n) + 1))) atTop (𝓝 (dualY X_DStar)) := by
      rw [dualY_mkDual]
      exact (hY1.comp (hφ₂.comp (hφ₃.comp hφ₄)).tendsto_atTop).congr fun _ ↦ rfl
    have hΩ_tend :
        Tendsto (fun n ↦ dualOmega (X_D (ψ (φ n) + 1))) atTop (𝓝 (dualOmega X_DStar)) := by
      rw [dualOmega_mkDual]; exact (hΩ2.comp (hφ₃.comp hφ₄).tendsto_atTop).congr fun _ ↦ rfl
    have hΓ_tend :
        Tendsto (fun n ↦ dualGamma (X_D (ψ (φ n) + 1))) atTop (𝓝 (dualGamma X_DStar)) := by
      rw [dualGamma_mkDual]; exact (hΓ3.comp hφ₄.tendsto_atTop).congr fun _ ↦ rfl
    have hΛ_t :
        Tendsto (fun n ↦ dualLambda (X_D (ψ (φ n) + 1))) atTop (𝓝 (dualLambda X_DStar)) := by
      rw [dualLambda_mkDual]; exact hΛ_tend.congr fun _ ↦ rfl
    have hr_sub : Tendsto (fun n ↦ r (ψ (φ n))) atTop (𝓝 0) := hr_zero.comp hsub_mono.tendsto_atTop
    have hlin1 : S - dualOmega X_DStar + dualY X_DStar = 0 := by
      have h0 : Tendsto (fun n ↦ S - dualOmega (X_D (ψ (φ n) + 1)) + dualY (X_D (ψ (φ n) + 1)))
          atTop (𝓝 0) := by
        have h := (continuous_primalTheta.continuousAt.tendsto.comp hr_sub).congr
          fun n ↦ primalTheta_almDualResidual S (X_D (ψ (φ n) + 1))
        rwa [show primalTheta (0 : PrimalSpace p) = 0 by rw [primalTheta_def]; rfl] at h
      exact tendsto_nhds_unique ((tendsto_const_nhds.sub hΩ_tend).add hY_tend) h0
    have hlin2 : dualGamma X_DStar - dualY X_DStar = 0 := by
      have h0 : Tendsto (fun n ↦ dualGamma (X_D (ψ (φ n) + 1)) - dualY (X_D (ψ (φ n) + 1)))
          atTop (𝓝 0) := by
        have h := (continuous_primalZ.continuousAt.tendsto.comp hr_sub).congr
          fun n ↦ primalZ_almDualResidual S (X_D (ψ (φ n) + 1))
        rwa [show primalZ (0 : PrimalSpace p) = 0 by rw [primalZ_def]; rfl] at h
      exact tendsto_nhds_unique (hΓ_tend.sub hY_tend) h0
    have hlin3 : dualLambda X_DStar - symSumAdjCLM p (dualY X_DStar) = 0 := by
      have h0 : Tendsto (fun n ↦ dualLambda (X_D (ψ (φ n) + 1)) -
          symSumAdjCLM p (dualY (X_D (ψ (φ n) + 1)))) atTop (𝓝 0) := by
        have h := (continuous_primalV.continuousAt.tendsto.comp hr_sub).congr
          fun n ↦ primalV_almDualResidual S (X_D (ψ (φ n) + 1))
        rwa [show primalV (0 : PrimalSpace p) = 0 by rw [primalV_def]; rfl] at h
      exact tendsto_nhds_unique
        (hΛ_t.sub ((symSumAdjCLM p).continuous.continuousAt.tendsto.comp hY_tend)) h0
    have hΓStar0 : glConjugate lam₁ (dualGamma X_DStar) = 0 :=
      glConjugate_eq_zero_of_ne_top <| ne_of_lt <|
        (isCompact_dom_glConjugate h₁).isClosed.mem_of_tendsto hΓ_tend
          (Eventually.of_forall fun n ↦ by
            change glConjugate lam₁ _ < ⊤; rw [(hDk_props (ψ (φ n))).2.1]; exact EReal.zero_lt_top)
    have hΛStar0 : hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ (dualLambda X_DStar) = 0 :=
      hubGroupConjugate_eq_zero_of_ne_top <| ne_of_lt <|
        (isCompact_dom_hubGroupConjugate h₂ h₃ h₄ h₅).isClosed.mem_of_tendsto hΛ_t
          (Eventually.of_forall fun n ↦ by
            change hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ _ < ⊤
            rw [(hDk_props (ψ (φ n))).2.2.1]; exact EReal.zero_lt_top)
    have htail_zero : Tendsto (fun n ↦ ε (ψ (φ n)) ^ 2 / (2 * σ (ψ (φ n))) +
        ⟪X_P (ψ (φ n)), r (ψ (φ n))⟫_ℝ) atTop (𝓝 0) := by
      have hg : Tendsto (fun n ↦ ε (ψ (φ n)) ^ 2 / (2 * σ₀)) atTop (𝓝 0) := by
        have h :=
          ((hε_sum.tendsto_atTop_zero.comp hsub_mono.tendsto_atTop).pow 2).div_const (2 * σ₀)
        rwa [zero_pow two_ne_zero, zero_div] at h
      have hε0 : Tendsto (fun n ↦ ε (ψ (φ n)) ^ 2 / (2 * σ (ψ (φ n)))) atTop (𝓝 0) :=
        squeeze_zero (fun n ↦ div_nonneg (sq_nonneg _) (by linarith [hσ_pos (ψ (φ n))]))
          (fun n ↦ div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
            (by linarith [hσ_ge (ψ (φ n))])) hg
      have hin0 : Tendsto (fun n ↦ ⟪X_P (ψ (φ n)), r (ψ (φ n))⟫_ℝ) atTop (𝓝 0) := by
        have h := (hP_tend.comp hsub_mono.tendsto_atTop).inner (𝕜 := ℝ) hr_sub
        rwa [inner_zero_right] at h
      have hsum := hε0.add hin0; rwa [add_zero] at hsum
    have hlog_le : symNegLogDet (dualOmega X_DStar) ≤ ((-vStar + (p : ℝ) : ℝ) : EReal) := by
      have hfor : ∀ δ > (0 : ℝ), symNegLogDet (dualOmega X_DStar) ≤
          ((-vStar + (p : ℝ) + δ : ℝ) : EReal) := fun δ hδ ↦
        (lowerSemicontinuous_iff_isClosed_preimage.mp
            lowerSemicontinuous_symNegLogDet _).mem_of_tendsto
          hΩ_tend ((htail_zero.eventually (gt_mem_nhds hδ)).mono fun n hn ↦ by
            change symNegLogDet (dualOmega (X_D (ψ (φ n) + 1))) ≤ _
            rw [symNegLogDet_of_posDef (hDk_props (ψ (φ n))).1, EReal.coe_le_coe_iff]
            linarith [(hDk_props (ψ (φ n))).2.2.2])
      have hntop : symNegLogDet (dualOmega X_DStar) ≠ ⊤ := fun htop ↦ by
        have h1 := hfor 1 zero_lt_one; rw [htop] at h1; exact (EReal.coe_lt_top _).not_ge h1
      rw [← EReal.coe_toReal hntop (symNegLogDet_ne_bot _), EReal.coe_le_coe_iff]
      exact le_of_forall_pos_le_add fun δ hδ ↦ by
        have h := hfor δ hδ
        rwa [← EReal.coe_toReal hntop (symNegLogDet_ne_bot _), EReal.coe_le_coe_iff] at h
    have hΩStar_pd : (dualOmega X_DStar : Matrix (Fin p) (Fin p) ℝ).PosDef :=
      (symNegLogDet_lt_top_iff _).mp (lt_of_le_of_lt hlog_le (EReal.coe_lt_top _))
    have hStar_opt : IsDualOptimal S D lam₁ lam₂ lam₃ lam₄ lam₅ X_DStar := by
      refine (isDualOptimal_iff ..).mpr ⟨(mem_dualFeasibleSet_iff S X_DStar).mpr
        ⟨hlin1, hlin2, hlin3, hΩStar_pd.posSemidef⟩, isMinOn_iff.mpr fun X' hX' ↦ ?_⟩
      have hle_bar : dualMinObj D lam₁ lam₂ lam₃ lam₄ lam₅ (dualOmega X_DStar) (dualGamma X_DStar)
          (dualLambda X_DStar) ≤ ((-vStar : ℝ) : EReal) := by
        rw [dualMinObj_def, symNegLogDet_of_posDef hΩStar_pd, hΓStar0, hΛStar0, add_zero, add_zero,
          ← EReal.coe_natCast, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        rw [symNegLogDet_of_posDef hΩStar_pd, EReal.coe_le_coe_iff] at hlog_le; linarith
      exact hle_bar.trans (hD0_val ▸ isMinOn_iff.mp ((isDualOptimal_iff ..).mp hD0_opt).2 X' hX')
    have hEq_bar : X_DStar = X_D_bar := isDualOptimal_unique hslater hStar_opt hD0_opt
    have hdist0 : Tendsto (fun n ↦ dist (X_D (ψ (φ n) + 1)) X_D_bar) atTop (𝓝 0) := by
      rw [← hEq_bar]
      have hsq0 : Tendsto (fun n ↦ ‖X_D (ψ (φ n) + 1) - X_DStar‖ ^ 2) atTop (𝓝 0) := by
        have ht1 := ((hY_tend.sub (tendsto_const_nhds (x := dualY X_DStar))).norm.pow 2)
        have ht2 := ((hΩ_tend.sub (tendsto_const_nhds (x := dualOmega X_DStar))).norm.pow 2)
        have ht3 := ((hΓ_tend.sub (tendsto_const_nhds (x := dualGamma X_DStar))).norm.pow 2)
        have ht4 := ((hΛ_t.sub (tendsto_const_nhds (x := dualLambda X_DStar))).norm.pow 2)
        rw [sub_self, norm_zero, zero_pow two_ne_zero] at ht1 ht2 ht3 ht4
        have hsum := ((ht1.add ht2).add ht3).add ht4
        rw [add_zero, add_zero, add_zero] at hsum
        refine hsum.congr fun n ↦ ?_
        rw [norm_dualSpace_sq, dualY_sub, dualOmega_sub, dualGamma_sub, dualLambda_sub]
      have hrt := (Real.continuous_sqrt.continuousAt.tendsto.comp hsq0).congr
        fun n ↦ by rw [Function.comp_apply, Real.sqrt_sq (norm_nonneg _), ← dist_eq_norm]
      rwa [Real.sqrt_zero] at hrt
    obtain ⟨N, hN⟩ := (hdist0.eventually (gt_mem_nhds hδ₀_pos)).exists
    exact absurd (hψ_far (φ N)) (not_le.mpr hN)
  exact ⟨hP_bdd, hD_bdd, ⟨X_P_bar, (mem_zeroSet_dhglSubdiffOp_iff X_P_bar).mp hPbar_zero, hP_tend⟩,
    ⟨X_D_bar, hD0_opt, fun X_D' hX_D' ↦ isDualOptimal_unique hslater hX_D' hD0_opt,
      (tendsto_add_atTop_iff_nat 1).mp hD_succ_tend⟩⟩

/-- **Theorem 2(i)** under the implementable stopping criterion `(A')`. -/
theorem alm_global_convergence_of_stoppingA' {σ₀ : ℝ} (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂)
    (h₃ : 0 ≤ lam₃) (h₄ : 0 ≤ lam₄) (h₅ : 0 ≤ lam₅) (h₂₃ : 0 < lam₂ + lam₃)
    (h₄₅ : 0 < lam₄ + lam₅) (hslater : HasDualSlaterCQ S D lam₁ lam₂ lam₃ lam₄ lam₅)
    {σ ε : ℕ → ℝ} (hσ₀ : 0 < σ₀) (hσ_ge : ∀ k, σ₀ ≤ σ k) (hε_nn : ∀ k, 0 ≤ ε k)
    (hε_sum : Summable ε) {X_P : ℕ → PrimalSpace p} {X_D : ℕ → DualSpace p}
    (hupd : ∀ k, X_P (k + 1) = almPrimalUpdate S (σ k) (X_P k) (X_D (k + 1)))
    (hA' : ∀ k, almStoppingA' S D lam₁ lam₂ lam₃ lam₄ lam₅ (σ k) (ε k) (X_P k) (X_P (k + 1))
      (X_D (k + 1))) :
    Bornology.IsBounded (Set.range X_P) ∧ Bornology.IsBounded (Set.range X_D) ∧
      (∃ X_P_bar, IsPrimalOptimal S D lam₁ lam₂ lam₃ lam₄ lam₅ X_P_bar ∧
        Tendsto X_P atTop (𝓝 X_P_bar)) ∧
      (∃ X_D_bar, IsDualOptimal S D lam₁ lam₂ lam₃ lam₄ lam₅ X_D_bar ∧
        (∀ X_D', IsDualOptimal S D lam₁ lam₂ lam₃ lam₄ lam₅ X_D' → X_D' = X_D_bar) ∧
        Tendsto X_D atTop (𝓝 X_D_bar)) :=
  alm_global_convergence h₁ h₂ h₃ h₄ h₅ h₂₃ h₄₅ hslater hσ₀ hσ_ge hε_nn hε_sum hupd
    fun k ↦ almStoppingA_of_almStoppingA' h₁ h₂ h₃ h₄ h₅ (hσ₀.trans_le (hσ_ge k)) (hA' k)

/-- ALM linear/superlinear contraction factor
`ϱ_k = [(1 + δ_k) κ (κ² + σ_k²)^(-1/2) + δ_k] / (1 - δ_k)` from Theorem 2(ii). -/
def almContractionRate (κ σ_k δ_k : ℝ) : ℝ :=
  ((1 + δ_k) * κ / Real.sqrt (κ ^ 2 + σ_k ^ 2) + δ_k) / (1 - δ_k)

theorem almContractionRate_def (κ σ_k δ_k : ℝ) :
    almContractionRate κ σ_k δ_k =
      ((1 + δ_k) * κ / Real.sqrt (κ ^ 2 + σ_k ^ 2) + δ_k) / (1 - δ_k) := by rfl
theorem almContractionRate_eq_pPPAContractionRate (κ σ_k δ_k : ℝ) :
    almContractionRate κ σ_k δ_k = MonotoneOperator.pPPAContractionRate κ 1 σ_k δ_k := by
  rw [almContractionRate_def, MonotoneOperator.pPPAContractionRate_def, add_comm (κ ^ 2)]
  simp only [one_pow, mul_one]; ring
theorem tendsto_almContractionRate_nhds {κ σInf : ℝ} {σ δ : ℕ → ℝ} (hσInf : 0 < σInf)
    (hσ : Tendsto σ atTop (𝓝 σInf)) (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun k ↦ almContractionRate κ (σ k) (δ k)) atTop
      (𝓝 (κ / Real.sqrt (κ ^ 2 + σInf ^ 2))) := by
  simpa [almContractionRate_eq_pPPAContractionRate, add_comm (κ ^ 2)] using
    MonotoneOperator.tendsto_pPPAContractionRate_nhds (κ := κ) (lMax := 1) hσInf hσ hδ
theorem almContractionRate_limit_lt_one {κ σInf : ℝ} (hσInf : 0 < σInf) :
    κ / Real.sqrt (κ ^ 2 + σInf ^ 2) < 1 := by
  simpa [add_comm (κ ^ 2)] using
    MonotoneOperator.pPPAContractionRate_limit_lt_one (κ := κ) (lMax := 1) hσInf
theorem tendsto_almContractionRate_atTop {κ : ℝ} {σ δ : ℕ → ℝ}
    (hσ : Tendsto σ atTop atTop) (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun k ↦ almContractionRate κ (σ k) (δ k)) atTop (𝓝 0) := by
  simpa [almContractionRate_eq_pPPAContractionRate] using
    MonotoneOperator.tendsto_pPPAContractionRate_atTop (κ := κ) (lMax := 1) hσ hδ

/-- **Theorem 2(ii)** (linear and asymptotically superlinear convergence rate under `(A)` and
`(B)`): assuming the local error bound `dist(X_P, T_f⁻¹(0)) ≤ κ dist(0, T_f(X_P))` (for nonempty
`T_f(X_P)`) on `{X_P | dist(X_P, T_f⁻¹(0)) ≤ ρ}` and `dist(X_P^0, T_f⁻¹(0)) ≤ ρ - ∑ ε_k`, every
iteration contracts by `almContractionRate κ (σ k) (δ k)`. -/
theorem alm_superlinear_convergence {σ₀ ρ κ : ℝ} (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂) (h₃ : 0 ≤ lam₃)
    (h₄ : 0 ≤ lam₄) (h₅ : 0 ≤ lam₅) (h₂₃ : 0 < lam₂ + lam₃) (h₄₅ : 0 < lam₄ + lam₅)
    (hslater : HasDualSlaterCQ S D lam₁ lam₂ lam₃ lam₄ lam₅)
    {σ ε δ : ℕ → ℝ} (hσ₀ : 0 < σ₀) (hσ_ge : ∀ k, σ₀ ≤ σ k) (hε_nn : ∀ k, 0 ≤ ε k)
    (hε_sum : Summable ε) (hδ_nn : ∀ k, 0 ≤ δ k) (hδ_lt : ∀ k, δ k < 1) (hδ_sum : Summable δ)
    (hκ : 0 < κ)
    (herr : ∀ X_P : PrimalSpace p,
      Metric.infDist X_P (MonotoneOperator.zeroSet (dhglSubdiffOp S D lam₁ lam₂ lam₃ lam₄ lam₅)) ≤
        ρ →
      (dhglSubdiffOp S D lam₁ lam₂ lam₃ lam₄ lam₅ X_P).Nonempty →
      Metric.infDist X_P (MonotoneOperator.zeroSet (dhglSubdiffOp S D lam₁ lam₂ lam₃ lam₄ lam₅)) ≤
        κ * Metric.infDist 0 (dhglSubdiffOp S D lam₁ lam₂ lam₃ lam₄ lam₅ X_P))
    {X_P : ℕ → PrimalSpace p} {X_D : ℕ → DualSpace p}
    (hinit : Metric.infDist (X_P 0)
      (MonotoneOperator.zeroSet (dhglSubdiffOp S D lam₁ lam₂ lam₃ lam₄ lam₅)) ≤ ρ - ∑' k, ε k)
    (hupd : ∀ k, X_P (k + 1) = almPrimalUpdate S (σ k) (X_P k) (X_D (k + 1)))
    (hA : ∀ k, almStoppingA S D lam₁ lam₂ lam₃ lam₄ lam₅ (σ k) (ε k) (X_P k) (X_D (k + 1)))
    (hB : ∀ k, almStoppingB S D lam₁ lam₂ lam₃ lam₄ lam₅ (σ k) (δ k) (X_P k) (X_P (k + 1))
      (X_D (k + 1))) :
    (∀ k, Metric.infDist (X_P (k + 1))
        (MonotoneOperator.zeroSet (dhglSubdiffOp S D lam₁ lam₂ lam₃ lam₄ lam₅)) ≤
      almContractionRate κ (σ k) (δ k) *
        Metric.infDist (X_P k)
          (MonotoneOperator.zeroSet (dhglSubdiffOp S D lam₁ lam₂ lam₃ lam₄ lam₅))) ∧
    (∀ σInf : ℝ, 0 < σInf → Tendsto σ atTop (𝓝 σInf) →
      Tendsto (fun k ↦ almContractionRate κ (σ k) (δ k)) atTop
        (𝓝 (κ / Real.sqrt (κ ^ 2 + σInf ^ 2)))) ∧
    (Tendsto σ atTop atTop →
      Tendsto (fun k ↦ almContractionRate κ (σ k) (δ k)) atTop (𝓝 0)) := by
  have hσ_pos : ∀ k, 0 < σ k := fun k ↦ hσ₀.trans_le (hσ_ge k)
  obtain ⟨Θ0, Z0, V0, _, _, hkkt0⟩ :=
    exists_isDhglKKT_of_hasDualSlaterCQ h₁ h₂ h₃ h₄ h₅ h₂₃ h₄₅ hslater
  have hΛ_ne : (MonotoneOperator.zeroSet (dhglSubdiffOp S D lam₁ lam₂ lam₃ lam₄ lam₅)).Nonempty :=
    ⟨mkPrimal Θ0 Z0 V0,
      (mem_zeroSet_dhglSubdiffOp_iff _).mpr
        (isPrimalOptimal_and_isDualOptimal_of_isDhglKKT hkkt0).1⟩
  have hT := isMaximalMonotone_dhglSubdiffOp S D h₁ h₂ h₃ h₄ h₅
  have hM := MonotoneOperator.isMetricOperator_id (H := PrimalSpace p)
  have hA_ppa := alm_pppa_hyp_A h₁ h₂ h₃ h₄ h₅ hσ_pos hε_nn hupd hA
  have hB_ppa : ∀ k, MonotoneOperator.metricNorm (ContinuousLinearMap.id ℝ (PrimalSpace p))
      (X_P (k + 1) - MonotoneOperator.precondResolvent (ContinuousLinearMap.id ℝ (PrimalSpace p))
        (dhglSubdiffOp S D lam₁ lam₂ lam₃ lam₄ lam₅) (σ k) (X_P k)) ≤
      δ k * MonotoneOperator.metricNorm (ContinuousLinearMap.id ℝ (PrimalSpace p))
        (X_P (k + 1) - X_P k) := fun k ↦
    le_of_eq_of_le (metricNorm_id_eq _) <| le_of_le_of_eq (by
      rw [hupd k]
      exact norm_almPrimalUpdate_sub_resolvent_le_of_stoppingB h₁ h₂ h₃ h₄ h₅ (hσ_pos k)
        (hδ_nn k) (by simpa only [← hupd k] using hB k))
      (congrArg (δ k * ·) (metricNorm_id_eq _).symm)
  refine ⟨fun k ↦ ?_,
    fun σInf hσInf hσ_t ↦ tendsto_almContractionRate_nhds hσInf hσ_t hδ_sum.tendsto_atTop_zero,
    fun hσ_top ↦ tendsto_almContractionRate_atTop hσ_top hδ_sum.tendsto_atTop_zero⟩
  have hcontr := MonotoneOperator.pppa_linear_contraction_of_euc_subregular_ball hM hT hΛ_ne hσ_pos
    hκ le_rfl hε_nn hε_sum hA_ppa hδ_nn hδ_lt hB_ppa (fun w hw y hy ↦ by
      have hwρ : Metric.infDist w
          (MonotoneOperator.zeroSet (dhglSubdiffOp S D lam₁ lam₂ lam₃ lam₄ lam₅)) ≤ ρ :=
        (hw.trans_eq (congrArg ((∑' j, ε j) + ·)
          (primalSpace_metricInfDist_eq hΛ_ne (X_P 0)))).trans (by linarith [hinit])
      exact (herr w hwρ ⟨y, hy⟩).trans (mul_le_mul_of_nonneg_left
        ((Metric.infDist_le_dist_of_mem hy).trans_eq (by rw [dist_zero_left])) hκ.le)) k
  exact le_of_eq_of_le (primalSpace_metricInfDist_eq hΛ_ne _).symm <|
    hcontr.trans_eq (congrArg₂ (· * ·) (almContractionRate_eq_pPPAContractionRate ..).symm
      (primalSpace_metricInfDist_eq hΛ_ne _))

/-- **Theorem 2(ii)** under the implementable stopping criteria `(A')` and `(B')`. -/
theorem alm_superlinear_convergence_of_stopping' {σ₀ ρ κ : ℝ} (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂)
    (h₃ : 0 ≤ lam₃) (h₄ : 0 ≤ lam₄) (h₅ : 0 ≤ lam₅) (h₂₃ : 0 < lam₂ + lam₃)
    (h₄₅ : 0 < lam₄ + lam₅) (hslater : HasDualSlaterCQ S D lam₁ lam₂ lam₃ lam₄ lam₅)
    {σ ε δ : ℕ → ℝ} (hσ₀ : 0 < σ₀) (hσ_ge : ∀ k, σ₀ ≤ σ k) (hε_nn : ∀ k, 0 ≤ ε k)
    (hε_sum : Summable ε) (hδ_nn : ∀ k, 0 ≤ δ k) (hδ_lt : ∀ k, δ k < 1) (hδ_sum : Summable δ)
    (hκ : 0 < κ)
    (herr : ∀ X_P : PrimalSpace p,
      Metric.infDist X_P (MonotoneOperator.zeroSet (dhglSubdiffOp S D lam₁ lam₂ lam₃ lam₄ lam₅)) ≤
        ρ →
      (dhglSubdiffOp S D lam₁ lam₂ lam₃ lam₄ lam₅ X_P).Nonempty →
      Metric.infDist X_P (MonotoneOperator.zeroSet (dhglSubdiffOp S D lam₁ lam₂ lam₃ lam₄ lam₅)) ≤
        κ * Metric.infDist 0 (dhglSubdiffOp S D lam₁ lam₂ lam₃ lam₄ lam₅ X_P))
    {X_P : ℕ → PrimalSpace p} {X_D : ℕ → DualSpace p}
    (hinit : Metric.infDist (X_P 0)
      (MonotoneOperator.zeroSet (dhglSubdiffOp S D lam₁ lam₂ lam₃ lam₄ lam₅)) ≤ ρ - ∑' k, ε k)
    (hupd : ∀ k, X_P (k + 1) = almPrimalUpdate S (σ k) (X_P k) (X_D (k + 1)))
    (hA' : ∀ k, almStoppingA' S D lam₁ lam₂ lam₃ lam₄ lam₅ (σ k) (ε k) (X_P k) (X_P (k + 1))
      (X_D (k + 1)))
    (hB' : ∀ k, almStoppingB' S D lam₁ lam₂ lam₃ lam₄ lam₅ (σ k) (δ k) (X_P k) (X_P (k + 1))
      (X_D (k + 1))) :
    (∀ k, Metric.infDist (X_P (k + 1))
        (MonotoneOperator.zeroSet (dhglSubdiffOp S D lam₁ lam₂ lam₃ lam₄ lam₅)) ≤
      almContractionRate κ (σ k) (δ k) *
        Metric.infDist (X_P k)
          (MonotoneOperator.zeroSet (dhglSubdiffOp S D lam₁ lam₂ lam₃ lam₄ lam₅))) ∧
    (∀ σInf : ℝ, 0 < σInf → Tendsto σ atTop (𝓝 σInf) →
      Tendsto (fun k ↦ almContractionRate κ (σ k) (δ k)) atTop
        (𝓝 (κ / Real.sqrt (κ ^ 2 + σInf ^ 2)))) ∧
    (Tendsto σ atTop atTop →
      Tendsto (fun k ↦ almContractionRate κ (σ k) (δ k)) atTop (𝓝 0)) :=
  alm_superlinear_convergence h₁ h₂ h₃ h₄ h₅ h₂₃ h₄₅ hslater hσ₀ hσ_ge hε_nn hε_sum hδ_nn hδ_lt
    hδ_sum hκ herr hinit hupd
    (fun k ↦ almStoppingA_of_almStoppingA' h₁ h₂ h₃ h₄ h₅ (hσ₀.trans_le (hσ_ge k)) (hA' k))
    (fun k ↦ almStoppingB_of_almStoppingB' h₁ h₂ h₃ h₄ h₅ (hσ₀.trans_le (hσ_ge k)) (hB' k))

end Theorem2
end

/-! ### Errata Witness: Theorem 2(i) Requires Solution-Set Nonemptiness / Slater CQ -/

private def sym1 (x : ℝ) : SymMatrix 1 := x • symOne 1
private def mat1 (x : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ x
private lemma coe_sym1 (x : ℝ) :
    ((sym1 x : SymMatrix 1) : Matrix (Fin 1) (Fin 1) ℝ) = mat1 x := by
  ext i j; fin_cases i; fin_cases j; simp [sym1, mat1]
private lemma posDef_sym1 {x : ℝ} (hx : 0 < x) :
    ((sym1 x : SymMatrix 1) : Matrix (Fin 1) (Fin 1) ℝ).PosDef := by
  rw [coe_sym1, show mat1 x = Matrix.diagonal (fun _ : Fin 1 ↦ x) by
    ext i j; fin_cases i; fin_cases j; simp [mat1]]
  exact Matrix.PosDef.diagonal fun _ ↦ hx
private lemma det_sym1 (x : ℝ) : ((sym1 x : SymMatrix 1) : Matrix (Fin 1) (Fin 1) ℝ).det = x := by
  rw [coe_sym1]; simp [mat1]
private lemma inner_sym1 (x y : ℝ) : ⟪sym1 x, sym1 y⟫_ℝ = x * y := by
  rw [← coe_inner_symMatrix, coe_sym1, coe_sym1, inner_matrix_apply]; simp [mat1]
private lemma inner_mat1 (x y : ℝ) : ⟪mat1 x, mat1 y⟫_ℝ = x * y := by
  rw [inner_matrix_apply]; simp [mat1]
private lemma glPenalty_fin1 (lam₁ : ℝ) (Z : SymMatrix 1) : glPenalty lam₁ Z = 0 := by
  rw [glPenalty_def, show offDiagMatrix (Z : Matrix (Fin 1) (Fin 1) ℝ) = 0 by
    ext i j; fin_cases i; fin_cases j; simp]; simp
private lemma hubGroupPenalty_fin1 (D : Finset (Fin 1)) (lam₂ lam₃ lam₄ lam₅ : ℝ)
    (V : Matrix (Fin 1) (Fin 1) ℝ) : hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ V = 0 := by
  rw [hubGroupPenalty_def, psiPenalty_def, phiPenalty_def]
  have hcol (j : Fin 1) : offDiagColCLM j V = 0 := by ext i; fin_cases i; fin_cases j; simp
  simp [hcol]

/-- Counterexample witness showing Theorem 2(i) requires solution-set nonemptiness / Slater CQ:
for `p = 1`, `S = 0`, `lam₁ = ... = lam₅ = 1`, and `σ_k = 2^k`, exact Algorithm 2 iterates
(`ε_k = 0`, satisfying `(A')` at every step) exist with `Θ^k → +∞`, so `{X_P^k}` is unbounded
and diverges. -/
theorem alm_theorem2_unbounded_without_cq :
    ¬ HasDualSlaterCQ (0 : SymMatrix 1) ∅ 1 1 1 1 1 ∧
    ∃ (X_P : ℕ → PrimalSpace 1) (X_D : ℕ → DualSpace 1),
      (∀ k, X_P (k + 1) = almPrimalUpdate (0 : SymMatrix 1) ((2 : ℝ) ^ k) (X_P k) (X_D (k + 1))) ∧
      (∀ k, almStoppingA' (0 : SymMatrix 1) ∅ 1 1 1 1 1 ((2 : ℝ) ^ k) 0 (X_P k) (X_P (k + 1))
        (X_D (k + 1))) ∧
      ¬ Bornology.IsBounded (Set.range X_P) ∧
      ¬ ∃ X_P_bar, Tendsto X_P atTop (𝓝 X_P_bar) := by
  have hno_cq : ¬ HasDualSlaterCQ (0 : SymMatrix 1) ∅ 1 1 1 1 1 := fun h ↦ by
    obtain ⟨X, hΩ_pd, hX_feas, hQ_lt, _⟩ := (hasDualSlaterCQ_iff ..).mp h
    have hΓ0 : ((dualGamma X : SymMatrix 1) : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = 0 := by
      classical rw [glConjugate_eq_ite 1] at hQ_lt; split_ifs at hQ_lt with hcond
      · exact hcond.1 0
      · exact absurd hQ_lt (lt_irrefl ⊤)
    have hY0 : dualY X = 0 := by
      rw [← dualGamma_eq_of_mem_dualFeasibleSet hX_feas]
      ext i j; fin_cases i; fin_cases j; exact hΓ0
    have hΩ0 : dualOmega X = 0 := by
      rw [dualOmega_eq_of_mem_dualFeasibleSet hX_feas, hY0, add_zero]
    have hpos := hΩ_pd.diag_pos (i := (0 : Fin 1))
    rw [hΩ0, ZeroMemClass.coe_zero, Matrix.zero_apply] at hpos; exact lt_irrefl 0 hpos
  let θ : ℕ → ℝ := Nat.rec 1 fun k prev ↦
    (prev + Real.sqrt (prev ^ 2 + (10 / 3 : ℝ) * (2 : ℝ) ^ k)) / 2
  have hθ_pos : ∀ k, 0 < θ k := fun k ↦ by
    induction k with
    | zero => norm_num [θ]
    | succ k ih =>
        change 0 < (θ k + Real.sqrt (θ k ^ 2 + (10 / 3 : ℝ) * (2 : ℝ) ^ k)) / 2
        linarith [Real.sqrt_pos.mpr (show 0 < θ k ^ 2 + (10 / 3 : ℝ) * (2 : ℝ) ^ k by positivity)]
  let y : ℕ → ℝ := fun k ↦ (θ (k + 1) - θ k) / (5 * (2 : ℝ) ^ k)
  have hy_pos : ∀ k, 0 < y k := fun k ↦ by
    have hgt : θ k < Real.sqrt (θ k ^ 2 + (10 / 3 : ℝ) * (2 : ℝ) ^ k) := by
      conv_lhs => rw [← Real.sqrt_sq (hθ_pos k).le]
      exact Real.sqrt_lt_sqrt (sq_nonneg _)
        (by linarith [show (0 : ℝ) < (10 / 3 : ℝ) * (2 : ℝ) ^ k by positivity])
    exact div_pos (by change 0 < (θ k + Real.sqrt _) / 2 - θ k; linarith) (by positivity)
  have hprod : ∀ k, 6 * y k * θ (k + 1) = 1 := fun k ↦ by
    have hσpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    set s := Real.sqrt (θ k ^ 2 + (10 / 3 : ℝ) * (2 : ℝ) ^ k)
    have hsq : s ^ 2 = θ k ^ 2 + (10 / 3 : ℝ) * (2 : ℝ) ^ k := Real.sq_sqrt (by positivity)
    change 6 * (((θ k + s) / 2 - θ k) / (5 * (2 : ℝ) ^ k)) * ((θ k + s) / 2) = 1
    field_simp [hσpos.ne']; nlinarith
  let z : ℕ → ℝ := Nat.rec 1 fun k prev ↦ prev + (2 : ℝ) ^ k * y k
  let v : ℕ → ℝ := Nat.rec 0 fun k prev ↦ prev + 2 * (2 : ℝ) ^ k * y k
  have hlin : ∀ k, θ k = z k + 2 * v k := fun k ↦ by
    induction k with
    | zero => norm_num [θ, z, v]
    | succ k ih =>
        have hstep : 5 * (2 : ℝ) ^ k * y k = θ (k + 1) - θ k := by
          dsimp only [y]; field_simp [(by positivity : (2 : ℝ) ^ k ≠ 0)]
        change θ (k + 1) = (z k + (2 : ℝ) ^ k * y k) + 2 * (v k + 2 * (2 : ℝ) ^ k * y k); linarith
  let X_P : ℕ → PrimalSpace 1 := fun k ↦ mkPrimal (sym1 (θ k)) (sym1 (z k)) (mat1 (v k))
  let X_D : ℕ → DualSpace 1 := fun k ↦ match k with
    | 0 => 0
    | k + 1 => mkDual (sym1 (y k)) (sym1 (6 * y k)) 0 0
  have hupd : ∀ k, X_P (k + 1) = almPrimalUpdate (0 : SymMatrix 1) ((2 : ℝ) ^ k) (X_P k)
      (X_D (k + 1)) := fun k ↦ by
    have hstep : 5 * (2 : ℝ) ^ k * y k = θ (k + 1) - θ k := by
      dsimp only [y]; field_simp [(by positivity : (2 : ℝ) ^ k ≠ 0)]
    refine primalSpace_ext ?_ ?_ ?_
    · ext i j; fin_cases i; fin_cases j; simp [X_P, X_D, coe_sym1, mat1]; linarith
    · ext i j; fin_cases i; fin_cases j; simp [X_P, X_D, coe_sym1, mat1, z]
    · ext i j; fin_cases i; fin_cases j; simp [X_P, X_D, coe_sym1, mat1, v]; ring
  have hA' : ∀ k, almStoppingA' (0 : SymMatrix 1) ∅ 1 1 1 1 1 ((2 : ℝ) ^ k) 0 (X_P k)
      (X_P (k + 1)) (X_D (k + 1)) := fun k ↦ by
    have hσpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hPlin : X_P (k + 1) ∈ primalLinearSet 1 := by
      rw [mem_primalLinearSet_iff]; ext i j; fin_cases i; fin_cases j
      simp [X_P, coe_sym1, mat1, hlin (k + 1)]; ring
    have hQ0 : glConjugate (p := 1) 1 (0 : SymMatrix 1) = 0 := by
      classical rw [glConjugate_eq_ite 1, ite_eq_left_iff.mpr fun h ↦ absurd
        ⟨fun _ ↦ rfl, fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩ h]
    have hR0 : hubGroupConjugate (p := 1) ∅ 1 1 1 1 (0 : Matrix (Fin 1) (Fin 1) ℝ) = 0 := by
      classical rw [hubGroupConjugate_eq_ite, ite_eq_left_iff.mpr fun h ↦ absurd
        (fun V ↦ by simp [hubGroupPenalty_fin1]) h]
    have hlog : Real.log (6 * y k) = -Real.log (θ (k + 1)) := by
      have h := congrArg Real.log (hprod k)
      rw [Real.log_mul (by linarith [hy_pos k]) (hθ_pos (k + 1)).ne', Real.log_one] at h; linarith
    have hlag_eq : dualLagrangian (0 : SymMatrix 1) ∅ 1 1 1 1 1 (dualY (X_D (k + 1)))
        (dualOmega (X_D (k + 1))) (dualGamma (X_D (k + 1))) (dualLambda (X_D (k + 1)))
        (primalTheta (X_P (k + 1))) (primalZ (X_P (k + 1))) (primalV (X_P (k + 1))) =
        -(primalExtObj (0 : SymMatrix 1) ∅ 1 1 1 1 1 (X_P (k + 1))) := by
      rw [primalExtObj_of_mem hPlin, primalObj_def, dualLagrangian_def, dualMinObj_def]
      simp only [X_P, X_D, primalTheta_mkPrimal, primalZ_mkPrimal, primalV_mkPrimal, dualY_mkDual,
        dualOmega_mkDual, dualGamma_mkDual, dualLambda_mkDual, symNegLogDet_of_posDef
          (posDef_sym1 (hθ_pos (k + 1))),
        symNegLogDet_of_posDef (posDef_sym1 (show 0 < 6 * y k by linarith [hy_pos k])),
        det_sym1, glPenalty_fin1, hubGroupPenalty_fin1, hQ0, hR0, inner_zero_left, add_zero,
        Nat.cast_one, zero_sub]
      rw [← EReal.coe_one, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_neg,
        EReal.coe_eq_coe_iff]
      have h1 : ⟪sym1 (θ (k + 1)), -sym1 (6 * y k) + sym1 (y k)⟫_ℝ = -(5 * y k * θ (k + 1)) := by
        rw [inner_add_right, inner_neg_right, inner_sym1, inner_sym1]; ring
      have h2 : ⟪sym1 (z (k + 1)), -sym1 (y k)⟫_ℝ = -(z (k + 1) * y k) := by
        rw [inner_neg_right, inner_sym1]
      have h3 : ⟪mat1 (v (k + 1)), -symSumAdjCLM 1 (sym1 (y k))⟫_ℝ = -(2 * v (k + 1) * y k) := by
        rw [inner_neg_right, symSumAdjCLM_apply, coe_sym1,
          show (2 : ℝ) • mat1 (y k) = mat1 (2 * y k) by
            ext i j; fin_cases i; fin_cases j; simp [mat1], inner_mat1]; ring
      have hmul : (z (k + 1) + 2 * v (k + 1)) * y k = θ (k + 1) * y k := by rw [← hlin (k + 1)]
      rw [h1, h2, h3]; linarith [hprod k, hlog, hmul]
    have hf_eq_g : almDualSubObj (0 : SymMatrix 1) ∅ 1 1 1 1 1 ((2 : ℝ) ^ k) (X_P k) (X_D (k + 1)) =
        almPrimalSubObj (0 : SymMatrix 1) ∅ 1 1 1 1 1 ((2 : ℝ) ^ k) (X_P k) (X_P (k + 1)) := by
      have hsq := dualLagrangian_sub_quad_eq_almDualSubObj_sub_quad (S := (0 : SymMatrix 1))
        (D := ∅)
        (lam₁ := 1) (lam₂ := 1) (lam₃ := 1) (lam₄ := 1) (lam₅ := 1) hσpos (X_P k) (X_P (k + 1))
        (X_D (k + 1))
      rw [← hupd k, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, EReal.coe_zero, sub_zero,
        hlag_eq, ← almPrimalSubObj_def] at hsq
      exact hsq.symm
    have hg_fin : almPrimalSubObj (0 : SymMatrix 1) ∅ 1 1 1 1 1 ((2 : ℝ) ^ k) (X_P k)
        (X_P (k + 1)) = ((Real.log (θ (k + 1)) -
          (1 / (2 * (2 : ℝ) ^ k)) * ‖X_P (k + 1) - X_P k‖ ^ 2 : ℝ) : EReal) := by
      rw [almPrimalSubObj_def, primalExtObj_of_mem hPlin, primalObj_def]
      simp only [X_P, primalTheta_mkPrimal, primalZ_mkPrimal, primalV_mkPrimal,
        symNegLogDet_of_posDef (posDef_sym1 (hθ_pos (k + 1))), det_sym1, glPenalty_fin1,
        hubGroupPenalty_fin1, inner_zero_left, add_zero]
      rw [← EReal.coe_add, ← EReal.coe_neg, ← EReal.coe_sub, EReal.coe_eq_coe_iff]; ring
    rw [almStoppingA'_iff, hf_eq_g, hg_fin, ← EReal.coe_sub, sub_self, EReal.coe_le_coe_iff]
    norm_num
  have hunbdd : ¬ Bornology.IsBounded (Set.range X_P) := fun hbdd ↦ by
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hbdd
    obtain ⟨N, hN⟩ := exists_nat_gt (max 0 M ^ 2 * 2)
    have hθ_ge : Real.sqrt ((10 / 3 : ℝ) * (2 : ℝ) ^ N) / 2 ≤ θ (N + 1) := by
      change Real.sqrt ((10 / 3 : ℝ) * (2 : ℝ) ^ N) / 2 ≤
        (θ N + Real.sqrt (θ N ^ 2 + (10 / 3 : ℝ) * (2 : ℝ) ^ N)) / 2
      linarith [hθ_pos N, Real.sqrt_le_sqrt (show (10 / 3 : ℝ) * (2 : ℝ) ^ N ≤
        θ N ^ 2 + (10 / 3 : ℝ) * (2 : ℝ) ^ N by linarith [sq_nonneg (θ N)])]
    have hθ_sq : (5 / 6 : ℝ) * (2 : ℝ) ^ N ≤ θ (N + 1) ^ 2 := by
      have h1 := (sq_le_sq₀ (by positivity) (hθ_pos (N + 1)).le).mpr hθ_ge
      rw [div_pow, Real.sq_sqrt (by positivity)] at h1; linarith
    have hn : ‖X_P (N + 1)‖ ^ 2 = θ (N + 1) ^ 2 + ‖sym1 (z (N + 1))‖ ^ 2 +
        ‖mat1 (v (N + 1))‖ ^ 2 := by
      rw [norm_primalSpace_sq]; simp only [X_P, primalTheta_mkPrimal, primalZ_mkPrimal,
        primalV_mkPrimal, ← real_inner_self_eq_norm_sq (sym1 (θ (N + 1))), inner_sym1, ← sq]
    have h2N : (N : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
    have hleM : ‖X_P (N + 1)‖ ^ 2 ≤ max 0 M ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (le_max_left 0 M)).mpr
        ((hM _ (mem_range_self (N + 1))).trans (le_max_right 0 M))
    nlinarith [sq_nonneg ‖sym1 (z (N + 1))‖, sq_nonneg ‖mat1 (v (N + 1))‖]
  exact ⟨hno_cq, X_P, X_D, hupd, hA', hunbdd,
    fun ⟨_, h⟩ ↦ hunbdd (isBounded_range_of_tendsto h)⟩

end Papers.arxiv_2308_08852
