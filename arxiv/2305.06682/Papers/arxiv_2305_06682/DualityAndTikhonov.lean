module

public import Mathlib.Analysis.Convex.Strong
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Papers.arxiv_2305_06682.Defs

/-!
# Duality Equivalences, Qualification Conditions, Strong Convexity, and Tikhonov Rates

This module formalizes the saddle-point, qualification, strong-convexity, and Tikhonov
regularization path theorems of Apidopoulos, Molinari, Rosasco, and Villa (`arXiv:2305.06682`,
Sections 3.1–3.5 and Appendix A.1).

## Main declarations

- **KKT, saddle-point & qualification equivalences**:
  `Papers.arxiv_2305_06682.isPrimalDualSol_implies_isMin`,
  `Papers.arxiv_2305_06682.isPrimalDualSol_of_dualMin_of_chainRule`,
  `Papers.arxiv_2305_06682.isPrimalDualSol_of_primalMin_of_continuousAt`,
  `Papers.arxiv_2305_06682.mem_neg_subdifferential_inexactDual_iff`,
  `Papers.arxiv_2305_06682.isPrimalDualSol_iff_saddlePoint`,
  `Papers.arxiv_2305_06682.bregmanDiv_eq_lagrangian_gap`,
  `Papers.arxiv_2305_06682.isPrimalMin_of_bregmanDiv_eq_zero`.
- **Strong convexity bound**:
  `Papers.arxiv_2305_06682.bregmanDiv_ge_of_strongConvexOn`.
- **Tikhonov regularization rates (Theorem 3.2)**:
  `Papers.arxiv_2305_06682.isTikhonovPath_iff_coupled`,
  `Papers.arxiv_2305_06682.tikhonov_interpolated_bound`,
  `Papers.arxiv_2305_06682.tikhonov_rates`,
  `Papers.arxiv_2305_06682.tikhonov_optimal_parameter`.

## Source correspondence

Read against `RegDF.tex` (`arXiv:2305.06682`, Section 3 & Appendix):
- `\label{discass}` (lines 281–297): `isPrimalDualSol_implies_isMin`,
  `isPrimalDualSol_of_dualMin_of_chainRule`, `isPrimalDualSol_of_primalMin_of_continuousAt`.
- `\eqref{dualflow}`–`\eqref{DGFP}` (lines 181–191): `mem_neg_subdifferential_inexactDual_iff`.
- `\eqref{saddlepoint}` & `\eqref{lagrgap}` (lines 321–351): `isPrimalDualSol_iff_saddlePoint`,
  `bregmanDiv_eq_lagrangian_gap`, `isPrimalMin_of_bregmanDiv_eq_zero`.
- Section 3.4 (lines 361–363): `bregmanDiv_ge_of_strongConvexOn`.
- `\label{teotikh}` (`\eqref{DsymTikh}`, `\eqref{feasibilityTykh}`) & `\label{TYKgen}`:
  `isTikhonovPath_iff_coupled`, `tikhonov_interpolated_bound`, `tikhonov_rates`,
  `tikhonov_optimal_parameter`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2305_06682

section DualityAndSaddlePoint

universe u v

variable {H₁ : Type u} {H₂ : Type v}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Every primal–dual KKT solution `(xbar, ybar)` minimizes `J` over the affine feasible set
`{x | A x = f}` and globally minimizes the exact dual objective `exactDual J A f`. -/
theorem isPrimalDualSol_implies_isMin {J : H₁ → EReal} {A : H₁ →L[ℝ] H₂} {f : H₂}
    {xbar : H₁} {ybar : H₂} (hpd : IsPrimalDualSol J A f xbar ybar) :
    (∀ x : H₁, A x = f → J xbar ≤ J x) ∧
      (∀ y : H₂, exactDual J A f ybar ≤ exactDual J A f y) := by
  refine ⟨fun x hx ↦ ?_, fun y ↦ ?_⟩
  · have hsub := TauCeti.add_le_of_mem_subdifferential (innerₗ H₁) hpd.subgrad x
    have hzero : innerₗ H₁ (x - xbar) (-(ContinuousLinearMap.adjoint A ybar)) = 0 := by
      rw [innerₗ_apply_apply, inner_neg_right, ContinuousLinearMap.adjoint_inner_right,
        map_sub, hx, hpd.feasible, sub_self, inner_zero_left, neg_zero]
    rwa [hzero, EReal.coe_zero, add_zero] at hsub
  · have hconj := TauCeti.mem_subdifferential_fenchelConjugate_of_mem_subdifferential
      (innerₗ H₁) hpd.subgrad
    rw [flip_innerₗ] at hconj
    have hsub := TauCeti.add_le_of_mem_subdifferential (innerₗ H₁) hconj
      (-(ContinuousLinearMap.adjoint A y))
    have hlin :
        (innerₗ H₁ (-(ContinuousLinearMap.adjoint A y) -
          -(ContinuousLinearMap.adjoint A ybar)) xbar : EReal) =
        (⟪f, ybar⟫_ℝ : EReal) - (⟪f, y⟫_ℝ : EReal) := by
      rw [← EReal.coe_sub]
      congr 1
      rw [innerₗ_apply_apply, sub_neg_eq_add, add_comm, ← sub_eq_add_neg,
        ← map_sub, ContinuousLinearMap.adjoint_inner_left, hpd.feasible,
        inner_sub_left, real_inner_comm ybar f, real_inner_comm y f]
    rw [hlin, ← add_sub_assoc] at hsub
    have hne_bot :
        TauCeti.fenchelConjugate (innerₗ H₁) J (-(ContinuousLinearMap.adjoint A ybar)) ≠ ⊥ :=
      TauCeti.ne_bot_of_mem_subdifferential (innerₗ H₁) hconj
    have hne_top :
        TauCeti.fenchelConjugate (innerₗ H₁) J (-(ContinuousLinearMap.adjoint A ybar)) ≠ ⊤ :=
      TauCeti.ne_top_of_mem_subdifferential (innerₗ H₁) hconj
    have heq :
        TauCeti.fenchelConjugate (innerₗ H₁) J (-(ContinuousLinearMap.adjoint A ybar)) +
            (⟪f, ybar⟫_ℝ : EReal) - (⟪f, y⟫_ℝ : EReal) + (⟪f, y⟫_ℝ : EReal) =
          exactDual J A f ybar := by
      rw [exactDual_def]
      lift TauCeti.fenchelConjugate (innerₗ H₁) J (-(ContinuousLinearMap.adjoint A ybar)) to ℝ
        using ⟨hne_top, hne_bot⟩ with r
      simp only [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
      ring
    calc
      exactDual J A f ybar
          = TauCeti.fenchelConjugate (innerₗ H₁) J (-(ContinuousLinearMap.adjoint A ybar)) +
              (⟪f, ybar⟫_ℝ : EReal) - (⟪f, y⟫_ℝ : EReal) + (⟪f, y⟫_ℝ : EReal) := heq.symm
      _ ≤ TauCeti.fenchelConjugate (innerₗ H₁) J (-(ContinuousLinearMap.adjoint A y)) +
            (⟪f, y⟫_ℝ : EReal) := add_le_add_left hsub _
      _ = exactDual J A f y := rfl

/-- Under the dual chain rule `HasDualChainRule J A`, any dual minimizer `ybar` with finite
objective value lifts to a primal–dual KKT solution `(xbar, ybar)`. -/
theorem isPrimalDualSol_of_dualMin_of_chainRule {J : H₁ → EReal} (hJ : IsProperConvexLsc J)
    {A : H₁ →L[ℝ] H₂} {f : H₂} (hchain : HasDualChainRule J A) {ybar : H₂}
    (hmin : ∀ y : H₂, exactDual J A f ybar ≤ exactDual J A f y)
    (hy_bot : exactDual J A f ybar ≠ ⊥) (hy_top : exactDual J A f ybar ≠ ⊤) :
    ∃ xbar : H₁, IsPrimalDualSol J A f xbar ybar := by
  have hzero : (0 : H₂) ∈ TauCeti.subdifferential (innerₗ H₂) (exactDual J A f) ybar := by
    rw [TauCeti.mem_subdifferential_iff]
    refine ⟨hy_bot, hy_top, fun y ↦ ?_⟩
    simpa [exactDual_def] using hmin y
  have hshift :
      (0 : H₂) ∈ TauCeti.subdifferential (innerₗ H₂)
        (fun z ↦ TauCeti.fenchelConjugate (innerₗ H₁) J (-(ContinuousLinearMap.adjoint A z)) +
          (((innerₗ H₂ z f + 0 : ℝ) : EReal))) ybar := by
    have heq :
        (fun z ↦ TauCeti.fenchelConjugate (innerₗ H₁) J (-(ContinuousLinearMap.adjoint A z)) +
          (((innerₗ H₂ z f + 0 : ℝ) : EReal))) = exactDual J A f := by
      ext z
      simp [exactDual_def, innerₗ_apply_apply, real_inner_comm]
    rwa [heq]
  rw [TauCeti.mem_subdifferential_add_affine_iff (innerₗ H₂) f 0] at hshift
  simp only [zero_sub] at hshift
  rw [hchain ybar] at hshift
  rcases hshift with ⟨xbar, hxbar_conj, hAxbar⟩
  refine ⟨xbar, hJ.mem_subdifferential_conjugate_iff.1 hxbar_conj, ?_⟩
  exact neg_inj.1 hAxbar

/-- Under primal feasibility and local upper boundedness (continuity) of `J` at a feasible point
`x₀` with `A x₀ = f` in finite dimension, every primal minimizer `xbar` admits a dual multiplier
`ybar` forming a primal–dual KKT solution `(xbar, ybar)`. -/
theorem isPrimalDualSol_of_primalMin_of_continuousAt [FiniteDimensional ℝ H₁]
    {J : H₁ → EReal} (hJ : IsProperConvexLsc J)
    {A : H₁ →L[ℝ] H₂} {f : H₂} {xbar : H₁}
    (hfeas : A xbar = f) (hmin : ∀ x : H₁, A x = f → J xbar ≤ J x)
    (hxbar_top : J xbar ≠ ⊤)
    (hqual : ∃ x₀ : H₁, A x₀ = f ∧ J x₀ ≠ ⊤ ∧ ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, J w ≤ (M : EReal)) :
    ∃ ybar : H₂, IsPrimalDualSol J A f xbar ybar := by
  let ind : H₂ → EReal := TauCeti.erealIndicator ({f} : Set H₂)
  have hindA_conv : Convex ℝ {p : H₁ × ℝ | ind (A p.1) ≤ p.2} := by
    have hset : {p : H₁ × ℝ | ind (A p.1) ≤ p.2} =
        {p : H₁ × ℝ | TauCeti.erealIndicator ({x : H₁ | A x = f}) p.1 ≤ p.2} := by
      ext p
      by_cases h : A p.1 = f <;> simp [ind, TauCeti.erealIndicator_def, h]
    rw [hset, TauCeti.convex_epigraph_erealIndicator_iff]
    intro x hx y hy a b ha hb hab
    simp only [mem_ofPred_eq] at hx hy ⊢
    rw [map_add, map_smul, map_smul, hx, hy, ← add_smul, hab, one_smul]
  have hindA_bot : ∀ w : H₁, ind (A w) ≠ ⊥ := fun w ↦
    ((TauCeti.isProper_def ind).1 (TauCeti.isProper_erealIndicator_iff.2
      ⟨f, mem_singleton f⟩)).1 (A w)
  obtain ⟨x₀, hx₀_f, hx₀_top, M, hM⟩ := hqual
  have hzero : (0 : H₁) ∈ TauCeti.subdifferential (innerₗ H₁) ((fun z ↦ ind (A z)) + J) xbar := by
    rw [TauCeti.mem_subdifferential_iff]
    have hxbar_ind : ind (A xbar) = 0 := by simp [ind, hfeas]
    refine ⟨?_, ?_, fun x ↦ ?_⟩
    · simp only [Pi.add_apply, hxbar_ind, zero_add]
      exact hJ.ne_bot xbar
    · simp only [Pi.add_apply, hxbar_ind, zero_add]
      exact hxbar_top
    · simp only [Pi.add_apply, innerₗ_apply_apply, inner_zero_right, EReal.coe_zero, add_zero,
        hxbar_ind, zero_add]
      by_cases hx : A x = f
      · have hix : ind (A x) = 0 := by simp [ind, hx]
        rw [hix, zero_add]
        exact hmin x hx
      · have hix : ind (A x) = ⊤ := by simp [ind, hx]
        rw [hix, EReal.top_add_of_ne_bot (hJ.ne_bot x)]
        exact le_top
  have hsum := TauCeti.subdifferential_innerₗ_add_eq hindA_conv hJ.convex_epigraph
    hindA_bot hJ.ne_bot ⟨x₀, by simp [ind, hx₀_f], hx₀_top, M, hM⟩ xbar
  rw [hsum] at hzero
  rcases hzero with ⟨u, hu_ind, v, hv_J, huv⟩
  have hu_orth : u ∈ A.ker.orthogonal := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    have hw0 : A w = 0 := hw
    have hsub1 := TauCeti.add_le_of_mem_subdifferential (innerₗ H₁) hu_ind (xbar + w)
    have hsub2 := TauCeti.add_le_of_mem_subdifferential (innerₗ H₁) hu_ind (xbar - w)
    have hxbar_ind : ind (A xbar) = 0 := by simp [ind, hfeas]
    have hplus_ind : ind (A (xbar + w)) = 0 := by simp [ind, map_add, hfeas, hw0]
    have hminus_ind : ind (A (xbar - w)) = 0 := by simp [ind, map_sub, hfeas, hw0]
    rw [hxbar_ind, hplus_ind, add_sub_cancel_left, innerₗ_apply_apply, zero_add,
      ← EReal.coe_zero, EReal.coe_le_coe_iff] at hsub1
    rw [hxbar_ind, hminus_ind, sub_sub_cancel_left, innerₗ_apply_apply, inner_neg_left,
      zero_add, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hsub2
    linarith
  set R := (ContinuousLinearMap.adjoint A).range
  rw [A.orthogonal_ker, R.isClosed_of_finiteDimensional.submodule_topologicalClosure_eq] at hu_orth
  rcases hu_orth with ⟨ybar, hybar_u⟩
  change ContinuousLinearMap.adjoint A ybar = u at hybar_u
  refine ⟨ybar, ?_, hfeas⟩
  have hv_eq : -(ContinuousLinearMap.adjoint A ybar) = v := by
    rw [hybar_u]
    exact (eq_neg_of_add_eq_zero_right huv).symm
  rwa [hv_eq]

/-- Under `HasDualChainRule J A`, the dual subgradient inclusion `-v ∈ ∂D_δ(y)` is equivalent to
the coupled primal–dual relation `∃ x ∈ ∂J⋆(-A* y), v = A x - f^δ`. -/
theorem mem_neg_subdifferential_inexactDual_iff {J : H₁ → EReal} {A : H₁ →L[ℝ] H₂}
    (hchain : HasDualChainRule J A) (fδ y v : H₂) :
    -v ∈ TauCeti.subdifferential (innerₗ H₂) (inexactDual J A fδ) y ↔
      ∃ x ∈ TauCeti.subdifferential (innerₗ H₁) (TauCeti.fenchelConjugate (innerₗ H₁) J)
        (-(ContinuousLinearMap.adjoint A y)), v = A x - fδ := by
  have heq :
      inexactDual J A fδ =
        fun z ↦ TauCeti.fenchelConjugate (innerₗ H₁) J (-(ContinuousLinearMap.adjoint A z)) +
          (((innerₗ H₂ z fδ + 0 : ℝ) : EReal)) := by
    ext z
    simp [inexactDual_def, innerₗ_apply_apply, real_inner_comm]
  rw [heq, TauCeti.mem_subdifferential_add_affine_iff (innerₗ H₂) fδ 0, hchain y]
  simp only [mem_image]
  constructor
  · rintro ⟨x, hx, hxv⟩
    refine ⟨x, hx, ?_⟩
    calc
      v = -(-v) := (neg_neg v).symm
      _ = -(fδ - A x) := by
        congr 1
        have h1 : -v = fδ + -A x := sub_eq_iff_eq_add'.1 hxv.symm
        simpa [sub_eq_add_neg] using h1
      _ = A x - fδ := neg_sub fδ (A x)
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x, hx, ?_⟩
    abel

/-- Saddle-point characterization of primal–dual KKT solutions: when `J xbar` is finite,
`IsPrimalDualSol J A f xbar ybar` holds if and only if `(xbar, ybar)` is a saddle point of
`lagrangian J A f`. -/
theorem isPrimalDualSol_iff_saddlePoint {J : H₁ → EReal} {A : H₁ →L[ℝ] H₂} {f : H₂}
    {xbar : H₁} {ybar : H₂} (hx_bot : J xbar ≠ ⊥) (hx_top : J xbar ≠ ⊤) :
    IsPrimalDualSol J A f xbar ybar ↔
      ∀ (x : H₁) (y : H₂),
        lagrangian J A f xbar y ≤ lagrangian J A f xbar ybar ∧
          lagrangian J A f xbar ybar ≤ lagrangian J A f x ybar := by
  constructor
  · intro hpd x y
    have hLbar : lagrangian J A f xbar ybar = J xbar := by
      simp [lagrangian_def, hpd.feasible]
    have hLy : lagrangian J A f xbar y = J xbar := by
      simp [lagrangian_def, hpd.feasible]
    refine ⟨by rw [hLy, hLbar], ?_⟩
    rw [hLbar, lagrangian_def]
    have hsub := TauCeti.add_le_of_mem_subdifferential (innerₗ H₁) hpd.subgrad x
    have hinner :
        innerₗ H₁ (x - xbar) (-(ContinuousLinearMap.adjoint A ybar)) =
          -⟪ybar, A x - f⟫_ℝ := by
      rw [innerₗ_apply_apply, inner_neg_right, ContinuousLinearMap.adjoint_inner_right,
        map_sub, hpd.feasible, real_inner_comm]
    rw [hinner, EReal.coe_neg] at hsub
    lift J xbar to ℝ using ⟨hx_top, hx_bot⟩ with rbar
    rcases eq_or_ne (J x) ⊤ with htop | htop
    · rw [htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
    · have hx_bot' : J x ≠ ⊥ :=
        TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ H₁) hpd.subgrad x
      lift J x to ℝ using ⟨htop, hx_bot'⟩ with rx
      simp only [← EReal.coe_neg, ← EReal.coe_add, EReal.coe_le_coe_iff] at hsub ⊢
      linarith
  · intro hsaddle
    have hfeas : A xbar = f := by
      by_contra hne
      have hpos : 0 < ‖A xbar - f‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hne))
      have h1 := (hsaddle xbar (ybar + (A xbar - f))).1
      simp only [lagrangian_def] at h1
      lift J xbar to ℝ using ⟨hx_top, hx_bot⟩ with r
      simp only [← EReal.coe_add, EReal.coe_le_coe_iff, inner_add_left,
        real_inner_self_eq_norm_sq] at h1
      linarith
    refine ⟨?_, hfeas⟩
    rw [TauCeti.mem_subdifferential_iff]
    refine ⟨hx_bot, hx_top, fun x ↦ ?_⟩
    have h2 := (hsaddle x ybar).2
    simp only [lagrangian_def, hfeas, sub_self, inner_zero_right, EReal.coe_zero, add_zero] at h2
    have hinner :
        innerₗ H₁ (x - xbar) (-(ContinuousLinearMap.adjoint A ybar)) =
          -⟪ybar, A x - f⟫_ℝ := by
      rw [innerₗ_apply_apply, inner_neg_right, ContinuousLinearMap.adjoint_inner_right,
        map_sub, hfeas, real_inner_comm]
    rw [hinner, EReal.coe_neg]
    lift J xbar to ℝ using ⟨hx_top, hx_bot⟩ with rbar
    rcases eq_or_ne (J x) ⊤ with htop | htop
    · rw [htop]
      exact le_top
    · have hx_bot' : J x ≠ ⊥ := by
        intro hb
        rw [hb, EReal.bot_add] at h2
        exact EReal.coe_ne_bot rbar (le_bot_iff.1 h2)
      lift J x to ℝ using ⟨htop, hx_bot'⟩ with rx
      simp only [← EReal.coe_neg, ← EReal.coe_add, EReal.coe_le_coe_iff] at h2 ⊢
      linarith

/-- The Lagrangian gap `L(x', ybar) - L(xbar, ybar)` coincides with the Bregman divergence
`bregmanDiv J (-A* ybar) x' xbar`. -/
theorem bregmanDiv_eq_lagrangian_gap {J : H₁ → EReal} {A : H₁ →L[ℝ] H₂} {f : H₂}
    {xbar x' : H₁} {ybar : H₂} (hfeas : A xbar = f)
    (hxbar_bot : J xbar ≠ ⊥) (hxbar_top : J xbar ≠ ⊤)
    (hx'_bot : J x' ≠ ⊥) (hx'_top : J x' ≠ ⊤) :
    ((bregmanDiv J (-(ContinuousLinearMap.adjoint A ybar)) x' xbar : ℝ) : EReal) =
      lagrangian J A f x' ybar - lagrangian J A f xbar ybar := by
  have hinner : ⟪-(ContinuousLinearMap.adjoint A ybar), x' - xbar⟫_ℝ = -⟪ybar, A x' - f⟫_ℝ := by
    rw [inner_neg_left, ContinuousLinearMap.adjoint_inner_left, map_sub, hfeas,
      real_inner_comm (A x' - f) ybar]
  rw [bregmanDiv_def, hinner, sub_neg_eq_add, lagrangian_def, lagrangian_def, hfeas, sub_self,
    inner_zero_right, EReal.coe_zero, add_zero]
  lift J xbar to ℝ using ⟨hxbar_top, hxbar_bot⟩ with rbar
  lift J x' to ℝ using ⟨hx'_top, hx'_bot⟩ with r'
  simp only [EReal.toReal_coe, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
  ring

/-- Combined optimality criterion: if `(xbar, ybar)` is a primal–dual KKT solution and `x'` is
feasible (`A x' = f`) with zero Lagrangian gap `D^{-A* ybar}(x', xbar) = 0`, then `x'` is a
primal minimizer of `J` on `{x | A x = f}`. -/
theorem isPrimalMin_of_bregmanDiv_eq_zero {J : H₁ → EReal} {A : H₁ →L[ℝ] H₂} {f : H₂}
    {xbar x' : H₁} {ybar : H₂} (hpd : IsPrimalDualSol J A f xbar ybar)
    (hfeas' : A x' = f) (hx'_bot : J x' ≠ ⊥) (hx'_top : J x' ≠ ⊤)
    (hgap : bregmanDiv J (-(ContinuousLinearMap.adjoint A ybar)) x' xbar = 0) :
    ∀ x : H₁, A x = f → J x' ≤ J x := by
  intro x hx
  have hmin_bar := (isPrimalDualSol_implies_isMin hpd).1 x hx
  have hxbar_bot : J xbar ≠ ⊥ :=
    TauCeti.ne_bot_of_mem_subdifferential (innerₗ H₁) hpd.subgrad
  have hxbar_top : J xbar ≠ ⊤ :=
    TauCeti.ne_top_of_mem_subdifferential (innerₗ H₁) hpd.subgrad
  have hinner : ⟪-(ContinuousLinearMap.adjoint A ybar), x' - xbar⟫_ℝ = 0 := by
    rw [inner_neg_left, ContinuousLinearMap.adjoint_inner_left, map_sub, hfeas', hpd.feasible,
      sub_self, inner_zero_right, neg_zero]
  rw [bregmanDiv_def, hinner, sub_zero, sub_eq_zero] at hgap
  have heq : J x' = J xbar := by
    rw [← EReal.coe_toReal hx'_top hx'_bot, ← EReal.coe_toReal hxbar_top hxbar_bot, hgap]
  rwa [heq]

end DualityAndSaddlePoint

section StrongConvexity

universe u

variable {H₁ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]

/-- When `z ↦ (J z).toReal` is `μ`-strongly convex on `univ` (with `J` finite everywhere), the
Bregman divergence satisfies `(μ / 2) * ‖x₁ - x₂‖ ^ 2 ≤ D_J^u(x₁, x₂)` for every `u ∈ ∂J(x₂)`. -/
theorem bregmanDiv_ge_of_strongConvexOn {J : H₁ → EReal} {μ : ℝ}
    (hJ_sc : StrongConvexOn univ μ (fun z ↦ (J z).toReal))
    (hJ_top : ∀ z : H₁, J z ≠ ⊤)
    {u x₁ x₂ : H₁} (hu : u ∈ TauCeti.subdifferential (innerₗ H₁) J x₂) :
    (μ / 2) * ‖x₁ - x₂‖ ^ 2 ≤ bregmanDiv J u x₁ x₂ := by
  have hslope : ∀ t ∈ Ioo (0 : ℝ) 1,
      (1 - t) * (μ / 2 * ‖x₁ - x₂‖ ^ 2) ≤ bregmanDiv J u x₁ x₂ := by
    intro t ht
    have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H₁) hu
      (hJ_top ((1 - t) • x₂ + t • x₁))
    have hsc := hJ_sc.2 (mem_univ x₂) (mem_univ x₁) (sub_nonneg.2 ht.2.le) ht.1.le
      (sub_add_cancel 1 t)
    have hdiff : ((1 - t) • x₂ + t • x₁) - x₂ = t • (x₁ - x₂) := by module
    rw [hdiff, innerₗ_apply_apply, inner_smul_left, RCLike.conj_to_real,
      real_inner_comm u (x₁ - x₂)] at hsub
    simp only [smul_eq_mul, norm_sub_rev x₂ x₁] at hsc
    have hlin : (J x₂).toReal + t * ⟪u, x₁ - x₂⟫_ℝ ≤
        (1 - t) * (J x₂).toReal + t * (J x₁).toReal - t * (1 - t) * (μ / 2 * ‖x₁ - x₂‖ ^ 2) := by
      linarith
    have hmul : t * ((1 - t) * (μ / 2 * ‖x₁ - x₂‖ ^ 2)) ≤
        t * ((J x₁).toReal - (J x₂).toReal - ⟪u, x₁ - x₂⟫_ℝ) := by
      linarith
    rw [bregmanDiv_def]
    exact le_of_mul_le_mul_left hmul ht.1
  have hlim : Tendsto (fun t : ℝ ↦ (1 - t) * (μ / 2 * ‖x₁ - x₂‖ ^ 2)) (𝓝[>] 0)
      (𝓝 ((1 - 0) * (μ / 2 * ‖x₁ - x₂‖ ^ 2))) :=
    (by fun_prop : Continuous _).continuousWithinAt
  have hle := le_of_tendsto hlim (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hslope)
  linarith

end StrongConvexity

section Tikhonov

universe u v

variable {H₁ : Type u} {H₂ : Type v}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Equivalent primal–dual formulation of the Tikhonov path: `IsTikhonovPath J A f^δ s u v` holds
if and only if `u ∈ ∂J⋆(-s A* v)` and `v = A u - f^δ`. -/
theorem isTikhonovPath_iff_coupled {J : H₁ → EReal} (hJ : IsProperConvexLsc J)
    {A : H₁ →L[ℝ] H₂} {fδ : H₂} {s : ℝ} (hs : 0 < s) (u : H₁) (v : H₂) :
    IsTikhonovPath J A fδ s u v ↔
      u ∈ TauCeti.subdifferential (innerₗ H₁) (TauCeti.fenchelConjugate (innerₗ H₁) J)
        (-(s • ContinuousLinearMap.adjoint A v)) ∧ v = A u - fδ := by
  constructor
  · intro h
    refine ⟨hJ.mem_subdifferential_conjugate_iff.2 ?_, h.residual_eq⟩
    rw [h.residual_eq]
    exact h.optimality
  · rintro ⟨hu, hv⟩
    refine ⟨hs, ?_, hv⟩
    rw [← hv]
    exact hJ.mem_subdifferential_conjugate_iff.1 hu

/-- Interpolated Tikhonov regularization bound (Appendix A.1): for any `η > 0` and `s > 0`,
`D^{-A* ybar}(u, xbar) + D^{-s A* v}(xbar, u) + (1 - η) s ‖A u - f‖^2 ≤
(1 / (4 η s)) (‖ybar‖ + s δ)^2`. -/
theorem tikhonov_interpolated_bound {J : H₁ → EReal} {A : H₁ →L[ℝ] H₂} {f fδ : H₂} {δ s η : ℝ}
    {xbar u : H₁} {ybar v : H₂}
    (hpd : IsPrimalDualSol J A f xbar ybar) (hnoise : NoiseBound f fδ δ)
    (htikh : IsTikhonovPath J A fδ s u v) (hη_pos : 0 < η) :
    bregmanDiv J (-(ContinuousLinearMap.adjoint A ybar)) u xbar +
        bregmanDiv J (-(s • ContinuousLinearMap.adjoint A v)) xbar u +
        (1 - η) * s * ‖A u - f‖ ^ 2 ≤
      (1 / (4 * η * s)) * (‖ybar‖ + s * δ) ^ 2 := by
  have hs := htikh.s_pos
  have hv_opt : -(s • ContinuousLinearMap.adjoint A v) ∈
      TauCeti.subdifferential (innerₗ H₁) J u := by
    rw [htikh.residual_eq]
    exact htikh.optimality
  have hsym := bregmanDiv_symmetrized J (-(s • ContinuousLinearMap.adjoint A v))
    (-(ContinuousLinearMap.adjoint A ybar)) u xbar
  have hinner_id :
      ⟪-(s • ContinuousLinearMap.adjoint A v) - -(ContinuousLinearMap.adjoint A ybar),
        u - xbar⟫_ℝ =
      -s * ‖A u - f‖ ^ 2 + ⟪s • (fδ - f) + ybar, A u - f⟫_ℝ := by
    rw [sub_neg_eq_add, add_comm, ← sub_eq_add_neg, inner_sub_left, inner_smul_left,
      RCLike.conj_to_real, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_left, map_sub, hpd.feasible, htikh.residual_eq]
    have hsplit : A u - fδ = (A u - f) - (fδ - f) := by abel
    rw [hsplit, inner_sub_left, real_inner_self_eq_norm_sq, inner_add_left,
      real_inner_smul_left]
    ring
  have hcs1 : ⟪s • (fδ - f) + ybar, A u - f⟫_ℝ ≤ ‖s • (fδ - f) + ybar‖ * ‖A u - f‖ :=
    real_inner_le_norm _ _
  have hnorm_tri : ‖s • (fδ - f) + ybar‖ ≤ s * δ + ‖ybar‖ := by
    calc
      ‖s • (fδ - f) + ybar‖ ≤ ‖s • (fδ - f)‖ + ‖ybar‖ := norm_add_le _ _
      _ = s * ‖fδ - f‖ + ‖ybar‖ := by rw [norm_smul, Real.norm_of_nonneg hs.le]
      _ ≤ s * δ + ‖ybar‖ := by gcongr; exact hnoise.bound
  have hcs2 : ⟪s • (fδ - f) + ybar, A u - f⟫_ℝ ≤ (s * δ + ‖ybar‖) * ‖A u - f‖ :=
    hcs1.trans (mul_le_mul_of_nonneg_right hnorm_tri (norm_nonneg _))
  have hyoung : (s * δ + ‖ybar‖) * ‖A u - f‖ ≤
      (1 / (4 * η * s)) * (‖ybar‖ + s * δ) ^ 2 + η * s * ‖A u - f‖ ^ 2 := by
    have hsq : 0 ≤ ((‖ybar‖ + s * δ) - 2 * η * s * ‖A u - f‖) ^ 2 := sq_nonneg _
    have hpos_den : 0 < 4 * η * s := by positivity
    rw [div_mul_eq_mul_div, one_mul, div_add', le_div_iff₀ hpos_den]
    · nlinarith
    · exact hpos_den.ne'
  linarith

/-- **Tikhonov regularization rates (Theorem 3.2)**: for `s > 0`,
1. `D^{-A* ybar}(u, xbar) + D^{-s A* v}(xbar, u) ≤ (1 / (4 s)) (‖ybar‖ + s δ)^2`, and
2. `‖A u - f‖ ≤ ‖ybar‖ / s + δ`. -/
theorem tikhonov_rates {J : H₁ → EReal} {A : H₁ →L[ℝ] H₂} {f fδ : H₂} {δ s : ℝ}
    {xbar u : H₁} {ybar v : H₂}
    (hpd : IsPrimalDualSol J A f xbar ybar) (hnoise : NoiseBound f fδ δ)
    (htikh : IsTikhonovPath J A fδ s u v) :
    (bregmanDiv J (-(ContinuousLinearMap.adjoint A ybar)) u xbar +
        bregmanDiv J (-(s • ContinuousLinearMap.adjoint A v)) xbar u ≤
      (1 / (4 * s)) * (‖ybar‖ + s * δ) ^ 2) ∧
    (‖A u - f‖ ≤ ‖ybar‖ / s + δ) := by
  have hs := htikh.s_pos
  refine ⟨?_, ?_⟩
  · have h1 := tikhonov_interpolated_bound hpd hnoise htikh zero_lt_one
    simpa using h1
  · have hhalf := tikhonov_interpolated_bound hpd hnoise htikh (by norm_num : (0 : ℝ) < 1 / 2)
    have hv_opt : -(s • ContinuousLinearMap.adjoint A v) ∈
        TauCeti.subdifferential (innerₗ H₁) J u := by
      rw [htikh.residual_eq]
      exact htikh.optimality
    have hu_top : J u ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H₁) hv_opt
    have hxbar_top : J xbar ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H₁) hpd.subgrad
    have hb1 : 0 ≤ bregmanDiv J (-(ContinuousLinearMap.adjoint A ybar)) u xbar :=
      bregmanDiv_nonneg hpd.subgrad hu_top
    have hb2 : 0 ≤ bregmanDiv J (-(s • ContinuousLinearMap.adjoint A v)) xbar u :=
      bregmanDiv_nonneg hv_opt hxbar_top
    have hsq : ‖A u - f‖ ^ 2 ≤ (‖ybar‖ / s + δ) ^ 2 := by
      have hlin : (1 - (1 / 2 : ℝ)) * s * ‖A u - f‖ ^ 2 ≤
          (1 / (4 * (1 / 2 : ℝ) * s)) * (‖ybar‖ + s * δ) ^ 2 := by linarith
      have hrhs : (1 / (4 * (1 / 2 : ℝ) * s)) * (‖ybar‖ + s * δ) ^ 2 =
          ((1 - (1 / 2 : ℝ)) * s) * (‖ybar‖ / s + δ) ^ 2 := by
        field_simp [hs.ne']
        ring
      rw [hrhs] at hlin
      exact le_of_mul_le_mul_left hlin (by positivity : 0 < (1 - (1 / 2 : ℝ)) * s)
    have hnonneg : 0 ≤ ‖ybar‖ / s + δ := by
      have := hnoise.nonneg
      positivity
    nlinarith [norm_nonneg (A u - f)]

/-- **Optimal Tikhonov parameter selection (Theorem 3.2)**: for `δ > 0`, `ybar ≠ 0`, and
`s* := ‖ybar‖ / δ`,
1. `D^{-A* ybar}(u, xbar) + D^{-s* A* v}(xbar, u) ≤ ‖ybar‖ δ`, and
2. `‖A u - f‖ ≤ 2 δ`. -/
theorem tikhonov_optimal_parameter {J : H₁ → EReal} {A : H₁ →L[ℝ] H₂} {f fδ : H₂} {δ : ℝ}
    {xbar u : H₁} {ybar v : H₂}
    (hpd : IsPrimalDualSol J A f xbar ybar) (hnoise : NoiseBound f fδ δ)
    (hδ : 0 < δ) (hybar : ybar ≠ 0)
    (htikh : IsTikhonovPath J A fδ (‖ybar‖ / δ) u v) :
    (bregmanDiv J (-(ContinuousLinearMap.adjoint A ybar)) u xbar +
        bregmanDiv J (-((‖ybar‖ / δ) • ContinuousLinearMap.adjoint A v)) xbar u ≤
      ‖ybar‖ * δ) ∧
    (‖A u - f‖ ≤ 2 * δ) := by
  obtain ⟨h1, h2⟩ := tikhonov_rates hpd hnoise htikh
  have hy_pos : 0 < ‖ybar‖ := norm_pos_iff.2 hybar
  refine ⟨?_, ?_⟩
  · have heq : (1 / (4 * (‖ybar‖ / δ))) * (‖ybar‖ + (‖ybar‖ / δ) * δ) ^ 2 = ‖ybar‖ * δ := by
      field_simp [hδ.ne', hy_pos.ne']
      ring
    rwa [heq] at h1
  · have heq : ‖ybar‖ / (‖ybar‖ / δ) + δ = 2 * δ := by
      field_simp [hδ.ne', hy_pos.ne']
      ring
    rwa [heq] at h2

end Tikhonov

end Papers.arxiv_2305_06682
