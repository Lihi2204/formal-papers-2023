module

public import PaperLib.Analysis.GradientFlow.HilbertBrezisFlow
public import Papers.arxiv_2305_06682.DualityAndTikhonov
public import Papers.arxiv_2305_06682.EnergyDissipation

/-!
# Existence and Measurable Primal Selection for Dual Subgradient Flow (Proposition 4.1)

This module establishes global existence and uniqueness of the coupled primal–dual subgradient
flow `(x(t), y(t))` of Apidopoulos, Molinari, Rosasco, and Villa (`arXiv:2305.06682`,
Proposition 4.1):

- In full real Hilbert-space generality (`H₁`, `H₂`) with zero coercivity assumption,
  `IsProperConvexLsc.inexactDual_isProper_convex_lsc` and `proposition_4_1_dualSubgradientFlow`
  apply Brezis's maximal-monotone generation theorem
  (`GradientFlow.existsUnique_brezis_subgradientFlow`) to the inexact dual functional
  `D_δ(y) = J⋆(-A* y) + ⟪f^δ, y⟫` and extract a pointwise primal curve `x : ℝ → H₁` with
  `x(t) ∈ ∂J⋆(-A* y(t))` and `y'(t) = A x(t) - f^δ` a.e. on `(0, +∞)`.
- Under finite-dimensional primal space (`[FiniteDimensional ℝ H₁]`) and joint sublevel-boundedness
  `IsJointlySublevelBounded J A` (implied in particular by `IsSublevelBounded J` or strong
  convexity of `J`), an explicit coordinate-by-coordinate dyadic Borel measurable selection
  produces a locally Bochner-integrable primal trajectory `x` satisfying the full coupled solution
  predicate `IsDualSubgradientFlowSol J A fδ x y` (`exists_isDualSubgradientFlowSol`).

## Main declarations

- `Papers.arxiv_2305_06682.IsProperConvexLsc.inexactDual_isProper_convex_lsc`
- `Papers.arxiv_2305_06682.proposition_4_1_dualSubgradientFlow`
- `Papers.arxiv_2305_06682.IsSublevelBounded`
- `Papers.arxiv_2305_06682.IsJointlySublevelBounded`
- `Papers.arxiv_2305_06682.IsSublevelBounded.isJointlySublevelBounded`
- `Papers.arxiv_2305_06682.isSublevelBounded_of_strongConvexOn`
- `Papers.arxiv_2305_06682.exists_isDualSubgradientFlowSol`
- `Papers.arxiv_2305_06682.exists_isDualSubgradientFlowSol_of_sublevelBounded`
- `Papers.arxiv_2305_06682.exists_isDualSubgradientFlowSol_of_strongConvexOn`

## Source correspondence

Read against `RegDF.tex` (`arXiv:2305.06682`, Section 4):
- `\label{propexistence}` (lines 466–477): `proposition_4_1_dualSubgradientFlow`,
  `exists_isDualSubgradientFlowSol`, `exists_isDualSubgradientFlowSol_of_sublevelBounded`,
  `exists_isDualSubgradientFlowSol_of_strongConvexOn`.

## Source notes

In full Hilbert-space generality (`H₁`, `H₂`) with no coercivity hypothesis,
`proposition_4_1_dualSubgradientFlow` establishes existence and uniqueness of Proposition 4.1.
Local Bochner integrability of `x` (`IsDualSubgradientFlowSol`)
requires finite-dimensionality and joint sublevel-boundedness (`IsJointlySublevelBounded J A`);
see `NonIntegrabilityCounterexample.lean` for a sharp counterexample without coercivity.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2305_06682

section PrivateHelpers

private lemma lowerSemicontinuous_add_coe_real {X : Type*} [TopologicalSpace X]
    {g : X → EReal} {c : X → ℝ} (hg : LowerSemicontinuous g)
    (hg_bot : ∀ x : X, g x ≠ ⊥) (hc : Continuous c) :
    LowerSemicontinuous (fun x ↦ g x + (c x : EReal)) := by
  intro x₀ a ha
  cases a using EReal.rec with
  | bot =>
    refine Eventually.of_forall fun x ↦ ?_
    change (⊥ : EReal) < g x + (c x : EReal)
    rw [bot_lt_iff_ne_bot]
    intro hadd
    rcases EReal.add_eq_bot_iff.1 hadd with h1 | h2
    · exact hg_bot x h1
    · exact EReal.coe_ne_bot _ h2
  | top =>
    exact absurd ha not_top_lt
  | coe r =>
    have hlt : ((r - c x₀ : ℝ) : EReal) < g x₀ := by
      have hsub := EReal.sub_lt_sub_of_lt_of_le ha (le_refl (c x₀ : EReal))
        (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
      have hlhs : ((r : EReal) - (c x₀ : EReal)) = ((r - c x₀ : ℝ) : EReal) :=
        (EReal.coe_sub r (c x₀)).symm
      have hrhs : (g x₀ + (c x₀ : EReal)) - (c x₀ : EReal) = g x₀ := by
        cases hgx : g x₀ using EReal.rec with
        | bot => exact absurd hgx (hg_bot x₀)
        | top => simp
        | coe v => simp [← EReal.coe_add, ← EReal.coe_sub]
      rwa [hlhs, hrhs] at hsub
    obtain ⟨s, hs1, hs2⟩ := EReal.exists_between_coe_real hlt
    have hs1' : r - c x₀ < s := EReal.coe_lt_coe_iff.1 hs1
    have hg_ev : ∀ᶠ x in 𝓝 x₀, (s : EReal) < g x := hg x₀ (s : EReal) hs2
    have hc_ev : ∀ᶠ x in 𝓝 x₀, r - c x < s :=
      (continuous_const.sub hc).continuousAt.eventually (gt_mem_nhds hs1')
    filter_upwards [hg_ev, hc_ev] with x hgx hcx
    have h1 : (r : EReal) < ((s + c x : ℝ) : EReal) := by
      rw [EReal.coe_lt_coe_iff]
      linarith
    have h2 : ((s + c x : ℝ) : EReal) ≤ g x + (c x : EReal) := by
      rw [EReal.coe_add]
      exact add_le_add_left hgx.le (c x : EReal)
    exact h1.trans_le h2

end PrivateHelpers

section GeneralHilbert

universe u v

variable {H₁ : Type u} {H₂ : Type v}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Whenever `J` is proper, convex, and lower semicontinuous and `∂D_δ(y₀)` is nonempty, the
inexact dual functional `D_δ(y) = J⋆(-A* y) + ⟪f^δ, y⟫` is proper, has convex real epigraph, and is
lower semicontinuous on `H₂`. -/
theorem IsProperConvexLsc.inexactDual_isProper_convex_lsc
    {J : H₁ → EReal} (hJ : IsProperConvexLsc J)
    (A : H₁ →L[ℝ] H₂) (fδ y₀ : H₂)
    (hy₀ : (TauCeti.subdifferential (innerₗ H₂) (inexactDual J A fδ) y₀).Nonempty) :
    TauCeti.IsProper (inexactDual J A fδ) ∧
      Convex ℝ {p : H₂ × ℝ | inexactDual J A fδ p.1 ≤ p.2} ∧
      LowerSemicontinuous (inexactDual J A fδ) := by
  set Jstar : H₁ → EReal := TauCeti.fenchelConjugate (innerₗ H₁) J
  have hJstar_prop : TauCeti.IsProper Jstar :=
    TauCeti.isProper_fenchelConjugate_innerₗ hJ.proper hJ.convex_epigraph hJ.lowerSemicontinuous
  have hJstar_bot : ∀ w : H₁, Jstar w ≠ ⊥ :=
    ((TauCeti.isProper_def Jstar).1 hJstar_prop).1
  have hJstar_conv : Convex ℝ {p : H₁ × ℝ | Jstar p.1 ≤ p.2} :=
    TauCeti.convex_epigraph_fenchelConjugate (innerₗ H₁) J
  have hJstar_lsc : LowerSemicontinuous Jstar :=
    TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ J
  have hbot : ∀ y : H₂, inexactDual J A fδ y ≠ ⊥ := by
    intro y hadd
    rw [inexactDual_def] at hadd
    rcases EReal.add_eq_bot_iff.1 hadd with h1 | h2
    · exact hJstar_bot _ h1
    · exact EReal.coe_ne_bot _ h2
  have htop : inexactDual J A fδ y₀ ≠ ⊤ := by
    obtain ⟨v₀, hv₀⟩ := hy₀
    exact TauCeti.ne_top_of_mem_subdifferential (innerₗ H₂) hv₀
  refine ⟨TauCeti.isProper_iff.2 ⟨hbot, ⟨y₀, htop⟩⟩, ?_, ?_⟩
  · intro p hp q hq a b ha hb hab
    simp only [mem_ofPred_eq, inexactDual_def] at hp hq ⊢
    change Jstar (-(ContinuousLinearMap.adjoint A p.1)) + (⟪fδ, p.1⟫_ℝ : EReal) ≤
      (p.2 : EReal) at hp
    change Jstar (-(ContinuousLinearMap.adjoint A q.1)) + (⟪fδ, q.1⟫_ℝ : EReal) ≤
      (q.2 : EReal) at hq
    have hp_top : Jstar (-(ContinuousLinearMap.adjoint A p.1)) ≠ ⊤ := by
      intro hpt
      rw [hpt, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hp
      exact top_le_iff.1 hp |> EReal.coe_ne_top _
    have hq_top : Jstar (-(ContinuousLinearMap.adjoint A q.1)) ≠ ⊤ := by
      intro hqt
      rw [hqt, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hq
      exact top_le_iff.1 hq |> EReal.coe_ne_top _
    have hp_bot := hJstar_bot (-(ContinuousLinearMap.adjoint A p.1))
    have hq_bot := hJstar_bot (-(ContinuousLinearMap.adjoint A q.1))
    set rp : ℝ := (Jstar (-(ContinuousLinearMap.adjoint A p.1))).toReal
    set rq : ℝ := (Jstar (-(ContinuousLinearMap.adjoint A q.1))).toReal
    have hrp : Jstar (-(ContinuousLinearMap.adjoint A p.1)) = (rp : EReal) :=
      (EReal.coe_toReal hp_top hp_bot).symm
    have hrq : Jstar (-(ContinuousLinearMap.adjoint A q.1)) = (rq : EReal) :=
      (EReal.coe_toReal hq_top hq_bot).symm
    have hp_le : rp + ⟪fδ, p.1⟫_ℝ ≤ p.2 := by
      rw [hrp, ← EReal.coe_add, EReal.coe_le_coe_iff] at hp
      exact hp
    have hq_le : rq + ⟪fδ, q.1⟫_ℝ ≤ q.2 := by
      rw [hrq, ← EReal.coe_add, EReal.coe_le_coe_iff] at hq
      exact hq
    have hcomb := hJstar_conv (x := (-(ContinuousLinearMap.adjoint A p.1), rp))
      (y := (-(ContinuousLinearMap.adjoint A q.1), rq))
      (by simp [mem_ofPred_eq, hrp]) (by simp [mem_ofPred_eq, hrq]) ha hb hab
    simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hcomb
    have hlin : -(ContinuousLinearMap.adjoint A (a • p.1 + b • q.1)) =
        a • (-(ContinuousLinearMap.adjoint A p.1)) +
          b • (-(ContinuousLinearMap.adjoint A q.1)) := by
      simp [map_add, map_smul, smul_neg, neg_add_rev, add_comm]
    simp only [Prod.fst_add, Prod.smul_fst]
    rw [hlin]
    have hadd_le :
        Jstar (a • (-(ContinuousLinearMap.adjoint A p.1)) +
          b • (-(ContinuousLinearMap.adjoint A q.1))) +
          (⟪fδ, a • p.1 + b • q.1⟫_ℝ : EReal) ≤
        ((a * rp + b * rq : ℝ) : EReal) + (⟪fδ, a • p.1 + b • q.1⟫_ℝ : EReal) :=
      add_le_add_left hcomb _
    refine hadd_le.trans ?_
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, inner_add_right, real_inner_smul_right,
      real_inner_smul_right]
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    nlinarith
  · have hcomp : LowerSemicontinuous
        (fun y : H₂ ↦ Jstar (-(ContinuousLinearMap.adjoint A y))) :=
      hJstar_lsc.comp (by fun_prop : Continuous fun y : H₂ ↦ -(ContinuousLinearMap.adjoint A y))
    have hcomp_bot : ∀ y : H₂, Jstar (-(ContinuousLinearMap.adjoint A y)) ≠ ⊥ := fun y ↦
      hJstar_bot _
    have heq : inexactDual J A fδ =
        fun y : H₂ ↦ Jstar (-(ContinuousLinearMap.adjoint A y)) + (⟪fδ, y⟫_ℝ : EReal) := by
      ext y; rfl
    rw [heq]
    exact lowerSemicontinuous_add_coe_real hcomp hcomp_bot (by fun_prop)

/-- **Proposition 4.1 (Unconditional Hilbert-space existence and regularity)**: on arbitrary real
Hilbert spaces `H₁`, `H₂` with no coercivity assumption, if `J` is proper, convex, and lower
semicontinuous, `HasDualChainRule J A` holds, and `∂D_δ(y₀)` is nonempty, then there exists a
coupled trajectory `(x, y)` on `[0, +∞)` starting at `y(0) = y₀` such that `y` is globally
Lipschitz and uniquely determined among locally absolutely continuous solutions, `x(t) ∈
∂J⋆(-A* y(t))` everywhere on `[0, +∞)` with uniformly bounded `‖A x(t) - f^δ‖`, `y'(t) =
A x(t) - f^δ` a.e. on `(0, +∞)`, and `t ↦ (D_δ(y(t))).toReal` is convex, antitone, locally
absolutely continuous, with a.e. derivative `-‖A x(t) - f^δ‖²`. -/
theorem proposition_4_1_dualSubgradientFlow
    {J : H₁ → EReal} (hJ : IsProperConvexLsc J)
    {A : H₁ →L[ℝ] H₂} {fδ y₀ : H₂}
    (hchain : HasDualChainRule J A)
    (hy₀ : (TauCeti.subdifferential (innerₗ H₂) (inexactDual J A fδ) y₀).Nonempty) :
    ∃ (x : ℝ → H₁) (y : ℝ → H₂),
      y 0 = y₀ ∧
      (∀ t : ℝ, 0 ≤ t →
        (TauCeti.subdifferential (innerₗ H₂) (inexactDual J A fδ) (y t)).Nonempty) ∧
      (∃ L : ℝ≥0, LipschitzOnWith L y (Ici (0 : ℝ))) ∧
      (∀ t : ℝ, 0 ≤ t →
        x t ∈ TauCeti.subdifferential (innerₗ H₁) (TauCeti.fenchelConjugate (innerₗ H₁) J)
          (-(ContinuousLinearMap.adjoint A (y t)))) ∧
      (∃ M : ℝ≥0, ∀ t : ℝ, 0 ≤ t → ‖A (x t) - fδ‖ ≤ M) ∧
      (∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), HasDerivAt y (A (x t) - fδ) t) ∧
      ConvexOn ℝ (Ici (0 : ℝ)) (fun t ↦ (inexactDual J A fδ (y t)).toReal) ∧
      AntitoneOn (fun t ↦ (inexactDual J A fδ (y t)).toReal) (Ici (0 : ℝ)) ∧
      (∀ T : ℝ, 0 ≤ T →
        AbsolutelyContinuousOnInterval (fun t ↦ (inexactDual J A fδ (y t)).toReal) 0 T) ∧
      (∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
        HasDerivAt (fun s ↦ (inexactDual J A fδ (y s)).toReal) (-‖A (x t) - fδ‖ ^ 2) t) ∧
      (∀ (x' : ℝ → H₁) (y' : ℝ → H₂),
        y' 0 = y₀ →
        (∀ T : ℝ, 0 ≤ T → AbsolutelyContinuousOnInterval y' 0 T) →
        (∀ t : ℝ, 0 ≤ t →
          x' t ∈ TauCeti.subdifferential (innerₗ H₁) (TauCeti.fenchelConjugate (innerₗ H₁) J)
            (-(ContinuousLinearMap.adjoint A (y' t)))) →
        (∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), HasDerivAt y' (A (x' t) - fδ) t) →
        ∀ t : ℝ, 0 ≤ t → y' t = y t) := by
  obtain ⟨hφ_prop, hφ_conv, hφ_lsc⟩ := hJ.inexactDual_isProper_convex_lsc A fδ y₀ hy₀
  obtain ⟨y, hy0, _, hlip, hsub, hderiv, hE_conv, hE_anti, hE_ac, hE_deriv, huniq⟩ :=
    GradientFlow.existsUnique_brezis_subgradientFlow hφ_prop hφ_conv hφ_lsc hy₀
  set w : ℝ → H₂ := fun t ↦ TauCeti.minimalSubgradient 0 (inexactDual J A fδ) (y t)
  have hw_le : ∀ t : ℝ, 0 ≤ t → ‖w t‖ ≤ ‖w 0‖ := fun t ht ↦ by
    simpa [w, hy0] using (hsub t ht).2
  have hw_mem : ∀ t : ℝ, 0 ≤ t →
      w t ∈ TauCeti.subdifferential (innerₗ H₂) (inexactDual J A fδ) (y t) := by
    intro t ht
    have hne' : (TauCeti.strongSubdifferential 0 (inexactDual J A fδ) (y t)).Nonempty := by
      rw [TauCeti.strongSubdifferential_zero]
      exact (hsub t ht).1
    have hmem' := TauCeti.minimalSubgradient_mem hne'
    rwa [TauCeti.strongSubdifferential_zero] at hmem'
  have hx_ex : ∀ t : ℝ, 0 ≤ t →
      ∃ xt ∈ TauCeti.subdifferential (innerₗ H₁) (TauCeti.fenchelConjugate (innerₗ H₁) J)
        (-(ContinuousLinearMap.adjoint A (y t))), -w t = A xt - fδ := by
    intro t ht
    rw [← mem_neg_subdifferential_inexactDual_iff hchain fδ (y t) (-w t), neg_neg]
    exact hw_mem t ht
  let x : ℝ → H₁ := fun t ↦ if ht : 0 ≤ t then (hx_ex t ht).choose else 0
  have hx_prop : ∀ t : ℝ, 0 ≤ t →
      x t ∈ TauCeti.subdifferential (innerₗ H₁) (TauCeti.fenchelConjugate (innerₗ H₁) J)
        (-(ContinuousLinearMap.adjoint A (y t))) ∧ A (x t) - fδ = -w t := by
    intro t ht
    simp only [x, dite_eq_left ht]
    exact ⟨(hx_ex t ht).choose_spec.1, (hx_ex t ht).choose_spec.2.symm⟩
  refine ⟨x, y, hy0, fun t ht ↦ (hsub t ht).1, ⟨_, hlip⟩, fun t ht ↦ (hx_prop t ht).1,
    ⟨‖w 0‖₊, fun t ht ↦ ?_⟩, ?_, hE_conv, hE_anti, hE_ac, ?_, ?_⟩
  · rw [(hx_prop t ht).2, norm_neg, coe_nnNorm]
    exact hw_le t ht
  · rw [ae_restrict_iff' measurableSet_Ioi] at hderiv ⊢
    filter_upwards [hderiv] with t ht (htpos : 0 < t)
    rw [(hx_prop t htpos.le).2]
    exact ht htpos
  · rw [ae_restrict_iff' measurableSet_Ioi] at hE_deriv ⊢
    filter_upwards [hE_deriv] with t ht (htpos : 0 < t)
    rw [(hx_prop t htpos.le).2, norm_neg]
    exact ht htpos
  · intro x' y' hy'0 hy'_ac hx'_mem hy'_deriv t ht
    refine huniq y' hy'0 hy'_ac ?_ t ht
    rw [ae_restrict_iff' measurableSet_Ioi] at hy'_deriv ⊢
    filter_upwards [hy'_deriv] with s hs (hspos : 0 < s)
    refine ⟨-(A (x' s) - fδ), ?_, by simpa [neg_neg] using hs hspos⟩
    rw [mem_neg_subdifferential_inexactDual_iff hchain fδ (y' s) (A (x' s) - fδ)]
    exact ⟨x' s, hx'_mem s hspos.le, rfl⟩

end GeneralHilbert

section SublevelBounded

universe u v

variable {H₁ : Type u} {H₂ : Type v}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- Sublevel-boundedness (coercivity) of `J : H₁ → EReal`: every sublevel set `{x | J x ≤ M}` is
norm-bounded. -/
def IsSublevelBounded (J : H₁ → EReal) : Prop :=
  ∀ M : ℝ, ∃ R : ℝ, ∀ x : H₁, J x ≤ (M : EReal) → ‖x‖ ≤ R

omit [InnerProductSpace ℝ H₁] in
theorem isSublevelBounded_def (J : H₁ → EReal) :
    IsSublevelBounded J ↔ ∀ M : ℝ, ∃ R : ℝ, ∀ x : H₁, J x ≤ (M : EReal) → ‖x‖ ≤ R :=
  Iff.rfl

/-- Joint sublevel-boundedness of `(J, A)`: every set `{x | J x ≤ M₁ ∧ ‖A x‖ ≤ M₂}` is
norm-bounded. -/
def IsJointlySublevelBounded (J : H₁ → EReal) (A : H₁ →L[ℝ] H₂) : Prop :=
  ∀ M₁ M₂ : ℝ, ∃ R : ℝ, ∀ x : H₁, J x ≤ (M₁ : EReal) → ‖A x‖ ≤ M₂ → ‖x‖ ≤ R

theorem isJointlySublevelBounded_def (J : H₁ → EReal) (A : H₁ →L[ℝ] H₂) :
    IsJointlySublevelBounded J A ↔
      ∀ M₁ M₂ : ℝ, ∃ R : ℝ, ∀ x : H₁, J x ≤ (M₁ : EReal) → ‖A x‖ ≤ M₂ → ‖x‖ ≤ R :=
  Iff.rfl

/-- Sublevel-boundedness of `J` immediately implies joint sublevel-boundedness of `(J, A)` for any
bounded linear operator `A`. -/
theorem IsSublevelBounded.isJointlySublevelBounded {J : H₁ → EReal}
    (hJ : IsSublevelBounded J) (A : H₁ →L[ℝ] H₂) :
    IsJointlySublevelBounded J A := by
  intro M₁ _
  obtain ⟨R, hR⟩ := hJ M₁
  exact ⟨R, fun x hx _ ↦ hR x hx⟩

/-- Every proper, finite-valued, `μ`-strongly convex functional (`μ > 0`) admitting at least one
subgradient pair `(x₀, u₀)` with `u₀ ∈ ∂J(x₀)` has bounded sublevel sets. -/
theorem isSublevelBounded_of_strongConvexOn
    {J : H₁ → EReal} (hJ : IsProperConvexLsc J) {μ : ℝ} (hμ : 0 < μ)
    (hsc : StrongConvexOn univ μ (fun z ↦ (J z).toReal))
    (hJ_top : ∀ z : H₁, J z ≠ ⊤)
    (hpd_sub : ∃ x₀ u₀ : H₁, u₀ ∈ TauCeti.subdifferential (innerₗ H₁) J x₀) :
    IsSublevelBounded J := by
  obtain ⟨x₀, u₀, hu₀⟩ := hpd_sub
  intro M
  set c : ℝ := |M - (J x₀).toReal|
  set B : ℝ := max (2 * ‖u₀‖ / μ + 1) (2 * c / μ + 1)
  refine ⟨‖x₀‖ + B, fun x hx ↦ ?_⟩
  have hbreg := bregmanDiv_ge_of_strongConvexOn hsc hJ_top (x₁ := x) hu₀
  rw [bregmanDiv_def] at hbreg
  have hJx_le : (J x).toReal ≤ M := by
    have hxb : J x ≠ ⊥ := hJ.ne_bot x
    have hxt : J x ≠ ⊤ := hJ_top x
    have hcoe : ((J x).toReal : EReal) ≤ (M : EReal) := by
      rwa [EReal.coe_toReal hxt hxb]
    exact EReal.coe_le_coe_iff.1 hcoe
  have hcs : -⟪u₀, x - x₀⟫_ℝ ≤ ‖u₀‖ * ‖x - x₀‖ := by
    calc
      -⟪u₀, x - x₀⟫_ℝ ≤ |⟪u₀, x - x₀⟫_ℝ| := neg_le_abs _
      _ ≤ ‖u₀‖ * ‖x - x₀‖ := abs_real_inner_le_norm u₀ (x - x₀)
  have hquad : (μ / 2) * ‖x - x₀‖ ^ 2 - ‖u₀‖ * ‖x - x₀‖ ≤ c := by
    have h1 : M - (J x₀).toReal ≤ c := le_abs_self _
    linarith
  have hdiff_le : ‖x - x₀‖ ≤ B := by
    by_contra hgt
    push Not at hgt
    have hgt1 : 2 * ‖u₀‖ / μ + 1 < ‖x - x₀‖ := (le_max_left _ _).trans_lt hgt
    have hgt2 : 2 * c / μ + 1 < ‖x - x₀‖ := (le_max_right _ _).trans_lt hgt
    have hr_pos : 0 < ‖x - x₀‖ := by
      have : 0 ≤ 2 * ‖u₀‖ / μ := by positivity
      linarith
    have hlin1 : μ / 2 ≤ (μ / 2) * ‖x - x₀‖ - ‖u₀‖ := by
      have hmul : 2 * ‖u₀‖ + μ < μ * ‖x - x₀‖ := by
        have := (div_lt_iff₀ hμ).1 (by linarith : 2 * ‖u₀‖ / μ < ‖x - x₀‖ - 1)
        linarith
      linarith
    have hlin2 : c < ‖x - x₀‖ * (μ / 2) := by
      have hmul : 2 * c + μ < μ * ‖x - x₀‖ := by
        have := (div_lt_iff₀ hμ).1 (by linarith : 2 * c / μ < ‖x - x₀‖ - 1)
        linarith
      linarith
    have hprod : ‖x - x₀‖ * (μ / 2) ≤ (μ / 2) * ‖x - x₀‖ ^ 2 - ‖u₀‖ * ‖x - x₀‖ := by
      have hsq : (μ / 2) * ‖x - x₀‖ ^ 2 - ‖u₀‖ * ‖x - x₀‖ =
          ‖x - x₀‖ * ((μ / 2) * ‖x - x₀‖ - ‖u₀‖) := by ring
      rw [hsq]
      exact mul_le_mul_of_nonneg_left hlin1 hr_pos.le
    linarith
  calc
    ‖x‖ = ‖x₀ + (x - x₀)‖ := by abel_nf
    _ ≤ ‖x₀‖ + ‖x - x₀‖ := norm_add_le _ _
    _ ≤ ‖x₀‖ + B := add_le_add_right hdiff_le _

end SublevelBounded

section DyadicBorelSelection

private def dyadicBounds (p : ℕ) (hp : 0 < p) (R : ℝ) :
    ∀ n : ℕ, (Fin n → Bool) → (Fin p → ℝ) × (Fin p → ℝ)
  | 0, _ => (fun _ ↦ -R, fun _ ↦ R)
  | n + 1, c =>
    let prev := dyadicBounds p hp R n (Fin.init c)
    let i : Fin p := ⟨n % p, Nat.mod_lt n hp⟩
    let m : ℝ := (prev.1 i + prev.2 i) / 2
    if c (Fin.last n) then (Function.update prev.1 i m, prev.2)
    else (prev.1, Function.update prev.2 i m)

private def dyadicBox (p : ℕ) (hp : 0 < p) (R : ℝ) (n : ℕ) (c : Fin n → Bool) :
    Set (Fin p → ℝ) :=
  Set.pi Set.univ (fun i ↦ Icc ((dyadicBounds p hp R n c).1 i) ((dyadicBounds p hp R n c).2 i))

private def dyadicCenter (p : ℕ) (hp : 0 < p) (R : ℝ) (n : ℕ) (c : Fin n → Bool) :
    Fin p → ℝ :=
  fun i ↦ ((dyadicBounds p hp R n c).1 i + (dyadicBounds p hp R n c).2 i) / 2

private lemma dyadicBounds_le {p : ℕ} (hp : 0 < p) {R : ℝ} (hR : 0 ≤ R) :
    ∀ (n : ℕ) (c : Fin n → Bool) (i : Fin p),
      (dyadicBounds p hp R n c).1 i ≤ (dyadicBounds p hp R n c).2 i
  | 0, _, _ => by simp [dyadicBounds]; linarith
  | n + 1, c, i => by
    have ih := dyadicBounds_le hp hR n (Fin.init c)
    simp only [dyadicBounds]
    set k : Fin p := ⟨n % p, Nat.mod_lt n hp⟩
    split_ifs with hb
    · rcases eq_or_ne k i with rfl | hik
      · simp only [Function.update_self]; linarith [ih k]
      · simp only [Function.update_of_ne hik.symm]; exact ih i
    · rcases eq_or_ne k i with rfl | hik
      · simp only [Function.update_self]; linarith [ih k]
      · simp only [Function.update_of_ne hik.symm]; exact ih i

private lemma dyadicBox_isCompact {p : ℕ} (hp : 0 < p) (R : ℝ) (n : ℕ) (c : Fin n → Bool) :
    IsCompact (dyadicBox p hp R n c) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

private lemma dyadicCenter_mem_dyadicBox {p : ℕ} (hp : 0 < p) {R : ℝ} (hR : 0 ≤ R)
    (n : ℕ) (c : Fin n → Bool) :
    dyadicCenter p hp R n c ∈ dyadicBox p hp R n c := by
  intro i _
  have hle := dyadicBounds_le hp hR n c i
  simp only [dyadicCenter, mem_Icc]
  constructor <;> linarith

private lemma dyadicBox_snoc_subset {p : ℕ} (hp : 0 < p) {R : ℝ} (hR : 0 ≤ R)
    (n : ℕ) (c : Fin n → Bool) (b : Bool) :
    dyadicBox p hp R (n + 1) (Fin.snoc c b) ⊆ dyadicBox p hp R n c := by
  intro u hu i _
  have hui := hu i (mem_univ i)
  have hle := dyadicBounds_le hp hR n c
  cases b
  · simp only [dyadicBounds, Fin.init_snoc, Fin.snoc_last, Bool.false_eq_true, ↓reduceIte,
      mem_Icc] at hui ⊢
    rcases eq_or_ne i ⟨n % p, Nat.mod_lt n hp⟩ with rfl | hik
    · simp only [Function.update_self] at hui
      exact ⟨hui.1, by linarith [hle ⟨n % p, Nat.mod_lt n hp⟩]⟩
    · simp only [Function.update_of_ne hik] at hui; exact hui
  · simp only [dyadicBounds, Fin.init_snoc, Fin.snoc_last, ↓reduceIte, mem_Icc] at hui ⊢
    rcases eq_or_ne i ⟨n % p, Nat.mod_lt n hp⟩ with rfl | hik
    · simp only [Function.update_self] at hui
      exact ⟨by linarith [hle ⟨n % p, Nat.mod_lt n hp⟩], hui.2⟩
    · simp only [Function.update_of_ne hik] at hui; exact hui

private lemma dyadicBox_split {p : ℕ} (hp : 0 < p) {R : ℝ} (hR : 0 ≤ R)
    (n : ℕ) (c : Fin n → Bool) :
    dyadicBox p hp R n c =
      dyadicBox p hp R (n + 1) (Fin.snoc c false) ∪
        dyadicBox p hp R (n + 1) (Fin.snoc c true) := by
  apply Subset.antisymm
  · intro u hu
    set k : Fin p := ⟨n % p, Nat.mod_lt n hp⟩
    set lo := (dyadicBounds p hp R n c).1
    set hi := (dyadicBounds p hp R n c).2
    set m := (lo k + hi k) / 2
    by_cases hum : u k ≤ m
    · left
      intro i _
      have hui := hu i (mem_univ i)
      simp only [dyadicBounds, Fin.init_snoc, Fin.snoc_last, Bool.false_eq_true, ↓reduceIte,
        mem_Icc] at hui ⊢
      rcases eq_or_ne i ⟨n % p, Nat.mod_lt n hp⟩ with rfl | hik
      · simp only [Function.update_self]; exact ⟨hui.1, hum⟩
      · simp only [Function.update_of_ne hik]; exact hui
    · right
      intro i _
      have hui := hu i (mem_univ i)
      simp only [dyadicBounds, Fin.init_snoc, Fin.snoc_last, ↓reduceIte, mem_Icc] at hui ⊢
      rcases eq_or_ne i ⟨n % p, Nat.mod_lt n hp⟩ with rfl | hik
      · simp only [Function.update_self]; exact ⟨le_of_not_ge hum, hui.2⟩
      · simp only [Function.update_of_ne hik]; exact hui
  · exact union_subset (dyadicBox_snoc_subset hp hR n c false)
      (dyadicBox_snoc_subset hp hR n c true)

private lemma nat_div_step_of_eq {n p i : ℕ} (hp : 0 < p) (hi : i < p) (heq : i = n % p) :
    (n + 1 + (p - 1 - i)) / p = (n + (p - 1 - i)) / p + 1 := by
  have hmod : n % p < p := Nat.mod_lt n hp
  have hdecomp : n = p * (n / p) + n % p := (Nat.div_add_mod n p).symm
  have h1 : n + (p - 1 - i) = p * (n / p) + (p - 1) := by omega
  have h2 : n + 1 + (p - 1 - i) = p * (n / p) + p + 0 := by omega
  have hmul : p * (n / p) + p = p * (n / p + 1) := by ring
  rw [h1, h2, hmul, Nat.mul_add_div hp, Nat.mul_add_div hp,
    Nat.div_eq_of_lt (by omega : p - 1 < p), Nat.div_eq_of_lt hp]

private lemma nat_div_step_of_ne {n p i : ℕ} (hp : 0 < p) (hi : i < p) (hne : i ≠ n % p) :
    (n + 1 + (p - 1 - i)) / p = (n + (p - 1 - i)) / p := by
  have hmod : n % p < p := Nat.mod_lt n hp
  have hdecomp : n = p * (n / p) + n % p := (Nat.div_add_mod n p).symm
  have hmul : p * (n / p + 1) = p * (n / p) + p := by ring
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : n + (p - 1 - i) = p * (n / p) + p + (n % p - 1 - i) := by omega
    have h2 : n + 1 + (p - 1 - i) = p * (n / p) + p + (n % p - i) := by omega
    rw [h1, h2, ← hmul, Nat.mul_add_div hp, Nat.mul_add_div hp,
      Nat.div_eq_of_lt (by omega : n % p - 1 - i < p),
      Nat.div_eq_of_lt (by omega : n % p - i < p)]
  · have h1 : n + (p - 1 - i) = p * (n / p) + (n % p + p - 1 - i) := by omega
    have h2 : n + 1 + (p - 1 - i) = p * (n / p) + (n % p + p - i) := by omega
    rw [h1, h2, Nat.mul_add_div hp, Nat.mul_add_div hp,
      Nat.div_eq_of_lt (by omega : n % p + p - 1 - i < p),
      Nat.div_eq_of_lt (by omega : n % p + p - i < p)]

private lemma dyadicBounds_width_eq {p : ℕ} (hp : 0 < p) (R : ℝ) :
    ∀ (n : ℕ) (c : Fin n → Bool) (i : Fin p),
      (dyadicBounds p hp R n c).2 i - (dyadicBounds p hp R n c).1 i =
        (2 * R) / (2 : ℝ) ^ ((n + (p - 1 - i.1)) / p)
  | 0, _, i => by
    have hi_lt : i.1 < p := i.2
    have hdiv : (0 + (p - 1 - i.1)) / p = 0 := Nat.div_eq_of_lt (by omega)
    simp only [dyadicBounds, hdiv, pow_zero, div_one]
    ring
  | n + 1, c, i => by
    have ih := dyadicBounds_width_eq hp R n (Fin.init c) i
    simp only [dyadicBounds]
    set k : Fin p := ⟨n % p, Nat.mod_lt n hp⟩
    by_cases hik : i = k
    · have hdiv := nat_div_step_of_eq hp i.2 (congrArg Fin.val hik)
      rw [hdiv, pow_succ]
      split_ifs with hb
      · simp only [hik, Function.update_self]
        calc
          (dyadicBounds p hp R n (Fin.init c)).2 k -
              ((dyadicBounds p hp R n (Fin.init c)).1 k +
                (dyadicBounds p hp R n (Fin.init c)).2 k) / 2 =
            ((dyadicBounds p hp R n (Fin.init c)).2 k -
              (dyadicBounds p hp R n (Fin.init c)).1 k) / 2 := by ring
          _ = ((2 * R) / (2 : ℝ) ^ ((n + (p - 1 - k.1)) / p)) / 2 := by rw [← hik, ih]
          _ = (2 * R) / ((2 : ℝ) ^ ((n + (p - 1 - k.1)) / p) * 2) := div_div _ _ _
      · simp only [hik, Function.update_self]
        calc
          ((dyadicBounds p hp R n (Fin.init c)).1 k +
              (dyadicBounds p hp R n (Fin.init c)).2 k) / 2 -
            (dyadicBounds p hp R n (Fin.init c)).1 k =
            ((dyadicBounds p hp R n (Fin.init c)).2 k -
              (dyadicBounds p hp R n (Fin.init c)).1 k) / 2 := by ring
          _ = ((2 * R) / (2 : ℝ) ^ ((n + (p - 1 - k.1)) / p)) / 2 := by rw [← hik, ih]
          _ = (2 * R) / ((2 : ℝ) ^ ((n + (p - 1 - k.1)) / p) * 2) := div_div _ _ _
    · have hdiv := nat_div_step_of_ne hp i.2 (fun h ↦ hik (Fin.ext h))
      rw [hdiv]
      split_ifs with hb
      · simp only [Function.update_of_ne hik]; exact ih
      · simp only [Function.update_of_ne hik]; exact ih

private lemma dist_le_of_mem_dyadicBox {p : ℕ} (hp : 0 < p) {R : ℝ} (hR : 0 ≤ R)
    {n : ℕ} {c : Fin n → Bool} {u v : Fin p → ℝ}
    (hu : u ∈ dyadicBox p hp R n c) (hv : v ∈ dyadicBox p hp R n c) :
    dist u v ≤ (2 * R) / (2 : ℝ) ^ (n / p) := by
  rw [dist_pi_le_iff (by positivity)]
  intro i
  have hui := hu i (mem_univ i)
  have hvi := hv i (mem_univ i)
  simp only [mem_Icc] at hui hvi
  rw [Real.dist_eq, abs_le]
  have hw := dyadicBounds_width_eq hp R n c i
  have hpow : (2 : ℝ) ^ (n / p) ≤ (2 : ℝ) ^ ((n + (p - 1 - i.1)) / p) :=
    pow_le_pow_right₀ (by norm_num) (Nat.div_le_div_right (by omega))
  have hdiv_le : (2 * R) / (2 : ℝ) ^ ((n + (p - 1 - i.1)) / p) ≤ (2 * R) / (2 : ℝ) ^ (n / p) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
  constructor <;> linarith

private lemma isClosed_setOf_inter_nonempty {Z : Type*} [PseudoMetricSpace Z]
    {p : ℕ} {S : Z → Set (Fin p → ℝ)}
    (hS : IsClosed {q : Z × (Fin p → ℝ) | q.2 ∈ S q.1})
    {K : Set (Fin p → ℝ)} (hK : IsCompact K) :
    IsClosed {z : Z | (S z ∩ K).Nonempty} := by
  refine IsSeqClosed.isClosed fun z_seq z hz_seq hz_lim ↦ ?_
  choose u_seq huS huK using hz_seq
  obtain ⟨u, huK_mem, φ, hφ_mono, hu_lim⟩ := hK.tendsto_subseq huK
  have hpair : Tendsto (fun k ↦ (z_seq (φ k), u_seq (φ k))) atTop (𝓝 (z, u)) :=
    (hz_lim.comp hφ_mono.tendsto_atTop).prodMk_nhds hu_lim
  have hmem_graph : (z, u) ∈ {q : Z × (Fin p → ℝ) | q.2 ∈ S q.1} :=
    hS.mem_of_tendsto hpair (Eventually.of_forall fun k ↦ huS (φ k))
  exact ⟨u, hmem_graph, huK_mem⟩

private def dyadicChoice {Z : Type*} {p : ℕ} (S : Z → Set (Fin p → ℝ)) (hp : 0 < p) (R : ℝ) :
    ∀ n : ℕ, Z → (Fin n → Bool)
  | 0, _ => Fin.elim0
  | n + 1, z => by
    classical
    let c := dyadicChoice S hp R n z
    exact Fin.snoc c
      (if (S z ∩ dyadicBox p hp R (n + 1) (Fin.snoc c false)).Nonempty then false else true)

private def dyadicApprox {Z : Type*} {p : ℕ} (S : Z → Set (Fin p → ℝ)) (hp : 0 < p) (R : ℝ)
    (n : ℕ) (z : Z) : Fin p → ℝ :=
  dyadicCenter p hp R n (dyadicChoice S hp R n z)

private lemma measurable_dyadicChoice {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] {p : ℕ} {S : Z → Set (Fin p → ℝ)}
    (hS : IsClosed {q : Z × (Fin p → ℝ) | q.2 ∈ S q.1}) (hp : 0 < p) (R : ℝ) :
    ∀ n : ℕ, Measurable (dyadicChoice S hp R n)
  | 0 => measurable_const
  | n + 1 => by
    classical
    intro s _
    have hs : s = ⋃ c ∈ s, ({c} : Set (Fin (n + 1) → Bool)) := (biUnion_of_singleton s).symm
    rw [hs, preimage_iUnion₂]
    refine MeasurableSet.iUnion fun c ↦ MeasurableSet.iUnion fun _ ↦ ?_
    set c₀ : Fin n → Bool := Fin.init c
    set b : Bool := c (Fin.last n)
    have hc_eq : Fin.snoc c₀ b = c := Fin.snoc_init_self c
    have hpre : dyadicChoice S hp R (n + 1) ⁻¹' {c} =
        (dyadicChoice S hp R n ⁻¹' {c₀}) ∩
          {z : Z | (if (S z ∩ dyadicBox p hp R (n + 1) (Fin.snoc c₀ false)).Nonempty
            then false else true) = b} := by
      ext z
      simp only [mem_preimage, mem_singleton_iff, dyadicChoice, mem_inter_iff, mem_ofPred_eq]
      constructor
      · intro h
        have hinit : dyadicChoice S hp R n z = c₀ := by
          have := congrArg (Fin.init : (Fin (n + 1) → Bool) → Fin n → Bool) h
          simpa [c₀] using this
        have hlast : (if (S z ∩ dyadicBox p hp R (n + 1)
            (Fin.snoc (dyadicChoice S hp R n z) false)).Nonempty then false else true) = b := by
          have := congrArg (fun f : Fin (n + 1) → Bool ↦ f (Fin.last n)) h
          simpa [b] using this
        rw [hinit] at hlast
        exact ⟨hinit, hlast⟩
      · rintro ⟨h1, h2⟩
        rw [h1, h2, hc_eq]
    rw [hpre]
    refine (measurable_dyadicChoice hS hp R n (measurableSet_singleton c₀)).inter ?_
    have hcl := isClosed_setOf_inter_nonempty hS
      (dyadicBox_isCompact hp R (n + 1) (Fin.snoc c₀ false))
    cases b
    · have heq : {z : Z | (if (S z ∩ dyadicBox p hp R (n + 1) (Fin.snoc c₀ false)).Nonempty
          then false else true) = false} =
          {z : Z | (S z ∩ dyadicBox p hp R (n + 1) (Fin.snoc c₀ false)).Nonempty} := by
        ext z; simp
      rw [heq]
      exact hcl.measurableSet
    · have heq : {z : Z | (if (S z ∩ dyadicBox p hp R (n + 1) (Fin.snoc c₀ false)).Nonempty
          then false else true) = true} =
          {z : Z | (S z ∩ dyadicBox p hp R (n + 1) (Fin.snoc c₀ false)).Nonempty}ᶜ := by
        ext z; simp
      rw [heq]
      exact hcl.measurableSet.compl

private lemma measurable_dyadicApprox {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] {p : ℕ} {S : Z → Set (Fin p → ℝ)}
    (hS : IsClosed {q : Z × (Fin p → ℝ) | q.2 ∈ S q.1}) (hp : 0 < p) (R : ℝ) (n : ℕ) :
    Measurable (dyadicApprox S hp R n) :=
  (measurable_of_finite (dyadicCenter p hp R n)).comp (measurable_dyadicChoice hS hp R n)

private lemma dyadicChoice_inter_nonempty {Z : Type*} {p : ℕ} {S : Z → Set (Fin p → ℝ)}
    (hp : 0 < p) {R : ℝ} (hR : 0 ≤ R) {z : Z}
    (hz : (S z ∩ dyadicBox p hp R 0 Fin.elim0).Nonempty) :
    ∀ n : ℕ, (S z ∩ dyadicBox p hp R n (dyadicChoice S hp R n z)).Nonempty
  | 0 => hz
  | n + 1 => by
    classical
    have ih := dyadicChoice_inter_nonempty hp hR hz n
    simp only [dyadicChoice]
    split_ifs with hleft
    · exact hleft
    · obtain ⟨u, huS, huB⟩ := ih
      rw [dyadicBox_split hp hR n (dyadicChoice S hp R n z)] at huB
      rcases huB with huL | huR
      · exact absurd ⟨u, huS, huL⟩ hleft
      · exact ⟨u, huS, huR⟩

private lemma exists_measurable_selector_of_closed_graph
    {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {p : ℕ} {S : Z → Set (Fin p → ℝ)}
    (hS : IsClosed {q : Z × (Fin p → ℝ) | q.2 ∈ S q.1}) :
    ∃ F : Z → (Fin p → ℝ), Measurable F ∧ ∀ z : Z, (S z).Nonempty → F z ∈ S z := by
  classical
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · refine ⟨fun _ ↦ 0, measurable_const, fun z hz ↦ ?_⟩
    obtain ⟨u, hu⟩ := hz
    rwa [Subsingleton.elim (0 : Fin 0 → ℝ) u]
  · set A : ℕ → Set Z := fun k ↦
      {z : Z | (S z ∩ dyadicBox p hp ((k : ℝ) + 1) 0 Fin.elim0).Nonempty}
    have hA_cl : ∀ k : ℕ, IsClosed (A k) := fun k ↦
      isClosed_setOf_inter_nonempty hS (dyadicBox_isCompact hp ((k : ℝ) + 1) 0 Fin.elim0)
    set g : ℕ → Z → (Fin p → ℝ) := fun k z ↦
      limUnder atTop (fun n ↦ if z ∈ A k then dyadicApprox S hp ((k : ℝ) + 1) n z else 0)
    have hg_prop : ∀ (k : ℕ), Measurable (g k) ∧ ∀ z ∈ A k, g k z ∈ S z := by
      intro k
      set R : ℝ := (k : ℝ) + 1
      have hR : 0 < R := by positivity
      have hconv_pt : ∀ z : Z,
          Tendsto (fun n ↦ if z ∈ A k then dyadicApprox S hp R n z else 0) atTop (𝓝 (g k z)) := by
        intro z
        by_cases hz : z ∈ A k
        · simp only [hz, ↓reduceIte]
          have hmem_box : ∀ n : ℕ,
              dyadicApprox S hp R n z ∈ dyadicBox p hp R n (dyadicChoice S hp R n z) :=
            fun n ↦ dyadicCenter_mem_dyadicBox hp hR.le n _
          have hbox_sub : ∀ m n : ℕ, n ≤ m →
              dyadicBox p hp R m (dyadicChoice S hp R m z) ⊆
                dyadicBox p hp R n (dyadicChoice S hp R n z) := by
            intro m n hnm
            induction hnm with
            | refl => exact Subset.rfl
            | @step m' _ ih =>
              exact Subset.trans (dyadicBox_snoc_subset hp hR.le m' (dyadicChoice S hp R m' z) _) ih
          have hsub_box : ∀ m n : ℕ, n ≤ m →
              dyadicApprox S hp R m z ∈ dyadicBox p hp R n (dyadicChoice S hp R n z) :=
            fun m n hnm ↦ hbox_sub m n hnm (hmem_box m)
          have hcauchy : CauchySeq (fun n ↦ dyadicApprox S hp R n z) := by
            rw [Metric.cauchySeq_iff]
            intro ε hε
            obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one
              (div_pos hε (mul_pos (by norm_num : (0 : ℝ) < 4) hR))
              (by norm_num : (1 / 2 : ℝ) < 1)
            refine ⟨N * p, fun m hm n hn ↦ ?_⟩
            have hle_m := dist_le_of_mem_dyadicBox hp hR.le (hsub_box m (N * p) hm)
              (hmem_box (N * p))
            have hle_n := dist_le_of_mem_dyadicBox hp hR.le (hsub_box n (N * p) hn)
              (hmem_box (N * p))
            have hdiv_eq : (N * p) / p = N := Nat.mul_div_cancel N hp
            rw [hdiv_eq] at hle_m hle_n
            have hstep : (2 * R) / (2 : ℝ) ^ N < ε / 2 := by
              have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
              rw [div_lt_iff₀ hpow_pos]
              have hN' : (4 * R) * (1 / 2 : ℝ) ^ N < ε := by
                have := mul_lt_mul_of_pos_left hN (mul_pos (by norm_num : (0 : ℝ) < 4) hR)
                rwa [mul_div_cancel₀ _ (mul_pos (by norm_num : (0 : ℝ) < 4) hR).ne'] at this
              rw [one_div, inv_pow, ← div_eq_mul_inv, div_lt_iff₀ hpow_pos] at hN'
              linarith
            calc
              dist (dyadicApprox S hp R m z) (dyadicApprox S hp R n z)
                  ≤ dist (dyadicApprox S hp R m z) (dyadicApprox S hp R (N * p) z) +
                      dist (dyadicApprox S hp R n z) (dyadicApprox S hp R (N * p) z) :=
                    dist_triangle_right _ _ _
              _ ≤ (2 * R) / (2 : ℝ) ^ N + (2 * R) / (2 : ℝ) ^ N := add_le_add hle_m hle_n
              _ < ε := by linarith
          obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hcauchy
          have hu' : Tendsto (fun n ↦ dyadicApprox S hp ((k : ℝ) + 1) n z) atTop (𝓝 u) := hu
          simpa [g, hz, hu'.limUnder_eq] using hu'
        · simp only [hz, ↓reduceIte]
          have h0 : Tendsto (fun _ : ℕ ↦ (0 : Fin p → ℝ)) atTop (𝓝 0) := tendsto_const_nhds
          simp [g, hz, h0.limUnder_eq]
      refine ⟨measurable_of_tendsto_metrizable
        (fun n ↦ (measurable_dyadicApprox hS hp R n).ite (hA_cl k).measurableSet measurable_const)
        (tendsto_pi_nhds.2 hconv_pt), fun z hz ↦ ?_⟩
      have hlim_g : Tendsto (fun n ↦ dyadicApprox S hp R n z) atTop (𝓝 (g k z)) := by
        simpa [hz] using hconv_pt z
      choose u_seq huS huB using dyadicChoice_inter_nonempty hp hR.le hz
      have hu_lim : Tendsto u_seq atTop (𝓝 (g k z)) := by
        rw [tendsto_iff_dist_tendsto_zero]
        have hzero : Tendsto (fun n : ℕ ↦ (2 * R) / (2 : ℝ) ^ (n / p)) atTop (𝓝 0) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε (mul_pos two_pos hR))
            (by norm_num : (1 / 2 : ℝ) < 1)
          refine ⟨N * p, fun n hn ↦ ?_⟩
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
          have hpow : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ (n / p) :=
            pow_le_pow_right₀ (by norm_num) ((Nat.le_div_iff_mul_le hp).2 hn)
          have hdiv_le : (2 * R) / (2 : ℝ) ^ (n / p) ≤ (2 * R) / (2 : ℝ) ^ N :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
          have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
          have hlt : (2 * R) / (2 : ℝ) ^ N < ε := by
            rw [div_lt_iff₀ hpow_pos]
            have hN' : (2 * R) * (1 / 2 : ℝ) ^ N < ε := by
              have := mul_lt_mul_of_pos_left hN (mul_pos two_pos hR)
              rwa [mul_div_cancel₀ _ (mul_pos two_pos hR).ne'] at this
            rw [one_div, inv_pow, ← div_eq_mul_inv, div_lt_iff₀ hpow_pos] at hN'
            linarith
          exact hdiv_le.trans_lt hlt
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (by simpa using hzero.add (tendsto_iff_dist_tendsto_zero.1 hlim_g))
          (Eventually.of_forall fun _ ↦ dist_nonneg) (Eventually.of_forall fun n ↦ ?_)
        calc
          dist (u_seq n) (g k z)
              ≤ dist (u_seq n) (dyadicApprox S hp R n z) + dist (dyadicApprox S hp R n z) (g k z) :=
                dist_triangle _ _ _
          _ ≤ (2 * R) / (2 : ℝ) ^ (n / p) + dist (dyadicApprox S hp R n z) (g k z) :=
                add_le_add_left (dist_le_of_mem_dyadicBox hp hR.le (huB n)
                  (dyadicCenter_mem_dyadicBox hp hR.le n _)) _
      have hpair : Tendsto (fun n ↦ (z, u_seq n)) atTop (𝓝 (z, g k z)) :=
        tendsto_const_nhds.prodMk_nhds hu_lim
      exact hS.mem_of_tendsto hpair (Eventually.of_forall huS)
    set B : ℕ → Set Z := fun k ↦ A k \ ⋃ j < k, A j
    have hB_meas : ∀ k : ℕ, MeasurableSet (B k) := fun k ↦
      (hA_cl k).measurableSet.diff (MeasurableSet.iUnion fun j ↦
        MeasurableSet.iUnion fun _ ↦ (hA_cl j).measurableSet)
    let F_part : ℕ → Z → (Fin p → ℝ) :=
      Nat.rec (fun _ ↦ 0) (fun k prev z ↦ if z ∈ B k then g k z else prev z)
    have hF_part_meas : ∀ k : ℕ, Measurable (F_part k) := by
      intro k
      induction k with
      | zero => exact measurable_const
      | succ k ih => exact (hg_prop k).1.ite (hB_meas k) ih
    set F : Z → (Fin p → ℝ) := fun z ↦ limUnder atTop (fun k ↦ F_part k z)
    have hF_conv : ∀ z : Z, Tendsto (fun k ↦ F_part k z) atTop (𝓝 (F z)) := by
      intro z
      by_cases hex : ∃ k : ℕ, z ∈ A k
      · set k₀ := Nat.find hex
        have hk₀_B : z ∈ B k₀ := ⟨Nat.find_spec hex, by
          simp only [mem_iUnion, exists_prop, not_exists, not_and]
          exact fun j hj hAj ↦ Nat.find_min hex hj hAj⟩
        have hev : ∀ k ≥ k₀ + 1, F_part k z = g k₀ z := by
          intro k hk
          induction hk with
          | refl => dsimp only [F_part]; exact ite_eq_left hk₀_B
          | @step m hm ih =>
            have hnotB : z ∉ B m := fun hBm ↦ hBm.2 (mem_iUnion.2 ⟨k₀,
              mem_iUnion.2 ⟨Nat.lt_of_succ_le hm, Nat.find_spec hex⟩⟩)
            dsimp only [F_part]
            split_ifs
            exact ih
        have hlim : Tendsto (fun k ↦ F_part k z) atTop (𝓝 (g k₀ z)) :=
          tendsto_atTop_of_eventually_const hev
        simpa [F, hlim.limUnder_eq] using hlim
      · have hev : ∀ k : ℕ, F_part k z = 0 := by
          intro k
          induction k with
          | zero => rfl
          | succ m ih =>
            have hnotB : z ∉ B m := fun hBm ↦ hex ⟨m, hBm.1⟩
            dsimp only [F_part]
            split_ifs
            exact ih
        have hlim : Tendsto (fun k ↦ F_part k z) atTop (𝓝 0) :=
          tendsto_atTop_of_eventually_const (i₀ := 0) fun k _ ↦ hev k
        simpa [F, hlim.limUnder_eq] using hlim
    refine ⟨F, measurable_of_tendsto_metrizable hF_part_meas (tendsto_pi_nhds.2 hF_conv),
      fun z hz ↦ ?_⟩
    obtain ⟨u, huS⟩ := hz
    obtain ⟨k, hk⟩ := exists_nat_gt (⨆ i : Fin p, |u i|)
    have hzA : z ∈ A k := by
      refine ⟨u, huS, fun i _ ↦ ?_⟩
      have hui : |u i| ≤ ⨆ j : Fin p, |u j| :=
        le_ciSup (Set.finite_range (fun j : Fin p ↦ |u j|)).bddAbove i
      have hle : |u i| ≤ (k : ℝ) + 1 := by linarith
      rw [abs_le] at hle
      simpa [dyadicBox, dyadicBounds] using hle
    have hex : ∃ m : ℕ, z ∈ A m := ⟨k, hzA⟩
    set k₀ := Nat.find hex
    have hk₀_B : z ∈ B k₀ := ⟨Nat.find_spec hex, by
      simp only [mem_iUnion, exists_prop, not_exists, not_and]
      exact fun j hj hAj ↦ Nat.find_min hex hj hAj⟩
    have hev : ∀ m ≥ k₀ + 1, F_part m z = g k₀ z := by
      intro m hm
      induction hm with
      | refl => dsimp only [F_part]; exact ite_eq_left hk₀_B
      | @step m' hm' ih =>
        have hnotB : z ∉ B m' := fun hBm' ↦ hBm'.2 (mem_iUnion.2 ⟨k₀,
          mem_iUnion.2 ⟨Nat.lt_of_succ_le hm', Nat.find_spec hex⟩⟩)
        dsimp only [F_part]
        split_ifs
        exact ih
    have hF_eq : F z = g k₀ z :=
      (tendsto_atTop_of_eventually_const hev).limUnder_eq
    rw [hF_eq]
    exact (hg_prop k₀).2 z (Nat.find_spec hex)

end DyadicBorelSelection

section SharpExistence

universe u v

variable {H₁ : Type u} {H₂ : Type v}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- **Sharp existence of coupled dual subgradient flow solutions (Proposition 4.1)**: when `H₁` is
finite-dimensional and `(J, A)` is jointly sublevel-bounded (`IsJointlySublevelBounded J A`),
every proper, convex, lsc regularizer `J` satisfying `HasDualChainRule J A` admits a coupled
solution `(x, y)` of `IsDualSubgradientFlowSol J A fδ x y` (with locally Bochner-integrable primal
trajectory `x`) from any initial datum `y₀` with `∂D_δ(y₀)` nonempty, for arbitrary real Hilbert
space `H₂`. -/
theorem exists_isDualSubgradientFlowSol
    [FiniteDimensional ℝ H₁]
    {J : H₁ → EReal} (hJ : IsProperConvexLsc J)
    {A : H₁ →L[ℝ] H₂} {fδ y₀ : H₂}
    (hcoerc : IsJointlySublevelBounded J A)
    (hchain : HasDualChainRule J A)
    (hy₀ : (TauCeti.subdifferential (innerₗ H₂) (inexactDual J A fδ) y₀).Nonempty) :
    ∃ (x : ℝ → H₁) (y : ℝ → H₂),
      y 0 = y₀ ∧
      IsDualSubgradientFlowSol J A fδ x y ∧
      (∀ t : ℝ, 0 ≤ t →
        (TauCeti.subdifferential (innerₗ H₂) (inexactDual J A fδ) (y t)).Nonempty) ∧
      ConvexOn ℝ (Ici (0 : ℝ)) (fun t ↦ (inexactDual J A fδ (y t)).toReal) ∧
      AntitoneOn (fun t ↦ (inexactDual J A fδ (y t)).toReal) (Ici (0 : ℝ)) ∧
      (∀ T : ℝ, 0 ≤ T →
        AbsolutelyContinuousOnInterval (fun t ↦ (inexactDual J A fδ (y t)).toReal) 0 T) ∧
      (∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
        HasDerivAt (fun s ↦ (inexactDual J A fδ (y s)).toReal) (-‖A (x t) - fδ‖ ^ 2) t) ∧
      (∀ (x' : ℝ → H₁) (y' : ℝ → H₂),
        IsDualSubgradientFlowSol J A fδ x' y' → y' 0 = y₀ → ∀ t : ℝ, 0 ≤ t → y' t = y t) := by
  obtain ⟨hφ_prop, hφ_conv, hφ_lsc⟩ := hJ.inexactDual_isProper_convex_lsc A fδ y₀ hy₀
  obtain ⟨y, hy0, _, hlip, hsub, hderiv, hE_conv, hE_anti, hE_ac, hE_deriv, _⟩ :=
    GradientFlow.existsUnique_brezis_subgradientFlow hφ_prop hφ_conv hφ_lsc hy₀
  set w : ℝ → H₂ := fun t ↦ TauCeti.minimalSubgradient 0 (inexactDual J A fδ) (y t)
  set E : ℝ → ℝ := fun t ↦ (inexactDual J A fδ (y t)).toReal
  have hw_le : ∀ t : ℝ, 0 ≤ t → ‖w t‖ ≤ ‖w 0‖ := fun t ht ↦ by
    simpa [w, hy0] using (hsub t ht).2
  have hw_mem : ∀ t : ℝ, 0 ≤ t →
      w t ∈ TauCeti.subdifferential (innerₗ H₂) (inexactDual J A fδ) (y t) := by
    intro t ht
    have hne' : (TauCeti.strongSubdifferential 0 (inexactDual J A fδ) (y t)).Nonempty := by
      rw [TauCeti.strongSubdifferential_zero]
      exact (hsub t ht).1
    have hmem' := TauCeti.minimalSubgradient_mem hne'
    rwa [TauCeti.strongSubdifferential_zero] at hmem'
  set p : ℕ := Module.finrank ℝ H₁
  let b : Module.Basis (Fin p) ℝ H₁ := Module.finBasis ℝ H₁
  let e : H₁ ≃L[ℝ] (Fin p → ℝ) := b.equivFun.toContinuousLinearEquiv
  have hrange_inj : ∀ {u v : H₂}, u ∈ Set.range A → v ∈ Set.range A →
      (∀ i : Fin p, ⟪u, A (b i)⟫_ℝ = ⟪v, A (b i)⟫_ℝ) → u = v := by
    rintro u v ⟨x₁, rfl⟩ ⟨x₂, rfl⟩ hinner
    have hdiff : A x₁ - A x₂ = ∑ i : Fin p, b.repr (x₁ - x₂) i • A (b i) := by
      rw [← map_sub, ← b.sum_repr (x₁ - x₂), map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul]
      exact congrArg (fun x : H₁ ↦ (b.repr x) i • A (b i)) (b.sum_repr (x₁ - x₂)).symm
    have hnorm0 : ⟪A x₁ - A x₂, A x₁ - A x₂⟫_ℝ = 0 := by
      conv_lhs => rw [hdiff]
      rw [sum_inner]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [real_inner_smul_left, ← hdiff, real_inner_comm (A x₁ - A x₂) (A (b i)), inner_sub_left,
        hinner i, sub_self, mul_zero]
    exact sub_eq_zero.1 (inner_self_eq_zero.1 hnorm0)
  let S : (ℝ × ℝ × (Fin p → ℝ)) → Set (Fin p → ℝ) := fun z ↦
    {u : Fin p → ℝ | J (e.symm u) ≤ ((-z.1 + z.2.1 : ℝ) : EReal) ∧
      ∀ i : Fin p, ⟪A (e.symm u), A (b i)⟫_ℝ = z.2.2 i}
  have hS_closed : IsClosed {q : (ℝ × ℝ × (Fin p → ℝ)) × (Fin p → ℝ) | q.2 ∈ S q.1} := by
    have hlsc_shift : LowerSemicontinuous
        (fun q : (ℝ × ℝ × (Fin p → ℝ)) × (Fin p → ℝ) ↦
          J (e.symm q.2) + ((q.1.1 - q.1.2.1 : ℝ) : EReal)) :=
      lowerSemicontinuous_add_coe_real
        (hJ.lowerSemicontinuous.comp (e.symm.continuous.comp continuous_snd))
        (fun q ↦ hJ.ne_bot _) (by fun_prop)
    have hsub1 : {q : (ℝ × ℝ × (Fin p → ℝ)) × (Fin p → ℝ) |
        J (e.symm q.2) ≤ ((-q.1.1 + q.1.2.1 : ℝ) : EReal)} =
        {q | J (e.symm q.2) + ((q.1.1 - q.1.2.1 : ℝ) : EReal) ≤ 0} := by
      ext q
      simp only [mem_ofPred_eq]
      cases hJval : J (e.symm q.2) using EReal.rec with
      | bot => exact absurd hJval (hJ.ne_bot _)
      | top =>
        rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
        simp
      | coe r =>
        rw [← EReal.coe_add, ← EReal.coe_zero, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
        constructor <;> intro h <;> linarith
    have heq_set : {q : (ℝ × ℝ × (Fin p → ℝ)) × (Fin p → ℝ) | q.2 ∈ S q.1} =
        {q | J (e.symm q.2) + ((q.1.1 - q.1.2.1 : ℝ) : EReal) ≤ 0} ∩
          ⋂ i : Fin p, {q | ⟪A (e.symm q.2), A (b i)⟫_ℝ = q.1.2.2 i} := by
      ext q
      simp only [mem_ofPred_eq, S, mem_inter_iff, mem_iInter]
      have hiff : J (e.symm q.2) ≤ ((-q.1.1 + q.1.2.1 : ℝ) : EReal) ↔
          J (e.symm q.2) + ((q.1.1 - q.1.2.1 : ℝ) : EReal) ≤ 0 := by
        simpa using Set.ext_iff.1 hsub1 q
      rw [hiff]
    rw [heq_set]
    exact (hlsc_shift.isClosed_preimage 0).inter
      (isClosed_iInter fun i ↦ isClosed_eq (by fun_prop) (by fun_prop))
  obtain ⟨F, hF_meas, hF_mem⟩ := exists_measurable_selector_of_closed_graph hS_closed
  let Z_exact : ℝ → ℝ × ℝ × (Fin p → ℝ) := fun t ↦
    (E t, ⟪y t, w t⟫_ℝ, fun i ↦ ⟪fδ - w t, A (b i)⟫_ℝ)
  have hS_ne : ∀ t : ℝ, 0 ≤ t → (S (Z_exact t)).Nonempty := by
    intro t ht
    have hmem_neg : -(-w t) ∈ TauCeti.subdifferential (innerₗ H₂) (inexactDual J A fδ) (y t) := by
      rw [neg_neg]; exact hw_mem t ht
    rw [mem_neg_subdifferential_inexactDual_iff hchain fδ (y t) (-w t)] at hmem_neg
    obtain ⟨x₀, hx₀_conj, hx₀_A⟩ := hmem_neg
    have hx₀_J : -(ContinuousLinearMap.adjoint A (y t)) ∈
        TauCeti.subdifferential (innerₗ H₁) J x₀ :=
      hJ.mem_subdifferential_conjugate_iff.1 hx₀_conj
    have hAx₀ : A x₀ = fδ - w t := by
      calc
        A x₀ = (A x₀ - fδ) + fδ := by abel
        _ = -w t + fδ := by rw [← hx₀_A]
        _ = fδ - w t := by abel
    have hfy :=
      TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential (innerₗ H₁) hx₀_J
    rw [innerₗ_apply_apply, inner_neg_right, ContinuousLinearMap.adjoint_inner_right,
      hAx₀, inner_sub_left] at hfy
    have hE_eq : E t =
        (TauCeti.fenchelConjugate (innerₗ H₁) J (-(ContinuousLinearMap.adjoint A (y t)))).toReal +
          ⟪fδ, y t⟫_ℝ :=
      inexactDual_toReal_of_mem_subdifferential hx₀_J
    have hJx₀_top : J x₀ ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H₁) hx₀_J
    have hJx₀_val : (J x₀).toReal = -E t + ⟪y t, w t⟫_ℝ := by
      rw [real_inner_comm (y t) (w t)] at hfy
      linarith
    refine ⟨e x₀, ?_, ?_⟩
    · simp only [Z_exact, ContinuousLinearEquiv.symm_apply_apply]
      rw [← EReal.coe_toReal hJx₀_top (hJ.ne_bot x₀), hJx₀_val]
    · intro i
      simp only [Z_exact, ContinuousLinearEquiv.symm_apply_apply, hAx₀]
  have hS_spec : ∀ {t : ℝ}, 0 ≤ t → ∀ {u : Fin p → ℝ}, u ∈ S (Z_exact t) →
      A (e.symm u) = fδ - w t ∧
        e.symm u ∈ TauCeti.subdifferential (innerₗ H₁) (TauCeti.fenchelConjugate (innerₗ H₁) J)
          (-(ContinuousLinearMap.adjoint A (y t))) := by
    intro t ht u hu
    have hmem_neg : -(-w t) ∈ TauCeti.subdifferential (innerₗ H₂) (inexactDual J A fδ) (y t) := by
      rw [neg_neg]; exact hw_mem t ht
    rw [mem_neg_subdifferential_inexactDual_iff hchain fδ (y t) (-w t)] at hmem_neg
    obtain ⟨x₀, hx₀_conj, hx₀_A⟩ := hmem_neg
    have hx₀_J : -(ContinuousLinearMap.adjoint A (y t)) ∈
        TauCeti.subdifferential (innerₗ H₁) J x₀ :=
      hJ.mem_subdifferential_conjugate_iff.1 hx₀_conj
    have hAx₀ : A x₀ = fδ - w t := by
      calc
        A x₀ = (A x₀ - fδ) + fδ := by abel
        _ = -w t + fδ := by rw [← hx₀_A]
        _ = fδ - w t := by abel
    have hAu_eq : A (e.symm u) = fδ - w t :=
      hrange_inj ⟨e.symm u, rfl⟩ ⟨x₀, hAx₀⟩ fun i ↦ by
        have hui := hu.2 i
        dsimp only [Z_exact] at hui
        rw [hui, ← hAx₀]
    refine ⟨hAu_eq, ?_⟩
    rw [hJ.mem_subdifferential_conjugate_iff]
    have hJu_top : J (e.symm u) ≠ ⊤ := by
      intro htop
      have h1 := hu.1
      rw [htop] at h1
      exact top_le_iff.1 h1 |> EReal.coe_ne_top _
    have hJu_le : (J (e.symm u)).toReal ≤ -E t + ⟪y t, w t⟫_ℝ := by
      have h1 := hu.1
      rw [← EReal.coe_toReal hJu_top (hJ.ne_bot _), EReal.coe_le_coe_iff] at h1
      exact h1
    have hJstar_top :
        TauCeti.fenchelConjugate (innerₗ H₁) J (-(ContinuousLinearMap.adjoint A (y t))) ≠ ⊤ :=
      TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ H₁) hx₀_J
    have hE_eq : E t =
        (TauCeti.fenchelConjugate (innerₗ H₁) J (-(ContinuousLinearMap.adjoint A (y t)))).toReal +
          ⟪fδ, y t⟫_ℝ :=
      inexactDual_toReal_of_mem_subdifferential hx₀_J
    have hfy_le := TauCeti.le_toReal_add_toReal_fenchelConjugate
      (B := innerₗ H₁) hJu_top hJstar_top
    rw [innerₗ_apply_apply, inner_neg_right, ContinuousLinearMap.adjoint_inner_right,
      hAu_eq, inner_sub_left, real_inner_comm (y t) (w t)] at hfy_le
    have hfy_eq : (J (e.symm u)).toReal +
        (TauCeti.fenchelConjugate (innerₗ H₁) J (-(ContinuousLinearMap.adjoint A (y t)))).toReal =
        ⟪-(ContinuousLinearMap.adjoint A (y t)), e.symm u⟫_ℝ := by
      rw [inner_neg_left, ContinuousLinearMap.adjoint_inner_left, hAu_eq, inner_sub_right,
        real_inner_comm fδ (y t)]
      linarith
    rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H₁) (hJ.ne_bot) hJu_top]
    intro x' hx'_top
    have hfy' := TauCeti.le_toReal_add_toReal_fenchelConjugate (B := innerₗ H₁) hx'_top hJstar_top
    rw [innerₗ_apply_apply] at hfy' ⊢
    rw [inner_sub_left, real_inner_comm (-(ContinuousLinearMap.adjoint A (y t))) (e.symm u)]
    linarith
  let x : ℝ → H₁ := fun t ↦ e.symm (F (Z_exact t))
  have hx_S : ∀ t : ℝ, 0 ≤ t → F (Z_exact t) ∈ S (Z_exact t) := fun t ht ↦
    hF_mem (Z_exact t) (hS_ne t ht)
  have hx_prop : ∀ t : ℝ, 0 ≤ t →
      x t ∈ TauCeti.subdifferential (innerₗ H₁) (TauCeti.fenchelConjugate (innerₗ H₁) J)
        (-(ContinuousLinearMap.adjoint A (y t))) ∧ A (x t) - fδ = -w t := by
    intro t ht
    obtain ⟨hA_eq, hmem_x⟩ := hS_spec ht (hx_S t ht)
    refine ⟨hmem_x, ?_⟩
    dsimp only [x]
    rw [hA_eq]
    abel
  have hx_int : ∀ T : ℝ, 0 ≤ T → IntegrableOn x (Icc 0 T) volume := by
    intro T hT
    let v : ℕ → ℝ → H₂ := fun n t ↦ -(((n : ℝ) + 1) • (y (t + ((n : ℝ) + 1)⁻¹) - y t))
    let Z_approx : ℕ → ℝ → ℝ × ℝ × (Fin p → ℝ) := fun n t ↦
      (E t, ⟪y t, v n t⟫_ℝ, fun i ↦ ⟪fδ - v n t, A (b i)⟫_ℝ)
    have hZ_approx_cont : ∀ n : ℕ, ContinuousOn (Z_approx n) (Icc 0 T) := by
      intro n
      have hE_cont : ContinuousOn E (Icc 0 T) := by
        have hac := (hE_ac T hT).continuousOn
        rwa [uIcc_of_le hT] at hac
      have hy_cont : ContinuousOn y (Icc 0 T) :=
        hlip.continuousOn.mono Icc_subset_Ici_self
      have hy_shift_cont : ContinuousOn (fun t : ℝ ↦ y (t + ((n : ℝ) + 1)⁻¹)) (Icc 0 T) := by
        refine hlip.continuousOn.comp (continuous_id.add continuous_const).continuousOn ?_
        intro t ht
        exact mem_Ici.2 (add_nonneg ht.1 (by positivity))
      have hv_cont : ContinuousOn (v n) (Icc 0 T) :=
        ((hy_shift_cont.sub hy_cont).const_smul ((n : ℝ) + 1)).neg
      refine hE_cont.prodMk ((hy_cont.inner hv_cont).prodMk ?_)
      rw [continuousOn_pi]
      intro i
      exact (continuousOn_const.sub hv_cont).inner continuousOn_const
    have hZ_ae_lim : ∀ᵐ t ∂volume.restrict (Icc 0 T),
        Tendsto (fun n ↦ Z_approx n t) atTop (𝓝 (Z_exact t)) := by
      have hdiff_ae : ∀ᵐ t ∂volume.restrict (Icc 0 T), 0 < t ∧ HasDerivAt y (-w t) t := by
        have hpos : ∀ᵐ t ∂volume.restrict (Icc 0 T), 0 < t := by
          rw [ae_restrict_iff' measurableSet_Icc]
          have hne0 : ∀ᵐ t : ℝ, t ≠ 0 := by rw [ae_iff]; simp
          filter_upwards [hne0] with t hne ht
          exact lt_of_le_of_ne ht.1 hne.symm
        have hd_res : ∀ᵐ t ∂volume.restrict (Icc 0 T), 0 < t → HasDerivAt y (-w t) t := by
          rw [ae_restrict_iff' measurableSet_Ioi] at hderiv
          rw [ae_restrict_iff' measurableSet_Icc]
          filter_upwards [hderiv] with t ht _ htpos
          exact ht htpos
        filter_upwards [hpos, hd_res] with t h1 h2
        exact ⟨h1, h2 h1⟩
      filter_upwards [hdiff_ae] with t ⟨_, hd⟩
      have hslope : Tendsto (fun h : ℝ ↦ h⁻¹ • (y (t + h) - y t)) (𝓝[≠] 0) (𝓝 (-w t)) :=
        hasDerivAt_iff_tendsto_slope_zero.1 hd
      have hstep_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
          Eventually.of_forall fun n ↦ ?_⟩
        exact inv_ne_zero (by positivity)
      have hv_lim : Tendsto (fun n ↦ v n t) atTop (𝓝 (w t)) := by
        have h1 := (hslope.comp hstep_lim).neg
        simpa [v, inv_inv, neg_neg] using h1
      refine tendsto_const_nhds.prodMk_nhds
        ((tendsto_const_nhds.inner hv_lim).prodMk_nhds (tendsto_pi_nhds.2 fun i ↦ ?_))
      exact (tendsto_const_nhds.sub hv_lim).inner tendsto_const_nhds
    have hZ_meas : AEStronglyMeasurable Z_exact (volume.restrict (Icc 0 T)) :=
      aestronglyMeasurable_of_tendsto_ae atTop
        (fun n ↦ (hZ_approx_cont n).aestronglyMeasurable measurableSet_Icc) hZ_ae_lim
    have hx_meas : AEStronglyMeasurable x (volume.restrict (Icc 0 T)) :=
      e.symm.continuous.comp_aestronglyMeasurable
        (hF_meas.comp_aemeasurable hZ_meas.aemeasurable).aestronglyMeasurable
    set M₁ : ℝ := -E T + (‖y 0‖ + ‖w 0‖ * T) * ‖w 0‖
    set M₂ : ℝ := ‖fδ‖ + ‖w 0‖
    obtain ⟨R, hR⟩ := hcoerc M₁ M₂
    refine IntegrableOn.of_bound measure_Icc_lt_top hx_meas (max R 0) ?_
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards with t ht
    refine (hR (x t) ?_ ?_).trans (le_max_left R 0)
    · have hJx := (hx_S t ht.1).1
      have hET : E T ≤ E t := hE_anti ht.1 (mem_Ici.2 hT) ht.2
      have hyt : ‖y t‖ ≤ ‖y 0‖ + ‖w 0‖ * T := by
        have hdist := hlip.dist_le_mul t ht.1 0 le_rfl
        rw [dist_eq_norm, Real.dist_eq, sub_zero, abs_of_nonneg ht.1, coe_nnNorm] at hdist
        have hdist' : ‖y t - y 0‖ ≤ ‖w 0‖ * t := by
          simpa [w, hy0] using hdist
        have hmul : ‖w 0‖ * t ≤ ‖w 0‖ * T := mul_le_mul_of_nonneg_left ht.2 (norm_nonneg _)
        calc
          ‖y t‖ = ‖y 0 + (y t - y 0)‖ := by abel_nf
          _ ≤ ‖y 0‖ + ‖y t - y 0‖ := norm_add_le _ _
          _ ≤ ‖y 0‖ + ‖w 0‖ * T := by linarith
      have hwt : ‖w t‖ ≤ ‖w 0‖ := hw_le t ht.1
      have hinner_le : ⟪y t, w t⟫_ℝ ≤ (‖y 0‖ + ‖w 0‖ * T) * ‖w 0‖ := by
        calc
          ⟪y t, w t⟫_ℝ ≤ ‖y t‖ * ‖w t‖ := real_inner_le_norm _ _
          _ ≤ (‖y 0‖ + ‖w 0‖ * T) * ‖w 0‖ :=
            mul_le_mul hyt hwt (norm_nonneg _) (by positivity)
      refine hJx.trans ?_
      rw [EReal.coe_le_coe_iff]
      dsimp only [Z_exact, M₁]
      linarith
    · have hAx : A (x t) = fδ - w t := by
        calc
          A (x t) = (A (x t) - fδ) + fδ := by abel
          _ = -w t + fδ := by rw [(hx_prop t ht.1).2]
          _ = fδ - w t := by abel
      rw [hAx]
      calc
        ‖fδ - w t‖ ≤ ‖fδ‖ + ‖w t‖ := norm_sub_le _ _
        _ ≤ ‖fδ‖ + ‖w 0‖ := add_le_add_right (hw_le t ht.1) _
  have hsol : IsDualSubgradientFlowSol J A fδ x y :=
    { lipschitz_y := ⟨_, hlip⟩
      primal_mem := fun t ht ↦ (hx_prop t ht).1
      bounded_vel := ⟨‖w 0‖₊, fun t ht ↦ by
        rw [(hx_prop t ht).2, norm_neg, coe_nnNorm]
        exact hw_le t ht⟩
      integrable_x := hx_int
      ae_hasDerivAt_y := by
        rw [ae_restrict_iff' measurableSet_Ioi] at hderiv ⊢
        filter_upwards [hderiv] with t ht (htpos : 0 < t)
        rw [(hx_prop t htpos.le).2]
        exact ht htpos }
  refine ⟨x, y, hy0, hsol, fun t ht ↦ (hsub t ht).1, hE_conv, hE_anti, hE_ac, ?_, ?_⟩
  · rw [ae_restrict_iff' measurableSet_Ioi] at hE_deriv ⊢
    filter_upwards [hE_deriv] with t ht (htpos : 0 < t)
    rw [(hx_prop t htpos.le).2, norm_neg]
    exact ht htpos
  · intro x' y' hsol' hy'0 t ht
    exact dualSubgradientFlow_unique hsol' hsol (hy'0.trans hy0.symm) ht

/-- Convenience corollary of `exists_isDualSubgradientFlowSol` when `J` is sublevel-bounded
(`IsSublevelBounded J`). -/
theorem exists_isDualSubgradientFlowSol_of_sublevelBounded
    [FiniteDimensional ℝ H₁]
    {J : H₁ → EReal} (hJ : IsProperConvexLsc J) (hsub : IsSublevelBounded J)
    {A : H₁ →L[ℝ] H₂} {fδ y₀ : H₂}
    (hchain : HasDualChainRule J A)
    (hy₀ : (TauCeti.subdifferential (innerₗ H₂) (inexactDual J A fδ) y₀).Nonempty) :
    ∃ (x : ℝ → H₁) (y : ℝ → H₂),
      y 0 = y₀ ∧
      IsDualSubgradientFlowSol J A fδ x y ∧
      (∀ t : ℝ, 0 ≤ t →
        (TauCeti.subdifferential (innerₗ H₂) (inexactDual J A fδ) (y t)).Nonempty) ∧
      ConvexOn ℝ (Ici (0 : ℝ)) (fun t ↦ (inexactDual J A fδ (y t)).toReal) ∧
      AntitoneOn (fun t ↦ (inexactDual J A fδ (y t)).toReal) (Ici (0 : ℝ)) ∧
      (∀ T : ℝ, 0 ≤ T →
        AbsolutelyContinuousOnInterval (fun t ↦ (inexactDual J A fδ (y t)).toReal) 0 T) ∧
      (∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
        HasDerivAt (fun s ↦ (inexactDual J A fδ (y s)).toReal) (-‖A (x t) - fδ‖ ^ 2) t) ∧
      (∀ (x' : ℝ → H₁) (y' : ℝ → H₂),
        IsDualSubgradientFlowSol J A fδ x' y' → y' 0 = y₀ → ∀ t : ℝ, 0 ≤ t → y' t = y t) :=
  exists_isDualSubgradientFlowSol hJ (IsSublevelBounded.isJointlySublevelBounded hsub A) hchain hy₀

/-- Convenience corollary of `exists_isDualSubgradientFlowSol` when `J` is finite-valued,
`μ`-strongly convex (`μ > 0`), and admits a primal–dual KKT solution `(xbar, ybar)`. -/
theorem exists_isDualSubgradientFlowSol_of_strongConvexOn
    [FiniteDimensional ℝ H₁]
    {J : H₁ → EReal} (hJ : IsProperConvexLsc J)
    {μ : ℝ} (hμ : 0 < μ)
    (hsc : StrongConvexOn univ μ (fun z ↦ (J z).toReal))
    (hJ_top : ∀ z : H₁, J z ≠ ⊤)
    {A : H₁ →L[ℝ] H₂} {f fδ y₀ : H₂} {xbar : H₁} {ybar : H₂}
    (hpd : IsPrimalDualSol J A f xbar ybar)
    (hchain : HasDualChainRule J A)
    (hy₀ : (TauCeti.subdifferential (innerₗ H₂) (inexactDual J A fδ) y₀).Nonempty) :
    ∃ (x : ℝ → H₁) (y : ℝ → H₂),
      y 0 = y₀ ∧
      IsDualSubgradientFlowSol J A fδ x y ∧
      (∀ t : ℝ, 0 ≤ t →
        (TauCeti.subdifferential (innerₗ H₂) (inexactDual J A fδ) (y t)).Nonempty) ∧
      ConvexOn ℝ (Ici (0 : ℝ)) (fun t ↦ (inexactDual J A fδ (y t)).toReal) ∧
      AntitoneOn (fun t ↦ (inexactDual J A fδ (y t)).toReal) (Ici (0 : ℝ)) ∧
      (∀ T : ℝ, 0 ≤ T →
        AbsolutelyContinuousOnInterval (fun t ↦ (inexactDual J A fδ (y t)).toReal) 0 T) ∧
      (∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
        HasDerivAt (fun s ↦ (inexactDual J A fδ (y s)).toReal) (-‖A (x t) - fδ‖ ^ 2) t) ∧
      (∀ (x' : ℝ → H₁) (y' : ℝ → H₂),
        IsDualSubgradientFlowSol J A fδ x' y' → y' 0 = y₀ → ∀ t : ℝ, 0 ≤ t → y' t = y t) :=
  exists_isDualSubgradientFlowSol hJ
    (IsSublevelBounded.isJointlySublevelBounded
      (isSublevelBounded_of_strongConvexOn hJ hμ hsc hJ_top
        ⟨xbar, -(ContinuousLinearMap.adjoint A ybar), hpd.subgrad⟩) A)
    hchain hy₀

end SharpExistence

end Papers.arxiv_2305_06682
