module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meyer Scetbon, Michal Klein, Giovanni
   Palla, Marco Cuturi, "Unbalanced Low-rank Optimal Transport Solvers", arXiv:2305.19727 (v1),
   https://arxiv.org/abs/2305.19727v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19727.Duality

/-!
# Unbalanced Low-Rank Optimal Transport: Generic Convex Regularizer Duality

This module formalizes the extension of Proposition 1 to generic
proper convex marginal regularizers `F₁, F₂ : (α → ℝ) → EReal`, including Fenchel–Young
subdifferential characterization (`InFenchelSubdiff`), exact real-valued primal–dual gap,
unconditional `EReal` weak duality, KKT equivalence, specialization to KL marginal penalties,
and the explicit Fenchel conjugate of linear translation multiplier penalties, for
*Unbalanced Low-rank Optimal Transport Solvers* (`arXiv:2305.19727v1`).

## Source correspondence

- `sections/contrib.tex`:
  - Remark extending Proposition 1 to generic convex regularizers $F_{\tau_1, a}, F_{\tau_2, b}$
    (lines 61–63): `vecDualPairing`, `generalBarycenterPrimalObj`, `generalBarycenterDualObj`,
    `InFenchelSubdiff`, `inFenchelSubdiff_iff_add_fenchelConjugate_eq`,
    `generalBarycenterPrimalObj_sub_generalBarycenterDualObj_real`,
    `generalBarycenterDualObj_le_generalBarycenterPrimalObj`,
    `generalBarycenterPrimalObj_eq_generalBarycenterDualObj_iff`,
    `generalBarycenterObj_klPenalty_eq`.
- `sections/appendix.tex`:
  - Appendix C.1 extension to generic convex marginal penalties and linear translation penalties
    (lines 222–262): `fenchelConjugate_neg_dotProduct_eq`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Real
open scoped BigOperators Matrix InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2305_19727

/-! ### Extension to Generic Convex Regularizers (`contrib.tex` Remark & App. C.1) -/

section GenericConvexRegularizers

variable {ι κ ρ : Type*} [Fintype ι] [Fintype κ]

/-- Canonical Euclidean dot-product bilinear pairing `(x, y) ↦ x ⬝ᵥ y` on `α → ℝ` for
`TauCeti.fenchelConjugate`. -/
def vecDualPairing (α : Type*) [Fintype α] : (α → ℝ) →ₗ[ℝ] (α → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y : α → ℝ ↦ x ⬝ᵥ y)
    (fun _ _ _ ↦ add_dotProduct _ _ _)
    (fun _ _ _ ↦ smul_dotProduct _ _ _)
    (fun _ _ _ ↦ dotProduct_add _ _ _)
    (fun _ _ _ ↦ dotProduct_smul _ _ _)

@[simp, grind =]
theorem vecDualPairing_apply {α : Type*} [Fintype α] (x y : α → ℝ) :
    vecDualPairing α x y = x ⬝ᵥ y := (rfl)

/-- Generic proximal KL barycenter primal objective
`1 / γ * KL(ζ, ξ) + F₁(Q 1_r) + F₂(R 1_r)` for extended-real marginal regularizers `F₁, F₂`. -/
def generalBarycenterPrimalObj [Fintype ρ] (γ : ℝ)
    (F₁ : (ι → ℝ) → EReal) (F₂ : (κ → ℝ) → EReal)
    (Ξ₁ : Matrix ι ρ ℝ) (Ξ₂ : Matrix κ ρ ℝ) (ξ₃ : ρ → ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) : EReal :=
  (((1 / γ) * klDivTuple Q Ξ₁ R Ξ₂ g ξ₃ : ℝ) : EReal) + F₁ Q.rowSum + F₂ R.rowSum

theorem generalBarycenterPrimalObj_def [Fintype ρ] (γ : ℝ)
    (F₁ : (ι → ℝ) → EReal) (F₂ : (κ → ℝ) → EReal)
    (Ξ₁ : Matrix ι ρ ℝ) (Ξ₂ : Matrix κ ρ ℝ) (ξ₃ : ρ → ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) :
    generalBarycenterPrimalObj γ F₁ F₂ Ξ₁ Ξ₂ ξ₃ Q R g =
      (((1 / γ) * klDivTuple Q Ξ₁ R Ξ₂ g ξ₃ : ℝ) : EReal) + F₁ Q.rowSum + F₂ R.rowSum := (rfl)

/-- Generic proximal KL barycenter dual objective using `TauCeti.fenchelConjugate`:
`-F₁^*(-f₁) - F₂^*(-f₂) - (1 / γ) (⟨exp(γ(f₁ ⊕ h₁)) - 1, Ξ₁⟩ +
  ⟨exp(γ(f₂ ⊕ h₂)) - 1, Ξ₂⟩ + ⟨exp(-γ(h₁ + h₂)) - 1, ξ₃⟩)`. -/
def generalBarycenterDualObj [Fintype ρ] (γ : ℝ)
    (F₁ : (ι → ℝ) → EReal) (F₂ : (κ → ℝ) → EReal)
    (Ξ₁ : Matrix ι ρ ℝ) (Ξ₂ : Matrix κ ρ ℝ) (ξ₃ : ρ → ℝ)
    (f₁ : ι → ℝ) (h₁ : ρ → ℝ) (f₂ : κ → ℝ) (h₂ : ρ → ℝ) : EReal :=
  (-TauCeti.fenchelConjugate (vecDualPairing ι) F₁ (-f₁) +
      (-TauCeti.fenchelConjugate (vecDualPairing κ) F₂ (-f₂))) +
    ((-((1 / γ) * ⟪Matrix.of fun i l ↦ Real.exp (γ * (f₁ i + h₁ l)) - 1, Ξ₁⟫_ℝ +
      (1 / γ) * ⟪Matrix.of fun j l ↦ Real.exp (γ * (f₂ j + h₂ l)) - 1, Ξ₂⟫_ℝ +
      (1 / γ) * ((fun l ↦ Real.exp (-γ * (h₁ l + h₂ l)) - 1) ⬝ᵥ ξ₃)) : ℝ) : EReal)

theorem generalBarycenterDualObj_def [Fintype ρ] (γ : ℝ)
    (F₁ : (ι → ℝ) → EReal) (F₂ : (κ → ℝ) → EReal)
    (Ξ₁ : Matrix ι ρ ℝ) (Ξ₂ : Matrix κ ρ ℝ) (ξ₃ : ρ → ℝ)
    (f₁ : ι → ℝ) (h₁ : ρ → ℝ) (f₂ : κ → ℝ) (h₂ : ρ → ℝ) :
    generalBarycenterDualObj γ F₁ F₂ Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂ =
      (-TauCeti.fenchelConjugate (vecDualPairing ι) F₁ (-f₁) +
          (-TauCeti.fenchelConjugate (vecDualPairing κ) F₂ (-f₂))) +
        ((-((1 / γ) * ⟪Matrix.of fun i l ↦ Real.exp (γ * (f₁ i + h₁ l)) - 1, Ξ₁⟫_ℝ +
          (1 / γ) * ⟪Matrix.of fun j l ↦ Real.exp (γ * (f₂ j + h₂ l)) - 1, Ξ₂⟫_ℝ +
          (1 / γ) * ((fun l ↦ Real.exp (-γ * (h₁ l + h₂ l)) - 1) ⬝ᵥ ξ₃)) : ℝ) : EReal) :=
  (rfl)

/-- Convex subdifferential membership `y ∈ ∂ F(x)` for `F : (α → ℝ) → EReal`:
`∀ x', F x + ((x' ⬝ᵥ y - x ⬝ᵥ y : ℝ) : EReal) ≤ F x'`. -/
def InFenchelSubdiff {α : Type*} [Fintype α] (F : (α → ℝ) → EReal) (x y : α → ℝ) : Prop :=
  ∀ x' : α → ℝ, F x + ((x' ⬝ᵥ y - x ⬝ᵥ y : ℝ) : EReal) ≤ F x'

theorem inFenchelSubdiff_def {α : Type*} [Fintype α] (F : (α → ℝ) → EReal) (x y : α → ℝ) :
    InFenchelSubdiff F x y =
      ∀ x' : α → ℝ, F x + ((x' ⬝ᵥ y - x ⬝ᵥ y : ℝ) : EReal) ≤ F x' := (rfl)

/-- Fenchel–Young equality characterization of the convex subdifferential `y ∈ ∂ F(x)`:
when `F` never takes `⊥` and `F x ≠ ⊤`, `y ∈ ∂ F(x)` iff
`F x + F^* y = ⟨x, y⟩`. -/
theorem inFenchelSubdiff_iff_add_fenchelConjugate_eq {α : Type*} [Fintype α]
    {F : (α → ℝ) → EReal} (hF_bot : ∀ x', F x' ≠ ⊥) {x y : α → ℝ} (hx_top : F x ≠ ⊤) :
    InFenchelSubdiff F x y ↔
      F x + TauCeti.fenchelConjugate (vecDualPairing α) F y = ((x ⬝ᵥ y : ℝ) : EReal) := by
  have hfc_bot : TauCeti.fenchelConjugate (vecDualPairing α) F y ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (vecDualPairing α) hx_top y
  have hx_bot : F x ≠ ⊥ := hF_bot x
  constructor
  · intro hsub
    refine le_antisymm ?_ ?_
    · have hfc_le : TauCeti.fenchelConjugate (vecDualPairing α) F y ≤
          ((x ⬝ᵥ y : ℝ) : EReal) - F x := by
        refine TauCeti.fenchelConjugate_le (vecDualPairing α) fun x' ↦ ?_
        by_cases hx' : F x' = ⊤
        · simp [hx']
        · have hle := hsub x'
          have hfx_eq : F x = ((F x).toReal : EReal) := (EReal.coe_toReal hx_top hx_bot).symm
          have hfx'_eq : F x' = ((F x').toReal : EReal) :=
            (EReal.coe_toReal hx' (hF_bot x')).symm
          rw [hfx_eq, hfx'_eq] at hle ⊢
          rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hle
          rw [vecDualPairing_apply, ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
          linarith
      calc
        F x + TauCeti.fenchelConjugate (vecDualPairing α) F y ≤
            F x + (((x ⬝ᵥ y : ℝ) : EReal) - F x) := add_le_add_right hfc_le _
        _ = ((x ⬝ᵥ y : ℝ) : EReal) := by
            rw [← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_sub, ← EReal.coe_add]
            congr 1; ring
    · simpa only [vecDualPairing_apply] using
        TauCeti.le_add_fenchelConjugate (vecDualPairing α) hx_bot hfc_bot
  · intro heq x'
    by_cases hx' : F x' = ⊤
    · simp [hx']
    · have hle : ((x' ⬝ᵥ y : ℝ) : EReal) - F x' ≤
          TauCeti.fenchelConjugate (vecDualPairing α) F y :=
        TauCeti.sub_le_fenchelConjugate (vecDualPairing α) F x' y
      have hfc_top : TauCeti.fenchelConjugate (vecDualPairing α) F y ≠ ⊤ := by
        intro htop
        rw [htop, EReal.add_top_of_ne_bot hx_bot] at heq
        exact EReal.top_ne_coe _ heq
      have heq_r : (F x).toReal + (TauCeti.fenchelConjugate (vecDualPairing α) F y).toReal =
          x ⬝ᵥ y := by
        have h := congrArg EReal.toReal heq
        rwa [EReal.toReal_add hx_top hx_bot hfc_top hfc_bot, EReal.toReal_coe] at h
      have hle_r : x' ⬝ᵥ y - (F x').toReal ≤
          (TauCeti.fenchelConjugate (vecDualPairing α) F y).toReal := by
        have h := EReal.toReal_le_toReal hle
          (by rw [← EReal.coe_toReal hx' (hF_bot x'), ← EReal.coe_sub]; exact EReal.coe_ne_bot _)
          hfc_top
        rwa [← EReal.coe_toReal hx' (hF_bot x'), ← EReal.coe_sub, EReal.toReal_coe] at h
      rw [← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_toReal hx' (hF_bot x'),
        ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith

/-- Exact real-valued primal–dual gap decomposition for generic finite convex marginal
penalties `F₁, F₂`. -/
theorem generalBarycenterPrimalObj_sub_generalBarycenterDualObj_real [Fintype ρ]
    {γ : ℝ} (hγ : γ ≠ 0) (F₁ : (ι → ℝ) → EReal) (F₂ : (κ → ℝ) → EReal)
    {Ξ₁ : Matrix ι ρ ℝ} (hΞ₁ : IsPosMat Ξ₁) {Ξ₂ : Matrix κ ρ ℝ} (hΞ₂ : IsPosMat Ξ₂)
    {ξ₃ : ρ → ℝ} (hξ₃ : IsPosVec ξ₃) {Q : Matrix ι ρ ℝ} {R : Matrix κ ρ ℝ} {g : ρ → ℝ}
    (hζ : (Q, R, g) ∈ lowRankFactorSet ι κ ρ)
    (f₁ : ι → ℝ) (h₁ : ρ → ℝ) (f₂ : κ → ℝ) (h₂ : ρ → ℝ)
    (hF₁_bot : F₁ Q.rowSum ≠ ⊥) (hF₁_top : F₁ Q.rowSum ≠ ⊤)
    (hF₂_bot : F₂ R.rowSum ≠ ⊥) (hF₂_top : F₂ R.rowSum ≠ ⊤)
    (hFs₁_bot : TauCeti.fenchelConjugate (vecDualPairing ι) F₁ (-f₁) ≠ ⊥)
    (hFs₁_top : TauCeti.fenchelConjugate (vecDualPairing ι) F₁ (-f₁) ≠ ⊤)
    (hFs₂_bot : TauCeti.fenchelConjugate (vecDualPairing κ) F₂ (-f₂) ≠ ⊥)
    (hFs₂_top : TauCeti.fenchelConjugate (vecDualPairing κ) F₂ (-f₂) ≠ ⊤) :
    (generalBarycenterPrimalObj γ F₁ F₂ Ξ₁ Ξ₂ ξ₃ Q R g).toReal -
        (generalBarycenterDualObj γ F₁ F₂ Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂).toReal =
      (1 / γ) * klDivMat Q (dualPrimalQ γ Ξ₁ f₁ h₁) +
        (1 / γ) * klDivMat R (dualPrimalR γ Ξ₂ f₂ h₂) +
        (1 / γ) * klDivVec g (dualPrimalG γ ξ₃ h₁ h₂) +
        ((F₁ Q.rowSum).toReal +
          (TauCeti.fenchelConjugate (vecDualPairing ι) F₁ (-f₁)).toReal - Q.rowSum ⬝ᵥ (-f₁)) +
        ((F₂ R.rowSum).toReal +
          (TauCeti.fenchelConjugate (vecDualPairing κ) F₂ (-f₂)).toReal - R.rowSum ⬝ᵥ (-f₂)) := by
  rcases mem_lowRankFactorSet_iff.mp hζ with ⟨hQ, hR, hg, hcolQ, hcolR⟩
  have hp_eq : (generalBarycenterPrimalObj γ F₁ F₂ Ξ₁ Ξ₂ ξ₃ Q R g).toReal =
      (1 / γ) * klDivTuple Q Ξ₁ R Ξ₂ g ξ₃ + (F₁ Q.rowSum).toReal + (F₂ R.rowSum).toReal := by
    conv_lhs =>
      rw [generalBarycenterPrimalObj_def, ← EReal.coe_toReal hF₁_top hF₁_bot,
        ← EReal.coe_toReal hF₂_top hF₂_bot, ← EReal.coe_add, ← EReal.coe_add, EReal.toReal_coe]
  have hd_eq : (generalBarycenterDualObj γ F₁ F₂ Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂).toReal =
      -(TauCeti.fenchelConjugate (vecDualPairing ι) F₁ (-f₁)).toReal -
        (TauCeti.fenchelConjugate (vecDualPairing κ) F₂ (-f₂)).toReal -
        ((1 / γ) * ⟪Matrix.of fun i l ↦ Real.exp (γ * (f₁ i + h₁ l)) - 1, Ξ₁⟫_ℝ +
          (1 / γ) * ⟪Matrix.of fun j l ↦ Real.exp (γ * (f₂ j + h₂ l)) - 1, Ξ₂⟫_ℝ +
          (1 / γ) * ((fun l ↦ Real.exp (-γ * (h₁ l + h₂ l)) - 1) ⬝ᵥ ξ₃)) := by
    conv_lhs =>
      rw [generalBarycenterDualObj_def,
        ← EReal.coe_toReal hFs₁_top hFs₁_bot, ← EReal.coe_toReal hFs₂_top hFs₂_bot,
        ← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_add, ← EReal.coe_add, EReal.toReal_coe]
    ring
  have hQ_gap := klMat_sub_dualPrimal_eq hγ hΞ₁ hQ f₁ h₁
  have hR_gap := klMat_sub_dualPrimal_eq hγ hΞ₂ hR f₂ h₂
  have hg_gap := subproblemPrimalG_eq hγ hg hξ₃ h₁ h₂
  have hR_eq : dualPrimalR γ Ξ₂ f₂ h₂ = dualPrimalQ γ Ξ₂ f₂ h₂ := by
    rw [dualPrimalR_def, dualPrimalQ_def]
  have hneg1 : Q.rowSum ⬝ᵥ (-f₁) = -(Q.rowSum ⬝ᵥ f₁) := by
    simp only [dotProduct, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  have hneg2 : R.rowSum ⬝ᵥ (-f₂) = -(R.rowSum ⬝ᵥ f₂) := by
    simp only [dotProduct, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  have hcancel : g ⬝ᵥ (h₁ + h₂) - h₁ ⬝ᵥ Q.colSum - h₂ ⬝ᵥ R.colSum = 0 := by
    rw [hcolQ, hcolR]
    simp only [dotProduct, Pi.add_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_eq_zero fun l _ ↦ by ring
  rw [hp_eq, hd_eq, klDivTuple_def, hR_eq, hneg1, hneg2]
  linarith

/-- Unconditional weak duality `generalBarycenterDualObj ≤ generalBarycenterPrimalObj` for any
proper extended-real marginal regularizers `F₁, F₂` (`distrib` across all `EReal` endpoints). -/
theorem generalBarycenterDualObj_le_generalBarycenterPrimalObj [Fintype ρ]
    {γ : ℝ} (hγ : 0 < γ) {F₁ : (ι → ℝ) → EReal} {F₂ : (κ → ℝ) → EReal}
    (hF₁_bot : ∀ x, F₁ x ≠ ⊥) (hF₂_bot : ∀ y, F₂ y ≠ ⊥)
    (hF₁_proper : ∃ x, F₁ x ≠ ⊤) (hF₂_proper : ∃ y, F₂ y ≠ ⊤)
    {Ξ₁ : Matrix ι ρ ℝ} (hΞ₁ : IsPosMat Ξ₁) {Ξ₂ : Matrix κ ρ ℝ} (hΞ₂ : IsPosMat Ξ₂)
    {ξ₃ : ρ → ℝ} (hξ₃ : IsPosVec ξ₃) {Q : Matrix ι ρ ℝ} {R : Matrix κ ρ ℝ} {g : ρ → ℝ}
    (hζ : (Q, R, g) ∈ lowRankFactorSet ι κ ρ)
    (f₁ : ι → ℝ) (h₁ : ρ → ℝ) (f₂ : κ → ℝ) (h₂ : ρ → ℝ) :
    generalBarycenterDualObj γ F₁ F₂ Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂ ≤
      generalBarycenterPrimalObj γ F₁ F₂ Ξ₁ Ξ₂ ξ₃ Q R g := by
  obtain ⟨x₀, hx₀⟩ := hF₁_proper
  obtain ⟨y₀, hy₀⟩ := hF₂_proper
  have hFs₁_bot : TauCeti.fenchelConjugate (vecDualPairing ι) F₁ (-f₁) ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (vecDualPairing ι) hx₀ (-f₁)
  have hFs₂_bot : TauCeti.fenchelConjugate (vecDualPairing κ) F₂ (-f₂) ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (vecDualPairing κ) hy₀ (-f₂)
  by_cases hF₁_top : F₁ Q.rowSum = ⊤
  · rw [generalBarycenterPrimalObj_def, hF₁_top,
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), EReal.top_add_of_ne_bot (hF₂_bot _)]
    exact le_top
  · by_cases hF₂_top : F₂ R.rowSum = ⊤
    · have hp1_bot :
          (((1 / γ) * klDivTuple Q Ξ₁ R Ξ₂ g ξ₃ : ℝ) : EReal) + F₁ Q.rowSum ≠ ⊥ := by
        rw [← EReal.coe_toReal hF₁_top (hF₁_bot _), ← EReal.coe_add]
        exact EReal.coe_ne_bot _
      rw [generalBarycenterPrimalObj_def, hF₂_top, EReal.add_top_of_ne_bot hp1_bot]
      exact le_top
    · by_cases hFs₁_top : TauCeti.fenchelConjugate (vecDualPairing ι) F₁ (-f₁) = ⊤
      · rw [generalBarycenterDualObj_def, hFs₁_top, EReal.neg_top,
          EReal.bot_add, EReal.bot_add]
        exact bot_le
      · by_cases hFs₂_top : TauCeti.fenchelConjugate (vecDualPairing κ) F₂ (-f₂) = ⊤
        · rw [generalBarycenterDualObj_def, hFs₂_top, EReal.neg_top,
            EReal.add_bot, EReal.bot_add]
          exact bot_le
        · have hgap := generalBarycenterPrimalObj_sub_generalBarycenterDualObj_real hγ.ne' F₁ F₂
            hΞ₁ hΞ₂ hξ₃ hζ f₁ h₁ f₂ h₂ (hF₁_bot _) hF₁_top (hF₂_bot _) hF₂_top
            hFs₁_bot hFs₁_top hFs₂_bot hFs₂_top
          rcases mem_lowRankFactorSet_iff.mp hζ with ⟨hQ, hR, hg, _, _⟩
          have h1 := mul_nonneg (one_div_nonneg.mpr hγ.le)
            (klDivMat_nonneg hQ (isPosMat_dualPrimalQ γ hΞ₁ f₁ h₁))
          have h2 := mul_nonneg (one_div_nonneg.mpr hγ.le)
            (klDivMat_nonneg hR (isPosMat_dualPrimalR γ hΞ₂ f₂ h₂))
          have h3 := mul_nonneg (one_div_nonneg.mpr hγ.le)
            (klDivVec_nonneg hg (isPosVec_dualPrimalG γ hξ₃ h₁ h₂))
          have hfy1 : Q.rowSum ⬝ᵥ (-f₁) ≤ (F₁ Q.rowSum).toReal +
              (TauCeti.fenchelConjugate (vecDualPairing ι) F₁ (-f₁)).toReal := by
            simpa only [vecDualPairing_apply] using
              TauCeti.le_toReal_add_toReal_fenchelConjugate (vecDualPairing ι) hF₁_top hFs₁_top
          have hfy2 : R.rowSum ⬝ᵥ (-f₂) ≤ (F₂ R.rowSum).toReal +
              (TauCeti.fenchelConjugate (vecDualPairing κ) F₂ (-f₂)).toReal := by
            simpa only [vecDualPairing_apply] using
              TauCeti.le_toReal_add_toReal_fenchelConjugate (vecDualPairing κ) hF₂_top hFs₂_top
          have hp_top : generalBarycenterPrimalObj γ F₁ F₂ Ξ₁ Ξ₂ ξ₃ Q R g ≠ ⊤ := by
            rw [generalBarycenterPrimalObj_def, ← EReal.coe_toReal hF₁_top (hF₁_bot _),
              ← EReal.coe_toReal hF₂_top (hF₂_bot _), ← EReal.coe_add, ← EReal.coe_add]
            exact EReal.coe_ne_top _
          have hp_bot : generalBarycenterPrimalObj γ F₁ F₂ Ξ₁ Ξ₂ ξ₃ Q R g ≠ ⊥ := by
            rw [generalBarycenterPrimalObj_def, ← EReal.coe_toReal hF₁_top (hF₁_bot _),
              ← EReal.coe_toReal hF₂_top (hF₂_bot _), ← EReal.coe_add, ← EReal.coe_add]
            exact EReal.coe_ne_bot _
          have hd_top : generalBarycenterDualObj γ F₁ F₂ Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂ ≠ ⊤ := by
            rw [generalBarycenterDualObj_def, ← EReal.coe_toReal hFs₁_top hFs₁_bot,
              ← EReal.coe_toReal hFs₂_top hFs₂_bot, ← EReal.coe_neg, ← EReal.coe_neg,
              ← EReal.coe_add, ← EReal.coe_add]
            exact EReal.coe_ne_top _
          have hd_bot : generalBarycenterDualObj γ F₁ F₂ Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂ ≠ ⊥ := by
            rw [generalBarycenterDualObj_def, ← EReal.coe_toReal hFs₁_top hFs₁_bot,
              ← EReal.coe_toReal hFs₂_top hFs₂_bot, ← EReal.coe_neg, ← EReal.coe_neg,
              ← EReal.coe_add, ← EReal.coe_add]
            exact EReal.coe_ne_bot _
          rw [← EReal.coe_toReal hd_top hd_bot, ← EReal.coe_toReal hp_top hp_bot,
            EReal.coe_le_coe_iff]
          linarith only [hgap, h1, h2, h3, hfy1, hfy2]

/-- KKT characterization of strong duality for generic convex marginal regularizers `F₁, F₂`:
primal and dual values are equal and finite iff `(Q, R, g)` agrees with
`(dualPrimalQ, dualPrimalR, dualPrimalG)` and the subdifferential conditions
`-f₁ ∈ ∂ F₁(Q 1_r)` and `-f₂ ∈ ∂ F₂(R 1_r)` hold. -/
theorem generalBarycenterPrimalObj_eq_generalBarycenterDualObj_iff [Fintype ρ]
    {γ : ℝ} (hγ : 0 < γ) {F₁ : (ι → ℝ) → EReal} {F₂ : (κ → ℝ) → EReal}
    (hF₁_bot : ∀ x, F₁ x ≠ ⊥) (hF₂_bot : ∀ y, F₂ y ≠ ⊥)
    (hF₁_proper : ∃ x, F₁ x ≠ ⊤) (hF₂_proper : ∃ y, F₂ y ≠ ⊤)
    {Ξ₁ : Matrix ι ρ ℝ} (hΞ₁ : IsPosMat Ξ₁) {Ξ₂ : Matrix κ ρ ℝ} (hΞ₂ : IsPosMat Ξ₂)
    {ξ₃ : ρ → ℝ} (hξ₃ : IsPosVec ξ₃) {Q : Matrix ι ρ ℝ} {R : Matrix κ ρ ℝ} {g : ρ → ℝ}
    (hζ : (Q, R, g) ∈ lowRankFactorSet ι κ ρ)
    (f₁ : ι → ℝ) (h₁ : ρ → ℝ) (f₂ : κ → ℝ) (h₂ : ρ → ℝ)
    (hF₁_top : F₁ Q.rowSum ≠ ⊤) (hF₂_top : F₂ R.rowSum ≠ ⊤) :
    generalBarycenterPrimalObj γ F₁ F₂ Ξ₁ Ξ₂ ξ₃ Q R g =
        generalBarycenterDualObj γ F₁ F₂ Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂ ↔
      Q = dualPrimalQ γ Ξ₁ f₁ h₁ ∧ R = dualPrimalR γ Ξ₂ f₂ h₂ ∧
        g = dualPrimalG γ ξ₃ h₁ h₂ ∧
        InFenchelSubdiff F₁ Q.rowSum (-f₁) ∧ InFenchelSubdiff F₂ R.rowSum (-f₂) := by
  obtain ⟨x₀, hx₀⟩ := hF₁_proper
  obtain ⟨y₀, hy₀⟩ := hF₂_proper
  have hFs₁_bot : TauCeti.fenchelConjugate (vecDualPairing ι) F₁ (-f₁) ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (vecDualPairing ι) hx₀ (-f₁)
  have hFs₂_bot : TauCeti.fenchelConjugate (vecDualPairing κ) F₂ (-f₂) ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (vecDualPairing κ) hy₀ (-f₂)
  have hp_top : generalBarycenterPrimalObj γ F₁ F₂ Ξ₁ Ξ₂ ξ₃ Q R g ≠ ⊤ := by
    rw [generalBarycenterPrimalObj_def, ← EReal.coe_toReal hF₁_top (hF₁_bot _),
      ← EReal.coe_toReal hF₂_top (hF₂_bot _), ← EReal.coe_add, ← EReal.coe_add]
    exact EReal.coe_ne_top _
  have hp_bot : generalBarycenterPrimalObj γ F₁ F₂ Ξ₁ Ξ₂ ξ₃ Q R g ≠ ⊥ := by
    rw [generalBarycenterPrimalObj_def, ← EReal.coe_toReal hF₁_top (hF₁_bot _),
      ← EReal.coe_toReal hF₂_top (hF₂_bot _), ← EReal.coe_add, ← EReal.coe_add]
    exact EReal.coe_ne_bot _
  rcases mem_lowRankFactorSet_iff.mp hζ with ⟨hQ, hR, hg, _, _⟩
  have hposQ := isPosMat_dualPrimalQ γ hΞ₁ f₁ h₁
  have hposR := isPosMat_dualPrimalR γ hΞ₂ f₂ h₂
  have hposG := isPosVec_dualPrimalG γ hξ₃ h₁ h₂
  constructor
  · intro heq
    have hFs₁_top : TauCeti.fenchelConjugate (vecDualPairing ι) F₁ (-f₁) ≠ ⊤ := by
      intro htop
      rw [generalBarycenterDualObj_def, htop, EReal.neg_top, EReal.bot_add, EReal.bot_add] at heq
      exact hp_bot heq
    have hFs₂_top : TauCeti.fenchelConjugate (vecDualPairing κ) F₂ (-f₂) ≠ ⊤ := by
      intro htop
      rw [generalBarycenterDualObj_def, htop, EReal.neg_top, EReal.add_bot, EReal.bot_add] at heq
      exact hp_bot heq
    have hgap := generalBarycenterPrimalObj_sub_generalBarycenterDualObj_real hγ.ne' F₁ F₂
      hΞ₁ hΞ₂ hξ₃ hζ f₁ h₁ f₂ h₂ (hF₁_bot _) hF₁_top (hF₂_bot _) hF₂_top
      hFs₁_bot hFs₁_top hFs₂_bot hFs₂_top
    have hdiff : (generalBarycenterPrimalObj γ F₁ F₂ Ξ₁ Ξ₂ ξ₃ Q R g).toReal -
        (generalBarycenterDualObj γ F₁ F₂ Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂).toReal = 0 := by
      rw [heq, sub_self]
    rw [hdiff] at hgap
    have h1 := mul_nonneg (one_div_nonneg.mpr hγ.le) (klDivMat_nonneg hQ hposQ)
    have h2 := mul_nonneg (one_div_nonneg.mpr hγ.le) (klDivMat_nonneg hR hposR)
    have h3 := mul_nonneg (one_div_nonneg.mpr hγ.le) (klDivVec_nonneg hg hposG)
    have hfy1 : 0 ≤ (F₁ Q.rowSum).toReal +
        (TauCeti.fenchelConjugate (vecDualPairing ι) F₁ (-f₁)).toReal - Q.rowSum ⬝ᵥ (-f₁) :=
      sub_nonneg.mpr (by simpa only [vecDualPairing_apply] using
        TauCeti.le_toReal_add_toReal_fenchelConjugate (vecDualPairing ι) hF₁_top hFs₁_top)
    have hfy2 : 0 ≤ (F₂ R.rowSum).toReal +
        (TauCeti.fenchelConjugate (vecDualPairing κ) F₂ (-f₂)).toReal - R.rowSum ⬝ᵥ (-f₂) :=
      sub_nonneg.mpr (by simpa only [vecDualPairing_apply] using
        TauCeti.le_toReal_add_toReal_fenchelConjugate (vecDualPairing κ) hF₂_top hFs₂_top)
    have hγ' : (1 / γ) ≠ 0 := one_div_ne_zero hγ.ne'
    have hzero : ∀ {a b c d e : ℝ}, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → 0 ≤ e →
        a + b + c + d + e = 0 → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 := fun ha hb hc hd he hs ↦
      ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
    obtain ⟨he1, he2, he3, he4, he5⟩ := hzero h1 h2 h3 hfy1 hfy2 hgap.symm
    have e1 := (mul_eq_zero.mp he1).resolve_left hγ'
    have e2 := (mul_eq_zero.mp he2).resolve_left hγ'
    have e3 := (mul_eq_zero.mp he3).resolve_left hγ'
    have e4 : (F₁ Q.rowSum).toReal +
        (TauCeti.fenchelConjugate (vecDualPairing ι) F₁ (-f₁)).toReal = Q.rowSum ⬝ᵥ (-f₁) :=
      sub_eq_zero.mp he4
    have e5 : (F₂ R.rowSum).toReal +
        (TauCeti.fenchelConjugate (vecDualPairing κ) F₂ (-f₂)).toReal = R.rowSum ⬝ᵥ (-f₂) :=
      sub_eq_zero.mp he5
    have hsub1 : InFenchelSubdiff F₁ Q.rowSum (-f₁) := by
      rw [inFenchelSubdiff_iff_add_fenchelConjugate_eq hF₁_bot hF₁_top,
        ← EReal.coe_toReal hF₁_top (hF₁_bot _), ← EReal.coe_toReal hFs₁_top hFs₁_bot,
        ← EReal.coe_add, e4]
    have hsub2 : InFenchelSubdiff F₂ R.rowSum (-f₂) := by
      rw [inFenchelSubdiff_iff_add_fenchelConjugate_eq hF₂_bot hF₂_top,
        ← EReal.coe_toReal hF₂_top (hF₂_bot _), ← EReal.coe_toReal hFs₂_top hFs₂_bot,
        ← EReal.coe_add, e5]
    exact ⟨(klDivMat_eq_zero_iff hQ hposQ).mp e1,
      (klDivMat_eq_zero_iff hR hposR).mp e2,
      (klDivVec_eq_zero_iff hg hposG).mp e3, hsub1, hsub2⟩
  · rintro ⟨hq, hr, hge, hsub1, hsub2⟩
    have hfy1 := (inFenchelSubdiff_iff_add_fenchelConjugate_eq hF₁_bot hF₁_top).mp hsub1
    have hfy2 := (inFenchelSubdiff_iff_add_fenchelConjugate_eq hF₂_bot hF₂_top).mp hsub2
    have hFs₁_top : TauCeti.fenchelConjugate (vecDualPairing ι) F₁ (-f₁) ≠ ⊤ := by
      intro htop
      rw [htop, EReal.add_top_of_ne_bot (hF₁_bot _)] at hfy1
      exact EReal.top_ne_coe _ hfy1
    have hFs₂_top : TauCeti.fenchelConjugate (vecDualPairing κ) F₂ (-f₂) ≠ ⊤ := by
      intro htop
      rw [htop, EReal.add_top_of_ne_bot (hF₂_bot _)] at hfy2
      exact EReal.top_ne_coe _ hfy2
    have hd_top : generalBarycenterDualObj γ F₁ F₂ Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂ ≠ ⊤ := by
      rw [generalBarycenterDualObj_def, ← EReal.coe_toReal hFs₁_top hFs₁_bot,
        ← EReal.coe_toReal hFs₂_top hFs₂_bot, ← EReal.coe_neg, ← EReal.coe_neg,
        ← EReal.coe_add, ← EReal.coe_add]
      exact EReal.coe_ne_top _
    have hd_bot : generalBarycenterDualObj γ F₁ F₂ Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂ ≠ ⊥ := by
      rw [generalBarycenterDualObj_def, ← EReal.coe_toReal hFs₁_top hFs₁_bot,
        ← EReal.coe_toReal hFs₂_top hFs₂_bot, ← EReal.coe_neg, ← EReal.coe_neg,
        ← EReal.coe_add, ← EReal.coe_add]
      exact EReal.coe_ne_bot _
    have hgap := generalBarycenterPrimalObj_sub_generalBarycenterDualObj_real hγ.ne' F₁ F₂
      hΞ₁ hΞ₂ hξ₃ hζ f₁ h₁ f₂ h₂ (hF₁_bot _) hF₁_top (hF₂_bot _) hF₂_top
      hFs₁_bot hFs₁_top hFs₂_bot hFs₂_top
    have e4 : (F₁ Q.rowSum).toReal +
        (TauCeti.fenchelConjugate (vecDualPairing ι) F₁ (-f₁)).toReal - Q.rowSum ⬝ᵥ (-f₁) = 0 := by
      have h := congrArg EReal.toReal hfy1
      rw [EReal.toReal_add hF₁_top (hF₁_bot _) hFs₁_top hFs₁_bot, EReal.toReal_coe] at h
      linarith
    have e5 : (F₂ R.rowSum).toReal +
        (TauCeti.fenchelConjugate (vecDualPairing κ) F₂ (-f₂)).toReal - R.rowSum ⬝ᵥ (-f₂) = 0 := by
      have h := congrArg EReal.toReal hfy2
      rw [EReal.toReal_add hF₂_top (hF₂_bot _) hFs₂_top hFs₂_bot, EReal.toReal_coe] at h
      linarith
    have hkl1 : klDivMat Q (dualPrimalQ γ Ξ₁ f₁ h₁) = 0 := by
      conv_lhs => rw [hq]
      exact klDivMat_self hposQ
    have hkl2 : klDivMat R (dualPrimalR γ Ξ₂ f₂ h₂) = 0 := by
      conv_lhs => rw [hr]
      exact klDivMat_self hposR
    have hkl3 : klDivVec g (dualPrimalG γ ξ₃ h₁ h₂) = 0 := by
      conv_lhs => rw [hge]
      exact klDivVec_self hposG
    rw [hkl1, hkl2, hkl3, e4, e5] at hgap
    rw [← EReal.coe_toReal hp_top hp_bot, ← EReal.coe_toReal hd_top hd_bot, EReal.coe_eq_coe_iff]
    linarith only [hgap]

private lemma fenchelConjugate_klPenaltyEReal {α : Type*} [Fintype α]
    {z : α → ℝ} (hz : IsPosVec z) {τ : ℝ} (hτ : 0 < τ) (F : (α → ℝ) → EReal)
    (hF : ∀ x, F x = by classical exact if IsNonnegVec x then (klPenalty τ z x : EReal) else ⊤)
    (s : α → ℝ) :
    TauCeti.fenchelConjugate (vecDualPairing α) F s = (klPenaltyConj τ z s : EReal) := by
  classical
  have hF' : ∀ x, F x = if IsNonnegVec x then (klPenalty τ z x : EReal) else ⊤ := fun x ↦ by
    rw [hF x]
  rw [klPenaltyConj_eq hz hτ s]
  let yStar : α → ℝ := fun i ↦ z i * Real.exp (s i / τ)
  have hyStar_pos : IsPosVec yStar :=
    isPosVec_iff.mpr fun i ↦ mul_pos (isPosVec_iff.mp hz i) (Real.exp_pos _)
  refine le_antisymm ?_ ?_
  · refine TauCeti.fenchelConjugate_le (vecDualPairing α) fun x ↦ ?_
    by_cases hx : IsNonnegVec x
    · simp only [vecDualPairing_apply, hF' x, hx, ↓reduceIte, ← EReal.coe_sub,
        EReal.coe_le_coe_iff]
      rw [dotProduct_sub_klPenalty_eq hx hz hτ.ne' s]
      have hkl : 0 ≤ τ * klDivVec x yStar := mul_nonneg hτ.le (klDivVec_nonneg hx hyStar_pos)
      linarith
    · simp only [hF' x, hx, ↓reduceIte, EReal.sub_top]
      exact bot_le
  · have hle := TauCeti.sub_le_fenchelConjugate (vecDualPairing α) F yStar s
    have hLHS : ((vecDualPairing α yStar s : ℝ) : EReal) - F yStar =
        ((τ * ((fun i ↦ Real.exp (s i / τ) - 1) ⬝ᵥ z) : ℝ) : EReal) := by
      simp only [vecDualPairing_apply, hF' yStar, hyStar_pos.isNonnegVec, ↓reduceIte,
        ← EReal.coe_sub]
      congr 1
      rw [dotProduct_sub_klPenalty_eq hyStar_pos.isNonnegVec hz hτ.ne' s,
        klDivVec_self hyStar_pos]
      ring
    rwa [hLHS] at hle

/-- Specialization of `generalBarycenterPrimalObj` and `generalBarycenterDualObj` to the KL
regularizers `F_{τ₁, a}` and `F_{τ₂, b}` on `lowRankFactorSet`: recovers
`barycenterPrimalObj` and `barycenterDualObj`. -/
theorem generalBarycenterObj_klPenalty_eq [Fintype ρ] {γ τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    {a : ι → ℝ} (ha : IsPosVec a) {b : κ → ℝ} (hb : IsPosVec b)
    (Ξ₁ : Matrix ι ρ ℝ) (Ξ₂ : Matrix κ ρ ℝ) (ξ₃ : ρ → ℝ)
    {Q : Matrix ι ρ ℝ} {R : Matrix κ ρ ℝ} {g : ρ → ℝ}
    (hζ : (Q, R, g) ∈ lowRankFactorSet ι κ ρ)
    (f₁ : ι → ℝ) (h₁ : ρ → ℝ) (f₂ : κ → ℝ) (h₂ : ρ → ℝ) :
    let F₁ : (ι → ℝ) → EReal :=
      by classical exact fun x ↦ if IsNonnegVec x then (klPenalty τ₁ a x : EReal) else ⊤
    let F₂ : (κ → ℝ) → EReal :=
      by classical exact fun y ↦ if IsNonnegVec y then (klPenalty τ₂ b y : EReal) else ⊤
    generalBarycenterPrimalObj γ F₁ F₂ Ξ₁ Ξ₂ ξ₃ Q R g =
        (barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ Q R g : EReal) ∧
      generalBarycenterDualObj γ F₁ F₂ Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂ =
        (barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂ : EReal) := by
  classical
  intro F₁ F₂
  have hQ_nn : IsNonnegVec Q.rowSum := isNonnegVec_rowSum (mem_lowRankFactorSet_iff.mp hζ).1
  have hR_nn : IsNonnegVec R.rowSum := isNonnegVec_rowSum (mem_lowRankFactorSet_iff.mp hζ).2.1
  have hp : generalBarycenterPrimalObj γ F₁ F₂ Ξ₁ Ξ₂ ξ₃ Q R g =
      (barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ Q R g : EReal) := by
    simp only [generalBarycenterPrimalObj_def, F₁, F₂, hQ_nn, hR_nn, ↓reduceIte,
      ← EReal.coe_add, barycenterPrimalObj_def, marginalPenalty_def]
    congr 1; ring
  have hd : generalBarycenterDualObj γ F₁ F₂ Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂ =
      (barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂ : EReal) := by
    rw [generalBarycenterDualObj_def,
      fenchelConjugate_klPenaltyEReal ha hτ₁ F₁ (fun _ ↦ rfl) (-f₁),
      fenchelConjugate_klPenaltyEReal hb hτ₂ F₂ (fun _ ↦ rfl) (-f₂),
      ← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_add, ← EReal.coe_add, barycenterDualObj_def]
    congr 1; ring
  exact ⟨hp, hd⟩

/-- Explicit Fenchel conjugate of the translation multiplier penalty `G_v(s) = ⟨s, -v⟩`:
`G_v^*(-h) = 0` when `v = h`, and `⊤` otherwise. -/
theorem fenchelConjugate_neg_dotProduct_eq {α : Type*} [Fintype α] (v h : α → ℝ) :
    TauCeti.fenchelConjugate (vecDualPairing α)
        (fun s ↦ ((vecDualPairing α s (-v) : ℝ) : EReal)) (-h) =
      if v = h then 0 else ⊤ := by
  classical
  have hsub_eq : ∀ s : α → ℝ,
      ((vecDualPairing α s (-h) : ℝ) : EReal) - ((vecDualPairing α s (-v) : ℝ) : EReal) =
        ((s ⬝ᵥ (v - h) : ℝ) : EReal) := fun s ↦ by
    simp only [vecDualPairing_apply, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
    rw [dotProduct_sub, dotProduct_neg, dotProduct_neg]
    ring
  by_cases hvh : v = h
  · simp only [hvh, ↓reduceIte]
    refine le_antisymm ?_ ?_
    · refine TauCeti.fenchelConjugate_le (vecDualPairing α) fun s ↦ ?_
      rw [← EReal.coe_sub, sub_self, EReal.coe_zero]
    · have h0 := TauCeti.sub_le_fenchelConjugate (vecDualPairing α)
        (fun s ↦ ((vecDualPairing α s (-h) : ℝ) : EReal)) 0 (-h)
      rwa [← EReal.coe_sub, sub_self, EReal.coe_zero] at h0
  · simp only [hvh, ↓reduceIte]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hvh
    have hne_bot : TauCeti.fenchelConjugate (vecDualPairing α)
        (fun s ↦ ((vecDualPairing α s (-v) : ℝ) : EReal)) (-h) ≠ ⊥ :=
      TauCeti.fenchelConjugate_ne_bot (vecDualPairing α)
        (EReal.coe_ne_top (vecDualPairing α 0 (-v))) (-h)
    by_contra hne_top
    set M := (TauCeti.fenchelConjugate (vecDualPairing α)
      (fun s ↦ ((vecDualPairing α s (-v) : ℝ) : EReal)) (-h)).toReal
    have hd : v i₀ - h i₀ ≠ 0 := sub_ne_zero.mpr hi₀
    let s : α → ℝ := fun i ↦ if i = i₀ then (|M| + 1) / (v i₀ - h i₀) else 0
    have hle := TauCeti.sub_le_fenchelConjugate (vecDualPairing α)
      (fun s ↦ ((vecDualPairing α s (-v) : ℝ) : EReal)) s (-h)
    rw [hsub_eq, ← EReal.coe_toReal hne_top hne_bot, EReal.coe_le_coe_iff] at hle
    have hs_dot : s ⬝ᵥ (v - h) = |M| + 1 := by
      simp only [dotProduct, s, Pi.sub_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      exact div_mul_cancel₀ _ hd
    rw [hs_dot] at hle
    linarith [le_abs_self M]

end GenericConvexRegularizers

end Papers.arxiv_2305_19727
