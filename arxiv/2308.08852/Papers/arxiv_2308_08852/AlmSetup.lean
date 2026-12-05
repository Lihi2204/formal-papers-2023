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

public import PaperLib.Optimization.MonotoneOperator.PreconditionedProximalPoint
public import Papers.arxiv_2308_08852.ProximalAndJacobians
public import Papers.arxiv_2308_08852.SpectralProx

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Augmented Lagrangian Method (Phase II): Reduced Objective, Subdifferential, and Subproblem Duality

Formalizes the variational foundations of Phase II (Algorithm 2) of the discriminated hub graphical
lasso algorithm: the reduced ALM objective `Φ_k`, its exact minimization over `(Ω, Γ, Λ)` and
gradient, the extended-real primal objective `f` and maximally monotone `T_f = ∂f` (with `T_f⁻¹`),
and the Rockafellar subproblem duality bridge (`f_k`, `g_k`, stopping criteria `(A)`/`(B)`/`(A')`/
`(B')`, and exact strong duality `inf f_k = sup g_k`). Uses only standard Lean axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2308_08852

open Filter Set Topology
open scoped Matrix InnerProductSpace Matrix.Norms.Frobenius NNReal Topology Gradient

section
variable {p : ℕ}

/-! ### Private Algebraic, Convex-Analytic, and EReal Helpers -/

private lemma primalTheta_smul (c : ℝ) (X : PrimalSpace p) :
    primalTheta (c • X) = c • primalTheta X := by simp only [primalTheta_def]; rfl
private lemma primalZ_smul (c : ℝ) (X : PrimalSpace p) :
    primalZ (c • X) = c • primalZ X := by simp only [primalZ_def]; rfl
private lemma primalV_smul (c : ℝ) (X : PrimalSpace p) :
    primalV (c • X) = c • primalV X := by simp only [primalV_def]; rfl
private lemma primalTheta_add (X Y : PrimalSpace p) :
    primalTheta (X + Y) = primalTheta X + primalTheta Y := by simp only [primalTheta_def]; rfl
private lemma primalZ_add (X Y : PrimalSpace p) :
    primalZ (X + Y) = primalZ X + primalZ Y := by simp only [primalZ_def]; rfl
private lemma primalV_add (X Y : PrimalSpace p) :
    primalV (X + Y) = primalV X + primalV Y := by simp only [primalV_def]; rfl

theorem continuous_primalTheta : Continuous (primalTheta : PrimalSpace p → SymMatrix p) := by
  rw [show primalTheta = fun X : PrimalSpace p ↦ (WithLp.ofLp X).1 from funext primalTheta_def]
  exact continuous_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous
theorem continuous_primalZ : Continuous (primalZ : PrimalSpace p → SymMatrix p) := by
  rw [show primalZ = fun X : PrimalSpace p ↦ (WithLp.ofLp (WithLp.ofLp X).2).1 from
    funext primalZ_def]
  exact continuous_fst.comp <| (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous.comp <|
    continuous_snd.comp (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous
theorem continuous_primalV :
    Continuous (primalV : PrimalSpace p → Matrix (Fin p) (Fin p) ℝ) := by
  rw [show primalV = fun X : PrimalSpace p ↦ (WithLp.ofLp (WithLp.ofLp X).2).2 from
    funext primalV_def]
  exact continuous_snd.comp <| (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous.comp <|
    continuous_snd.comp (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous

private lemma ereal_add_ne_top_iff {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) :
    a + b ≠ ⊤ ↔ a ≠ ⊤ ∧ b ≠ ⊤ := by
  induction a using EReal.rec <;> induction b using EReal.rec <;> simp_all [← EReal.coe_add]

private lemma ereal_sub_coe_le_self (a : EReal) {r : ℝ} (hr : 0 ≤ r) : a - (r : EReal) ≤ a := by
  simpa using EReal.sub_le_sub (le_rfl : a ≤ a) (EReal.coe_nonneg.mpr hr)

private lemma toReal_coe_mul_of_ne_top {a : EReal} (htop : a ≠ ⊤) (hbot : a ≠ ⊥) (c : ℝ) :
    ((c : EReal) * a).toReal = c * a.toReal := by
  conv_lhs => rw [← EReal.coe_toReal htop hbot, ← EReal.coe_mul]
  exact EReal.toReal_coe _

private lemma scaled_ereal_props {H : Type*} [TopologicalSpace H] [AddCommMonoid H] [Module ℝ H]
    {φ : H → EReal} (hprop : TauCeti.IsProper φ) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) {c : ℝ} (hc : 0 < c) :
    TauCeti.IsProper (fun x ↦ (c : EReal) * φ x) ∧
      Convex ℝ {q : H × ℝ | (c : EReal) * φ q.1 ≤ q.2} ∧
      LowerSemicontinuous (fun x ↦ (c : EReal) * φ x) := by
  have hne_bot (x : H) : (c : EReal) * φ x ≠ ⊥ := by
    rcases eq_or_ne (φ x) ⊤ with h | h
    · simp [h, EReal.coe_mul_top_of_pos hc]
    · rw [← EReal.coe_toReal h (hprop.ne_bot x), ← EReal.coe_mul]; exact EReal.coe_ne_bot _
  have hle_iff (x : H) (r : ℝ) :
      (c : EReal) * φ x ≤ (r : EReal) ↔ φ x ≤ ((c⁻¹ * r : ℝ) : EReal) := by
    rcases eq_or_ne (φ x) ⊤ with h | h
    · rw [h, EReal.coe_mul_top_of_pos hc]
      exact ⟨fun ht ↦ absurd ht (EReal.coe_lt_top _).not_ge,
        fun ht ↦ absurd ht (EReal.coe_lt_top _).not_ge⟩
    · rw [← EReal.coe_toReal h (hprop.ne_bot x), ← EReal.coe_mul, EReal.coe_le_coe_iff,
        EReal.coe_le_coe_iff]
      exact ⟨fun hr ↦ by simpa [inv_mul_cancel_left₀ hc.ne'] using
          mul_le_mul_of_nonneg_left hr (inv_pos.mpr hc).le,
        fun hr ↦ by simpa [mul_inv_cancel_left₀ hc.ne'] using mul_le_mul_of_nonneg_left hr hc.le⟩
  obtain ⟨x₀, hx₀⟩ := hprop.exists_ne_top
  refine ⟨TauCeti.isProper_iff.mpr ⟨hne_bot, x₀, by
    rw [← EReal.coe_toReal hx₀ (hprop.ne_bot x₀), ← EReal.coe_mul]; exact EReal.coe_ne_top _⟩,
    fun ⟨x₁, r₁⟩ h₁ ⟨x₂, r₂⟩ h₂ a b ha hb hab ↦ ?_, ?_⟩
  · simp only [mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul, hle_iff] at h₁ h₂ ⊢
    simpa [mul_add, mul_left_comm c⁻¹] using
      hconv (x := (x₁, c⁻¹ * r₁)) h₁ (y := (x₂, c⁻¹ * r₂)) h₂ ha hb hab
  · rw [lowerSemicontinuous_iff_isOpen_preimage]; intro y; induction y using EReal.rec
    · convert isOpen_univ; ext x; exact iff_of_true (bot_lt_iff_ne_bot.mpr (hne_bot x)) trivial
    · rename_i r
      convert lowerSemicontinuous_iff_isOpen_preimage.mp hlsc ((c⁻¹ * r : ℝ) : EReal) using 1
      ext x; simp only [mem_preimage, mem_Ioi, ← not_le, hle_iff]
    · convert isOpen_empty; ext x; simp

private lemma augLag_sq_identity {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {σ : ℝ} (hσ : 0 < σ) (u v : H) :
    (σ / 2) * ‖u - σ⁻¹ • v‖ ^ 2 - (1 / (2 * σ)) * ‖v‖ ^ 2 = -⟪v, u⟫_ℝ + (σ / 2) * ‖u‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hσ.le),
    real_inner_smul_right, real_inner_comm u v, mul_pow]; field_simp [hσ.ne']; ring

private lemma complete_sq_primal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {σ : ℝ} (hσ : 0 < σ) (x xk r : H) :
    -⟪x, r⟫_ℝ - (1 / (2 * σ)) * ‖x - xk‖ ^ 2 =
      -⟪xk, r⟫_ℝ + (σ / 2) * ‖r‖ ^ 2 - (1 / (2 * σ)) * ‖x - (xk - σ • r)‖ ^ 2 := by
  rw [show x - (xk - σ • r) = (x - xk) + σ • r by abel, norm_add_sq_real, norm_smul,
    Real.norm_of_nonneg hσ.le, mul_pow, real_inner_smul_right, inner_sub_left]
  field_simp [hσ.ne']; ring

private lemma isClosed_epigraph_of_lsc {E : Type*} [TopologicalSpace E] {f : E → EReal}
    (hf : LowerSemicontinuous f) : IsClosed {q : E × ℝ | f q.1 ≤ q.2} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  rintro ⟨x, r⟩ hxr; simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hxr
  obtain ⟨t, hrt, htf⟩ := EReal.exists_between_coe_real hxr
  exact ⟨(f ⁻¹' Ioi (t : EReal)) ×ˢ Iio t, fun ⟨x', r'⟩ ⟨hx', hr'⟩ ↦
    not_le.mpr ((EReal.coe_lt_coe_iff.mpr hr').trans hx'),
    (lowerSemicontinuous_iff_isOpen_preimage.mp hf (t : EReal)).prod isOpen_Iio,
    htf, EReal.coe_lt_coe_iff.mp hrt⟩

private lemma dualMinObj_ne_bot (D : Finset (Fin p)) (lam₁ lam₂ lam₃ lam₄ lam₅ : ℝ)
    (Ω Γ : SymMatrix p) (Λ : Matrix (Fin p) (Fin p) ℝ) :
    dualMinObj D lam₁ lam₂ lam₃ lam₄ lam₅ Ω Γ Λ ≠ ⊥ := by
  rw [dualMinObj_def, sub_eq_add_neg, ← EReal.coe_natCast, ← EReal.coe_neg]
  exact EReal.add_ne_bot_iff.mpr ⟨EReal.add_ne_bot_iff.mpr ⟨EReal.add_ne_bot_iff.mpr
    ⟨symNegLogDet_ne_bot Ω, glConjugate_ne_bot lam₁ Γ⟩,
    hubGroupConjugate_ne_bot D lam₂ lam₃ lam₄ lam₅ Λ⟩, EReal.coe_ne_bot _⟩

theorem dualMinObj_ne_top_iff (D : Finset (Fin p)) (lam₁ lam₂ lam₃ lam₄ lam₅ : ℝ)
    (Ω Γ : SymMatrix p) (Λ : Matrix (Fin p) (Fin p) ℝ) :
    dualMinObj D lam₁ lam₂ lam₃ lam₄ lam₅ Ω Γ Λ ≠ ⊤ ↔
      (Ω : Matrix (Fin p) (Fin p) ℝ).PosDef ∧ glConjugate lam₁ Γ ≠ ⊤ ∧
        hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ Λ ≠ ⊤ := by
  have hb1 := EReal.add_ne_bot_iff.mpr ⟨symNegLogDet_ne_bot Ω, glConjugate_ne_bot lam₁ Γ⟩
  have hb2 := EReal.add_ne_bot_iff.mpr ⟨hb1, hubGroupConjugate_ne_bot D lam₂ lam₃ lam₄ lam₅ Λ⟩
  rw [dualMinObj_def, sub_eq_add_neg, ← EReal.coe_natCast, ← EReal.coe_neg,
    ereal_add_ne_top_iff hb2 (EReal.coe_ne_bot _),
    ereal_add_ne_top_iff hb1 (hubGroupConjugate_ne_bot D lam₂ lam₃ lam₄ lam₅ Λ),
    ereal_add_ne_top_iff (symNegLogDet_ne_bot Ω) (glConjugate_ne_bot lam₁ Γ)]
  simp [and_assoc]

theorem glConjugate_eq_zero_of_ne_top {lam₁ : ℝ} {Γ : SymMatrix p}
    (hΓ : glConjugate lam₁ Γ ≠ ⊤) : glConjugate lam₁ Γ = 0 := by
  classical rw [glConjugate_eq_ite lam₁] at hΓ ⊢; split_ifs at hΓ ⊢ <;> [rfl; exact absurd rfl hΓ]

theorem hubGroupConjugate_eq_zero_of_ne_top {D : Finset (Fin p)} {lam₂ lam₃ lam₄ lam₅ : ℝ}
    {Λ : Matrix (Fin p) (Fin p) ℝ} (hΛ : hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ Λ ≠ ⊤) :
    hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ Λ = 0 := by
  classical rw [hubGroupConjugate_eq_ite] at hΛ ⊢; split_ifs at hΛ ⊢ <;> [rfl; exact absurd rfl hΛ]

/-! ### Reduced ALM Objective, Algorithm 2 Steps, and Gradient -/

/-- Reduced ALM subproblem objective `Φ_k(Y)` obtained by minimizing the dual augmented Lagrangian
over `(Ω, Γ, Λ)` in closed form via Moreau envelopes. -/
def almReducedObj (S : SymMatrix p) (D : Finset (Fin p)) (lam₁ lam₂ lam₃ lam₄ lam₅ σ : ℝ)
    (ΘBar ZBar : SymMatrix p) (VBar : Matrix (Fin p) (Fin p) ℝ) (Y : SymMatrix p) : ℝ :=
  σ * (TauCeti.moreauEnvelope (fun Ω : SymMatrix p ↦ ((σ⁻¹ : ℝ) : EReal) * symNegLogDet Ω) 1
        (S + Y - σ⁻¹ • ΘBar) +
      TauCeti.moreauEnvelope (fun Γ : SymMatrix p ↦ ((σ⁻¹ : ℝ) : EReal) * glConjugate lam₁ Γ) 1
        (Y + σ⁻¹ • ZBar) +
      TauCeti.moreauEnvelope (fun Λ : Matrix (Fin p) (Fin p) ℝ ↦
        ((σ⁻¹ : ℝ) : EReal) * hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ Λ) 1
        (symSumAdjCLM p Y + σ⁻¹ • VBar)) -
    (1 / (2 * σ)) * (‖ΘBar‖ ^ 2 + ‖ZBar‖ ^ 2 + ‖VBar‖ ^ 2) - (p : ℝ)

theorem almReducedObj_def (S : SymMatrix p) (D : Finset (Fin p)) (lam₁ lam₂ lam₃ lam₄ lam₅ σ : ℝ)
    (ΘBar ZBar : SymMatrix p) (VBar : Matrix (Fin p) (Fin p) ℝ) (Y : SymMatrix p) :
    almReducedObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ ΘBar ZBar VBar Y =
      σ * (TauCeti.moreauEnvelope (fun Ω : SymMatrix p ↦ ((σ⁻¹ : ℝ) : EReal) * symNegLogDet Ω) 1
            (S + Y - σ⁻¹ • ΘBar) +
          TauCeti.moreauEnvelope (fun Γ : SymMatrix p ↦ ((σ⁻¹ : ℝ) : EReal) * glConjugate lam₁ Γ) 1
            (Y + σ⁻¹ • ZBar) +
          TauCeti.moreauEnvelope (fun Λ : Matrix (Fin p) (Fin p) ℝ ↦
            ((σ⁻¹ : ℝ) : EReal) * hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ Λ) 1
            (symSumAdjCLM p Y + σ⁻¹ • VBar)) -
        (1 / (2 * σ)) * (‖ΘBar‖ ^ 2 + ‖ZBar‖ ^ 2 + ‖VBar‖ ^ 2) - (p : ℝ) := by rfl

/-- Step 2 `Ω`-update of Algorithm 2: `ϕ⁺_{1/σ}(S + Y - σ⁻¹ ΘBar)`. -/
def almStep2Omega (S : SymMatrix p) (σ : ℝ) (ΘBar Y : SymMatrix p) : SymMatrix p :=
  phiPlus σ⁻¹ (S + Y - σ⁻¹ • ΘBar)

/-- Step 2 `Γ`-update of Algorithm 2: `prox_{Q*/σ}(Y + σ⁻¹ ZBar)`. -/
def almStep2Gamma (lam₁ σ : ℝ) (ZBar Y : SymMatrix p) : SymMatrix p :=
  TauCeti.proximalMap (fun Γ : SymMatrix p ↦ ((σ⁻¹ : ℝ) : EReal) * glConjugate lam₁ Γ) 1
    (Y + σ⁻¹ • ZBar)

/-- Step 2 `Λ`-update of Algorithm 2: `prox_{R*/σ}(T* Y + σ⁻¹ VBar)`. -/
def almStep2Lambda (D : Finset (Fin p)) (lam₂ lam₃ lam₄ lam₅ σ : ℝ)
    (VBar : Matrix (Fin p) (Fin p) ℝ) (Y : SymMatrix p) : Matrix (Fin p) (Fin p) ℝ :=
  TauCeti.proximalMap (fun Λ : Matrix (Fin p) (Fin p) ℝ ↦
    ((σ⁻¹ : ℝ) : EReal) * hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ Λ) 1
    (symSumAdjCLM p Y + σ⁻¹ • VBar)

theorem almStep2Omega_def (S : SymMatrix p) (σ : ℝ) (ΘBar Y : SymMatrix p) :
    almStep2Omega S σ ΘBar Y = phiPlus σ⁻¹ (S + Y - σ⁻¹ • ΘBar) := by rfl
theorem almStep2Gamma_def (lam₁ σ : ℝ) (ZBar Y : SymMatrix p) :
    almStep2Gamma lam₁ σ ZBar Y =
      TauCeti.proximalMap (fun Γ : SymMatrix p ↦ ((σ⁻¹ : ℝ) : EReal) * glConjugate lam₁ Γ) 1
        (Y + σ⁻¹ • ZBar) := by rfl
theorem almStep2Lambda_def (D : Finset (Fin p)) (lam₂ lam₃ lam₄ lam₅ σ : ℝ)
    (VBar : Matrix (Fin p) (Fin p) ℝ) (Y : SymMatrix p) :
    almStep2Lambda D lam₂ lam₃ lam₄ lam₅ σ VBar Y =
      TauCeti.proximalMap (fun Λ : Matrix (Fin p) (Fin p) ℝ ↦
        ((σ⁻¹ : ℝ) : EReal) * hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ Λ) 1
        (symSumAdjCLM p Y + σ⁻¹ • VBar) := by rfl

/-- Linear dual-feasibility residual `(S - Ω + Y, Γ - Y, Λ - T* Y)` in `PrimalSpace p`. -/
def almDualResidual (S : SymMatrix p) (X_D : DualSpace p) : PrimalSpace p :=
  mkPrimal (S - dualOmega X_D + dualY X_D) (dualGamma X_D - dualY X_D)
    (dualLambda X_D - symSumAdjCLM p (dualY X_D))

theorem almDualResidual_def (S : SymMatrix p) (X_D : DualSpace p) :
    almDualResidual S X_D = mkPrimal (S - dualOmega X_D + dualY X_D) (dualGamma X_D - dualY X_D)
      (dualLambda X_D - symSumAdjCLM p (dualY X_D)) := by rfl
@[simp, grind =] theorem primalTheta_almDualResidual (S : SymMatrix p) (X_D : DualSpace p) :
    primalTheta (almDualResidual S X_D) = S - dualOmega X_D + dualY X_D := by
  rw [almDualResidual_def, primalTheta_mkPrimal]
@[simp, grind =] theorem primalZ_almDualResidual (S : SymMatrix p) (X_D : DualSpace p) :
    primalZ (almDualResidual S X_D) = dualGamma X_D - dualY X_D := by
  rw [almDualResidual_def, primalZ_mkPrimal]
@[simp, grind =] theorem primalV_almDualResidual (S : SymMatrix p) (X_D : DualSpace p) :
    primalV (almDualResidual S X_D) = dualLambda X_D - symSumAdjCLM p (dualY X_D) := by
  rw [almDualResidual_def, primalV_mkPrimal]

/-- Step 3 primal multiplier update of Algorithm 2: `X_P - σ • almDualResidual S X_D`. -/
def almPrimalUpdate (S : SymMatrix p) (σ : ℝ) (X_P : PrimalSpace p) (X_D : DualSpace p) :
    PrimalSpace p :=
  X_P - σ • almDualResidual S X_D

theorem almPrimalUpdate_def (S : SymMatrix p) (σ : ℝ) (X_P : PrimalSpace p) (X_D : DualSpace p) :
    almPrimalUpdate S σ X_P X_D = X_P - σ • almDualResidual S X_D := by rfl
@[simp, grind =] theorem primalTheta_almPrimalUpdate (S : SymMatrix p) (σ : ℝ)
    (X_P : PrimalSpace p) (X_D : DualSpace p) :
    primalTheta (almPrimalUpdate S σ X_P X_D) =
      primalTheta X_P - σ • (S - dualOmega X_D + dualY X_D) := by
  rw [almPrimalUpdate_def, primalTheta_sub, primalTheta_smul, primalTheta_almDualResidual]
@[simp, grind =] theorem primalZ_almPrimalUpdate (S : SymMatrix p) (σ : ℝ)
    (X_P : PrimalSpace p) (X_D : DualSpace p) :
    primalZ (almPrimalUpdate S σ X_P X_D) = primalZ X_P - σ • (dualGamma X_D - dualY X_D) := by
  rw [almPrimalUpdate_def, primalZ_sub, primalZ_smul, primalZ_almDualResidual]
@[simp, grind =] theorem primalV_almPrimalUpdate (S : SymMatrix p) (σ : ℝ)
    (X_P : PrimalSpace p) (X_D : DualSpace p) :
    primalV (almPrimalUpdate S σ X_P X_D) =
      primalV X_P - σ • (dualLambda X_D - symSumAdjCLM p (dualY X_D)) := by
  rw [almPrimalUpdate_def, primalV_sub, primalV_smul, primalV_almDualResidual]

section ReducedObjThms
variable {S : SymMatrix p} {D : Finset (Fin p)} {lam₁ lam₂ lam₃ lam₄ lam₅ σ : ℝ}

private lemma dualAugLag_coe_eq_of_ne_top (hσ : 0 < σ) {ΘBar ZBar Y Ω Γ : SymMatrix p}
    {VBar Λ : Matrix (Fin p) (Fin p) ℝ} (hΩ : symNegLogDet Ω ≠ ⊤) (hΓ : glConjugate lam₁ Γ ≠ ⊤)
    (hΛ : hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ Λ ≠ ⊤) :
    dualAugLagrangian S D lam₁ lam₂ lam₃ lam₄ lam₅ σ Y Ω Γ Λ ΘBar ZBar VBar =
      ((σ * ((((σ⁻¹ : ℝ) : EReal) * symNegLogDet Ω).toReal +
          ‖S + Y - σ⁻¹ • ΘBar - Ω‖ ^ 2 / (2 * (1 : ℝ≥0)) +
        ((((σ⁻¹ : ℝ) : EReal) * glConjugate lam₁ Γ).toReal +
          ‖Y + σ⁻¹ • ZBar - Γ‖ ^ 2 / (2 * (1 : ℝ≥0))) +
        ((((σ⁻¹ : ℝ) : EReal) * hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ Λ).toReal +
          ‖symSumAdjCLM p Y + σ⁻¹ • VBar - Λ‖ ^ 2 / (2 * (1 : ℝ≥0)))) -
        (1 / (2 * σ)) * (‖ΘBar‖ ^ 2 + ‖ZBar‖ ^ 2 + ‖VBar‖ ^ 2) - (p : ℝ) : ℝ) : EReal) := by
  rw [toReal_coe_mul_of_ne_top hΩ (symNegLogDet_ne_bot Ω),
    toReal_coe_mul_of_ne_top hΓ (glConjugate_ne_bot lam₁ Γ),
    toReal_coe_mul_of_ne_top hΛ (hubGroupConjugate_ne_bot D lam₂ lam₃ lam₄ lam₅ Λ),
    dualAugLagrangian_def, dualLagrangian_def, dualMinObj_def,
    ← EReal.coe_toReal hΩ (symNegLogDet_ne_bot Ω),
    ← EReal.coe_toReal hΓ (glConjugate_ne_bot lam₁ Γ),
    ← EReal.coe_toReal hΛ (hubGroupConjugate_ne_bot D lam₂ lam₃ lam₄ lam₅ Λ),
    ← EReal.coe_natCast, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_sub,
    ← EReal.coe_add, EReal.coe_eq_coe_iff]
  simp only [EReal.toReal_coe, NNReal.coe_one, mul_one]
  have h1 : ‖S + Y - σ⁻¹ • ΘBar - Ω‖ ^ 2 = ‖(S - Ω + Y) - σ⁻¹ • ΘBar‖ ^ 2 := by
    rw [show S + Y - σ⁻¹ • ΘBar - Ω = (S - Ω + Y) - σ⁻¹ • ΘBar by abel]
  have h2 : ‖Y + σ⁻¹ • ZBar - Γ‖ ^ 2 = ‖(Γ - Y) - σ⁻¹ • ZBar‖ ^ 2 := by
    rw [← norm_neg (Y + σ⁻¹ • ZBar - Γ),
      show -(Y + σ⁻¹ • ZBar - Γ) = (Γ - Y) - σ⁻¹ • ZBar by abel]
  have h3 : ‖symSumAdjCLM p Y + σ⁻¹ • VBar - Λ‖ ^ 2 =
      ‖(Λ - symSumAdjCLM p Y) - σ⁻¹ • VBar‖ ^ 2 := by
    rw [← norm_neg (symSumAdjCLM p Y + σ⁻¹ • VBar - Λ),
      show -(symSumAdjCLM p Y + σ⁻¹ • VBar - Λ) = (Λ - symSumAdjCLM p Y) - σ⁻¹ • VBar by abel]
  rw [h1, h2, h3]
  have ha1 := augLag_sq_identity hσ (S - Ω + Y) ΘBar
  have ha2 := augLag_sq_identity hσ (Γ - Y) ZBar
  have ha3 := augLag_sq_identity hσ (Λ - symSumAdjCLM p Y) VBar
  have hm1 := mul_inv_cancel_left₀ hσ.ne' (symNegLogDet Ω).toReal
  have hm2 := mul_inv_cancel_left₀ hσ.ne' (glConjugate lam₁ Γ).toReal
  have hm3 := mul_inv_cancel_left₀ hσ.ne' (hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ Λ).toReal
  linear_combination -(ha1 + ha2 + ha3) - hm1 - hm2 - hm3

private lemma scaled_dual_props (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂) (h₃ : 0 ≤ lam₃) (h₄ : 0 ≤ lam₄)
    (h₅ : 0 ≤ lam₅) (hσ : 0 < σ) :
    (TauCeti.IsProper (fun Ω : SymMatrix p ↦ ((σ⁻¹ : ℝ) : EReal) * symNegLogDet Ω) ∧
      Convex ℝ {q : SymMatrix p × ℝ | ((σ⁻¹ : ℝ) : EReal) * symNegLogDet q.1 ≤ q.2} ∧
      LowerSemicontinuous (fun Ω : SymMatrix p ↦ ((σ⁻¹ : ℝ) : EReal) * symNegLogDet Ω)) ∧
    (TauCeti.IsProper (fun Γ : SymMatrix p ↦ ((σ⁻¹ : ℝ) : EReal) * glConjugate lam₁ Γ) ∧
      Convex ℝ {q : SymMatrix p × ℝ | ((σ⁻¹ : ℝ) : EReal) * glConjugate lam₁ q.1 ≤ q.2} ∧
      LowerSemicontinuous (fun Γ : SymMatrix p ↦ ((σ⁻¹ : ℝ) : EReal) * glConjugate lam₁ Γ)) ∧
    (TauCeti.IsProper (fun Λ : Matrix (Fin p) (Fin p) ℝ ↦
        ((σ⁻¹ : ℝ) : EReal) * hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ Λ) ∧
      Convex ℝ {q : Matrix (Fin p) (Fin p) ℝ × ℝ |
        ((σ⁻¹ : ℝ) : EReal) * hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ q.1 ≤ q.2} ∧
      LowerSemicontinuous (fun Λ : Matrix (Fin p) (Fin p) ℝ ↦
        ((σ⁻¹ : ℝ) : EReal) * hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ Λ)) :=
  ⟨scaled_ereal_props isProper_symNegLogDet convex_epigraph_symNegLogDet
      lowerSemicontinuous_symNegLogDet (inv_pos.mpr hσ),
    scaled_ereal_props (isProper_glConjugate h₁) (convex_epigraph_glConjugate lam₁)
      (lowerSemicontinuous_glConjugate lam₁) (inv_pos.mpr hσ),
    scaled_ereal_props (isProper_hubGroupConjugate h₂ h₃ h₄ h₅)
      (convex_epigraph_hubGroupConjugate D lam₂ lam₃ lam₄ lam₅)
      (lowerSemicontinuous_hubGroupConjugate D lam₂ lam₃ lam₄ lam₅) (inv_pos.mpr hσ)⟩

/-- The reduced objective `Φ_k(Y)` is a global lower bound on the dual augmented Lagrangian
for every `(Ω, Γ, Λ)`. -/
theorem dualAugLag_ge_almReducedObj (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂) (h₃ : 0 ≤ lam₃) (h₄ : 0 ≤ lam₄)
    (h₅ : 0 ≤ lam₅) (hσ : 0 < σ) (ΘBar ZBar Y Ω Γ : SymMatrix p)
    (VBar Λ : Matrix (Fin p) (Fin p) ℝ) :
    ((almReducedObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ ΘBar ZBar VBar Y : ℝ) : EReal) ≤
      dualAugLagrangian S D lam₁ lam₂ lam₃ lam₄ lam₅ σ Y Ω Γ Λ ΘBar ZBar VBar := by
  by_cases htop : dualMinObj D lam₁ lam₂ lam₃ lam₄ lam₅ Ω Γ Λ = ⊤
  · rw [dualAugLagrangian_def, dualLagrangian_def, htop, EReal.top_sub_coe,
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
  · obtain ⟨hΩ_pd, hΓ_top, hΛ_top⟩ := (dualMinObj_ne_top_iff ..).mp htop
    have hΩ_top : symNegLogDet Ω ≠ ⊤ := by simp [symNegLogDet_of_posDef hΩ_pd]
    obtain ⟨⟨hpH, hcH, hlH⟩, ⟨hpQ, hcQ, hlQ⟩, ⟨hpR, hcR, hlR⟩⟩ :=
      scaled_dual_props (D := D) h₁ h₂ h₃ h₄ h₅ hσ
    have hmt {a : EReal} (ht : a ≠ ⊤) (hb : a ≠ ⊥) : ((σ⁻¹ : ℝ) : EReal) * a ≠ ⊤ := by
      rw [← EReal.coe_toReal ht hb, ← EReal.coe_mul]; exact EReal.coe_ne_top _
    have h1 := TauCeti.moreauEnvelope_le_toReal_add_div hpH hcH hlH zero_lt_one (S + Y - σ⁻¹ • ΘBar)
      (z := Ω) (hmt hΩ_top (symNegLogDet_ne_bot Ω))
    have h2 := TauCeti.moreauEnvelope_le_toReal_add_div hpQ hcQ hlQ zero_lt_one (Y + σ⁻¹ • ZBar)
      (z := Γ) (hmt hΓ_top (glConjugate_ne_bot lam₁ Γ))
    have h3 := TauCeti.moreauEnvelope_le_toReal_add_div hpR hcR hlR zero_lt_one
      (symSumAdjCLM p Y + σ⁻¹ • VBar) (z := Λ)
      (hmt hΛ_top (hubGroupConjugate_ne_bot D lam₂ lam₃ lam₄ lam₅ Λ))
    rw [dualAugLag_coe_eq_of_ne_top hσ hΩ_top hΓ_top hΛ_top, EReal.coe_le_coe_iff,
      almReducedObj_def]
    linarith [mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1 h2) h3) hσ.le]

/-- Exact minimization of the dual augmented Lagrangian in Step 2 of Algorithm 2 attains
`almReducedObj` at `(almStep2Omega, almStep2Gamma, almStep2Lambda)`. -/
theorem dualAugLag_eq_almReducedObj_at_prox (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂) (h₃ : 0 ≤ lam₃)
    (h₄ : 0 ≤ lam₄) (h₅ : 0 ≤ lam₅) (hσ : 0 < σ) (ΘBar ZBar Y : SymMatrix p)
    (VBar : Matrix (Fin p) (Fin p) ℝ) :
    dualAugLagrangian S D lam₁ lam₂ lam₃ lam₄ lam₅ σ Y
        (almStep2Omega S σ ΘBar Y) (almStep2Gamma lam₁ σ ZBar Y)
        (almStep2Lambda D lam₂ lam₃ lam₄ lam₅ σ VBar Y) ΘBar ZBar VBar =
      ((almReducedObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ ΘBar ZBar VBar Y : ℝ) : EReal) := by
  obtain ⟨⟨hpH, hcH, hlH⟩, ⟨hpQ, hcQ, hlQ⟩, ⟨hpR, hcR, hlR⟩⟩ :=
    scaled_dual_props (D := D) h₁ h₂ h₃ h₄ h₅ hσ
  have hΩ_top : symNegLogDet (almStep2Omega S σ ΘBar Y) ≠ ⊤ := by
    simp [almStep2Omega_def, symNegLogDet_of_posDef (posDef_phiPlus (inv_pos.mpr hσ) _)]
  have hΓ_top : glConjugate lam₁ (almStep2Gamma lam₁ σ ZBar Y) ≠ ⊤ := fun hh ↦
    TauCeti.apply_proximalMap_ne_top hpQ hcQ hlQ zero_lt_one (Y + σ⁻¹ • ZBar) <| by
      rw [almStep2Gamma_def] at hh; exact (congrArg (((σ⁻¹ : ℝ) : EReal) * ·) hh).trans
        (EReal.coe_mul_top_of_pos (inv_pos.mpr hσ))
  have hΛ_top : hubGroupConjugate D lam₂ lam₃ lam₄ lam₅
      (almStep2Lambda D lam₂ lam₃ lam₄ lam₅ σ VBar Y) ≠ ⊤ := fun hh ↦
    TauCeti.apply_proximalMap_ne_top hpR hcR hlR zero_lt_one (symSumAdjCLM p Y + σ⁻¹ • VBar) <| by
      rw [almStep2Lambda_def] at hh; exact (congrArg (((σ⁻¹ : ℝ) : EReal) * ·) hh).trans
        (EReal.coe_mul_top_of_pos (inv_pos.mpr hσ))
  have h1 := TauCeti.moreauEnvelope_eq_toReal_add_div hpH hcH hlH zero_lt_one (S + Y - σ⁻¹ • ΘBar)
  have h2 := TauCeti.moreauEnvelope_eq_toReal_add_div hpQ hcQ hlQ zero_lt_one (Y + σ⁻¹ • ZBar)
  have h3 := TauCeti.moreauEnvelope_eq_toReal_add_div hpR hcR hlR zero_lt_one
    (symSumAdjCLM p Y + σ⁻¹ • VBar)
  rw [proximalMap_inv_smul_symNegLogDet hσ _] at h1
  rw [dualAugLag_coe_eq_of_ne_top hσ hΩ_top hΓ_top hΛ_top, EReal.coe_eq_coe_iff,
    almReducedObj_def, h1, h2, h3]; rfl

/-- Closed-form Step 3 primal updates given `Y` and the exact Step 2 prox variables. -/
theorem almPrimalUpdate_at_step2 (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂) (h₃ : 0 ≤ lam₃) (h₄ : 0 ≤ lam₄)
    (h₅ : 0 ≤ lam₅) (hσ : 0 < σ) (X_P : PrimalSpace p) (Y : SymMatrix p) :
    let X_D := mkDual Y (almStep2Omega S σ (primalTheta X_P) Y)
      (almStep2Gamma lam₁ σ (primalZ X_P) Y)
      (almStep2Lambda D lam₂ lam₃ lam₄ lam₅ σ (primalV X_P) Y)
    primalTheta (almPrimalUpdate S σ X_P X_D) = phiPlus σ (-(σ • (S + Y)) + primalTheta X_P) ∧
      primalZ (almPrimalUpdate S σ X_P X_D) = proxGlPenalty (σ * lam₁) (σ • Y + primalZ X_P) ∧
      primalV (almPrimalUpdate S σ X_P X_D) =
        proxHubGroup (σ • hubWeight1 D lam₂ lam₄) (σ • hubWeight2 D lam₃ lam₅)
          (symSumAdjCLM p (σ • Y) + primalV X_P) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [primalTheta_almPrimalUpdate, dualY_mkDual, dualOmega_mkDual, almStep2Omega_def,
      show S - phiPlus σ⁻¹ (S + Y - σ⁻¹ • primalTheta X_P) + Y =
        ((S + Y - σ⁻¹ • primalTheta X_P) - phiPlus σ⁻¹ (S + Y - σ⁻¹ • primalTheta X_P)) +
          σ⁻¹ • primalTheta X_P by abel,
      smul_add, smul_sub_phiPlus_inv hσ, smul_inv_smul₀ hσ.ne',
      show -(σ • (S + Y - σ⁻¹ • primalTheta X_P)) = -(σ • (S + Y)) + primalTheta X_P by
        rw [smul_sub, smul_inv_smul₀ hσ.ne']; abel]; abel
  · rw [primalZ_almPrimalUpdate, dualY_mkDual, dualGamma_mkDual, almStep2Gamma_def,
      proximalMap_inv_mul_glConjugate h₁ hσ,
      show σ • (Y + σ⁻¹ • primalZ X_P) = σ • Y + primalZ X_P by
        rw [smul_add, smul_inv_smul₀ hσ.ne'],
      show Y + σ⁻¹ • primalZ X_P - σ⁻¹ • proxGlPenalty (σ * lam₁) (σ • Y + primalZ X_P) - Y =
        σ⁻¹ • primalZ X_P - σ⁻¹ • proxGlPenalty (σ * lam₁) (σ • Y + primalZ X_P) by abel,
      smul_sub, smul_inv_smul₀ hσ.ne', smul_inv_smul₀ hσ.ne']; abel
  · rw [primalV_almPrimalUpdate, dualY_mkDual, dualLambda_mkDual, almStep2Lambda_def,
      proximalMap_inv_mul_hubGroupConjugate D h₂ h₃ h₄ h₅ hσ,
      show σ • (symSumAdjCLM p Y + σ⁻¹ • primalV X_P) = symSumAdjCLM p (σ • Y) + primalV X_P by
        rw [smul_add, smul_inv_smul₀ hσ.ne', map_smul],
      show symSumAdjCLM p Y + σ⁻¹ • primalV X_P -
          σ⁻¹ • proxHubGroup (σ • hubWeight1 D lam₂ lam₄) (σ • hubWeight2 D lam₃ lam₅)
            (symSumAdjCLM p (σ • Y) + primalV X_P) - symSumAdjCLM p Y =
        σ⁻¹ • primalV X_P -
          σ⁻¹ • proxHubGroup (σ • hubWeight1 D lam₂ lam₄) (σ • hubWeight2 D lam₃ lam₅)
            (symSumAdjCLM p (σ • Y) + primalV X_P) by abel,
      smul_sub, smul_inv_smul₀ hσ.ne', smul_inv_smul₀ hσ.ne']; abel

/-- Gradient formula for the reduced ALM subproblem objective `Φ_k`:
`∇Φ_k(Y) = -Θ⁺ + Z⁺ + T V⁺`. -/
theorem hasGradientAt_almReducedObj (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂) (h₃ : 0 ≤ lam₃) (h₄ : 0 ≤ lam₄)
    (h₅ : 0 ≤ lam₅) (hσ : 0 < σ) (ΘBar ZBar Y : SymMatrix p) (VBar : Matrix (Fin p) (Fin p) ℝ) :
    HasGradientAt (almReducedObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ ΘBar ZBar VBar)
      (-phiPlus σ (-(σ • (S + Y)) + ΘBar) + proxGlPenalty (σ * lam₁) (σ • Y + ZBar) +
        symSumCLM p (proxHubGroup (σ • hubWeight1 D lam₂ lam₄) (σ • hubWeight2 D lam₃ lam₅)
          (symSumAdjCLM p (σ • Y) + VBar))) Y := by
  have hg1 := (hasGradientAt_smul_moreauEnvelope_symNegLogDet hσ S ΘBar Y).hasFDerivAt
  have hg2 := (hasGradientAt_moreauEnvelope_glConjugate h₁ hσ ZBar Y).hasFDerivAt
  have hg3 := (hasGradientAt_moreauEnvelope_hubGroupConjugate D h₂ h₃ h₄ h₅ hσ VBar Y).hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt, map_add, map_add]
  refine ((((hg1.add hg2).add hg3).sub_const
    ((1 / (2 * σ)) * (‖ΘBar‖ ^ 2 + ‖ZBar‖ ^ 2 + ‖VBar‖ ^ 2))).sub_const
      (p : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun Y' ↦ ?_)
  rw [almReducedObj_def]; simp only [Pi.add_apply]; ring

end ReducedObjThms

/-! ### Extended Primal Objective and Maximal Monotone Subdifferential `T_f = ∂f` -/

/-- Linear primal constraint subspace `F_P = {(Θ, Z, V) | Θ = Z + T V}`. -/
def primalLinearSet (p : ℕ) : Set (PrimalSpace p) :=
  {X | primalTheta X = primalZ X + symSumCLM p (primalV X)}

theorem primalLinearSet_def (p : ℕ) :
    primalLinearSet p = {X | primalTheta X = primalZ X + symSumCLM p (primalV X)} := by rfl
@[simp, grind =] theorem mem_primalLinearSet_iff (X : PrimalSpace p) :
    X ∈ primalLinearSet p ↔ primalTheta X = primalZ X + symSumCLM p (primalV X) := by rfl

section PrimalExtDefs
variable (S : SymMatrix p) (D : Finset (Fin p)) (lam₁ lam₂ lam₃ lam₄ lam₅ : ℝ)

/-- Extended-real primal objective `f(X_P) = ⟨S, Θ⟩ - log det(Θ) + Q(Z) + R(V) + δ_{F_P}(X_P)`. -/
def primalExtObj (X : PrimalSpace p) : EReal := by
  classical
  exact if X ∈ primalLinearSet p then
    primalObj S D lam₁ lam₂ lam₃ lam₄ lam₅ (primalTheta X) (primalZ X) (primalV X)
  else ⊤

theorem primalExtObj_def (X : PrimalSpace p) :
    primalExtObj S D lam₁ lam₂ lam₃ lam₄ lam₅ X = by
      classical
      exact if X ∈ primalLinearSet p then
        primalObj S D lam₁ lam₂ lam₃ lam₄ lam₅ (primalTheta X) (primalZ X) (primalV X)
      else ⊤ := by rfl

@[simp] theorem primalExtObj_ne_bot (X : PrimalSpace p) :
    primalExtObj S D lam₁ lam₂ lam₃ lam₄ lam₅ X ≠ ⊥ := by
  by_cases hX : X ∈ primalLinearSet p
  · classical simp only [primalExtObj_def, hX, ↓reduceIte, primalObj_def]
    exact EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, symNegLogDet_ne_bot _⟩
  · classical simp only [primalExtObj_def, hX, ↓reduceIte]; exact top_ne_bot

theorem isProperPotential_primalExtObj :
    VariationalAnalysis.IsProperPotential (primalExtObj S D lam₁ lam₂ lam₃ lam₄ lam₅) :=
  VariationalAnalysis.isProperPotential_iff.mpr
    ⟨primalExtObj_ne_bot S D lam₁ lam₂ lam₃ lam₄ lam₅, mkPrimal (symOne p) (symOne p) 0, by
      classical simp [primalExtObj_def, primalObj_def, symNegLogDet_symOne]⟩

/-- Maximal monotone subdifferential operator `T_f := ∂f` of the extended primal objective. -/
def dhglSubdiffOp : PrimalSpace p → Set (PrimalSpace p) :=
  TauCeti.subdifferential (innerₗ (PrimalSpace p)) (primalExtObj S D lam₁ lam₂ lam₃ lam₄ lam₅)

theorem dhglSubdiffOp_def :
    dhglSubdiffOp S D lam₁ lam₂ lam₃ lam₄ lam₅ =
      TauCeti.subdifferential (innerₗ (PrimalSpace p))
        (primalExtObj S D lam₁ lam₂ lam₃ lam₄ lam₅) := by rfl

/-- Inverse operator `T_f⁻¹` of the primal subdifferential `T_f = ∂f`. -/
def dhglSubdiffOpInv : PrimalSpace p → Set (PrimalSpace p) :=
  MonotoneOperator.opInv (dhglSubdiffOp S D lam₁ lam₂ lam₃ lam₄ lam₅)

theorem dhglSubdiffOpInv_def :
    dhglSubdiffOpInv S D lam₁ lam₂ lam₃ lam₄ lam₅ =
      MonotoneOperator.opInv (dhglSubdiffOp S D lam₁ lam₂ lam₃ lam₄ lam₅) := by rfl

end PrimalExtDefs

section PrimalExtThms
variable {S : SymMatrix p} {D : Finset (Fin p)} {lam₁ lam₂ lam₃ lam₄ lam₅ : ℝ}

@[simp] theorem primalExtObj_of_mem {X : PrimalSpace p} (hX : X ∈ primalLinearSet p) :
    primalExtObj S D lam₁ lam₂ lam₃ lam₄ lam₅ X =
      primalObj S D lam₁ lam₂ lam₃ lam₄ lam₅ (primalTheta X) (primalZ X) (primalV X) := by
  classical simp [primalExtObj_def, hX]

@[simp] theorem primalExtObj_of_not_mem {X : PrimalSpace p} (hX : X ∉ primalLinearSet p) :
    primalExtObj S D lam₁ lam₂ lam₃ lam₄ lam₅ X = ⊤ := by
  classical simp [primalExtObj_def, hX]

private lemma primalExtObj_lt_top_dest {X : PrimalSpace p} {r : ℝ}
    (hX : primalExtObj S D lam₁ lam₂ lam₃ lam₄ lam₅ X ≤ (r : EReal)) :
    X ∈ primalLinearSet p ∧ (primalTheta X : Matrix (Fin p) (Fin p) ℝ).PosDef := by
  have hlin : X ∈ primalLinearSet p := by
    by_contra h; rw [primalExtObj_of_not_mem h] at hX; exact (EReal.coe_lt_top r).not_ge hX
  rw [primalExtObj_of_mem hlin, primalObj_def] at hX
  refine ⟨hlin, (symNegLogDet_lt_top_iff _).mp (by_contra fun h ↦ ?_)⟩
  rw [eq_top_iff.mpr (not_lt.mp h), EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)] at hX
  exact (EReal.coe_lt_top r).not_ge hX

end PrimalExtThms

theorem convex_epigraph_primalExtObj (S : SymMatrix p) (D : Finset (Fin p))
    {lam₁ lam₂ lam₃ lam₄ lam₅ : ℝ} (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂) (h₃ : 0 ≤ lam₃)
    (h₄ : 0 ≤ lam₄) (h₅ : 0 ≤ lam₅) :
    Convex ℝ {q : PrimalSpace p × ℝ | primalExtObj S D lam₁ lam₂ lam₃ lam₄ lam₅ q.1 ≤ q.2} := by
  rintro ⟨X₁, r₁⟩ hX₁ ⟨X₂, r₂⟩ hX₂ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul] at hX₁ hX₂ ⊢
  obtain ⟨hlin1, hpd1⟩ := primalExtObj_lt_top_dest hX₁
  obtain ⟨hlin2, hpd2⟩ := primalExtObj_lt_top_dest hX₂
  have hlin : a • X₁ + b • X₂ ∈ primalLinearSet p := by
    rw [mem_primalLinearSet_iff, primalTheta_add, primalTheta_smul, primalTheta_smul,
      primalZ_add, primalZ_smul, primalZ_smul, primalV_add, primalV_smul, primalV_smul,
      map_add, map_smul, map_smul, (mem_primalLinearSet_iff X₁).mp hlin1,
      (mem_primalLinearSet_iff X₂).mp hlin2, smul_add, smul_add]; abel
  rw [primalExtObj_of_mem hlin1, primalObj_def, symNegLogDet_of_posDef hpd1,
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hX₁
  rw [primalExtObj_of_mem hlin2, primalObj_def, symNegLogDet_of_posDef hpd2,
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hX₂
  have hgl : glPenalty lam₁ (a • primalZ X₁ + b • primalZ X₂) ≤
      a * glPenalty lam₁ (primalZ X₁) + b * glPenalty lam₁ (primalZ X₂) := by
    simpa [EReal.coe_le_coe_iff] using convex_epigraph_glPenalty h₁
      (x := (primalZ X₁, glPenalty lam₁ (primalZ X₁))) (by simp)
      (y := (primalZ X₂, glPenalty lam₁ (primalZ X₂))) (by simp) ha hb hab
  have hhub : hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ (a • primalV X₁ + b • primalV X₂) ≤
      a * hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ (primalV X₁) +
        b * hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ (primalV X₂) := by
    simpa [EReal.coe_le_coe_iff] using convex_epigraph_hubGroupPenalty h₂ h₃ h₄ h₅
      (x := (primalV X₁, hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ (primalV X₁))) (by simp)
      (y := (primalV X₂, hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ (primalV X₂))) (by simp) ha hb hab
  have hlog : symNegLogDet (a • primalTheta X₁ + b • primalTheta X₂) ≤
      ((a * (-Real.log (primalTheta X₁ : Matrix (Fin p) (Fin p) ℝ).det) +
        b * (-Real.log (primalTheta X₂ : Matrix (Fin p) (Fin p) ℝ).det) : ℝ) : EReal) := by
    simpa using convex_epigraph_symNegLogDet
      (x := (primalTheta X₁, -Real.log (primalTheta X₁ : Matrix (Fin p) (Fin p) ℝ).det))
      (by simp [symNegLogDet_of_posDef hpd1])
      (y := (primalTheta X₂, -Real.log (primalTheta X₂ : Matrix (Fin p) (Fin p) ℝ).det))
      (by simp [symNegLogDet_of_posDef hpd2]) ha hb hab
  rw [primalExtObj_of_mem hlin, primalObj_def, primalTheta_add, primalTheta_smul, primalTheta_smul,
    primalZ_add, primalZ_smul, primalZ_smul, primalV_add, primalV_smul, primalV_smul]
  refine (add_le_add_right hlog _).trans ?_
  rw [← EReal.coe_add, EReal.coe_le_coe_iff, inner_add_right, real_inner_smul_right,
    real_inner_smul_right]; nlinarith

theorem lowerSemicontinuous_primalExtObj (S : SymMatrix p) (D : Finset (Fin p))
    (lam₁ lam₂ lam₃ lam₄ lam₅ : ℝ) :
    LowerSemicontinuous (primalExtObj S D lam₁ lam₂ lam₃ lam₄ lam₅) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]; intro y; induction y using EReal.rec
  · convert isClosed_empty; ext X; simp [primalExtObj_ne_bot]
  · rename_i r
    let g : PrimalSpace p → ℝ := fun X ↦
      ⟪S, primalTheta X⟫_ℝ + glPenalty lam₁ (primalZ X) +
        hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ (primalV X)
    have hg_cont : Continuous g :=
      ((continuous_const.inner continuous_primalTheta).add
        ((continuous_glPenalty lam₁).comp continuous_primalZ)).add
        ((continuous_hubGroupPenalty D lam₂ lam₃ lam₄ lam₅).comp continuous_primalV)
    have heq : primalExtObj S D lam₁ lam₂ lam₃ lam₄ lam₅ ⁻¹' Iic (r : EReal) =
        primalLinearSet p ∩ {X : PrimalSpace p |
          symNegLogDet (primalTheta X) ≤ ((r - g X : ℝ) : EReal)} := by
      ext X; simp only [mem_preimage, mem_Iic, mem_inter_iff, mem_ofPred_eq]
      by_cases hX : X ∈ primalLinearSet p
      · simp only [hX, primalExtObj_of_mem hX, primalObj_def, true_and]
        change ((g X : ℝ) : EReal) + symNegLogDet (primalTheta X) ≤ (r : EReal) ↔ _
        rcases eq_or_ne (symNegLogDet (primalTheta X)) ⊤ with htop | hntop
        · rw [htop, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
          exact ⟨fun h ↦ absurd h (EReal.coe_lt_top _).not_ge,
            fun h ↦ absurd h (EReal.coe_lt_top _).not_ge⟩
        · rw [← EReal.coe_toReal hntop (symNegLogDet_ne_bot _), ← EReal.coe_add,
            EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]; constructor <;> intro h <;> linarith
      · simp [hX, (EReal.coe_lt_top r).not_ge]
    rw [heq]
    exact (isClosed_eq continuous_primalTheta
      (continuous_primalZ.add ((symSumCLM p).continuous.comp continuous_primalV))).inter
      ((isClosed_epigraph_of_lsc lowerSemicontinuous_symNegLogDet).preimage
        (continuous_primalTheta.prodMk (continuous_const.sub hg_cont)))
  · convert isClosed_univ; ext X; simp

/-- Rockafellar maximal monotonicity of `T_f = ∂f` on `PrimalSpace p`. -/
theorem isMaximalMonotone_dhglSubdiffOp (S : SymMatrix p) (D : Finset (Fin p))
    {lam₁ lam₂ lam₃ lam₄ lam₅ : ℝ} (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂) (h₃ : 0 ≤ lam₃)
    (h₄ : 0 ≤ lam₄) (h₅ : 0 ≤ lam₅) :
    MonotoneOperator.IsMaximalMonotone (dhglSubdiffOp S D lam₁ lam₂ lam₃ lam₄ lam₅) :=
  MonotoneOperator.isMaximalMonotone_subdifferential
    (isProperPotential_primalExtObj S D lam₁ lam₂ lam₃ lam₄ lam₅)
    (convex_epigraph_primalExtObj S D h₁ h₂ h₃ h₄ h₅)
    (lowerSemicontinuous_primalExtObj S D lam₁ lam₂ lam₃ lam₄ lam₅)

/-- Zero set of `T_f = ∂f` equals the primal optimal solution set of `(P)`. -/
theorem mem_zeroSet_dhglSubdiffOp_iff {S : SymMatrix p} {D : Finset (Fin p)}
    {lam₁ lam₂ lam₃ lam₄ lam₅ : ℝ} (X : PrimalSpace p) :
    X ∈ MonotoneOperator.zeroSet (dhglSubdiffOp S D lam₁ lam₂ lam₃ lam₄ lam₅) ↔
      IsPrimalOptimal S D lam₁ lam₂ lam₃ lam₄ lam₅ X := by
  rw [MonotoneOperator.mem_zeroSet_iff, dhglSubdiffOp_def,
    VariationalAnalysis.zero_mem_subdifferential_iff_isMinOn (innerₗ (PrimalSpace p))
      (isProperPotential_primalExtObj S D lam₁ lam₂ lam₃ lam₄ lam₅), isPrimalOptimal_iff]
  constructor
  · intro hmin
    have hle1 := isMinOn_iff.mp hmin (mkPrimal (symOne p) (symOne p) 0) (mem_univ _)
    rw [primalExtObj_of_mem (X := mkPrimal (symOne p) (symOne p) 0) (by simp), primalObj_def,
      primalTheta_mkPrimal, symNegLogDet_symOne, add_zero] at hle1
    obtain ⟨hX_lin, hX_pd⟩ := primalExtObj_lt_top_dest hle1
    refine ⟨(mem_primalFeasibleSet_iff X).mpr ⟨(mem_primalLinearSet_iff X).mp hX_lin,
      hX_pd.posSemidef⟩, isMinOn_iff.mpr fun X' hX' ↦ ?_⟩
    have h := isMinOn_iff.mp hmin X' (mem_univ X')
    rwa [primalExtObj_of_mem hX_lin, primalExtObj_of_mem hX'] at h
  · rintro ⟨hfeas, hmin⟩
    have hX_lin : X ∈ primalLinearSet p := ((mem_primalFeasibleSet_iff X).mp hfeas).1
    refine isMinOn_iff.mpr fun X' _ ↦ ?_
    by_cases hX' : X' ∈ primalLinearSet p
    · rw [primalExtObj_of_mem hX_lin, primalExtObj_of_mem hX']; exact isMinOn_iff.mp hmin X' hX'
    · rw [primalExtObj_of_not_mem hX']; exact le_top

/-- Variational characterization `T_f⁻¹(U_P) = argmin {f(X_P) - ⟨U_P, X_P⟩}` (correcting the
source typo `f_k` for `f` in Section 3.2.2). -/
theorem mem_dhglSubdiffOpInv_iff_isMinOn {S : SymMatrix p} {D : Finset (Fin p)}
    {lam₁ lam₂ lam₃ lam₄ lam₅ : ℝ} (U X : PrimalSpace p) :
    X ∈ dhglSubdiffOpInv S D lam₁ lam₂ lam₃ lam₄ lam₅ U ↔
      IsMinOn (fun X' : PrimalSpace p ↦
        primalExtObj S D lam₁ lam₂ lam₃ lam₄ lam₅ X' - (⟪U, X'⟫_ℝ : EReal)) univ X := by
  rw [dhglSubdiffOpInv_def, MonotoneOperator.mem_opInv_iff, dhglSubdiffOp_def,
    TauCeti.mem_subdifferential_iff, isMinOn_iff]
  set f := primalExtObj S D lam₁ lam₂ lam₃ lam₄ lam₅
  have hbot : ∀ X', f X' ≠ ⊥ := primalExtObj_ne_bot S D lam₁ lam₂ lam₃ lam₄ lam₅
  have hstep {X' : PrimalSpace p} (hX : f X ≠ ⊤) (hX' : f X' ≠ ⊤) :
      f X + ((innerₗ (PrimalSpace p) (X' - X) U : ℝ) : EReal) ≤ f X' ↔
        f X - (⟪U, X⟫_ℝ : EReal) ≤ f X' - (⟪U, X'⟫_ℝ : EReal) := by
    rw [← EReal.coe_toReal hX (hbot X), ← EReal.coe_toReal hX' (hbot X'), innerₗ_apply_apply,
      inner_sub_left, ← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff,
      EReal.coe_le_coe_iff, real_inner_comm X' U, real_inner_comm X U]
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨_, hX_top, hsub⟩ X' _
    rcases eq_or_ne (f X') ⊤ with htop | hntop
    · rw [htop, EReal.top_sub_coe]; exact le_top
    · exact (hstep hX_top hntop).mp (hsub X')
  · intro hmin
    obtain ⟨X₀, hX₀⟩ := (isProperPotential_primalExtObj S D lam₁ lam₂ lam₃ lam₄ lam₅).exists_ne_top
    change f X₀ ≠ ⊤ at hX₀
    have hX_top : f X ≠ ⊤ := fun htop ↦ by
      have hle := hmin X₀ (mem_univ X₀)
      rw [htop, EReal.top_sub_coe, ← EReal.coe_toReal hX₀ (hbot X₀), ← EReal.coe_sub] at hle
      exact (EReal.coe_lt_top _).not_ge hle
    refine ⟨hbot X, hX_top, fun X' ↦ ?_⟩
    rcases eq_or_ne (f X') ⊤ with htop | hntop
    · rw [htop]; exact le_top
    · exact (hstep hX_top hntop).mpr (hmin X' (mem_univ X'))

/-! ### Subproblem Objectives `f_k`, `g_k`, Completing-the-Square Bridge, and Stopping Criteria -/

section SubproblemDefs
variable (S : SymMatrix p) (D : Finset (Fin p)) (lam₁ lam₂ lam₃ lam₄ lam₅ σ : ℝ)

/-- Dual ALM subproblem objective `f_k(X_D) = L_{σ_k}(X_D; X_P^k)`. -/
def almDualSubObj (X_P_k : PrimalSpace p) (X_D : DualSpace p) : EReal :=
  dualAugLagrangian S D lam₁ lam₂ lam₃ lam₄ lam₅ σ
    (dualY X_D) (dualOmega X_D) (dualGamma X_D) (dualLambda X_D)
    (primalTheta X_P_k) (primalZ X_P_k) (primalV X_P_k)

theorem almDualSubObj_def (X_P_k : PrimalSpace p) (X_D : DualSpace p) :
    almDualSubObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ X_P_k X_D =
      dualAugLagrangian S D lam₁ lam₂ lam₃ lam₄ lam₅ σ
        (dualY X_D) (dualOmega X_D) (dualGamma X_D) (dualLambda X_D)
        (primalTheta X_P_k) (primalZ X_P_k) (primalV X_P_k) := by rfl

/-- Primal proximal subproblem objective `g_k(X_P) = -f(X_P) - (1 / (2 σ_k)) ‖X_P - X_P^k‖²`. -/
def almPrimalSubObj (X_P_k X_P : PrimalSpace p) : EReal :=
  -(primalExtObj S D lam₁ lam₂ lam₃ lam₄ lam₅ X_P) -
    (((1 / (2 * σ)) * ‖X_P - X_P_k‖ ^ 2 : ℝ) : EReal)

theorem almPrimalSubObj_def (X_P_k X_P : PrimalSpace p) :
    almPrimalSubObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ X_P_k X_P =
      -(primalExtObj S D lam₁ lam₂ lam₃ lam₄ lam₅ X_P) -
        (((1 / (2 * σ)) * ‖X_P - X_P_k‖ ^ 2 : ℝ) : EReal) := by rfl

/-- Rockafellar stopping criterion `(A)`: `f_k(X_D^{k+1}) - inf f_k ≤ ε_k² / (2 σ_k)`. -/
def almStoppingA (ε : ℝ) (X_P_k : PrimalSpace p) (X_D_next : DualSpace p) : Prop :=
  almDualSubObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ X_P_k X_D_next -
    (⨅ X_D : DualSpace p, almDualSubObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ X_P_k X_D) ≤
    ((ε ^ 2 / (2 * σ) : ℝ) : EReal)

/-- Rockafellar stopping criterion `(B)`:
`f_k(X_D^{k+1}) - inf f_k ≤ (δ_k² / (2 σ_k)) ‖X_P^{k+1} - X_P^k‖²`. -/
def almStoppingB (δ : ℝ) (X_P_k X_P_next : PrimalSpace p) (X_D_next : DualSpace p) : Prop :=
  almDualSubObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ X_P_k X_D_next -
    (⨅ X_D : DualSpace p, almDualSubObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ X_P_k X_D) ≤
    ((δ ^ 2 / (2 * σ) * ‖X_P_next - X_P_k‖ ^ 2 : ℝ) : EReal)

/-- Implementable stopping criterion `(A')`: `f_k(X_D^{k+1}) - g_k(X_P^{k+1}) ≤ ε_k² / (2 σ_k)`. -/
def almStoppingA' (ε : ℝ) (X_P_k X_P_next : PrimalSpace p) (X_D_next : DualSpace p) : Prop :=
  almDualSubObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ X_P_k X_D_next -
    almPrimalSubObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ X_P_k X_P_next ≤
    ((ε ^ 2 / (2 * σ) : ℝ) : EReal)

/-- Implementable stopping criterion `(B')`:
`f_k(X_D^{k+1}) - g_k(X_P^{k+1}) ≤ (δ_k² / (2 σ_k)) ‖X_P^{k+1} - X_P^k‖²`. -/
def almStoppingB' (δ : ℝ) (X_P_k X_P_next : PrimalSpace p) (X_D_next : DualSpace p) : Prop :=
  almDualSubObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ X_P_k X_D_next -
    almPrimalSubObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ X_P_k X_P_next ≤
    ((δ ^ 2 / (2 * σ) * ‖X_P_next - X_P_k‖ ^ 2 : ℝ) : EReal)

@[simp, grind =] theorem almStoppingA_iff (ε : ℝ) (X_P_k : PrimalSpace p) (X_D_next : DualSpace p) :
    almStoppingA S D lam₁ lam₂ lam₃ lam₄ lam₅ σ ε X_P_k X_D_next ↔
      almDualSubObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ X_P_k X_D_next -
        (⨅ X_D : DualSpace p, almDualSubObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ X_P_k X_D) ≤
        ((ε ^ 2 / (2 * σ) : ℝ) : EReal) := by rfl
@[simp, grind =] theorem almStoppingB_iff (δ : ℝ) (X_P_k X_P_next : PrimalSpace p)
    (X_D_next : DualSpace p) :
    almStoppingB S D lam₁ lam₂ lam₃ lam₄ lam₅ σ δ X_P_k X_P_next X_D_next ↔
      almDualSubObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ X_P_k X_D_next -
        (⨅ X_D : DualSpace p, almDualSubObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ X_P_k X_D) ≤
        ((δ ^ 2 / (2 * σ) * ‖X_P_next - X_P_k‖ ^ 2 : ℝ) : EReal) := by rfl
@[simp, grind =] theorem almStoppingA'_iff (ε : ℝ) (X_P_k X_P_next : PrimalSpace p)
    (X_D_next : DualSpace p) :
    almStoppingA' S D lam₁ lam₂ lam₃ lam₄ lam₅ σ ε X_P_k X_P_next X_D_next ↔
      almDualSubObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ X_P_k X_D_next -
        almPrimalSubObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ X_P_k X_P_next ≤
        ((ε ^ 2 / (2 * σ) : ℝ) : EReal) := by rfl
@[simp, grind =] theorem almStoppingB'_iff (δ : ℝ) (X_P_k X_P_next : PrimalSpace p)
    (X_D_next : DualSpace p) :
    almStoppingB' S D lam₁ lam₂ lam₃ lam₄ lam₅ σ δ X_P_k X_P_next X_D_next ↔
      almDualSubObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ X_P_k X_D_next -
        almPrimalSubObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ X_P_k X_P_next ≤
        ((δ ^ 2 / (2 * σ) * ‖X_P_next - X_P_k‖ ^ 2 : ℝ) : EReal) := by rfl

/-- Feasibility remark for `(A')` (Section 3.2.1): if `X_P ∉ F_P`, then `g_k(X_P) = ⊥`. -/
theorem almPrimalSubObj_eq_bot_of_not_feasible (X_P_k : PrimalSpace p) {X_P : PrimalSpace p}
    (hnot : X_P ∉ primalLinearSet p) :
    almPrimalSubObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ X_P_k X_P = ⊥ := by
  rw [almPrimalSubObj_def, primalExtObj_of_not_mem hnot]; simp

end SubproblemDefs

section SubproblemDuality
variable {S : SymMatrix p} {D : Finset (Fin p)} {lam₁ lam₂ lam₃ lam₄ lam₅ σ : ℝ}

/-- Completing-the-square identity linking `dualLagrangian` and `almDualSubObj` via
`almPrimalUpdate`. -/
theorem dualLagrangian_sub_quad_eq_almDualSubObj_sub_quad (hσ : 0 < σ)
    (X_P_k X_P : PrimalSpace p) (X_D : DualSpace p) :
    dualLagrangian S D lam₁ lam₂ lam₃ lam₄ lam₅ (dualY X_D) (dualOmega X_D) (dualGamma X_D)
        (dualLambda X_D) (primalTheta X_P) (primalZ X_P) (primalV X_P) -
        (((1 / (2 * σ)) * ‖X_P - X_P_k‖ ^ 2 : ℝ) : EReal) =
      almDualSubObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ X_P_k X_D -
        (((1 / (2 * σ)) * ‖X_P - almPrimalUpdate S σ X_P_k X_D‖ ^ 2 : ℝ) : EReal) := by
  have hsq := complete_sq_primal hσ X_P X_P_k (almDualResidual S X_D)
  rw [← almPrimalUpdate_def, inner_primalSpace, inner_primalSpace,
    norm_primalSpace_sq (almDualResidual S X_D), primalTheta_almDualResidual,
    primalZ_almDualResidual, primalV_almDualResidual] at hsq
  rw [almDualSubObj_def, dualAugLagrangian_def, dualLagrangian_def, dualLagrangian_def]
  set d := dualMinObj D lam₁ lam₂ lam₃ lam₄ lam₅ (dualOmega X_D) (dualGamma X_D) (dualLambda X_D)
  rcases eq_or_ne d ⊤ with htop | hntop
  · rw [htop, EReal.top_sub_coe, EReal.top_sub_coe, EReal.top_sub_coe,
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), EReal.top_sub_coe]
  · rw [← EReal.coe_toReal hntop (dualMinObj_ne_bot D lam₁ lam₂ lam₃ lam₄ lam₅ _ _ _),
      ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_sub,
      EReal.coe_eq_coe_iff]; linarith

/-- Variational representation `f_k(X_D) = sup_{X_P} {L(X_D; X_P) - (1/(2σ)) ‖X_P - X_P^k‖²}`. -/
theorem almDualSubObj_eq_iSup_dualLagrangian_sub_quad (hσ : 0 < σ) (X_P_k : PrimalSpace p)
    (X_D : DualSpace p) :
    almDualSubObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ X_P_k X_D =
      ⨆ X_P : PrimalSpace p,
        dualLagrangian S D lam₁ lam₂ lam₃ lam₄ lam₅ (dualY X_D) (dualOmega X_D) (dualGamma X_D)
          (dualLambda X_D) (primalTheta X_P) (primalZ X_P) (primalV X_P) -
          (((1 / (2 * σ)) * ‖X_P - X_P_k‖ ^ 2 : ℝ) : EReal) :=
  le_antisymm (le_iSup_of_le (almPrimalUpdate S σ X_P_k X_D) <| by
      rw [dualLagrangian_sub_quad_eq_almDualSubObj_sub_quad hσ, sub_self, norm_zero,
        zero_pow two_ne_zero, mul_zero, EReal.coe_zero, sub_zero])
    (iSup_le fun X_P ↦ by
      rw [dualLagrangian_sub_quad_eq_almDualSubObj_sub_quad hσ]
      exact ereal_sub_coe_le_self _ (by positivity))

end SubproblemDuality

/-- Unconditional weak duality `-f(X_P) ≤ L(X_D; X_P)` for all primal and dual variables. -/
theorem neg_primalExtObj_le_dualLagrangian (S : SymMatrix p) (D : Finset (Fin p))
    (lam₁ lam₂ lam₃ lam₄ lam₅ : ℝ) (X_P : PrimalSpace p) (X_D : DualSpace p) :
    -(primalExtObj S D lam₁ lam₂ lam₃ lam₄ lam₅ X_P) ≤
      dualLagrangian S D lam₁ lam₂ lam₃ lam₄ lam₅ (dualY X_D) (dualOmega X_D) (dualGamma X_D)
        (dualLambda X_D) (primalTheta X_P) (primalZ X_P) (primalV X_P) := by
  by_cases hlin : X_P ∈ primalLinearSet p
  · rw [primalExtObj_of_mem hlin, primalObj_def]
    by_cases hΘ : (primalTheta X_P : Matrix (Fin p) (Fin p) ℝ).PosDef
    · by_cases htop : dualMinObj D lam₁ lam₂ lam₃ lam₄ lam₅ (dualOmega X_D) (dualGamma X_D)
          (dualLambda X_D) = ⊤
      · rw [dualLagrangian_def, htop, EReal.top_sub_coe]; exact le_top
      · obtain ⟨hΩ, hΓ_top, hΛ_top⟩ := (dualMinObj_ne_top_iff ..).mp htop
        have hfyQ := TauCeti.le_toReal_add_toReal_fenchelConjugate (B := innerₗ (SymMatrix p))
          (f := fun Z' ↦ (glPenalty lam₁ Z' : EReal)) (x := primalZ X_P) (y := dualGamma X_D)
          (EReal.coe_ne_top _) (glConjugate_def lam₁ (dualGamma X_D) ▸ hΓ_top)
        rw [innerₗ_apply_apply, EReal.toReal_coe, ← glConjugate_def] at hfyQ
        have hfyR := TauCeti.le_toReal_add_toReal_fenchelConjugate
          (B := innerₗ (Matrix (Fin p) (Fin p) ℝ))
          (f := fun V' ↦ (hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ V' : EReal)) (x := primalV X_P)
          (y := dualLambda X_D) (EReal.coe_ne_top _)
          (hubGroupConjugate_def D lam₂ lam₃ lam₄ lam₅ (dualLambda X_D) ▸ hΛ_top)
        rw [innerₗ_apply_apply, EReal.toReal_coe, ← hubGroupConjugate_def] at hfyR
        have htan := Matrix.log_det_le_add_trace_mul_sub hΩ.inv hΘ
        rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Real.log_inv,
          Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hΩ.det_pos.ne'), mul_sub,
          Matrix.trace_sub, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hΩ.det_pos.ne'),
          Matrix.trace_one, Fintype.card_fin, ← selfAdjoint.inner_eq_trace_mul] at htan
        have hY_cancel : ⟪primalTheta X_P, dualY X_D⟫_ℝ =
            ⟪primalZ X_P, dualY X_D⟫_ℝ + ⟪primalV X_P, symSumAdjCLM p (dualY X_D)⟫_ℝ := by
          rw [(mem_primalLinearSet_iff X_P).mp hlin, inner_add_left, inner_symSumCLM_eq]
        rw [symNegLogDet_of_posDef hΘ, ← EReal.coe_add, ← EReal.coe_neg, dualLagrangian_def,
          dualMinObj_def, symNegLogDet_of_posDef hΩ,
          ← EReal.coe_toReal hΓ_top (glConjugate_ne_bot lam₁ _),
          ← EReal.coe_toReal hΛ_top (hubGroupConjugate_ne_bot D lam₂ lam₃ lam₄ lam₅ _),
          ← EReal.coe_natCast, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_sub,
          EReal.coe_le_coe_iff, inner_add_right, inner_sub_right, inner_sub_right, inner_sub_right,
          hY_cancel, real_inner_comm (primalTheta X_P) S]; linarith
    · rw [symNegLogDet_of_not_posDef hΘ, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]; simp
  · rw [primalExtObj_of_not_mem hlin]; simp

section MinimaxAndStopping
variable {S : SymMatrix p} {D : Finset (Fin p)} {lam₁ lam₂ lam₃ lam₄ lam₅ σ : ℝ}

/-- Fundamental quadratic duality bound:
`g_k(X_P) ≤ f_k(X_D) - (1 / (2 σ)) ‖X_P - X_P⁺‖²`. -/
theorem almPrimalSubObj_le_almDualSubObj_sub_quad (hσ : 0 < σ) (X_P_k X_P : PrimalSpace p)
    (X_D : DualSpace p) :
    almPrimalSubObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ X_P_k X_P ≤
      almDualSubObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ X_P_k X_D -
        (((1 / (2 * σ)) * ‖X_P - almPrimalUpdate S σ X_P_k X_D‖ ^ 2 : ℝ) : EReal) := by
  rw [← dualLagrangian_sub_quad_eq_almDualSubObj_sub_quad hσ, almPrimalSubObj_def]
  exact EReal.sub_le_sub (neg_primalExtObj_le_dualLagrangian S D lam₁ lam₂ lam₃ lam₄ lam₅ X_P X_D)
    le_rfl

/-- The proximal resolvent `p_k = P_{σ T_f}(X_P^k)` maximizes `g_k` over `PrimalSpace p`, and
attains a finite real value. -/
theorem almPrimalSubObj_resolvent_isMax (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂) (h₃ : 0 ≤ lam₃)
    (h₄ : 0 ≤ lam₄) (h₅ : 0 ≤ lam₅) (hσ : 0 < σ) (X_P_k : PrimalSpace p) :
    let p_k := MonotoneOperator.precondResolvent (ContinuousLinearMap.id ℝ (PrimalSpace p))
      (dhglSubdiffOp S D lam₁ lam₂ lam₃ lam₄ lam₅) σ X_P_k
    almPrimalSubObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ X_P_k p_k ≠ ⊥ ∧
      almPrimalSubObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ X_P_k p_k ≠ ⊤ ∧
      ∀ X_P : PrimalSpace p,
        almPrimalSubObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ X_P_k X_P ≤
          almPrimalSubObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ X_P_k p_k := by
  intro p_k
  have hmem : (1 / σ) • (X_P_k - p_k) ∈
      TauCeti.subdifferential (innerₗ (PrimalSpace p)) (primalExtObj S D lam₁ lam₂ lam₃ lam₄ lam₅)
        p_k := (isMaximalMonotone_dhglSubdiffOp S D h₁ h₂ h₃ h₄ h₅).precondResolvent_mem
    MonotoneOperator.isMetricOperator_id hσ X_P_k
  obtain ⟨hbot, htop, hsub⟩ := (TauCeti.mem_subdifferential_iff ..).mp hmem
  have hgp_eq : almPrimalSubObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ X_P_k p_k =
      ((-(primalExtObj S D lam₁ lam₂ lam₃ lam₄ lam₅ p_k).toReal -
        (1 / (2 * σ)) * ‖p_k - X_P_k‖ ^ 2 : ℝ) : EReal) := by
    conv_lhs => rw [almPrimalSubObj_def, ← EReal.coe_toReal htop hbot, ← EReal.coe_neg,
      ← EReal.coe_sub]
  refine ⟨by rw [hgp_eq]; exact EReal.coe_ne_bot _, by rw [hgp_eq]; exact EReal.coe_ne_top _,
    fun X_P ↦ ?_⟩
  rcases eq_or_ne (primalExtObj S D lam₁ lam₂ lam₃ lam₄ lam₅ X_P) ⊤ with hX_top | hX_ntop
  · rw [almPrimalSubObj_def, hX_top]; simp
  · have h := hsub X_P
    rw [← EReal.coe_toReal htop hbot, ← EReal.coe_toReal hX_ntop
      (primalExtObj_ne_bot S D lam₁ lam₂ lam₃ lam₄ lam₅ X_P), innerₗ_apply_apply,
      real_inner_smul_right, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
    have hnorm := norm_add_sq_real (X_P - p_k) (p_k - X_P_k)
    rw [show (X_P - p_k) + (p_k - X_P_k) = X_P - X_P_k by abel,
      show p_k - X_P_k = -(X_P_k - p_k) by abel, inner_neg_right, norm_neg] at hnorm
    rw [hgp_eq, almPrimalSubObj_def, ← EReal.coe_toReal hX_ntop
      (primalExtObj_ne_bot S D lam₁ lam₂ lam₃ lam₄ lam₅ X_P), ← EReal.coe_neg, ← EReal.coe_sub,
      EReal.coe_le_coe_iff]
    have hmul : (1 / (2 * σ)) * ‖X_P - X_P_k‖ ^ 2 - (1 / (2 * σ)) * ‖p_k - X_P_k‖ ^ 2 =
        (1 / (2 * σ)) * ‖X_P - p_k‖ ^ 2 - (1 / σ) * ⟪X_P - p_k, X_P_k - p_k⟫_ℝ := by
      rw [hnorm, norm_sub_rev p_k X_P_k]; field_simp [hσ.ne']; ring
    linarith [show 0 ≤ (1 / (2 * σ)) * ‖X_P - p_k‖ ^ 2 by positivity]

private lemma log_det_phiPlus_le (hσ : 0 < σ) (G : SymMatrix p) :
    Real.log ((phiPlus σ⁻¹ G : SymMatrix p) : Matrix (Fin p) (Fin p) ℝ).det ≤
      (p : ℝ) * (‖G‖ + Real.sqrt σ⁻¹) := by
  obtain ⟨P, d, hP, hPtP, _, hG⟩ := exists_orth_antitone_eigendecomp G
  have hdet : ((phiPlus σ⁻¹ G : SymMatrix p) : Matrix (Fin p) (Fin p) ℝ).det =
      ∏ i : Fin p, phiPlusScalar σ⁻¹ (d i) := by
    rw [coe_phiPlus_of_orth_eigendecomp hP hG, Matrix.det_mul, Matrix.det_mul, mul_right_comm,
      ← Matrix.det_mul, hP, Matrix.det_one, one_mul, Matrix.det_diagonal]
    exact Finset.prod_congr rfl fun i _ ↦ phiPlusVec_apply _ _ i
  rw [hdet, Real.log_prod fun i _ ↦ (phiPlusScalar_pos (inv_pos.mpr hσ) (d i)).ne']
  have hnorm_d : ‖Matrix.diagonal d‖ = ‖G‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    have htr (A : Matrix (Fin p) (Fin p) ℝ) : ‖A‖ ^ 2 = (Aᵀ * A).trace := by
      rw [← real_inner_self_eq_norm_sq, inner_matrix_apply, Matrix.trace, Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [Matrix.mul_apply]
    rw [← norm_coe_symMatrix, hG, htr, htr, Matrix.diagonal_transpose,
      show (P * Matrix.diagonal d * Pᵀ)ᵀ * (P * Matrix.diagonal d * Pᵀ) =
        P * (Matrix.diagonal d * Matrix.diagonal d) * Pᵀ by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
          Matrix.mul_assoc]; rw [← Matrix.mul_assoc Pᵀ P, hPtP, one_mul],
      Matrix.trace_mul_comm (P * (Matrix.diagonal d * Matrix.diagonal d)) Pᵀ,
      ← Matrix.mul_assoc Pᵀ P, hPtP, one_mul]
  calc ∑ i : Fin p, Real.log (phiPlusScalar σ⁻¹ (d i))
      ≤ ∑ _i : Fin p, (‖G‖ + Real.sqrt σ⁻¹) := Finset.sum_le_sum fun i _ ↦ ?_
    _ = (p : ℝ) * (‖G‖ + Real.sqrt σ⁻¹) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hdi : |d i| ≤ ‖G‖ := by
    rw [← hnorm_d]; refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp ?_
    rw [sq_abs, sq, ← real_inner_self_eq_norm_sq, inner_matrix_apply]
    have h1 := Finset.single_le_sum (f := fun a : Fin p ↦
        ∑ b : Fin p, Matrix.diagonal d a b * Matrix.diagonal d a b)
      (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ mul_self_nonneg _) (Finset.mem_univ i)
    have h2 := Finset.single_le_sum (f := fun b : Fin p ↦
        Matrix.diagonal d i b * Matrix.diagonal d i b)
      (fun b _ ↦ mul_self_nonneg _) (Finset.mem_univ i)
    simp only [Matrix.diagonal_apply_eq] at h2; linarith
  have hsqrt : Real.sqrt (d i ^ 2 + 4 * σ⁻¹) ≤ |d i| + 2 * Real.sqrt σ⁻¹ :=
    (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp <| by
      rw [Real.sq_sqrt (by positivity : 0 ≤ d i ^ 2 + 4 * σ⁻¹)]
      nlinarith [sq_abs (d i), Real.sq_sqrt (inv_nonneg.mpr hσ.le), abs_nonneg (d i),
        Real.sqrt_nonneg σ⁻¹]
  have hlog := Real.log_le_sub_one_of_pos (phiPlusScalar_pos (inv_pos.mpr hσ) (d i))
  rw [phiPlusScalar_def] at hlog ⊢; linarith [le_abs_self (d i)]

private lemma exists_isMinOn_almReducedObj (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂) (h₃ : 0 ≤ lam₃)
    (h₄ : 0 ≤ lam₄) (h₅ : 0 ≤ lam₅) (hσ : 0 < σ) (Θk Zk : SymMatrix p)
    (Vk : Matrix (Fin p) (Fin p) ℝ) :
    ∃ YStar : SymMatrix p,
      IsMinOn (almReducedObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ Θk Zk Vk) univ YStar := by
  set Φ := almReducedObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ Θk Zk Vk
  have hΦ_cont : Continuous Φ := continuous_iff_continuousAt.mpr fun Y ↦
    (hasGradientAt_almReducedObj h₁ h₂ h₃ h₄ h₅ hσ Θk Zk Y Vk).hasFDerivAt.continuousAt
  obtain ⟨M_Q, hM_Q⟩ := isBounded_iff_forall_norm_le.mp (isCompact_dom_glConjugate h₁).isBounded
  obtain ⟨_, ⟨hpQ, hcQ, hlQ⟩, ⟨hpR, hcR, hlR⟩⟩ := scaled_dual_props (D := D) h₁ h₂ h₃ h₄ h₅ hσ
  set A : ℝ := σ⁻¹ * ‖Zk‖ + max 0 M_Q
  set C0 : ℝ := (p : ℝ) * (‖S‖ + σ⁻¹ * ‖Θk‖ + Real.sqrt σ⁻¹) +
    (1 / (2 * σ)) * (‖Θk‖ ^ 2 + ‖Zk‖ ^ 2 + ‖Vk‖ ^ 2) + (p : ℝ)
  set B : ℝ := Real.sqrt (2 * (|Φ 0| + C0 + (p : ℝ) * A + 1) / σ)
  let R : ℝ := max (A + 1) (A + 2 * (p : ℝ) / σ + B + 1)
  have hR_nn : 0 ≤ R := le_trans (by positivity) (le_max_left _ _)
  obtain ⟨YStar, _, hYStar_ball⟩ := (isCompact_closedBall (0 : SymMatrix p) R).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hR_nn⟩ hΦ_cont.continuousOn
  refine ⟨YStar, isMinOn_iff.mpr fun Y _ ↦ ?_⟩
  by_cases hY : ‖Y‖ ≤ R
  · exact hYStar_ball (by rw [Metric.mem_closedBall, dist_zero_right]; exact hY)
  · push Not at hY
    have hYA : A < ‖Y‖ := lt_of_le_of_lt ((by linarith : A ≤ A + 1).trans (le_max_left _ _)) hY
    set Γ' := almStep2Gamma lam₁ σ Zk Y; set Λ' := almStep2Lambda D lam₂ lam₃ lam₄ lam₅ σ Vk Y
    have hΓ'_top : glConjugate lam₁ Γ' ≠ ⊤ := fun hh ↦
      TauCeti.apply_proximalMap_ne_top hpQ hcQ hlQ zero_lt_one (Y + σ⁻¹ • Zk) <| by
        dsimp only [Γ'] at hh; rw [almStep2Gamma_def] at hh
        exact (congrArg (((σ⁻¹ : ℝ) : EReal) * ·) hh).trans
          (EReal.coe_mul_top_of_pos (inv_pos.mpr hσ))
    have hQ_eq := TauCeti.moreauEnvelope_eq_toReal_add_div hpQ hcQ hlQ zero_lt_one (Y + σ⁻¹ • Zk)
    rw [show TauCeti.proximalMap _ 1 _ = Γ' from rfl, glConjugate_eq_zero_of_ne_top hΓ'_top,
      mul_zero, EReal.toReal_zero, zero_add, NNReal.coe_one, mul_one] at hQ_eq
    have hdist_ge : ‖Y‖ - A ≤ ‖Y + σ⁻¹ • Zk - Γ'‖ := by
      have hΓ'_bd : ‖Γ'‖ ≤ max 0 M_Q :=
        (hM_Q Γ' (lt_top_iff_ne_top.mpr hΓ'_top)).trans (le_max_right 0 M_Q)
      have htri : ‖Y‖ ≤ ‖Y + σ⁻¹ • Zk - Γ'‖ + ‖Γ'‖ + ‖σ⁻¹ • Zk‖ :=
        (congrArg norm (show Y = (Y + σ⁻¹ • Zk - Γ') + Γ' - σ⁻¹ • Zk by abel)).trans_le <|
          (norm_sub_le _ _).trans (by linarith [norm_add_le (Y + σ⁻¹ • Zk - Γ') Γ'])
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hσ.le)] at htri; linarith
    have hQ_lb : (σ / 2) * (‖Y‖ - A) ^ 2 ≤
        σ * TauCeti.moreauEnvelope (fun Γ : SymMatrix p ↦ ((σ⁻¹ : ℝ) : EReal) * glConjugate lam₁ Γ)
          1 (Y + σ⁻¹ • Zk) := by
      rw [hQ_eq, show σ * (‖Y + σ⁻¹ • Zk - Γ'‖ ^ 2 / 2) = (σ / 2) * ‖Y + σ⁻¹ • Zk - Γ'‖ ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ (by linarith) (norm_nonneg _)).mpr hdist_ge) (by positivity)
    have hΛ'_top : hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ Λ' ≠ ⊤ := fun hh ↦
      TauCeti.apply_proximalMap_ne_top hpR hcR hlR zero_lt_one (symSumAdjCLM p Y + σ⁻¹ • Vk) <| by
        dsimp only [Λ'] at hh; rw [almStep2Lambda_def] at hh
        exact (congrArg (((σ⁻¹ : ℝ) : EReal) * ·) hh).trans
          (EReal.coe_mul_top_of_pos (inv_pos.mpr hσ))
    have hR_env_nn : 0 ≤ TauCeti.moreauEnvelope (fun Λ : Matrix (Fin p) (Fin p) ℝ ↦
        ((σ⁻¹ : ℝ) : EReal) * hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ Λ) 1
        (symSumAdjCLM p Y + σ⁻¹ • Vk) := by
      rw [TauCeti.moreauEnvelope_eq_toReal_add_div hpR hcR hlR zero_lt_one,
        show TauCeti.proximalMap _ 1 _ = Λ' from rfl, hubGroupConjugate_eq_zero_of_ne_top hΛ'_top,
        mul_zero, EReal.toReal_zero, zero_add]; positivity
    have hH_lb : -((p : ℝ) * (‖S‖ + ‖Y‖ + σ⁻¹ * ‖Θk‖ + Real.sqrt σ⁻¹)) ≤
        σ * TauCeti.moreauEnvelope (fun Ω : SymMatrix p ↦ ((σ⁻¹ : ℝ) : EReal) * symNegLogDet Ω)
          1 (S + Y - σ⁻¹ • Θk) := by
      rw [moreauEnvelope_inv_smul_symNegLogDet hσ, mul_add]
      have hsc : σ * (-σ⁻¹ * Real.log ((phiPlus σ⁻¹ (S + Y - σ⁻¹ • Θk) : SymMatrix p) :
          Matrix (Fin p) (Fin p) ℝ).det) = -Real.log ((phiPlus σ⁻¹ (S + Y - σ⁻¹ • Θk) :
            SymMatrix p) : Matrix (Fin p) (Fin p) ℝ).det := by field_simp [hσ.ne']
      have hG_le : ‖S + Y - σ⁻¹ • Θk‖ ≤ ‖S‖ + ‖Y‖ + σ⁻¹ * ‖Θk‖ :=
        (norm_sub_le _ _).trans (by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hσ.le)]; linarith [norm_add_le S Y])
      have hlog := (log_det_phiPlus_le hσ (S + Y - σ⁻¹ • Θk)).trans
        (mul_le_mul_of_nonneg_left
          (show ‖S + Y - σ⁻¹ • Θk‖ + Real.sqrt σ⁻¹ ≤ ‖S‖ + ‖Y‖ + σ⁻¹ * ‖Θk‖ + Real.sqrt σ⁻¹ by
            linarith) (Nat.cast_nonneg p))
      linarith [show 0 ≤ σ * (‖phiMinus σ⁻¹ (S + Y - σ⁻¹ • Θk)‖ ^ 2 / 2) by positivity]
    have hΦ_lb : (σ / 2) * (‖Y‖ - A) ^ 2 - (p : ℝ) * (‖Y‖ - A) - (p : ℝ) * A - C0 ≤ Φ Y := by
      have hdef : Φ Y = σ * TauCeti.moreauEnvelope
            (fun Ω : SymMatrix p ↦ ((σ⁻¹ : ℝ) : EReal) * symNegLogDet Ω) 1 (S + Y - σ⁻¹ • Θk) +
          σ * TauCeti.moreauEnvelope
            (fun Γ : SymMatrix p ↦ ((σ⁻¹ : ℝ) : EReal) * glConjugate lam₁ Γ) 1 (Y + σ⁻¹ • Zk) +
          σ * TauCeti.moreauEnvelope (fun Λ : Matrix (Fin p) (Fin p) ℝ ↦
            ((σ⁻¹ : ℝ) : EReal) * hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ Λ) 1
            (symSumAdjCLM p Y + σ⁻¹ • Vk) -
          (1 / (2 * σ)) * (‖Θk‖ ^ 2 + ‖Zk‖ ^ 2 + ‖Vk‖ ^ 2) - (p : ℝ) := by
        change almReducedObj .. = _; rw [almReducedObj_def]; ring
      dsimp only [C0]; nlinarith [mul_nonneg hσ.le hR_env_nn]
    set t := ‖Y‖ - A; have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
    have ht_ge : 2 * (p : ℝ) / σ + B ≤ t := by
      linarith [le_max_right (A + 1) (A + 2 * (p : ℝ) / σ + B + 1)]
    have hB_sq : (σ / 2) * B ^ 2 = |Φ 0| + C0 + (p : ℝ) * A + 1 := by
      rw [Real.sq_sqrt (div_nonneg (by positivity) hσ.le)]; field_simp [hσ.ne']
    have hquad : (σ / 2) * B ^ 2 ≤ (σ / 2) * t ^ 2 - (p : ℝ) * t := by
      have h1 : (σ / 2) * (t - 2 * (p : ℝ) / σ) * t = (σ / 2) * t ^ 2 - (p : ℝ) * t := by
        field_simp [hσ.ne']
      nlinarith [mul_le_mul (show B ≤ t - 2 * (p : ℝ) / σ by linarith)
        (le_trans (le_add_of_nonneg_left (by positivity)) ht_ge) hB_nn (by linarith)]
    have h0_le : Φ YStar ≤ Φ 0 := hYStar_ball (Metric.mem_closedBall_self hR_nn)
    linarith [le_abs_self (Φ 0)]

/-- Exact minimax duality for the ALM subproblem (Section 3.2.1):
`⨅ X_D, f_k(X_D) = g_k(P_{σ T_f}(X_P^k))`. -/
theorem iInf_almDualSubObj_eq_almPrimalSubObj_resolvent (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂)
    (h₃ : 0 ≤ lam₃) (h₄ : 0 ≤ lam₄) (h₅ : 0 ≤ lam₅) (hσ : 0 < σ) (X_P_k : PrimalSpace p) :
    (⨅ X_D : DualSpace p, almDualSubObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ X_P_k X_D) =
      almPrimalSubObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ X_P_k
        (MonotoneOperator.precondResolvent (ContinuousLinearMap.id ℝ (PrimalSpace p))
          (dhglSubdiffOp S D lam₁ lam₂ lam₃ lam₄ lam₅) σ X_P_k) := by
  set Θk := primalTheta X_P_k; set Zk := primalZ X_P_k; set Vk := primalV X_P_k
  obtain ⟨YStar, hYStar_min⟩ :=
    exists_isMinOn_almReducedObj (S := S) (D := D) h₁ h₂ h₃ h₄ h₅ hσ Θk Zk Vk
  have hgrad0 : -phiPlus σ (-(σ • (S + YStar)) + Θk) + proxGlPenalty (σ * lam₁) (σ • YStar + Zk) +
      symSumCLM p (proxHubGroup (σ • hubWeight1 D lam₂ lam₄) (σ • hubWeight2 D lam₃ lam₅)
        (symSumAdjCLM p (σ • YStar) + Vk)) = 0 :=
    (InnerProductSpace.toDual ℝ (SymMatrix p)).injective <| by
      simpa using (hYStar_min.isLocalMin Filter.univ_mem).hasFDerivAt_eq_zero
        (hasGradientAt_almReducedObj h₁ h₂ h₃ h₄ h₅ hσ Θk Zk YStar Vk).hasFDerivAt
  set X_DStar := mkDual YStar (almStep2Omega S σ Θk YStar) (almStep2Gamma lam₁ σ Zk YStar)
    (almStep2Lambda D lam₂ lam₃ lam₄ lam₅ σ Vk YStar)
  set X_PStar := almPrimalUpdate S σ X_P_k X_DStar
  obtain ⟨hΘs, hZs, hVs⟩ := almPrimalUpdate_at_step2 h₁ h₂ h₃ h₄ h₅ hσ X_P_k YStar
  have hPStar_lin : X_PStar ∈ primalLinearSet p := by
    rw [mem_primalLinearSet_iff, hΘs, hZs, hVs]
    exact eq_of_sub_eq_zero
      (by rw [← neg_add_eq_sub, ← neg_eq_zero]; simpa [add_assoc] using hgrad0)
  have hΘs_pd : (primalTheta X_PStar : Matrix (Fin p) (Fin p) ℝ).PosDef :=
    hΘs ▸ posDef_phiPlus hσ _
  have hΩs_pd : (dualOmega X_DStar : Matrix (Fin p) (Fin p) ℝ).PosDef := by
    rw [dualOmega_mkDual, almStep2Omega_def]; exact posDef_phiPlus (inv_pos.mpr hσ) _
  have hmul1 : (primalTheta X_PStar : Matrix (Fin p) (Fin p) ℝ) *
      (dualOmega X_DStar : Matrix (Fin p) (Fin p) ℝ) = 1 := by
    set G := S + YStar - σ⁻¹ • Θk
    have hcomm : ((phiMinus σ⁻¹ G : SymMatrix p) : Matrix (Fin p) (Fin p) ℝ) *
        ((phiPlus σ⁻¹ G : SymMatrix p) : Matrix (Fin p) (Fin p) ℝ) = σ⁻¹ • 1 := by
      have ht := congrArg Matrix.transpose (coe_phiPlus_mul_coe_phiMinus (inv_pos.mpr hσ).le G)
      rwa [Matrix.transpose_mul, selfAdjoint.transpose_coe, selfAdjoint.transpose_coe,
        Matrix.transpose_smul, Matrix.transpose_one] at ht
    rw [hΘs, show -(σ • (S + YStar)) + Θk = -(σ • G) by
        dsimp only [G]; rw [smul_sub, smul_inv_smul₀ hσ.ne']; abel,
      ← smul_phiMinus_inv hσ G, dualOmega_mkDual, almStep2Omega_def,
      Submodule.coe_smul_of_tower, smul_mul_assoc, hcomm, smul_smul, mul_inv_cancel₀ hσ.ne',
      one_smul]
  have hΓs_sub : dualGamma X_DStar ∈ TauCeti.subdifferential (innerₗ (SymMatrix p))
      (fun Z ↦ (glPenalty lam₁ Z : EReal)) (primalZ X_PStar) := by
    have hsub := TauCeti.smul_sub_proximalMap_mem_subdifferential (isProper_glPenalty lam₁)
      (convex_epigraph_glPenalty h₁) (lowerSemicontinuous_glPenalty lam₁)
      (Real.toNNReal_pos.mpr hσ) (σ • YStar + Zk)
    rw [proximalMap_glPenalty_toNNReal h₁ hσ, Real.coe_toNNReal σ hσ.le] at hsub
    rwa [hZs, show dualGamma X_DStar =
      σ⁻¹ • ((σ • YStar + Zk) - proxGlPenalty (σ * lam₁) (σ • YStar + Zk)) by
        rw [dualGamma_mkDual, almStep2Gamma_def, proximalMap_inv_mul_glConjugate h₁ hσ,
          show σ • (YStar + σ⁻¹ • Zk) = σ • YStar + Zk by rw [smul_add, smul_inv_smul₀ hσ.ne'],
          smul_sub, smul_add, inv_smul_smul₀ hσ.ne']]
  have hΛs_sub : dualLambda X_DStar ∈ TauCeti.subdifferential (innerₗ (Matrix (Fin p) (Fin p) ℝ))
      (fun V ↦ (hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ V : EReal)) (primalV X_PStar) := by
    have hsub := TauCeti.smul_sub_proximalMap_mem_subdifferential
      (isProper_hubGroupPenalty D lam₂ lam₃ lam₄ lam₅)
      (convex_epigraph_hubGroupPenalty h₂ h₃ h₄ h₅)
      (lowerSemicontinuous_hubGroupPenalty D lam₂ lam₃ lam₄ lam₅)
      (Real.toNNReal_pos.mpr hσ) (symSumAdjCLM p (σ • YStar) + Vk)
    rw [proximalMap_hubGroupPenalty_toNNReal D h₂ h₃ h₄ h₅ hσ, Real.coe_toNNReal σ hσ.le] at hsub
    rwa [hVs, show dualLambda X_DStar = σ⁻¹ • ((symSumAdjCLM p (σ • YStar) + Vk) -
        proxHubGroup (σ • hubWeight1 D lam₂ lam₄) (σ • hubWeight2 D lam₃ lam₅)
          (symSumAdjCLM p (σ • YStar) + Vk)) by
      rw [dualLambda_mkDual, almStep2Lambda_def,
        proximalMap_inv_mul_hubGroupConjugate D h₂ h₃ h₄ h₅ hσ,
        show σ • (symSumAdjCLM p YStar + σ⁻¹ • Vk) = symSumAdjCLM p (σ • YStar) + Vk by
          rw [smul_add, smul_inv_smul₀ hσ.ne', map_smul],
        smul_sub, smul_add, map_smul, inv_smul_smul₀ hσ.ne']]
  have hQ_top : glConjugate lam₁ (dualGamma X_DStar) ≠ ⊤ :=
    glConjugate_def lam₁ _ ▸ TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential _ hΓs_sub
  have hR_top : hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ (dualLambda X_DStar) ≠ ⊤ :=
    hubGroupConjugate_def D lam₂ lam₃ lam₄ lam₅ _ ▸
      TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential _ hΛs_sub
  have hfyQ := TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential _ hΓs_sub
  rw [innerₗ_apply_apply, EReal.toReal_coe, ← glConjugate_def] at hfyQ
  have hfyR := TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential _ hΛs_sub
  rw [innerₗ_apply_apply, EReal.toReal_coe, ← hubGroupConjugate_def] at hfyR
  have htr : ⟪primalTheta X_PStar, dualOmega X_DStar⟫_ℝ = (p : ℝ) := by
    rw [real_inner_comm, selfAdjoint.inner_eq_trace_mul, hmul1, Matrix.trace_one, Fintype.card_fin]
  have hlog : Real.log (primalTheta X_PStar : Matrix (Fin p) (Fin p) ℝ).det +
      Real.log (dualOmega X_DStar : Matrix (Fin p) (Fin p) ℝ).det = 0 := by
    rw [← Real.log_mul hΘs_pd.det_pos.ne' hΩs_pd.det_pos.ne', ← Matrix.det_mul, hmul1,
      Matrix.det_one, Real.log_one]
  have hY_cancel : ⟪primalTheta X_PStar, dualY X_DStar⟫_ℝ =
      ⟪primalZ X_PStar, dualY X_DStar⟫_ℝ + ⟪primalV X_PStar, symSumAdjCLM p (dualY X_DStar)⟫_ℝ := by
    rw [(mem_primalLinearSet_iff X_PStar).mp hPStar_lin, inner_add_left, inner_symSumCLM_eq]
  have hlag_eq : -(primalExtObj S D lam₁ lam₂ lam₃ lam₄ lam₅ X_PStar) =
      dualLagrangian S D lam₁ lam₂ lam₃ lam₄ lam₅ (dualY X_DStar) (dualOmega X_DStar)
        (dualGamma X_DStar) (dualLambda X_DStar) (primalTheta X_PStar) (primalZ X_PStar)
        (primalV X_PStar) := by
    rw [primalExtObj_of_mem hPStar_lin, primalObj_def, symNegLogDet_of_posDef hΘs_pd,
      ← EReal.coe_add, ← EReal.coe_neg, dualLagrangian_def, dualMinObj_def,
      symNegLogDet_of_posDef hΩs_pd,
      ← EReal.coe_toReal hQ_top (glConjugate_ne_bot lam₁ _),
      ← EReal.coe_toReal hR_top (hubGroupConjugate_ne_bot D lam₂ lam₃ lam₄ lam₅ _),
      ← EReal.coe_natCast, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_sub,
      EReal.coe_eq_coe_iff, inner_add_right, inner_sub_right, inner_sub_right, inner_sub_right,
      hY_cancel, real_inner_comm (primalTheta X_PStar) S]; linarith
  have hfg_eq : almDualSubObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ X_P_k X_DStar =
      almPrimalSubObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ X_P_k X_PStar := by
    have hsq := dualLagrangian_sub_quad_eq_almDualSubObj_sub_quad (S := S) (D := D)
      (lam₁ := lam₁) (lam₂ := lam₂) (lam₃ := lam₃) (lam₄ := lam₄) (lam₅ := lam₅) hσ X_P_k X_PStar
      X_DStar
    rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, EReal.coe_zero, sub_zero,
      ← hlag_eq, ← almPrimalSubObj_def] at hsq
    exact hsq.symm
  exact le_antisymm
    ((iInf_le _ X_DStar).trans (hfg_eq.le.trans
      ((almPrimalSubObj_resolvent_isMax (S := S) (D := D) h₁ h₂ h₃ h₄ h₅ hσ X_P_k).2.2 X_PStar)))
    (le_iInf fun X_D ↦ (almPrimalSubObj_le_almDualSubObj_sub_quad hσ _ _ X_D).trans
      (ereal_sub_coe_le_self _ (by positivity)))

/-- Exact strong subproblem duality `⨅ X_D, f_k(X_D) = ⨆ X_P, g_k(X_P)` (Section 3.2.1). -/
theorem iInf_almDualSubObj_eq_iSup_almPrimalSubObj (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂) (h₃ : 0 ≤ lam₃)
    (h₄ : 0 ≤ lam₄) (h₅ : 0 ≤ lam₅) (hσ : 0 < σ) (X_P_k : PrimalSpace p) :
    (⨅ X_D : DualSpace p, almDualSubObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ X_P_k X_D) =
      ⨆ X_P : PrimalSpace p, almPrimalSubObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ X_P_k X_P := by
  rw [iInf_almDualSubObj_eq_almPrimalSubObj_resolvent h₁ h₂ h₃ h₄ h₅ hσ X_P_k]
  exact le_antisymm (le_iSup _ _)
    (iSup_le (almPrimalSubObj_resolvent_isMax (S := S) (D := D) h₁ h₂ h₃ h₄ h₅ hσ X_P_k).2.2)

theorem almDualSubObj_ne_bot (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂) (h₃ : 0 ≤ lam₃) (h₄ : 0 ≤ lam₄)
    (h₅ : 0 ≤ lam₅) (hσ : 0 < σ) (X_P_k : PrimalSpace p) (X_D : DualSpace p) :
    almDualSubObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ X_P_k X_D ≠ ⊥ := fun hbot ↦
  (almPrimalSubObj_resolvent_isMax (S := S) (D := D) h₁ h₂ h₃ h₄ h₅ hσ X_P_k).1 <| le_bot_iff.mp <|
    (almPrimalSubObj_le_almDualSubObj_sub_quad hσ _ _ X_D).trans
      (by rw [hbot, sub_eq_add_neg, ← EReal.coe_neg, EReal.bot_add])


end MinimaxAndStopping
end

end Papers.arxiv_2308_08852
