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

public import Papers.arxiv_2309_06330.DualProblem

import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Optimization.Minimax.DanskinEnvelope

/-!
# Dual Ascent Algorithm and `Lemma contraction`

Formalizes the centralized Dual Ascent iteration (`iDDGT.tex:600-607`), Bubeck's Lemma 3.11
coercivity identity for smooth strongly convex functions, `Lemma contraction` (`iDDGT.tex:610-616`)
both per-step on `Col(A)` (`contraction_step`) and along `λ^0 = 0` (`contraction`), and the
Case-1 counterexample (`contraction_open_interval_counterexample`) showing `η ∈ [0, 1)` rather than
`(0, 1)`.

## Main declarations

* `dualAscentStep`, `dualAscentIter`, `dualAscentRate`, `dualGrad_mem_colSpace`,
  `dualAscentIter_mem_colSpace`, `dualAscentRate_mem_Ico`.
* `contraction_step`, `contraction`, `contraction_open_interval_counterexample`.
-/

public section

noncomputable section

open scoped BigOperators InnerProductSpace Matrix RealInnerProductSpace
open Filter Set

namespace Papers.arxiv_2309_06330

/-! ### 1. Dual Ascent Definitions and Bubeck Lemma 3.11 -/

section DualAscentDefs

/-- One step of Dual Ascent (`iDDGT.tex:600`): `λ^{k+1} = λ^k + α ∇φ(λ^k)`. -/
def dualAscentStep {n p : ℕ} {d : Fin n → ℕ}
    (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) (α : ℝ) (lam : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) :=
  lam + α • dualGrad f A b lam

theorem dualAscentStep_def {n p : ℕ} {d : Fin n → ℕ}
    (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) (α : ℝ) (lam : EuclideanSpace ℝ (Fin p)) :
    dualAscentStep f A b α lam = lam + α • dualGrad f A b lam := by
  unfold dualAscentStep; rfl

/-- Dual Ascent iterate sequence initialized at `lam0`. -/
def dualAscentIter {n p : ℕ} {d : Fin n → ℕ}
    (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) (α : ℝ) (lam0 : EuclideanSpace ℝ (Fin p)) :
    ℕ → EuclideanSpace ℝ (Fin p) :=
  Nat.rec lam0 fun _ ↦ dualAscentStep f A b α

@[simp]
theorem dualAscentIter_zero {n p : ℕ} {d : Fin n → ℕ}
    (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) (α : ℝ) (lam0 : EuclideanSpace ℝ (Fin p)) :
    dualAscentIter f A b α lam0 0 = lam0 := by
  unfold dualAscentIter; rfl

@[simp]
theorem dualAscentIter_succ {n p : ℕ} {d : Fin n → ℕ}
    (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) (α : ℝ) (lam0 : EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    dualAscentIter f A b α lam0 (k + 1) =
      dualAscentStep f A b α (dualAscentIter f A b α lam0 k) := by
  unfold dualAscentIter; rfl

/-- Contraction rate `η = max(|1 - α σ_max(A)^2 / μ|, |1 - α σ_min(A)^2 / l|)` (`iDDGT.tex:615`). -/
def dualAscentRate {n p : ℕ} [NeZero n] {d : Fin n → ℕ}
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ) (μ l : Fin n → ℝ) (α : ℝ) : ℝ :=
  max |1 - α * (sigmaMaxA A ^ 2 / muMin μ)| |1 - α * (sigmaMinA A ^ 2 / lMax l)|

theorem dualAscentRate_def {n p : ℕ} [NeZero n] {d : Fin n → ℕ}
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ) (μ l : Fin n → ℝ) (α : ℝ) :
    dualAscentRate A μ l α =
      max |1 - α * (sigmaMaxA A ^ 2 / muMin μ)| |1 - α * (sigmaMinA A ^ 2 / lMax l)| := by
  unfold dualAscentRate; rfl

/-- Bubeck Lemma 3.11 (`iDDGT.tex:979-980`) for any `μ' ≤ l'` on a real Hilbert space:
if `Φ` is `μ'`-strongly convex (`0 ≤ μ'`) and `l'`-smooth with gradient `gΦ` (`0 < μ' + l'`), then
`⟪gΦ u - gΦ v, u - v⟫ ≥ (μ' * l' / (μ' + l')) * ‖u - v‖^2 + (1 / (μ' + l')) * ‖gΦ u - gΦ v‖^2`. -/
private lemma bubeck_lemma_3_11 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {μ' l' : ℝ} (hμ' : 0 ≤ μ') (hμl : μ' ≤ l') (hsum_pos : 0 < μ' + l')
    {Φ : E → ℝ} {gΦ : E → E} (hsc : StrongConvexOn Set.univ μ' Φ)
    (hsm : TauCeti.HasLipschitzGrad l' Φ gΦ) (u v : E) :
    (μ' * l' / (μ' + l')) * ‖u - v‖ ^ 2 + (1 / (μ' + l')) * ‖gΦ u - gΦ v‖ ^ 2 ≤
      ⟪gΦ u - gΦ v, u - v⟫_ℝ := by
  let ψ : E → ℝ := fun z ↦ Φ z - (μ' / 2) * ‖z‖ ^ 2
  let gψ : E → E := fun z ↦ gΦ z - μ' • z
  have hψ_conv : ConvexOn ℝ Set.univ ψ := by
    have hc := strongConvexOn_iff_convex.mp hsc
    simpa [ψ, mul_assoc] using hc
  have hψ_grad : ∀ z : E, HasGradientAt ψ (gψ z) z := fun z ↦ by
    have hnorm : HasFDerivAt (fun w : E ↦ (μ' / 2) * ‖w‖ ^ 2) (innerSL ℝ (μ' • z)) z := by
      have hd := ((hasStrictFDerivAt_norm_sq z).hasFDerivAt).const_smul (μ' / 2)
      refine hd.congr_fderiv ?_
      ext w
      simp [smul_eq_mul]
      ring
    have hfd := (hsm.hasFDerivAt z).sub hnorm
    have hfd' : HasFDerivAt ψ (innerSL ℝ (gψ z)) z := by
      refine hfd.congr_fderiv ?_
      ext w
      simp [gψ]
    exact Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mpr hfd'
  have hbh_raw : ‖gψ u - gψ v‖ ^ 2 ≤ (l' - μ') * ⟪gψ u - gψ v, u - v⟫_ℝ := by
    have hψ_quad : ∀ x y : E,
        ψ y ≤ ψ x + ⟪gψ x, y - x⟫_ℝ + ((l' - μ') / 2) * ‖y - x‖ ^ 2 := fun x y ↦ by
      have h1 := hsm.apply_le_add_inner_add_div_norm_sq x y
      have hid_norm : ‖y‖ ^ 2 - ‖x‖ ^ 2 - 2 * ⟪x, y - x⟫_ℝ = ‖y - x‖ ^ 2 := by
        have h := norm_add_sq_real x (y - x)
        rw [add_sub_cancel] at h
        linarith
      have hmul_id : (μ' / 2) * ‖y‖ ^ 2 - (μ' / 2) * ‖x‖ ^ 2 - μ' * ⟪x, y - x⟫_ℝ =
          (μ' / 2) * ‖y - x‖ ^ 2 := by
        rw [← hid_norm]; ring
      have hlin : ⟪gψ x, y - x⟫_ℝ = ⟪gΦ x, y - x⟫_ℝ - μ' * ⟪x, y - x⟫_ℝ := by
        dsimp only [gψ]; rw [inner_sub_left, real_inner_smul_left]
      have hdiff_sub : ((l' - μ') / 2) * ‖y - x‖ ^ 2 =
          (l' / 2) * ‖y - x‖ ^ 2 - (μ' / 2) * ‖y - x‖ ^ 2 := by ring
      change Φ y - (μ' / 2) * ‖y‖ ^ 2 ≤ Φ x - (μ' / 2) * ‖x‖ ^ 2 +
        ⟪gψ x, y - x⟫_ℝ + ((l' - μ') / 2) * ‖y - x‖ ^ 2
      linarith
    have htan : ∀ x y : E, ψ x + ⟪gψ x, y - x⟫_ℝ ≤ ψ y := fun x y ↦
      hψ_conv.add_inner_le_of_hasFDerivAt
        (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp (hψ_grad x)) y
    rcases (sub_nonneg.mpr hμl).eq_or_lt with hM0 | hMpos
    · have hzero_M : l' - μ' = 0 := hM0.symm
      have hlin_eq : ∀ x z : E, ψ z = ψ x + ⟪gψ x, z - x⟫_ℝ := fun x z ↦ by
        have hq := hψ_quad x z
        rw [hzero_M, zero_div, zero_mul, add_zero] at hq
        exact le_antisymm hq (htan x z)
      have hv0 : ψ v = ψ u + ⟪gψ u, v - u⟫_ℝ := hlin_eq u v
      have hu0 : ψ u = ψ v + ⟪gψ v, u - v⟫_ℝ := hlin_eq v u
      have hdiff0 : ⟪gψ u, v - u⟫_ℝ + ⟪gψ v, u - v⟫_ℝ = 0 := by linarith
      have hdiff_orth : ∀ z : E, ⟪gψ u - gψ v, z - u⟫_ℝ = 0 := fun z ↦ by
        have h1 : ψ z = ψ u + ⟪gψ u, z - u⟫_ℝ := hlin_eq u z
        have h2 : ψ z = ψ v + ⟪gψ v, z - v⟫_ℝ := hlin_eq v z
        have h3 : ⟪gψ v, z - v⟫_ℝ = ⟪gψ v, z - u⟫_ℝ + ⟪gψ v, u - v⟫_ℝ := by
          rw [show z - v = (z - u) + (u - v) by abel, inner_add_right]
        have h4 : ⟪gψ u, z - u⟫_ℝ - ⟪gψ v, z - u⟫_ℝ = ⟪gψ u - gψ v, z - u⟫_ℝ :=
          (inner_sub_left (gψ u) (gψ v) (z - u)).symm
        linarith
      have h0 : ‖gψ u - gψ v‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq]
        simpa using hdiff_orth (u + (gψ u - gψ v))
      rw [h0, hzero_M, zero_mul]
    · set M : ℝ := l' - μ'
      have hdiv : ∀ a b : E,
          (2 * M)⁻¹ * ‖gψ a - gψ b‖ ^ 2 ≤ ψ a - ψ b - ⟪gψ b, a - b⟫_ℝ := fun a b ↦ by
        set z : E := a - M⁻¹ • (gψ a - gψ b)
        have hz_nonneg : 0 ≤ ψ z - ψ b - ⟪gψ b, z - b⟫_ℝ := by linarith [htan b z]
        have hza : z - a = -(M⁻¹ • (gψ a - gψ b)) := by simp [z]
        have hquad := hψ_quad a z
        have hinner_diff : ⟪gψ a, z - a⟫_ℝ - ⟪gψ b, z - b⟫_ℝ + ⟪gψ b, a - b⟫_ℝ =
            ⟪gψ a - gψ b, z - a⟫_ℝ := by
          have hsub : ⟪gψ a, z - a⟫_ℝ - ⟪gψ b, z - a⟫_ℝ = ⟪gψ a - gψ b, z - a⟫_ℝ :=
            (inner_sub_left (gψ a) (gψ b) (z - a)).symm
          rw [show z - b = (z - a) + (a - b) by abel, inner_add_right]
          linarith
        have hinter : ⟪gψ a - gψ b, z - a⟫_ℝ = -(M⁻¹ * ‖gψ a - gψ b‖ ^ 2) := by
          rw [hza, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
        have hznorm : ‖z - a‖ ^ 2 = (M⁻¹) ^ 2 * ‖gψ a - gψ b‖ ^ 2 := by
          rw [hza, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hMpos.le), mul_pow]
        have hM0 : M ≠ 0 := hMpos.ne'
        have hcoef : -(M⁻¹ * ‖gψ a - gψ b‖ ^ 2) + (M / 2) * ((M⁻¹) ^ 2 * ‖gψ a - gψ b‖ ^ 2) =
            -((2 * M)⁻¹ * ‖gψ a - gψ b‖ ^ 2) := by
          field_simp; ring
        rw [hznorm] at hquad
        linarith
      have hb1 := hdiv u v
      have hb2 := hdiv v u
      rw [norm_sub_rev (gψ v) (gψ u)] at hb2
      have hinner_sum : -⟪gψ v, u - v⟫_ℝ - ⟪gψ u, v - u⟫_ℝ = ⟪gψ u - gψ v, u - v⟫_ℝ := by
        have hsub : ⟪gψ u, u - v⟫_ℝ - ⟪gψ v, u - v⟫_ℝ = ⟪gψ u - gψ v, u - v⟫_ℝ :=
          (inner_sub_left (gψ u) (gψ v) (u - v)).symm
        rw [show v - u = -(u - v) by abel, inner_neg_right]
        linarith
      have hcoef2 : (2 * M)⁻¹ * ‖gψ u - gψ v‖ ^ 2 + (2 * M)⁻¹ * ‖gψ u - gψ v‖ ^ 2 =
          M⁻¹ * ‖gψ u - gψ v‖ ^ 2 := by
        have hM0 : M ≠ 0 := hMpos.ne'
        field_simp; ring
      have hsum : M⁻¹ * ‖gψ u - gψ v‖ ^ 2 ≤ ⟪gψ u - gψ v, u - v⟫_ℝ := by linarith
      have hmul := mul_le_mul_of_nonneg_left hsum hMpos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hMpos.ne', one_mul] at hmul
  have hdiff_id : gψ u - gψ v = (gΦ u - gΦ v) - μ' • (u - v) := by
    simp only [gψ, smul_sub]; abel
  have hrhs : ⟪(gΦ u - gΦ v) - μ' • (u - v), u - v⟫_ℝ =
      ⟪gΦ u - gΦ v, u - v⟫_ℝ - μ' * ‖u - v‖ ^ 2 := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  rw [hdiff_id, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hμ',
    real_inner_smul_right, hrhs] at hbh_raw
  have hpoly : ‖gΦ u - gΦ v‖ ^ 2 + μ' * l' * ‖u - v‖ ^ 2 ≤
      (μ' + l') * ⟪gΦ u - gΦ v, u - v⟫_ℝ := by
    nlinarith
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_iff₀ hsum_pos]
  linarith

end DualAscentDefs

/-! ### 2. `Lemma contraction` and Sharp `[0, 1)` Counterexample -/

section ContractionProofs

variable {n p : ℕ} [NeZero n] {d : Fin n → ℕ}
  {f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ}
  {g : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin (d i))}
  {μ l : Fin n → ℝ}

omit [NeZero n] in
theorem dualGrad_mem_colSpace
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    {b : EuclideanSpace ℝ (Fin p)} (hfeas : IsCoupledProblemFeasible A b)
    (lam : EuclideanSpace ℝ (Fin p)) :
    dualGrad f A b lam ∈ colSpace A := by
  obtain ⟨xFeas, hxFeas⟩ := (isCoupledProblemFeasible_def A b).mp hfeas
  refine (mem_colSpace_iff A _).mpr ⟨primalOptOfLam f A lam - xFeas, ?_⟩
  rw [map_sub, hxFeas, dualGrad_def]

omit [NeZero n] in
theorem dualAscentIter_mem_colSpace
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    {b : EuclideanSpace ℝ (Fin p)} (hfeas : IsCoupledProblemFeasible A b)
    (α : ℝ) (k : ℕ) :
    dualAscentIter f A b α 0 k ∈ colSpace A := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [dualAscentIter_succ, dualAscentStep_def]
    exact (colSpace A).add_mem ih ((colSpace A).smul_mem α (dualGrad_mem_colSpace A hfeas _))

variable [∀ i, NeZero (d i)]

theorem dualAscentRate_mem_Ico
    (h : AgentSmoothStrongConvex (n := n) (d := d) f g μ l)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ) (hA : globalCouplingCLM A ≠ 0)
    {α : ℝ} (hα0 : 0 < α) (hα_lt : α < 2 * muMin μ / sigmaMaxA A ^ 2) :
    dualAscentRate A μ l α ∈ Set.Ico (0 : ℝ) 1 := by
  rw [dualAscentRate_def]
  refine ⟨le_max_of_le_left (abs_nonneg _), max_lt ?_ ?_⟩ <;> rw [abs_lt]
  · have hL_pos : 0 < sigmaMaxA A ^ 2 / muMin μ :=
      div_pos (sq_pos_of_pos (sigmaMaxA_pos_of_ne_zero hA)) (muMin_pos h)
    have hmul : α * (sigmaMaxA A ^ 2 / muMin μ) < 2 := by
      rw [lt_div_iff₀ (sq_pos_of_pos (sigmaMaxA_pos_of_ne_zero hA))] at hα_lt
      calc α * (sigmaMaxA A ^ 2 / muMin μ)
          = (α * sigmaMaxA A ^ 2) / muMin μ := by ring
        _ < (2 * muMin μ) / muMin μ := div_lt_div_of_pos_right hα_lt (muMin_pos h)
        _ = 2 := mul_div_cancel_right₀ 2 (muMin_pos h).ne'
    constructor <;> linarith [mul_pos hα0 hL_pos]
  · have hμ_pos : 0 < sigmaMinA A ^ 2 / lMax l :=
      div_pos (sq_pos_of_pos ((sigmaMinA_pos_iff A).mpr hA)) (lMax_pos h)
    have hμ_le : sigmaMinA A ^ 2 / lMax l ≤ sigmaMaxA A ^ 2 / muMin μ :=
      div_le_div₀ (sq_nonneg _)
        (pow_le_pow_left₀ (sigmaMinA_nonneg A) (sigmaMinA_le_sigmaMaxA A) 2)
        (muMin_pos h) (muMin_le_lMax h)
    have hL_lt : α * (sigmaMaxA A ^ 2 / muMin μ) < 2 := by
      rw [lt_div_iff₀ (sq_pos_of_pos (sigmaMaxA_pos_of_ne_zero hA))] at hα_lt
      calc α * (sigmaMaxA A ^ 2 / muMin μ)
          = (α * sigmaMaxA A ^ 2) / muMin μ := by ring
        _ < (2 * muMin μ) / muMin μ := div_lt_div_of_pos_right hα_lt (muMin_pos h)
        _ = 2 := mul_div_cancel_right₀ 2 (muMin_pos h).ne'
    have hmul : α * (sigmaMinA A ^ 2 / lMax l) < 2 :=
      (mul_le_mul_of_nonneg_left hμ_le hα0.le).trans_lt hL_lt
    constructor <;> linarith [mul_pos hα0 hμ_pos]

/-- One-step Dual Ascent contraction from any `lam ∈ Col(A)` (used both in `contraction` and in
`KeyLMI` for the averaged dual sequence `al^k`). -/
theorem contraction_step
    (h : AgentSmoothStrongConvex (n := n) (d := d) f g μ l)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin p))
    (hA : globalCouplingCLM A ≠ 0) (hfeas : IsCoupledProblemFeasible A b)
    {α : ℝ} (hα0 : 0 < α) (hα_lt : α < 2 * muMin μ / sigmaMaxA A ^ 2)
    {lam : EuclideanSpace ℝ (Fin p)} (hlam : lam ∈ colSpace A) :
    ‖dualAscentStep f A b α lam - dualOptCol f A b‖ ≤
      dualAscentRate A μ l α * ‖lam - dualOptCol f A b‖ := by
  let S := colSpace A
  have : CompleteSpace S := S.isClosed_of_finiteDimensional.completeSpace_coe
  let μΦ : ℝ := sigmaMinA A ^ 2 / lMax l
  let LΦ : ℝ := sigmaMaxA A ^ 2 / muMin μ
  have hμΦ_pos : 0 < μΦ := div_pos (sq_pos_of_pos ((sigmaMinA_pos_iff A).mpr hA)) (lMax_pos h)
  have hLΦ_pos : 0 < LΦ := div_pos (sq_pos_of_pos (sigmaMaxA_pos_of_ne_zero hA)) (muMin_pos h)
  have hμL : μΦ ≤ LΦ :=
    div_le_div₀ (sq_nonneg _)
      (pow_le_pow_left₀ (sigmaMinA_nonneg A) (sigmaMinA_le_sigmaMaxA A) 2)
      (muMin_pos h) (muMin_le_lMax h)
  let Φ : S → ℝ := fun u ↦ -dualObj f A b u.1
  let gΦ : S → S := fun u ↦ ⟨-dualGrad f A b u.1, neg_mem (dualGrad_mem_colSpace A hfeas u.1)⟩
  have hΦ_sc : StrongConvexOn Set.univ μΦ Φ := by
    have hsc_neg := Optimization.strongConcaveOn_iff_strongConvexOn_neg.mp
      (strongConcaveOn_dualObj_colSpace h A b)
    refine ⟨convex_univ, fun u₁ _ u₂ _ a b_ ha hb hab ↦ ?_⟩
    exact hsc_neg.2 u₁.2 u₂.2 ha hb hab
  have hΦ_sm : TauCeti.HasLipschitzGrad LΦ Φ gΦ := by
    refine ⟨hLΦ_pos.le, fun u ↦ ?_, fun u₁ u₂ ↦ ?_⟩
    · have hfd := ((hasFDerivAt_dualObj h A b u.1).neg).comp u S.subtypeL.hasFDerivAt
      refine hfd.congr_fderiv ?_
      ext v
      simp [gΦ]
    · have hlip := dualGrad_lipschitz h A b u₁.1 u₂.1
      change ‖-dualGrad f A b u₁.1 - (-dualGrad f A b u₂.1)‖ ≤ LΦ * ‖u₁.1 - u₂.1‖
      rw [neg_sub_neg, norm_sub_rev]
      simpa [norm_sub_rev] using hlip
  let u : S := ⟨lam, hlam⟩
  let uStar : S := ⟨dualOptCol f A b, dualOptCol_mem_colSpace h A b hA hfeas⟩
  have hg_star : gΦ uStar = 0 := by
    rw [Subtype.ext_iff]
    change -dualGrad f A b (dualOptCol f A b) = 0
    rw [dualGrad_dualOptCol h A b hA hfeas, neg_zero]
  let η : ℝ := dualAscentRate A μ l α
  have hη_nn : 0 ≤ η := (dualAscentRate_mem_Ico h A hA hα0 hα_lt).1
  have hstep_S : (u - α • gΦ u).1 = dualAscentStep f A b α lam := by
    simp [u, gΦ, dualAscentStep_def, sub_eq_add_neg, smul_neg]
  have hdiff_S : ‖u - α • gΦ u - uStar‖ = ‖dualAscentStep f A b α lam - dualOptCol f A b‖ := by
    change ‖(u - α • gΦ u).1 - uStar.1‖ = _
    rw [hstep_S]
  have hu_diff : ‖u - uStar‖ = ‖lam - dualOptCol f A b‖ := rfl
  have hsq_bound : ‖u - α • gΦ u - uStar‖ ^ 2 ≤ η ^ 2 * ‖u - uStar‖ ^ 2 := by
    have hsplit : u - α • gΦ u - uStar = (u - uStar) - α • (gΦ u - gΦ uStar) := by
      rw [hg_star, sub_zero]; abel
    have hexpand : ‖u - α • gΦ u - uStar‖ ^ 2 =
        ‖u - uStar‖ ^ 2 - 2 * α * ⟪gΦ u - gΦ uStar, u - uStar⟫_ℝ +
          α ^ 2 * ‖gΦ u - gΦ uStar‖ ^ 2 := by
      rw [hsplit, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hα0.le, real_inner_smul_right,
        real_inner_comm (u - uStar) (gΦ u - gΦ uStar)]
      ring
    by_cases hα_mid : α ≤ 2 / (μΦ + LΦ)
    · let μ' : ℝ := μΦ
      let l' : ℝ := 2 / α - μΦ
      have hl' : LΦ ≤ l' := by
        have h1 : μΦ + LΦ ≤ 2 / α := (le_div_iff₀ hα0).mpr (by
          simpa [mul_comm] using (le_div_iff₀ (add_pos hμΦ_pos hLΦ_pos)).mp hα_mid)
        dsimp only [l']; linarith
      have hμl' : μ' ≤ l' := hμL.trans hl'
      have hsum' : μ' + l' = 2 / α := by dsimp only [μ', l']; ring
      have hsum'_pos : 0 < μ' + l' := by rw [hsum']; positivity
      have hbb := bubeck_lemma_3_11 hμΦ_pos.le hμl' hsum'_pos hΦ_sc (hΦ_sm.mono hl') u uStar
      have hcancel1 : 2 * α * (μ' * l' / (μ' + l')) =
          1 - (1 - α * μΦ) ^ 2 := by
        rw [hsum']
        have hαne : α ≠ 0 := hα0.ne'
        dsimp only [μ', l']
        field_simp; ring
      have hcancel2 : 2 * α * (1 / (μ' + l')) = α ^ 2 := by
        rw [hsum']
        have hαne : α ≠ 0 := hα0.ne'
        field_simp
      have hmul2α := mul_le_mul_of_nonneg_left hbb (by positivity : 0 ≤ 2 * α)
      have hquad : ‖u - α • gΦ u - uStar‖ ^ 2 ≤ (1 - α * μΦ) ^ 2 * ‖u - uStar‖ ^ 2 := by
        nlinarith [mul_add (2 * α) ((μ' * l' / (μ' + l')) * ‖u - uStar‖ ^ 2)
          ((1 / (μ' + l')) * ‖gΦ u - gΦ uStar‖ ^ 2)]
      have hrate : |1 - α * μΦ| ≤ η := by
        dsimp only [η]; rw [dualAscentRate_def]; exact le_max_right _ _
      have hrate_sq : (1 - α * μΦ) ^ 2 ≤ η ^ 2 := by
        rw [← sq_abs (1 - α * μΦ)]
        exact pow_le_pow_left₀ (abs_nonneg _) hrate 2
      exact hquad.trans (mul_le_mul_of_nonneg_right hrate_sq (sq_nonneg _))
    · push Not at hα_mid
      let μ' : ℝ := 2 / α - LΦ
      let l' : ℝ := LΦ
      have hα_L : α * LΦ < 2 := by
        rw [lt_div_iff₀ (sq_pos_of_pos (sigmaMaxA_pos_of_ne_zero hA))] at hα_lt
        calc α * LΦ = (α * sigmaMaxA A ^ 2) / muMin μ := by dsimp only [LΦ]; ring
          _ < (2 * muMin μ) / muMin μ := div_lt_div_of_pos_right hα_lt (muMin_pos h)
          _ = 2 := mul_div_cancel_right₀ 2 (muMin_pos h).ne'
      have hμ'_pos : 0 < μ' := by
        dsimp only [μ']
        rw [sub_pos, lt_div_iff₀ hα0]
        simpa [mul_comm] using hα_L
      have hμ'_lt : μ' < μΦ := by
        have h1 : 2 / α < μΦ + LΦ := (div_lt_iff₀ hα0).mpr (by
          simpa [mul_comm] using (div_lt_iff₀ (add_pos hμΦ_pos hLΦ_pos)).mp hα_mid)
        dsimp only [μ']; linarith
      have hμl' : μ' ≤ l' := hμ'_lt.le.trans hμL
      have hsum' : μ' + l' = 2 / α := by dsimp only [μ', l']; ring
      have hsum'_pos : 0 < μ' + l' := by rw [hsum']; positivity
      have hbb := bubeck_lemma_3_11 hμ'_pos.le hμl' hsum'_pos (hΦ_sc.mono hμ'_lt.le) hΦ_sm u uStar
      have hcancel1 : 2 * α * (μ' * l' / (μ' + l')) =
          1 - (1 - α * LΦ) ^ 2 := by
        rw [hsum']
        have hαne : α ≠ 0 := hα0.ne'
        dsimp only [μ', l']
        field_simp; ring
      have hcancel2 : 2 * α * (1 / (μ' + l')) = α ^ 2 := by
        rw [hsum']
        have hαne : α ≠ 0 := hα0.ne'
        field_simp
      have hmul2α := mul_le_mul_of_nonneg_left hbb (by positivity : 0 ≤ 2 * α)
      have hquad : ‖u - α • gΦ u - uStar‖ ^ 2 ≤ (1 - α * LΦ) ^ 2 * ‖u - uStar‖ ^ 2 := by
        nlinarith [mul_add (2 * α) ((μ' * l' / (μ' + l')) * ‖u - uStar‖ ^ 2)
          ((1 / (μ' + l')) * ‖gΦ u - gΦ uStar‖ ^ 2)]
      have hrate : |1 - α * LΦ| ≤ η := by
        dsimp only [η]; rw [dualAscentRate_def]; exact le_max_left _ _
      have hrate_sq : (1 - α * LΦ) ^ 2 ≤ η ^ 2 := by
        rw [← sq_abs (1 - α * LΦ)]
        exact pow_le_pow_left₀ (abs_nonneg _) hrate 2
      exact hquad.trans (mul_le_mul_of_nonneg_right hrate_sq (sq_nonneg _))
  rw [← mul_pow] at hsq_bound
  have hnorm_le : ‖u - α • gΦ u - uStar‖ ≤ η * ‖u - uStar‖ :=
    le_of_sq_le_sq hsq_bound (mul_nonneg hη_nn (norm_nonneg _))
  simpa only [hdiff_S, hu_diff] using hnorm_le

/-- **Lemma `contraction`** (`iDDGT.tex:610-616`):
Under `Assumption 1 (convex)`, `λ^0 = 0`, and `0 < α < 2 μ / σ_max^2(A)`, Dual Ascent satisfies
`‖λ^{k+1} - λ^*_c‖ ≤ η ‖λ^k - λ^*_c‖` for all `k ≥ 0` with `η ∈ [0, 1)`. -/
theorem contraction
    (h : AgentSmoothStrongConvex (n := n) (d := d) f g μ l)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin p))
    (hA : globalCouplingCLM A ≠ 0) (hfeas : IsCoupledProblemFeasible A b)
    {α : ℝ} (hα0 : 0 < α) (hα_lt : α < 2 * muMin μ / sigmaMaxA A ^ 2) :
    (∀ k : ℕ, ‖dualAscentIter f A b α 0 (k + 1) - dualOptCol f A b‖ ≤
        dualAscentRate A μ l α * ‖dualAscentIter f A b α 0 k - dualOptCol f A b‖) ∧
      dualAscentRate A μ l α ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨fun k ↦ by
      rw [dualAscentIter_succ]
      exact contraction_step h A b hA hfeas hα0 hα_lt (dualAscentIter_mem_colSpace A hfeas α k),
    dualAscentRate_mem_Ico h A hA hα0 hα_lt⟩

/-- **Case-1 counterexample for open-interval `η ∈ (0, 1)` in `contraction`** (`iDDGT.tex:615`):
for `n = 1, p = 1, d_0 = 1, f_0(x) = ‖x‖^2 / 2, A_0 = I_1, b = 0`, and step-size `α = 1`,
`0 < α < 2 μ / σ_max^2(A) = 2` holds, yet `dualAscentRate A μ l α = 0 ∉ Set.Ioo 0 1`. -/
theorem contraction_open_interval_counterexample :
    let d : Fin 1 → ℕ := fun _ ↦ 1
    let f : ∀ i : Fin 1, EuclideanSpace ℝ (Fin (d i)) → ℝ := fun _ x ↦ ‖x‖ ^ 2 / 2
    let g : ∀ i : Fin 1, EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin (d i)) :=
      fun _ x ↦ x
    let μ : Fin 1 → ℝ := fun _ ↦ 1
    let l : Fin 1 → ℝ := fun _ ↦ 1
    let A : ∀ i : Fin 1, Matrix (Fin 1) (Fin (d i)) ℝ := fun _ ↦ 1
    let b : EuclideanSpace ℝ (Fin 1) := 0
    let α : ℝ := 1
    AgentSmoothStrongConvex f g μ l ∧ globalCouplingCLM A ≠ 0 ∧
      IsCoupledProblemFeasible A b ∧
      0 < α ∧ α < 2 * muMin μ / sigmaMaxA A ^ 2 ∧
      dualAscentRate A μ l α = 0 ∧ dualAscentRate A μ l α ∉ Set.Ioo (0 : ℝ) 1 := by
  intro d f g μ l A b α
  have hsc : ∀ i : Fin 1, StrongConvexOn Set.univ (1 : ℝ) (f i) := fun _ ↦ by
    rw [strongConvexOn_iff_convex, show (fun x : EuclideanSpace ℝ (Fin 1) ↦
      f 0 x - 1 / 2 * ‖x‖ ^ 2) = fun _ ↦ (0 : ℝ) from funext fun x ↦ by dsimp [f]; ring]
    exact convexOn_const (0 : ℝ) convex_univ
  have hsm : ∀ i : Fin 1, TauCeti.HasLipschitzGrad (1 : ℝ) (f i) (g i) :=
    fun _ ↦ TauCeti.hasLipschitzGrad_half_norm_sq
  have hAssump : AgentSmoothStrongConvex f g μ l :=
    ⟨fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, hsc, hsm⟩
  have hnorm_eq : ∀ x : StackedX d, ‖globalCouplingCLM A x‖ = ‖x‖ := fun x ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [globalCouplingCLM_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, localCLM_apply, A]
    have h1 : ((1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (x 0)) = x 0 := by
      ext j; simp [Matrix.toEuclideanLin]
    have hx : ‖x‖ ^ 2 = ‖(x 0) 0‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    rw [h1, hx]
  let e0 : StackedX d := WithLp.toLp 2 fun _ : Fin 1 ↦ WithLp.toLp 2 ![1]
  have he0_norm : ‖e0‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    simp [PiLp.norm_sq_eq_of_L2, e0]
  have hA_ne : globalCouplingCLM A ≠ 0 := fun h0 ↦ by
    have hnorm0 : ‖globalCouplingCLM A e0‖ = 0 := by simp [h0]
    rw [hnorm_eq e0, he0_norm] at hnorm0
    norm_num at hnorm0
  have hσ_max : sigmaMaxA A = 1 := by
    rw [sigmaMaxA_def]
    refine le_antisymm ?_ ?_
    · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
        rw [hnorm_eq x, one_mul]
    · have hle := (globalCouplingCLM A).le_opNorm e0
      rw [hnorm_eq e0, he0_norm, mul_one] at hle
      exact hle
  have hσ_min : sigmaMinA A = 1 := by
    obtain ⟨v, _, hv_norm, hv_eq⟩ :=
      ContinuousLinearMap.exists_norm_eq_one_mem_ker_orthogonal_norm_apply_eq hA_ne
    rw [sigmaMinA_def, ← hv_eq, hnorm_eq v, hv_norm]
  have hμ_min : muMin μ = 1 := by
    rw [muMin_def]; simp [μ]
  have hl_max : lMax l = 1 := by
    rw [lMax_def]; simp [l]
  have hrate : dualAscentRate A μ l α = 0 := by
    rw [dualAscentRate_def, hσ_max, hσ_min, hμ_min, hl_max]
    norm_num [α]
  refine ⟨hAssump, hA_ne, (isCoupledProblemFeasible_def A b).mpr ⟨0, map_zero _⟩,
    zero_lt_one, ?_, hrate, ?_⟩
  · rw [hσ_max, hμ_min]; norm_num [α]
  · rw [hrate]; simp

end ContractionProofs

end Papers.arxiv_2309_06330

end
